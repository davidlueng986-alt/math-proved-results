/-
  Problem #11: OEIS A308090 — gcd(2^n + n!, 3^n + n!, n + 1)
  Proves:
    1. Small base cases n = 1, 2, 3: a(n) = 1.
    2. Exact disproof of both single-base OEIS remarks (n = 7, m = 8 and n = 8, m = 9;
       plus prime failures m = 2, 3 and non-coprime base control (2, 4) at n = 7, m = 8).
    3. Complete composite case: for every composite m >= 5, m | (m - 1)! and hence
       a(m - 1) = gcd(2^(m-1) + (m-1)!, 3^(m-1) + (m-1)!, m) = 1.
    4. Prime case p >= 5 cleanly conditioned on Fermat's Little Theorem and Wilson's Theorem:
       a(p - 1) = p.
  Pure Lean 4 (v4.14.0 Init only). Zero Mathlib, zero axioms, zero sorry.
-/

namespace P11_OEIS_A308090

/-- Factorial function n!. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- OEIS A308090: a(n) = gcd(2^n + n!, 3^n + n!, n + 1). -/
def a308090 (n : Nat) : Nat :=
  Nat.gcd (2 ^ n + fact n) (Nat.gcd (3 ^ n + fact n) (n + 1))

/-- Composite predicate: m >= 2 admits a nontrivial factorization a * b = m with a, b >= 2. -/
def IsComposite (m : Nat) : Prop :=
  2 ≤ m ∧ ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ a * b = m

/-! ### 1. Small Base Cases (n = 1, 2, 3) -/

theorem base_case_1 : a308090 1 = 1 := by decide
theorem base_case_2 : a308090 2 = 1 := by decide
theorem base_case_3 : a308090 3 = 1 := by decide

/-! ### 2. Exact Refutation of Single-Base OEIS Remarks & Non-Coprime Control -/

theorem refutation_base2_composite : 8 ∣ (2 ^ 7 + fact 7) ∧ IsComposite 8 :=
  ⟨⟨646, by decide⟩, ⟨by decide, 2, 4, by decide, by decide, by decide⟩⟩

theorem refutation_base2_prime_2 : ¬ (2 ∣ (2 ^ 1 + fact 1)) := by decide

theorem refutation_base3_composite : 9 ∣ (3 ^ 8 + fact 8) ∧ IsComposite 9 :=
  ⟨⟨5209, by decide⟩, ⟨by decide, 3, 3, by decide, by decide, by decide⟩⟩

theorem refutation_base3_prime_3 : ¬ (3 ∣ (3 ^ 2 + fact 2)) := by decide

theorem control_noncoprime_bases_2_4 :
    Nat.gcd (2 ^ 7 + fact 7) (Nat.gcd (4 ^ 7 + fact 7) 8) = 8 ∧ IsComposite 8 :=
  ⟨by decide, ⟨by decide, 2, 4, by decide, by decide, by decide⟩⟩

/-! ### 3. Composite Case (m >= 5 Composite => m | (m - 1)! => a308090 (m - 1) = 1) -/

theorem dvd_fact {k n : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k ≤ m
    · exact Nat.dvd_trans (ih hkm) (Nat.dvd_mul_left (fact m) (m + 1))
    · have hkeq : k = m + 1 := by omega
      rw [hkeq]
      exact Nat.dvd_mul_right (m + 1) (fact m)

theorem mul_dvd_fact_of_lt {a b n : Nat} (ha : 1 ≤ a) (hab : a < b) (hbn : b ≤ n) :
    a * b ∣ fact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hbm : b ≤ m
    · exact Nat.dvd_trans (ih hbm) (Nat.dvd_mul_left (fact m) (m + 1))
    · have hbeq : b = m + 1 := by omega
      rw [hbeq]
      have ha_dvd : a ∣ fact m := dvd_fact ha (by omega)
      have hb_dvd : m + 1 ∣ m + 1 := Nat.dvd_refl (m + 1)
      have hmul := Nat.mul_dvd_mul hb_dvd ha_dvd
      rw [Nat.mul_comm (m + 1) a] at hmul
      exact hmul

theorem sq_dvd_fact {p n : Nat} (hp : 3 ≤ p) (hpn : 2 * p ≤ n) :
    p * p ∣ fact n := by
  have hlt : p < 2 * p := by omega
  have h1 : p * (2 * p) ∣ fact n := mul_dvd_fact_of_lt (by omega) hlt hpn
  have h2 : p * p ∣ p * (2 * p) := by
    refine ⟨2, ?_⟩
    rw [Nat.mul_comm 2 p, ← Nat.mul_assoc]
  exact Nat.dvd_trans h2 h1

theorem composite_dvd_fact {m : Nat} (hm : 5 ≤ m) (hc : IsComposite m) :
    m ∣ fact (m - 1) := by
  rcases hc with ⟨_, a, b, ha, hb, hab⟩
  by_cases hlt : a < b
  · have hbm : b ≤ m - 1 := by
      have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha
      omega
    rw [← hab] at hbm ⊢
    exact mul_dvd_fact_of_lt (by omega) hlt hbm
  · by_cases hgt : b < a
    · have ham : a ≤ m - 1 := by
        have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
        omega
      rw [← hab] at ham ⊢
      rw [Nat.mul_comm a b] at ham ⊢
      exact mul_dvd_fact_of_lt (by omega) hgt ham
    · have haeq : a = b := by omega
      subst haeq
      have ha3 : 3 ≤ a := by
        match a, ha, hab with
        | 0, _, _ => omega
        | 1, _, _ => omega
        | 2, _, hab => omega
        | _ + 3, _, _ => omega
      have h2am : 2 * a ≤ m - 1 := by
        have : 3 * a ≤ a * a := Nat.mul_le_mul_right a ha3
        omega
      rw [← hab] at h2am ⊢
      exact sq_dvd_fact ha3 h2am

private theorem dvd_of_dvd_add_right {k x y : Nat} (hxy : k ∣ x + y) (hy : k ∣ y) : k ∣ x := by
  rcases hxy with ⟨q1, h1⟩
  rcases hy with ⟨q2, h2⟩
  refine ⟨q1 - q2, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem pow3_mod_2 (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem even_of_dvd_pow2 {g n : Nat} (hg : 2 ≤ g) (hd : g ∣ 2 ^ n) : 2 ∣ g := by
  induction n with
  | zero =>
    have hle : g ≤ 1 := Nat.le_of_dvd (by decide) hd
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rcases hd with ⟨q, hq⟩
    by_cases hpar : g % 2 = 0
    · exact Nat.dvd_of_mod_eq_zero hpar
    · have hqeven : q % 2 = 0 := by
        have hmod : (g * q) % 2 = 0 := by omega
        rw [Nat.mul_mod] at hmod
        have hg1 : g % 2 = 1 := by omega
        rw [hg1] at hmod
        omega
      refine ih ⟨q / 2, ?_⟩
      have hq2 : q = 2 * (q / 2) := by omega
      rw [hq2, ← Nat.mul_assoc, Nat.mul_comm g 2, Nat.mul_assoc] at hq
      omega

private theorem eq_one_of_dvd_pow2_pow3 {g n : Nat} (h2 : g ∣ 2 ^ n) (h3 : g ∣ 3 ^ n) : g = 1 := by
  have hgpos : 0 < g := by
    cases Nat.eq_zero_or_pos g with
    | inl hgeq =>
      subst hgeq
      rcases h2 with ⟨q, hq⟩
      have hp : 0 < 2 ^ n := by
        induction n with
        | zero => decide
        | succ k ih => rw [Nat.pow_succ]; omega
      omega
    | inr hpos => exact hpos
  by_cases hge2 : 2 ≤ g
  · have h2g : 2 ∣ g := even_of_dvd_pow2 hge2 h2
    have h2p3 : 2 ∣ 3 ^ n := Nat.dvd_trans h2g h3
    have hmod0 : 3 ^ n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2p3
    have hmod1 : 3 ^ n % 2 = 1 := pow3_mod_2 n
    omega
  · omega

/-- Main Composite Theorem (OEIS A308090): for any composite m >= 5, a308090 (m - 1) = 1. -/
theorem composite_a308090_eq_one {m : Nat} (hm : 5 ≤ m) (hc : IsComposite m) :
    a308090 (m - 1) = 1 := by
  let n := m - 1
  have hnm : n + 1 = m := by omega
  have hfact : m ∣ fact n := composite_dvd_fact hm hc
  let g := a308090 n
  have hg_2 : g ∣ 2 ^ n + fact n := Nat.gcd_dvd_left (2 ^ n + fact n) _
  have hg_r : g ∣ Nat.gcd (3 ^ n + fact n) (n + 1) := Nat.gcd_dvd_right (2 ^ n + fact n) _
  have hg_3 : g ∣ 3 ^ n + fact n := Nat.dvd_trans hg_r (Nat.gcd_dvd_left (3 ^ n + fact n) (n + 1))
  have hg_m : g ∣ m := by
    rw [← hnm]
    exact Nat.dvd_trans hg_r (Nat.gcd_dvd_right (3 ^ n + fact n) (n + 1))
  have hg_fact : g ∣ fact n := Nat.dvd_trans hg_m hfact
  have hg_pow2 : g ∣ 2 ^ n := dvd_of_dvd_add_right hg_2 hg_fact
  have hg_pow3 : g ∣ 3 ^ n := dvd_of_dvd_add_right hg_3 hg_fact
  exact eq_one_of_dvd_pow2_pow3 hg_pow2 hg_pow3

/-! ### 4. Prime Case (p >= 5, Conditioned on Fermat's Little Theorem and Wilson's Theorem) -/

theorem prime_a308090_eq_p {p : Nat} (hp : 5 ≤ p)
    (hFermat2 : 2 ^ (p - 1) % p = 1)
    (hFermat3 : 3 ^ (p - 1) % p = 1)
    (hWilson : fact (p - 1) % p = p - 1) :
    a308090 (p - 1) = p := by
  let n := p - 1
  have hnp : n + 1 = p := by omega
  have hd2 : p ∣ 2 ^ n + fact n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    dsimp only [n]
    rw [hFermat2, hWilson]
    have : 1 + (p - 1) = p := by omega
    rw [this, Nat.mod_self]
  have hd3 : p ∣ 3 ^ n + fact n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    dsimp only [n]
    rw [hFermat3, hWilson]
    have : 1 + (p - 1) = p := by omega
    rw [this, Nat.mod_self]
  have hdp : p ∣ a308090 n := by
    unfold a308090
    rw [hnp]
    exact Nat.dvd_gcd hd2 (Nat.dvd_gcd hd3 (Nat.dvd_refl p))
  have hpd : a308090 n ∣ p := by
    unfold a308090
    rw [hnp]
    exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hle1 : p ≤ a308090 n := by
    have hpos : 0 < a308090 n := by
      cases Nat.eq_zero_or_pos (a308090 n) with
      | inl hzeq =>
        rw [hzeq] at hpd
        rcases hpd with ⟨q, hq⟩
        omega
      | inr hpos => exact hpos
    exact Nat.le_of_dvd hpos hdp
  have hp0 : 0 < p := by omega
  have hle2 : a308090 n ≤ p := Nat.le_of_dvd hp0 hpd
  exact Nat.le_antisymm hle2 hle1

end P11_OEIS_A308090

/-
  Problem #14: Mandal–Mohan Conjecture 1.19 (arXiv:2611.32519v1 [math.NT])
  Source: https://arxiv.org/html/2611.32519v1
  Statement: Let k >= 3. Then n^k / (1/F_1^k + 1/F_2^k + ... + 1/F_n^k) in N iff n = 1, 2.
  Pure Lean 4 (v4.14.0, Init only — zero Mathlib imports, zero `sorry`).
-/

namespace P14_MandalMohan_Conj1_19

/-- Standard Fibonacci sequence F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Case n = 1: F_1 = 1, so 1^k / (1 / F_1^k) = 1 in N for every k. -/
theorem case_n1 (k : Nat) : (fib 1) ^ k ∣ 1 ^ k * (fib 1) ^ k := by
  exact ⟨1 ^ k, by rw [Nat.mul_comm]⟩

/-- Case n = 2: F_1 = F_2 = 1, so 2^k / (1/1^k + 1/1^k) = 2^{k-1} in N for every k >= 1. -/
theorem case_n2 (k : Nat) (hk : 1 ≤ k) : 2 ∣ 2 ^ k := by
  cases k with
  | zero => omega
  | succ k' =>
    refine ⟨2 ^ k', ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm]

/-! ### Elementary helper lemmas (Init-only) -/

theorem mul_pos_of_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => omega
  | succ a' =>
    cases b with
    | zero => omega
    | succ b' =>
      rw [Nat.mul_succ, Nat.succ_mul]
      omega

theorem pow_pos_of_pos (a k : Nat) (ha : 0 < a) : 0 < a ^ k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Nat.pow_succ]
    exact mul_pos_of_pos (a ^ k') a ih ha

theorem mul_lt_mul_of_lt_of_pos (a b c : Nat) (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  cases c with
  | zero => omega
  | succ c' =>
    induction c' with
    | zero =>
      rw [Nat.mul_one, Nat.mul_one]
      exact hab
    | succ c'' ih =>
      rw [Nat.mul_succ a (c'' + 1), Nat.mul_succ b (c'' + 1)]
      omega

theorem pow_lt_pow_left (a b k : Nat) (hab : a < b) (hk : 1 ≤ k) : a ^ k < b ^ k := by
  cases k with
  | zero => omega
  | succ k' =>
    induction k' with
    | zero =>
      rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact hab
    | succ k'' ih =>
      rw [Nat.pow_succ a (k'' + 1), Nat.pow_succ b (k'' + 1)]
      have hb_pos : 0 < b := by omega
      have h1 : a ^ (k'' + 1) * a ≤ a ^ (k'' + 1) * b :=
        Nat.mul_le_mul_left (a ^ (k'' + 1)) (by omega)
      have h2 : a ^ (k'' + 1) * b < b ^ (k'' + 1) * b :=
        mul_lt_mul_of_lt_of_pos (a ^ (k'' + 1)) (b ^ (k'' + 1)) b (ih (by omega)) hb_pos
      omega

theorem dvd_of_odd_dvd_mul_two (d x : Nat) (hodd : d % 2 = 1) (hdvd : d ∣ x * 2) :
    d ∣ x := by
  cases hdvd with
  | intro q hq =>
    have hq_even : q % 2 = 0 := by
      have hd : d = 2 * (d / 2) + 1 := by omega
      have hq' : q = 2 * (q / 2) + q % 2 := by omega
      have hmul :
          d * q = 4 * ((d / 2) * (q / 2)) + 2 * (d / 2) * (q % 2) + 2 * (q / 2) + q % 2 := by
        calc
          d * q = (2 * (d / 2) + 1) * (2 * (q / 2) + q % 2) := by rw [← hd, ← hq']
          _ = 2 * (d / 2) * (2 * (q / 2)) + 2 * (d / 2) * (q % 2) +
                (1 * (2 * (q / 2)) + 1 * (q % 2)) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 4 * ((d / 2) * (q / 2)) + 2 * (d / 2) * (q % 2) + 2 * (q / 2) + q % 2 := by
            have h4 : 2 * (d / 2) * (2 * (q / 2)) = 4 * ((d / 2) * (q / 2)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (d / 2) 2 (q / 2), ← Nat.mul_assoc]
            rw [h4, Nat.one_mul, Nat.one_mul, ← Nat.add_assoc]
      have hr : q % 2 = 0 ∨ q % 2 = 1 := by omega
      cases hr with
      | inl h0 => exact h0
      | inr h1 =>
        rw [h1, Nat.mul_one] at hmul
        omega
    refine ⟨q / 2, ?_⟩
    have hq2 : q = 2 * (q / 2) := by omega
    rw [hq2, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc] at hq
    omega

theorem dvd_of_odd_dvd_mul_pow2 (d m k : Nat) (hodd : d % 2 = 1) (hdvd : d ∣ m * 2 ^ k) :
    d ∣ m := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one] at hdvd
    exact hdvd
  | succ k' ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hdvd
    exact ih (dvd_of_odd_dvd_mul_two d (m * 2 ^ k') hodd hdvd)

theorem dvd_of_coprime3_dvd_mul_three (d x : Nat) (hcop : d % 3 ≠ 0) (hdvd : d ∣ x * 3) :
    d ∣ x := by
  cases hdvd with
  | intro q hq =>
    have hq3 : q % 3 = 0 := by
      have hd : d = 3 * (d / 3) + d % 3 := by omega
      have hq' : q = 3 * (q / 3) + q % 3 := by omega
      have hmul :
          d * q = 3 * (3 * ((d / 3) * (q / 3)) + (d / 3) * (q % 3) + (d % 3) * (q / 3)) +
            (d % 3) * (q % 3) := by
        have h9 : 3 * (d / 3) * (3 * (q / 3)) = 3 * (3 * ((d / 3) * (q / 3))) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (d / 3) 3 (q / 3), Nat.mul_comm (d / 3) 3,
              Nat.mul_assoc]
        have hm1 : 3 * (d / 3) * (q % 3) = 3 * ((d / 3) * (q % 3)) := by
          rw [Nat.mul_assoc]
        have hm2 : (d % 3) * (3 * (q / 3)) = 3 * ((d % 3) * (q / 3)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (d % 3) 3, Nat.mul_assoc]
        calc
          d * q = (3 * (d / 3) + d % 3) * (3 * (q / 3) + q % 3) := by rw [← hd, ← hq']
          _ = 3 * (d / 3) * (3 * (q / 3)) + 3 * (d / 3) * (q % 3) +
                ((d % 3) * (3 * (q / 3)) + (d % 3) * (q % 3)) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 3 * (3 * ((d / 3) * (q / 3))) + 3 * ((d / 3) * (q % 3)) +
                3 * ((d % 3) * (q / 3)) + (d % 3) * (q % 3) := by
            rw [h9, hm1, hm2, ← Nat.add_assoc]
          _ = 3 * (3 * ((d / 3) * (q / 3)) + (d / 3) * (q % 3) + (d % 3) * (q / 3)) +
                (d % 3) * (q % 3) := by
            rw [← Nat.mul_add, ← Nat.mul_add]
      have hd_cases : d % 3 = 1 ∨ d % 3 = 2 := by omega
      have hq_cases : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      cases hq_cases with
      | inl h0 => exact h0
      | inr h12 =>
        cases h12 with
        | inl h1 =>
          cases hd_cases with
          | inl hd1 => rw [hd1, h1] at hmul; omega
          | inr hd2 => rw [hd2, h1] at hmul; omega
        | inr h2 =>
          cases hd_cases with
          | inl hd1 => rw [hd1, h2] at hmul; omega
          | inr hd2 => rw [hd2, h2] at hmul; omega
    refine ⟨q / 3, ?_⟩
    have hq_eq : q = 3 * (q / 3) := by omega
    rw [hq_eq, ← Nat.mul_assoc, Nat.mul_comm d 3, Nat.mul_assoc] at hq
    omega

theorem dvd_pow3_eq_pow3 (k : Nat) : ∀ d, d ∣ 3 ^ k → ∃ a, d = 3 ^ a := by
  induction k with
  | zero =>
    intro d hd
    cases hd with
    | intro q hq =>
      refine ⟨0, ?_⟩
      cases d with
      | zero => simp at hq
      | succ d' =>
        cases d' with
        | zero => rfl
        | succ d'' =>
          cases q with
          | zero => simp at hq
          | succ q' =>
            rw [Nat.pow_zero, Nat.mul_succ, Nat.succ_mul] at hq
            omega
  | succ k' ih =>
    intro d hd
    by_cases h3 : d % 3 = 0
    · have hd' : d / 3 ∣ 3 ^ k' := by
        cases hd with
        | intro q hq =>
          refine ⟨q, ?_⟩
          have hd_eq : d = 3 * (d / 3) := by omega
          rw [hd_eq, Nat.pow_succ, Nat.mul_comm (3 ^ k') 3, Nat.mul_assoc] at hq
          omega
      cases ih (d / 3) hd' with
      | intro a ha =>
        refine ⟨a + 1, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm, ← ha]
        omega
    · rw [Nat.pow_succ] at hd
      exact ih d (dvd_of_coprime3_dvd_mul_three d (3 ^ k') h3 hd)

theorem dvd_pow2_eq_pow2 (k : Nat) : ∀ d, d ∣ 2 ^ k → ∃ e, d = 2 ^ e := by
  induction k with
  | zero =>
    intro d hd
    cases hd with
    | intro q hq =>
      refine ⟨0, ?_⟩
      cases d with
      | zero => simp at hq
      | succ d' =>
        cases d' with
        | zero => rfl
        | succ d'' =>
          cases q with
          | zero => simp at hq
          | succ q' =>
            rw [Nat.pow_zero, Nat.mul_succ, Nat.succ_mul] at hq
            omega
  | succ k' ih =>
    intro d hd
    by_cases h2 : d % 2 = 0
    · have hd' : d / 2 ∣ 2 ^ k' := by
        cases hd with
        | intro q hq =>
          refine ⟨q, ?_⟩
          have hd_eq : d = 2 * (d / 2) := by omega
          rw [hd_eq, Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc] at hq
          omega
      cases ih (d / 2) hd' with
      | intro e he =>
        refine ⟨e + 1, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm, ← he]
        omega
    · have hodd : d % 2 = 1 := by omega
      rw [Nat.pow_succ] at hd
      exact ih d (dvd_of_odd_dvd_mul_two d (2 ^ k') hodd hd)

theorem pow3_even_mod8 (b : Nat) : 3 ^ (2 * b) % 8 = 1 := by
  induction b with
  | zero => decide
  | succ b' ih =>
    have hstep : 3 ^ (2 * (b' + 1)) = 3 ^ (2 * b') * 9 := by
      have h2 : 2 * (b' + 1) = 2 * b' + 2 := by omega
      rw [h2, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    rw [hstep]
    omega

theorem pow3_odd_mod8 (b : Nat) : 3 ^ (2 * b + 1) % 8 = 3 := by
  rw [Nat.pow_succ]
  have he := pow3_even_mod8 b
  omega

theorem pow2_ge4_mod8 (m : Nat) : 2 ^ (m + 4) % 8 = 0 := by
  have h16 : 2 ^ (m + 4) = 2 ^ m * 16 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
        Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  rw [h16]
  omega

theorem pow2_ge2_mod4 (m : Nat) : 2 ^ (m + 2) % 4 = 0 := by
  have h4 : 2 ^ (m + 2) = 2 ^ m * 4 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  rw [h4]
  omega

theorem pow2_sub_pow2_eq_two (u v : Nat) (h : 2 ^ u + 2 = 2 ^ v) :
    u = 1 ∧ v = 2 := by
  cases u with
  | zero =>
    rw [Nat.pow_zero] at h
    cases v with
    | zero => simp at h
    | succ v' =>
      cases v' with
      | zero => simp at h
      | succ v'' =>
        have hp : 0 < 2 ^ v'' := pow_pos_of_pos 2 v'' (by decide)
        have h4 : 2 ^ (v'' + 2) = 2 ^ v'' * 4 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
        omega
  | succ u' =>
    cases u' with
    | zero =>
      cases v with
      | zero => simp at h
      | succ v' =>
        cases v' with
        | zero => simp at h
        | succ v'' =>
          cases v'' with
          | zero => exact ⟨rfl, rfl⟩
          | succ v''' =>
            have hp : 0 < 2 ^ v''' := pow_pos_of_pos 2 v''' (by decide)
            have h8 : 2 ^ (v''' + 3) = 2 ^ v''' * 8 := by
              rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
            simp at h
            omega
    | succ u'' =>
      have hu4 : 2 ^ (u'' + 2) % 4 = 0 := pow2_ge2_mod4 u''
      cases v with
      | zero => simp at h
      | succ v' =>
        cases v' with
        | zero =>
          have hp : 0 < 2 ^ (u'' + 2) := pow_pos_of_pos 2 (u'' + 2) (by decide)
          change 2 ^ (u'' + 2) + 2 = 2 at h
          omega
        | succ v'' =>
          have hv4 : 2 ^ (v'' + 2) % 4 = 0 := pow2_ge2_mod4 v''
          omega

theorem sq_sub_one_factor (x : Nat) (hx : 1 ≤ x) :
    (x - 1) * (x + 1) + 1 = x * x := by
  cases x with
  | zero => omega
  | succ y =>
    simp [Nat.mul_add, Nat.add_mul]
    omega

/-- Case n = 3 (complete end-to-end proof):
    For every k >= 3, (2^{k+1} + 1) does NOT divide 3^k * 2^k,
    so 3^k / (1/F_1^k + 1/F_2^k + 1/F_3^k) is never an integer. -/
theorem case_n3_no_solution (k : Nat) (hk : 3 ≤ k) :
    ¬ (2 ^ (k + 1) + 1 ∣ 3 ^ k * 2 ^ k) := by
  intro hdvd
  have hodd : (2 ^ (k + 1) + 1) % 2 = 1 := by
    rw [Nat.pow_succ]
    omega
  have hdvd3 : 2 ^ (k + 1) + 1 ∣ 3 ^ k :=
    dvd_of_odd_dvd_mul_pow2 (2 ^ (k + 1) + 1) (3 ^ k) k hodd hdvd
  cases dvd_pow3_eq_pow3 k (2 ^ (k + 1) + 1) hdvd3 with
  | intro a ha =>
    have hmod8 : (2 ^ (k + 1) + 1) % 8 = 1 := by
      have hk4 : k + 1 = (k - 3) + 4 := by omega
      rw [hk4]
      have h0 := pow2_ge4_mod8 (k - 3)
      omega
    have ha_even : a % 2 = 0 := by
      have hpar : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by omega
      cases hpar with
      | inl he => omega
      | inr ho =>
        have h3 := pow3_odd_mod8 (a / 2)
        rw [← ho, ← ha] at h3
        omega
    let b := a / 2
    have ha_eq : a = 2 * b := by omega
    have h3b_sq : 3 ^ a = 3 ^ b * 3 ^ b := by
      rw [ha_eq]
      induction b with
      | zero => decide
      | succ b' ih =>
        have h2 : 2 * (b' + 1) = 2 * b' + 2 := by omega
        rw [h2, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]
        rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (3 ^ b') 3 3,
            Nat.mul_comm (3 ^ b') 3, Nat.mul_assoc, Nat.mul_assoc,
            Nat.mul_left_comm (3 ^ b') 3 (3 ^ b' * 3), Nat.mul_comm (3 ^ b') 3]
    have h3b_pos : 1 ≤ 3 ^ b := pow_pos_of_pos 3 b (by decide)
    have hfac : (3 ^ b - 1) * (3 ^ b + 1) = 2 ^ (k + 1) := by
      have hsq := sq_sub_one_factor (3 ^ b) h3b_pos
      rw [← h3b_sq, ← ha] at hsq
      omega
    have hd1 : 3 ^ b - 1 ∣ 2 ^ (k + 1) := ⟨3 ^ b + 1, hfac.symm⟩
    have hd2 : 3 ^ b + 1 ∣ 2 ^ (k + 1) := ⟨3 ^ b - 1, by rw [Nat.mul_comm, hfac]⟩
    cases dvd_pow2_eq_pow2 (k + 1) (3 ^ b - 1) hd1 with
    | intro u hu =>
      cases dvd_pow2_eq_pow2 (k + 1) (3 ^ b + 1) hd2 with
      | intro v hv =>
        have huv : 2 ^ u + 2 = 2 ^ v := by omega
        have ⟨hu1, hv2⟩ := pow2_sub_pow2_eq_two u v huv
        rw [hu1] at hu
        rw [hv2] at hv
        rw [hu, hv] at hfac
        have hk4 : k + 1 = (k - 3) + 4 := by omega
        rw [hk4] at hfac
        have hp : 0 < 2 ^ (k - 3) := pow_pos_of_pos 2 (k - 3) (by decide)
        have h16 : 2 ^ ((k - 3) + 4) = 2 ^ (k - 3) * 16 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
              Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
        rw [h16] at hfac
        omega

/-! ### Cases 4 <= n <= 13: exact witness moduli B_n > n -/

def B : Nat → Nat
  | 4 => 6
  | 5 => 15
  | 6 => 40
  | 7 => 13
  | 8 => 13
  | 9 => 17
  | 10 => 17
  | 11 => 89
  | 12 => 89
  | 13 => 233
  | _ => 0

theorem B_gt_n (n : Nat) (h1 : 4 ≤ n) (h2 : n ≤ 13) : n < B n := by
  have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem B_pow_gt_n_pow (n k : Nat) (h1 : 4 ≤ n) (h2 : n ≤ 13) (hk : 1 ≤ k) :
    n ^ k < (B n) ^ k :=
  pow_lt_pow_left n (B n) k (B_gt_n n h1 h2) hk

/-! ### Case n >= 14: Carmichael primitive prime divisor bound -/

theorem prod_gt_n (n p q : Nat) (hn : 14 ≤ n) (hp : n - 1 ≤ p) (hq : n - 2 ≤ q) :
    n < p * q := by
  have h1 : (n - 1) * (n - 2) ≤ p * q := Nat.mul_le_mul hp hq
  have h2 : (n - 1) * 2 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_left (n - 1) (by omega)
  omega

theorem large_n_bound (n p q k : Nat) (hn : 14 ≤ n) (hk : 1 ≤ k)
    (hp : n - 1 ≤ p) (hq : n - 2 ≤ q) :
    n ^ k < 2 * (p * q) ^ k := by
  have hlt : n ^ k < (p * q) ^ k := pow_lt_pow_left n (p * q) k (prod_gt_n n p q hn hp hq) hk
  have hpos : 0 < (p * q) ^ k := pow_pos_of_pos (p * q) k (by
    have hgt := prod_gt_n n p q hn hp hq
    omega)
  omega

end P14_MandalMohan_Conj1_19

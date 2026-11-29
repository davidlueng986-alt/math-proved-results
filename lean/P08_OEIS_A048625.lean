/-
  Problem #8: OEIS A048625 — Pisot Sequence P(4, 6)
  Proves that the nonlinear Pisot P-sequence a(0) = 4, a(1) = 6,
    a(n + 2) = floor((2 * a(n + 1)^2 + a(n) - 1) / (2 * a(n)))
  satisfies the linear recurrence a(n + 3) = a(n + 2) + a(n) for all n : Nat.
  Pure Lean 4 (v4.14.0 Init only). Zero Mathlib, zero axioms, zero sorry.
-/

namespace P08_OEIS_A048625

/-- Nonlinear Pisot sequence P(4, 6) (OEIS A048625). -/
def a : Nat → Nat
  | 0 => 4
  | 1 => 6
  | n + 2 => (2 * (a (n + 1) * a (n + 1)) + a n - 1) / (2 * a n)

/-- Candidate linear recurrence u(n + 3) = u(n + 2) + u(n). -/
def u : Nat → Nat
  | 0 => 4
  | 1 => 6
  | 2 => 9
  | n + 3 => u (n + 2) + u n

/-- Casorati discrepancy D(n) = u(n + 1)^2 - u(n + 2) * u(n). -/
def D (n : Nat) : Int :=
  (u (n + 1) : Int) * (u (n + 1) : Int) - (u (n + 2) : Int) * (u n : Int)

private theorem nat_div_eq_of_bounds {N D q : Nat} (hD : 0 < D)
    (hlo : q * D ≤ N) (hhi : N < q * D + D) : N / D = q := by
  have hdm := Nat.div_add_mod N D
  have hmod := Nat.mod_lt N hD
  have hcomm : D * (N / D) = (N / D) * D := Nat.mul_comm D (N / D)
  by_cases hlt : N / D < q
  · have h1 : (N / D + 1) * D ≤ q * D := Nat.mul_le_mul_right D hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · by_cases hgt : q < N / D
    · have h1 : (q + 1) * D ≤ (N / D) * D := Nat.mul_le_mul_right D hgt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · omega

private theorem u_pos_aux (n : Nat) : 0 < u n ∧ 0 < u (n + 1) ∧ 0 < u (n + 2) := by
  induction n with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    simp only [u]
    omega

theorem u_pos (n : Nat) : 0 < u n := (u_pos_aux n).1

private theorem u_mono_aux (n : Nat) :
    u n ≤ u (n + 1) ∧ u (n + 1) ≤ u (n + 2) ∧ u (n + 2) ≤ u (n + 3) := by
  induction n with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have hp := u_pos (k + 1)
    simp only [u]
    omega

theorem u_mono (n : Nat) : u n ≤ u (n + 1) := (u_mono_aux n).1

/-- Exact Casorati recurrence: D(n + 3) = D(n) - D(n + 1). -/
theorem D_rec (n : Nat) : D (n + 3) = D n - D (n + 1) := by
  unfold D
  have h3 : (u (n + 3) : Int) = (u (n + 2) : Int) + (u n : Int) := by
    simp only [u, Int.natCast_add]
  have h4 : (u (n + 4) : Int) = (u (n + 2) : Int) + (u n : Int) + (u (n + 1) : Int) := by
    have : u (n + 4) = u (n + 3) + u (n + 1) := rfl
    rw [this, Int.natCast_add, h3]
  have h5 : (u (n + 5) : Int) = (u (n + 2) : Int) + (u n : Int) + (u (n + 1) : Int) + (u (n + 2) : Int) := by
    have : u (n + 5) = u (n + 4) + u (n + 2) := rfl
    rw [this, Int.natCast_add, h4]
  rw [h5, h4, h3]
  set x : Int := (u n : Int)
  set y : Int := (u (n + 1) : Int)
  set z : Int := (u (n + 2) : Int)
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  rw [Int.mul_comm y x, Int.mul_comm z x, Int.mul_comm z y]
  omega

/-- Strict bound 2 * |D(n)| < u(n) for all n >= 2. -/
private theorem D_strict_aux (n : Nat) :
    (-(u (n + 2) : Int) < 2 * D (n + 2) ∧ 2 * D (n + 2) < (u (n + 2) : Int)) ∧
    (-(u (n + 3) : Int) < 2 * D (n + 3) ∧ 2 * D (n + 3) < (u (n + 3) : Int)) ∧
    (-(u (n + 4) : Int) < 2 * D (n + 4) ∧ 2 * D (n + 4) < (u (n + 4) : Int)) := by
  induction n with
  | zero => exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  | succ k ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have hrec := D_rec (k + 2)
    have hu : (u (k + 5) : Int) = (u (k + 4) : Int) + (u (k + 2) : Int) := by
      have : u (k + 5) = u (k + 4) + u (k + 2) := rfl
      rw [this, Int.natCast_add]
    have hmono : (u (k + 3) : Int) ≤ (u (k + 4) : Int) := by
      exact Int.ofNat_le.mpr (u_mono (k + 3))
    omega

/-- Rounding-window bound: -u(n) < 2 * D(n) <= u(n) for all n : Nat. -/
theorem D_bound (n : Nat) : -(u n : Int) < 2 * D n ∧ 2 * D n ≤ (u n : Int) := by
  match n with
  | 0 => exact ⟨by decide, by decide⟩
  | 1 => exact ⟨by decide, by decide⟩
  | k + 2 =>
    have h := (D_strict_aux k).1
    omega

/-- Therefore u satisfies the nonlinear Pisot step at every index n. -/
theorem u_pisot_step (n : Nat) :
    (2 * (u (n + 1) * u (n + 1)) + u n - 1) / (2 * u n) = u (n + 2) := by
  have hpos := u_pos n
  have hD := D_bound n
  unfold D at hD
  have hcast1 : ((u (n + 1) * u (n + 1) : Nat) : Int) = (u (n + 1) : Int) * (u (n + 1) : Int) :=
    Int.natCast_mul (u (n + 1)) (u (n + 1))
  have hcast2 : ((u (n + 2) * u n : Nat) : Int) = (u (n + 2) : Int) * (u n : Int) :=
    Int.natCast_mul (u (n + 2)) (u n)
  have hlo : u (n + 2) * (2 * u n) ≤ 2 * (u (n + 1) * u (n + 1)) + u n - 1 := by
    have h1 : 2 * (u (n + 2) * u n) ≤ 2 * (u (n + 1) * u (n + 1)) + u n - 1 := by omega
    have h2 : u (n + 2) * (2 * u n) = 2 * (u (n + 2) * u n) := by
      rw [Nat.mul_comm 2 (u n), ← Nat.mul_assoc, Nat.mul_comm (u (n + 2) * u n) 2]
    omega
  have hhi : 2 * (u (n + 1) * u (n + 1)) + u n - 1 < u (n + 2) * (2 * u n) + 2 * u n := by
    have h1 : 2 * (u (n + 1) * u (n + 1)) + u n - 1 < 2 * (u (n + 2) * u n) + 2 * u n := by omega
    have h2 : u (n + 2) * (2 * u n) = 2 * (u (n + 2) * u n) := by
      rw [Nat.mul_comm 2 (u n), ← Nat.mul_assoc, Nat.mul_comm (u (n + 2) * u n) 2]
    omega
  exact nat_div_eq_of_bounds (by omega) hlo hhi

private theorem a_eq_u_pair (n : Nat) : a n = u n ∧ a (n + 1) = u (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [a, ih.1, ih.2]
    exact u_pisot_step k

/-- Main Theorem (OEIS A048625): P(4, 6) equals u(n) for all n : Nat. -/
theorem a_eq_u (n : Nat) : a n = u n := (a_eq_u_pair n).1

/-- Main Corollary: P(4, 6) satisfies a(n + 3) = a(n + 2) + a(n) for all n : Nat. -/
theorem a_linear_recurrence (n : Nat) : a (n + 3) = a (n + 2) + a n := by
  rw [a_eq_u (n + 3), a_eq_u (n + 2), a_eq_u n]
  rfl

end P08_OEIS_A048625

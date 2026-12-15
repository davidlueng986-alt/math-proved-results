/-
  Problem #13: OEIS A048587 — Pisot L-Sequence L(6, 10)
  Proves that a(0) = 6, a(1) = 10, a(n + 2) = ceil(a(n + 1)^2 / a(n))
    = floor((a(n + 1)^2 + a(n) - 1) / a(n))
  satisfies the 4th-order linear recurrence
    a(n + 4) = 3 * a(n + 3) - 3 * a(n + 2) + 2 * a(n + 1) - a(n)
  for all n : Nat, via w(n) = u(n) - 1, Casorati recurrence
  C(n + 4) = -C(n + 2) - C(n + 1) + C(n), and |C(n + 2)| < g(n + 1).
  Pure Lean 4 (v4.14.0 Init only). Zero Mathlib, zero axioms, zero sorry.
-/

namespace P13_OEIS_A048587

/-- Nonlinear Pisot L-sequence L(6, 10) (OEIS A048587). -/
def a : Nat → Nat
  | 0 => 6
  | 1 => 10
  | n + 2 => (a (n + 1) * a (n + 1) + a n - 1) / a n

/-- Shifted cubic sequence w(n) = u(n) - 1 satisfying w(n + 3) = 2 * w(n + 2) - w(n + 1) + w(n). -/
def w : Nat → Int
  | 0 => 5
  | 1 => 9
  | 2 => 16
  | n + 3 => 2 * w (n + 2) - w (n + 1) + w n

/-- Candidate linear sequence u(n) = w(n) + 1 (over Int). -/
def u (n : Nat) : Int := w n + 1

/-- First difference g(n) = w(n + 1) - w(n). -/
def g (n : Nat) : Int := w (n + 1) - w n

/-- Casorati sequence C(n) = w(n + 2) * w(n) - w(n + 1)^2. -/
def C (n : Nat) : Int := w (n + 2) * w n - w (n + 1) * w (n + 1)

/-- L-sequence discrepancy D(n) = u(n + 2) * u(n) - u(n + 1)^2. -/
def D (n : Nat) : Int := u (n + 2) * u n - u (n + 1) * u (n + 1)

private theorem mul_pair (a x b y : Int) : (a * x) * (b * y) = (a * b) * (x * y) := by
  calc (a * x) * (b * y)
      = a * (x * (b * y)) := Int.mul_assoc a x (b * y)
    _ = a * ((x * b) * y) := by rw [← Int.mul_assoc x b y]
    _ = a * ((b * x) * y) := by rw [Int.mul_comm x b]
    _ = a * (b * (x * y)) := by rw [Int.mul_assoc b x y]
    _ = (a * b) * (x * y) := (Int.mul_assoc a b (x * y)).symm

private theorem mul_lin3 (a1 b1 c1 a2 b2 c2 x y z : Int) :
    (a1 * x + b1 * y + c1 * z) * (a2 * x + b2 * y + c2 * z) =
      (a1 * a2) * (x * x) + (b1 * b2) * (y * y) + (c1 * c2) * (z * z)
      + (a1 * b2 + b1 * a2) * (x * y)
      + (a1 * c2 + c1 * a2) * (x * z)
      + (b1 * c2 + c1 * b2) * (y * z) := by
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add]
  rw [mul_pair a1 x a2 x, mul_pair a1 x b2 y, mul_pair a1 x c2 z,
      mul_pair b1 y a2 x, mul_pair b1 y b2 y, mul_pair b1 y c2 z,
      mul_pair c1 z a2 x, mul_pair c1 z b2 y, mul_pair c1 z c2 z]
  rw [Int.mul_comm y x, Int.mul_comm z x, Int.mul_comm z y]
  rw [Int.add_mul (a1 * b2) (b1 * a2) (x * y),
      Int.add_mul (a1 * c2) (c1 * a2) (x * z),
      Int.add_mul (b1 * c2) (c1 * b2) (y * z)]
  omega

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

theorem u_rec (n : Nat) :
    u (n + 4) = 3 * u (n + 3) - 3 * u (n + 2) + 2 * u (n + 1) - u n := by
  unfold u
  have h1 : w (n + 4) = 2 * w (n + 3) - w (n + 2) + w (n + 1) := rfl
  have h2 : w (n + 3) = 2 * w (n + 2) - w (n + 1) + w n := rfl
  omega

theorem g_rec (n : Nat) : g (n + 3) = 2 * g (n + 2) - g (n + 1) + g n := by
  unfold g
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have h1 : w (n + 4) = 2 * w (n + 3) - w (n + 2) + w (n + 1) := rfl
  have h2 : w (n + 3) = 2 * w (n + 2) - w (n + 1) + w n := rfl
  omega

private theorem g_pos_inc_aux (n : Nat) :
    (0 < g n ∧ g n ≤ g (n + 1)) ∧ (0 < g (n + 1) ∧ g (n + 1) ≤ g (n + 2)) := by
  induction n with
  | zero => exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec := g_rec k
    simp only [Nat.add_assoc, Nat.reduceAdd] at ih ⊢
    omega

theorem g_pos (n : Nat) : 0 < g n := (g_pos_inc_aux n).1.1

theorem g_mono (n : Nat) : g n ≤ g (n + 1) := (g_pos_inc_aux n).1.2

theorem g_sum_le (n : Nat) : g n + g (n + 1) + g (n + 2) ≤ g (n + 4) := by
  have h1 := g_rec (n + 1)
  have h2 := g_rec n
  have hp := g_pos n
  have hm := g_mono (n + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 hp hm ⊢
  omega

theorem g_le_w (n : Nat) : g n ≤ w n := by
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have hgp := g_pos k
    have hw : w (k + 3) = 2 * w (k + 2) - w (k + 1) + w k := rfl
    unfold g at hgp ⊢
    simp only [Nat.add_assoc, Nat.reduceAdd] at hgp hw ⊢
    omega

theorem w_pos (n : Nat) : 0 < w n := by
  have h1 := g_pos n
  have h2 := g_le_w n
  omega

theorem D_eq (n : Nat) : D (n + 1) = C (n + 1) + w n := by
  unfold D C u
  have hw : w (n + 3) = 2 * w (n + 2) - w (n + 1) + w n := rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at hw ⊢
  rw [hw]
  generalize (w (n + 1) : Int) = x
  generalize (w (n + 2) : Int) = y
  generalize (w n : Int) = t
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

/-- Cubic Casorati recurrence: C(n + 3) = C(n + 2) - 2 * C(n + 1) + C(n). -/
theorem C_rec3 (n : Nat) : C (n + 3) = C (n + 2) - 2 * C (n + 1) + C n := by
  unfold C
  have h3 : w (n + 3) = 1 * w n + (-1) * w (n + 1) + 2 * w (n + 2) := by
    have : w (n + 3) = 2 * w (n + 2) - w (n + 1) + w n := rfl
    omega
  have h4 : w (n + 4) = 2 * w n + (-1) * w (n + 1) + 3 * w (n + 2) := by
    have : w (n + 4) = 2 * w (n + 3) - w (n + 2) + w (n + 1) := rfl
    omega
  have h5 : w (n + 5) = 3 * w n + (-1) * w (n + 1) + 5 * w (n + 2) := by
    have : w (n + 5) = 2 * w (n + 4) - w (n + 3) + w (n + 2) := rfl
    omega
  simp only [Nat.add_assoc, Nat.reduceAdd] at h5 h4 h3 ⊢
  rw [h5, h4, h3]
  generalize (w n : Int) = x
  generalize (w (n + 1) : Int) = y
  generalize (w (n + 2) : Int) = z
  have e1 := mul_lin3 3 (-1) 5 1 (-1) 2 x y z
  have e2 := mul_lin3 2 (-1) 3 2 (-1) 3 x y z
  have e3 := mul_lin3 2 (-1) 3 0 0 1 x y z
  have e4 := mul_lin3 1 (-1) 2 1 (-1) 2 x y z
  have e5 := mul_lin3 1 (-1) 2 0 1 0 x y z
  have hz : 0 * x + 0 * y + 1 * z = z := by omega
  have hy : 0 * x + 1 * y + 0 * z = y := by omega
  rw [hz] at e3
  rw [hy] at e5
  rw [e1, e2, e3, e4, e5, Int.mul_comm z x]
  omega

/-- Derived 4-term Casorati recurrence: C(n + 4) = -C(n + 2) - C(n + 1) + C(n). -/
theorem C_rec4 (n : Nat) : C (n + 4) = -C (n + 2) - C (n + 1) + C n := by
  have h1 := C_rec3 (n + 1)
  have h2 := C_rec3 n
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 ⊢
  omega

/-- Strict Casorati bound: |C(n + 2)| < g(n + 1) for all n : Nat. -/
private theorem C_bound_aux (n : Nat) :
    (-g (n + 1) < C (n + 2) ∧ C (n + 2) < g (n + 1)) ∧
    (-g (n + 2) < C (n + 3) ∧ C (n + 3) < g (n + 2)) ∧
    (-g (n + 3) < C (n + 4) ∧ C (n + 4) < g (n + 3)) ∧
    (-g (n + 4) < C (n + 5) ∧ C (n + 5) < g (n + 4)) := by
  induction n with
  | zero =>
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
           ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  | succ k ih =>
    refine ⟨ih.2.1, ih.2.2.1, ih.2.2.2, ?_⟩
    have hrec := C_rec4 (k + 2)
    have hsum := g_sum_le (k + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at ih hrec hsum ⊢
    omega

theorem C_bound (n : Nat) : -g (n + 1) < C (n + 2) ∧ C (n + 2) < g (n + 1) :=
  (C_bound_aux n).1

/-- Exact ceiling-window bound: 0 <= D(n) < u(n) for all n : Nat. -/
theorem D_bound (n : Nat) : 0 ≤ D n ∧ D n < u n := by
  match n with
  | 0 => exact ⟨by decide, by decide⟩
  | 1 => exact ⟨by decide, by decide⟩
  | k + 2 =>
    have hDeq := D_eq (k + 1)
    have hC := C_bound k
    have hglw := g_le_w (k + 1)
    unfold g at hC hglw
    unfold u
    simp only [Nat.add_assoc, Nat.reduceAdd] at hDeq hC hglw ⊢
    omega

/-- Natural-number version of u(n). -/
def uNat (n : Nat) : Nat := (u n).toNat

theorem uNat_cast (n : Nat) : (uNat n : Int) = u n := by
  have hw := w_pos n
  unfold uNat u
  omega

/-- Therefore uNat satisfies the nonlinear L(6, 10) step at every index n. -/
theorem uNat_pisot_step (n : Nat) :
    (uNat (n + 1) * uNat (n + 1) + uNat n - 1) / uNat n = uNat (n + 2) := by
  have hupos : 0 < uNat n := by
    have := uNat_cast n
    have := w_pos n
    unfold u at *
    omega
  have hD := D_bound n
  unfold D at hD
  rw [← uNat_cast (n + 2), ← uNat_cast (n + 1), ← uNat_cast n] at hD
  have hcast1 : ((uNat (n + 1) * uNat (n + 1) : Nat) : Int) = (uNat (n + 1) : Int) * (uNat (n + 1) : Int) :=
    Int.natCast_mul (uNat (n + 1)) (uNat (n + 1))
  have hcast2 : ((uNat (n + 2) * uNat n : Nat) : Int) = (uNat (n + 2) : Int) * (uNat n : Int) :=
    Int.natCast_mul (uNat (n + 2)) (uNat n)
  have hlo : uNat (n + 2) * uNat n ≤ uNat (n + 1) * uNat (n + 1) + uNat n - 1 := by omega
  have hhi : uNat (n + 1) * uNat (n + 1) + uNat n - 1 < uNat (n + 2) * uNat n + uNat n := by omega
  exact nat_div_eq_of_bounds hupos hlo hhi

private theorem a_eq_uNat_pair (n : Nat) : a n = uNat n ∧ a (n + 1) = uNat (n + 1) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [a, ih.1, ih.2]
    exact uNat_pisot_step k

/-- Main Theorem (OEIS A048587): L(6, 10) equals uNat(n) for all n : Nat. -/
theorem a_eq_uNat (n : Nat) : a n = uNat n := (a_eq_uNat_pair n).1

/-- Main Corollary (Int form): a(n + 4) = 3a(n + 3) - 3a(n + 2) + 2a(n + 1) - a(n). -/
theorem a_linear_recurrence_int (n : Nat) :
    (a (n + 4) : Int) = 3 * (a (n + 3) : Int) - 3 * (a (n + 2) : Int) + 2 * (a (n + 1) : Int) - (a n : Int) := by
  rw [a_eq_uNat (n + 4), a_eq_uNat (n + 3), a_eq_uNat (n + 2), a_eq_uNat (n + 1), a_eq_uNat n]
  rw [uNat_cast, uNat_cast, uNat_cast, uNat_cast, uNat_cast]
  exact u_rec n

/-- Main Corollary (Nat addition form): a(n + 4) + 3a(n + 2) + a(n) = 3a(n + 3) + 2a(n + 1). -/
theorem a_linear_recurrence (n : Nat) :
    a (n + 4) + 3 * a (n + 2) + a n = 3 * a (n + 3) + 2 * a (n + 1) := by
  have h := a_linear_recurrence_int n
  omega

end P13_OEIS_A048587

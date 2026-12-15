/-
  Problem #9: OEIS A018917 — Generalized Pisot Sequence T(3, 5)
  Proves that a(0) = 3, a(1) = 5, a(n + 2) = floor((a(n + 1)^2 - 1) / a(n))
  satisfies a(n) = P(n + 13) - 4 for all n : Nat (where P is Padovan A000931),
  and hence a(n + 4) + a(n) = a(n + 3) + a(n + 2) (Barker's recurrence).
  Uses exact integer SOS Lyapunov form Q(x, y, z) and integer exponential bounds.
  Pure Lean 4 (v4.14.0 Init only). Zero Mathlib, zero axioms, zero sorry.
-/

namespace P09_OEIS_A018917

/-- Nonlinear generalized Pisot sequence T(3, 5) (OEIS A018917). -/
def a : Nat → Nat
  | 0 => 3
  | 1 => 5
  | n + 2 => (a (n + 1) * a (n + 1) - 1) / a n

/-- Padovan sequence A000931: P(0) = 1, P(1) = 0, P(2) = 0, P(n + 3) = P(n + 1) + P(n). -/
def P : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => P (n + 1) + P n

/-- Shifted Padovan sequence u(n) = P(n + 13), starting 7, 9, 12, 16, ... -/
def u (n : Nat) : Nat := P (n + 13)

/-- Candidate closed form b(n) = P(n + 13) - 4, starting 3, 5, 8, 12, ... -/
def b (n : Nat) : Nat := u n - 4

/-- Casorati sequence C(n) = u(n + 1)^2 - u(n + 2) * u(n) (shifted by 2 from paper C_{n+2}). -/
def C (n : Nat) : Int :=
  (u (n + 1) : Int) * (u (n + 1) : Int) - (u (n + 2) : Int) * (u n : Int)

/-- Second difference w(n) = u(n + 2) - 2 * u(n + 1) + u(n). -/
def w (n : Nat) : Int :=
  (u (n + 2) : Int) - 2 * (u (n + 1) : Int) + (u n : Int)

/-- Discrepancy D(n) = b(n + 1)^2 - b(n + 2) * b(n). -/
def D (n : Nat) : Int :=
  (b (n + 1) : Int) * (b (n + 1) : Int) - (b (n + 2) : Int) * (b n : Int)

/-- Margin sequence g(n) = u(n) - 8 * w(n). -/
def g (n : Nat) : Int :=
  (u n : Int) - 8 * w n

/-- Exact integer quadratic Lyapunov form Q(x, y, z). -/
def Q (x y z : Int) : Int :=
  5 * (x * x) + 3 * (y * y) + 4 * (z * z) + 2 * (x * y) - 6 * (x * z) - 4 * (y * z)

/-- Local integer power function with definitional step powZ a (k + 1) = a * powZ a k. -/
def powZ (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => a * powZ a k

private theorem powZ_pos {a : Int} (ha : 0 < a) (k : Nat) : 0 < powZ a k := by
  induction k with
  | zero => simp [powZ]
  | succ m ih => exact Int.mul_pos ha ih

private theorem powZ_mul (a b : Int) (k : Nat) : powZ (a * b) k = powZ a k * powZ b k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [powZ, ih]
    calc (a * b) * (powZ a m * powZ b m)
        = a * (b * (powZ a m * powZ b m)) := Int.mul_assoc a b _
      _ = a * ((b * powZ a m) * powZ b m) := by rw [← Int.mul_assoc b (powZ a m) (powZ b m)]
      _ = a * ((powZ a m * b) * powZ b m) := by rw [Int.mul_comm b (powZ a m)]
      _ = a * (powZ a m * (b * powZ b m)) := by rw [Int.mul_assoc (powZ a m) b (powZ b m)]
      _ = (a * powZ a m) * (b * powZ b m) := (Int.mul_assoc a (powZ a m) _).symm

private theorem int_mul_le_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ c * (b - a) := Int.mul_nonneg hc h1
  rw [Int.mul_sub] at h2
  omega

private theorem int_mul_le_right {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_le_left hc hab

private theorem powZ_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) :
    powZ a k ≤ powZ b k := by
  induction k with
  | zero => exact Int.le_refl 1
  | succ m ih =>
    simp only [powZ]
    have hbm : 0 ≤ powZ b m := by
      have hb : 0 ≤ b := by omega
      clear ih
      induction m with
      | zero => simp [powZ]
      | succ j ihj => exact Int.mul_nonneg hb ihj
    have h1 : a * powZ a m ≤ a * powZ b m := int_mul_le_left ha ih
    have h2 : a * powZ b m ≤ b * powZ b m := int_mul_le_right hbm hab
    omega

private theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -t := by omega
    have hsq := Int.mul_nonneg h' h'
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hsq
    exact hsq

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

theorem u_rec (n : Nat) : u (n + 3) = u (n + 1) + u n := by
  simp only [u]
  have h1 : n + 3 + 13 = (n + 13) + 3 := by omega
  have h2 : n + 1 + 13 = (n + 13) + 1 := by omega
  rw [h1, h2]
  rfl

private theorem u_ge_7_aux (n : Nat) : 7 ≤ u n ∧ 7 ≤ u (n + 1) ∧ 7 ≤ u (n + 2) := by
  induction n with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    rw [u_rec k]
    omega

theorem u_ge_7 (n : Nat) : 7 ≤ u n := (u_ge_7_aux n).1

theorem b_cast (n : Nat) : (b n : Int) = (u n : Int) - 4 := by
  have h7 := u_ge_7 n
  unfold b
  omega

theorem D_eq (n : Nat) : D n = C n + 4 * w n := by
  unfold D C w
  rw [b_cast (n + 1), b_cast (n + 2), b_cast n]
  generalize (u n : Int) = x
  generalize (u (n + 1) : Int) = y
  generalize (u (n + 2) : Int) = z
  simp only [Int.sub_mul, Int.mul_sub]
  omega

/-- Exact Casorati recurrence: C(n + 3) = -C(n + 2) + C(n). -/
theorem C_rec (n : Nat) : C (n + 3) = -C (n + 2) + C n := by
  unfold C
  have h3 : (u (n + 3) : Int) = 1 * (u n : Int) + 1 * (u (n + 1) : Int) + 0 * (u (n + 2) : Int) := by
    have := u_rec n
    omega
  have h4 : (u (n + 4) : Int) = 0 * (u n : Int) + 1 * (u (n + 1) : Int) + 1 * (u (n + 2) : Int) := by
    have h := u_rec (n + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h
    omega
  have h5 : (u (n + 5) : Int) = 1 * (u n : Int) + 1 * (u (n + 1) : Int) + 1 * (u (n + 2) : Int) := by
    have h1 := u_rec (n + 2)
    have h2 := u_rec n
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2
    omega
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [h5, h4, h3]
  generalize (u n : Int) = x
  generalize (u (n + 1) : Int) = y
  generalize (u (n + 2) : Int) = z
  have e1 := mul_lin3 0 1 1 0 1 1 x y z
  have e2 := mul_lin3 1 1 1 1 1 0 x y z
  have e3 := mul_lin3 1 1 0 1 1 0 x y z
  have e4 := mul_lin3 0 1 1 0 0 1 x y z
  have hz : (0 * x + 0 * y + 1 * z) = z := by omega
  rw [hz] at e4
  rw [e1, e2, e3, e4, Int.mul_comm z x]
  omega

theorem w_rec (n : Nat) : w (n + 3) = w (n + 1) + w n := by
  unfold w
  have h1 := u_rec (n + 2)
  have h2 := u_rec (n + 1)
  have h3 := u_rec n
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 ⊢
  omega

theorem g_rec (n : Nat) : g (n + 3) = g (n + 1) + g n := by
  unfold g
  have h1 := u_rec n
  have h2 := w_rec n
  omega

private theorem g_ge_4_aux (k : Nat) :
    4 ≤ g (k + 5) ∧ 4 ≤ g (k + 6) ∧ 4 ≤ g (k + 7) := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ m ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have hg := g_rec (m + 5)
    simp only [Nat.add_assoc, Nat.reduceAdd] at ih hg ⊢
    omega

theorem g_ge_4 (k : Nat) : 4 ≤ g (k + 5) := (g_ge_4_aux k).1

/-- Exact SOS lower bound: 21 * x^2 <= 8 * Q(x, y, z). -/
theorem Q_lower (x y z : Int) : 21 * (x * x) ≤ 8 * Q x y z := by
  have h1 := int_sq_nonneg ((-3) * x + (-2) * y + 4 * z)
  have h2 := int_sq_nonneg ((-1) * x + 4 * y + 0 * z)
  have e1 := mul_lin3 (-3) (-2) 4 (-3) (-2) 4 x y z
  have e2 := mul_lin3 (-1) 4 0 (-1) 4 0 x y z
  unfold Q
  omega

/-- Exact SOS contraction step: 2 * Q(-x + z, x, y) <= 3 * Q(x, y, z). -/
theorem Q_step (x y z : Int) : 2 * Q (-x + z) x y ≤ 3 * Q x y z := by
  have h1 := int_sq_nonneg (3 * x + 1 * y + (-1) * z)
  have h2 := int_sq_nonneg (0 * x + 2 * y + 1 * z)
  have h3 := int_sq_nonneg z
  have e1 := mul_lin3 3 1 (-1) 3 1 (-1) x y z
  have e2 := mul_lin3 0 2 1 0 2 1 x y z
  have e3 := mul_lin3 (-1) 0 1 (-1) 0 1 x y z
  have hnx : (-1) * x + 0 * y + 1 * z = -x + z := by omega
  rw [hnx] at e3
  unfold Q
  rw [e3]
  rw [Int.add_mul (-x) z x, Int.add_mul (-x) z y]
  rw [Int.neg_mul x x, Int.neg_mul x y, Int.mul_comm z x, Int.mul_comm z y]
  omega

/-- Exponential upper bound on Q(C(k+8), C(k+7), C(k+6)). -/
theorem Q_bound (k : Nat) :
    powZ 2 k * Q (C (k + 8)) (C (k + 7)) (C (k + 6)) ≤ powZ 3 k * 939 := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hstep := Q_step (C (m + 8)) (C (m + 7)) (C (m + 6))
    have hcrec : C (m + 9) = -C (m + 8) + C (m + 6) := C_rec (m + 6)
    have h2pos : 0 ≤ powZ 2 m := Int.le_of_lt (powZ_pos (by decide) m)
    have h1 : powZ 2 m * (2 * Q (C (m + 9)) (C (m + 8)) (C (m + 7))) ≤
              powZ 2 m * (3 * Q (C (m + 8)) (C (m + 7)) (C (m + 6))) := by
      rw [hcrec]
      exact int_mul_le_left h2pos hstep
    have h2 : 3 * (powZ 2 m * Q (C (m + 8)) (C (m + 7)) (C (m + 6))) ≤ 3 * (powZ 3 m * 939) :=
      int_mul_le_left (by decide) ih
    simp only [powZ]
    have lhs_eq : 2 * powZ 2 m * Q (C (m + 9)) (C (m + 8)) (C (m + 7)) =
                  powZ 2 m * (2 * Q (C (m + 9)) (C (m + 8)) (C (m + 7))) := by
      rw [Int.mul_comm 2 (powZ 2 m), Int.mul_assoc]
    have mid_eq : powZ 2 m * (3 * Q (C (m + 8)) (C (m + 7)) (C (m + 6))) =
                  3 * (powZ 2 m * Q (C (m + 8)) (C (m + 7)) (C (m + 6))) := by
      rw [← Int.mul_assoc, Int.mul_comm (powZ 2 m) 3, Int.mul_assoc]
    have rhs_eq : 3 * powZ 3 m * 939 = 3 * (powZ 3 m * 939) := Int.mul_assoc 3 (powZ 3 m) 939
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

/-- Exponential lower bound on w(k + 8): 6 * 13^k <= 10^k * w(k + 8). -/
private theorem w_lower_aux (k : Nat) :
    6 * powZ 13 k ≤ powZ 10 k * w (k + 8) ∧
    6 * powZ 13 (k + 1) ≤ powZ 10 (k + 1) * w (k + 9) ∧
    6 * powZ 13 (k + 2) ≤ powZ 10 (k + 2) * w (k + 10) := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ m ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have hw : w (m + 11) = w (m + 9) + w (m + 8) := w_rec (m + 8)
    have h10_3 : powZ 10 (m + 3) = 1000 * powZ 10 m := by
      simp only [powZ]; omega
    have h10_1 : powZ 10 (m + 1) = 10 * powZ 10 m := rfl
    have h13_3 : powZ 13 (m + 3) = 2197 * powZ 13 m := by
      simp only [powZ]; omega
    have h13_1 : powZ 13 (m + 1) = 13 * powZ 13 m := rfl
    have h13pos : 0 < powZ 13 m := powZ_pos (by decide) m
    have hA : 6 * powZ 13 m ≤ powZ 10 m * w (m + 8) := ih.1
    have hB : 6 * (13 * powZ 13 m) ≤ (10 * powZ 10 m) * w (m + 9) := ih.2.1
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rw [hw, h10_3, h13_3, Int.mul_add]
    have hB' : 100 * (6 * (13 * powZ 13 m)) ≤ 100 * ((10 * powZ 10 m) * w (m + 9)) :=
      int_mul_le_left (by decide) hB
    have hA' : 1000 * (6 * powZ 13 m) ≤ 1000 * (powZ 10 m * w (m + 8)) :=
      int_mul_le_left (by decide) hA
    have e1 : 1000 * powZ 10 m * w (m + 9) = 100 * ((10 * powZ 10 m) * w (m + 9)) := by
      rw [← Int.mul_assoc 100 (10 * powZ 10 m), ← Int.mul_assoc 100 10 (powZ 10 m)]; rfl
    have e2 : 1000 * powZ 10 m * w (m + 8) = 1000 * (powZ 10 m * w (m + 8)) :=
      Int.mul_assoc 1000 (powZ 10 m) (w (m + 8))
    omega

theorem w_lower (k : Nat) : 6 * powZ 13 k ≤ powZ 10 k * w (k + 8) := (w_lower_aux k).1

/-- Strict domination: -4 * w(k + 8) < C(k + 8) < 4 * w(k + 8) for all k : Nat. -/
theorem C_dominated (k : Nat) :
    -(4 * w (k + 8)) < C (k + 8) ∧ C (k + 8) < 4 * w (k + 8) := by
  have h10pos : 0 < powZ 10 k := powZ_pos (by decide) k
  have h13pos : 0 < powZ 13 k := powZ_pos (by decide) k
  have h2pos : 0 < powZ 2 k := powZ_pos (by decide) k
  have hw := w_lower k
  have hw_pos : 0 < w (k + 8) := by
    by_cases hpos : 0 < w (k + 8)
    · exact hpos
    · have hle' : w (k + 8) ≤ 0 := by omega
      have hmul : powZ 10 k * w (k + 8) ≤ powZ 10 k * 0 := int_mul_le_left (Int.le_of_lt h10pos) hle'
      rw [Int.mul_zero] at hmul
      omega
  have hQlow := Q_lower (C (k + 8)) (C (k + 7)) (C (k + 6))
  have hQbd := Q_bound k
  have hC1 : powZ 2 k * (21 * (C (k + 8) * C (k + 8))) ≤ powZ 2 k * (8 * Q (C (k + 8)) (C (k + 7)) (C (k + 6))) :=
    int_mul_le_left (Int.le_of_lt h2pos) hQlow
  have hC2 : 8 * (powZ 2 k * Q (C (k + 8)) (C (k + 7)) (C (k + 6))) ≤ 8 * (powZ 3 k * 939) :=
    int_mul_le_left (by decide) hQbd
  have hC_step : 21 * (powZ 2 k * (C (k + 8) * C (k + 8))) ≤ 7512 * powZ 3 k := by
    have e1 : 21 * (powZ 2 k * (C (k + 8) * C (k + 8))) = powZ 2 k * (21 * (C (k + 8) * C (k + 8))) := by
      rw [← Int.mul_assoc, Int.mul_comm 21 (powZ 2 k), Int.mul_assoc]
    have e2 : powZ 2 k * (8 * Q (C (k + 8)) (C (k + 7)) (C (k + 6))) =
              8 * (powZ 2 k * Q (C (k + 8)) (C (k + 7)) (C (k + 6))) := by
      rw [← Int.mul_assoc, Int.mul_comm (powZ 2 k) 8, Int.mul_assoc]
    have e3 : 8 * (powZ 3 k * 939) = 7512 * powZ 3 k := by
      rw [Int.mul_comm (powZ 3 k) 939, ← Int.mul_assoc]; rfl
    omega
  have h100pos : 0 < powZ 100 k := powZ_pos (by decide) k
  have hC_full : powZ 100 k * (21 * (powZ 2 k * (C (k + 8) * C (k + 8)))) ≤
                 7512 * powZ 300 k := by
    have hmul := int_mul_le_left (Int.le_of_lt h100pos) hC_step
    have e : powZ 100 k * (7512 * powZ 3 k) = 7512 * powZ 300 k := by
      have hp : powZ 300 k = powZ 100 k * powZ 3 k := powZ_mul 100 3 k
      rw [hp, ← Int.mul_assoc, Int.mul_comm (powZ 100 k) 7512, Int.mul_assoc]
    omega
  have hW4 : 24 * powZ 13 k ≤ powZ 10 k * (4 * w (k + 8)) := by
    have h4 := int_mul_le_left (by decide : (0 : Int) ≤ 4) hw
    have e : 4 * (powZ 10 k * w (k + 8)) = powZ 10 k * (4 * w (k + 8)) := by
      rw [← Int.mul_assoc, Int.mul_comm 4 (powZ 10 k), Int.mul_assoc]
    omega
  have hWsq : (24 * powZ 13 k) * (24 * powZ 13 k) ≤
              (powZ 10 k * (4 * w (k + 8))) * (powZ 10 k * (4 * w (k + 8))) := by
    have hnonneg : 0 ≤ 24 * powZ 13 k := by omega
    have hnonneg2 : 0 ≤ powZ 10 k * (4 * w (k + 8)) := by omega
    have m1 := int_mul_le_left hnonneg hW4
    have m2 := int_mul_le_right hnonneg2 hW4
    omega
  have h100eq : powZ 100 k = powZ 10 k * powZ 10 k := powZ_mul 10 10 k
  have h169eq : powZ 169 k = powZ 13 k * powZ 13 k := powZ_mul 13 13 k
  have h338eq : powZ 338 k = powZ 2 k * powZ 169 k := powZ_mul 2 169 k
  have hWsq' : 576 * powZ 169 k ≤ powZ 100 k * ((4 * w (k + 8)) * (4 * w (k + 8))) := by
    rw [mul_pair 24 (powZ 13 k) 24 (powZ 13 k), ← h169eq] at hWsq
    rw [mul_pair (powZ 10 k) (4 * w (k + 8)) (powZ 10 k) (4 * w (k + 8)), ← h100eq] at hWsq
    exact hWsq
  have hW_full : 12096 * powZ 338 k ≤
                 powZ 100 k * (21 * (powZ 2 k * ((4 * w (k + 8)) * (4 * w (k + 8))))) := by
    have hmul := int_mul_le_left (by omega : 0 ≤ 21 * powZ 2 k) hWsq'
    have eL : (21 * powZ 2 k) * (576 * powZ 169 k) = 12096 * powZ 338 k := by
      rw [mul_pair 21 (powZ 2 k) 576 (powZ 169 k), ← h338eq]; rfl
    have eR : (21 * powZ 2 k) * (powZ 100 k * ((4 * w (k + 8)) * (4 * w (k + 8)))) =
              powZ 100 k * (21 * (powZ 2 k * ((4 * w (k + 8)) * (4 * w (k + 8))))) := by
      calc (21 * powZ 2 k) * (powZ 100 k * ((4 * w (k + 8)) * (4 * w (k + 8))))
          = powZ 100 k * ((21 * powZ 2 k) * ((4 * w (k + 8)) * (4 * w (k + 8)))) := by
            rw [← Int.mul_assoc, Int.mul_comm (21 * powZ 2 k) (powZ 100 k), Int.mul_assoc]
        _ = powZ 100 k * (21 * (powZ 2 k * ((4 * w (k + 8)) * (4 * w (k + 8))))) := by
            rw [Int.mul_assoc 21 (powZ 2 k)]
    omega
  have h300_pos : 0 < powZ 300 k := powZ_pos (by decide) k
  have h300_le : powZ 300 k ≤ powZ 338 k := powZ_mono (by decide) (by decide) k
  have hstrict : powZ 100 k * (21 * (powZ 2 k * (C (k + 8) * C (k + 8)))) <
                 powZ 100 k * (21 * (powZ 2 k * ((4 * w (k + 8)) * (4 * w (k + 8))))) := by
    omega
  have hsq_lt : C (k + 8) * C (k + 8) < (4 * w (k + 8)) * (4 * w (k + 8)) := by
    by_cases hlt : C (k + 8) * C (k + 8) < (4 * w (k + 8)) * (4 * w (k + 8))
    · exact hlt
    · have hge' : (4 * w (k + 8)) * (4 * w (k + 8)) ≤ C (k + 8) * C (k + 8) := by omega
      have m1 := int_mul_le_left (Int.le_of_lt h2pos) hge'
      have m2 := int_mul_le_left (by decide : (0 : Int) ≤ 21) m1
      have m3 := int_mul_le_left (Int.le_of_lt h100pos) m2
      omega
  constructor
  · by_cases hlt : -(4 * w (k + 8)) < C (k + 8)
    · exact hlt
    · have hle' : 4 * w (k + 8) ≤ -C (k + 8) := by omega
      have hnonneg : 0 ≤ 4 * w (k + 8) := by omega
      have h1 := int_mul_le_left hnonneg hle'
      have h2 := int_mul_le_right (by omega : 0 ≤ -C (k + 8)) hle'
      have hneg : (-C (k + 8)) * (-C (k + 8)) = C (k + 8) * C (k + 8) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  · by_cases hlt : C (k + 8) < 4 * w (k + 8)
    · exact hlt
    · have hge' : 4 * w (k + 8) ≤ C (k + 8) := by omega
      have hnonneg : 0 ≤ 4 * w (k + 8) := by omega
      have h1 := int_mul_le_left hnonneg hge'
      have h2 := int_mul_le_right (by omega : 0 ≤ C (k + 8)) hge'
      omega

/-- Discrepancy window 0 < D(n) <= b(n) for all n : Nat. -/
theorem D_bound (n : Nat) : 0 < D n ∧ D n ≤ (b n : Int) := by
  match n with
  | 0 => exact ⟨by decide, by decide⟩
  | 1 => exact ⟨by decide, by decide⟩
  | 2 => exact ⟨by decide, by decide⟩
  | 3 => exact ⟨by decide, by decide⟩
  | 4 => exact ⟨by decide, by decide⟩
  | 5 => exact ⟨by decide, by decide⟩
  | 6 => exact ⟨by decide, by decide⟩
  | 7 => exact ⟨by decide, by decide⟩
  | k + 8 =>
    have hDeq := D_eq (k + 8)
    have hC := C_dominated k
    have hg : 4 ≤ g (k + 8) := g_ge_4 (k + 3)
    have hbc := b_cast (k + 8)
    unfold g at hg
    omega

/-- Therefore b satisfies the nonlinear T(3, 5) step at every index n. -/
theorem b_pisot_step (n : Nat) :
    (b (n + 1) * b (n + 1) - 1) / b n = b (n + 2) := by
  have hbpos : 0 < b n := by
    have := u_ge_7 n
    unfold b
    omega
  have hD := D_bound n
  unfold D at hD
  have hcast1 : ((b (n + 1) * b (n + 1) : Nat) : Int) = (b (n + 1) : Int) * (b (n + 1) : Int) :=
    Int.natCast_mul (b (n + 1)) (b (n + 1))
  have hcast2 : ((b (n + 2) * b n : Nat) : Int) = (b (n + 2) : Int) * (b n : Int) :=
    Int.natCast_mul (b (n + 2)) (b n)
  have hlo : b (n + 2) * b n ≤ b (n + 1) * b (n + 1) - 1 := by omega
  have hhi : b (n + 1) * b (n + 1) - 1 < b (n + 2) * b n + b n := by omega
  exact nat_div_eq_of_bounds hbpos hlo hhi

private theorem a_eq_b_pair (n : Nat) : a n = b n ∧ a (n + 1) = b (n + 1) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [a, ih.1, ih.2]
    exact b_pisot_step k

/-- Main Theorem (OEIS A018917): T(3, 5) equals P(n + 13) - 4 for all n : Nat. -/
theorem a_eq_padovan_minus_4 (n : Nat) : a n = P (n + 13) - 4 := (a_eq_b_pair n).1

/-- Corollary (Barker's Conjecture): a(n + 4) + a(n) = a(n + 3) + a(n + 2) for all n : Nat. -/
theorem barker_recurrence (n : Nat) : a (n + 4) + a n = a (n + 3) + a (n + 2) := by
  rw [a_eq_padovan_minus_4 (n + 4), a_eq_padovan_minus_4 (n + 3),
      a_eq_padovan_minus_4 (n + 2), a_eq_padovan_minus_4 n]
  change b (n + 4) + b n = b (n + 3) + b (n + 2)
  have h1 := u_rec (n + 1)
  have h2 := u_rec n
  have g0 := u_ge_7 n
  have g2 := u_ge_7 (n + 2)
  have g3 := u_ge_7 (n + 3)
  have g4 := u_ge_7 (n + 4)
  unfold b
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

end P09_OEIS_A018917

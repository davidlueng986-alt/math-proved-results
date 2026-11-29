/-
  Problem #17: Grid Traffic Anomaly — Gil, Liang, Odetola, & Weiner (arXiv:2609.01562v1)
  Source: https://arxiv.org/abs/2609.01562
  Pure Lean 4 (v4.14.0, Init only — zero Mathlib imports, zero `sorry`).
-/

namespace P17_GridTraffic_Anomaly

/-- Standard Pascal binomial coefficient C(n, k) in pure Lean 4 Init. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp [choose, ih]
    have h0 : ∀ m, choose m (m + 1) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ihm => simp [choose, ihm]
    have h1 : ∀ a b, a < b → choose a b = 0 := by
      intro a
      induction a with
      | zero =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' => rfl
      | succ a' iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp [choose, iha b' (by omega), iha (b' + 1) (by omega)]
    rw [h1 n' (n' + 1) (by omega)]

theorem choose_eq_zero_of_lt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp [choose, ih k' (by omega), ih (k' + 1) (by omega)]

theorem choose_symm (n : Nat) : ∀ k, k ≤ n → choose n k = choose n (n - k) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    rfl
  | succ n' ih =>
    intro k hk
    cases k with
    | zero =>
      simp [choose, choose_self]
    | succ k' =>
      by_cases heq : k' = n'
      · subst heq
        simp [choose_self, choose]
      · have hlt : k' < n' := by omega
        have hsub : n' + 1 - (k' + 1) = (n' - (k' + 1)) + 1 := by omega
        have hsub2 : n' - (k' + 1) + 1 = n' - k' := by omega
        rw [hsub]
        simp only [choose]
        rw [ih k' (by omega), ih (k' + 1) (by omega), hsub2, Nat.add_comm]

/-- Absorption identity: (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k). -/
theorem choose_absorption (n : Nat) :
    ∀ k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => decide
    | succ k' => simp [choose]
  | succ n' ih =>
    intro k
    cases k with
    | zero =>
      simp [choose]
      have h1 : ∀ m, choose m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp [choose, ihm]
          omega
      rw [h1 (n' + 1)]
      omega
    | succ k' =>
      simp only [choose]
      rw [Nat.mul_add]
      have ha : (k' + 1) * choose (n' + 1) (k' + 1) = (n' + 1) * choose n' k' := ih k'
      have hb : (k' + 2) * choose (n' + 1) (k' + 2) = (n' + 1) * choose n' (k' + 1) := ih (k' + 1)
      have hc : (k' + 2) * choose (n' + 1) (k' + 1) =
          (k' + 1) * choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hc, ha, hb]
      rw [Nat.mul_add (n' + 2), Nat.add_mul (n' + 1) 1, Nat.one_mul,
          Nat.add_mul (n' + 1) 1, Nat.one_mul]
      simp only [choose]
      omega

/-- Complementary absorption identity: (m + 1 - j) * C(m + 1, j) = (m + 1) * C(m, j). -/
theorem choose_absorption_compl (m j : Nat) (hj : j ≤ m + 1) :
    (m + 1 - j) * choose (m + 1) j = (m + 1) * choose m j := by
  by_cases heq : j = m + 1
  · subst heq
    rw [choose_eq_zero_of_lt m (m + 1) (by omega)]
    omega
  · have hjm : j ≤ m := by omega
    rw [choose_symm (m + 1) j hj, choose_symm m j hjm]
    have hsub : m + 1 - j = (m - j) + 1 := by omega
    rw [hsub]
    exact choose_absorption m (m - j)

/-- Exact L(n) = 2 * C(2n - 2, n - 1) - C(2n - 1, n - 1) for n = m + 1. -/
def L_shift (m : Nat) : Nat :=
  2 * choose (2 * m) m - choose (2 * m + 1) m

/-- Exact R(n, c) = (2 * C(n - 2, c - 1) - C(n - 1, c - 1)) * C(n, c) for n = m + 2, c = j + 1. -/
def R_shift (m j : Nat) : Nat :=
  (2 * choose m j - choose (m + 1) j) * choose (m + 2) (j + 1)

/-- Catalan identity: (m + 1) * L(m + 1) = C(2m, m). -/
theorem L_catalan_identity (m : Nat) :
    (m + 1) * L_shift m = choose (2 * m) m := by
  have habs := choose_absorption (2 * m) m
  have hsym : choose (2 * m + 1) (m + 1) = choose (2 * m + 1) m := by
    rw [choose_symm (2 * m + 1) (m + 1) (by omega)]
    have hsub : 2 * m + 1 - (m + 1) = m := by omega
    rw [hsub]
  rw [hsym] at habs
  have hle : choose (2 * m + 1) m ≤ 2 * choose (2 * m) m := by
    have hmul : (m + 1) * choose (2 * m + 1) m ≤ (m + 1) * (2 * choose (2 * m) m) := by
      rw [habs]
      have h2m : (m + 1) * (2 * choose (2 * m) m) = (2 * m + 2) * choose (2 * m) m := by
        rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) 2]
        have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h2]
      rw [h2m]
      exact Nat.mul_le_mul_right (choose (2 * m) m) (by omega)
    by_cases hgt : 2 * choose (2 * m) m < choose (2 * m + 1) m
    · have hlt : (m + 1) * (2 * choose (2 * m) m) < (m + 1) * choose (2 * m + 1) m := by
        rw [Nat.mul_comm (m + 1), Nat.mul_comm (m + 1)]
        have hpos : 0 < m + 1 := by omega
        have hmul_lt : ∀ a b c, a < b → 0 < c → a * c < b * c := by
          intro a b c h1 h2
          cases c with
          | zero => omega
          | succ c' =>
            induction c' with
            | zero => rw [Nat.mul_one, Nat.mul_one]; exact h1
            | succ c'' ihc => rw [Nat.mul_succ, Nat.mul_succ]; omega
        exact hmul_lt _ _ _ hgt hpos
      omega
    · omega
  unfold L_shift
  have hsplit : 2 * choose (2 * m) m = (2 * choose (2 * m) m - choose (2 * m + 1) m) + choose (2 * m + 1) m := by
    omega
  have hexp : (m + 1) * (2 * choose (2 * m) m) =
      (m + 1) * (2 * choose (2 * m) m - choose (2 * m + 1) m) + (m + 1) * choose (2 * m + 1) m := by
    conv => lhs; rw [hsplit]
    rw [Nat.mul_add]
  have h2m : (m + 1) * (2 * choose (2 * m) m) = (2 * m + 1) * choose (2 * m) m + choose (2 * m) m := by
    rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) 2]
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, Nat.add_mul, Nat.one_mul]
  rw [habs] at hexp
  omega

/-- Exact binomial equivalence identity for R(n, c):
    (n - 1) * R(n, c) = (n - 2c + 1) * C(n - 1, c - 1) * C(n, c),
    written with n = m + 2, c = j + 1 and 2 * j <= m + 1. -/
theorem R_binomial_equivalence (m j : Nat) (hj : 2 * j ≤ m + 1) :
    (m + 1) * R_shift m j =
    (m + 1 - 2 * j) * choose (m + 1) j * choose (m + 2) (j + 1) := by
  have habs := choose_absorption_compl m j (by omega)
  have h2abs : (m + 1) * (2 * choose m j) =
      (m + 1 - 2 * j) * choose (m + 1) j + (m + 1) * choose (m + 1) j := by
    have h1 : (m + 1) * (2 * choose m j) = 2 * ((m + 1) * choose m j) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) 2, Nat.mul_assoc]
    rw [h1, ← habs, ← Nat.mul_assoc]
    have hcoeff : 2 * (m + 1 - j) = (m + 1 - 2 * j) + (m + 1) := by omega
    rw [hcoeff, Nat.add_mul]
  have hle : choose (m + 1) j ≤ 2 * choose m j := by
    by_cases hgt : 2 * choose m j < choose (m + 1) j
    · have hmul_lt : ∀ a b c, a < b → 0 < c → c * a < c * b := by
        intro a b c h1 h2
        rw [Nat.mul_comm c a, Nat.mul_comm c b]
        cases c with
        | zero => omega
        | succ c' =>
          induction c' with
          | zero => rw [Nat.mul_one, Nat.mul_one]; exact h1
          | succ c'' ihc => rw [Nat.mul_succ, Nat.mul_succ]; omega
      have hlt := hmul_lt (2 * choose m j) (choose (m + 1) j) (m + 1) hgt (by omega)
      omega
    · omega
  have hinner : (m + 1) * (2 * choose m j - choose (m + 1) j) =
      (m + 1 - 2 * j) * choose (m + 1) j := by
    have hsplit : 2 * choose m j = (2 * choose m j - choose (m + 1) j) + choose (m + 1) j := by
      omega
    have hexp : (m + 1) * (2 * choose m j) =
        (m + 1) * (2 * choose m j - choose (m + 1) j) + (m + 1) * choose (m + 1) j := by
      conv => lhs; rw [hsplit]
      rw [Nat.mul_add]
    omega
  unfold R_shift
  rw [← Nat.mul_assoc, hinner]

/-- Exact rational certification constant for n >= 2000:
    173869955372723200 / 174167507474737777 < 1. -/
theorem cert_constant_lt_one :
    173869955372723200 < 174167507474737777 := by
  decide

/-- Cross-multiplied certification implication:
    if R(n, c) / L(n) < 173869955372723200 / 174167507474737777, then R(n, c) < L(n). -/
theorem cert_implies_R_lt_L (R_val L_val : Nat)
    (h_cert : R_val * 174167507474737777 < 173869955372723200 * L_val) :
    R_val < L_val := by
  omega

/-! ### Exact kernel verification of sharpness at n = 495, c = 240 and n = 496 -/

/-- Linear-time exact binomial evaluator C(n, k) for kernel verification at large n. -/
def fastChooseAux (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | i + 1, j, acc => fastChooseAux n i (j + 1) (acc * (n - j) / (j + 1))

def fastChoose (n k : Nat) : Nat :=
  if k > n then 0 else fastChooseAux n k 0 1

def L_fast (n : Nat) : Nat :=
  2 * fastChoose (2 * n - 2) (n - 1) - fastChoose (2 * n - 1) (n - 1)

def R_fast (n c : Nat) : Nat :=
  (2 * fastChoose (n - 2) (c - 1) - fastChoose (n - 1) (c - 1)) * fastChoose n c

/-- Sharpness witness at n = 495, c = 240: R(495, 240) > L(495). -/
theorem sharpness_n495_c240 : L_fast 495 < R_fast 495 240 := by
  decide

/-- Boundary transition at n = 496: R(496, c) < L(496) at c = 240, 241, 242. -/
theorem transition_n496_c240 : R_fast 496 240 < L_fast 496 := by
  decide

theorem transition_n496_c241 : R_fast 496 241 < L_fast 496 := by
  decide

theorem transition_n496_c242 : R_fast 496 242 < L_fast 496 := by
  decide

end P17_GridTraffic_Anomaly

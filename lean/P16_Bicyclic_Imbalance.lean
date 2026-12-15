-- Pure Lean 4.14.0 Init (no Mathlib, no axioms, no sorry)
-- Problem P16: Bicyclic Graph Conjecture (Kozerenko & Serdiuk 2023)
-- Core arithmetic & structural engine:
--   1. Parity lemma (sum of edge imbalances is always even)
--   2. Leaf-Count Erdős-Gallai criterion
--   3. Small-Δ graphicness bounds (Δ = 3, 4, 5)
--   4. 2-core excess inequality (t - 1)(Δ - 2) <= 3
--   5. Non-graphicness of M_{G_0} = {2, 2, 0^5}

namespace P16

/-! ### Part 1: Parity Lemma -/

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

theorem absDiff_mod_two (a b : Nat) : absDiff a b % 2 = (a + b) % 2 := by
  unfold absDiff
  split <;> omega

theorem sq_mod_two (d : Nat) : (d * d) % 2 = d % 2 := by
  induction d with
  | zero => decide
  | succ k ih =>
    have h : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      simp only [Nat.mul_one, Nat.one_mul]
      omega
    omega

def sumImbalance (deg : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: es => absDiff (deg u) (deg v) + sumImbalance deg es

def sumDegEndpoints (deg : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: es => deg u + deg v + sumDegEndpoints deg es

theorem sumImbalance_mod_two (deg : Nat → Nat) (es : List (Nat × Nat)) :
    sumImbalance deg es % 2 = sumDegEndpoints deg es % 2 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | mk u v =>
      simp only [sumImbalance, sumDegEndpoints]
      have h := absDiff_mod_two (deg u) (deg v)
      omega

def sumDegSq (deg : Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => deg v * deg v + sumDegSq deg vs

def sumDeg (deg : Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => deg v + sumDeg deg vs

theorem sumDegSq_mod_two (deg : Nat → Nat) (vs : List Nat) :
    sumDegSq deg vs % 2 = sumDeg deg vs % 2 := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [sumDegSq, sumDeg]
    have h := sq_mod_two (deg v)
    omega

/-- Parity Lemma: if `∑_{uv ∈ E} (d(u) + d(v)) = ∑_{v ∈ V} d(v)^2` and
    `∑_{v ∈ V} d(v) = 2|E|`, then the total edge imbalance is even. -/
theorem parity_lemma (deg : Nat → Nat) (vs : List Nat) (es : List (Nat × Nat))
    (h_double : sumDegEndpoints deg es = sumDegSq deg vs)
    (h_handshake : sumDeg deg vs = 2 * es.length) :
    sumImbalance deg es % 2 = 0 := by
  have h1 := sumImbalance_mod_two deg es
  have h2 := sumDegSq_mod_two deg vs
  omega

/-! ### Part 2: Erdős-Gallai Criterion & Leaf-Count Bound -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def takeN : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => x :: takeN k xs

def dropN : Nat → List Nat → List Nat
  | 0, xs => xs
  | _, [] => []
  | k + 1, _ :: xs => dropN k xs

def erdosGallaiLHS (seq : List Nat) (k : Nat) : Nat :=
  listSum (takeN k seq)

def erdosGallaiRHS (seq : List Nat) (k : Nat) : Nat :=
  k * (k - 1) + listSum ((dropN k seq).map (fun d => min k d))

def erdosGallaiAt (seq : List Nat) (k : Nat) : Bool :=
  decide (erdosGallaiLHS seq k ≤ erdosGallaiRHS seq k)

def checkEGFrom : List Nat → Nat → Bool
  | _, 0 => true
  | seq, k + 1 => erdosGallaiAt seq (k + 1) && checkEGFrom seq k

def erdosGallaiHolds (seq : List Nat) : Bool :=
  (listSum seq % 2 == 0) && checkEGFrom seq seq.length

/-- Helper: every entry `≥ 1` in `l` contributes at least `1` to `∑ min(k, d)` for `k ≥ 1`. -/
def countPos : List Nat → Nat
  | [] => 0
  | x :: xs => (if x ≥ 1 then 1 else 0) + countPos xs

theorem sum_min_ge_countPos (k : Nat) (hk : k ≥ 1) (l : List Nat) :
    listSum (l.map (fun d => min k d)) ≥ countPos l := by
  induction l with
  | nil => simp [listSum, countPos]
  | cons x xs ih =>
    simp only [List.map, listSum, countPos]
    split <;> omega

/-- Leaf-Count Erdős-Gallai Criterion at `k`:
    if every entry is at most `M` and the tail after `k` has at least `L` positive entries
    with `k * M ≤ k * (k - 1) + L`, then the `k`-th Erdős-Gallai inequality holds. -/
theorem listSum_takeN_le_mul (M : Nat) :
    ∀ (k : Nat) (seq : List Nat),
      (∀ d, d ∈ seq → d ≤ M) →
      listSum (takeN k seq) ≤ k * M
  | 0, _, _ => by simp [takeN, listSum]
  | k + 1, [], _ => by simp [takeN, listSum]
  | k + 1, x :: xs, hM => by
    simp only [takeN, listSum]
    have hx : x ≤ M := hM x (List.Mem.head _)
    have hxs : ∀ d, d ∈ xs → d ≤ M := fun d hd => hM d (List.Mem.tail _ hd)
    have ih := listSum_takeN_le_mul M k xs hxs
    have hmul : (k + 1) * M = M + k * M := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega

theorem leaf_count_EG_criterion (seq : List Nat) (k M L : Nat)
    (hk : k ≥ 1)
    (hM : ∀ d, d ∈ seq → d ≤ M)
    (hL : countPos (dropN k seq) ≥ L)
    (hineq : k * M ≤ k * (k - 1) + L) :
    erdosGallaiLHS seq k ≤ erdosGallaiRHS seq k := by
  unfold erdosGallaiLHS erdosGallaiRHS
  have h1 := listSum_takeN_le_mul M k seq hM
  have h2 := sum_min_ge_countPos k hk (dropN k seq)
  omega

/-! ### Part 3: Small-Δ Graphicness Bounds (`Δ = 3, 4, 5`) -/

/-- For `Δ = 3` (max imbalance `M = 2`), `k = 1` needs `L ≥ 2`, `k = 2` needs `L ≥ 2`,
    and for all `k ≥ 3`, `k * 2 ≤ k * (k - 1)` holds automatically! -/
theorem small_delta_3_EG_tail (k : Nat) (hk : k ≥ 3) :
    k * 2 ≤ k * (k - 1) := by
  exact Nat.mul_le_mul_left k (by omega)

/-- For `Δ = 4` (max imbalance `M = 3`), for all `k ≥ 4`, `k * 3 ≤ k * (k - 1)` holds automatically! -/
theorem small_delta_4_EG_tail (k : Nat) (hk : k ≥ 4) :
    k * 3 ≤ k * (k - 1) := by
  exact Nat.mul_le_mul_left k (by omega)

/-- For `Δ = 5` (max imbalance `M = 4`), for all `k ≥ 5`, `k * 4 ≤ k * (k - 1)` holds automatically! -/
theorem small_delta_5_EG_tail (k : Nat) (hk : k ≥ 5) :
    k * 4 ≤ k * (k - 1) := by
  exact Nat.mul_le_mul_left k (by omega)

/-- Combined Small-Δ tail theorem: for any `Δ ∈ {3, 4, 5}` (so `M = Δ - 1`),
    every index `k ≥ Δ` automatically satisfies the Erdős-Gallai inequality
    with zero leaf contribution required. -/
theorem small_delta_EG_automatic (seq : List Nat) (Δ k : Nat)
    (hΔ : Δ = 3 ∨ Δ = 4 ∨ Δ = 5)
    (hk : k ≥ Δ)
    (hM : ∀ d, d ∈ seq → d ≤ Δ - 1) :
    erdosGallaiLHS seq k ≤ erdosGallaiRHS seq k := by
  apply leaf_count_EG_criterion seq k (Δ - 1) 0 (by omega) hM (by omega)
  have hmul : k * (Δ - 1) ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
  omega

/-! ### Part 4: 2-Core Excess Inequality `(t - 1)(Δ - 2) ≤ 3` -/

/-- Eliminates all `Δ ≥ 6` whenever `t ≥ 2`. -/
theorem two_core_eliminates_ge_6 (t Δ : Nat) (ht : t ≥ 2) (hΔ : Δ ≥ 6) :
    ¬ ((t - 1) * (Δ - 2) ≤ 3) := by
  intro h
  have h1 : 1 ≤ t - 1 := by omega
  have h2 : 4 ≤ Δ - 2 := by omega
  have h3 : 1 * 4 ≤ (t - 1) * (Δ - 2) := Nat.mul_le_mul h1 h2
  omega

/-- For `t ≥ 2` and `Δ ≥ 4`, `(t - 1)(Δ - 2) ≤ 3` forces `t = 2` and `Δ ∈ {4, 5}`. -/
theorem two_core_forces_t2_for_delta_ge_4 (t Δ : Nat) (ht : t ≥ 2) (hΔ : Δ ≥ 4)
    (h : (t - 1) * (Δ - 2) ≤ 3) :
    t = 2 ∧ (Δ = 4 ∨ Δ = 5) := by
  have hΔle : Δ ≤ 5 := by
    cases (inferInstance : Decidable (Δ ≥ 6)) with
    | isTrue h6 => exact False.elim (two_core_eliminates_ge_6 t Δ ht h6 h)
    | isFalse h6 => omega
  have ht2 : t = 2 := by
    cases (inferInstance : Decidable (t ≥ 3)) with
    | isTrue h3 =>
      have hm : 2 * 2 ≤ (t - 1) * (Δ - 2) := Nat.mul_le_mul (by omega) (by omega)
      omega
    | isFalse h3 => omega
  omega

/-- Full classification of `(t, Δ)` with `t ≥ 2`, `Δ ≥ 3`, and `(t - 1)(Δ - 2) ≤ 3`:
    when `t = 2` (the two-high-degree-vertex case), `(t, Δ) ∈ {(2, 5), (2, 4), (2, 3)}`. -/
theorem two_core_t2_classification (t Δ : Nat) (ht : t = 2) (hΔ : Δ ≥ 3)
    (h : (t - 1) * (Δ - 2) ≤ 3) :
    (t = 2 ∧ Δ = 5) ∨ (t = 2 ∧ Δ = 4) ∨ (t = 2 ∧ Δ = 3) := by
  subst ht
  have : 1 * (Δ - 2) = Δ - 2 := Nat.one_mul (Δ - 2)
  omega

theorem two_core_complete_classification (t Δ : Nat) (ht : t ≥ 2) (hΔ : Δ ≥ 3)
    (h : (t - 1) * (Δ - 2) ≤ 3) :
    (t = 2 ∧ Δ = 5) ∨ (t = 2 ∧ Δ = 4) ∨ (t = 2 ∧ Δ = 3) ∨
    (t = 3 ∧ Δ = 3) ∨ (t = 4 ∧ Δ = 3) := by
  cases (inferInstance : Decidable (Δ ≥ 4)) with
  | isTrue h4 =>
    have ⟨ht2, h45⟩ := two_core_forces_t2_for_delta_ge_4 t Δ ht h4 h
    cases h45 with
    | inl h4' => exact Or.inr (Or.inl ⟨ht2, h4'⟩)
    | inr h5' => exact Or.inl ⟨ht2, h5'⟩
  | isFalse h4 =>
    have hΔ3 : Δ = 3 := by omega
    subst hΔ3
    have hm : (t - 1) * (3 - 2) = t - 1 := Nat.mul_one (t - 1)
    omega

/-! ### Part 5: Non-Graphicness of `M_{G_0} = {2, 2, 0^5}` -/

def M_G0 : List Nat := [2, 2, 0, 0, 0, 0, 0]

theorem M_G0_even_sum : listSum M_G0 = 4 := rfl

/-- `M_{G_0}` violates the Erdős-Gallai inequality at `k = 2` (`4 > 2`). -/
theorem M_G0_fails_EG_at_2 : erdosGallaiAt M_G0 2 = false := by
  decide

theorem M_G0_not_graphic : erdosGallaiHolds M_G0 = false := by
  decide

/-- Direct structural proof: no simple graph on 7 vertices can have degree sequence
    `[2, 2, 0, 0, 0, 0, 0]`. -/
def degFin7 (adj : Fin 7 → Fin 7 → Bool) (u : Fin 7) : Nat :=
  (if adj u ⟨0, by decide⟩ then 1 else 0) +
  (if adj u ⟨1, by decide⟩ then 1 else 0) +
  (if adj u ⟨2, by decide⟩ then 1 else 0) +
  (if adj u ⟨3, by decide⟩ then 1 else 0) +
  (if adj u ⟨4, by decide⟩ then 1 else 0) +
  (if adj u ⟨5, by decide⟩ then 1 else 0) +
  (if adj u ⟨6, by decide⟩ then 1 else 0)

theorem M_G0_no_simple_graph (adj : Fin 7 → Fin 7 → Bool)
    (hirrefl : ∀ u : Fin 7, adj u u = false)
    (hsym : ∀ u v : Fin 7, adj u v = adj v u)
    (hd0 : degFin7 adj ⟨0, by decide⟩ = 2)
    (hdrest : ∀ v : Fin 7, v.val ≥ 2 → degFin7 adj v = 0) :
    False := by
  have hzero : ∀ v : Fin 7, v.val ≥ 2 → adj ⟨0, by decide⟩ v = false := by
    intro v hv
    have hdv := hdrest v hv
    unfold degFin7 at hdv
    have hv0 : adj v ⟨0, by decide⟩ = false := by
      cases h : adj v ⟨0, by decide⟩
      · rfl
      · simp only [h, ↓reduceIte] at hdv; omega
    rw [hsym ⟨0, by decide⟩ v]
    exact hv0
  have h00 : adj ⟨0, by decide⟩ ⟨0, by decide⟩ = false := hirrefl ⟨0, by decide⟩
  have h02 := hzero ⟨2, by decide⟩ (by decide)
  have h03 := hzero ⟨3, by decide⟩ (by decide)
  have h04 := hzero ⟨4, by decide⟩ (by decide)
  have h05 := hzero ⟨5, by decide⟩ (by decide)
  have h06 := hzero ⟨6, by decide⟩ (by decide)
  unfold degFin7 at hd0
  rw [h00, h02, h03, h04, h05, h06] at hd0
  cases h01 : adj ⟨0, by decide⟩ ⟨1, by decide⟩ <;> simp only [h01, ↓reduceIte] at hd0 <;> omega

end P16

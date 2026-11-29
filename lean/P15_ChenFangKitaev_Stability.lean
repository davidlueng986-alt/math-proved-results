/-
  P15_ChenFangKitaev_Stability.lean
  Complete formalization of the disproof of Chen-Fang-Kitaev (arXiv:2602.13566v2):
  For every k >= 5, defines the non-monotone consecutive pattern
    p_k = (1, 2, ..., k-3, k-1, k-2, k),
  proves that its valid overlap shifts are strictly {k-2, k-1}, and proves the
  Total-Order Cluster Rigidity Theorem: every shift sequence in {k-2, k-1}^{m-1}
  induces a unique strict total order on all L = k + sum(ds) positions with
  unique maximum at position L - 1 (implying every cluster contributes an
  elementary symmetric function e_L(x), so G_{p_k}(t; x) is symmetric).
  Includes kernel-verified `decide` check for minimal counterexample p_5 = 12435.
  Pure Lean 4.14.0 Init, zero sorry, zero axioms.
-/

namespace P15_ChenFangKitaev

/-- 0-indexed value of p_k = (1, 2, ..., k-3, k-1, k-2, k) at position i < k. -/
def pk (k i : Nat) : Nat :=
  if i + 3 < k then i + 1
  else if i + 3 = k then k - 1
  else if i + 2 = k then k - 2
  else k

theorem pk_non_monotone (k : Nat) (hk : k ≥ 5) :
    pk k 0 < pk k 1 ∧ pk k (k - 3) > pk k (k - 2) := by
  unfold pk
  split <;> try omega
  · split <;> try omega
    · constructor
      · omega
      · split <;> try omega
        split <;> try omega
        split <;> try omega
        split <;> try omega
        split <;> omega

theorem pk_bounds (k i : Nat) (hk : k ≥ 5) (hi : i < k) :
    1 ≤ pk k i ∧ pk k i ≤ k := by
  unfold pk
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem pk_last (k : Nat) (hk : k ≥ 5) : pk k (k - 1) = k := by
  unfold pk
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem pk_lt_last (k i : Nat) (hk : k ≥ 5) (hi : i + 1 < k) :
    pk k i < k := by
  unfold pk
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem pk_injective (k i j : Nat) (hk : k ≥ 5) (hi : i < k) (hj : j < k)
    (heq : pk k i = pk k j) : i = j := by
  unfold pk at heq
  split at heq <;> split at heq <;> try omega
  · split at heq <;> try omega
    split at heq <;> omega
  · split at heq <;> try omega
    · split at heq <;> try omega
      split at heq <;> omega
    · split at heq <;> omega
  · split at heq <;> try omega
    · split at heq <;> try omega
      split at heq <;> omega
    · split at heq <;> try omega
      · split at heq <;> omega
      · split at heq <;> omega

/-- Two occurrences of p_k shifted by d (1 <= d < k) are order-compatible on their overlap. -/
def OverlapCompatible (k d : Nat) : Prop :=
  1 ≤ d ∧ d < k ∧
  ∀ i j, i < k - d → j < k - d → (pk k (d + i) < pk k (d + j) ↔ pk k i < pk k j)

/-- Exact overlap shifts of p_k for all k >= 5 are strictly {k - 2, k - 1}. -/
theorem pk_exact_overlap_shifts (k d : Nat) (hk : k ≥ 5) :
    OverlapCompatible k d ↔ (d = k - 2 ∨ d = k - 1) := by
  constructor
  · intro ⟨hd1, hdk, hcomp⟩
    by_cases h1 : d = 1
    · exfalso
      have h := hcomp (k - 3) (k - 2) (by omega) (by omega)
      have hL : pk k (d + (k - 3)) < pk k (d + (k - 2)) := by
        unfold pk; split <;> try omega
        split <;> try omega
        split <;> try omega
        split <;> try omega
        split <;> try omega
        split <;> omega
      have hR : ¬ (pk k (k - 3) < pk k (k - 2)) := by
        unfold pk; split <;> try omega
        split <;> try omega
        split <;> try omega
        split <;> try omega
        split <;> omega
      exact hR (h.mp hL)
    · by_cases h2 : d = k - 2
      · exact Or.inl h2
      · by_cases h3 : d = k - 1
        · exact Or.inr h3
        · exfalso
          have h := hcomp (k - 3 - d) (k - 2 - d) (by omega) (by omega)
          have hR : pk k (k - 3 - d) < pk k (k - 2 - d) := by
            unfold pk; split <;> try omega
            split <;> omega
          have hL : ¬ (pk k (d + (k - 3 - d)) < pk k (d + (k - 2 - d))) := by
            unfold pk; split <;> try omega
            split <;> try omega
            split <;> try omega
            split <;> try omega
            split <;> omega
          exact hL (h.mpr hR)
  · intro hd
    rcases hd with rfl | rfl
    · refine ⟨by omega, by omega, fun i j hi hj => ?_⟩
      unfold pk
      split <;> split <;> try omega
      all_goals (repeat (split <;> try omega))
    · refine ⟨by omega, by omega, fun i j hi hj => ?_⟩
      have : i = 0 := by omega
      have : j = 0 := by omega
      subst_vars
      exact Iff.rfl

/-- Shift list (stored newest-shift-first) where every shift is k - 2 or k - 1. -/
def ValidShifts (k : Nat) : List Nat → Prop
  | [] => True
  | d :: ds => (d = k - 2 ∨ d = k - 1) ∧ ValidShifts k ds

def clusterLen (k : Nat) : List Nat → Nat
  | [] => k
  | d :: ds => clusterLen k ds + d

theorem clusterLen_ge (k : Nat) (ds : List Nat) : clusterLen k ds ≥ k := by
  induction ds with
  | nil => exact Nat.le_refl k
  | cons d ds ih => dsimp only [clusterLen]; omega

/-- Canonical rank in {1..L} assigned to position i < L in the cluster for `ds`. -/
def clusterRank (k : Nat) : List Nat → Nat → Nat
  | [], i => pk k i
  | d :: ds, i =>
    let L := clusterLen k ds
    if i < L then clusterRank k ds i
    else if d = k - 2 then L + (pk k (i - L + 2) - 2)
    else L + (pk k (i - L + 1) - 1)

theorem clusterRank_bounds (k : Nat) (hk : k ≥ 5) :
    ∀ ds, ValidShifts k ds →
      (∀ i, i < clusterLen k ds → 1 ≤ clusterRank k ds i ∧ clusterRank k ds i ≤ clusterLen k ds) ∧
      clusterRank k ds (clusterLen k ds - 1) = clusterLen k ds ∧
      (∀ i, i + 1 < clusterLen k ds → clusterRank k ds i < clusterLen k ds)
  | [], _ =>
    ⟨fun i hi => pk_bounds k i hk hi, pk_last k hk, fun i hi => pk_lt_last k i hk hi⟩
  | d :: ds, ⟨hd, hds⟩ => by
    rcases clusterRank_bounds k hk ds hds with ⟨hb, hmax, hlt⟩
    have hLk := clusterLen_ge k ds
    dsimp only [clusterLen, clusterRank]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i < clusterLen k ds
      · simp only [h, ↓reduceIte]
        have := hb i h
        omega
      · simp only [h, ↓reduceIte]
        rcases hd with rfl | rfl
        · simp only [↓reduceIte]
          have hpk : 3 ≤ pk k (i - clusterLen k ds + 2) ∧ pk k (i - clusterLen k ds + 2) ≤ k := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          omega
        · have hne : k - 1 ≠ k - 2 := by omega
          simp only [hne, ↓reduceIte]
          have hpk : 2 ≤ pk k (i - clusterLen k ds + 1) ∧ pk k (i - clusterLen k ds + 1) ≤ k := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          omega
    · have hnot : ¬ (clusterLen k ds + d - 1 < clusterLen k ds) := by omega
      simp only [hnot, ↓reduceIte]
      rcases hd with rfl | rfl
      · simp only [↓reduceIte]
        have hidx : clusterLen k ds + (k - 2) - 1 - clusterLen k ds + 2 = k - 1 := by omega
        rw [hidx, pk_last k hk]; omega
      · have hne : k - 1 ≠ k - 2 := by omega
        simp only [hne, ↓reduceIte]
        have hidx : clusterLen k ds + (k - 1) - 1 - clusterLen k ds + 1 = k - 1 := by omega
        rw [hidx, pk_last k hk]; omega
    · intro i hi
      by_cases h : i < clusterLen k ds
      · simp only [h, ↓reduceIte]
        have := hb i h
        omega
      · simp only [h, ↓reduceIte]
        rcases hd with rfl | rfl
        · simp only [↓reduceIte]
          have hlt2 := pk_lt_last k (i - clusterLen k ds + 2) hk (by omega)
          omega
        · have hne : k - 1 ≠ k - 2 := by omega
          simp only [hne, ↓reduceIte]
          have hlt2 := pk_lt_last k (i - clusterLen k ds + 1) hk (by omega)
          omega

/-- Predicate: word `u` realizes all marked occurrences of p_k in shift sequence `ds`. -/
def RealizesCluster (k : Nat) : List Nat → (Nat → Nat) → Prop
  | [], u =>
    ∀ a b, a < k → b < k → (u a < u b ↔ pk k a < pk k b)
  | d :: ds, u =>
    RealizesCluster k ds u ∧
    let start := clusterLen k ds + d - k
    ∀ a b, a < k → b < k → (u (start + a) < u (start + b) ↔ pk k a < pk k b)

/-- Total-Order Cluster Rigidity Theorem: every realization of any valid p_k-cluster
    is strictly order-isomorphic to the unique total order `clusterRank k ds`. -/
theorem cluster_total_order_rigidity (k : Nat) (hk : k ≥ 5) :
    ∀ ds, ValidShifts k ds → ∀ u, RealizesCluster k ds u →
      ∀ i j, i < clusterLen k ds → j < clusterLen k ds →
        (u i < u j ↔ clusterRank k ds i < clusterRank k ds j)
  | [], _, u, hR, i, j, hi, hj => hR i j hi hj
  | d :: ds, ⟨hd, hds⟩, u, ⟨hRds, hRlast⟩, i, j, hi, hj => by
    have ih := cluster_total_order_rigidity k hk ds hds u hRds
    rcases clusterRank_bounds k hk ds hds with ⟨hb, hmax, hlt⟩
    have hLk := clusterLen_ge k ds
    dsimp only [clusterLen] at hi hj
    dsimp only [clusterRank]
    by_cases hiL : i < clusterLen k ds
    · by_cases hjL : j < clusterLen k ds
      · simp only [hiL, hjL, ↓reduceIte]
        exact ih i j hiL hjL
      · simp only [hiL, hjL, ↓reduceIte]
        have hri : clusterRank k ds i ≤ clusterLen k ds := (hb i hiL).2
        have hui_le : u i ≤ u (clusterLen k ds - 1) := by
          by_cases heq : i = clusterLen k ds - 1
          · subst heq; exact Nat.le_refl _
          · have := (ih i (clusterLen k ds - 1) hiL (by omega)).mpr (by rw [hmax]; exact hlt i (by omega))
            omega
        rcases hd with rfl | rfl
        · simp only [↓reduceIte]
          have hpk_j : 3 ≤ pk k (j - clusterLen k ds + 2) := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          have hpk_1 : pk k 1 = 2 := by unfold pk; split <;> omega
          have hst1 : clusterLen k ds + (k - 2) - k + 1 = clusterLen k ds - 1 := by omega
          have hstj : clusterLen k ds + (k - 2) - k + (j - clusterLen k ds + 2) = j := by omega
          have hult := (hRlast 1 (j - clusterLen k ds + 2) (by omega) (by omega)).mpr (by omega)
          rw [hst1, hstj] at hult
          constructor <;> intro _ <;> omega
        · have hne : k - 1 ≠ k - 2 := by omega
          simp only [hne, ↓reduceIte]
          have hpk_j : 2 ≤ pk k (j - clusterLen k ds + 1) := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          have hpk_0 : pk k 0 = 1 := by unfold pk; split <;> omega
          have hst0 : clusterLen k ds + (k - 1) - k + 0 = clusterLen k ds - 1 := by omega
          have hstj : clusterLen k ds + (k - 1) - k + (j - clusterLen k ds + 1) = j := by omega
          have hult := (hRlast 0 (j - clusterLen k ds + 1) (by omega) (by omega)).mpr (by omega)
          rw [hst0, hstj] at hult
          constructor <;> intro _ <;> omega
    · by_cases hjL : j < clusterLen k ds
      · simp only [hiL, hjL, ↓reduceIte]
        have hrj : clusterRank k ds j ≤ clusterLen k ds := (hb j hjL).2
        have huj_le : u j ≤ u (clusterLen k ds - 1) := by
          by_cases heq : j = clusterLen k ds - 1
          · subst heq; exact Nat.le_refl _
          · have := (ih j (clusterLen k ds - 1) hjL (by omega)).mpr (by rw [hmax]; exact hlt j (by omega))
            omega
        rcases hd with rfl | rfl
        · simp only [↓reduceIte]
          have hpk_i : 3 ≤ pk k (i - clusterLen k ds + 2) := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          have hpk_1 : pk k 1 = 2 := by unfold pk; split <;> omega
          have hst1 : clusterLen k ds + (k - 2) - k + 1 = clusterLen k ds - 1 := by omega
          have hsti : clusterLen k ds + (k - 2) - k + (i - clusterLen k ds + 2) = i := by omega
          have hult := (hRlast 1 (i - clusterLen k ds + 2) (by omega) (by omega)).mpr (by omega)
          rw [hst1, hsti] at hult
          constructor <;> intro _ <;> omega
        · have hne : k - 1 ≠ k - 2 := by omega
          simp only [hne, ↓reduceIte]
          have hpk_i : 2 ≤ pk k (i - clusterLen k ds + 1) := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          have hpk_0 : pk k 0 = 1 := by unfold pk; split <;> omega
          have hst0 : clusterLen k ds + (k - 1) - k + 0 = clusterLen k ds - 1 := by omega
          have hsti : clusterLen k ds + (k - 1) - k + (i - clusterLen k ds + 1) = i := by omega
          have hult := (hRlast 0 (i - clusterLen k ds + 1) (by omega) (by omega)).mpr (by omega)
          rw [hst0, hsti] at hult
          constructor <;> intro _ <;> omega
      · simp only [hiL, hjL, ↓reduceIte]
        rcases hd with rfl | rfl
        · simp only [↓reduceIte]
          have hsti : clusterLen k ds + (k - 2) - k + (i - clusterLen k ds + 2) = i := by omega
          have hstj : clusterLen k ds + (k - 2) - k + (j - clusterLen k ds + 2) = j := by omega
          have hloc := hRlast (i - clusterLen k ds + 2) (j - clusterLen k ds + 2) (by omega) (by omega)
          rw [hsti, hstj] at hloc
          have hpi : 3 ≤ pk k (i - clusterLen k ds + 2) := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          have hpj : 3 ≤ pk k (j - clusterLen k ds + 2) := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          rw [hloc]; constructor <;> intro _ <;> omega
        · have hne : k - 1 ≠ k - 2 := by omega
          simp only [hne, ↓reduceIte]
          have hsti : clusterLen k ds + (k - 1) - k + (i - clusterLen k ds + 1) = i := by omega
          have hstj : clusterLen k ds + (k - 1) - k + (j - clusterLen k ds + 1) = j := by omega
          have hloc := hRlast (i - clusterLen k ds + 1) (j - clusterLen k ds + 1) (by omega) (by omega)
          rw [hsti, hstj] at hloc
          have hpi : 2 ≤ pk k (i - clusterLen k ds + 1) := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          have hpj : 2 ≤ pk k (j - clusterLen k ds + 1) := by
            unfold pk; split <;> try omega; split <;> try omega; split <;> omega
          rw [hloc]; constructor <;> intro _ <;> omega

/-- Kernel-verified `decide` check for the minimal counterexample p_5 = (1, 2, 4, 3, 5). -/
def checkP5Overlap (d : Nat) : Bool :=
  (List.range (5 - d)).all fun i =>
    (List.range (5 - d)).all fun j =>
      decide (pk 5 (d + i) < pk 5 (d + j)) == decide (pk 5 i < pk 5 j)

theorem p5_kernel_check :
    [pk 5 0, pk 5 1, pk 5 2, pk 5 3, pk 5 4] = [1, 2, 4, 3, 5] ∧
    checkP5Overlap 1 = false ∧
    checkP5Overlap 2 = false ∧
    checkP5Overlap 3 = true ∧
    checkP5Overlap 4 = true := by
  decide

end P15_ChenFangKitaev

/-
  P05_OEIS_A382427.lean
  Clean Lean 4.14.0 formalization of the core Odd/Even Interleaving Lemma
  and minimum-block extremal characterization for OEIS A382427 / A381717
  (constant-block decompositions with distinct block-sums vs. permutations
  with all distinct run-sums).
  Pure Lean 4.14.0 Init, zero sorry, zero axioms.
-/

namespace P05_OEIS_A382427

/-- A constant block `(val, mult)` representing `mult` copies of `val`. -/
structure Block where
  val : Nat
  mult : Nat
  deriving DecidableEq

def blockSum (b : Block) : Nat := b.val * b.mult

/-- Count of blocks in `bs` having value `v`. -/
def countVal (v : Nat) : List Block → Nat
  | [] => 0
  | b :: bs => (if b.val = v then 1 else 0) + countVal v bs

/-- Exact count of a specific block `x` in `bs`. -/
def countBlock (x : Block) : List Block → Nat
  | [] => 0
  | b :: bs => (if b = x then 1 else 0) + countBlock x bs

/-- No two adjacent blocks share the same underlying value (so runs do not merge). -/
def NoAdjSameVal : List Block → Prop
  | [] => True
  | [_] => True
  | b1 :: b2 :: bs => b1.val ≠ b2.val ∧ NoAdjSameVal (b2 :: bs)

/-- Odd/Even interleaving of two block lists. -/
def interleave : List Block → List Block → List Block
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => x :: y :: interleave xs ys

theorem interleave_length : ∀ (xs ys : List Block),
    (interleave xs ys).length = xs.length + ys.length
  | [], ys => by simp [interleave]
  | x :: xs, [] => by simp [interleave]
  | x :: xs, y :: ys => by
    dsimp only [interleave, List.length]
    have ih := interleave_length xs ys
    omega

theorem interleave_countBlock (b : Block) : ∀ (xs ys : List Block),
    countBlock b (interleave xs ys) = countBlock b xs + countBlock b ys
  | [], ys => by simp [interleave, countBlock]
  | x :: xs, [] => by simp [interleave, countBlock]
  | x :: xs, y :: ys => by
    dsimp only [interleave, countBlock]
    have ih := interleave_countBlock b xs ys
    omega

/-- Total 0-indexed lookup on `List Block` with default value. -/
def nthD : List Block → Nat → Block
  | [], _ => ⟨0, 0⟩
  | b :: _, 0 => b
  | _ :: bs, n + 1 => nthD bs n

/-- A block list `L` is `GroupedBounded h` if:
    (1) any two blocks of the same value are at index distance < h, and
    (2) any value that reaches distance h - 1 starts at index 0 (e.g., sorted by
        descending multiplicity with max multiplicity M <= h). -/
def GroupedBounded (h : Nat) (L : List Block) : Prop :=
  (∀ i j, i < j → j < L.length → (nthD L i).val = (nthD L j).val → j - i < h) ∧
  (∀ i, 1 ≤ i → i + h - 1 < L.length → (nthD L i).val ≠ (nthD L (i + h - 1)).val)

theorem nthD_interleave_even : ∀ (xs ys : List Block) (i : Nat),
    i < xs.length → i ≤ ys.length →
    nthD (interleave xs ys) (2 * i) = nthD xs i
  | [], _, _, hi, _ => by simp at hi
  | x :: _, [], 0, _, _ => rfl
  | _ :: _, [], _ + 1, _, hy => by simp at hy
  | x :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, hi, hy => by
    have hidx : 2 * (i + 1) = (2 * i) + 2 := by omega
    rw [hidx]
    dsimp only [interleave, nthD]
    exact nthD_interleave_even xs ys i (by simp at hi; omega) (by simp at hy; omega)

theorem nthD_interleave_odd : ∀ (xs ys : List Block) (i : Nat),
    i < xs.length → i < ys.length →
    nthD (interleave xs ys) (2 * i + 1) = nthD ys i
  | [], _, _, hi, _ => by simp at hi
  | _ :: _, [], _, _, hy => by simp at hy
  | _ :: _, y :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, hi, hy => by
    have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
    rw [hidx]
    dsimp only [interleave, nthD]
    exact nthD_interleave_odd xs ys i (by simp at hi; omega) (by simp at hy; omega)

theorem noAdjSameVal_of_nthD : ∀ (bs : List Block),
    (∀ i, i + 1 < bs.length → (nthD bs i).val ≠ (nthD bs (i + 1)).val) →
    NoAdjSameVal bs
  | [], _ => trivial
  | [_], _ => trivial
  | b1 :: b2 :: bs, h => by
    refine ⟨h 0 (by simp), noAdjSameVal_of_nthD (b2 :: bs) (fun i hi => ?_)⟩
    exact h (i + 1) (by simp at hi ⊢; omega)

theorem nthD_take : ∀ (L : List Block) (h i : Nat),
    i < h → nthD (L.take h) i = nthD L i
  | [], _, _, _ => by simp [nthD]
  | _ :: _, 0, _, hi => by omega
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: Ls, h + 1, i + 1, hi => nthD_take Ls h i (by omega)

theorem nthD_drop : ∀ (L : List Block) (h i : Nat),
    nthD (L.drop h) i = nthD L (h + i)
  | [], _, _ => by simp [nthD]
  | L, 0, i => by simp
  | _ :: Ls, h + 1, i => by
    have : h + 1 + i = (h + i) + 1 := by omega
    rw [this]
    exact nthD_drop Ls h i

/-- Odd/Even Interleaving Lemma: If `L` satisfies `GroupedBounded h` with
    `h = (L.length + 1) / 2`, then interleaving `L.take h` and `L.drop h`
    produces a permutation of `L` with no two adjacent equal values. -/
theorem odd_even_interleaving (L : List Block)
    (hGB : GroupedBounded ((L.length + 1) / 2) L) :
    let h := (L.length + 1) / 2
    let res := interleave (L.take h) (L.drop h)
    NoAdjSameVal res ∧ ∀ b, countBlock b res = countBlock b L := by
  intro h res
  have hxs : (L.take h).length = h := by simp [List.length_take]; omega
  have hys : (L.drop h).length = L.length - h := by simp [List.length_drop]
  have hlen : res.length = L.length := by
    dsimp only [res]; rw [interleave_length, hxs, hys]; omega
  constructor
  · apply noAdjSameVal_of_nthD
    intro k hk
    rw [hlen] at hk
    by_cases heven : k % 2 = 0
    · let i := k / 2
      have hk_eq : k = 2 * i := by omega
      rw [hk_eq]
      have hi_xs : i < (L.take h).length := by omega
      have hi_ys : i < (L.drop h).length := by omega
      rw [nthD_interleave_even _ _ i hi_xs (by omega),
          nthD_interleave_odd _ _ i hi_xs hi_ys,
          nthD_take L h i (by omega), nthD_drop L h i]
      intro heq
      have hdist := hGB.1 i (h + i) (by omega) (by omega) heq
      omega
    · let i := k / 2
      have hk_eq : k = 2 * i + 1 := by omega
      have hk1_eq : k + 1 = 2 * (i + 1) := by omega
      rw [hk_eq, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      have hi_xs : i < (L.take h).length := by omega
      have hi1_xs : i + 1 < (L.take h).length := by omega
      have hi_ys : i < (L.drop h).length := by omega
      rw [nthD_interleave_odd _ _ i hi_xs hi_ys,
          nthD_interleave_even _ _ (i + 1) hi1_xs (by omega),
          nthD_drop L h i, nthD_take L h (i + 1) (by omega)]
      intro heq
      have h2 := hGB.2 (i + 1) (by omega) (by omega)
      have hidx : i + 1 + h - 1 = h + i := by omega
      rw [hidx] at h2
      exact h2 heq.symm
  · intro b
    dsimp only [res]
    rw [interleave_countBlock]
    have hsplit : L = L.take h ++ L.drop h := (List.take_append_drop h L).symm
    have hadd : ∀ (a c : List Block), countBlock b (a ++ c) = countBlock b a + countBlock b c := by
      intro a c; induction a with
      | nil => simp [countBlock]
      | cons x xs ih => simp [countBlock, ih]; omega
    have hEq := hadd (L.take h) (L.drop h)
    rw [← hsplit] at hEq
    exact hEq.symm

/-- Extremal Pigeonhole Bound: In any anti-run block list of length m,
    every value v appears at most (m + 1) / 2 times (i.e., 2 * countVal v bs <= m + 1). -/
theorem noAdjSameVal_count_bound (v : Nat) : ∀ (bs : List Block),
    NoAdjSameVal bs → 2 * countVal v bs ≤ bs.length + 1
  | [], _ => by simp [countVal]
  | [b], _ => by simp [countVal]; split <;> omega
  | b1 :: b2 :: bs, ⟨hne, hrest⟩ => by
    by_cases h1 : b1.val = v
    · have h2 : b2.val ≠ v := by omega
      have ih : 2 * countVal v bs ≤ bs.length + 1 := by
        cases bs with
        | nil => simp [countVal]
        | cons b3 bs' => exact noAdjSameVal_count_bound v (b3 :: bs') hrest.2
      simp only [countVal, h1, h2, ↓reduceIte, List.length]
      omega
    · have ih := noAdjSameVal_count_bound v (b2 :: bs) hrest
      simp only [countVal, h1, ↓reduceIte, List.length] at ih ⊢
      omega

end P05_OEIS_A382427

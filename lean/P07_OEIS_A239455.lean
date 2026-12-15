/-
  P07_OEIS_A239455.lean
  Clean Lean 4.14.0 formalization of the Pigeonhole Collapse Lemma,
  Anti-Run Interleaving Lemma, and Run-Expansion Recovery Theorem
  for OEIS A239455 (Look-and-Say partitions vs. permutations with all
  distinct run-lengths).
  Pure Lean 4.14.0 Init, zero sorry, zero axioms.
-/

namespace P07_OEIS_A239455

/-- A constant run `(val, len)` of `len` copies of `val`. -/
abbrev Run := Nat × Nat

def countVal (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + countVal v xs

/-- Predicate: `xs` contains two adjacent equal elements (which collapse into one run). -/
def HasAdjEq : List Nat → Prop
  | [] => False
  | [_] => False
  | a :: b :: rest => a = b ∨ HasAdjEq (b :: rest)

/-- Pigeonhole Collapse Lemma: If value `v` appears `c` times in a list of length `m`
    with `2 * c > m + 1`, then two occurrences of `v` MUST be adjacent and collapse. -/
theorem pigeonhole_collapse (v : Nat) : ∀ (xs : List Nat),
    2 * countVal v xs > xs.length + 1 → HasAdjEq xs
  | [], h => by simp [countVal] at h
  | [a], h => by simp [countVal] at h; split at h <;> omega
  | a :: b :: rest, h => by
    by_cases ha : a = v
    · by_cases hb : b = v
      · exact Or.inl (by omega)
      · right
        have hrest : 2 * countVal v rest > rest.length + 1 := by
          simp only [countVal, ha, hb, ↓reduceIte, List.length] at h
          omega
        cases rest with
        | nil => simp [countVal] at hrest
        | cons c cs => exact Or.inr (pigeonhole_collapse v (c :: cs) hrest)
    · right
      have htail : 2 * countVal v (b :: rest) > (b :: rest).length + 1 := by
        simp only [countVal, ha, ↓reduceIte, List.length] at h ⊢
        omega
      exact pigeonhole_collapse v (b :: rest) htail

/-- No two adjacent runs share the same letter value. -/
def NoAdjSameRunVal : List Run → Prop
  | [] => True
  | [_] => True
  | r1 :: r2 :: rs => r1.1 ≠ r2.1 ∧ NoAdjSameRunVal (r2 :: rs)

/-- All runs have positive length. -/
def AllPosLen : List Run → Prop
  | [] => True
  | r :: rs => r.2 ≥ 1 ∧ AllPosLen rs

/-- Expand a list of runs `(val, len)` into the underlying word. -/
def expand : List Run → List Nat
  | [] => []
  | (v, len) :: rs => List.replicate len v ++ expand rs

/-- Extract maximal constant runs `(val, len)` from a word. -/
def runsOf : List Nat → List Run
  | [] => []
  | x :: xs =>
    match runsOf xs with
    | [] => [(x, 1)]
    | (v, len) :: rest =>
      if x = v then (v, len + 1) :: rest
      else (x, 1) :: (v, len) :: rest

theorem runsOf_cons_ne (v : Nat) : ∀ (w : List Nat),
    (∀ a ws, w = a :: ws → v ≠ a) →
    runsOf (v :: w) = (v, 1) :: runsOf w
  | [], _ => rfl
  | a :: ws, hne => by
    have hva : v ≠ a := hne a ws rfl
    dsimp only [runsOf]
    cases h : runsOf ws with
    | nil => simp [hva]
    | cons r rs =>
      rcases r with ⟨rv, rlen⟩
      by_cases har : a = rv
      · subst har
        simp [hva]
      · simp [har, hva]

theorem runsOf_replicate_append (v : Nat) : ∀ (len : Nat) (w : List Nat),
    (∀ a ws, w = a :: ws → v ≠ a) →
    runsOf (List.replicate (len + 1) v ++ w) = (v, len + 1) :: runsOf w
  | 0, w, hne => by
    simpa [List.replicate] using runsOf_cons_ne v w hne
  | len + 1, w, hne => by
    have ih := runsOf_replicate_append v len w hne
    have hstep : runsOf (v :: (List.replicate (len + 1) v ++ w)) =
        match runsOf (List.replicate (len + 1) v ++ w) with
        | [] => [(v, 1)]
        | (v', l) :: rest => if v = v' then (v', l + 1) :: rest else (v, 1) :: (v', l) :: rest := rfl
    change runsOf (v :: (List.replicate (len + 1) v ++ w)) = (v, len + 2) :: runsOf w
    rw [hstep, ih]
    simp

theorem expand_head_ne (v : Nat) : ∀ (rs : List Run),
    AllPosLen rs → (∀ r rs', rs = r :: rs' → v ≠ r.1) →
    ∀ a ws, expand rs = a :: ws → v ≠ a
  | [], _, _, _, _, heq => by simp [expand] at heq
  | (v', len) :: rs', ⟨hlen, _⟩, hne, a, ws, heq => by
    cases len with
    | zero => omega
    | succ len' =>
      have hvv' : v ≠ v' := hne (v', len' + 1) rs' rfl
      simp only [expand, List.replicate, List.cons_append] at heq
      injection heq with h1 _
      subst h1
      exact hvv'

/-- Run-Expansion Recovery Theorem: Expanding any `NoAdjSameRunVal` list of
    positive-length runs produces a word whose maximal runs recover `rs` verbatim. -/
theorem runsOf_expand : ∀ (rs : List Run),
    AllPosLen rs → NoAdjSameRunVal rs → runsOf (expand rs) = rs
  | [], _, _ => rfl
  | (v, len) :: rs, ⟨hlen, hpos⟩, hno => by
    cases len with
    | zero => omega
    | succ len' =>
      dsimp only [expand]
      have hne_head : ∀ r rs', rs = r :: rs' → v ≠ r.1 := by
        intro r rs' hrs
        subst hrs
        exact hno.1
      have hno_tail : NoAdjSameRunVal rs := by
        cases rs with
        | nil => trivial
        | cons _ _ => exact hno.2
      rw [runsOf_replicate_append v len' (expand rs) (expand_head_ne v rs hpos hne_head)]
      rw [runsOf_expand rs hpos hno_tail]

/-- Anti-Run Interleaving for a dominant value `v` with `M` runs and `R` other runs (`M <= R + 1`). -/
def interleaveDom : List Run → List Run → List Run
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => x :: y :: interleaveDom xs ys

def AllValEq (v : Nat) : List Run → Prop
  | [] => True
  | r :: rs => r.1 = v ∧ AllValEq v rs

def AllValNe (v : Nat) : List Run → Prop
  | [] => True
  | r :: rs => r.1 ≠ v ∧ AllValNe v rs

theorem interleaveDom_noAdj (v : Nat) : ∀ (xs ys : List Run),
    AllValEq v xs → AllValNe v ys → NoAdjSameRunVal ys →
    xs.length ≤ ys.length + 1 →
    NoAdjSameRunVal (interleaveDom xs ys)
  | [], ys, _, _, hyNo, _ => hyNo
  | [x], [], _, _, _, _ => trivial
  | _ :: _ :: _, [], _, _, _, hlen => by simp at hlen
  | [x], y :: ys, ⟨hx, _⟩, ⟨hy, _⟩, hyNo, _ => by
    refine ⟨by omega, hyNo⟩
  | x1 :: x2 :: xs, y :: ys, ⟨hx1, hx2, hxs⟩, ⟨hy, hys⟩, hyNo, hlen => by
    have hyNo' : NoAdjSameRunVal ys := by
      cases ys with
      | nil => trivial
      | cons _ _ => exact hyNo.2
    have hrec := interleaveDom_noAdj v (x2 :: xs) ys ⟨hx2, hxs⟩ hys hyNo' (by simp at hlen ⊢; omega)
    dsimp only [interleaveDom]
    cases ys with
    | nil =>
      cases xs with
      | nil => exact ⟨by omega, by omega, trivial⟩
      | cons _ _ => simp at hlen
    | cons y2 ys' =>
      exact ⟨by omega, by omega, hrec⟩

end P07_OEIS_A239455

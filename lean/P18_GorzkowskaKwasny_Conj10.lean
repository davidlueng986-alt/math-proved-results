-- Pure Lean 4.14.0 Init (no Mathlib, no axioms, no sorry)
-- Problem P18: Gorzkowska & Kwaśny Conjecture 10 (arXiv:2609.11832v1)

namespace P18

inductive NoDup {α : Type} : List α → Prop
  | nil : NoDup []
  | cons : ∀ {x : α} {xs : List α}, x ∉ xs → NoDup xs → NoDup (x :: xs)

def eraseOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: as => if a = x then as else a :: eraseOne x as

theorem length_eraseOne_of_mem {α : Type} [DecidableEq α] (x : α) :
    ∀ (l : List α), x ∈ l → (eraseOne x l).length + 1 = l.length
  | [], h => by cases h
  | a :: as, h => by
    simp only [eraseOne]
    split
    · simp only [List.length]
    · rename_i hne
      cases h with
      | head => exact absurd rfl hne
      | tail _ h' =>
        have ih := length_eraseOne_of_mem x as h'
        simp only [List.length]
        omega

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] (x y : α) (hne : y ≠ x) :
    ∀ (l : List α), y ∈ l → y ∈ eraseOne x l
  | [], h => by cases h
  | a :: as, h => by
    simp only [eraseOne]
    split
    · rename_i hax
      cases h with
      | head => exact absurd hax hne
      | tail _ h' => exact h'
    · cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_eraseOne_of_ne x y hne as h')

theorem pigeonhole_slot {α : Type} [DecidableEq α] :
    ∀ (cands forbidden : List α),
      NoDup cands →
      forbidden.length < cands.length →
      ∃ x, x ∈ cands ∧ x ∉ forbidden
  | [], forbidden, _, hlt => by
    simp only [List.length] at hlt
    omega
  | x :: xs, forbidden, NoDup.cons hnotmem hnd, hlt => by
    cases (inferInstance : Decidable (x ∈ forbidden)) with
    | isFalse hx =>
      exact ⟨x, List.Mem.head _, hx⟩
    | isTrue hx =>
      have hlen : (eraseOne x forbidden).length + 1 = forbidden.length :=
        length_eraseOne_of_mem x forbidden hx
      have hlt' : (eraseOne x forbidden).length < xs.length := by
        simp only [List.length] at hlt
        omega
      match pigeonhole_slot xs (eraseOne x forbidden) hnd hlt' with
      | ⟨y, hy_xs, hy_not_erased⟩ =>
        have hyne : y ≠ x := fun heq => hnotmem (heq ▸ hy_xs)
        have hy_not_forb : y ∉ forbidden := fun hyf =>
          hy_not_erased (mem_eraseOne_of_ne x y hyne forbidden hyf)
        exact ⟨y, List.Mem.tail _ hy_xs, hy_not_forb⟩

theorem slot_insertion_exists {α : Type} [DecidableEq α]
    (r : Nat) (hr : r ≥ 1) (cands forbidden : List α)
    (hnd : NoDup cands) (hc : cands.length = r) (hf : forbidden.length ≤ r - 1) :
    ∃ x, x ∈ cands ∧ x ∉ forbidden := by
  apply pigeonhole_slot cands forbidden hnd
  omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_ge_succ_succ (k : Nat) : fact (k + 3) > k + 4 := by
  induction k with
  | zero => decide
  | succ m ih =>
    change (m + 4) * fact (m + 3) > m + 5
    have hmul : 2 * fact (m + 3) ≤ (m + 4) * fact (m + 3) :=
      Nat.mul_le_mul_right (fact (m + 3)) (by omega)
    omega

theorem fact_pred_gt (d : Nat) (hd : d ≥ 4) : fact (d - 1) > d := by
  have h1 : d - 1 = (d - 4) + 3 := by omega
  have h2 : d = (d - 4) + 4 := by omega
  rw [h1]
  have h3 := fact_ge_succ_succ (d - 4)
  omega

theorem block_perm_exists_d_ge_4 {α : Type} [DecidableEq α]
    (d : Nat) (hd : d ≥ 4) (perms forbidden : List α)
    (hnd : NoDup perms) (hp : perms.length = fact (d - 1))
    (hf : forbidden.length ≤ d) :
    ∃ pi, pi ∈ perms ∧ pi ∉ forbidden := by
  apply pigeonhole_slot perms forbidden hnd
  have hgt := fact_pred_gt d hd
  omega

abbrev Perm2 := Bool

def seqOfPi (pi : Perm2) : Nat × Nat × Nat :=
  match pi with
  | false => (3, 1, 2)
  | true  => (3, 2, 1)

def seqOfU3 (tau : Perm2) (s : Fin 3) : Nat × Nat × Nat :=
  let (t1, t2) := match tau with | false => (1, 2) | true => (2, 1)
  match s.val with
  | 0 => (3, t1, t2)
  | 1 => (t1, 3, t2)
  | _ => (t1, t2, 3)

def f_u1 : Nat × Nat × Nat := (2, 3, 1)
def f_u2 : Nat × Nat × Nat := (1, 3, 2)

theorem leaf_seqs_distinct : f_u1 ≠ f_u2 := by decide

theorem leaf_forcing_no_conflict :
    ∀ pi : Perm2, seqOfPi pi ≠ f_u1 ∧ seqOfPi pi ≠ f_u2 := by decide

theorem d3_leaf_forcing_closes_all_slots :
    ∀ tau : Perm2,
      ∃ pi : Perm2,
        pi ≠ tau ∧
        seqOfPi pi ≠ f_u1 ∧
        seqOfPi pi ≠ f_u2 ∧
        (∀ s : Fin 3, seqOfPi pi ≠ seqOfU3 tau s) := by decide

end P18

-- Pure Lean 4.14.0 Init (no Mathlib, no axioms, no sorry)
-- Problem P06: Mizzi Conjecture 2 (arXiv:2603.27559v4)
-- Core group-theoretic & canonical double-cover engine:
--   1. Burnside / Cauchy even-order involution lemma
--      (every finite group of even order contains an element of order 2)
--   2. Shortest-odd-cycle doubling parity lemma in the canonical double cover G × K_2

namespace P06

/-! ### Part 1: Finite-List Involution Fixed-Point Parity Lemma -/

inductive NoDup {α : Type} : List α → Prop
  | nil : NoDup []
  | cons : ∀ {x : α} {xs : List α}, x ∉ xs → NoDup xs → NoDup (x :: xs)

def eraseOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: as => if a = x then as else a :: eraseOne x as

theorem mem_of_mem_eraseOne {α : Type} [DecidableEq α] (x y : α) :
    ∀ (l : List α), y ∈ eraseOne x l → y ∈ l
  | [], h => by cases h
  | a :: as, h => by
    simp only [eraseOne] at h
    split at h
    · exact List.Mem.tail _ h
    · cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_of_mem_eraseOne x y as h')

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

theorem not_mem_eraseOne_of_noDup {α : Type} [DecidableEq α] (x : α) :
    ∀ (l : List α), NoDup l → x ∉ eraseOne x l
  | [], _ => fun h => by cases h
  | a :: as, NoDup.cons hnot hnd => by
    simp only [eraseOne]
    split
    · rename_i hax
      rw [← hax]
      exact hnot
    · rename_i hne
      intro hmem
      cases hmem with
      | head => exact absurd rfl hne
      | tail _ h' => exact not_mem_eraseOne_of_noDup x as hnd h'

theorem noDup_eraseOne {α : Type} [DecidableEq α] (x : α) :
    ∀ (l : List α), NoDup l → NoDup (eraseOne x l)
  | [], _ => NoDup.nil
  | a :: as, NoDup.cons hnot hnd => by
    simp only [eraseOne]
    split
    · exact hnd
    · exact NoDup.cons (fun h => hnot (mem_of_mem_eraseOne x a as h)) (noDup_eraseOne x as hnd)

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

def fixedCount {α : Type} [DecidableEq α] (f : α → α) : List α → Nat
  | [] => 0
  | a :: as => (if f a = a then 1 else 0) + fixedCount f as

theorem fixedCount_eraseOne_of_nonfixed {α : Type} [DecidableEq α]
    (f : α → α) (z : α) (hz : f z ≠ z) :
    ∀ (l : List α), fixedCount f (eraseOne z l) = fixedCount f l
  | [] => rfl
  | a :: as => by
    simp only [eraseOne, fixedCount]
    split
    · rename_i haz
      rw [haz]
      simp [hz]
    · simp only [fixedCount]
      rw [fixedCount_eraseOne_of_nonfixed f z hz as]

/-- Parity of fixed points of an involution on any closed duplicate-free finite list:
    `fixedCount f L ≡ L.length (mod 2)`. -/
theorem involution_fixedCount_mod_two {α : Type} [DecidableEq α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) :
    ∀ (m : Nat) (L : List α),
      L.length = m →
      NoDup L →
      (∀ x, x ∈ L → f x ∈ L) →
      fixedCount f L % 2 = L.length % 2 := by
  intro m
  refine Nat.strongRecOn (motive := fun m =>
    ∀ (L : List α), L.length = m → NoDup L →
      (∀ x, x ∈ L → f x ∈ L) → fixedCount f L % 2 = L.length % 2) m ?_
  intro m ih L hlen hnd hclosed
  cases L with
  | nil => rfl
  | cons x xs =>
    cases hnd with
    | cons hx_not hnd_xs =>
      cases (inferInstance : Decidable (f x = x)) with
      | isTrue hfx =>
        have hclosed_xs : ∀ y, y ∈ xs → f y ∈ xs := by
          intro y hy
          have hfy_in : f y ∈ x :: xs := hclosed y (List.Mem.tail _ hy)
          cases hfy_in with
          | head =>
            have hyx : y = x := by
              have h1 := congrArg f ‹f y = x›
              rw [hinv y, hfx] at h1
              exact h1
            exact absurd (hyx ▸ hy) hx_not
          | tail _ h' => exact h'
        have hlt : xs.length < m := by
          simp only [List.length] at hlen
          omega
        have hih := ih xs.length hlt xs rfl hnd_xs hclosed_xs
        simp only [fixedCount, hfx, ite_true, List.length]
        omega
      | isFalse hfx =>
        have hfx_in : f x ∈ x :: xs := hclosed x (List.Mem.head _)
        have hfx_xs : f x ∈ xs := by
          cases hfx_in with
          | head => exact absurd rfl hfx
          | tail _ h' => exact h'
        let xs' := eraseOne (f x) xs
        have hlen_xs' : xs'.length + 1 = xs.length :=
          length_eraseOne_of_mem (f x) xs hfx_xs
        have hnd_xs' : NoDup xs' := noDup_eraseOne (f x) xs hnd_xs
        have hclosed_xs' : ∀ y, y ∈ xs' → f y ∈ xs' := by
          intro y hy
          have hy_xs : y ∈ xs := mem_of_mem_eraseOne (f x) y xs hy
          have hy_ne_x : y ≠ x := fun heq => hx_not (heq ▸ hy_xs)
          have hy_ne_fx : y ≠ f x := fun heq =>
            not_mem_eraseOne_of_noDup (f x) xs hnd_xs (heq ▸ hy)
          have hfy_in : f y ∈ x :: xs := hclosed y (List.Mem.tail _ hy_xs)
          have hfy_ne_x : f y ≠ x := by
            intro heq
            have h1 := congrArg f heq
            rw [hinv y] at h1
            exact hy_ne_fx h1
          have hfy_ne_fx : f y ≠ f x := by
            intro heq
            have h1 := congrArg f heq
            rw [hinv y, hinv x] at h1
            exact hy_ne_x h1
          have hfy_xs : f y ∈ xs := by
            cases hfy_in with
            | head => exact absurd rfl hfy_ne_x
            | tail _ h' => exact h'
          exact mem_eraseOne_of_ne (f x) (f y) hfy_ne_fx xs hfy_xs
        have hlt : xs'.length < m := by
          simp only [List.length] at hlen
          omega
        have hih := ih xs'.length hlt xs' rfl hnd_xs' hclosed_xs'
        have hffx_ne : f (f x) ≠ f x := by
          rw [hinv x]
          intro heq
          exact hfx heq.symm
        have hfc_eq : fixedCount f xs' = fixedCount f xs :=
          fixedCount_eraseOne_of_nonfixed f (f x) hffx_ne xs
        simp only [fixedCount, hfx, ite_false, List.length]
        omega

/-! ### Part 2: Burnside / Cauchy Even-Order Involution Lemma -/

structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

theorem FinGroup.inv_inv {n : Nat} (G : FinGroup n) (a : Fin n) :
    G.inv (G.inv a) = a := by
  calc
    G.inv (G.inv a) = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.mul_left_inv]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [G.mul_left_inv]
    _ = a := G.one_mul a

theorem FinGroup.inv_one {n : Nat} (G : FinGroup n) : G.inv G.one = G.one := by
  calc
    G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
    _ = G.one := G.mul_left_inv G.one

def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFin n).map Fin.succ

theorem length_allFin (n : Nat) : (allFin n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allFin, List.length, List.length_map]
    omega

theorem mem_map_of_mem {α β : Type} (g : α → β) {x : α} :
    ∀ {l : List α}, x ∈ l → g x ∈ l.map g
  | [], h => by cases h
  | a :: as, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_of_mem g h')

theorem mem_allFin : ∀ (n : Nat) (x : Fin n), x ∈ allFin n
  | 0, x => nomatch x
  | n + 1, ⟨0, _⟩ => List.Mem.head _
  | n + 1, ⟨k + 1, hk⟩ => by
    have hlt : k < n := Nat.lt_of_succ_lt_succ hk
    have hmem : (⟨k, hlt⟩ : Fin n) ∈ allFin n := mem_allFin n ⟨k, hlt⟩
    have hmap := mem_map_of_mem Fin.succ hmem
    exact List.Mem.tail _ hmap

theorem noDup_map_inj {α β : Type} (g : α → β) (hinj : ∀ a b, g a = g b → a = b) :
    ∀ {l : List α}, NoDup l → NoDup (l.map g)
  | [], _ => NoDup.nil
  | a :: as, NoDup.cons hnot hnd => by
    apply NoDup.cons
    · intro hmem
      have rec_mem : ∀ {xs : List α}, g a ∈ xs.map g → a ∈ xs := by
        intro xs hm
        induction xs with
        | nil => cases hm
        | cons y ys ihy =>
          cases hm with
          | head =>
            have := hinj a y ‹g a = g y›
            rw [this]
            exact List.Mem.head _
          | tail _ h' => exact List.Mem.tail _ (ihy h')
      exact hnot (rec_mem hmem)
    · exact noDup_map_inj g hinj hnd

theorem noDup_allFin : ∀ n : Nat, NoDup (allFin n)
  | 0 => NoDup.nil
  | n + 1 => by
    apply NoDup.cons
    · intro hmem
      have no_zero : ∀ {xs : List (Fin n)}, (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∉ xs.map Fin.succ := by
        intro xs hm
        induction xs with
        | nil => cases hm
        | cons y ys ihy =>
          cases hm with
          | head =>
            have hval := congrArg Fin.val ‹(⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = Fin.succ y›
            simp [Fin.succ] at hval
          | tail _ h' => exact ihy h'
      exact no_zero hmem
    · exact noDup_map_inj Fin.succ (fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) (noDup_allFin n)

theorem fixedCount_pos_of_mem {α : Type} [DecidableEq α] (f : α → α) (x : α) (hx : f x = x) :
    ∀ (l : List α), x ∈ l → fixedCount f l ≥ 1
  | [], h => by cases h
  | a :: as, h => by
    simp only [fixedCount]
    cases h with
    | head =>
      simp only [hx, ite_true]
      omega
    | tail _ h' =>
      have ih := fixedCount_pos_of_mem f x hx as h'
      omega

theorem exists_fixed_of_fixedCount_pos {α : Type} [DecidableEq α] (f : α → α) :
    ∀ (l : List α), fixedCount f l ≥ 1 → ∃ g, g ∈ l ∧ f g = g
  | [], h => by simp [fixedCount] at h
  | a :: as, h => by
    cases (inferInstance : Decidable (f a = a)) with
    | isTrue ha => exact ⟨a, List.Mem.head _, ha⟩
    | isFalse ha =>
      simp only [fixedCount, ha, ite_false] at h
      match exists_fixed_of_fixedCount_pos f as (by omega) with
      | ⟨g, hg, hfg⟩ => exact ⟨g, List.Mem.tail _ hg, hfg⟩

theorem exists_ne_fixed_of_fixedCount_ge_two {α : Type} [DecidableEq α]
    (f : α → α) (e : α) :
    ∀ (l : List α), NoDup l → fixedCount f l ≥ 2 → ∃ g, g ∈ l ∧ g ≠ e ∧ f g = g
  | [], _, h => by simp [fixedCount] at h
  | a :: as, NoDup.cons hnot hnd, h => by
    cases (inferInstance : Decidable (f a = a)) with
    | isTrue ha =>
      cases (inferInstance : Decidable (a = e)) with
      | isFalse hne => exact ⟨a, List.Mem.head _, hne, ha⟩
      | isTrue hae =>
        simp only [fixedCount, ha, ite_true] at h
        match exists_fixed_of_fixedCount_pos f as (by omega) with
        | ⟨g, hg, hfg⟩ =>
          have hge : g ≠ e := fun heq => hnot (hae ▸ heq ▸ hg)
          exact ⟨g, List.Mem.tail _ hg, hge, hfg⟩
    | isFalse ha =>
      simp only [fixedCount, ha, ite_false] at h
      match exists_ne_fixed_of_fixedCount_ge_two f e as hnd (by omega) with
      | ⟨g, hg, hge, hfg⟩ => exact ⟨g, List.Mem.tail _ hg, hge, hfg⟩

/-- Burnside / Cauchy Even-Order Involution Lemma:
    every finite group of even order contains an element `g ≠ 1` with `g * g = 1`. -/
theorem even_order_has_involution (n : Nat) (heven : n % 2 = 0) (G : FinGroup n) :
    ∃ g : Fin n, g ≠ G.one ∧ G.mul g g = G.one := by
  have hmod := involution_fixedCount_mod_two G.inv G.inv_inv n (allFin n)
    (length_allFin n) (noDup_allFin n) (fun x _ => mem_allFin n (G.inv x))
  have hge1 : fixedCount G.inv (allFin n) ≥ 1 :=
    fixedCount_pos_of_mem G.inv G.one G.inv_one (allFin n) (mem_allFin n G.one)
  have hge2 : fixedCount G.inv (allFin n) ≥ 2 := by
    rw [length_allFin n] at hmod
    omega
  match exists_ne_fixed_of_fixedCount_ge_two G.inv G.one (allFin n) (noDup_allFin n) hge2 with
  | ⟨g, _, hne, hinv_g⟩ =>
    refine ⟨g, hne, ?_⟩
    have h := G.mul_left_inv g
    rw [hinv_g] at h
    exact h

/-! ### Part 3: Shortest-Odd-Cycle Doubling Parity Lemma in `G × K_2` -/

/-- Flipping the bipartition bit `k` times along a walk of length `k` in `G × K_2`. -/
def flipN : Nat → Bool → Bool
  | 0, b => b
  | k + 1, b => flipN k (!b)

theorem flipN_add (a b : Nat) (c : Bool) :
    flipN (a + b) c = flipN b (flipN a c) := by
  induction a generalizing c with
  | zero => simp [flipN]
  | succ k ih =>
    have h : (k + 1) + b = (k + b) + 1 := by omega
    rw [h]
    simp only [flipN]
    exact ih (!c)

theorem flipN_two (c : Bool) : flipN 2 c = c := by
  cases c <;> rfl

theorem flipN_even (k : Nat) (c : Bool) : flipN (2 * k) c = c := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h, flipN_add, ih, flipN_two]

theorem flipN_odd (k : Nat) (c : Bool) : flipN (2 * k + 1) c = !c := by
  rw [flipN_add, flipN_even]
  rfl

/-- A walk of length `L` in the canonical double cover `G × K_2` returns to the
    same bipartition side iff `L` is even. -/
theorem canonical_double_cover_closed_walk_even (L : Nat) (c : Bool)
    (hclosed : flipN L c = c) : L % 2 = 0 := by
  cases (inferInstance : Decidable (L % 2 = 0)) with
  | isTrue h => exact h
  | isFalse h =>
    have hL : L = 2 * (L / 2) + 1 := by omega
    rw [hL, flipN_odd] at hclosed
    cases c <;> cases hclosed

/-- Lifting a shortest odd cycle of length `g = 2k + 1` in `G` to `G × K_2`:
    a single traversal flips the bipartition bit (`false → true`), while
    traversing it twice closes at length `2g = 4k + 2 ≡ 2 (mod 4)`. -/
theorem shortest_odd_cycle_doubling_parity (k : Nat) :
    flipN (2 * k + 1) false = true ∧
    flipN (2 * (2 * k + 1)) false = false ∧
    2 * (2 * k + 1) = 4 * k + 2 ∧
    (2 * (2 * k + 1)) % 4 = 2 := by
  refine ⟨flipN_odd k false, flipN_even (2 * k + 1) false, ?_, ?_⟩ <;> omega

end P06

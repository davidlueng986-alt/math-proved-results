/-
  P12_OEIS_A261041.lean
  Complete formalization of Gus Wiseman's OEIS A261041 conjecture (proved):
  Explicit canonical bijection Phi : A_n -> B_n and inverse Psi : B_n -> A_n.
  Pure Lean 4.14.0 Init, zero sorry, zero axioms.
-/

namespace P12_OEIS_A261041

def skip (c x : Nat) : Nat :=
  if x < c then x else x + 1

def unskip (c y : Nat) : Nat :=
  if y < c then y else y - 1

theorem skip_bounds {c x t : Nat} (hx1 : 1 ≤ x) (hxt : x ≤ t)
    (hc1 : 1 ≤ c) (hct : c ≤ t + 1) :
    1 ≤ skip c x ∧ skip c x ≤ t + 1 ∧ skip c x ≠ c := by
  unfold skip
  split <;> omega

theorem unskip_bounds {c y t : Nat} (hy1 : 1 ≤ y) (hyt : y ≤ t + 1)
    (hyc : y ≠ c) (hc1 : 1 ≤ c) (hct : c ≤ t + 1) :
    1 ≤ unskip c y ∧ unskip c y ≤ t := by
  unfold unskip
  split <;> omega

theorem unskip_skip {c x : Nat} (hx1 : 1 ≤ x) :
    unskip c (skip c x) = x := by
  unfold skip unskip
  split <;> (try split) <;> omega

theorem skip_unskip {c y : Nat} (hyc : y ≠ c) :
    skip c (unskip c y) = y := by
  unfold skip unskip
  split <;> (try split) <;> omega

def skip2 (a b r : Nat) : Nat :=
  if a < b then skip b (skip a r) else skip a (skip b r)

def unskip2 (a b y : Nat) : Nat :=
  if a < b then unskip a (unskip b y) else unskip b (unskip a y)

theorem skip2_bounds {a b r t : Nat} (hr1 : 1 ≤ r) (hrt : r + 1 ≤ t)
    (ha1 : 1 ≤ a) (hat : a ≤ t + 1) (hb1 : 1 ≤ b) (hbt : b ≤ t + 1) (hab : a ≠ b) :
    1 ≤ skip2 a b r ∧ skip2 a b r ≤ t + 1 ∧ skip2 a b r ≠ a ∧ skip2 a b r ≠ b := by
  unfold skip2 skip
  split <;> split <;> split <;> omega

theorem unskip2_bounds {a b y t : Nat} (hy1 : 1 ≤ y) (hyt : y ≤ t + 1)
    (hya : y ≠ a) (hyb : y ≠ b)
    (ha1 : 1 ≤ a) (hat : a ≤ t + 1) (hb1 : 1 ≤ b) (hbt : b ≤ t + 1) (hab : a ≠ b) :
    1 ≤ unskip2 a b y ∧ unskip2 a b y + 1 ≤ t := by
  unfold unskip2 unskip
  split <;> split <;> split <;> omega

theorem unskip2_skip2 {a b r : Nat} (hr1 : 1 ≤ r) (hab : a ≠ b) :
    unskip2 a b (skip2 a b r) = r := by
  unfold skip2 unskip2
  split
  · have h1 : 1 ≤ skip a r := by unfold skip; split <;> omega
    rw [unskip_skip h1, unskip_skip hr1]
  · have h1 : 1 ≤ skip b r := by unfold skip; split <;> omega
    rw [unskip_skip h1, unskip_skip hr1]

theorem skip2_unskip2 {a b y : Nat} (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) :
    skip2 a b (unskip2 a b y) = y := by
  unfold skip2 unskip2
  split
  · rename_i hlt
    have h1 : unskip b y ≠ a := by unfold unskip; split <;> omega
    rw [skip_unskip h1, skip_unskip hyb]
  · rename_i hge
    have h1 : unskip a y ≠ b := by unfold unskip; split <;> omega
    rw [skip_unskip h1, skip_unskip hya]

def Inv (t lastW uPrev uCur : Nat) : Prop :=
  lastW ≤ t ∧
  1 ≤ uPrev ∧ uPrev ≤ t + 1 ∧
  1 ≤ uCur ∧ uCur ≤ t + 1 ∧
  (lastW = 0 ↔ uPrev = uCur)

def ValidA (t lastW : Nat) : List Nat → Prop
  | [] => True
  | wm :: ws =>
    wm ≤ t + 1 ∧
    (lastW > 0 → wm ≠ lastW) ∧
    ValidA (if wm = t + 1 then t + 1 else t) wm ws

def ValidB (s uPrev uCur : Nat) : List Nat → Prop
  | [] => True
  | uNext :: us =>
    1 ≤ uNext ∧ uNext ≤ s + 1 ∧
    (uPrev ≠ uCur → uNext ≠ uPrev) ∧
    ValidB (if uNext = s + 1 then s + 1 else s) uCur uNext us

def IsValidA (w : List Nat) : Prop := ValidA 0 0 w

def IsValidB : List Nat → Prop
  | [] => False
  | u1 :: us => u1 = 1 ∧ ValidB 1 1 1 us

def stepPhi (t lastW uPrev uCur wm : Nat) : Nat :=
  if wm = 0 then uCur
  else if wm = t + 1 then t + 2
  else if lastW = 0 then skip uCur wm
  else skip2 uPrev uCur (unskip lastW wm)

def stepPsi (t lastW uPrev uCur uNext : Nat) : Nat :=
  if uNext = uCur then 0
  else if uNext = t + 2 then t + 1
  else if uPrev = uCur then unskip uCur uNext
  else skip lastW (unskip2 uPrev uCur uNext)

def phiAux (t lastW uPrev uCur : Nat) : List Nat → List Nat
  | [] => []
  | wm :: ws =>
    let uNext := stepPhi t lastW uPrev uCur wm
    let tNext := if wm = t + 1 then t + 1 else t
    uNext :: phiAux tNext wm uCur uNext ws

def psiAux (t lastW uPrev uCur : Nat) : List Nat → List Nat
  | [] => []
  | uNext :: us =>
    let wm := stepPsi t lastW uPrev uCur uNext
    let tNext := if uNext = t + 2 then t + 1 else t
    wm :: psiAux tNext wm uCur uNext us

def phi (w : List Nat) : List Nat :=
  1 :: phiAux 0 0 1 1 w

def psi : List Nat → List Nat
  | [] => []
  | _ :: us => psiAux 0 0 1 1 us

theorem stepPhi_props {t lastW uPrev uCur wm : Nat}
    (hInv : Inv t lastW uPrev uCur)
    (hwm : wm ≤ t + 1) (hAdj : lastW > 0 → wm ≠ lastW) :
    let uNext := stepPhi t lastW uPrev uCur wm
    1 ≤ uNext ∧ uNext ≤ t + 2 ∧
    (uPrev ≠ uCur → uNext ≠ uPrev) ∧
    (uNext = uCur ↔ wm = 0) ∧
    (uNext = t + 2 ↔ wm = t + 1) ∧
    Inv (if wm = t + 1 then t + 1 else t) wm uCur uNext := by
  rcases hInv with ⟨hlt, hp1, hpt, hc1, hct, hiff⟩
  dsimp only [stepPhi]
  by_cases h0 : wm = 0
  · simp only [h0, ↓reduceIte]
    have hne : (0 : Nat) ≠ t + 1 := by omega
    simp only [hne, ↓reduceIte]
    refine ⟨hc1, by omega, fun hne' => hne'.symm, by simp, (by constructor <;> (intro h; first | exact h.elim | omega)), ?_⟩
    exact ⟨by omega, hc1, hct, hc1, hct, by simp⟩
  · simp only [h0, ↓reduceIte]
    by_cases hnew : wm = t + 1
    · simp only [hnew, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, (by constructor <;> (intro h; first | exact h.elim | omega)), by simp, ?_⟩
      exact ⟨by omega, hc1, by omega, by omega, by omega, (by constructor <;> (intro h; first | exact h.elim | omega))⟩
    · simp only [hnew, ↓reduceIte]
      by_cases hl0 : lastW = 0
      · simp only [hl0, ↓reduceIte]
        have hsb := skip_bounds (c := uCur) (x := wm) (t := t) (by omega) (by omega) hc1 hct
        have heq : uPrev = uCur := hiff.mp hl0
        refine ⟨hsb.1, by omega, fun hne' => (hne' heq).elim, (by constructor <;> (intro h; first | exact h.elim | omega)), (by constructor <;> (intro h; first | exact h.elim | omega)), ?_⟩
        exact ⟨by omega, hc1, hct, hsb.1, hsb.2.1, (by constructor <;> (intro h; first | exact h.elim | omega))⟩
      · simp only [hl0, ↓reduceIte]
        have hne_u : uPrev ≠ uCur := fun h => hl0 (hiff.mpr h)
        have hne_w : wm ≠ lastW := hAdj (by omega)
        have hub := unskip_bounds (c := lastW) (y := wm) (t := t - 1)
          (by omega) (by omega) hne_w (by omega) (by omega)
        have hsb := skip2_bounds (a := uPrev) (b := uCur) (r := unskip lastW wm) (t := t)
          hub.1 (by omega) hp1 hpt hc1 hct hne_u
        refine ⟨hsb.1, by omega, fun _ => hsb.2.2.1, (by constructor <;> (intro h; first | exact h.elim | omega)), (by constructor <;> (intro h; first | exact h.elim | omega)), ?_⟩
        exact ⟨by omega, hc1, hct, hsb.1, hsb.2.1, (by constructor <;> (intro h; first | exact h.elim | omega))⟩

theorem stepPsi_props {t lastW uPrev uCur uNext : Nat}
    (hInv : Inv t lastW uPrev uCur)
    (hu1 : 1 ≤ uNext) (hut : uNext ≤ t + 2) (hAdj : uPrev ≠ uCur → uNext ≠ uPrev) :
    let wm := stepPsi t lastW uPrev uCur uNext
    wm ≤ t + 1 ∧
    (lastW > 0 → wm ≠ lastW) ∧
    (wm = 0 ↔ uNext = uCur) ∧
    (wm = t + 1 ↔ uNext = t + 2) ∧
    Inv (if uNext = t + 2 then t + 1 else t) wm uCur uNext := by
  rcases hInv with ⟨hlt, hp1, hpt, hc1, hct, hiff⟩
  dsimp only [stepPsi]
  by_cases heq : uNext = uCur
  · simp only [heq, ↓reduceIte]
    have hne : uCur ≠ t + 2 := by omega
    simp only [hne, ↓reduceIte]
    refine ⟨by omega, by omega, by simp, (by constructor <;> (intro h; first | exact h.elim | omega)), ?_⟩
    exact ⟨by omega, hc1, hct, hc1, hct, by simp⟩
  · simp only [heq, ↓reduceIte]
    by_cases hnew : uNext = t + 2
    · simp only [hnew, ↓reduceIte]
      refine ⟨by omega, by omega, (by constructor <;> (intro h; first | exact h.elim | omega)), by simp, ?_⟩
      exact ⟨by omega, hc1, by omega, by omega, by omega, (by constructor <;> (intro h; first | exact h.elim | omega))⟩
    · simp only [hnew, ↓reduceIte]
      by_cases hpu : uPrev = uCur
      · simp only [hpu, ↓reduceIte]
        have hl0 : lastW = 0 := hiff.mpr hpu
        have hub := unskip_bounds (c := uCur) (y := uNext) (t := t)
          hu1 (by omega) heq hc1 hct
        refine ⟨by omega, by omega, (by constructor <;> (intro h; first | exact h.elim | omega)), (by constructor <;> (intro h; first | exact h.elim | omega)), ?_⟩
        exact ⟨hub.2, hc1, hct, hu1, by omega, (by constructor <;> (intro h; first | exact h.elim | omega))⟩
      · simp only [hpu, ↓reduceIte]
        have hlpos : lastW > 0 := by
          have : lastW ≠ 0 := fun h => hpu (hiff.mp h)
          omega
        have htge : t ≥ 1 := by omega
        have hnp : uNext ≠ uPrev := hAdj hpu
        have hub2 := unskip2_bounds (a := uPrev) (b := uCur) (y := uNext) (t := t)
          hu1 (by omega) hnp heq hp1 hpt hc1 hct hpu
        have hsb := skip_bounds (c := lastW) (x := unskip2 uPrev uCur uNext) (t := t - 1)
          hub2.1 (by omega) hlpos (by omega)
        have hsb_le : skip lastW (unskip2 uPrev uCur uNext) ≤ t := by omega
        refine ⟨by omega, fun _ => hsb.2.2, (by constructor <;> (intro h; first | exact h.elim | omega)), (by constructor <;> (intro h; first | exact h.elim | omega)), ?_⟩
        exact ⟨hsb_le, hc1, hct, hu1, by omega, (by constructor <;> (intro h; first | exact h.elim | omega))⟩

theorem stepPsi_stepPhi {t lastW uPrev uCur wm : Nat}
    (hInv : Inv t lastW uPrev uCur)
    (hwm : wm ≤ t + 1) (hAdj : lastW > 0 → wm ≠ lastW) :
    stepPsi t lastW uPrev uCur (stepPhi t lastW uPrev uCur wm) = wm := by
  have hp := stepPhi_props hInv hwm hAdj
  rcases hInv with ⟨hlt, hp1, hpt, hc1, hct, hiff⟩
  dsimp only [stepPhi, stepPsi] at hp ⊢
  by_cases h0 : wm = 0
  · simp [h0]
  · by_cases hnew : wm = t + 1
    · have hne : t + 2 ≠ uCur := by omega
      simp [h0, hnew, hne]
    · by_cases hl0 : lastW = 0
      · have hpu : uPrev = uCur := hiff.mp hl0
        have hsb := skip_bounds (c := uCur) (x := wm) (t := t) (by omega) (by omega) hc1 hct
        have hne1 : skip uCur wm ≠ uCur := hsb.2.2
        have hne2 : skip uCur wm ≠ t + 2 := by omega
        simp only [h0, hnew, hl0, hpu, hne1, hne2, ↓reduceIte]
        exact unskip_skip (by omega)
      · have hpu : uPrev ≠ uCur := fun h => hl0 (hiff.mpr h)
        have hne_w : wm ≠ lastW := hAdj (by omega)
        have hub := unskip_bounds (c := lastW) (y := wm) (t := t - 1)
          (by omega) (by omega) hne_w (by omega) (by omega)
        have hsb := skip2_bounds (a := uPrev) (b := uCur) (r := unskip lastW wm) (t := t)
          hub.1 (by omega) hp1 hpt hc1 hct hpu
        have hne1 : skip2 uPrev uCur (unskip lastW wm) ≠ uCur := hsb.2.2.2
        have hne2 : skip2 uPrev uCur (unskip lastW wm) ≠ t + 2 := by omega
        simp only [h0, hnew, hl0, hpu, hne1, hne2, ↓reduceIte]
        rw [unskip2_skip2 hub.1 hpu, skip_unskip hne_w]

theorem stepPhi_stepPsi {t lastW uPrev uCur uNext : Nat}
    (hInv : Inv t lastW uPrev uCur)
    (hu1 : 1 ≤ uNext) (hut : uNext ≤ t + 2) (hAdj : uPrev ≠ uCur → uNext ≠ uPrev) :
    stepPhi t lastW uPrev uCur (stepPsi t lastW uPrev uCur uNext) = uNext := by
  rcases hInv with ⟨hlt, hp1, hpt, hc1, hct, hiff⟩
  dsimp only [stepPhi, stepPsi]
  by_cases heq : uNext = uCur
  · simp [heq]
  · by_cases hnew : uNext = t + 2
    · have h0 : t + 1 ≠ 0 := by omega
      have hne2 : t + 2 ≠ uCur := by omega
      simp [heq, hnew, h0, hne2]
    · by_cases hpu : uPrev = uCur
      · have hl0 : lastW = 0 := hiff.mpr hpu
        have hub := unskip_bounds (c := uCur) (y := uNext) (t := t)
          hu1 (by omega) heq hc1 hct
        have h0 : unskip uCur uNext ≠ 0 := by omega
        have hn : unskip uCur uNext ≠ t + 1 := by omega
        simp only [heq, hnew, hpu, hl0, h0, hn, ↓reduceIte]
        exact skip_unskip heq
      · have hl0 : lastW ≠ 0 := fun h => hpu (hiff.mp h)
        have hnp : uNext ≠ uPrev := hAdj hpu
        have hub2 := unskip2_bounds (a := uPrev) (b := uCur) (y := uNext) (t := t)
          hu1 (by omega) hnp heq hp1 hpt hc1 hct hpu
        have hsb := skip_bounds (c := lastW) (x := unskip2 uPrev uCur uNext) (t := t - 1)
          hub2.1 (by omega) (by omega) (by omega)
        have h0 : skip lastW (unskip2 uPrev uCur uNext) ≠ 0 := by omega
        have hn : skip lastW (unskip2 uPrev uCur uNext) ≠ t + 1 := by omega
        simp only [heq, hnew, hpu, hl0, h0, hn, ↓reduceIte]
        rw [unskip_skip hub2.1, skip2_unskip2 hnp heq hpu]

theorem phiAux_valid : ∀ (w : List Nat) (t lastW uPrev uCur : Nat),
    Inv t lastW uPrev uCur → ValidA t lastW w →
    ValidB (t + 1) uPrev uCur (phiAux t lastW uPrev uCur w)
  | [], _, _, _, _, _, _ => trivial
  | wm :: ws, t, lastW, uPrev, uCur, hInv, ⟨hwm, hAdj, hws⟩ => by
    have hp := stepPhi_props hInv hwm hAdj
    rcases hp with ⟨h1, h2, h3, _, h5, hInvNext⟩
    dsimp only [phiAux, ValidB]
    refine ⟨h1, h2, h3, ?_⟩
    have hEqT : (if stepPhi t lastW uPrev uCur wm = t + 2 then t + 2 else t + 1) =
        (if wm = t + 1 then t + 1 else t) + 1 := by
      by_cases h : wm = t + 1
      · have h' : stepPhi t lastW uPrev uCur wm = t + 2 := h5.mpr h
        rw [if_pos h', if_pos h]
      · have h' : stepPhi t lastW uPrev uCur wm ≠ t + 2 := fun hh => h (h5.mp hh)
        rw [if_neg h', if_neg h]
    rw [hEqT]
    exact phiAux_valid ws _ wm uCur (stepPhi t lastW uPrev uCur wm) hInvNext hws

theorem psiAux_valid : ∀ (us : List Nat) (t lastW uPrev uCur : Nat),
    Inv t lastW uPrev uCur → ValidB (t + 1) uPrev uCur us →
    ValidA t lastW (psiAux t lastW uPrev uCur us)
  | [], _, _, _, _, _, _ => trivial
  | uNext :: us, t, lastW, uPrev, uCur, hInv, ⟨h1, h2, h3, hus⟩ => by
    have hp := stepPsi_props hInv h1 h2 h3
    rcases hp with ⟨hwm, hAdj, _, h5, hInvNext⟩
    dsimp only [psiAux, ValidA]
    refine ⟨hwm, hAdj, ?_⟩
    have hEqT : (if stepPsi t lastW uPrev uCur uNext = t + 1 then t + 1 else t) =
        (if uNext = t + 2 then t + 1 else t) := by
      by_cases h : uNext = t + 2
      · have h' : stepPsi t lastW uPrev uCur uNext = t + 1 := h5.mpr h
        rw [if_pos h', if_pos h]
      · have h' : stepPsi t lastW uPrev uCur uNext ≠ t + 1 := fun hh => h (h5.mp hh)
        rw [if_neg h', if_neg h]
    have hEqS : (if uNext = t + 2 then t + 2 else t + 1) =
        (if uNext = t + 2 then t + 1 else t) + 1 := by
      split <;> omega
    rw [hEqT]
    rw [hEqS] at hus
    exact psiAux_valid us _ (stepPsi t lastW uPrev uCur uNext) uCur uNext hInvNext hus

theorem psiAux_phiAux : ∀ (w : List Nat) (t lastW uPrev uCur : Nat),
    Inv t lastW uPrev uCur → ValidA t lastW w →
    psiAux t lastW uPrev uCur (phiAux t lastW uPrev uCur w) = w
  | [], _, _, _, _, _, _ => rfl
  | wm :: ws, t, lastW, uPrev, uCur, hInv, ⟨hwm, hAdj, hws⟩ => by
    have hp := stepPhi_props hInv hwm hAdj
    rcases hp with ⟨_, _, _, _, h5, hInvNext⟩
    have hstep := stepPsi_stepPhi hInv hwm hAdj
    have hEqT : (if stepPhi t lastW uPrev uCur wm = t + 2 then t + 1 else t) =
        (if wm = t + 1 then t + 1 else t) := by
      by_cases h : wm = t + 1
      · have h' : stepPhi t lastW uPrev uCur wm = t + 2 := h5.mpr h
        rw [if_pos h', if_pos h]
      · have h' : stepPhi t lastW uPrev uCur wm ≠ t + 2 := fun hh => h (h5.mp hh)
        rw [if_neg h', if_neg h]
    dsimp only [phiAux, psiAux]
    rw [hstep, hEqT]
    exact congrArg (wm :: ·) (psiAux_phiAux ws _ wm uCur (stepPhi t lastW uPrev uCur wm) hInvNext hws)

theorem phiAux_psiAux : ∀ (us : List Nat) (t lastW uPrev uCur : Nat),
    Inv t lastW uPrev uCur → ValidB (t + 1) uPrev uCur us →
    phiAux t lastW uPrev uCur (psiAux t lastW uPrev uCur us) = us
  | [], _, _, _, _, _, _ => rfl
  | uNext :: us, t, lastW, uPrev, uCur, hInv, ⟨h1, h2, h3, hus⟩ => by
    have hp := stepPsi_props hInv h1 h2 h3
    rcases hp with ⟨_, _, _, h5, hInvNext⟩
    have hstep := stepPhi_stepPsi hInv h1 h2 h3
    have hEqT : (if stepPsi t lastW uPrev uCur uNext = t + 1 then t + 1 else t) =
        (if uNext = t + 2 then t + 1 else t) := by
      by_cases h : uNext = t + 2
      · have h' : stepPsi t lastW uPrev uCur uNext = t + 1 := h5.mpr h
        rw [if_pos h', if_pos h]
      · have h' : stepPsi t lastW uPrev uCur uNext ≠ t + 1 := fun hh => h (h5.mp hh)
        rw [if_neg h', if_neg h]
    have hEqS : (if uNext = t + 2 then t + 2 else t + 1) =
        (if uNext = t + 2 then t + 1 else t) + 1 := by
      split <;> omega
    dsimp only [psiAux, phiAux]
    rw [hstep, hEqT]
    rw [hEqS] at hus
    exact congrArg (uNext :: ·) (phiAux_psiAux us _ (stepPsi t lastW uPrev uCur uNext) uCur uNext hInvNext hus)

theorem phiAux_length : ∀ (w : List Nat) (t lastW uPrev uCur : Nat),
    (phiAux t lastW uPrev uCur w).length = w.length
  | [], _, _, _, _ => rfl
  | wm :: ws, t, lastW, uPrev, uCur => by
    dsimp only [phiAux, List.length]
    exact congrArg Nat.succ (phiAux_length ws _ _ _ _)

private theorem inv_init : Inv 0 0 1 1 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by simp⟩

theorem phi_valid (w : List Nat) (hw : IsValidA w) : IsValidB (phi w) :=
  ⟨rfl, phiAux_valid w 0 0 1 1 inv_init hw⟩

theorem psi_valid : ∀ (u : List Nat), IsValidB u → IsValidA (psi u)
  | [], h => False.elim h
  | _ :: us, ⟨_, hus⟩ => psiAux_valid us 0 0 1 1 inv_init hus

theorem psi_phi (w : List Nat) (hw : IsValidA w) : psi (phi w) = w :=
  psiAux_phiAux w 0 0 1 1 inv_init hw

theorem phi_psi : ∀ (u : List Nat), IsValidB u → phi (psi u) = u
  | [], h => False.elim h
  | u1 :: us, ⟨hu1, hus⟩ => by
    subst hu1
    dsimp only [phi, psi]
    exact congrArg (1 :: ·) (phiAux_psiAux us 0 0 1 1 inv_init hus)

theorem phi_length (w : List Nat) : (phi w).length = w.length + 1 := by
  dsimp only [phi, List.length]
  exact congrArg Nat.succ (phiAux_length w 0 0 1 1)

end P12_OEIS_A261041

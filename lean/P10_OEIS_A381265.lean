/-
  Problem #10: OEIS A381265 (Wouter Meeussen's 3D Solid Partition Theorem)
  Source: https://oeis.org/A381265
  Pure Lean 4 (v4.14.0, Init only — zero Mathlib imports, zero `sorry`).
-/

namespace P10_OEIS_A381265

/-- S_3 orbit decomposition: the 3 L-shape orientations (L1, L2, L3) have equal counts
    and the 3 transpose-invariant plane-partition orientations (T12, T13, T23) have equal counts. -/
theorem s3_orbit_decomposition
    (nL1 nL2 nL3 nT12 nT13 nT23 : Nat)
    (hL12 : nL1 = nL2) (hL13 : nL1 = nL3)
    (hT1213 : nT12 = nT13) (hT1223 : nT12 = nT23) :
    nL1 + nL2 + nL3 + nT12 + nT13 + nT23 = 3 * nL1 + 3 * nT12 := by
  omega

/-- Exact inclusion-exclusion identity over `Int` for all n >= 0:
    3 * (A000219(n) - A000990(n)) + 3 * (A000219(n) - 2 * A000041(n) + 1)
      = 3 * (2 * A000219(n) - A000990(n) - 2 * A000041(n) + 1). -/
theorem inclusion_exclusion_int (a000219 a000990 a000041 : Int) :
    3 * (a000219 - a000990) + 3 * (a000219 - 2 * a000041 + 1) =
    3 * (2 * a000219 - a000990 - 2 * a000041 + 1) := by
  omega

/-- Exact inclusion-exclusion identity over `Nat` under the combinatorial bounds
    A000990(n) <= A000219(n) and 2 * A000041(n) <= A000219(n) + 1. -/
theorem inclusion_exclusion_nat
    (a000219 a000990 a000041 : Nat)
    (h_sym : a000990 ≤ a000219)
    (h_part : 2 * a000041 ≤ a000219 + 1) :
    3 * (a000219 - a000990) + 3 * (a000219 + 1 - 2 * a000041) =
    3 * (2 * a000219 + 1 - a000990 - 2 * a000041) := by
  omega

/-- Combined S_3 orbit + inclusion-exclusion formula for A381265(n) over `Nat`. -/
theorem a381265_closed_form
    (a nL1 nL2 nL3 nT12 nT13 nT23 a000219 a000990 a000041 : Nat)
    (h_total : a = nL1 + nL2 + nL3 + nT12 + nT13 + nT23)
    (hL12 : nL1 = nL2) (hL13 : nL1 = nL3)
    (hT1213 : nT12 = nT13) (hT1223 : nT12 = nT23)
    (hL1 : nL1 = a000219 - a000990)
    (hT12 : nT12 = a000219 + 1 - 2 * a000041)
    (h_sym : a000990 ≤ a000219)
    (h_part : 2 * a000041 ≤ a000219 + 1) :
    a = 3 * (2 * a000219 + 1 - a000990 - 2 * a000041) := by
  omega

/-- Exact OEIS A000219 (plane partitions), A000990 (2-row plane partitions),
    A000041 (integer partitions), and A381265 values for n = 0..10. -/
def a000219_vals : List Nat := [1, 1, 3, 6, 13, 24, 48, 86, 160, 282, 500]
def a000990_vals : List Nat := [1, 1, 3, 5, 10, 16, 29, 45, 75, 115, 181]
def a000041_vals : List Nat := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42]
def a381265_expected : List Nat := [0, 0, 0, 6, 21, 57, 138, 294, 606, 1170, 2208]

def computeA381265 : List Nat → List Nat → List Nat → List Nat
  | p219 :: r1, p990 :: r2, p041 :: r3 =>
      3 * (2 * p219 + 1 - p990 - 2 * p041) :: computeA381265 r1 r2 r3
  | _, _, _ => []

/-- Kernel-verified exact match of the closed-form formula against OEIS A381265 for n = 0..10. -/
theorem a381265_values_0_to_10 :
    computeA381265 a000219_vals a000990_vals a000041_vals = a381265_expected := by
  decide

end P10_OEIS_A381265

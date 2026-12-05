module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_16.Preliminaries
public import Papers.lipics_icalp_2024_16.LinearPowers
public import Papers.lipics_icalp_2024_16.DivisibilitySupport
public import Papers.lipics_icalp_2024_16.Problems
public import Papers.lipics_icalp_2024_16.ETsparseBase
public import Papers.lipics_icalp_2024_16.ETsparse
public import Papers.lipics_icalp_2024_16.ETsparseHom
public import Papers.lipics_icalp_2024_16.ETsparseCompiler
public import Papers.lipics_icalp_2024_16.ETsparseHomCompiler
public import Papers.lipics_icalp_2024_16.GapETsparse
public import Papers.lipics_icalp_2024_16.ETsupport
public import Papers.lipics_icalp_2024_16.ETsupportForward
public import Papers.lipics_icalp_2024_16.ETsupportReverse
public import Papers.lipics_icalp_2024_16.ETsupportCompiler

import Mathlib.Data.Rat.Init
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness of Testing Equivalence to Sparse Polynomials and to Constant-Support Polynomials

Root umbrella module for the Lean 4 formalization of `lipics-icalp-2024-16`
(Omkar Baraskar, Agrim Dewan, Chandan Saha, and Pulkit Sinha, LIPIcs ICALP 2024).

## Main Results

* **Theorem 2 (`ETsparse` and `HomETsparse`)**: `theorem2_part1` (`NP`-hardness of `ETsparse F`
  over any field `F`) and `theorem2_part2` (`NP`-hardness of `HomETsparse F` over any field `F` of
  characteristic `0`).
* **Theorem 8 & Corollary 11 (`GapETsparse` and `s^{1/3 - ε}` approximation)**:
  `theorem8_part1`, `theorem8_part2`, `corollary11_part1`, and `corollary11_part2`.
* **Theorem 16 (`ETsupport` and `(σ + 1)-to-σ ETsupport`)**: `theorem16_ETsupport` and
  `theorem16_ETsupportStep` for every constant `σ ≥ 6` over any field `F` with
  `ringChar F = 0` or `σ + 1 < ringChar F`.
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib.Complexity

/-! ### Non-Vacuity Witnesses -/

example : NPHard encETsparse (ETsparse ℚ) :=
  theorem2_part1 ℚ

example : ∃ inst : Field (ZMod 2), NPHard encETsparse (@ETsparse (ZMod 2) inst) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact ⟨inferInstance, theorem2_part1 (ZMod 2)⟩

example : NPHard encETsparse (HomETsparse ℚ) :=
  theorem2_part2 ℚ

example : PromiseProblem.NPHard encETsparse (GapETsparse ℚ (1 / 6)) :=
  theorem8_part1 ℚ (1 / 6) (by norm_num) (by norm_num)

example : PromiseProblem.NPHard encETsparse (HomGapETsparse ℚ (1 / 6)) :=
  theorem8_part2 ℚ (1 / 6) (by norm_num) (by norm_num)

example (alg : SparsePoly → ℕ)
    (h : ∃ inst : Field (ZMod 2), @ApproximatesSparseOrbitComplexity (ZMod 2) inst (1 / 6) alg) :
    ∃ inst : Field (ZMod 2), NPHard encETsparse (@etGapApproxSet (ZMod 2) inst (1 / 6) alg) := by
  rcases h with ⟨inst, halg⟩
  exact ⟨inst, @corollary11_part1 (ZMod 2) inst (1 / 6) (by norm_num) (by norm_num) alg halg⟩

example : NPHard encETsupport (ETsupport ℚ) :=
  theorem16_ETsupport ℚ (σ := 6) (by decide) (Or.inl ringChar.eq_zero)

example : ∃ p : ℕ, ∃ inst : Field (ZMod p),
    NPHard encSparsePolyBinary (@ETsupportStep (ZMod p) inst 7) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨11, inferInstance, theorem16_ETsupportStep (ZMod 11) (σ := 7) (by decide)
    (Or.inr (by rw [ZMod.ringChar_zmod_n]; decide))⟩

end Papers.lipics_icalp_2024_16

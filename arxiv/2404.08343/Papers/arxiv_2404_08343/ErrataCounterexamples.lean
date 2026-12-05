module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Boqun Zhao,
   Xingqi Zhang, Yuanwei Liu, "On the Impact of Reactive Region on the Near-Field Channel Gain",
   arXiv:2404.08343 (v1), https://arxiv.org/abs/2404.08343. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08343.SystemModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexamples and Sharp Repairs for Source Notation Discrepancies (arXiv:2404.08343v1)

Constructs concrete counterexamples under the standing hypotheses of `arXiv:2404.08343v1` for the
two minor notation discrepancies documented in `README.md#formalization-notes`, together with
their sharp corrected statements:
1. Appendix (`Manuscript.tex:517`): `Φ, Θ ∈ [0, 1]` fails for interior angles `φ, θ ∈ (π/2, π)`;
   the sharp range is `Φ, Θ ∈ [-1, 1]`.
2. Section II.A, eq. (8) (`Manuscript.tex:164`): reusing the single dummy variable `ℓ` in
   `{(mₓ d + ℓ, 0, m_z d + ℓ) | ℓ ∈ [-√A/2, √A/2]}` yields a 1D diagonal segment of 2D area `0`
   rather than a square patch of area `A > 0`.

## Main declarations
* `Papers.arxiv_2404_08343.counterexample_dirCos_not_nonneg`: explicit interior angles
  `φ = 2π/3, θ = 2π/3 ∈ (0, π)` where `dirCosX φ θ < 0` and `dirCosZ θ < 0`.
* `Papers.arxiv_2404_08343.dirCos_mem_Icc_neg_one_one`: sharp range `Φ, Θ ∈ [-1, 1]`.
* `Papers.arxiv_2404_08343.diagonalPatch_volume_zero` and `squarePatch_volume_eq`: 2D Lebesgue
  measure of the single-parameter diagonal segment (`0`) vs. the two-parameter square patch (`A`).

## Source correspondence
* `Manuscript.tex`, lines 164 and 517.
-/

public section

namespace Papers.arxiv_2404_08343

open Real MeasureTheory Set

/-! ### Erratum 1: Sign Range of Direction Cosines `Φ` and `Θ` (`Manuscript.tex:517`) -/

/-- Counterexample to `Φ, Θ ∈ [0, 1]` (`Manuscript.tex:517`): for interior angles
`φ = 2π/3 ∈ (0, π)` and `θ = 2π/3 ∈ (0, π)`, both `Φ = cos φ sin θ = -√3 / 4 < 0` and
`Θ = cos θ = -1 / 2 < 0` lie outside `[0, 1]`. -/
theorem counterexample_dirCos_not_nonneg :
    let φ := 2 * Real.pi / 3
    let θ := 2 * Real.pi / 3
    φ ∈ Ioo 0 Real.pi ∧ θ ∈ Ioo 0 Real.pi ∧
      dirCosX φ θ ∉ Icc (0 : ℝ) 1 ∧ dirCosZ θ ∉ Icc (0 : ℝ) 1 := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hφ : 2 * Real.pi / 3 ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hX : dirCosX (2 * Real.pi / 3) (2 * Real.pi / 3) < 0 := by
    rw [dirCosX_def, hcos, hsin]
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hZ : dirCosZ (2 * Real.pi / 3) < 0 := by
    rw [dirCosZ_def, hcos]
    norm_num
  refine ⟨hφ, hφ, ?_, ?_⟩
  · intro hmem
    linarith [hmem.1]
  · intro hmem
    linarith [hmem.1]

/-- Sharp range repair for `Manuscript.tex:517`: for all `φ, θ ∈ ℝ`, `Φ ∈ [-1, 1]` and
`Θ ∈ [-1, 1]`. -/
theorem dirCos_mem_Icc_neg_one_one (φ θ : ℝ) :
    dirCosX φ θ ∈ Icc (-1 : ℝ) 1 ∧ dirCosZ θ ∈ Icc (-1 : ℝ) 1 :=
  ⟨abs_le.mp (abs_dirCosX_le_one φ θ), abs_le.mp (abs_dirCosZ_le_one θ)⟩

/-! ### Erratum 2: Antenna Element Surface Patch Parameterization (`Manuscript.tex:164`) -/

/-- Projection onto the `x`-`z` plane of the single-parameter diagonal set
`{(mₓ d + ℓ, 0, m_z d + ℓ) | ℓ ∈ [-√A/2, √A/2]}` from `Manuscript.tex:164`. -/
noncomputable def diagonalElementPatch2D (d A : ℝ) (mx mz : ℤ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ l ∈ Icc (-Real.sqrt A / 2) (Real.sqrt A / 2),
    p = ((mx : ℝ) * d + l, (mz : ℝ) * d + l)}

/-- Two-parameter square element patch
`[(mₓ d - √A/2, mₓ d + √A/2)] × [(m_z d - √A/2, m_z d + √A/2)]` of physical area `A`. -/
noncomputable def squareElementPatch2D (d A : ℝ) (mx mz : ℤ) : Set (ℝ × ℝ) :=
  Icc ((mx : ℝ) * d - Real.sqrt A / 2) ((mx : ℝ) * d + Real.sqrt A / 2) ×ˢ
    Icc ((mz : ℝ) * d - Real.sqrt A / 2) ((mz : ℝ) * d + Real.sqrt A / 2)

/-- Counterexample to `Manuscript.tex:164`: the single-parameter set `diagonalElementPatch2D` is
contained in an affine line in `ℝ × ℝ` and therefore has 2D Lebesgue measure `0 ≠ A` for `A > 0`. -/
theorem diagonalPatch_volume_zero (d A : ℝ) (mx mz : ℤ) :
    volume (diagonalElementPatch2D d A mx mz) = 0 := by
  let L : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - p.2 = (mx : ℝ) * d - (mz : ℝ) * d}
  have hsub : diagonalElementPatch2D d A mx mz ⊆ L := by
    rintro p ⟨l, _, rfl⟩
    change ((mx : ℝ) * d + l) - ((mz : ℝ) * d + l) = (mx : ℝ) * d - (mz : ℝ) * d
    ring
  refine measure_mono_null hsub ?_
  have hmeas : MeasurableSet L :=
    isClosed_eq (continuous_fst.sub continuous_snd) continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' L) = 0 := by
    intro x
    have heq : Prod.mk x ⁻¹' L = {x - ((mx : ℝ) * d - (mz : ℝ) * d)} := by
      ext z
      simp only [L, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [heq, Real.volume_singleton]
  simp [hslice]

/-- Sharp repair for `Manuscript.tex:164`: for `A ≥ 0`, the two-parameter square patch
`squareElementPatch2D` has 2D Lebesgue measure `ENNReal.ofReal A`. -/
theorem squarePatch_volume_eq {A : ℝ} (hA : 0 ≤ A) (d : ℝ) (mx mz : ℤ) :
    volume (squareElementPatch2D d A mx mz) = ENNReal.ofReal A := by
  rw [squareElementPatch2D, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  have hlen :
      ((mx : ℝ) * d + Real.sqrt A / 2) - ((mx : ℝ) * d - Real.sqrt A / 2) = Real.sqrt A := by
    ring
  have hlen2 :
      ((mz : ℝ) * d + Real.sqrt A / 2) - ((mz : ℝ) * d - Real.sqrt A / 2) = Real.sqrt A := by
    ring
  rw [hlen, hlen2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg A), Real.mul_self_sqrt hA]

end Papers.arxiv_2404_08343

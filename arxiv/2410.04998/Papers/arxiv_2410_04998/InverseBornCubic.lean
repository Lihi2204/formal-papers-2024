module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas DeFilippis, Shari Moskow, John C
   Schotland, "Nonlinearity helps the convergence of the inverse Born series", arXiv:2410.04998v2,
   https://arxiv.org/abs/2410.04998v2, DOI: https://doi.org/10.1088/1361-6420/ad92a1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04998.BornSeries
public import Papers.arxiv_2410_04998.InverseBornAbstract

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.Order.Field

/-!
# Inverse Born Series for the Cubic Kerr Problem (`arXiv:2410.04998` §4)

This module formalizes Section 4 (`Inverse Born Series`, `nonlninearonly.tex:178-230`) of
DeFilippis–Moskow–Schotland (`arXiv:2410.04998`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Convergence and error radii (`cubicIbsC`, `cubicIbsRadius`, `cubicIbsErrorRadius`)**: defines
   the Section 4 constants and bridges them directly to `ibsC`, `ibsRadius`, and `ibsErrorRadius`
   at `ν_abs = cubicNu u₀ * cubicK u₀ * kernelMu Ω k G` and `μ_abs = cubicK u₀ * kernelMu Ω k G`.
2. **Theorem 1 (`cubic_ibs_converges`, `thm:conv_inv`)**: proves that
   `‖𝒦₁ φ‖ < cubicIbsRadius Ω k G 𝒦₁ u₀` automatically forces `0 < kernelMu Ω k G` and
   `0 < ‖u₀‖`, and implies summability and absolute summability of the inverse Born series
   `∑' m, inverseBornTerm (bornBoundaryOp hΩ k hG u₀) 𝒦₁ (m + 1) φ` in `LInfty Ω` with norm sum
   strictly below `cubicIbsErrorRadius Ω k G 𝒦₁ u₀`.
3. **Theorem 2 (`cubic_ibs_error_bound`, `thm:error`)**: proves the explicit reconstruction error
   estimate for both general `HasSum` forward series data (`cubic_ibs_error_bound`) and solutions
   to the forward Kerr fixed-point equation (`cubic_ibs_error_bound_of_kerr_forward`,
   `cubic_ibs_error_bound_of_prodSeries`).
4. **Cubic scaling theorem (`nonlninearonly.tex:229`)**: proves invariance of
   `(81 / 8) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖^3` and `cubicIbsC`, inverse-square growth of
   `cubicIbsRadius` and `cubicIbsErrorRadius` as `γ → 0⁺`, convergence for arbitrarily strong data
   or contrast, invariance of `𝒦₁ (K₁ β)`, and uniform small-`γ` error prefactor boundedness.

## Main declarations

* `Papers.«arxiv-2410.04998».cubicIbsC`
* `Papers.«arxiv-2410.04998».cubicIbsRadius`
* `Papers.«arxiv-2410.04998».cubicIbsErrorRadius`
* `Papers.«arxiv-2410.04998».cubicIbsC_eq`
* `Papers.«arxiv-2410.04998».cubicIbsRadius_eq`
* `Papers.«arxiv-2410.04998».cubicIbsErrorRadius_eq`
* `Papers.«arxiv-2410.04998».cubic_ibs_converges`
* `Papers.«arxiv-2410.04998».cubic_ibs_error_bound`
* `Papers.«arxiv-2410.04998».cubic_ibs_error_bound_of_kerr_forward`
* `Papers.«arxiv-2410.04998».tendsto_cubicIbsRadius_nhdsGT_zero`
* `Papers.«arxiv-2410.04998».exists_cubic_ibs_converges_of_smul`
* `Papers.«arxiv-2410.04998».exists_cubic_ibs_error_bound_of_small_smul`

## Source correspondence

* `nonlninearonly.tex` (`arXiv:2410.04998`, Section 4,
  lines 178–230, Theorems 1–2 `thm:conv_inv` / `thm:error` and the cubic scaling remark).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2410_04998

section CubicIbsRadii

variable {d : ℕ}

/-- Auxiliary constant `C = max 2 ((81 / 8) * μ * ‖𝒦₁‖ * ‖u₀‖^3)` from Theorem 1
(`thm:conv_inv`, `nonlninearonly.tex:199`). -/
noncomputable def cubicIbsC (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) : ℝ :=
  max 2 ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3)

theorem cubicIbsC_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    cubicIbsC Ω k G 𝒦₁ u₀ = max 2 ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) := by
  rw [cubicIbsC]

theorem cubicIbsC_ge_two (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    2 ≤ cubicIbsC Ω k G 𝒦₁ u₀ := by
  rw [cubicIbsC_def]
  exact le_max_left 2 _

theorem cubicIbsC_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    0 ≤ cubicIbsC Ω k G 𝒦₁ u₀ :=
  le_trans (by norm_num) (cubicIbsC_ge_two Ω k G 𝒦₁ u₀)

/-- Convergence radius `r` for the cubic inverse Born series from Theorem 1
(`thm:conv_inv`, `nonlninearonly.tex:197`). -/
noncomputable def cubicIbsRadius (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) : ℝ :=
  (2 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) *
    (Real.sqrt (16 * (cubicIbsC Ω k G 𝒦₁ u₀) ^ 2 + 1) - 4 * cubicIbsC Ω k G 𝒦₁ u₀)

theorem cubicIbsRadius_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    cubicIbsRadius Ω k G 𝒦₁ u₀ =
      (2 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) *
        (Real.sqrt (16 * (cubicIbsC Ω k G 𝒦₁ u₀) ^ 2 + 1) - 4 * cubicIbsC Ω k G 𝒦₁ u₀) := by
  rw [cubicIbsRadius]

/-- Error-estimate threshold radius for `max ‖β‖ ‖β̃‖` from Theorem 2
(`thm:error`, eq. `M_bound`, `nonlninearonly.tex:206`). -/
noncomputable def cubicIbsErrorRadius (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) : ℝ :=
  (4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) *
    (1 - Real.sqrt (((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
      (1 + (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3)))

theorem cubicIbsErrorRadius_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    cubicIbsErrorRadius Ω k G 𝒦₁ u₀ =
      (4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) *
        (1 - Real.sqrt (((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
          (1 + (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3))) := by
  rw [cubicIbsErrorRadius]

private lemma norm_opNorm_mul_cubicNu_mul_cubicK (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    ‖𝒦₁‖ * (cubicNu u₀ * cubicK u₀ * kernelMu Ω k G) =
      (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3 := by
  rw [cubicNu_def, cubicK_def]
  ring

/-- Bridge between `cubicIbsC` and `ibsC` at `ν_abs = cubicNu u₀ * cubicK u₀ * kernelMu Ω k G`. -/
theorem cubicIbsC_eq (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    cubicIbsC Ω k G 𝒦₁ u₀ = ibsC ‖𝒦₁‖ (cubicNu u₀ * cubicK u₀ * kernelMu Ω k G) := by
  rw [cubicIbsC_def, ibsC_def, norm_opNorm_mul_cubicNu_mul_cubicK]

/-- Bridge between `cubicIbsRadius` and `ibsRadius` at
`ν_abs = cubicNu u₀ * cubicK u₀ * kernelMu Ω k G` and `μ_abs = cubicK u₀ * kernelMu Ω k G`. -/
theorem cubicIbsRadius_eq (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    cubicIbsRadius Ω k G 𝒦₁ u₀ =
      ibsRadius ‖𝒦₁‖ (cubicNu u₀ * cubicK u₀ * kernelMu Ω k G) (cubicK u₀ * kernelMu Ω k G) := by
  rw [cubicIbsRadius_def, ibsRadius_def, ← cubicIbsC_eq]
  congr 1
  rw [cubicK_def]
  have h : 2 * ((27 / 4 : ℝ) * ‖u₀‖ ^ 2 * kernelMu Ω k G) =
      (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) / 2 := by ring
  rw [h, one_div_div]

/-- Bridge between `cubicIbsErrorRadius` and `ibsErrorRadius` at
`ν_abs = cubicNu u₀ * cubicK u₀ * kernelMu Ω k G` and `μ_abs = cubicK u₀ * kernelMu Ω k G`. -/
theorem cubicIbsErrorRadius_eq (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    cubicIbsErrorRadius Ω k G 𝒦₁ u₀ =
      ibsErrorRadius ‖𝒦₁‖ (cubicNu u₀ * cubicK u₀ * kernelMu Ω k G)
        (cubicK u₀ * kernelMu Ω k G) := by
  rw [cubicIbsErrorRadius_def, ibsErrorRadius_def, norm_opNorm_mul_cubicNu_mul_cubicK]
  congr 1
  rw [cubicK_def]
  have h : (27 / 4 : ℝ) * ‖u₀‖ ^ 2 * kernelMu Ω k G =
      (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) / 4 := by ring
  rw [h, one_div_div]

theorem cubicIbsRadius_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    0 ≤ cubicIbsRadius Ω k G 𝒦₁ u₀ := by
  rw [cubicIbsRadius_def]
  have h1 : 0 ≤ 2 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) :=
    div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (kernelMu_nonneg Ω k G))
      (sq_nonneg _))
  have hC : 0 ≤ cubicIbsC Ω k G 𝒦₁ u₀ := cubicIbsC_nonneg Ω k G 𝒦₁ u₀
  have h2 : 4 * cubicIbsC Ω k G 𝒦₁ u₀ ≤ Real.sqrt (16 * (cubicIbsC Ω k G 𝒦₁ u₀) ^ 2 + 1) :=
    (Real.lt_sqrt_of_sq_lt (by nlinarith)).le
  exact mul_nonneg h1 (sub_nonneg.mpr h2)

theorem cubicIbsRadius_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    {u₀ : C(closure Ω × frontier Ω, ℝ)} (hμ : 0 < kernelMu Ω k G) (hu₀ : u₀ ≠ 0) :
    0 < cubicIbsRadius Ω k G 𝒦₁ u₀ := by
  rw [cubicIbsRadius_eq]
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hν_abs : 0 ≤ cubicNu u₀ * cubicK u₀ * kernelMu Ω k G :=
    mul_nonneg (mul_nonneg (cubicNu_nonneg u₀) (cubicK_nonneg u₀)) hμ.le
  have hμ_abs : 0 < cubicK u₀ * kernelMu Ω k G := by
    rw [cubicK_def]
    positivity
  exact ibsRadius_pos (norm_nonneg 𝒦₁) hν_abs hμ_abs

theorem cubicIbsErrorRadius_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    0 ≤ cubicIbsErrorRadius Ω k G 𝒦₁ u₀ := by
  rw [cubicIbsErrorRadius_def]
  have hμ := kernelMu_nonneg Ω k G
  have ha : 0 ≤ (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3 := by positivity
  have hlt : ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
      (1 + (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsqrt : Real.sqrt (((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
      (1 + (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hlt
  exact mul_nonneg (div_nonneg (by norm_num) (by positivity)) (sub_nonneg.mpr hsqrt)

theorem cubicIbsErrorRadius_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    {u₀ : C(closure Ω × frontier Ω, ℝ)} (hμ : 0 < kernelMu Ω k G) (hu₀ : u₀ ≠ 0) :
    0 < cubicIbsErrorRadius Ω k G 𝒦₁ u₀ := by
  rw [cubicIbsErrorRadius_eq]
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hν_abs : 0 ≤ cubicNu u₀ * cubicK u₀ * kernelMu Ω k G :=
    mul_nonneg (mul_nonneg (cubicNu_nonneg u₀) (cubicK_nonneg u₀)) hμ.le
  have hμ_abs : 0 < cubicK u₀ * kernelMu Ω k G := by
    rw [cubicK_def]
    positivity
  exact ibsErrorRadius_pos (norm_nonneg 𝒦₁) hν_abs hμ_abs

theorem cubicIbsErrorRadius_le_forwardRadius (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    cubicIbsErrorRadius Ω k G 𝒦₁ u₀ ≤ 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) := by
  rw [cubicIbsErrorRadius_def]
  have hμ := kernelMu_nonneg Ω k G
  have hfac_nonneg : 0 ≤ 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) := by positivity
  have hle_one : 1 - Real.sqrt (((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
      (1 + (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3)) ≤ 1 :=
    sub_le_self 1 (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left hle_one hfac_nonneg).trans_eq (mul_one _)

private lemma kernelMu_pos_and_u0_pos_of_div_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    {u₀ : C(closure Ω × frontier Ω, ℝ)} {c : ℝ}
    (hc : 0 < c / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) (hc0 : 0 ≤ c) :
    0 < kernelMu Ω k G ∧ 0 < ‖u₀‖ := by
  have hdenom : 0 < 27 * kernelMu Ω k G * ‖u₀‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hdiv : c / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hc0 hle
    linarith
  have hμ : 0 < kernelMu Ω k G := by
    rcases lt_or_eq_of_le (kernelMu_nonneg Ω k G) with h | heq
    · exact h
    · rw [← heq, mul_zero, zero_mul] at hdenom; linarith
  have hu₀ : 0 < ‖u₀‖ := by
    rcases lt_or_eq_of_le (norm_nonneg u₀) with h | heq
    · exact h
    · rw [← heq] at hdenom; norm_num at hdenom
  exact ⟨hμ, hu₀⟩

private lemma kernelMu_pos_and_u0_pos_of_cubicIbsRadius_pos
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    {𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω}
    {u₀ : C(closure Ω × frontier Ω, ℝ)}
    (hr : 0 < cubicIbsRadius Ω k G 𝒦₁ u₀) :
    0 < kernelMu Ω k G ∧ 0 < ‖u₀‖ := by
  rw [cubicIbsRadius_def] at hr
  have hC : 0 ≤ cubicIbsC Ω k G 𝒦₁ u₀ := cubicIbsC_nonneg Ω k G 𝒦₁ u₀
  have hS : 0 < Real.sqrt (16 * (cubicIbsC Ω k G 𝒦₁ u₀) ^ 2 + 1) - 4 * cubicIbsC Ω k G 𝒦₁ u₀ :=
    sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by nlinarith))
  have hdiv : 0 < 2 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) := by
    by_contra hle
    push Not at hle
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hle hS.le
    linarith
  exact kernelMu_pos_and_u0_pos_of_div_pos hdiv (by norm_num)

theorem kernelMu_pos_of_cubicIbsRadius_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    {𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω}
    {u₀ : C(closure Ω × frontier Ω, ℝ)}
    (hr : 0 < cubicIbsRadius Ω k G 𝒦₁ u₀) :
    0 < kernelMu Ω k G :=
  (kernelMu_pos_and_u0_pos_of_cubicIbsRadius_pos hr).1

theorem norm_u0_pos_of_cubicIbsRadius_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    {𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω}
    {u₀ : C(closure Ω × frontier Ω, ℝ)}
    (hr : 0 < cubicIbsRadius Ω k G 𝒦₁ u₀) :
    0 < ‖u₀‖ :=
  (kernelMu_pos_and_u0_pos_of_cubicIbsRadius_pos hr).2

theorem kernelMu_pos_of_cubicIbsErrorRadius_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    {𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω}
    {u₀ : C(closure Ω × frontier Ω, ℝ)}
    (hr : 0 < cubicIbsErrorRadius Ω k G 𝒦₁ u₀) :
    0 < kernelMu Ω k G := by
  have hlt := lt_of_lt_of_le hr (cubicIbsErrorRadius_le_forwardRadius Ω k G 𝒦₁ u₀)
  exact (kernelMu_pos_and_u0_pos_of_div_pos hlt (by norm_num)).1

theorem norm_u0_pos_of_cubicIbsErrorRadius_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    {𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω}
    {u₀ : C(closure Ω × frontier Ω, ℝ)}
    (hr : 0 < cubicIbsErrorRadius Ω k G 𝒦₁ u₀) :
    0 < ‖u₀‖ := by
  have hlt := lt_of_lt_of_le hr (cubicIbsErrorRadius_le_forwardRadius Ω k G 𝒦₁ u₀)
  exact (kernelMu_pos_and_u0_pos_of_div_pos hlt (by norm_num)).2

end CubicIbsRadii

section CubicIbsConvergenceAndError

variable {d : ℕ}

private lemma norm_bornBoundaryOp_le_ibs {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω × frontier Ω, ℝ)) :
    ∀ n ≥ 1,
      ‖bornBoundaryOp hΩ k hG u₀ n‖ ≤
        (cubicNu u₀ * cubicK u₀ * kernelMu Ω k G) * (cubicK u₀ * kernelMu Ω k G) ^ (n - 1) := by
  intro n hn
  have hbd := forwardopbounds hΩ k hG u₀ n
  have hpow : (cubicK u₀ * kernelMu Ω k G) ^ n =
      (cubicK u₀ * kernelMu Ω k G) * (cubicK u₀ * kernelMu Ω k G) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm]
    rw [pow_succ']
  rw [hpow] at hbd
  simpa only [mul_assoc] using hbd

/-- **Theorem 1 (`thm:conv_inv`, `nonlninearonly.tex:194-200`)**:
If `‖𝒦₁ φ‖ < cubicIbsRadius Ω k G 𝒦₁ u₀`, then the cubic inverse Born series converges
absolutely in `LInfty Ω` with norm sum strictly bounded by `cubicIbsErrorRadius Ω k G 𝒦₁ u₀`. -/
theorem cubic_ibs_converges {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (φ : C(frontier Ω × frontier Ω, ℝ))
    (hφ : ‖𝒦₁ φ‖ < cubicIbsRadius Ω k G 𝒦₁ u₀) :
    Summable (fun m ↦ inverseBornTerm (bornBoundaryOp hΩ k hG u₀) 𝒦₁ (m + 1) φ) ∧
      Summable (fun m ↦ ‖inverseBornTerm (bornBoundaryOp hΩ k hG u₀) 𝒦₁ (m + 1) φ‖) ∧
      ∑' m, ‖inverseBornTerm (bornBoundaryOp hΩ k hG u₀) 𝒦₁ (m + 1) φ‖ <
        cubicIbsErrorRadius Ω k G 𝒦₁ u₀ := by
  have hr : 0 < cubicIbsRadius Ω k G 𝒦₁ u₀ := lt_of_le_of_lt (norm_nonneg (𝒦₁ φ)) hφ
  have hμ := kernelMu_pos_of_cubicIbsRadius_pos hr
  have hu₀ := norm_u0_pos_of_cubicIbsRadius_pos hr
  have hν_abs : 0 ≤ cubicNu u₀ * cubicK u₀ * kernelMu Ω k G :=
    mul_nonneg (mul_nonneg (cubicNu_nonneg u₀) (cubicK_nonneg u₀)) hμ.le
  have hμ_abs : 0 < cubicK u₀ * kernelMu Ω k G := by
    rw [cubicK_def]
    positivity
  rw [cubicIbsRadius_eq] at hφ
  rw [cubicIbsErrorRadius_eq]
  exact inverseBornSeries_summable hν_abs hμ_abs (norm_bornBoundaryOp_le_ibs hΩ k hG u₀) hφ

theorem cubic_ibs_error_coeff_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : M < cubicIbsErrorRadius Ω k G 𝒦₁ u₀) :
    0 < 1 - ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
        (1 - (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * M) ^ 2 +
      (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3 := by
  have hr : 0 < cubicIbsErrorRadius Ω k G 𝒦₁ u₀ := lt_of_le_of_lt hM0 hM
  have hμ := kernelMu_pos_of_cubicIbsErrorRadius_pos hr
  have hu₀ := norm_u0_pos_of_cubicIbsErrorRadius_pos hr
  have ha : 0 ≤ (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3 := by positivity
  have hb : 0 < (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 := by positivity
  have hM' : M < (1 / ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2)) *
      (1 - Real.sqrt (((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
        (1 + (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3))) := by
    rw [cubicIbsErrorRadius_def] at hM
    have hinv : 1 / ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2) =
        4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) := by
      rw [show (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 =
          (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) / 4 by ring, one_div_div]
    rwa [hinv]
  exact ibsErrorCoeff_pos ha hb hM0 hM'

/-- **Theorem 2 (`thm:error`, `nonlninearonly.tex:201-228`)**:
Direct `HasSum` version of the cubic inverse Born series error estimate. -/
theorem cubic_ibs_error_bound {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (φ : C(frontier Ω × frontier Ω, ℝ))
    (hφ : ‖𝒦₁ φ‖ < cubicIbsRadius Ω k G 𝒦₁ u₀)
    {β βtilde : LInfty Ω}
    (hβ : HasSum (fun n ↦ bornBoundaryOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) φ)
    (hβtilde : βtilde = ∑' m, inverseBornTerm (bornBoundaryOp hΩ k hG u₀) 𝒦₁ (m + 1) φ)
    (hM : max ‖β‖ ‖βtilde‖ < cubicIbsErrorRadius Ω k G 𝒦₁ u₀) :
    ‖β - βtilde‖ ≤
      (1 - ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
          (1 - (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * max ‖β‖ ‖βtilde‖) ^ 2 +
        (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3)⁻¹ *
        ‖β - 𝒦₁ (bornBoundaryOp hΩ k hG u₀ 1 (fun _ ↦ β))‖ := by
  have hr : 0 < cubicIbsRadius Ω k G 𝒦₁ u₀ := lt_of_le_of_lt (norm_nonneg (𝒦₁ φ)) hφ
  have hμ := kernelMu_pos_of_cubicIbsRadius_pos hr
  have hu₀ := norm_u0_pos_of_cubicIbsRadius_pos hr
  have hν_abs : 0 ≤ cubicNu u₀ * cubicK u₀ * kernelMu Ω k G :=
    mul_nonneg (mul_nonneg (cubicNu_nonneg u₀) (cubicK_nonneg u₀)) hμ.le
  have hμ_abs : 0 < cubicK u₀ * kernelMu Ω k G := by
    rw [cubicK_def]
    positivity
  rw [cubicIbsRadius_eq] at hφ
  rw [cubicIbsErrorRadius_eq] at hM
  have h_abs := inverseBornSeries_error_bound hν_abs hμ_abs
    (norm_bornBoundaryOp_le_ibs hΩ k hG u₀) hφ hβ hβtilde hM
  have h1 : ‖𝒦₁‖ * (cubicNu u₀ * cubicK u₀ * kernelMu Ω k G) =
      (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3 :=
    norm_opNorm_mul_cubicNu_mul_cubicK Ω k G 𝒦₁ u₀
  have h2 : cubicK u₀ * kernelMu Ω k G = (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 := by
    rw [cubicK_def]
    ring
  rwa [h1, h2] at h_abs

/-- **Theorem 2 (`thm:error`) for forward Kerr fixed-point solutions**:
derives the forward `HasSum` hypothesis from `hasSum_bornBoundaryOp_of_fiber_fixedPt`
and `max ‖β‖ ‖βtilde‖ < cubicIbsErrorRadius Ω k G 𝒦₁ u₀`. -/
theorem cubic_ibs_error_bound_of_kerr_forward {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ u : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hu_ball : ∀ z : frontier Ω,
      boundarySourceSlice u z ∈
        Metric.closedBall (boundarySourceSlice u₀ z) (‖boundarySourceSlice u₀ z‖ / 2))
    (hu_fix : ∀ z : frontier Ω,
      Function.IsFixedPt (kerrFixedPointOp hΩ k hG (boundarySourceSlice u₀ z) β)
        (boundarySourceSlice u z))
    {φ : C(frontier Ω × frontier Ω, ℝ)} (hφ_eq : φ = boundaryRestrictCLM Ω (u - u₀))
    (hφ : ‖𝒦₁ φ‖ < cubicIbsRadius Ω k G 𝒦₁ u₀)
    {βtilde : LInfty Ω}
    (hβtilde : βtilde = ∑' m, inverseBornTerm (bornBoundaryOp hΩ k hG u₀) 𝒦₁ (m + 1) φ)
    (hM : max ‖β‖ ‖βtilde‖ < cubicIbsErrorRadius Ω k G 𝒦₁ u₀) :
    ‖β - βtilde‖ ≤
      (1 - ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
          (1 - (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * max ‖β‖ ‖βtilde‖) ^ 2 +
        (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3)⁻¹ *
        ‖β - 𝒦₁ (bornBoundaryOp hΩ k hG u₀ 1 (fun _ ↦ β))‖ := by
  have hβ_lt : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hM)
      (cubicIbsErrorRadius_le_forwardRadius Ω k G 𝒦₁ u₀)
  have h_hasSum : HasSum (fun n ↦ bornBoundaryOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) φ := by
    rw [hφ_eq]
    exact (hasSum_bornBoundaryOp_of_fiber_fixedPt hΩ k hG u₀ u β hβ_lt hu_ball hu_fix).2
  exact cubic_ibs_error_bound hΩ k hG 𝒦₁ u₀ φ hφ h_hasSum hβtilde hM

/-- **Theorem 2 (`thm:error`) for the product forward Born series sum**:
evaluates `φ = boundaryRestrictCLM Ω (u - u₀)` directly on the interior series sum `u`. -/
theorem cubic_ibs_error_bound_of_prodSeries {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (hφ : ‖𝒦₁ (boundaryRestrictCLM Ω
        ((u₀ + ∑' n, bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) - u₀))‖ <
      cubicIbsRadius Ω k G 𝒦₁ u₀)
    {βtilde : LInfty Ω}
    (hβtilde : βtilde = ∑' m, inverseBornTerm (bornBoundaryOp hΩ k hG u₀) 𝒦₁ (m + 1)
      (boundaryRestrictCLM Ω ((u₀ + ∑' n, bornInteriorOp hΩ k hG u₀ (n + 1) (fun _ ↦ β)) - u₀)))
    (hM : max ‖β‖ ‖βtilde‖ < cubicIbsErrorRadius Ω k G 𝒦₁ u₀) :
    ‖β - βtilde‖ ≤
      (1 - ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) /
          (1 - (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * max ‖β‖ ‖βtilde‖) ^ 2 +
        (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3)⁻¹ *
        ‖β - 𝒦₁ (bornBoundaryOp hΩ k hG u₀ 1 (fun _ ↦ β))‖ := by
  have hβ_lt : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hM)
      (cubicIbsErrorRadius_le_forwardRadius Ω k G 𝒦₁ u₀)
  have hmul : cubicK u₀ * kernelMu Ω k G * ‖β‖ < 1 := by
    have hr : 0 < cubicIbsErrorRadius Ω k G 𝒦₁ u₀ :=
      lt_of_le_of_lt (le_trans (norm_nonneg β) (le_max_left _ _)) hM
    have hμ := kernelMu_pos_of_cubicIbsErrorRadius_pos hr
    have hu₀ := norm_u0_pos_of_cubicIbsErrorRadius_pos hr
    have hden : 0 < 27 * kernelMu Ω k G * ‖u₀‖ ^ 2 := by positivity
    have hlt := (lt_div_iff₀ hden).mp hβ_lt
    rw [cubicK_def]
    calc
      (27 / 4 : ℝ) * ‖u₀‖ ^ 2 * kernelMu Ω k G * ‖β‖
          = (‖β‖ * (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) / 4 := by ring
      _ < 4 / 4 := div_lt_div_of_pos_right hlt (by norm_num)
      _ = 1 := by norm_num
  have h_hasSum := hasSum_bornBoundaryOp_of_prodSeries hΩ k hG u₀ β hmul
  exact cubic_ibs_error_bound hΩ k hG 𝒦₁ u₀ _ hφ h_hasSum hβtilde hM

end CubicIbsConvergenceAndError

section CubicScaling

variable {d : ℕ}

private lemma norm_inv_cube_smul_mul_norm_smul_cube {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (T : E₁) (u : E₂) {γ : ℝ} (hγ : γ ≠ 0) :
    ‖γ⁻¹ ^ 3 • T‖ * ‖γ • u‖ ^ 3 = ‖T‖ * ‖u‖ ^ 3 := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_inv]
  have habs : |γ| ≠ 0 := abs_ne_zero.mpr hγ
  calc
    (|γ|⁻¹ ^ 3 * ‖T‖) * (|γ| * ‖u‖) ^ 3
        = (|γ|⁻¹ * |γ|) ^ 3 * (‖T‖ * ‖u‖ ^ 3) := by ring
    _ = 1 ^ 3 * (‖T‖ * ‖u‖ ^ 3) := by rw [inv_mul_cancel₀ habs]
    _ = ‖T‖ * ‖u‖ ^ 3 := by rw [one_pow, one_mul]

/-- Scaling invariance of `(81 / 8) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖^3` under `u₀ ↦ γ • u₀`
and `𝒦₁ ↦ γ⁻¹ ^ 3 • 𝒦₁` (`nonlninearonly.tex:229`). -/
theorem cubicIbs_dimless_smul (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) {γ : ℝ} (hγ : γ ≠ 0) :
    (81 / 8 : ℝ) * kernelMu Ω k G * ‖γ⁻¹ ^ 3 • 𝒦₁‖ * ‖γ • u₀‖ ^ 3 =
      (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3 := by
  have hnorm := norm_inv_cube_smul_mul_norm_smul_cube 𝒦₁ u₀ hγ
  calc
    (81 / 8 : ℝ) * kernelMu Ω k G * ‖γ⁻¹ ^ 3 • 𝒦₁‖ * ‖γ • u₀‖ ^ 3
        = (81 / 8 : ℝ) * kernelMu Ω k G * (‖γ⁻¹ ^ 3 • 𝒦₁‖ * ‖γ • u₀‖ ^ 3) := by ring
    _ = (81 / 8 : ℝ) * kernelMu Ω k G * (‖𝒦₁‖ * ‖u₀‖ ^ 3) := by rw [hnorm]
    _ = (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3 := by ring

/-- Scaling invariance of `cubicIbsC` under `(γ⁻¹ ^ 3 • 𝒦₁, γ • u₀)`. -/
theorem cubicIbsC_smul (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) {γ : ℝ} (hγ : γ ≠ 0) :
    cubicIbsC Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) = cubicIbsC Ω k G 𝒦₁ u₀ := by
  rw [cubicIbsC_def, cubicIbsC_def, cubicIbs_dimless_smul Ω k G 𝒦₁ u₀ hγ]

private lemma div_mul_norm_smul_sq {c X γ u : ℝ} (hγ : γ ≠ 0) :
    c / (X * (|γ| * u) ^ 2) = γ⁻¹ ^ 2 * (c / (X * u ^ 2)) := by
  have hsq : (|γ| * u) ^ 2 = γ ^ 2 * u ^ 2 := by
    rw [mul_pow, sq_abs]
  rw [hsq]
  by_cases hXu : X * u ^ 2 = 0
  · have h1 : X * (γ ^ 2 * u ^ 2) = 0 := by
      calc
        X * (γ ^ 2 * u ^ 2) = γ ^ 2 * (X * u ^ 2) := by ring
        _ = 0 := by rw [hXu, mul_zero]
    rw [hXu, h1, div_zero, mul_zero]
  · field_simp [hγ, hXu]

/-- Inverse-square scaling of `cubicIbsRadius` under `(γ⁻¹ ^ 3 • 𝒦₁, γ • u₀)`. -/
theorem cubicIbsRadius_smul (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) {γ : ℝ} (hγ : γ ≠ 0) :
    cubicIbsRadius Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) =
      γ⁻¹ ^ 2 * cubicIbsRadius Ω k G 𝒦₁ u₀ := by
  rw [cubicIbsRadius_def, cubicIbsRadius_def, cubicIbsC_smul Ω k G 𝒦₁ u₀ hγ,
    norm_smul, Real.norm_eq_abs, div_mul_norm_smul_sq hγ, mul_assoc]

/-- Inverse-square scaling of `cubicIbsErrorRadius` under `(γ⁻¹ ^ 3 • 𝒦₁, γ • u₀)`. -/
theorem cubicIbsErrorRadius_smul (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) {γ : ℝ} (hγ : γ ≠ 0) :
    cubicIbsErrorRadius Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) =
      γ⁻¹ ^ 2 * cubicIbsErrorRadius Ω k G 𝒦₁ u₀ := by
  rw [cubicIbsErrorRadius_def, cubicIbsErrorRadius_def,
    cubicIbs_dimless_smul Ω k G 𝒦₁ u₀ hγ, norm_smul, Real.norm_eq_abs,
    div_mul_norm_smul_sq hγ, mul_assoc]

/-- Invariance of `𝒦₁ (K₁ β)` under simultaneous scaling `u₀ ↦ γ • u₀` and `𝒦₁ ↦ γ⁻¹ ^ 3 • 𝒦₁`
(`nonlninearonly.tex:229`). -/
theorem inv_cube_smul_bornBoundaryOp_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (m : Fin 1 → LInfty Ω) {γ : ℝ} (hγ : γ ≠ 0) :
    (γ⁻¹ ^ 3 • 𝒦₁) (bornBoundaryOp hΩ k hG (γ • u₀) 1 m) =
      𝒦₁ (bornBoundaryOp hΩ k hG u₀ 1 m) := by
  rw [bornBoundaryOp_one_smul hΩ k hG γ u₀, smul_apply, smul_apply, map_smul, smul_smul]
  have h1 : γ⁻¹ ^ 3 * γ ^ 3 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hγ, one_pow]
  rw [h1, one_smul]

/-- **Cubic scaling limit (`nonlninearonly.tex:229`)**:
for any `0 < kernelMu Ω k G` and `u₀ ≠ 0`, the convergence radius of the scaled inverse Born
series diverges to `+∞` as `γ → 0⁺`. -/
theorem tendsto_cubicIbsRadius_nhdsGT_zero {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    {u₀ : C(closure Ω × frontier Ω, ℝ)} (hμ : 0 < kernelMu Ω k G) (hu₀ : u₀ ≠ 0) :
    Tendsto (fun γ : ℝ ↦ cubicIbsRadius Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀))
      (𝓝[>] 0) atTop := by
  have hr₀ : 0 < cubicIbsRadius Ω k G 𝒦₁ u₀ := cubicIbsRadius_pos 𝒦₁ hμ hu₀
  have hinv_sq : Tendsto (fun γ : ℝ ↦ γ⁻¹ ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun γ : ℝ ↦ γ⁻¹ ^ 2 * cubicIbsRadius Ω k G 𝒦₁ u₀)
      (𝓝[>] 0) atTop :=
    hinv_sq.atTop_mul_const hr₀
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact (cubicIbsRadius_smul Ω k G 𝒦₁ u₀ hγ.ne').symm

/-- For any `0 < kernelMu Ω k G` and `u₀ ≠ 0`, the error-estimate threshold radius
`cubicIbsErrorRadius` of the scaled inverse Born series also diverges to `+∞` as `γ → 0⁺`. -/
theorem tendsto_cubicIbsErrorRadius_nhdsGT_zero {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    {u₀ : C(closure Ω × frontier Ω, ℝ)} (hμ : 0 < kernelMu Ω k G) (hu₀ : u₀ ≠ 0) :
    Tendsto (fun γ : ℝ ↦ cubicIbsErrorRadius Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀))
      (𝓝[>] 0) atTop := by
  have hr₀ : 0 < cubicIbsErrorRadius Ω k G 𝒦₁ u₀ := cubicIbsErrorRadius_pos 𝒦₁ hμ hu₀
  have hinv_sq : Tendsto (fun γ : ℝ ↦ γ⁻¹ ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun γ : ℝ ↦ γ⁻¹ ^ 2 * cubicIbsErrorRadius Ω k G 𝒦₁ u₀)
      (𝓝[>] 0) atTop :=
    hinv_sq.atTop_mul_const hr₀
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact (cubicIbsErrorRadius_smul Ω k G 𝒦₁ u₀ hγ.ne').symm

/-- **Convergence for arbitrarily strong data (`nonlninearonly.tex:229`)**:
for any `M_data : ℝ`, there exists `γ₀ > 0` such that for all `0 < γ < γ₀`, the scaled radius
exceeds `M_data`, and any data `φ` with `‖(γ⁻¹ ^ 3 • 𝒦₁) φ‖ ≤ M_data` yields a convergent
inverse Born series. -/
theorem exists_cubic_ibs_converges_of_smul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    {u₀ : C(closure Ω × frontier Ω, ℝ)} (hμ : 0 < kernelMu Ω k G) (hu₀ : u₀ ≠ 0)
    (M_data : ℝ) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ < γ₀ →
      M_data < cubicIbsRadius Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) ∧
      ∀ φ : C(frontier Ω × frontier Ω, ℝ), ‖(γ⁻¹ ^ 3 • 𝒦₁) φ‖ ≤ M_data →
        Summable (fun m ↦
          inverseBornTerm (bornBoundaryOp hΩ k hG (γ • u₀)) (γ⁻¹ ^ 3 • 𝒦₁) (m + 1) φ) ∧
        Summable (fun m ↦
          ‖inverseBornTerm (bornBoundaryOp hΩ k hG (γ • u₀)) (γ⁻¹ ^ 3 • 𝒦₁) (m + 1) φ‖) ∧
        ∑' m, ‖inverseBornTerm (bornBoundaryOp hΩ k hG (γ • u₀)) (γ⁻¹ ^ 3 • 𝒦₁) (m + 1) φ‖ <
          cubicIbsErrorRadius Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) := by
  have hev := (tendsto_cubicIbsRadius_nhdsGT_zero 𝒦₁ hμ hu₀).eventually_gt_atTop M_data
  obtain ⟨γ₀, hγ₀, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  refine ⟨γ₀, hγ₀, fun γ hγpos hγlt ↦ ?_⟩
  have hmem : γ ∈ Metric.ball (0 : ℝ) γ₀ ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hγpos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγpos]
    exact hγlt
  have hrad : M_data < cubicIbsRadius Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) := hball hmem
  exact ⟨hrad, fun φ hφ ↦ cubic_ibs_converges hΩ k hG (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) φ
    (lt_of_le_of_lt hφ hrad)⟩

/-- Scaling boundary data by `γ^3` leaves `‖(γ⁻¹ ^ 3 • 𝒦₁) ((γ ^ 3) • φ)‖ = ‖𝒦₁ φ‖` invariant,
so for arbitrarily large `φ` the scaled inverse Born series converges for all small `γ > 0`. -/
theorem exists_cubic_ibs_converges_of_scaled_data {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    {u₀ : C(closure Ω × frontier Ω, ℝ)} (hμ : 0 < kernelMu Ω k G) (hu₀ : u₀ ≠ 0)
    (φ : C(frontier Ω × frontier Ω, ℝ)) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ < γ₀ →
      Summable (fun m ↦
        inverseBornTerm (bornBoundaryOp hΩ k hG (γ • u₀)) (γ⁻¹ ^ 3 • 𝒦₁) (m + 1)
          ((γ ^ 3) • φ)) := by
  obtain ⟨γ₀, hγ₀, hconv⟩ :=
    exists_cubic_ibs_converges_of_smul hΩ k hG 𝒦₁ hμ hu₀ ‖𝒦₁ φ‖
  refine ⟨γ₀, hγ₀, fun γ hγpos hγlt ↦ ?_⟩
  have hle : ‖(γ⁻¹ ^ 3 • 𝒦₁) ((γ ^ 3) • φ)‖ ≤ ‖𝒦₁ φ‖ := by
    rw [smul_apply, map_smul, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 hγpos.ne'),
      one_smul]
  exact ((hconv γ hγpos hγlt).2 ((γ ^ 3) • φ) hle).1

private lemma ibsMajorantRoot_le_two_mul {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz0 : 0 ≤ z)
    (hsmall : 4 * b * (a + 1) * z ≤ 1 / 2) :
    z < ibsExactRadius 1 a b ∧ ibsMajorantRoot a b z ≤ 2 * z := by
  have hz_ex : z < ibsExactRadius 1 a b := by
    rw [ibsExactRadius_def, one_mul]
    have hsq_pos : 0 < (Real.sqrt (a + 1) + Real.sqrt a) ^ 2 :=
      sq_pos_of_pos
        (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _))
    have hsq_le : (Real.sqrt (a + 1) + Real.sqrt a) ^ 2 ≤ 4 * (a + 1) := by
      have h1 : Real.sqrt a ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (a + 1) + Real.sqrt a ≤ 2 * Real.sqrt (a + 1) := by linarith
      calc
        (Real.sqrt (a + 1) + Real.sqrt a) ^ 2
            ≤ (2 * Real.sqrt (a + 1)) ^ 2 :=
              pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h2 2
        _ = 4 * (Real.sqrt (a + 1)) ^ 2 := by ring
        _ = 4 * (a + 1) := by rw [Real.sq_sqrt (by linarith)]
    rw [lt_div_iff₀ (mul_pos hb hsq_pos)]
    calc
      z * (b * (Real.sqrt (a + 1) + Real.sqrt a) ^ 2)
          ≤ z * (b * (4 * (a + 1))) := by gcongr
      _ = 4 * b * (a + 1) * z := by ring
      _ ≤ 1 / 2 := hsmall
      _ < 1 := by norm_num
  refine ⟨hz_ex, ?_⟩
  rw [ibsMajorantRoot_def]
  have hden : 0 < 2 * b * (a + 1) := by positivity
  rw [div_le_iff₀ hden]
  have hdiff_nn : 0 ≤ 1 + b * z - 4 * b * (a + 1) * z := by
    have : 0 ≤ b * z := mul_nonneg hb.le hz0
    linarith
  have hsq_le : (1 + b * z - 4 * b * (a + 1) * z) ^ 2 ≤
      (1 + b * z) ^ 2 - 4 * b * (a + 1) * z := by
    have h1 : 4 * b * (a + 1) * z ≤ 1 + 2 * b * z := by
      have : 0 ≤ b * z := mul_nonneg hb.le hz0
      linarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * b * (a + 1) * z) (sub_nonneg.mpr h1)]
  have hsqrt_ge : 1 + b * z - 4 * b * (a + 1) * z ≤
      Real.sqrt ((1 + b * z) ^ 2 - 4 * b * (a + 1) * z) := by
    calc
      1 + b * z - 4 * b * (a + 1) * z
          = Real.sqrt ((1 + b * z - 4 * b * (a + 1) * z) ^ 2) := (Real.sqrt_sq hdiff_nn).symm
      _ ≤ Real.sqrt ((1 + b * z) ^ 2 - 4 * b * (a + 1) * z) := Real.sqrt_le_sqrt hsq_le
  linarith

private lemma prodSeries_scaled_norm_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    (u₀ : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω) {γ : ℝ} (hγ : 0 < γ)
    (hq : γ ^ 2 * (cubicK u₀ * kernelMu Ω k G * ‖β‖) ≤ 1 / 2) :
    ‖(γ⁻¹ ^ 3 • 𝒦₁) (boundaryRestrictCLM Ω
        ((γ • u₀ + ∑' n, bornInteriorOp hΩ k hG (γ • u₀) (n + 1) (fun _ ↦ β)) - γ • u₀))‖ ≤
      2 * ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) * ‖β‖ := by
  have hq_eq : cubicK (γ • u₀) * kernelMu Ω k G * ‖β‖ =
      γ ^ 2 * (cubicK u₀ * kernelMu Ω k G * ‖β‖) := by
    rw [cubicK_def, cubicK_def, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    ring
  have hq_lt : cubicK (γ • u₀) * kernelMu Ω k G * ‖β‖ < 1 := by
    rw [hq_eq]
    linarith
  have h_hasSum := hasSum_bornBoundaryOp_of_prodSeries hΩ k hG (γ • u₀) β hq_lt
  let q : ℝ := γ ^ 2 * (cubicK u₀ * kernelMu Ω k G * ‖β‖)
  have hq0 : 0 ≤ q := mul_nonneg (sq_nonneg γ)
    (mul_nonneg (mul_nonneg (cubicK_nonneg u₀) (kernelMu_nonneg Ω k G)) (norm_nonneg β))
  have hq1 : q < 1 := by dsimp [q]; linarith
  let c0 : ℝ := γ ^ 3 * ((81 / 8 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 3 * ‖β‖)
  have hterm : ∀ n : ℕ, ‖bornBoundaryOp hΩ k hG (γ • u₀) (n + 1) (fun _ ↦ β)‖ ≤
      c0 * q ^ n := by
    intro n
    calc
      ‖bornBoundaryOp hΩ k hG (γ • u₀) (n + 1) (fun _ ↦ β)‖
          ≤ ‖bornBoundaryOp hΩ k hG (γ • u₀) (n + 1)‖ * ∏ _i : Fin (n + 1), ‖β‖ :=
            (bornBoundaryOp hΩ k hG (γ • u₀) (n + 1)).le_opNorm _
      _ = ‖bornBoundaryOp hΩ k hG (γ • u₀) (n + 1)‖ * ‖β‖ ^ (n + 1) := by
            simp [Finset.prod_const]
      _ ≤ (cubicNu (γ • u₀) * (cubicK (γ • u₀) * kernelMu Ω k G) ^ (n + 1)) * ‖β‖ ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (forwardopbounds hΩ k hG (γ • u₀) (n + 1))
              (pow_nonneg (norm_nonneg β) _)
      _ = (cubicNu (γ • u₀) * (cubicK (γ • u₀) * kernelMu Ω k G * ‖β‖)) *
            (cubicK (γ • u₀) * kernelMu Ω k G * ‖β‖) ^ n := by
            rw [mul_assoc, ← mul_pow, pow_succ']
            ring
      _ = c0 * q ^ n := by
            rw [hq_eq]
            dsimp [c0, q]
            rw [cubicNu_def, cubicK_def, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
            ring
  have hsum_phi : ‖boundaryRestrictCLM Ω
        ((γ • u₀ + ∑' n, bornInteriorOp hΩ k hG (γ • u₀) (n + 1) (fun _ ↦ β)) - γ • u₀)‖ ≤
      c0 * (1 - q)⁻¹ := by
    have hgeom : HasSum (fun n ↦ c0 * q ^ n) (c0 * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left c0
    exact h_hasSum.norm_le_of_bounded hgeom hterm
  have hinv_le : (1 - q)⁻¹ ≤ 2 := by
    have hpos : 0 < 1 - q := by dsimp [q]; linarith
    rw [inv_le_comm₀ hpos (by norm_num)]
    dsimp [q]
    linarith
  have hc0_nn : 0 ≤ c0 := by
    have hμ := kernelMu_nonneg Ω k G
    dsimp [c0]
    positivity
  have hphi_le : ‖boundaryRestrictCLM Ω
        ((γ • u₀ + ∑' n, bornInteriorOp hΩ k hG (γ • u₀) (n + 1) (fun _ ↦ β)) - γ • u₀)‖ ≤
      2 * c0 :=
    hsum_phi.trans ((mul_le_mul_of_nonneg_left hinv_le hc0_nn).trans_eq (mul_comm c0 2))
  calc
    ‖(γ⁻¹ ^ 3 • 𝒦₁) (boundaryRestrictCLM Ω
          ((γ • u₀ + ∑' n, bornInteriorOp hΩ k hG (γ • u₀) (n + 1) (fun _ ↦ β)) - γ • u₀))‖
        ≤ ‖γ⁻¹ ^ 3 • 𝒦₁‖ * ‖boundaryRestrictCLM Ω
            ((γ • u₀ + ∑' n, bornInteriorOp hΩ k hG (γ • u₀) (n + 1) (fun _ ↦ β)) - γ • u₀)‖ :=
          (γ⁻¹ ^ 3 • 𝒦₁).le_opNorm _
    _ ≤ (γ⁻¹ ^ 3 * ‖𝒦₁‖) * (2 * c0) := by
          rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hγ]
          exact mul_le_mul_of_nonneg_left hphi_le (by positivity)
    _ = 2 * ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) * ‖β‖ := by
          dsimp [c0]
          have hγ3 : γ⁻¹ ^ 3 * γ ^ 3 = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hγ.ne', one_pow]
          calc
            γ⁻¹ ^ 3 * ‖𝒦₁‖ * (2 * (γ ^ 3 * ((81 / 8 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 3 * ‖β‖)))
                = (γ⁻¹ ^ 3 * γ ^ 3) *
                    (2 * ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) * ‖β‖) := by ring
            _ = 2 * ((81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3) * ‖β‖ := by
                  rw [hγ3, one_mul]

private lemma inv_error_coeff_le_two {a q : ℝ} (ha : 0 ≤ a)
    (hq : 2 * (2 * a + 1) * q ≤ 1) :
    (1 - a / (1 - q) ^ 2 + a)⁻¹ ≤ 2 := by
  have hq_half : q ≤ 1 / 2 := by nlinarith only [ha, hq]
  have h1q_pos : 0 < 1 - q := by linarith only [hq_half]
  have hsq_ge : 1 - 2 * q ≤ (1 - q) ^ 2 := by nlinarith only [sq_nonneg q]
  have h_mul : a ≤ (a + 1 / 2) * (1 - q) ^ 2 := by
    calc
      a ≤ a + (1 / 2 - (2 * a + 1) * q) := by linarith only [hq]
      _ = (a + 1 / 2) * (1 - 2 * q) := by ring
      _ ≤ (a + 1 / 2) * (1 - q) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge (by linarith only [ha])
  have h_div : a / (1 - q) ^ 2 ≤ a + 1 / 2 :=
    (div_le_iff₀ (sq_pos_of_pos h1q_pos)).mpr h_mul
  have h_ge : (1 / 2 : ℝ) ≤ 1 - a / (1 - q) ^ 2 + a := by linarith only [h_div]
  rw [inv_le_comm₀ (by linarith only [h_ge]) (by norm_num)]
  linarith only [h_ge]

private lemma exists_small_gamma_threshold {μ₀ a B M_b r₀ r_e β_norm : ℝ}
    (hμ₀ : 0 < μ₀) (ha : 0 ≤ a) (hB : 0 ≤ B) (hM : 0 ≤ M_b) (hr₀ : 0 < r₀) (hr_e : 0 < r_e)
    (hβ_nn : 0 ≤ β_norm) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ < γ₀ →
      γ ^ 2 * (μ₀ * β_norm) ≤ 1 / 2 ∧
      γ ^ 2 * B < r₀ ∧
      4 * (γ ^ 2 * μ₀) * (a + 1) * B ≤ 1 / 2 ∧
      γ ^ 2 * M_b < r_e ∧
      2 * (2 * a + 1) * (γ ^ 2 * μ₀ * M_b) ≤ 1 := by
  let C_tot : ℝ := 1 + 2 * μ₀ * β_norm + 2 * B / r₀ + 8 * μ₀ * (a + 1) * B +
    2 * M_b / r_e + 2 * (2 * a + 1) * μ₀ * M_b
  have h1_nn : 0 ≤ 2 * μ₀ * β_norm := by positivity
  have h2_nn : 0 ≤ 2 * B / r₀ := by positivity
  have h3_nn : 0 ≤ 8 * μ₀ * (a + 1) * B := by positivity
  have h4_nn : 0 ≤ 2 * M_b / r_e := by positivity
  have h5_nn : 0 ≤ 2 * (2 * a + 1) * μ₀ * M_b := by positivity
  have hC_pos : 0 < C_tot := by
    dsimp [C_tot]
    linarith only [h1_nn, h2_nn, h3_nn, h4_nn, h5_nn]
  refine ⟨(Real.sqrt C_tot)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hC_pos), fun γ hγ hγlt ↦ ?_⟩
  have hγ_sq : γ ^ 2 < C_tot⁻¹ := by
    have hlt := pow_lt_pow_left₀ hγlt hγ.le (by decide : 2 ≠ 0)
    rwa [inv_pow, Real.sq_sqrt hC_pos.le] at hlt
  have hγC : γ ^ 2 * C_tot < 1 := by
    rw [inv_eq_one_div, lt_div_iff₀ hC_pos] at hγ_sq
    exact hγ_sq
  have hγ_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
  have h_fwd : γ ^ 2 * (μ₀ * β_norm) ≤ 1 / 2 := by
    have h_le : 2 * μ₀ * β_norm ≤ C_tot := by
      dsimp [C_tot]; linarith only [h2_nn, h3_nn, h4_nn, h5_nn]
    have h_lt : γ ^ 2 * (2 * μ₀ * β_norm) < 1 :=
      (mul_le_mul_of_nonneg_left h_le hγ_nn).trans_lt hγC
    linarith only [h_lt]
  have h_rad : γ ^ 2 * B < r₀ := by
    have h_le : 2 * B / r₀ ≤ C_tot := by
      dsimp [C_tot]; linarith only [h1_nn, h3_nn, h4_nn, h5_nn]
    have h_lt : γ ^ 2 * (2 * B) / r₀ < 1 := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left h_le hγ_nn).trans_lt hγC
    linarith only [(div_lt_one hr₀).mp h_lt, mul_nonneg hγ_nn hB]
  have h_root : 4 * (γ ^ 2 * μ₀) * (a + 1) * B ≤ 1 / 2 := by
    have h_le : 8 * μ₀ * (a + 1) * B ≤ C_tot := by
      dsimp [C_tot]; linarith only [h1_nn, h2_nn, h4_nn, h5_nn]
    have h_lt : γ ^ 2 * (8 * μ₀ * (a + 1) * B) < 1 :=
      (mul_le_mul_of_nonneg_left h_le hγ_nn).trans_lt hγC
    linarith only [h_lt]
  have h_err_rad : γ ^ 2 * M_b < r_e := by
    have h_le : 2 * M_b / r_e ≤ C_tot := by
      dsimp [C_tot]; linarith only [h1_nn, h2_nn, h3_nn, h5_nn]
    have h_lt : γ ^ 2 * (2 * M_b) / r_e < 1 := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left h_le hγ_nn).trans_lt hγC
    linarith only [(div_lt_one hr_e).mp h_lt, mul_nonneg hγ_nn hM]
  have h_q : 2 * (2 * a + 1) * (γ ^ 2 * μ₀ * M_b) ≤ 1 := by
    have h_le : 2 * (2 * a + 1) * μ₀ * M_b ≤ C_tot := by
      dsimp [C_tot]; linarith only [h1_nn, h2_nn, h3_nn, h4_nn]
    have h_lt : γ ^ 2 * (2 * (2 * a + 1) * μ₀ * M_b) < 1 :=
      (mul_le_mul_of_nonneg_left h_le hγ_nn).trans_lt hγC
    linarith only [h_lt]
  exact ⟨h_fwd, h_rad, h_root, h_err_rad, h_q⟩

/-- **Small-`γ` scaling error bound (`nonlninearonly.tex:229`)**:
for any fixed contrast `β : LInfty Ω` (assuming `0 < kernelMu Ω k G` and `u₀ ≠ 0`), there exists
`γ₀ > 0` such that for all `0 < γ < γ₀`, both the forward and inverse Born series converge,
`max ‖β‖ ‖βtilde_γ‖ < cubicIbsErrorRadius`, and the reconstruction error is bounded by
`2 * ‖β - 𝒦₁ (bornBoundaryOp hΩ k hG u₀ 1 (fun _ ↦ β))‖` (a `γ`-independent multiple of the
regularization error). -/
theorem exists_cubic_ibs_error_bound_of_small_smul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G)
    (𝒦₁ : C(frontier Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω)
    {u₀ : C(closure Ω × frontier Ω, ℝ)} (hμ : 0 < kernelMu Ω k G) (hu₀ : u₀ ≠ 0)
    (β : LInfty Ω) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ < γ₀ →
      let u₀_γ := γ • u₀
      let 𝒦₁_γ := γ⁻¹ ^ 3 • 𝒦₁
      let u_γ := u₀_γ + ∑' n, bornInteriorOp hΩ k hG u₀_γ (n + 1) (fun _ ↦ β)
      let φ_γ := boundaryRestrictCLM Ω (u_γ - u₀_γ)
      let βtilde_γ := ∑' m, inverseBornTerm (bornBoundaryOp hΩ k hG u₀_γ) 𝒦₁_γ (m + 1) φ_γ
      Summable (fun m ↦ inverseBornTerm (bornBoundaryOp hΩ k hG u₀_γ) 𝒦₁_γ (m + 1) φ_γ) ∧
      max ‖β‖ ‖βtilde_γ‖ < cubicIbsErrorRadius Ω k G 𝒦₁_γ u₀_γ ∧
      ‖β - βtilde_γ‖ ≤ 2 * ‖β - 𝒦₁ (bornBoundaryOp hΩ k hG u₀ 1 (fun _ ↦ β))‖ := by
  set μ₀ : ℝ := (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2
  set a : ℝ := (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁‖ * ‖u₀‖ ^ 3
  set B : ℝ := 2 * a * ‖β‖
  set M_b : ℝ := max ‖β‖ (2 * B)
  set r₀ : ℝ := cubicIbsRadius Ω k G 𝒦₁ u₀
  set r_e : ℝ := cubicIbsErrorRadius Ω k G 𝒦₁ u₀
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hμ₀_pos : 0 < μ₀ := by dsimp [μ₀]; positivity
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) ha_nn) (norm_nonneg β)
  have hM_nn : 0 ≤ M_b := le_trans (norm_nonneg β) (le_max_left _ _)
  have hr₀_pos : 0 < r₀ := cubicIbsRadius_pos 𝒦₁ hμ hu₀
  have hr_e_pos : 0 < r_e := cubicIbsErrorRadius_pos 𝒦₁ hμ hu₀
  obtain ⟨γ₀, hγ₀, hthresh⟩ := exists_small_gamma_threshold
    hμ₀_pos ha_nn hB_nn hM_nn hr₀_pos hr_e_pos (norm_nonneg β)
  refine ⟨γ₀, hγ₀, fun γ hγ hγlt ↦ ?_⟩
  obtain ⟨h_fwd_raw, h_rad_raw, h_root_raw, h_err_raw, h_q_raw⟩ := hthresh γ hγ hγlt
  have h_fwd : γ ^ 2 * (cubicK u₀ * kernelMu Ω k G * ‖β‖) ≤ 1 / 2 := by
    have hK : cubicK u₀ * kernelMu Ω k G = μ₀ := by rw [cubicK_def]; dsimp [μ₀]; ring
    rwa [hK]
  have hφ_le : ‖(γ⁻¹ ^ 3 • 𝒦₁) (boundaryRestrictCLM Ω
        ((γ • u₀ + ∑' n, bornInteriorOp hΩ k hG (γ • u₀) (n + 1) (fun _ ↦ β)) - γ • u₀))‖ ≤
      B := prodSeries_scaled_norm_le hΩ k hG 𝒦₁ u₀ β hγ h_fwd
  have h_rad : B < cubicIbsRadius Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) := by
    rw [cubicIbsRadius_smul Ω k G 𝒦₁ u₀ hγ.ne']
    have hcancel : γ⁻¹ ^ 2 * (γ ^ 2 * B) = B := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ.ne', one_pow, one_mul]
    rw [← hcancel]
    exact mul_lt_mul_of_pos_left h_rad_raw (pow_pos (inv_pos.mpr hγ) 2)
  have hφ_lt : ‖(γ⁻¹ ^ 3 • 𝒦₁) (boundaryRestrictCLM Ω
        ((γ • u₀ + ∑' n, bornInteriorOp hΩ k hG (γ • u₀) (n + 1) (fun _ ↦ β)) - γ • u₀))‖ <
      cubicIbsRadius Ω k G (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) :=
    lt_of_le_of_lt hφ_le h_rad
  obtain ⟨h_ibs_sum, h_ibs_norm, _⟩ :=
    cubic_ibs_converges hΩ k hG (γ⁻¹ ^ 3 • 𝒦₁) (γ • u₀) _ hφ_lt
  set u₀_γ := γ • u₀
  set 𝒦₁_γ := γ⁻¹ ^ 3 • 𝒦₁
  set φ_γ := boundaryRestrictCLM Ω
    ((u₀_γ + ∑' n, bornInteriorOp hΩ k hG u₀_γ (n + 1) (fun _ ↦ β)) - u₀_γ)
  set βtilde_γ := ∑' m, inverseBornTerm (bornBoundaryOp hΩ k hG u₀_γ) 𝒦₁_γ (m + 1) φ_γ
  have h_root_cond : 4 * (γ ^ 2 * μ₀) * (a + 1) * ‖𝒦₁_γ φ_γ‖ ≤ 1 / 2 := by
    have h1 : 4 * (γ ^ 2 * μ₀) * (a + 1) * ‖𝒦₁_γ φ_γ‖ ≤ 4 * (γ ^ 2 * μ₀) * (a + 1) * B := by
      gcongr
    exact h1.trans h_root_raw
  have hμ_γ_pos : 0 < γ ^ 2 * μ₀ := mul_pos (sq_pos_of_pos hγ) hμ₀_pos
  obtain ⟨hz_ex, h_root_le⟩ :=
    ibsMajorantRoot_le_two_mul ha_nn hμ_γ_pos (norm_nonneg (𝒦₁_γ φ_γ)) h_root_cond
  have h_a_eq : ‖𝒦₁_γ‖ * (cubicNu u₀_γ * cubicK u₀_γ * kernelMu Ω k G) = a := by
    rw [norm_opNorm_mul_cubicNu_mul_cubicK]
    exact cubicIbs_dimless_smul Ω k G 𝒦₁ u₀ hγ.ne'
  have h_μ_eq : cubicK u₀_γ * kernelMu Ω k G = γ ^ 2 * μ₀ := by
    rw [cubicK_def, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    dsimp [μ₀]
    ring
  have h_ν_nn : 0 ≤ cubicNu u₀_γ * cubicK u₀_γ * kernelMu Ω k G :=
    mul_nonneg (mul_nonneg (cubicNu_nonneg u₀_γ) (cubicK_nonneg u₀_γ)) hμ.le
  have h_maj_bound : ‖βtilde_γ‖ ≤ 2 * B := by
    obtain ⟨hmaj_sum, hmaj_tsum⟩ :=
      ibsMajorantSeries_summable ha_nn hμ_γ_pos (norm_nonneg (𝒦₁_γ φ_γ)) hz_ex
    have h_dom : ∀ m : ℕ,
        ‖inverseBornTerm (bornBoundaryOp hΩ k hG u₀_γ) 𝒦₁_γ (m + 1) φ_γ‖ ≤
          ibsMajorantCoeff a (γ ^ 2 * μ₀) (m + 1) * ‖𝒦₁_γ φ_γ‖ ^ (m + 1) := by
      intro m
      rw [← h_a_eq, ← h_μ_eq]
      exact norm_inverseBornTerm_le h_ν_nn (h_μ_eq ▸ hμ_γ_pos)
        (norm_bornBoundaryOp_le_ibs hΩ k hG u₀_γ) (Nat.succ_pos m) φ_γ
    have h1 : ‖βtilde_γ‖ ≤ ∑' m,
        ‖inverseBornTerm (bornBoundaryOp hΩ k hG u₀_γ) 𝒦₁_γ (m + 1) φ_γ‖ :=
      norm_tsum_le_tsum_norm h_ibs_norm
    have h2 : ∑' m, ‖inverseBornTerm (bornBoundaryOp hΩ k hG u₀_γ) 𝒦₁_γ (m + 1) φ_γ‖ ≤
        ibsMajorantRoot a (γ ^ 2 * μ₀) ‖𝒦₁_γ φ_γ‖ :=
      (h_ibs_norm.tsum_le_tsum h_dom hmaj_sum).trans hmaj_tsum
    exact h1.trans (h2.trans (h_root_le.trans (by gcongr)))
  have h_max_le : max ‖β‖ ‖βtilde_γ‖ ≤ M_b := max_le (le_max_left _ _)
    (h_maj_bound.trans (le_max_right _ _))
  have hM_lt : max ‖β‖ ‖βtilde_γ‖ < cubicIbsErrorRadius Ω k G 𝒦₁_γ u₀_γ := by
    have h_rad_e : M_b < cubicIbsErrorRadius Ω k G 𝒦₁_γ u₀_γ := by
      rw [cubicIbsErrorRadius_smul Ω k G 𝒦₁ u₀ hγ.ne']
      have hcancel : γ⁻¹ ^ 2 * (γ ^ 2 * M_b) = M_b := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ.ne', one_pow, one_mul]
      rw [← hcancel]
      exact mul_lt_mul_of_pos_left h_err_raw (pow_pos (inv_pos.mpr hγ) 2)
    exact lt_of_le_of_lt h_max_le h_rad_e
  have h_err := cubic_ibs_error_bound_of_prodSeries hΩ k hG 𝒦₁_γ u₀_γ β hφ_lt rfl hM_lt
  have h_dim_eq : (81 / 8 : ℝ) * kernelMu Ω k G * ‖𝒦₁_γ‖ * ‖u₀_γ‖ ^ 3 = a :=
    cubicIbs_dimless_smul Ω k G 𝒦₁ u₀ hγ.ne'
  have h_mu_scale : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀_γ‖ ^ 2 = γ ^ 2 * μ₀ := by
    dsimp [u₀_γ, μ₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    ring
  rw [h_dim_eq, h_mu_scale] at h_err
  have hq_small : 2 * (2 * a + 1) * (γ ^ 2 * μ₀ * max ‖β‖ ‖βtilde_γ‖) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_max_le hμ_γ_pos.le)
      (by positivity)).trans h_q_raw
  have h_inv_le := inv_error_coeff_le_two ha_nn hq_small
  have h_err' : ‖β - βtilde_γ‖ ≤
      2 * ‖β - 𝒦₁_γ (bornBoundaryOp hΩ k hG u₀_γ 1 (fun _ ↦ β))‖ :=
    h_err.trans (mul_le_mul_of_nonneg_right h_inv_le (norm_nonneg _))
  have h_lin_eq : 𝒦₁_γ (bornBoundaryOp hΩ k hG u₀_γ 1 (fun _ ↦ β)) =
      𝒦₁ (bornBoundaryOp hΩ k hG u₀ 1 (fun _ ↦ β)) :=
    inv_cube_smul_bornBoundaryOp_one hΩ k hG 𝒦₁ u₀ (fun _ ↦ β) hγ.ne'
  rw [h_lin_eq] at h_err'
  exact ⟨h_ibs_sum, hM_lt, h_err'⟩

end CubicScaling

end Papers.arxiv_2410_04998

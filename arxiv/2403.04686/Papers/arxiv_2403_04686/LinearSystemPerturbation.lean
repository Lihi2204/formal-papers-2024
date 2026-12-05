module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Alternative Method for
   Estimating Betti Numbers", arXiv:2403.04686, https://arxiv.org/abs/2403.04686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.Normed.Ring.StableSequence

import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear System Perturbation Bounds and Error Propagation

This module formalizes the linear-system perturbation analysis in `arXiv:2403.04686` (§2.2,
Theorem 1 `\label{thm: bound}` and Eqs. (14)–(20)):

* `thm_bound`: Trefethen–Bau relative perturbation bound for `A₁ x₁ = y₁` and `A₂ x₂ = y₂` on any
  normed space `E` (covering `ℓ_1`, `ℓ_2`, `ℓ_∞` via `PiLp`) using `TauCeti.conditionNumber`,
  with the sharp strict perturbation hypothesis `‖A₁ - A₂‖ < 1 / ‖Ring.inverse A₁‖` and `x₁ ≠ 0`.
* `norm_sub_le_inv_mul_rhs`, `euclidean_fin2_norm_le_sqrt_two`, `betti_coord_error_le`,
  `betti_multiplicative_error_of_rhs_bound`: exact right-hand-side error propagation for the
  `2 × 2` linear system `A X = Y` with additive coordinate error `δ`.
* `norm_inv_scaledMatrix`: exact scaling `‖(C⁻¹ • M)⁻¹‖ = C * ‖M⁻¹‖` explaining the
  `O(C_{k,n})` factor in `‖A⁻¹‖`.
* Explicit compiling counterexamples (`thm_bound_equality_counterexample`,
  `eq_202_ratio_bound_counterexample`, `eq_218_inv_norm_typo_counterexample`) documenting the
  boundary inequality `≤` vs `<` in Theorem 1 (`main.tex:186`), the reversed intermediate ratio
  in `main.tex:202`, and the `‖A‖⁻¹` vs `‖A⁻¹‖` typographical slip in `main.tex:218–221`.
-/

public section

namespace Papers.arxiv_2403_04686

open Matrix

/-! ### Theorem 1 (`thm: bound`, Trefethen–Bau): General Perturbation Bound -/

/-- **Theorem 1** (`\label{thm: bound}`, `main.tex:184–191`, citing Trefethen–Bau 2022):
For invertible `A₁` and linear systems `A₁ x₁ = y₁`, `A₂ x₂ = y₂` with `x₁ ≠ 0` and strict
perturbation bound `‖A₁ - A₂‖ < 1 / ‖Ring.inverse A₁‖`,
`‖x₂ - x₁‖ / ‖x₁‖ ≤ (κ / (1 - κ * ‖A₂ - A₁‖ / ‖A₁‖)) * (‖y₂ - y₁‖ / ‖y₁‖ + ‖A₂ - A₁‖ / ‖A₁‖)`,
where `κ = TauCeti.conditionNumber A₁ = ‖A₁‖ * ‖Ring.inverse A₁‖`.

Note: `main.tex:186` writes non-strict `≤`, which can make `A₂` singular and the denominator zero
(see `thm_bound_equality_counterexample`). The sharp hypothesis is strict `<`. -/
theorem thm_bound {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A₁ A₂ : E →L[𝕜] E} {x₁ x₂ y₁ y₂ : E}
    (hA₁ : IsUnit A₁) (h1 : A₁ x₁ = y₁) (h2 : A₂ x₂ = y₂) (hx₁ : x₁ ≠ 0)
    (hpert : ‖A₁ - A₂‖ < 1 / ‖Ring.inverse A₁‖) :
    ‖x₂ - x₁‖ / ‖x₁‖ ≤
      (TauCeti.conditionNumber A₁ /
        (1 - TauCeti.conditionNumber A₁ * ‖A₂ - A₁‖ / ‖A₁‖)) *
      (‖y₂ - y₁‖ / ‖y₁‖ + ‖A₂ - A₁‖ / ‖A₁‖) := by
  set B : E →L[𝕜] E := Ring.inverse A₁
  have hBA₁ : B * A₁ = 1 := Ring.inverse_mul_cancel A₁ hA₁
  have hBA₁_apply : ∀ v : E, B (A₁ v) = v := fun v ↦ by
    change (B * A₁) v = v
    rw [hBA₁]
    rfl
  have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁
  have hy₁_ne : y₁ ≠ 0 := by
    intro hy
    apply hx₁
    have := hBA₁_apply x₁
    rw [h1, hy, map_zero] at this
    exact this.symm
  have hy₁_pos : 0 < ‖y₁‖ := norm_pos_iff.mpr hy₁_ne
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0
    apply hy₁_ne
    rw [← h1, h0]
    simp
  have hA₁_pos : 0 < ‖A₁‖ := norm_pos_iff.mpr hA₁_ne
  have hB_ne : B ≠ 0 := by
    intro h0
    apply hx₁
    have := hBA₁_apply x₁
    rw [h0] at this
    simpa using this.symm
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
  -- Key perturbation identity: `A₁ (x₂ - x₁) = (y₂ - y₁) - (A₂ - A₁) (x₂ - x₁) - (A₂ - A₁) x₁`
  have hid : A₁ (x₂ - x₁) = (y₂ - y₁) - (A₂ - A₁) (x₂ - x₁) - (A₂ - A₁) x₁ := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, h1, h2]
    abel
  have hdiff : x₂ - x₁ = B (y₂ - y₁) - B ((A₂ - A₁) (x₂ - x₁)) - B ((A₂ - A₁) x₁) := by
    calc x₂ - x₁ = B (A₁ (x₂ - x₁)) := (hBA₁_apply (x₂ - x₁)).symm
      _ = B ((y₂ - y₁) - (A₂ - A₁) (x₂ - x₁) - (A₂ - A₁) x₁) := by rw [hid]
      _ = B (y₂ - y₁) - B ((A₂ - A₁) (x₂ - x₁)) - B ((A₂ - A₁) x₁) := by rw [map_sub, map_sub]
  have hnorm_diff : ‖x₂ - x₁‖ ≤
      ‖B‖ * ‖y₂ - y₁‖ + ‖B‖ * ‖A₂ - A₁‖ * ‖x₂ - x₁‖ + ‖B‖ * ‖A₂ - A₁‖ * ‖x₁‖ := by
    calc ‖x₂ - x₁‖
        = ‖B (y₂ - y₁) - B ((A₂ - A₁) (x₂ - x₁)) - B ((A₂ - A₁) x₁)‖ :=
          congrArg norm hdiff
      _ ≤ ‖B (y₂ - y₁) - B ((A₂ - A₁) (x₂ - x₁))‖ + ‖B ((A₂ - A₁) x₁)‖ := norm_sub_le _ _
      _ ≤ (‖B (y₂ - y₁)‖ + ‖B ((A₂ - A₁) (x₂ - x₁))‖) + ‖B ((A₂ - A₁) x₁)‖ := by
            gcongr; exact norm_sub_le _ _
      _ ≤ (‖B‖ * ‖y₂ - y₁‖ + ‖B‖ * ‖(A₂ - A₁) (x₂ - x₁)‖) + ‖B‖ * ‖(A₂ - A₁) x₁‖ := by
            gcongr
            · exact B.le_opNorm _
            · exact B.le_opNorm _
            · exact B.le_opNorm _
      _ ≤ (‖B‖ * ‖y₂ - y₁‖ + ‖B‖ * (‖A₂ - A₁‖ * ‖x₂ - x₁‖)) +
            ‖B‖ * (‖A₂ - A₁‖ * ‖x₁‖) := by
            gcongr
            · exact (A₂ - A₁).le_opNorm _
            · exact (A₂ - A₁).le_opNorm _
      _ = ‖B‖ * ‖y₂ - y₁‖ + ‖B‖ * ‖A₂ - A₁‖ * ‖x₂ - x₁‖ + ‖B‖ * ‖A₂ - A₁‖ * ‖x₁‖ := by ring
  have hcomm_norm : ‖A₂ - A₁‖ = ‖A₁ - A₂‖ := norm_sub_rev A₂ A₁
  have hr_lt_one : ‖B‖ * ‖A₂ - A₁‖ < 1 := by
    rw [hcomm_norm]
    have := (lt_div_iff₀ hB_pos).mp hpert
    linarith
  have hdenom_pos : 0 < 1 - ‖B‖ * ‖A₂ - A₁‖ := sub_pos.mpr hr_lt_one
  have hrearr : (1 - ‖B‖ * ‖A₂ - A₁‖) * ‖x₂ - x₁‖ ≤
      ‖B‖ * ‖y₂ - y₁‖ + ‖B‖ * ‖A₂ - A₁‖ * ‖x₁‖ := by linarith
  have hy₁_le : ‖y₁‖ ≤ ‖A₁‖ * ‖x₁‖ := by
    rw [← h1]
    exact A₁.le_opNorm x₁
  have hcond_eq : TauCeti.conditionNumber A₁ = ‖A₁‖ * ‖B‖ := TauCeti.conditionNumber_def A₁
  have hcond_ratio : TauCeti.conditionNumber A₁ * ‖A₂ - A₁‖ / ‖A₁‖ = ‖B‖ * ‖A₂ - A₁‖ := by
    rw [hcond_eq]
    field_simp [ne_of_gt hA₁_pos]
  rw [hcond_ratio, hcond_eq]
  -- Now compare fractions using positivity of `1 - ‖B‖ * ‖A₂ - A₁‖`, `‖x₁‖`, `‖y₁‖`, `‖A₁‖`
  have hstep : ‖x₂ - x₁‖ / ‖x₁‖ ≤
      (‖B‖ * ‖y₂ - y₁‖ / ‖x₁‖ + ‖B‖ * ‖A₂ - A₁‖) / (1 - ‖B‖ * ‖A₂ - A₁‖) := by
    rw [le_div_iff₀ hdenom_pos]
    have hdiv : (1 - ‖B‖ * ‖A₂ - A₁‖) * (‖x₂ - x₁‖ / ‖x₁‖) =
        ((1 - ‖B‖ * ‖A₂ - A₁‖) * ‖x₂ - x₁‖) / ‖x₁‖ := by ring
    rw [mul_comm, hdiv]
    calc ((1 - ‖B‖ * ‖A₂ - A₁‖) * ‖x₂ - x₁‖) / ‖x₁‖
        ≤ (‖B‖ * ‖y₂ - y₁‖ + ‖B‖ * ‖A₂ - A₁‖ * ‖x₁‖) / ‖x₁‖ := by gcongr
      _ = ‖B‖ * ‖y₂ - y₁‖ / ‖x₁‖ + ‖B‖ * ‖A₂ - A₁‖ := by
          field_simp [ne_of_gt hx₁_pos]
  have hinv_x₁ : 1 / ‖x₁‖ ≤ ‖A₁‖ / ‖y₁‖ := by
    rw [div_le_div_iff₀ hx₁_pos hy₁_pos]
    linarith
  have hterm1 : ‖B‖ * ‖y₂ - y₁‖ / ‖x₁‖ ≤ ‖A₁‖ * ‖B‖ * (‖y₂ - y₁‖ / ‖y₁‖) := by
    have hnn : 0 ≤ ‖B‖ * ‖y₂ - y₁‖ := by positivity
    calc ‖B‖ * ‖y₂ - y₁‖ / ‖x₁‖
        = (‖B‖ * ‖y₂ - y₁‖) * (1 / ‖x₁‖) := by ring
      _ ≤ (‖B‖ * ‖y₂ - y₁‖) * (‖A₁‖ / ‖y₁‖) := by gcongr
      _ = ‖A₁‖ * ‖B‖ * (‖y₂ - y₁‖ / ‖y₁‖) := by ring
  have hterm2 : ‖B‖ * ‖A₂ - A₁‖ = ‖A₁‖ * ‖B‖ * (‖A₂ - A₁‖ / ‖A₁‖) := by
    field_simp [ne_of_gt hA₁_pos]
  calc ‖x₂ - x₁‖ / ‖x₁‖
      ≤ (‖B‖ * ‖y₂ - y₁‖ / ‖x₁‖ + ‖B‖ * ‖A₂ - A₁‖) / (1 - ‖B‖ * ‖A₂ - A₁‖) := hstep
    _ ≤ (‖A₁‖ * ‖B‖ * (‖y₂ - y₁‖ / ‖y₁‖) + ‖A₁‖ * ‖B‖ * (‖A₂ - A₁‖ / ‖A₁‖)) /
          (1 - ‖B‖ * ‖A₂ - A₁‖) := by
        rw [← hterm2]; gcongr
    _ = (‖A₁‖ * ‖B‖ / (1 - ‖B‖ * ‖A₂ - A₁‖)) * (‖y₂ - y₁‖ / ‖y₁‖ + ‖A₂ - A₁‖ / ‖A₁‖) := by ring

/-- Specialization of Theorem 1 (`thm: bound`) to `EuclideanSpace ℂ (Fin d)` and square matrices
under the `ℓ_2` operator norm `Matrix.toEuclideanCLM`. -/
theorem thm_bound_matrix_euclidean {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {x₁ x₂ y₁ y₂ : EuclideanSpace ℂ (Fin d)}
    (hA₁ : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ) A₁))
    (h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) A₁ x₁ = y₁)
    (h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) A₂ x₂ = y₂)
    (hx₁ : x₁ ≠ 0)
    (hpert : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A₁ - Matrix.toEuclideanCLM (𝕜 := ℂ) A₂‖ <
      1 / ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ) A₁)‖) :
    ‖x₂ - x₁‖ / ‖x₁‖ ≤
      (TauCeti.conditionNumber (Matrix.toEuclideanCLM (𝕜 := ℂ) A₁) /
        (1 - TauCeti.conditionNumber (Matrix.toEuclideanCLM (𝕜 := ℂ) A₁) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A₂ - Matrix.toEuclideanCLM (𝕜 := ℂ) A₁‖ /
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A₁‖)) *
      (‖y₂ - y₁‖ / ‖y₁‖ +
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A₂ - Matrix.toEuclideanCLM (𝕜 := ℂ) A₁‖ /
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A₁‖) :=
  thm_bound hA₁ h1 h2 hx₁ hpert

/-! ### Exact Right-Hand-Side Error Propagation (Eqs. 210–230) -/

/-- Exact RHS-only perturbation bound (`main.tex:210`): if `A` is invertible, `A x₁ = y₁`, and
`A x₂ = y₂`, then `‖x₂ - x₁‖ ≤ ‖A⁻¹‖ * ‖y₂ - y₁‖`. -/
theorem norm_sub_le_inv_mul_rhs {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A : E →L[𝕜] E} {x₁ x₂ y₁ y₂ : E}
    (hA : IsUnit A) (h1 : A x₁ = y₁) (h2 : A x₂ = y₂) :
    ‖x₂ - x₁‖ ≤ ‖Ring.inverse A‖ * ‖y₂ - y₁‖ := by
  have hBA : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hA
  have hdiff : x₂ - x₁ = Ring.inverse A (y₂ - y₁) := by
    rw [← h2, ← h1, ← map_sub]
    change x₂ - x₁ = (Ring.inverse A * A) (x₂ - x₁)
    rw [hBA]
    rfl
  rw [hdiff]
  exact (Ring.inverse A).le_opNorm (y₂ - y₁)

/-- For a 2-component Euclidean vector whose coordinates are each bounded by `δ ≥ 0`,
its `ℓ_2` norm is at most `√2 * δ` (`main.tex:214`). -/
theorem euclidean_fin2_norm_le_sqrt_two {v : EuclideanSpace ℂ (Fin 2)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h0 : ‖v.ofLp 0‖ ≤ δ) (h1 : ‖v.ofLp 1‖ ≤ δ) :
    ‖v‖ ≤ Real.sqrt 2 * δ := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt 2 * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤
      2)]
    have h0sq : ‖v.ofLp 0‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (v.ofLp 0)]
    have h1sq : ‖v.ofLp 1‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (v.ofLp 1)]
    linarith
  have hnn : 0 ≤ Real.sqrt 2 * δ := by positivity
  nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - Real.sqrt 2 * δ)]

/-- Coordinate bound for the `2 × 2` linear system (`main.tex:218`, with `‖A⁻¹‖` in place of the
typographical `‖A‖⁻¹`): if `A x₁ = y₁`, `A x₂ = y₂`, and both RHS entries deviate by at most `δ`,
then the first coordinate (the Betti number estimate) deviates by at most `√2 * δ * ‖A⁻¹‖`. -/
theorem betti_coord_error_le {A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    {x₁ x₂ y₁ y₂ : EuclideanSpace ℂ (Fin 2)} {δ : ℝ}
    (hA : IsUnit A) (h1 : A x₁ = y₁) (h2 : A x₂ = y₂) (hδ : 0 ≤ δ)
    (hy0 : ‖y₂.ofLp 0 - y₁.ofLp 0‖ ≤ δ) (hy1 : ‖y₂.ofLp 1 - y₁.ofLp 1‖ ≤ δ) :
    ‖x₂.ofLp 0 - x₁.ofLp 0‖ ≤ Real.sqrt 2 * δ * ‖Ring.inverse A‖ := by
  have hcoord : ‖x₂.ofLp 0 - x₁.ofLp 0‖ ≤ ‖x₂ - x₁‖ := by
    simpa only [PiLp.sub_apply] using PiLp.norm_apply_le (x₂ - x₁) 0
  have hnorm_y : ‖y₂ - y₁‖ ≤ Real.sqrt 2 * δ :=
    euclidean_fin2_norm_le_sqrt_two hδ (by simpa only [PiLp.sub_apply] using hy0)
      (by simpa only [PiLp.sub_apply] using hy1)
  calc ‖x₂.ofLp 0 - x₁.ofLp 0‖
      ≤ ‖x₂ - x₁‖ := hcoord
    _ ≤ ‖Ring.inverse A‖ * ‖y₂ - y₁‖ := norm_sub_le_inv_mul_rhs hA h1 h2
    _ ≤ ‖Ring.inverse A‖ * (Real.sqrt 2 * δ) := by gcongr
    _ = Real.sqrt 2 * δ * ‖Ring.inverse A‖ := by ring

/-- Multiplicative accuracy guarantee (`main.tex:221`, repaired with `‖A⁻¹‖`): choosing additive
trace-estimation accuracy `δ ≤ ε * β / (√2 * ‖A⁻¹‖)` yields `‖x₂ 0 - x₁ 0‖ ≤ ε * β`. -/
theorem betti_multiplicative_error_of_rhs_bound
    {A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    {x₁ x₂ y₁ y₂ : EuclideanSpace ℂ (Fin 2)} {δ ε β : ℝ}
    (hA : IsUnit A) (h1 : A x₁ = y₁) (h2 : A x₂ = y₂)
    (hδ : 0 ≤ δ) (hinv_pos : 0 < ‖Ring.inverse A‖)
    (hδ_le : δ ≤ ε * β / (Real.sqrt 2 * ‖Ring.inverse A‖))
    (hy0 : ‖y₂.ofLp 0 - y₁.ofLp 0‖ ≤ δ) (hy1 : ‖y₂.ofLp 1 - y₁.ofLp 1‖ ≤ δ) :
    ‖x₂.ofLp 0 - x₁.ofLp 0‖ ≤ ε * β := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprod_pos : 0 < Real.sqrt 2 * ‖Ring.inverse A‖ := mul_pos hsqrt_pos hinv_pos
  have hmul : Real.sqrt 2 * δ * ‖Ring.inverse A‖ ≤ ε * β := by
    have h := (le_div_iff₀ hprod_pos).mp hδ_le
    linarith
  exact (betti_coord_error_le hA h1 h2 hδ hy0 hy1).trans hmul

/-! ### Exact Scaling of `‖A⁻¹‖` with `C_{k,n}` (Eqs. 224–230) -/

/-- Rescaling an invertible linear map `M` by `C⁻¹` (for `0 < C`) preserves invertibility and
scales its inverse norm by exactly `C`: `‖(C⁻¹ • M)⁻¹‖ = C * ‖M⁻¹‖`.
This formalizes the `O(C_{k,n})` scaling of `‖A⁻¹‖` in `main.tex:224–230`. -/
theorem norm_inv_scaled_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E →L[ℂ] E} (hM : IsUnit M) {C : ℝ} (hC : 0 < C) :
    IsUnit (((C⁻¹ : ℝ) : ℂ) • M) ∧
      ‖Ring.inverse (((C⁻¹ : ℝ) : ℂ) • M)‖ = C * ‖Ring.inverse M‖ := by
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hC)
  have hCinv_ne : ((C⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_inv]
    exact inv_ne_zero hC_ne
  obtain ⟨u, rfl⟩ := hM
  let v : (E →L[ℂ] E)ˣ :=
    { val := ((C⁻¹ : ℝ) : ℂ) • (u : E →L[ℂ] E)
      inv := (C : ℂ) • ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
      val_inv := by
        rw [smul_mul_smul_comm, Units.mul_inv]
        rw [Complex.ofReal_inv, inv_mul_cancel₀ hC_ne, one_smul]
      inv_val := by
        rw [smul_mul_smul_comm, Units.inv_mul]
        rw [Complex.ofReal_inv, mul_inv_cancel₀ hC_ne, one_smul] }
  refine ⟨⟨v, rfl⟩, ?_⟩
  have hinv_v : Ring.inverse (v : E →L[ℂ] E) = (C : ℂ) • Ring.inverse (u : E →L[ℂ] E) := by
    rw [Ring.inverse_unit v, Ring.inverse_unit u]
    rfl
  change ‖Ring.inverse (v : E →L[ℂ] E)‖ = C * ‖Ring.inverse (u : E →L[ℂ] E)‖
  rw [hinv_v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hC)]

/-- For the canonical diagonal matrix `A = C⁻¹ • I_2` (arising from choosing `M₁ = |1⟩⟨1|` and
`M₂ = |0⟩⟨0|`), `‖A⁻¹‖ = C` exactly. -/
theorem norm_inv_scaled_id_fin2 {C : ℝ} (hC : 0 < C) :
    IsUnit (((C⁻¹ : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      ‖Ring.inverse
        (((C⁻¹ : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖ = C := by
  have h := norm_inv_scaled_clm (M := (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    isUnit_one hC
  refine ⟨h.1, ?_⟩
  rw [h.2, Ring.inverse_one]
  have hnorm_one : ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 := norm_one
  rw [hnorm_one, mul_one]

/-! ### Formalization Note Counterexamples (Source Discrepancies in `main.tex:186, 202, 218`) -/

/-- Counterexample showing that the literal non-strict bound `‖A₁ - A₂‖ ≤ 1 / ‖A₁⁻¹‖` in
`main.tex:186` does not suffice for Theorem 1: at equality `A₁ = I`, `A₂ = 0`, the denominator
`1 - κ * ‖A₂ - A₁‖ / ‖A₁‖` vanishes and `A₂ x₂ = 0` has arbitrarily large solutions `x₂`. -/
theorem thm_bound_equality_counterexample :
    ∃ (A₁ A₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x₁ x₂ y₁ y₂ : EuclideanSpace ℂ (Fin 2)),
      IsUnit A₁ ∧ A₁ x₁ = y₁ ∧ A₂ x₂ = y₂ ∧ x₁ ≠ 0 ∧
      ‖A₁ - A₂‖ = 1 / ‖Ring.inverse A₁‖ ∧
      1 - TauCeti.conditionNumber A₁ * ‖A₂ - A₁‖ / ‖A₁‖ = 0 ∧
      ‖x₂ - x₁‖ / ‖x₁‖ >
        (TauCeti.conditionNumber A₁ /
          (1 - TauCeti.conditionNumber A₁ * ‖A₂ - A₁‖ / ‖A₁‖)) *
        (‖y₂ - y₁‖ / ‖y₁‖ + ‖A₂ - A₁‖ / ‖A₁‖) := by
  let A₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  let A₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 0
  let x₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hnorm1 : ‖A₁‖ = 1 := norm_one
  have hinv1 : Ring.inverse A₁ = 1 := Ring.inverse_one _
  have hx1_ne : x₁ ≠ 0 := by
    intro h
    have h0 : x₁.ofLp 0 = 0 := by rw [h]; rfl
    simp [x₁] at h0
  have hx1_norm : ‖x₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x₁]
  have hx21_norm : ‖x₂ - x₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, x₁, x₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
    have h21 : (2 : ℂ) - 1 = 1 := by norm_num
    rw [h21, norm_one, one_pow, Real.sqrt_one]
  have hcond : TauCeti.conditionNumber A₁ = 1 := TauCeti.conditionNumber_one
  refine ⟨A₁, A₂, x₁, x₂, x₁, 0, isUnit_one, rfl, rfl, hx1_ne, ?_, ?_, ?_⟩
  · simp [A₁, A₂, hnorm1, hinv1]
  · simp [A₁, A₂, hnorm1, hcond]
  · simp [A₁, A₂, hnorm1, hcond, hx1_norm, hx21_norm]

/-- Counterexample refuting the intermediate step `‖X₁‖ / ‖Y₁‖ ≤ 1 / ‖A‖` in `main.tex:202`
(where `‖Y₁‖ = ‖A X₁‖ ≤ ‖A‖ ‖X₁‖` actually implies the reverse inequality `‖X₁‖ / ‖Y₁‖ ≥ 1 / ‖A‖`).
With `A = diag(2, 1)` and `X₁ = (0, 1)`, `‖X₁‖ / ‖Y₁‖ = 1 > 1/2 = 1 / ‖A‖`. -/
theorem eq_202_ratio_bound_counterexample :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (X₁ Y₁ : EuclideanSpace ℂ (Fin 2)),
      IsUnit A ∧ A X₁ = Y₁ ∧ X₁ ≠ 0 ∧ Y₁ ≠ 0 ∧
      ‖X₁‖ / ‖Y₁‖ > 1 / ‖A‖ := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) D
  let X₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hAX₁ : A X₁ = X₁ := by
    ext i
    change (D *ᵥ X₁.ofLp) i = X₁.ofLp i
    fin_cases i <;> simp [D, X₁, Matrix.mulVec, dotProduct]
  have hAe₀ : A e₀ = (2 : ℂ) • e₀ := by
    ext i
    change (D *ᵥ e₀.ofLp) i = (2 : ℂ) * e₀.ofLp i
    fin_cases i <;> simp [D, e₀, Matrix.mulVec, dotProduct]
  have hX₁_norm : ‖X₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [X₁]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have hA_norm_ge : 2 ≤ ‖A‖ := by
    have h := A.le_opNorm e₀
    rw [hAe₀, norm_smul, he₀_norm, mul_one, mul_one] at h
    simpa only [Complex.norm_ofNat] using h
  have hA_unit : IsUnit A := by
    let Dinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ)⁻¹, 1]
    have hDD : D * Dinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv]
    have hDD' : Dinv * D = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv]
    refine ⟨⟨A, Matrix.toEuclideanCLM (𝕜 := ℂ) Dinv, ?_, ?_⟩, rfl⟩
    · rw [← map_mul, hDD, map_one]
    · rw [← map_mul, hDD', map_one]
  have hX₁_ne : X₁ ≠ 0 := by
    intro h; rw [h, norm_zero] at hX₁_norm; norm_num at hX₁_norm
  refine ⟨A, X₁, X₁, hA_unit, hAX₁, hX₁_ne, hX₁_ne, ?_⟩
  rw [hX₁_norm, div_one]
  have hA_pos : 0 < ‖A‖ := by linarith
  rw [gt_iff_lt, div_lt_one hA_pos]
  linarith

/-- Counterexample showing that the literal `‖A‖⁻¹` written in `main.tex:218` fails when `κ(A) > 1`
(confirming that `‖A⁻¹‖` is required): for `A = diag(3, 1)`, `Y₁ = 0`, `Y₂ = (0, 1)` (`δ = 1`),
we have `‖X₂ - X₁‖ = 1 > √2 / 3 ≥ √2 * δ * ‖A‖⁻¹`. -/
theorem eq_218_inv_norm_typo_counterexample :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (X₁ X₂ Y₁ Y₂ : EuclideanSpace ℂ (Fin 2)) (δ : ℝ),
      IsUnit A ∧ A X₁ = Y₁ ∧ A X₂ = Y₂ ∧ 0 < δ ∧
      ‖Y₂.ofLp 0 - Y₁.ofLp 0‖ ≤ δ ∧ ‖Y₂.ofLp 1 - Y₁.ofLp 1‖ ≤ δ ∧
      ‖X₂ - X₁‖ > Real.sqrt 2 * δ * ‖A‖⁻¹ := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![3, 1]
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) D
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hAe₁ : A e₁ = e₁ := by
    ext i
    change (D *ᵥ e₁.ofLp) i = e₁.ofLp i
    fin_cases i <;> simp [D, e₁, Matrix.mulVec, dotProduct]
  have hAe₀ : A e₀ = (3 : ℂ) • e₀ := by
    ext i
    change (D *ᵥ e₀.ofLp) i = (3 : ℂ) * e₀.ofLp i
    fin_cases i <;> simp [D, e₀, Matrix.mulVec, dotProduct]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have hA_norm_ge : 3 ≤ ‖A‖ := by
    have h := A.le_opNorm e₀
    rw [hAe₀, norm_smul, he₀_norm, mul_one, mul_one] at h
    simpa only [Complex.norm_ofNat] using h
  have hA_unit : IsUnit A := by
    let Dinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 : ℂ)⁻¹, 1]
    have hDD : D * Dinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv]
    have hDD' : Dinv * D = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv]
    refine ⟨⟨A, Matrix.toEuclideanCLM (𝕜 := ℂ) Dinv, ?_, ?_⟩, rfl⟩
    · rw [← map_mul, hDD, map_one]
    · rw [← map_mul, hDD', map_one]
  refine ⟨A, 0, e₁, 0, e₁, 1, hA_unit, map_zero A, hAe₁, zero_lt_one, ?_, ?_, ?_⟩
  · simp [e₁]
  · simp [e₁]
  · rw [sub_zero, he₁_norm, mul_one, gt_iff_lt]
    have hA_pos : 0 < ‖A‖ := by linarith
    have hsqrt2_lt : Real.sqrt 2 < 3 := by
      have hsq : Real.sqrt 2 ^ 2 < 3 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    rw [← div_eq_mul_inv, div_lt_one hA_pos]
    linarith

end Papers.arxiv_2403_04686

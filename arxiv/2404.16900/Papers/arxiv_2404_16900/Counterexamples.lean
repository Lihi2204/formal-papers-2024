module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Space-Variant Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2404.16900 (v1),
   https://arxiv.org/abs/2404.16900. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16900.Uniqueness
public import Papers.arxiv_2404_16900.Stability
public import Papers.arxiv_2404_16900.ChambollePock

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Counterexamples for Source Discrepancies and Intended-Domain Non-Vacuity

Concrete, compiling witnesses on canonical finite-dimensional Euclidean spaces (`ImageVec 2`,
`SinoVec 1`, `DualVec 1 2`) accompanying `README.md#formalization-notes` and verifying that
all headline uniqueness, stability, and primal–dual convergence theorems of
`arXiv:2404.16900v1` are jointly inhabited on a genuine
undersampled few-view linear system ($m = 1 < n = 2$).

## Main declarations

- Section 2b counterexamples (`2b_unicita.tex`):
  `Papers.arxiv_2404_16900.finrank_sinoVec_ne_imageVec`.
- Section 3 counterexamples (`3_Algorithms.tex`):
  `Papers.arxiv_2404_16900.fenchelConjugate_F₁_ne_three_halves`,
  `Papers.arxiv_2404_16900.proximalOp_F₁_conj_ne_one_add_three_sigma`,
  `Papers.arxiv_2404_16900.fixed_point_three_sigma_not_isMinOn`,
  `Papers.arxiv_2404_16900.fenchelConjugate_F₂_eq_top_of_coord_le`,
  `Papers.arxiv_2404_16900.proximalOp_F₂_conj_ne_coordwise`,
  `Papers.arxiv_2404_16900.gradBlock_ne_gradMag_pair`,
  `Papers.arxiv_2404_16900.unnegated_primalDualGap_top_at_saddle`,
  `Papers.arxiv_2404_16900.unnegated_primalDualGap_neg`.
- Appendix counterexamples (`6_Appendix.tex`):
  `Papers.arxiv_2404_16900.counterexample_compact_unif_unbounded_minimizers`,
  `Papers.arxiv_2404_16900.counterexample_compact_unif_not_lsc`,
  `Papers.arxiv_2404_16900.accuracyErr_eq_top_of_ker_ne_bot`,
  `Papers.arxiv_2404_16900.not_isFinAccurate_of_ker_ne_bot`,
  `Papers.arxiv_2404_16900.not_isFinAccurate_of_lt`,
  `Papers.arxiv_2404_16900.not_global_quadratic_fidelity_bound`,
  `Papers.arxiv_2404_16900.not_isNormCoerciveOn_weightedTV`.
- Joint intended-domain non-vacuity check:
  `Papers.arxiv_2404_16900.nonvacuity_undersampled_pipeline`.

## Source correspondence

- `2b_unicita.tex`: `\label{prop:S1_vectorialspace}`,
  `\label{eq:MinWeighted}`
- `3_Algorithms.tex`: Eqs. (23)–(30), `\label{eq:primal_dual_gap}`
- `6_Appendix.tex`: `\label{prop:uniformconvergence_implies_convergenceminimizers}`,
  `\label{prop:convergence_Psi}`

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_16900

/-! ### 1. Canonical Undersampled 2-Pixel Tomographic Test Operators ($m = 1 < n = 2$) -/

/-- Undersampled single-ray forward projection $K : \mathbb{R}^2 \to \mathbb{R}^1$ mapping
$(x_0, x_1) \mapsto x_0 + x_1$. -/
noncomputable def raySumOp : ImageVec 2 →L[ℝ] SinoVec 1 :=
  toCLM (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))

/-- Undersampled first-pixel ray projection $K_0 : \mathbb{R}^2 \to \mathbb{R}^1$ mapping
$(x_0, x_1) \mapsto x_0$. -/
noncomputable def rayFirstOp : ImageVec 2 →L[ℝ] SinoVec 1 :=
  toCLM (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)

/-- Neumann finite-difference operator $D_h : \mathbb{R}^2 \to \mathbb{R}^2$ mapping
$(x_0, x_1) \mapsto (x_0 - x_1, 0)$. -/
noncomputable def diffOp2 : ImageVec 2 →L[ℝ] ImageVec 2 :=
  toCLM (Matrix.of fun (i j : Fin 2) ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else -1) else 0)

/-- Zero-boundary finite-difference operator $D_{\mathrm{dir}} : \mathbb{R}^2 \to \mathbb{R}^2$
mapping $(x_0, x_1) \mapsto (x_0, x_1 - x_0)$. -/
noncomputable def dirDiffOp2 : ImageVec 2 →L[ℝ] ImageVec 2 :=
  toCLM (Matrix.of fun (i j : Fin 2) ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else 0)
    else (if j = 0 then (-1 : ℝ) else 1))

/-- Evaluation of `raySumOp` on `(x₀, x₁)`. -/
theorem raySumOp_ofLp (x : ImageVec 2) :
    (raySumOp x).ofLp 0 = x.ofLp 0 + x.ofLp 1 := by
  rw [raySumOp, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]

/-- Evaluation of `rayFirstOp` on `(x₀, x₁)`. -/
theorem rayFirstOp_ofLp (x : ImageVec 2) :
    (rayFirstOp x).ofLp 0 = x.ofLp 0 := by
  rw [rayFirstOp, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]

/-- Evaluation of `diffOp2` at coordinate `0`. -/
theorem diffOp2_ofLp_zero (x : ImageVec 2) :
    (diffOp2 x).ofLp 0 = x.ofLp 0 - x.ofLp 1 := by
  rw [diffOp2, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply, sub_eq_add_neg]

/-- Evaluation of `diffOp2` at coordinate `1`. -/
theorem diffOp2_ofLp_one (x : ImageVec 2) :
    (diffOp2 x).ofLp 1 = 0 := by
  rw [diffOp2, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]

/-- Evaluation of `dirDiffOp2` at coordinate `0`. -/
theorem dirDiffOp2_ofLp_zero (x : ImageVec 2) :
    (dirDiffOp2 x).ofLp 0 = x.ofLp 0 := by
  rw [dirDiffOp2, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]

/-- Evaluation of `dirDiffOp2` at coordinate `1`. -/
theorem dirDiffOp2_ofLp_one (x : ImageVec 2) :
    (dirDiffOp2 x).ofLp 1 = x.ofLp 1 - x.ofLp 0 := by
  rw [dirDiffOp2, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]
  ring

/-- Gradient magnitude under `(diffOp2, 0)` at pixel `0` is `|x₀ - x₁|`. -/
theorem gradMag_diffOp2_zero (x : ImageVec 2) :
    (gradMag diffOp2 0 x).ofLp 0 = |x.ofLp 0 - x.ofLp 1| := by
  rw [gradMag_apply, diffOp2_ofLp_zero]
  simp [Real.sqrt_sq_eq_abs]

/-- Gradient magnitude under `(diffOp2, 0)` at pixel `1` vanishes. -/
theorem gradMag_diffOp2_one (x : ImageVec 2) :
    (gradMag diffOp2 0 x).ofLp 1 = 0 := by
  rw [gradMag_apply, diffOp2_ofLp_one]
  simp

/-- Gradient magnitude under `(dirDiffOp2, 0)` at pixel `0` is `|x₀|`. -/
theorem gradMag_dirDiffOp2_zero (x : ImageVec 2) :
    (gradMag dirDiffOp2 0 x).ofLp 0 = |x.ofLp 0| := by
  rw [gradMag_apply, dirDiffOp2_ofLp_zero]
  simp [Real.sqrt_sq_eq_abs]

/-- Gradient magnitude under `(dirDiffOp2, 0)` at pixel `1` is `|x₁ - x₀|`. -/
theorem gradMag_dirDiffOp2_one (x : ImageVec 2) :
    (gradMag dirDiffOp2 0 x).ofLp 1 = |x.ofLp 1 - x.ofLp 0| := by
  rw [gradMag_apply, dirDiffOp2_ofLp_one]
  simp [Real.sqrt_sq_eq_abs]

/-- Isotropic TV under `(dirDiffOp2, 0)` equals `|x₀| + |x₁ - x₀|`. -/
theorem totalVariation_dirDiffOp2 (x : ImageVec 2) :
    totalVariation dirDiffOp2 0 x = |x.ofLp 0| + |x.ofLp 1 - x.ofLp 0| := by
  rw [totalVariation_eq_sum, Fin.sum_univ_two, gradMag_dirDiffOp2_zero, gradMag_dirDiffOp2_one]

/-- Weighted TV under `(dirDiffOp2, 0)` equals `w₀ * |x₀| + w₁ * |x₁ - x₀|`. -/
theorem weightedTV_dirDiffOp2 (w x : ImageVec 2) :
    weightedTV dirDiffOp2 0 w x = w.ofLp 0 * |x.ofLp 0| + w.ofLp 1 * |x.ofLp 1 - x.ofLp 0| := by
  rw [weightedTV_def, Fin.sum_univ_two, gradMag_dirDiffOp2_zero, gradMag_dirDiffOp2_one]

/-- Weighted TV under `(diffOp2, 0)` equals `w₀ * |x₀ - x₁|`. -/
theorem weightedTV_diffOp2 (w x : ImageVec 2) :
    weightedTV diffOp2 0 w x = w.ofLp 0 * |x.ofLp 0 - x.ofLp 1| := by
  rw [weightedTV_def, Fin.sum_univ_two, gradMag_diffOp2_zero, gradMag_diffOp2_one]
  ring

/-- The joint kernel $\ker(\text{rayFirstOp}) \cap \ker(\text{grad2D dirDiffOp2 } 0)$ is trivial.
-/
theorem ker_rayFirstOp_inf_ker_dirDiffOp2_eq_bot :
    LinearMap.ker rayFirstOp.toLinearMap ⊓
      LinearMap.ker (grad2D dirDiffOp2 0).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x ⟨hxK, hxD⟩
  have hx0 : x.ofLp 0 = 0 := by
    have h0 := congrArg (fun v : SinoVec 1 ↦ v.ofLp 0) hxK
    simpa [rayFirstOp_ofLp] using h0
  have hdiff : x.ofLp 1 - x.ofLp 0 = 0 := by
    have h1 := congrArg (fun v : DualGradVec 2 ↦ v.ofLp (Fin.castAdd 2 (1 : Fin 2)))
      (show grad2D dirDiffOp2 0 x = 0 from hxD)
    rw [grad2D_castAdd, dirDiffOp2_ofLp_one] at h1
    exact h1
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp <;> linarith

/-- `rayFirstOp` is nonzero. -/
theorem rayFirstOp_ne_zero : (rayFirstOp : ImageVec 2 →L[ℝ] SinoVec 1) ≠ 0 := by
  intro h0
  have h := congrArg (fun T : ImageVec 2 →L[ℝ] SinoVec 1 ↦
    (T (WithLp.toLp 2 ![1, 0])).ofLp 0) h0
  simp [rayFirstOp_ofLp] at h

/-- `dirDiffOp2` is nonzero. -/
theorem dirDiffOp2_ne_zero : (dirDiffOp2 : ImageVec 2 →L[ℝ] ImageVec 2) ≠ 0 := by
  intro h0
  have h := congrArg (fun T : ImageVec 2 →L[ℝ] ImageVec 2 ↦
    (T (WithLp.toLp 2 ![1, 0])).ofLp 0) h0
  simp [dirDiffOp2_ofLp_zero] at h

/-- `diffOp2` is nonzero. -/
theorem diffOp2_ne_zero : (diffOp2 : ImageVec 2 →L[ℝ] ImageVec 2) ≠ 0 := by
  intro h0
  have h := congrArg (fun T : ImageVec 2 →L[ℝ] ImageVec 2 ↦
    (T (WithLp.toLp 2 ![1, 0])).ofLp 0) h0
  simp [diffOp2_ofLp_zero] at h

/-- Strictly positive undersampled fan-beam ray functional $K_{\mathrm{fan}} : \mathbb{R}^2 \to
\mathbb{R}^1$ mapping $(x_0, x_1) \mapsto 3 x_0 + x_1$. -/
noncomputable def fanRayOp : ImageVec 2 →L[ℝ] SinoVec 1 :=
  toCLM (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (3 : ℝ) else 1)

/-- Evaluation of `fanRayOp` on `(x₀, x₁)`. -/
theorem fanRayOp_ofLp (x : ImageVec 2) :
    (fanRayOp x).ofLp 0 = 3 * x.ofLp 0 + x.ofLp 1 := by
  rw [fanRayOp, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]

/-- `fanRayOp` is nonzero. -/
theorem fanRayOp_ne_zero : (fanRayOp : ImageVec 2 →L[ℝ] SinoVec 1) ≠ 0 := by
  intro h0
  have h := congrArg (fun T : ImageVec 2 →L[ℝ] SinoVec 1 ↦
    (T (WithLp.toLp 2 ![1, 0])).ofLp 0) h0
  simp [fanRayOp_ofLp] at h

/-- The joint kernel $\ker(\text{fanRayOp}) \cap \ker(\text{grad2D diffOp2 diffOp2})$ is trivial.
-/
theorem ker_fanRayOp_inf_ker_diffOp2_eq_bot :
    LinearMap.ker fanRayOp.toLinearMap ⊓
      LinearMap.ker (grad2D diffOp2 diffOp2).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x ⟨hxK, hxD⟩
  have hxK0 : 3 * x.ofLp 0 + x.ofLp 1 = 0 := by
    have h0 := congrArg (fun v : SinoVec 1 ↦ v.ofLp 0) (show fanRayOp x = 0 from hxK)
    simpa [fanRayOp_ofLp] using h0
  have hxD0 : x.ofLp 0 - x.ofLp 1 = 0 := by
    have h0 := congrArg (fun v : DualGradVec 2 ↦ v.ofLp (Fin.castAdd 2 (0 : Fin 2)))
      (show grad2D diffOp2 diffOp2 x = 0 from hxD)
    rw [grad2D_castAdd, diffOp2_ofLp_zero] at h0
    exact h0
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> dsimp <;> linarith

/-! ### 2. Section 2b Discrepancy Counterexamples -/

/-- In the undersampled regime $m = 1 < n = 2$, the sinogram space `SinoVec 1` and image space
`ImageVec 2` have distinct finite dimensions ($1 \ne 2$), so the dual multiplier $\mathbf{z}$ in
$\mathbf{D}^T \hat{\mathbf{D}} \mathbf{x}_1 = \mathbf{K}^T \mathbf{z}$ lies in `SinoVec m` rather
than `ImageVec n`. -/
theorem finrank_sinoVec_ne_imageVec :
    Module.finrank ℝ (SinoVec 1) ≠ Module.finrank ℝ (ImageVec 2) := by
  simp

/-! ### 3. Section 3 Conjugate, Proximal, and Primal-Dual Gap Counterexamples -/

/-- For $y = 0 \in \mathbb{R}^1$ and $p = (2) \in \mathbb{R}^1$, the exact Fenchel conjugate
$F_1^*(p) = \langle p, y \rangle + \frac{1}{2}\|p\|_2^2 = 2$ differs from the formula
$\langle p, y \rangle + \frac{3}{2}\|p\|_2^2 = 6$. -/
theorem fenchelConjugate_F₁_ne_three_halves :
    let y : SinoVec 1 := 0
    let p : SinoVec 1 := WithLp.toLp 2 ![2]
    TauCeti.fenchelConjugate (innerₗ (SinoVec 1)) (F₁_fidelity y) p ≠
      ((⟪p, y⟫_ℝ + (3 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal) := by
  dsimp only
  let p : SinoVec 1 := WithLp.toLp 2 ![2]
  rw [fenchelConjugate_F₁_fidelity 0 p, Ne, EReal.coe_eq_coe_iff]
  have hp : ‖p‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [p]
    norm_num
  rw [inner_zero_right, hp]
  norm_num

/-- For $y = 0$, $\sigma = 1$, and $p = (4) \in \mathbb{R}^1$, the exact proximal map
$\mathrm{prox}_{\sigma F_1^*}(p) = \frac{p - \sigma y}{1 + \sigma} = (2)$ differs from
$\frac{p - \sigma y}{1 + 3\sigma} = (1)$. -/
theorem proximalOp_F₁_conj_ne_one_add_three_sigma :
    let y : SinoVec 1 := 0
    let p : SinoVec 1 := WithLp.toLp 2 ![4]
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ (SinoVec 1)) (F₁_fidelity y)) (1 : ℝ≥0) p ≠
      ((1 + 3 * (1 : ℝ))⁻¹) • (p - (1 : ℝ) • y) := by
  dsimp only
  rw [proximalOp_fenchelConjugate_F₁_fidelity 0 one_pos]
  intro heq
  have h0 := congrArg (fun v : SinoVec 1 ↦ v.ofLp 0) heq
  simp at h0

/-- Impact on fixed points: on $m = 1, n = 2$ with $K = \text{rayFirstOp}$,
$D_h = \text{dirDiffOp2}$, $D_v = 0$, $\lambda = 1$, $w = (1, 1)$, $y = (4)$, and
$\tau = \sigma = 1/4$, the dual-update rule using $1 + 3\sigma$ admits the fixed point
$(x^\sharp, x^\sharp, (p^\sharp, q^\sharp))$ with $x^\sharp = (1, 1) \in \mathcal{X}$,
$p^\sharp = (-1)$, and $q^\sharp = ((1, 0), (0, 0))$, whereas
$x^\sharp \notin \arg\min_{\mathcal{X}} \mathcal{J}$ (since $\mathcal{J}(3, 3) = 7/2 < 11/2 =
\mathcal{J}(1, 1)$). -/
theorem fixed_point_three_sigma_not_isMinOn :
    let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
    let y : SinoVec 1 := WithLp.toLp 2 ![4]
    let σ : ℝ := 1 / 4
    let τ : ℝ := 1 / 4
    let xSharp : ImageVec 2 := WithLp.toLp 2 ![1, 1]
    let pSharp : SinoVec 1 := WithLp.toLp 2 ![-1]
    let qSharp : BlockGradVec 2 := WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], 0]
    pSharp = (1 + 3 * σ)⁻¹ • (pSharp + σ • (rayFirstOp xSharp - y)) ∧
      qSharp = WithLp.toLp 2 (fun i : Fin 2 ↦
        ((1 * w.ofLp i) / max (1 * w.ofLp i)
          ‖(qSharp + σ • gradBlock dirDiffOp2 0 xSharp).ofLp i‖) •
          (qSharp + σ • gradBlock dirDiffOp2 0 xSharp).ofLp i) ∧
      xSharp = nonnegProj
        (xSharp - τ • (rayFirstOp.adjoint pSharp + (gradBlock dirDiffOp2 0).adjoint qSharp)) ∧
      xSharp ∉ minSet (weightedObjective rayFirstOp dirDiffOp2 0 1 w y) := by
  dsimp only
  let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
  let y : SinoVec 1 := WithLp.toLp 2 ![4]
  let xSharp : ImageVec 2 := WithLp.toLp 2 ![1, 1]
  let pSharp : SinoVec 1 := WithLp.toLp 2 ![-1]
  let qSharp : BlockGradVec 2 := WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], 0]
  have hxK : (rayFirstOp xSharp).ofLp 0 = 1 := by
    rw [rayFirstOp_ofLp]; simp [xSharp]
  have hqArg0 : (qSharp + (1 / 4 : ℝ) • gradBlock dirDiffOp2 0 xSharp).ofLp 0 =
      WithLp.toLp 2 ![5 / 4, 0] := by
    apply WithLp.ofLp_injective; ext j
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, gradBlock_apply]
    fin_cases j <;> simp [qSharp, dirDiffOp2_ofLp_zero, xSharp]; norm_num
  have hqArg1 : (qSharp + (1 / 4 : ℝ) • gradBlock dirDiffOp2 0 xSharp).ofLp 1 = 0 := by
    apply WithLp.ofLp_injective; ext j
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, gradBlock_apply]
    fin_cases j <;> simp [qSharp, dirDiffOp2_ofLp_one, xSharp]
  have hnorm0 : ‖(WithLp.toLp 2 ![5 / 4, 0] : EuclideanSpace ℝ (Fin 2))‖ = 5 / 4 := by
    have hsq :
        ‖(WithLp.toLp 2 ![5 / 4, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (5 / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
      (by rw [hsq, Real.sqrt_sq (by norm_num)])
  have hadj_sum : rayFirstOp.adjoint pSharp + (gradBlock dirDiffOp2 0).adjoint qSharp = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, rayFirstOp_ofLp, pSharp,
      gradBlock_apply, qSharp, PiLp.inner_apply, Fin.sum_univ_two, dirDiffOp2_ofLp_zero,
      dirDiffOp2_ofLp_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_zero, Pi.zero_apply]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective; ext i; fin_cases i
    change pSharp.ofLp 0 = (1 + 3 * (1 / 4 : ℝ))⁻¹ *
      (pSharp.ofLp 0 + (1 / 4 : ℝ) * ((rayFirstOp xSharp).ofLp 0 - y.ofLp 0))
    rw [hxK]
    simp [pSharp, y]
    norm_num
  · apply WithLp.ofLp_injective; ext i j
    fin_cases i
    · change (qSharp.ofLp 0).ofLp j =
        (((1 * w.ofLp 0) /
          max (1 * w.ofLp 0)
            ‖(qSharp + (1 / 4 : ℝ) • gradBlock dirDiffOp2 0 xSharp).ofLp 0‖) •
          (qSharp + (1 / 4 : ℝ) • gradBlock dirDiffOp2 0 xSharp).ofLp 0).ofLp j
      rw [hqArg0, hnorm0]
      fin_cases j <;> simp [qSharp, w, show max (1 : ℝ) (5 / 4) = 5 / 4 by norm_num]
    · change (qSharp.ofLp 1).ofLp j =
        (((1 * w.ofLp 1) /
          max (1 * w.ofLp 1)
            ‖(qSharp + (1 / 4 : ℝ) • gradBlock dirDiffOp2 0 xSharp).ofLp 1‖) •
          (qSharp + (1 / 4 : ℝ) • gradBlock dirDiffOp2 0 xSharp).ofLp 1).ofLp j
      rw [hqArg1]
      fin_cases j <;> simp [qSharp]
  · rw [hadj_sum, smul_zero, sub_zero, nonnegProj_def]
    apply WithLp.ofLp_injective; ext i
    fin_cases i <;> dsimp [xSharp] <;> norm_num
  · intro hmin
    let xOpt : ImageVec 2 := WithLp.toLp 2 ![3, 3]
    have hxOpt : xOpt ∈ nonnegOrthant 2 := fun i ↦ by fin_cases i <;> simp [xOpt]
    have hle : weightedObjective rayFirstOp dirDiffOp2 0 1 w y xSharp ≤
        weightedObjective rayFirstOp dirDiffOp2 0 1 w y xOpt := hmin.2 hxOpt
    have hOpt_val : weightedObjective rayFirstOp dirDiffOp2 0 1 w y xOpt = 7 / 2 := by
      rw [weightedObjective_def, fidelity_def, weightedTV_dirDiffOp2, EuclideanSpace.norm_sq_eq]
      simp [rayFirstOp_ofLp, xOpt, w, y]
      norm_num
    have hSharp_val : weightedObjective rayFirstOp dirDiffOp2 0 1 w y xSharp = 11 / 2 := by
      rw [weightedObjective_def, fidelity_def, weightedTV_dirDiffOp2, EuclideanSpace.norm_sq_eq]
      simp [rayFirstOp_ofLp, xSharp, w, y]
      norm_num
    linarith

/-- For $\lambda = 1$ and $w = (1, 1)$, the dual block vector $q$ with pixel-$0$ gradient pair
$(4/5, 4/5)$ satisfies both coordinatewise inequalities $q_{0,0} \le \lambda w_0$ and
$q_{0,1} \le \lambda w_0$, yet $\|q_0\|_2 = \frac{4\sqrt{2}}{5} > 1 = \lambda w_0$, so the exact
conjugate $F_2^*(q) = \top \ne 0$. -/
theorem fenchelConjugate_F₂_eq_top_of_coord_le :
    let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
    let q : BlockGradVec 2 := WithLp.toLp 2 ![WithLp.toLp 2 ![4 / 5, 4 / 5], 0]
    (∀ i : Fin 2, ∀ c : Fin 2, (q.ofLp i).ofLp c ≤ 1 * w.ofLp i) ∧
      TauCeti.fenchelConjugate (innerₗ (BlockGradVec 2)) (F₂_weightedTV 1 w) q = ⊤ := by
  dsimp only
  let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
  let q : BlockGradVec 2 := WithLp.toLp 2 ![WithLp.toLp 2 ![4 / 5, 4 / 5], 0]
  have hw : ∀ i : Fin 2, 0 ≤ w.ofLp i := fun i ↦ by fin_cases i <;> simp [w]
  refine ⟨fun i c ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases c <;> dsimp [q, w] <;> norm_num
  · rw [fenchelConjugate_F₂_weightedTV zero_le_one hw q,
      VariationalAnalysis.charIndicator_of_notMem]
    rw [mem_dualTVBall_iff]
    intro hball
    have h0 := hball 0
    have hsq : ‖q.ofLp 0‖ ^ 2 ≤ (1 * w.ofLp 0) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (q.ofLp 0)]) h0
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp [Fin.sum_univ_two, q, w] at hsq
    norm_num at hsq

/-- For $\lambda = 1$, $w = (1, 1)$, $\sigma = 1$, and $q_0 = (-2, 0)$, the exact Euclidean-ball
projection $\mathrm{prox}_{\sigma F_2^*}(q)_0 = (-1, 0)$ differs from the elementwise formula
$\frac{\lambda w_0 \cdot q_{0,c}}{\max(\lambda w_0, q_{0,c})}$, which yields $(-2, 0)$ since
$\max(1, -2) = 1$. -/
theorem proximalOp_F₂_conj_ne_coordwise :
    let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
    let q : BlockGradVec 2 := WithLp.toLp 2 ![WithLp.toLp 2 ![-2, 0], 0]
    ((VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ (BlockGradVec 2)) (F₂_weightedTV 1 w))
        (1 : ℝ≥0) q).ofLp 0).ofLp 0 ≠
      (1 * w.ofLp 0 * (q.ofLp 0).ofLp 0) / max (1 * w.ofLp 0) ((q.ofLp 0).ofLp 0) := by
  dsimp only
  let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
  let q : BlockGradVec 2 := WithLp.toLp 2 ![WithLp.toLp 2 ![-2, 0], 0]
  have hw : ∀ i : Fin 2, 0 ≤ w.ofLp i := fun i ↦ by fin_cases i <;> simp [w]
  rw [proximalOp_fenchelConjugate_F₂_weightedTV zero_le_one hw one_pos q]
  have hnorm : ‖(WithLp.toLp 2 ![-2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  change (((1 * w.ofLp 0) / max (1 * w.ofLp 0) ‖q.ofLp 0‖) • q.ofLp 0).ofLp 0 ≠
    (1 * w.ofLp 0 * (q.ofLp 0).ofLp 0) / max (1 * w.ofLp 0) ((q.ofLp 0).ofLp 0)
  have hq0 : q.ofLp 0 = WithLp.toLp 2 ![-2, 0] := rfl
  rw [hq0, hnorm]
  dsimp [w]
  norm_num

/-- Signed directional gradient vs. gradient magnitude in the dual update: for $\bar{\mathbf{x}} =
(0, 1) \in \mathcal{X}$, $(D_h \bar{\mathbf{x}})_0 = -1 < 0$ whereas
$|\mathbf{D}\bar{\mathbf{x}}|_0 = +1$. -/
theorem gradBlock_ne_gradMag_pair :
    let xBar : ImageVec 2 := WithLp.toLp 2 ![0, 1]
    ((gradBlock diffOp2 0 xBar).ofLp 0).ofLp 0 ≠ (gradMag diffOp2 0 xBar).ofLp 0 := by
  dsimp only
  let xBar : ImageVec 2 := WithLp.toLp 2 ![0, 1]
  rw [gradBlock_apply, diffOp2_ofLp_zero, gradMag_diffOp2_zero]
  dsimp [xBar]
  norm_num

/-- Sign discrepancy in the primal–dual gap on the non-degenerate undersampled pair
$K = \text{fanRayOp} \ne 0$, $D_h = D_v = \text{diffOp2} \ne 0$ with
$\ker K \cap \ker D = \{\mathbf{0}\}$: at the exact constrained saddle point
$(x^*, z^*) = ((0, 0), ((1), 0))$ for $\lambda = 1$, $w = (1, 1)$, and $y = (-1)$ (where
$M^T z^* = (3, 1) > 0$), the true `primalDualGap` vanishes while replacing $G^*(-M^T z^*)$ by
$G^*(+M^T z^*)$ evaluates to $\top = +\infty$. -/
theorem unnegated_primalDualGap_top_at_saddle :
    let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
    let y : SinoVec 1 := WithLp.toLp 2 ![-1]
    let xStar : ImageVec 2 := 0
    let zStar : DualVec 1 2 := WithLp.toLp 2 (WithLp.toLp 2 ![1], 0)
    fanRayOp ≠ 0 ∧ diffOp2 ≠ 0 ∧
      LinearMap.ker fanRayOp.toLinearMap ⊓
        LinearMap.ker (grad2D diffOp2 diffOp2).toLinearMap = ⊥ ∧
      primalDualGap fanRayOp diffOp2 diffOp2 1 w y xStar zStar = 0 ∧
      G_primal 2 xStar + F_dual 1 w y (stackedOp fanRayOp diffOp2 diffOp2 xStar) +
        TauCeti.fenchelConjugate (innerₗ (ImageVec 2)) (G_primal 2)
          ((stackedOp fanRayOp diffOp2 diffOp2).adjoint zStar) +
        TauCeti.fenchelConjugate (innerₗ (DualVec 1 2)) (F_dual 1 w y) zStar = ⊤ := by
  dsimp only
  let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
  let y : SinoVec 1 := WithLp.toLp 2 ![-1]
  let zStar : DualVec 1 2 := WithLp.toLp 2 (WithLp.toLp 2 ![1], 0)
  have hw : ∀ i : Fin 2, 0 ≤ w.ofLp i := fun i ↦ by fin_cases i <;> simp [w]
  have hadj_pos :
      ∀ i : Fin 2, 0 < ((stackedOp fanRayOp diffOp2 diffOp2).adjoint zStar).ofLp i := by
    intro i
    rw [stackedOp_adjoint_apply]
    simp only [zStar, map_zero, add_zero]
    rw [fanRayOp, toCLM_adjoint, toCLM_ofLp, Matrix.mulVec, dotProduct]
    fin_cases i <;> simp [Matrix.of_apply]
  have hneg_mem : -((stackedOp fanRayOp diffOp2 diffOp2).adjoint zStar) ∈ nonposCone 2 := by
    rw [mem_nonposCone_iff]
    intro i
    rw [WithLp.ofLp_neg, Pi.neg_apply]
    linarith [hadj_pos i]
  have hpos_notMem : (stackedOp fanRayOp diffOp2 diffOp2).adjoint zStar ∉ nonposCone 2 := by
    rw [mem_nonposCone_iff]
    intro hle
    linarith [hle 0, hadj_pos 0]
  have hF0 : F_dual 1 w y (stackedOp fanRayOp diffOp2 diffOp2 0) = ((1 / 2 : ℝ) : EReal) := by
    rw [F_dual_stackedOp_eq, weightedObjective_def, fidelity_def, weightedTV_zero]
    have hy_sq : ‖(0 : SinoVec 1) - y‖ ^ 2 = 1 := by
      rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
      simp [y]
    rw [map_zero, hy_sq]
    norm_num
  have hball : zStar.ofLp.2 ∈ dualTVBall 1 w := by
    rw [mem_dualTVBall_iff]
    intro i
    change ‖(0 : BlockGradVec 2).ofLp i‖ ≤ 1 * w.ofLp i
    simp only [WithLp.ofLp_zero, Pi.zero_apply, norm_zero, one_mul]
    exact hw i
  have hFStar : TauCeti.fenchelConjugate (innerₗ (DualVec 1 2)) (F_dual 1 w y) zStar =
      ((-1 / 2 : ℝ) : EReal) := by
    rw [fenchelConjugate_F_dual_explicit zero_le_one hw y zStar,
      VariationalAnalysis.charIndicator_of_mem hball, add_zero]
    have hp_sq : ‖zStar.ofLp.1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [zStar]
    have hp_inner : ⟪zStar.ofLp.1, y⟫_ℝ = -1 := by
      rw [PiLp.inner_apply]; simp [zStar, y]
    rw [hp_inner, hp_sq]
    norm_num
  refine ⟨fanRayOp_ne_zero, diffOp2_ne_zero, ker_fanRayOp_inf_ker_diffOp2_eq_bot, ?_, ?_⟩
  · rw [primalDualGap_apply, G_primal_apply,
      VariationalAnalysis.charIndicator_of_mem (zero_mem_nonnegOrthant 2), zero_add, hF0,
      fenchelConjugate_G_primal, VariationalAnalysis.charIndicator_of_mem hneg_mem, add_zero,
      hFStar, ← EReal.coe_add]
    norm_num
  · rw [G_primal_apply, VariationalAnalysis.charIndicator_of_mem (zero_mem_nonnegOrthant 2),
      zero_add, hF0, fenchelConjugate_G_primal,
      VariationalAnalysis.charIndicator_of_notMem hpos_notMem, hFStar,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- Moreover, for the same non-degenerate operators $(K, D_h, D_v) = (\text{fanRayOp},
\text{diffOp2}, \text{diffOp2})$, at $y = (4)$ and the feasible primal–dual pair
$x = (1, 1) \in \mathcal{X}$, $z = ((-2), 0)$, replacing $G^*(-M^T z)$ by $G^*(+M^T z)$ produces a
strictly negative value $(-6 < 0)$, violating nonnegativity of the primal–dual gap. -/
theorem unnegated_primalDualGap_neg :
    let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
    let y : SinoVec 1 := WithLp.toLp 2 ![4]
    let x : ImageVec 2 := WithLp.toLp 2 ![1, 1]
    let z : DualVec 1 2 := WithLp.toLp 2 (WithLp.toLp 2 ![-2], 0)
    fanRayOp ≠ 0 ∧ diffOp2 ≠ 0 ∧
      LinearMap.ker fanRayOp.toLinearMap ⊓
        LinearMap.ker (grad2D diffOp2 diffOp2).toLinearMap = ⊥ ∧
      x ∈ nonnegOrthant 2 ∧
      G_primal 2 x + F_dual 1 w y (stackedOp fanRayOp diffOp2 diffOp2 x) +
        TauCeti.fenchelConjugate (innerₗ (ImageVec 2)) (G_primal 2)
          ((stackedOp fanRayOp diffOp2 diffOp2).adjoint z) +
        TauCeti.fenchelConjugate (innerₗ (DualVec 1 2)) (F_dual 1 w y) z =
        ((-6 : ℝ) : EReal) := by
  dsimp only
  let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
  let y : SinoVec 1 := WithLp.toLp 2 ![4]
  let x : ImageVec 2 := WithLp.toLp 2 ![1, 1]
  let z : DualVec 1 2 := WithLp.toLp 2 (WithLp.toLp 2 ![-2], 0)
  have hx : x ∈ nonnegOrthant 2 := fun i ↦ by fin_cases i <;> simp [x]
  have hw : ∀ i : Fin 2, 0 ≤ w.ofLp i := fun i ↦ by fin_cases i <;> simp [w]
  have hadj_mem : (stackedOp fanRayOp diffOp2 diffOp2).adjoint z ∈ nonposCone 2 := by
    rw [mem_nonposCone_iff]
    intro i
    rw [stackedOp_adjoint_apply]
    simp only [z, map_zero, add_zero]
    rw [fanRayOp, toCLM_adjoint, toCLM_ofLp, Matrix.mulVec, dotProduct]
    fin_cases i <;> simp [Matrix.of_apply]
  have hFx : F_dual 1 w y (stackedOp fanRayOp diffOp2 diffOp2 x) = 0 := by
    rw [F_dual_stackedOp_eq, weightedObjective_def, fidelity_def, weightedTV_def]
    have hKx : fanRayOp x - y = 0 := by
      apply WithLp.ofLp_injective; ext i; fin_cases i
      simp [fanRayOp_ofLp, x, y]
      norm_num
    have hDx : diffOp2 x = 0 := by
      apply WithLp.ofLp_injective; ext i
      fin_cases i <;> simp [diffOp2_ofLp_zero, diffOp2_ofLp_one, x]
    simp [hKx, gradMag_apply, hDx]
  have hball : z.ofLp.2 ∈ dualTVBall 1 w := by
    rw [mem_dualTVBall_iff]
    intro i
    change ‖(0 : BlockGradVec 2).ofLp i‖ ≤ 1 * w.ofLp i
    simp only [WithLp.ofLp_zero, Pi.zero_apply, norm_zero, one_mul]
    exact hw i
  have hFStar : TauCeti.fenchelConjugate (innerₗ (DualVec 1 2)) (F_dual 1 w y) z =
      ((-6 : ℝ) : EReal) := by
    rw [fenchelConjugate_F_dual_explicit zero_le_one hw y z,
      VariationalAnalysis.charIndicator_of_mem hball, add_zero]
    have hp_sq : ‖z.ofLp.1‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [z]; norm_num
    have hp_inner : ⟪z.ofLp.1, y⟫_ℝ = -8 := by
      rw [PiLp.inner_apply]; simp [z, y]; norm_num
    rw [hp_inner, hp_sq]
    norm_num
  refine ⟨fanRayOp_ne_zero, diffOp2_ne_zero, ker_fanRayOp_inf_ker_diffOp2_eq_bot, hx, ?_⟩
  rw [G_primal_apply, VariationalAnalysis.charIndicator_of_mem hx, zero_add, hFx, zero_add,
    fenchelConjugate_G_primal, VariationalAnalysis.charIndicator_of_mem hadj_mem, zero_add, hFStar]

/-! ### 4. Appendix Discrepancy Counterexamples -/

/-- First counterexample to compact uniform convergence without compact containment of minimizers:
continuous functions $f_k(x_0, x_1) = \min(x_0, 1) + x_1 - 2 \max(0, 1 - |x_0 - (k + 3)|)$ on
$\mathcal{X} = \mathbb{R}^2_{\ge 0}$ converge uniformly on every compact subset of $\mathcal{X}$
to $f^*(x_0, x_1) = \min(x_0, 1) + x_1$, each $f_k$ has unique global minimizer
$\mathbf{x}_k = (k + 3, 0) \in \mathcal{X}$, $f^*$ has unique global minimizer
$\mathbf{x}^* = (0, 0) \in \mathcal{X}$, yet $\|\mathbf{x}_k - \mathbf{x}^*\|_1 \not\to 0$. -/
theorem counterexample_compact_unif_unbounded_minimizers :
    let fStar : ImageVec 2 → ℝ := fun x ↦ min (x.ofLp 0) 1 + x.ofLp 1
    let f : ℕ → ImageVec 2 → ℝ := fun k x ↦
      fStar x - 2 * max 0 (1 - |x.ofLp 0 - ((k : ℝ) + 3)|)
    let xk : ℕ → ImageVec 2 := fun k ↦ WithLp.toLp 2 ![(k : ℝ) + 3, 0]
    (∀ k, Continuous (f k)) ∧
      Continuous fStar ∧
      (∀ K ⊆ nonnegOrthant 2, IsCompact K → TendstoUniformlyOn f fStar atTop K) ∧
      (∀ k, minSet (f k) = {xk k}) ∧
      minSet fStar = {0} ∧
      ¬ Tendsto (fun k ↦ vecL1Norm (xk k - 0)) atTop (𝓝 0) := by
  dsimp only
  let fStar : ImageVec 2 → ℝ := fun x ↦ min (x.ofLp 0) 1 + x.ofLp 1
  let f : ℕ → ImageVec 2 → ℝ := fun k x ↦
    fStar x - 2 * max 0 (1 - |x.ofLp 0 - ((k : ℝ) + 3)|)
  let xk : ℕ → ImageVec 2 := fun k ↦ WithLp.toLp 2 ![(k : ℝ) + 3, 0]
  have hcont_coord : ∀ i : Fin 2, Continuous (fun x : ImageVec 2 ↦ x.ofLp i) :=
    fun i ↦ PiLp.continuous_apply 2 _ i
  have hfStar_cont : Continuous fStar :=
    ((hcont_coord 0).min continuous_const).add (hcont_coord 1)
  have hf_cont : ∀ k, Continuous (f k) := fun k ↦
    hfStar_cont.sub (continuous_const.mul (continuous_const.max
      (continuous_const.sub ((hcont_coord 0).sub continuous_const).abs)))
  refine ⟨hf_cont, hfStar_cont, ?_, ?_, ?_, ?_⟩
  · intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ImageVec 2)
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with k hk x hxK
    have hx_norm : ‖x‖ ≤ max R 0 := by
      have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK
      exact h1.trans (le_max_left R 0)
    have hx0_le : x.ofLp 0 ≤ max R 0 := by
      calc x.ofLp 0 ≤ |x.ofLp 0| := le_abs_self _
        _ = ‖x.ofLp 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
        _ ≤ max R 0 := hx_norm
    have hhat0 : max 0 (1 - |x.ofLp 0 - ((k : ℝ) + 3)|) = 0 := by
      apply max_eq_left
      have hk_gt : max R 0 < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr hk)
      have hdiff : 1 ≤ |x.ofLp 0 - ((k : ℝ) + 3)| := by
        rw [abs_of_neg (by linarith)]
        linarith
      linarith
    change dist (fStar x) (f k x) < ε
    simp [f, hhat0, hε]
  · intro k
    change minSet (f k) = {xk k}
    rw [Set.eq_singleton_iff_unique_mem]
    have hxk_orth : xk k ∈ nonnegOrthant 2 :=
      fun i ↦ by fin_cases i <;> dsimp [xk] <;> positivity
    have hfk_xk : f k (xk k) = -1 := by
      have hmin1 : min ((k : ℝ) + 3) 1 = 1 :=
        min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
      simp [f, fStar, xk, hmin1]
      norm_num
    have hge : ∀ x ∈ nonnegOrthant 2, -1 ≤ f k x ∧ (f k x = -1 → x = xk k) := by
      intro x hx
      have hx0 : 0 ≤ x.ofLp 0 := hx 0
      have hx1 : 0 ≤ x.ofLp 1 := hx 1
      by_cases hcase : x.ofLp 0 ≤ (k : ℝ) + 2
      · have hhat0 : max 0 (1 - |x.ofLp 0 - ((k : ℝ) + 3)|) = 0 := by
          apply max_eq_left
          rw [abs_of_neg (by linarith)]
          linarith
        have hfstar_nn : 0 ≤ fStar x := add_nonneg (le_min hx0 zero_le_one) hx1
        have hfk_eq : f k x = fStar x := by simp [f, hhat0]
        refine ⟨by linarith, fun heq ↦ by linarith⟩
      · push Not at hcase
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hmin1 : min (x.ofLp 0) 1 = 1 := min_eq_right (by linarith)
        have hhat_le : max 0 (1 - |x.ofLp 0 - ((k : ℝ) + 3)|) ≤ 1 :=
          max_le zero_le_one (by linarith [abs_nonneg (x.ofLp 0 - ((k : ℝ) + 3))])
        have hfk_simp : f k x = 1 + x.ofLp 1 - 2 * max 0 (1 - |x.ofLp 0 - ((k : ℝ) + 3)|) := by
          simp [f, fStar, hmin1]
        refine ⟨by linarith, fun heq ↦ ?_⟩
        have hhat_eq1 : max 0 (1 - |x.ofLp 0 - ((k : ℝ) + 3)|) = 1 := by linarith
        have hx1_eq0 : x.ofLp 1 = 0 := by linarith
        have habs0 : |x.ofLp 0 - ((k : ℝ) + 3)| = 0 := by
          rcases max_choice 0 (1 - |x.ofLp 0 - ((k : ℝ) + 3)|) with h0 | h1
          · linarith
          · linarith [abs_nonneg (x.ofLp 0 - ((k : ℝ) + 3))]
        have hx0_eq : x.ofLp 0 = (k : ℝ) + 3 := sub_eq_zero.mp (abs_eq_zero.mp habs0)
        apply WithLp.ofLp_injective; ext i
        fin_cases i <;> simp [xk, hx0_eq, hx1_eq0]
    refine ⟨⟨hxk_orth, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · change f k (xk k) ≤ f k x
      rw [hfk_xk]; exact (hge x hx).1
    · have hle : f k x ≤ -1 := by
        have h := hx.2 hxk_orth
        change f k x ≤ f k (xk k) at h
        rwa [hfk_xk] at h
      exact (hge x hx.1).2 (le_antisymm hle (hge x hx.1).1)
  · change minSet fStar = {0}
    rw [Set.eq_singleton_iff_unique_mem]
    have hf0 : fStar 0 = 0 := by simp [fStar]
    refine ⟨⟨zero_mem_nonnegOrthant 2, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · change fStar 0 ≤ fStar x
      rw [hf0]
      exact add_nonneg (le_min (hx 0) zero_le_one) (hx 1)
    · have hle : fStar x ≤ 0 := by
        have h := hx.2 (zero_mem_nonnegOrthant 2)
        change fStar x ≤ fStar 0 at h
        rwa [hf0] at h
      have h0_nn : 0 ≤ min (x.ofLp 0) 1 := le_min (hx.1 0) zero_le_one
      have h1_nn : 0 ≤ x.ofLp 1 := hx.1 1
      have hmin0 : min (x.ofLp 0) 1 = 0 := by linarith
      have hx1_0 : x.ofLp 1 = 0 := by linarith
      have hx0_0 : x.ofLp 0 = 0 := by
        rcases min_cases (x.ofLp 0) 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      apply WithLp.ofLp_injective; ext i
      fin_cases i <;> simp [hx0_0, hx1_0]
  · intro hlim
    have hge3 : ∀ k, (3 : ℝ) ≤ vecL1Norm (xk k - 0) := fun k ↦ by
      rw [sub_zero, vecL1Norm_def, Fin.sum_univ_two]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      simp only [xk, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, add_zero,
        abs_of_pos hk_pos]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
    have h0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (vecL1Norm_nonneg _)] at h0
    linarith [hge3 N]

/-- Second counterexample to compact uniform convergence (bounded minimizers in a fixed compact set
$C \subseteq \mathcal{X}$ and uniform convergence on all of $\mathcal{X}$, but non-LSC limit
$f^*$): $f_k \to f^*$ uniformly on $\mathcal{X} = \mathbb{R}^2_{\ge 0}$, every unique minimizer
$\mathbf{x}_k = (\frac{1}{k+2}, 0)$ lies in the compact ball $C = \mathcal{X} \cap
\overline{B}(0, 1)$, $f^*$ has unique global minimizer $\mathbf{x}^* = (1, 0)$, yet
$\|\mathbf{x}_k - \mathbf{x}^*\|_1 \to 1 \ne 0$. -/
theorem counterexample_compact_unif_not_lsc :
    let fStar : ImageVec 2 → ℝ := fun x ↦
      x.ofLp 1 + if x.ofLp 0 = 0 then 1 else if x.ofLp 0 = 1 then 0 else x.ofLp 0
    let xk : ℕ → ImageVec 2 := fun k ↦ WithLp.toLp 2 ![((k : ℝ) + 2)⁻¹, 0]
    let xStar : ImageVec 2 := WithLp.toLp 2 ![1, 0]
    let f : ℕ → ImageVec 2 → ℝ := fun k x ↦
      if x = xk k then -(((k : ℝ) + 2)⁻¹) else fStar x
    let C : Set (ImageVec 2) := nonnegOrthant 2 ∩ Metric.closedBall 0 1
    C ⊆ nonnegOrthant 2 ∧ IsCompact C ∧ (∀ k, xk k ∈ C) ∧
      TendstoUniformlyOn f fStar atTop (nonnegOrthant 2) ∧
      (∀ k, minSet (f k) = {xk k}) ∧
      minSet fStar = {xStar} ∧
      ¬ Tendsto (fun k ↦ vecL1Norm (xk k - xStar)) atTop (𝓝 0) := by
  dsimp only
  let fStar : ImageVec 2 → ℝ := fun x ↦
    x.ofLp 1 + if x.ofLp 0 = 0 then 1 else if x.ofLp 0 = 1 then 0 else x.ofLp 0
  let xk : ℕ → ImageVec 2 := fun k ↦ WithLp.toLp 2 ![((k : ℝ) + 2)⁻¹, 0]
  let xStar : ImageVec 2 := WithLp.toLp 2 ![1, 0]
  let f : ℕ → ImageVec 2 → ℝ := fun k x ↦
    if x = xk k then -(((k : ℝ) + 2)⁻¹) else fStar x
  let C : Set (ImageVec 2) := nonnegOrthant 2 ∩ Metric.closedBall 0 1
  have hC_comp : IsCompact C :=
    (isCompact_closedBall (0 : ImageVec 2) 1).inter_left (isClosed_nonnegOrthant 2)
  have hxk_pos : ∀ k : ℕ, 0 < ((k : ℝ) + 2)⁻¹ := fun k ↦ inv_pos.mpr (by positivity)
  have hxk_lt1 : ∀ k : ℕ, ((k : ℝ) + 2)⁻¹ < 1 := fun k ↦
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hxk_orth : ∀ k : ℕ, xk k ∈ nonnegOrthant 2 := fun k i ↦ by
    fin_cases i <;> simp [xk, (hxk_pos k).le]
  have hxk_C : ∀ k : ℕ, xk k ∈ C := fun k ↦ by
    refine ⟨hxk_orth k, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖xk k‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, xk, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [hxk_pos k, hxk_lt1 k]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq Real.sqrt_one
  have hfStar_nonneg : ∀ x ∈ nonnegOrthant 2, 0 ≤ fStar x := by
    intro x hx
    dsimp [fStar]
    split_ifs <;> linarith [hx 0, hx 1]
  refine ⟨Set.inter_subset_left, hC_comp, hxk_C, ?_, ?_, ?_, ?_⟩
  · change TendstoUniformlyOn f fStar atTop (nonnegOrthant 2)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk x _
    by_cases hxeq : x = xk k
    · subst hxeq
      have h0_ne0 : ((k : ℝ) + 2)⁻¹ ≠ 0 := (hxk_pos k).ne'
      have h0_ne1 : ((k : ℝ) + 2)⁻¹ ≠ 1 := (hxk_lt1 k).ne
      have hfStar_xk : fStar (xk k) = ((k : ℝ) + 2)⁻¹ := by
        simp [fStar, xk, h0_ne0, h0_ne1]
      have hfk_xk : f k (xk k) = -(((k : ℝ) + 2)⁻¹) := by simp [f]
      rw [Real.dist_eq, hfStar_xk, hfk_xk, sub_neg_eq_add, ← two_mul,
        abs_of_pos (mul_pos two_pos (hxk_pos k))]
      have hk_gt : 2 / ε < (k : ℝ) + 2 := by
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have hdiv : 2 / ((k : ℝ) + 2) < ε := (div_lt_iff₀ (by positivity)).mpr
        ((div_lt_iff₀ hε).mp hk_gt |>.trans_eq (mul_comm _ _))
      simpa [div_eq_mul_inv] using hdiv
    · simp [f, hxeq, hε]
  · intro k
    change minSet (f k) = {xk k}
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨hxk_orth k, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · change f k (xk k) ≤ f k x
      by_cases hxeq : x = xk k
      · subst hxeq; exact le_rfl
      · simp only [f, ↓reduceIte, hxeq]
        linarith [hxk_pos k, hfStar_nonneg x hx]
    · by_contra hne
      have hle : f k x ≤ f k (xk k) := hx.2 (hxk_orth k)
      simp only [f, hne, ↓reduceIte] at hle
      linarith [hxk_pos k, hfStar_nonneg x hx.1]
  · change minSet fStar = {xStar}
    rw [Set.eq_singleton_iff_unique_mem]
    have hxStar_orth : xStar ∈ nonnegOrthant 2 := fun i ↦ by fin_cases i <;> simp [xStar]
    have hfStar_xStar : fStar xStar = 0 := by simp [fStar, xStar]
    refine ⟨⟨hxStar_orth, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · change fStar xStar ≤ fStar x
      rw [hfStar_xStar]; exact hfStar_nonneg x hx
    · have hle : fStar x ≤ 0 := by
        have h := hx.2 hxStar_orth
        change fStar x ≤ fStar xStar at h
        rwa [hfStar_xStar] at h
      have hx0 : 0 ≤ x.ofLp 0 := hx.1 0
      have hx1 : 0 ≤ x.ofLp 1 := hx.1 1
      dsimp [fStar] at hle
      by_cases h0 : x.ofLp 0 = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at hle; linarith
      · by_cases h1 : x.ofLp 0 = 1
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
            ite_eq_left_iff.mpr fun h ↦ absurd h1 h, add_zero] at hle
          have hx1_eq : x.ofLp 1 = 0 := le_antisymm hle hx1
          apply WithLp.ofLp_injective; ext i
          fin_cases i <;> simp [xStar, h1, hx1_eq]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
            ite_eq_right_iff.mpr fun h ↦ absurd h h1] at hle
          have hx0_pos : 0 < x.ofLp 0 := lt_of_le_of_ne hx0 (Ne.symm h0)
          linarith
  · intro hlim
    have hge_half : ∀ k : ℕ, (1 / 2 : ℝ) ≤ vecL1Norm (xk k - xStar) := fun k ↦ by
      rw [vecL1Norm_def, Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, xk, xStar, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, abs_zero, add_zero]
      have hle_half : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [abs_of_neg (by linarith)]
      linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 4) (by norm_num)
    have h0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (vecL1Norm_nonneg _)] at h0
    linarith [hge_half N]

/-- Refutation of the global quadratic fidelity bound
$\left|\frac{1}{2}\|\mathbf{K}\mathbf{x} - \mathbf{y}^\delta\|_2^2 -
\frac{1}{2}\|\mathbf{K}\mathbf{x} - \mathbf{y}^0\|_2^2\right| \le
\frac{1}{2}\|\mathbf{y}^\delta - \mathbf{y}^0\|_2^2$ on $\mathcal{X}$: for $K = \text{raySumOp}$,
$y^0 = 0$, $y^\delta = (1)$, and $x = (2, 0) \in \mathcal{X}$, the left-hand side is $3 / 2$ while
the right-hand side is $1 / 2$. -/
theorem not_global_quadratic_fidelity_bound :
    let y0 : SinoVec 1 := 0
    let yDelta : SinoVec 1 := WithLp.toLp 2 ![1]
    let x : ImageVec 2 := WithLp.toLp 2 ![2, 0]
    x ∈ nonnegOrthant 2 ∧
      ¬ (|fidelity raySumOp yDelta x - fidelity raySumOp y0 x| ≤
          (1 / 2 : ℝ) * ‖yDelta - y0‖ ^ 2) := by
  dsimp only
  let yDelta : SinoVec 1 := WithLp.toLp 2 ![1]
  let x : ImageVec 2 := WithLp.toLp 2 ![2, 0]
  refine ⟨fun i ↦ by fin_cases i <;> dsimp [x] <;> norm_num, ?_⟩
  rw [fidelity_def, fidelity_def, sub_zero, sub_zero]
  have h1 : ‖raySumOp x - yDelta‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [raySumOp_ofLp, x, yDelta]; norm_num
  have h2 : ‖raySumOp x‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [raySumOp_ofLp, x]; norm_num
  have h3 : ‖yDelta‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [yDelta]
  rw [h1, h2, h3]
  norm_num

/-- Refutation of norm-coercivity of the weighted TV seminorm
$\mathbf{x} \mapsto \lambda TV_{\mathbf{w}}(\mathbf{x})$ alone on $\mathcal{X} =
\mathbb{R}^2_{\ge 0}$: for the nonzero discrete difference operator `diffOp2`, strictly positive
weights $w = (1, 1)$, and $\lambda = 1$, every constant image $c \cdot (1, 1) \in \mathcal{X}$
($c \ge 0$) has zero weighted TV, so the sublevel set $\{\mathbf{x} \in \mathcal{X} \mid
TV_{\mathbf{w}}(\mathbf{x}) \le 0\}$ is unbounded. -/
theorem not_isNormCoerciveOn_weightedTV :
    let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
    diffOp2 ≠ 0 ∧ (∀ i : Fin 2, 0 < w.ofLp i) ∧
      ¬ TauCeti.IsNormCoerciveOn
          (fun x : ImageVec 2 ↦ (1 * weightedTV diffOp2 0 w x : EReal))
          (nonnegOrthant 2) := by
  dsimp only
  let w : ImageVec 2 := WithLp.toLp 2 ![1, 1]
  refine ⟨?_, fun i ↦ by fin_cases i <;> simp, ?_⟩
  · intro h0
    have h := congrArg (fun T : ImageVec 2 →L[ℝ] ImageVec 2 ↦
      (T (WithLp.toLp 2 ![1, 0])).ofLp 0) h0
    simp [diffOp2_ofLp_zero] at h
  · rw [TauCeti.isNormCoerciveOn_iff]
    intro hcoerc
    obtain ⟨R, hR⟩ := (hcoerc 0).subset_closedBall (0 : ImageVec 2)
    let c : ℝ := max R 0 + 1
    have hc : 0 < c := by positivity
    let x : ImageVec 2 := WithLp.toLp 2 ![c, c]
    have hx_mem : x ∈ {u ∈ nonnegOrthant 2 | (1 * weightedTV diffOp2 0 w u : EReal) ≤ 0} := by
      refine ⟨fun i ↦ by fin_cases i <;> simp [x, hc.le], ?_⟩
      rw [weightedTV_diffOp2]
      simp [x]
    have hx_norm : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hx_mem
    have hx_ge : c ≤ ‖x‖ := by
      calc c = |x.ofLp 0| := by simp [x, abs_of_pos hc]
        _ = ‖x.ofLp 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have hR_le : R ≤ max R 0 := le_max_left R 0
    linarith

private lemma abs_ofLp_le_vecLpNorm {k : ℕ} {p : ℝ} (hp : 0 < p)
    (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |v.ofLp i| ≤ vecLpNorm p v := by
  have hterm : |v.ofLp i| ^ p ≤ ∑ j : Fin k, |v.ofLp j| ^ p :=
    Finset.single_le_sum (f := fun j ↦ |v.ofLp j| ^ p)
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hterm (inv_nonneg.mpr hp.le)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one,
    ← vecLpNorm_def] at hrpow

/-- Whenever $\ker(\mathbf{K}) \ne \{\mathbf{0}\}$, taking the supremum over the full unbounded
orthant $\mathcal{X} = \mathbb{R}^n_{\ge 0}$ forces `accuracyErr K Psi p = ⊤` for every map
`Psi : SinoVec m → ImageVec n` and every `0 < p`. -/
theorem accuracyErr_eq_top_of_ker_ne_bot {m n : ℕ} {K : ImageVec n →L[ℝ] SinoVec m}
    (hker : LinearMap.ker K.toLinearMap ≠ ⊥) (Psi : SinoVec m → ImageVec n)
    {p : ℝ} (hp : 0 < p) :
    accuracyErr K Psi p = ⊤ := by
  by_contra hne_top
  have hex_v : ∃ v ∈ LinearMap.ker K.toLinearMap, v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hker (by rw [Submodule.eq_bot_iff]; exact hall)
  obtain ⟨v, hv_ker, hv_ne⟩ := hex_v
  have hex_i : ∃ i : Fin n, v.ofLp i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (by apply WithLp.ofLp_injective; exact funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i
  let c : ℝ := |v.ofLp i₀|
  have hc : 0 < c := abs_pos.mpr hi₀
  let R : ℝ := (accuracyErr K Psi p).toReal
  have hR_nn : 0 ≤ R := accuracyErr_toReal_nonneg K Psi p
  have hbd : ∀ x ∈ nonnegOrthant n, vecLpNorm p (Psi (K x) - x) ≤ R :=
    (accuracyErr_le_iff K Psi p R).mp
      (EReal.coe_toReal hne_top (accuracyErr_ne_bot K Psi p)).symm.le
  let t : ℝ := (2 * R + 1) / c
  have ht : 0 < t := div_pos (by positivity) hc
  let vPos : ImageVec n := WithLp.toLp 2 (fun i ↦ max (v.ofLp i) 0)
  let vNeg : ImageVec n := WithLp.toLp 2 (fun i ↦ max (-v.ofLp i) 0)
  have hv_sub : vPos - vNeg = v := by
    apply WithLp.ofLp_injective; ext i
    change max (v.ofLp i) 0 - max (-v.ofLp i) 0 = v.ofLp i
    by_cases hvi : 0 ≤ v.ofLp i
    · rw [max_eq_left hvi, max_eq_right (by linarith), sub_zero]
    · push Not at hvi; rw [max_eq_right hvi.le, max_eq_left (by linarith)]; ring
  have hvPos_orth : t • vPos ∈ nonnegOrthant n := fun i ↦
    mul_nonneg ht.le (le_max_right (v.ofLp i) 0)
  have hvNeg_orth : t • vNeg ∈ nonnegOrthant n := fun i ↦
    mul_nonneg ht.le (le_max_right (-v.ofLp i) 0)
  have hK_eq : K (t • vPos) = K (t • vNeg) := by
    apply sub_eq_zero.mp
    have hv0 : K v = 0 := hv_ker
    rw [← map_sub, ← smul_sub, hv_sub, map_smul, hv0, smul_zero]
  have hb1 : |(Psi (K (t • vPos)) - t • vPos).ofLp i₀| ≤ R :=
    (abs_ofLp_le_vecLpNorm hp _ i₀).trans (hbd (t • vPos) hvPos_orth)
  have hb2 : |(Psi (K (t • vPos)) - t • vNeg).ofLp i₀| ≤ R := by
    rw [hK_eq]; exact (abs_ofLp_le_vecLpNorm hp _ i₀).trans (hbd (t • vNeg) hvNeg_orth)
  have hdiff_i₀ : (Psi (K (t • vPos)) - t • vNeg).ofLp i₀ -
      (Psi (K (t • vPos)) - t • vPos).ofLp i₀ = t * v.ofLp i₀ := by
    have hv_i₀ : vPos.ofLp i₀ - vNeg.ofLp i₀ = v.ofLp i₀ :=
      congrArg (fun u : ImageVec n ↦ u.ofLp i₀) hv_sub
    change (Psi (K (t • vPos))).ofLp i₀ - t * vNeg.ofLp i₀ -
      ((Psi (K (t • vPos))).ofLp i₀ - t * vPos.ofLp i₀) = t * v.ofLp i₀
    calc (Psi (K (t • vPos))).ofLp i₀ - t * vNeg.ofLp i₀ -
          ((Psi (K (t • vPos))).ofLp i₀ - t * vPos.ofLp i₀)
        = t * (vPos.ofLp i₀ - vNeg.ofLp i₀) := by ring
      _ = t * v.ofLp i₀ := by rw [hv_i₀]
  have htc_eq : t * c = 2 * R + 1 := div_mul_cancel₀ (2 * R + 1) hc.ne'
  have htc_le : t * c ≤ 2 * R := by
    calc t * c = |t * v.ofLp i₀| := by rw [abs_mul, abs_of_pos ht]
      _ = |(Psi (K (t • vPos)) - t • vNeg).ofLp i₀ -
            (Psi (K (t • vPos)) - t • vPos).ofLp i₀| := by rw [hdiff_i₀]
      _ ≤ |(Psi (K (t • vPos)) - t • vNeg).ofLp i₀| +
            |(Psi (K (t • vPos)) - t • vPos).ofLp i₀| := abs_sub _ _
      _ ≤ R + R := add_le_add hb2 hb1
      _ = 2 * R := by ring
  linarith

/-- Whenever $\ker(\mathbf{K}) \ne \{\mathbf{0}\}$ and $0 < p$, no reconstructor
`Psi : SinoVec m → ImageVec n` satisfies `IsFinAccurate K Psi p` over the full unbounded orthant
`nonnegOrthant n`. -/
theorem not_isFinAccurate_of_ker_ne_bot {m n : ℕ} {K : ImageVec n →L[ℝ] SinoVec m}
    (hker : LinearMap.ker K.toLinearMap ≠ ⊥) (Psi : SinoVec m → ImageVec n)
    {p : ℝ} (hp : 0 < p) :
    ¬ IsFinAccurate K Psi p := by
  rw [isFinAccurate_iff, accuracyErr_eq_top_of_ker_ne_bot hker Psi hp]; exact lt_irrefl ⊤

/-- In the strictly under-determined regime $m < n$, rank–nullity implies $\ker(\mathbf{K}) \ne
\{\mathbf{0}\}$, so `¬ IsFinAccurate K Psi p` holds for every `K : ImageVec n →L[ℝ] SinoVec m`,
every `Psi : SinoVec m → ImageVec n`, and every `0 < p`. -/
theorem not_isFinAccurate_of_lt {m n : ℕ} (hm : m < n) (K : ImageVec n →L[ℝ] SinoVec m)
    (Psi : SinoVec m → ImageVec n) {p : ℝ} (hp : 0 < p) :
    ¬ IsFinAccurate K Psi p := by
  refine not_isFinAccurate_of_ker_ne_bot ?_ Psi hp
  intro hbot
  have hrn := LinearMap.finrank_range_add_finrank_ker K.toLinearMap
  have hrng := Submodule.finrank_le (LinearMap.range K.toLinearMap)
  have hbot0 : Module.finrank ℝ (⊥ : Submodule ℝ (ImageVec n)) = 0 := by simp
  rw [hbot, hbot0, add_zero] at hrn
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hrn hrng
  omega

/-! ### 5. Joint Intended-Domain Non-Vacuity of Main Theorems -/

/-- Horizontal boundary-difference operator $D_h : \mathbb{R}^2 \to \mathbb{R}^2$ mapping
$(x_0, x_1) \mapsto (2 x_0, 0)$. -/
noncomputable def horizBoundaryOp2 : ImageVec 2 →L[ℝ] ImageVec 2 :=
  toCLM (Matrix.of fun (i j : Fin 2) ↦
    if i = 0 then (if j = 0 then (2 : ℝ) else 0) else 0)

/-- Vertical pixel-difference operator $D_v : \mathbb{R}^2 \to \mathbb{R}^2$ mapping
$(x_0, x_1) \mapsto (0, x_1 - x_0)$. -/
noncomputable def vertDiffOp2 : ImageVec 2 →L[ℝ] ImageVec 2 :=
  toCLM (Matrix.of fun (i j : Fin 2) ↦
    if i = 0 then 0 else (if j = 0 then (-1 : ℝ) else 1))

private lemma horizBoundaryOp2_ofLp_zero (x : ImageVec 2) :
    (horizBoundaryOp2 x).ofLp 0 = 2 * x.ofLp 0 := by
  rw [horizBoundaryOp2, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]

private lemma horizBoundaryOp2_ofLp_one (x : ImageVec 2) :
    (horizBoundaryOp2 x).ofLp 1 = 0 := by
  rw [horizBoundaryOp2, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]

private lemma vertDiffOp2_ofLp_zero (x : ImageVec 2) :
    (vertDiffOp2 x).ofLp 0 = 0 := by
  rw [vertDiffOp2, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]

private lemma vertDiffOp2_ofLp_one (x : ImageVec 2) :
    (vertDiffOp2 x).ofLp 1 = x.ofLp 1 - x.ofLp 0 := by
  rw [vertDiffOp2, toCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [Matrix.of_apply]; ring

private lemma gradMag_horizVert_zero (x : ImageVec 2) :
    (gradMag horizBoundaryOp2 vertDiffOp2 x).ofLp 0 = 2 * |x.ofLp 0| := by
  rw [gradMag_apply, horizBoundaryOp2_ofLp_zero, vertDiffOp2_ofLp_zero]
  simp [Real.sqrt_sq_eq_abs, abs_mul]

private lemma gradMag_horizVert_one (x : ImageVec 2) :
    (gradMag horizBoundaryOp2 vertDiffOp2 x).ofLp 1 = |x.ofLp 1 - x.ofLp 0| := by
  rw [gradMag_apply, horizBoundaryOp2_ofLp_one, vertDiffOp2_ofLp_one]
  simp [Real.sqrt_sq_eq_abs]

/-- Joint intended-domain non-vacuity check on a genuine undersampled tomographic model
($m = 1 < n = 2$, `fanRayOp`, `horizBoundaryOp2`, `vertDiffOp2`, $\mathbf{x}^{GT} = (1, 3) \in S
\subseteq \mathcal{X}$ with $|\mathbf{D}\mathbf{x}^{GT}| = (2, 2) > 0$, $\lambda = 1$,
$p = 1/2 \in (0, 1)$, $\eta = 1$, $\delta = \epsilon = 1/2$, nonzero noise $\mathbf{e} = (1/4)$,
and $\tau = \sigma = 1/10$ with $\tau\sigma\|\mathbf{M}\|^2 < 1$): simultaneously inhabits
`minSet_eq_singleton_of_dual_cert`, `weightedObjective_minSet_eq_singleton_of_pos`,
`abs_weightedObjective_GT_sub_Psi_le_on`,
`tendsto_minimizer_noiseless_of_accuracyOn_tendsto_zero`,
`tendsto_minimizerPsi_of_reconstructor_tendsto` (at nonzero noise), and
`tendsto_cpAlgoIter_spaceVariant`. -/
theorem nonvacuity_undersampled_pipeline :
    let K := fanRayOp
    let Dh := horizBoundaryOp2
    let Dv := vertDiffOp2
    let xGT : ImageVec 2 := WithLp.toLp 2 ![1, 3]
    let y : SinoVec 1 := WithLp.toLp 2 ![6]
    let eNoisy : SinoVec 1 := WithLp.toLp 2 ![1 / 4]
    let yNoisy : SinoVec 1 := K xGT + eNoisy
    let lam : ℝ := 1
    let p : ℝ := 1 / 2
    let eta : ℝ := 1
    let wGT : ImageVec 2 := spaceVariantWeights Dh Dv p eta xGT
    let xIso : ImageVec 2 := WithLp.toLp 2 ![11 / 8, 11 / 8]
    let aW : ℝ := (6 - wGT.ofLp 0 / 2) / 4
    let xW : ImageVec 2 := WithLp.toLp 2 ![aW, aW]
    let aWNoisy : ℝ := (25 / 4 - wGT.ofLp 0 / 2) / 4
    let xWNoisy : ImageVec 2 := WithLp.toLp 2 ![aWNoisy, aWNoisy]
    let S : Set (ImageVec 2) :=
      {x : ImageVec 2 | ∃ t ∈ Set.Icc (0 : ℝ) 2, x = WithLp.toLp 2 ![t, 3 * t]}
    let PsiAcc : ℕ → SinoVec 1 → ImageVec 2 := fun k y' ↦
      WithLp.toLp 2 ![y'.ofLp 0 / 6 + ((k : ℝ) + 1)⁻¹, y'.ofLp 0 / 2]
    let Psi : ℕ → SinoVec 1 → ImageVec 2 := fun k _ ↦
      WithLp.toLp 2 ![1 + ((k : ℝ) + 1)⁻¹, 3]
    Module.finrank ℝ (SinoVec 1) < Module.finrank ℝ (ImageVec 2) ∧
      K ≠ 0 ∧ Dh ≠ 0 ∧ Dv ≠ 0 ∧ S ⊆ nonnegOrthant 2 ∧
      0 ∈ S ∧ xGT ∈ S ∧ 0 ≠ xGT ∧
      K xGT = y ∧ 0 < ‖eNoisy‖ ∧ ‖eNoisy‖ ≤ 1 / 2 ∧
      (∀ i : Fin 2, (gradMag Dh Dv xGT).ofLp i = 2) ∧
      (∀ i : Fin 2, wGT.ofLp i < 1) ∧
      minSet (variationalObj K (totalVariation Dh Dv) lam y) = {xIso} ∧
      minSet (weightedObjective K Dh Dv lam wGT y) = {xW} ∧
      minSet (weightedObjective K Dh Dv lam wGT yNoisy) = {xWNoisy} ∧
      (∀ k, IsFinAccurateOn S K (PsiAcc k) 1 ∧ IsFinStableOn S K (PsiAcc k) 1 (1 / 2) ∧
        (accuracyErrOn S K (PsiAcc k) 1).toReal = ((k : ℝ) + 1)⁻¹) ∧
      (∀ x : ImageVec 2,
        |weightedObjective K Dh Dv lam wGT yNoisy x -
            weightedObjective K Dh Dv lam
              (spaceVariantWeights Dh Dv p eta (PsiAcc 0 yNoisy)) yNoisy x| ≤
          lam * ((1 - p) / eta) * grad2DOpNormL1 Dh Dv *
            ((accuracyErrOn S K (PsiAcc 0) 1).toReal +
              (stabilityConstOn S K (PsiAcc 0) 1 (1 / 2)).toReal * vecL1Norm eNoisy) *
            totalVariation Dh Dv x) ∧
      (∀ (xk : ℕ → ImageVec 2),
        (∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam
          (spaceVariantWeights Dh Dv p eta (PsiAcc k y)) y)) →
        Tendsto (fun k ↦ vecL1Norm (xW - xk k)) atTop (𝓝 0)) ∧
      (∀ (xk : ℕ → ImageVec 2),
        (∀ k, xk k ∈ minSet (weightedObjective K Dh Dv lam
          (spaceVariantWeights Dh Dv p eta (Psi k yNoisy)) yNoisy)) →
        Tendsto (fun k ↦ vecL1Norm (xk k - xWNoisy)) atTop (𝓝 0)) ∧
      ((1 / 10 : ℝ) * (1 / 10 : ℝ) * ‖stackedGradOp K Dh Dv‖ ^ 2 < 1) ∧
      (∃ zStar : DualVec 1 2,
        primalDualGap K Dh Dv lam wGT y xW zStar = 0 ∧
          Tendsto (cpAlgoIter K Dh Dv lam wGT y (1 / 10) (1 / 10) 0 0 0) atTop
            (𝓝 (xW, xW, zStar))) := by
  dsimp only
  let xGT : ImageVec 2 := WithLp.toLp 2 ![1, 3]
  let y : SinoVec 1 := WithLp.toLp 2 ![6]
  let eNoisy : SinoVec 1 := WithLp.toLp 2 ![1 / 4]
  let yNoisy : SinoVec 1 := fanRayOp xGT + eNoisy
  let wGT : ImageVec 2 := spaceVariantWeights horizBoundaryOp2 vertDiffOp2 (1 / 2) 1 xGT
  let xIso : ImageVec 2 := WithLp.toLp 2 ![11 / 8, 11 / 8]
  let aW : ℝ := (6 - wGT.ofLp 0 / 2) / 4
  let xW : ImageVec 2 := WithLp.toLp 2 ![aW, aW]
  let aWNoisy : ℝ := (25 / 4 - wGT.ofLp 0 / 2) / 4
  let xWNoisy : ImageVec 2 := WithLp.toLp 2 ![aWNoisy, aWNoisy]
  let S : Set (ImageVec 2) :=
    {x : ImageVec 2 | ∃ t ∈ Set.Icc (0 : ℝ) 2, x = WithLp.toLp 2 ![t, 3 * t]}
  let PsiAcc : ℕ → SinoVec 1 → ImageVec 2 := fun k y' ↦
    WithLp.toLp 2 ![y'.ofLp 0 / 6 + ((k : ℝ) + 1)⁻¹, y'.ofLp 0 / 2]
  let Psi : ℕ → SinoVec 1 → ImageVec 2 := fun k _ ↦
    WithLp.toLp 2 ![1 + ((k : ℝ) + 1)⁻¹, 3]
  have hfin : Module.finrank ℝ (SinoVec 1) < Module.finrank ℝ (ImageVec 2) := by simp
  have hDhne : (horizBoundaryOp2 : ImageVec 2 →L[ℝ] ImageVec 2) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun T : ImageVec 2 →L[ℝ] ImageVec 2 ↦
      (T (WithLp.toLp 2 ![1, 0])).ofLp 0) h0
    simp [horizBoundaryOp2_ofLp_zero] at h
  have hDvne : (vertDiffOp2 : ImageVec 2 →L[ℝ] ImageVec 2) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun T : ImageVec 2 →L[ℝ] ImageVec 2 ↦
      (T (WithLp.toLp 2 ![0, 1])).ofLp 1) h0
    simp [vertDiffOp2_ofLp_one] at h
  have hS_sub : S ⊆ nonnegOrthant 2 := by
    rintro x ⟨t, ⟨ht0, _⟩, rfl⟩ i; fin_cases i <;> dsimp <;> linarith
  have h0_S : (0 : ImageVec 2) ∈ S :=
    ⟨0, ⟨le_rfl, by norm_num⟩, by apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp⟩
  have hxGT_S : xGT ∈ S :=
    ⟨1, ⟨zero_le_one, by norm_num⟩,
      by apply WithLp.ofLp_injective; ext i; fin_cases i <;> dsimp [xGT]; norm_num⟩
  have h0_ne_xGT : (0 : ImageVec 2) ≠ xGT := fun h0 ↦ by
    have h := congrArg (fun u : ImageVec 2 ↦ u.ofLp 0) h0; simp [xGT] at h
  have hKxGT : fanRayOp xGT = y := by
    apply WithLp.ofLp_injective; ext i; fin_cases i; simp [fanRayOp_ofLp, xGT, y]; norm_num
  have hyNoisy0 : yNoisy.ofLp 0 = 25 / 4 := by
    change (fanRayOp xGT + eNoisy).ofLp 0 = 25 / 4; rw [hKxGT]; dsimp [y, eNoisy]; norm_num
  have heNoisy_norm : ‖eNoisy‖ = 1 / 4 := by rw [EuclideanSpace.norm_eq]; simp [eNoisy]
  have heNoisy_l1 : vecL1Norm eNoisy ≤ 1 / 2 := by
    rw [vecL1Norm_def]; simp [eNoisy]; norm_num
  have hxGT_gm : ∀ i : Fin 2, (gradMag horizBoundaryOp2 vertDiffOp2 xGT).ofLp i = 2 := by
    intro i; fin_cases i
    · change (gradMag horizBoundaryOp2 vertDiffOp2 xGT).ofLp 0 = 2
      rw [gradMag_horizVert_zero]; dsimp [xGT]; norm_num
    · change (gradMag horizBoundaryOp2 vertDiffOp2 xGT).ofLp 1 = 2
      rw [gradMag_horizVert_one]; dsimp [xGT]; norm_num
  have hwGT_pos : ∀ i : Fin 2, 0 < wGT.ofLp i :=
    spaceVariantWeights_pos horizBoundaryOp2 vertDiffOp2 (1 / 2) one_pos xGT
  have hwGT_le1 : ∀ i : Fin 2, wGT.ofLp i ≤ 1 :=
    spaceVariantWeights_le_one horizBoundaryOp2 vertDiffOp2 (by norm_num) one_pos xGT
  have hwGT_lt1 : ∀ i : Fin 2, wGT.ofLp i < 1 := fun i ↦
    lt_of_le_of_ne (hwGT_le1 i) fun heq ↦ by
      have hgm0 := (spaceVariantWeights_eq_one_iff horizBoundaryOp2 vertDiffOp2
        (by norm_num) one_pos xGT i).mp heq
      linarith [hxGT_gm i]
  have hwGT_eq : wGT.ofLp 1 = wGT.ofLp 0 := by simp only [wGT, spaceVariantWeights_apply, hxGT_gm]
  have hwtv_formula : ∀ z : ImageVec 2, weightedTV horizBoundaryOp2 vertDiffOp2 wGT z =
      wGT.ofLp 0 * (2 * |z.ofLp 0| + |z.ofLp 1 - z.ofLp 0|) := fun z ↦ by
    rw [weightedTV_def, Fin.sum_univ_two, gradMag_horizVert_zero, gradMag_horizVert_one, hwGT_eq]
    ring
  have htv_formula : ∀ z : ImageVec 2, totalVariation horizBoundaryOp2 vertDiffOp2 z =
      2 * |z.ofLp 0| + |z.ofLp 1 - z.ofLp 0| := fun z ↦ by
    rw [totalVariation_eq_sum, Fin.sum_univ_two, gradMag_horizVert_zero, gradMag_horizVert_one]
  -- Exact global minimizer lemma for `1/2 (3 x₀ + x₁ - y₀)^2 + c (2 |x₀| + |x₁ - x₀|)`
  have hmin_fan : ∀ (y' : SinoVec 1) {c : ℝ} (hc0 : 0 ≤ c) (hcy : c < 2 * y'.ofLp 0),
      let a : ℝ := (y'.ofLp 0 - c / 2) / 4
      let u : ImageVec 2 := WithLp.toLp 2 ![a, a]
      u ∈ minSet (fun x : ImageVec 2 ↦
        fidelity fanRayOp y' x + c * (2 * |x.ofLp 0| + |x.ofLp 1 - x.ofLp 0|)) := by
    intro y' c hc0 hcy a u
    have ha_pos : 0 < a := by dsimp [a]; linarith
    refine ⟨fun i ↦ by fin_cases i <;> dsimp [u] <;> exact ha_pos.le, fun x hx ↦ ?_⟩
    change fidelity fanRayOp y' u + c * (2 * |u.ofLp 0| + |u.ofLp 1 - u.ofLp 0|) ≤
      fidelity fanRayOp y' x + c * (2 * |x.ofLp 0| + |x.ofLp 1 - x.ofLp 0|)
    have hu_val : fidelity fanRayOp y' u + c * (2 * |u.ofLp 0| + |u.ofLp 1 - u.ofLp 0|) =
        c * y'.ofLp 0 / 2 - c ^ 2 / 8 := by
      rw [fidelity_def, EuclideanSpace.norm_sq_eq]
      simp [fanRayOp_ofLp, u, abs_of_pos ha_pos]; dsimp [a]; ring
    have hx_fid : fidelity fanRayOp y' x =
        (1 / 2 : ℝ) * (3 * x.ofLp 0 + x.ofLp 1 - y'.ofLp 0) ^ 2 := by
      rw [fidelity_def, EuclideanSpace.norm_sq_eq]; simp [fanRayOp_ofLp]
    rw [hu_val, hx_fid]
    have hx0_nn : 0 ≤ x.ofLp 0 := hx 0
    have htv_lb : (3 * x.ofLp 0 + x.ofLp 1) / 2 ≤ 2 * |x.ofLp 0| + |x.ofLp 1 - x.ofLp 0| := by
      rw [abs_of_nonneg hx0_nn]; linarith [le_abs_self (x.ofLp 1 - x.ofLp 0),
        abs_nonneg (x.ofLp 1 - x.ofLp 0)]
    have hmul := mul_le_mul_of_nonneg_left htv_lb hc0
    nlinarith [sq_nonneg (3 * x.ofLp 0 + x.ofLp 1 - (y'.ofLp 0 - c / 2))]
  -- Dual witness & flat-subspace helper for any `(a, a)` with `a > 0`
  have hflat_ker : ∀ {a : ℝ} (_ha : 0 < a),
      LinearMap.ker fanRayOp.toLinearMap ⊓
        flatSubspace horizBoundaryOp2 vertDiffOp2 (WithLp.toLp 2 ![a, a]) = ⊥ := by
    intro a _ha; rw [Submodule.eq_bot_iff]; intro v ⟨hvK, hvS⟩
    have hvK0 : 3 * v.ofLp 0 + v.ofLp 1 = 0 := by
      have h0 := congrArg (fun s : SinoVec 1 ↦ s.ofLp 0) (show fanRayOp v = 0 from hvK)
      simpa [fanRayOp_ofLp] using h0
    have ha_flat1 : (gradMag horizBoundaryOp2 vertDiffOp2 (WithLp.toLp 2 ![a, a])).ofLp 1 = 0 := by
      rw [gradMag_horizVert_one]; simp
    have hv_flat1 := (mem_flatSubspace_iff' horizBoundaryOp2 vertDiffOp2 _ v).mp hvS 1 ha_flat1
    rw [gradMag_horizVert_one, abs_eq_zero] at hv_flat1
    apply WithLp.ofLp_injective; ext i; fin_cases i <;> dsimp <;> linarith
  have hdHat_vals : ∀ {a : ℝ} (ha : 0 < a),
      let u : ImageVec 2 := WithLp.toLp 2 ![a, a]
      (dHat horizBoundaryOp2 vertDiffOp2 u).ofLp (Fin.castAdd 2 (0 : Fin 2)) = 1 ∧
        (dHat horizBoundaryOp2 vertDiffOp2 u).ofLp (Fin.natAdd 2 (1 : Fin 2)) = 1 / 2 := by
    intro a ha u
    have hgm0 : (gradMag horizBoundaryOp2 vertDiffOp2 u).ofLp 0 = 2 * a := by
      rw [gradMag_horizVert_zero]; dsimp [u]; rw [abs_of_pos ha]
    have hgm1 : (gradMag horizBoundaryOp2 vertDiffOp2 u).ofLp 1 = 0 := by
      rw [gradMag_horizVert_one]; simp [u]
    refine ⟨?_, by rw [dHat_natAdd, hgm1]; simp⟩
    have h2a_ne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha.ne'
    rw [dHat_castAdd, hgm0, ite_eq_left_iff.mpr fun h ↦ absurd h2a_ne h,
      horizBoundaryOp2_ofLp_zero]
    exact div_self h2a_ne
  have hcert_wGT : ∀ {a : ℝ} (ha : 0 < a),
      ∃ z : SinoVec 1,
        (weightedGrad horizBoundaryOp2 vertDiffOp2 wGT).adjoint
          (dHat horizBoundaryOp2 vertDiffOp2 (WithLp.toLp 2 ![a, a])) = fanRayOp.adjoint z := by
    intro a ha; have hd := hdHat_vals ha
    refine ⟨WithLp.toLp 2 ![wGT.ofLp 0 / 2], ext_inner_right ℝ fun v ↦ ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
      weightedGrad_castAdd, weightedGrad_natAdd,
      horizBoundaryOp2_ofLp_zero, horizBoundaryOp2_ofLp_one, vertDiffOp2_ofLp_zero,
      vertDiffOp2_ofLp_one, mul_zero, zero_mul, add_zero, zero_add, fanRayOp_ofLp,
      Matrix.cons_val_zero, hwGT_eq]
    rw [hd.1, hd.2]; ring
  -- 1. Uniqueness of isotropic TV minimizer via `minSet_eq_singleton_of_dual_cert`
  have hxIso_uniq : minSet (variationalObj fanRayOp
      (totalVariation horizBoundaryOp2 vertDiffOp2) 1 y) = {xIso} := by
    have hm := hmin_fan y (c := 1) zero_le_one (by dsimp [y]; norm_num)
    have hxIso_min : xIso ∈ minSet (variationalObj fanRayOp
        (totalVariation horizBoundaryOp2 vertDiffOp2) 1 y) := by
      have heq_u : (WithLp.toLp 2 ![(y.ofLp 0 - (1 : ℝ) / 2) / 4,
          (y.ofLp 0 - (1 : ℝ) / 2) / 4] : ImageVec 2) = xIso := by
        apply WithLp.ofLp_injective; ext i; fin_cases i <;> dsimp [xIso, y] <;> norm_num
      refine ⟨heq_u ▸ hm.1, fun x hx ↦ ?_⟩
      have h := hm.2 hx; rw [heq_u] at h
      change fidelity fanRayOp y xIso + 1 * totalVariation horizBoundaryOp2 vertDiffOp2 xIso ≤
        fidelity fanRayOp y x + 1 * totalVariation horizBoundaryOp2 vertDiffOp2 x
      rwa [htv_formula xIso, htv_formula x]
    have hd := hdHat_vals (a := 11 / 8) (by norm_num)
    have hcert : ∃ z : SinoVec 1,
        (grad2D horizBoundaryOp2 vertDiffOp2).adjoint
          (dHat horizBoundaryOp2 vertDiffOp2 xIso) = fanRayOp.adjoint z := by
      refine ⟨WithLp.toLp 2 ![1 / 2], ext_inner_right ℝ fun v ↦ ?_⟩
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        grad2D_castAdd, grad2D_natAdd, horizBoundaryOp2_ofLp_zero, horizBoundaryOp2_ofLp_one,
        vertDiffOp2_ofLp_zero, vertDiffOp2_ofLp_one, zero_mul, add_zero, zero_add,
        fanRayOp_ofLp, Matrix.cons_val_zero]
      rw [hd.1, hd.2]; ring
    exact minSet_eq_singleton_of_dual_cert fanRayOp horizBoundaryOp2 vertDiffOp2 one_pos y
      hxIso_min hcert (hflat_ker (by norm_num))
  -- 2. Uniqueness of noiseless and noisy space-variant weighted TV minimizers
  have haW_pos : 0 < aW := by dsimp [aW]; linarith [hwGT_le1 0]
  have hxW_uniq :
      minSet (weightedObjective fanRayOp horizBoundaryOp2 vertDiffOp2 1 wGT y) = {xW} := by
    have hm := hmin_fan y (c := wGT.ofLp 0) (hwGT_pos 0).le (by dsimp [y]; linarith [hwGT_le1 0])
    have hxW_min :
        xW ∈ minSet (weightedObjective fanRayOp horizBoundaryOp2 vertDiffOp2 1 wGT y) := by
      refine ⟨hm.1, fun x hx ↦ ?_⟩
      have h := hm.2 hx
      change fidelity fanRayOp y xW + 1 * weightedTV horizBoundaryOp2 vertDiffOp2 wGT xW ≤
        fidelity fanRayOp y x + 1 * weightedTV horizBoundaryOp2 vertDiffOp2 wGT x
      rwa [one_mul, one_mul, hwtv_formula xW, hwtv_formula x]
    exact weightedObjective_minSet_eq_singleton_of_pos fanRayOp horizBoundaryOp2 vertDiffOp2
      one_pos hwGT_pos y hxW_min (hcert_wGT haW_pos) (hflat_ker haW_pos)
  have haWNoisy_pos : 0 < aWNoisy := by dsimp [aWNoisy]; linarith [hwGT_le1 0]
  have hxWNoisy_uniq :
      minSet (weightedObjective fanRayOp horizBoundaryOp2 vertDiffOp2 1 wGT yNoisy) =
        {xWNoisy} := by
    have hm := hmin_fan yNoisy (c := wGT.ofLp 0) (hwGT_pos 0).le
      (by rw [hyNoisy0]; linarith [hwGT_le1 0])
    have heq_u : (WithLp.toLp 2 ![(yNoisy.ofLp 0 - wGT.ofLp 0 / 2) / 4,
        (yNoisy.ofLp 0 - wGT.ofLp 0 / 2) / 4] : ImageVec 2) = xWNoisy := by
      apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [xWNoisy, aWNoisy, hyNoisy0]
    have hxWN_min : xWNoisy ∈
        minSet (weightedObjective fanRayOp horizBoundaryOp2 vertDiffOp2 1 wGT yNoisy) := by
      refine ⟨heq_u ▸ hm.1, fun x hx ↦ ?_⟩
      have h := hm.2 hx; rw [heq_u] at h
      change fidelity fanRayOp yNoisy xWNoisy +
          1 * weightedTV horizBoundaryOp2 vertDiffOp2 wGT xWNoisy ≤
        fidelity fanRayOp yNoisy x + 1 * weightedTV horizBoundaryOp2 vertDiffOp2 wGT x
      rwa [one_mul, one_mul, hwtv_formula xWNoisy, hwtv_formula x]
    exact weightedObjective_minSet_eq_singleton_of_pos fanRayOp horizBoundaryOp2 vertDiffOp2
      one_pos hwGT_pos yNoisy hxWN_min (hcert_wGT haWNoisy_pos) (hflat_ker haWNoisy_pos)
  -- 3. Subset-relative accuracy/stability constants + Prop. 13 + Prop. 14 on `S`
  have hPsiAcc_stats : ∀ k : ℕ, IsFinAccurateOn S fanRayOp (PsiAcc k) 1 ∧
      IsFinStableOn S fanRayOp (PsiAcc k) 1 (1 / 2) ∧
      (accuracyErrOn S fanRayOp (PsiAcc k) 1).toReal = ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have herr_S : ∀ x ∈ S, vecLpNorm 1 (PsiAcc k (fanRayOp x) - x) = ((k : ℝ) + 1)⁻¹ := by
      rintro x ⟨t, _, rfl⟩
      rw [vecLpNorm_one, vecL1Norm_def, Fin.sum_univ_two]
      have hK_t : (fanRayOp (WithLp.toLp 2 ![t, 3 * t])).ofLp 0 = 6 * t := by
        rw [fanRayOp_ofLp]; simp; ring
      simp only [WithLp.ofLp_sub, Pi.sub_apply, PsiAcc, hK_t, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h0 : 6 * t / 6 + ((k : ℝ) + 1)⁻¹ - t = ((k : ℝ) + 1)⁻¹ := by ring
      have h1 : 6 * t / 2 - 3 * t = 0 := by ring
      rw [h0, h1, abs_zero, add_zero, abs_of_pos hk_pos]
    have hacc_eq : accuracyErrOn S fanRayOp (PsiAcc k) 1 = ((((k : ℝ) + 1)⁻¹ : ℝ) : EReal) :=
      le_antisymm ((accuracyErrOn_le_iff S fanRayOp (PsiAcc k) 1 (((k : ℝ) + 1)⁻¹)).mpr
        fun x hx ↦ (herr_S x hx).le)
        (by simpa only [herr_S xGT hxGT_S] using le_accuracyErrOn fanRayOp (PsiAcc k) 1 hxGT_S)
    have hacc_fin : IsFinAccurateOn S fanRayOp (PsiAcc k) 1 := by
      rw [isFinAccurateOn_iff, hacc_eq]; exact EReal.coe_lt_top _
    have hacc_toReal : (accuracyErrOn S fanRayOp (PsiAcc k) 1).toReal = ((k : ℝ) + 1)⁻¹ := by
      rw [hacc_eq, EReal.toReal_coe]
    have hstab_le :
        stabilityConstOn S fanRayOp (PsiAcc k) 1 (1 / 2) ≤ ((2 / 3 : ℝ) : EReal) := by
      rw [stabilityConstOn_def]
      refine iSup₂_le ?_; rintro x ⟨t, _, rfl⟩; refine iSup₂_le ?_; rintro e ⟨he_ne, _⟩
      rw [EReal.coe_le_coe_iff, hacc_toReal]
      have he_pos : 0 < vecLpNorm 1 e := lt_of_le_of_ne (vecLpNorm_nonneg 1 e)
        fun h0 ↦ he_ne ((vecLpNorm_eq_zero_iff one_pos e).mp h0.symm)
      have he_l1 : vecLpNorm 1 e = |e.ofLp 0| := by rw [vecLpNorm_one, vecL1Norm_def]; simp
      have hnum : vecLpNorm 1 (PsiAcc k (fanRayOp (WithLp.toLp 2 ![t, 3 * t]) + e) -
            WithLp.toLp 2 ![t, 3 * t]) ≤
          (2 / 3 : ℝ) * |e.ofLp 0| + ((k : ℝ) + 1)⁻¹ := by
        rw [vecLpNorm_one, vecL1Norm_def, Fin.sum_univ_two]
        have hK_te : (fanRayOp (WithLp.toLp 2 ![t, 3 * t]) + e).ofLp 0 = 6 * t + e.ofLp 0 := by
          change (fanRayOp (WithLp.toLp 2 ![t, 3 * t])).ofLp 0 + e.ofLp 0 = 6 * t + e.ofLp 0
          rw [fanRayOp_ofLp]; simp; ring
        simp only [WithLp.ofLp_sub, Pi.sub_apply, PsiAcc, hK_te, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hc0 : (6 * t + e.ofLp 0) / 6 + ((k : ℝ) + 1)⁻¹ - t =
            e.ofLp 0 / 6 + ((k : ℝ) + 1)⁻¹ := by ring
        have hc1 : (6 * t + e.ofLp 0) / 2 - 3 * t = e.ofLp 0 / 2 := by ring
        rw [hc0, hc1]
        have habs0 :
            |e.ofLp 0 / 6 + ((k : ℝ) + 1)⁻¹| ≤ |e.ofLp 0| / 6 + ((k : ℝ) + 1)⁻¹ :=
          (abs_add_le _ _).trans_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos hk_pos])
        have habs1 : |e.ofLp 0 / 2| = |e.ofLp 0| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      rw [div_le_iff₀ he_pos, he_l1]; linarith
    exact ⟨hacc_fin, isFinStableOn_iff.mpr (lt_of_le_of_lt hstab_le (EReal.coe_lt_top _)),
      hacc_toReal⟩
  have hp_lt1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hProp13 : ∀ x : ImageVec 2,
      |weightedObjective fanRayOp horizBoundaryOp2 vertDiffOp2 1 wGT yNoisy x -
          weightedObjective fanRayOp horizBoundaryOp2 vertDiffOp2 1
            (spaceVariantWeights horizBoundaryOp2 vertDiffOp2 (1 / 2) 1
              (PsiAcc 0 yNoisy)) yNoisy x| ≤
        1 * ((1 - (1 / 2 : ℝ)) / 1) * grad2DOpNormL1 horizBoundaryOp2 vertDiffOp2 *
          ((accuracyErrOn S fanRayOp (PsiAcc 0) 1).toReal +
            (stabilityConstOn S fanRayOp (PsiAcc 0) 1 (1 / 2)).toReal * vecL1Norm eNoisy) *
          totalVariation horizBoundaryOp2 vertDiffOp2 x :=
    abs_weightedObjective_GT_sub_Psi_le_on fanRayOp horizBoundaryOp2 vertDiffOp2 (PsiAcc 0)
      zero_le_one hp_lt1 one_pos hxGT_S heNoisy_l1 (hPsiAcc_stats 0).1 (hPsiAcc_stats 0).2.1
  have hProp14 : ∀ (xk : ℕ → ImageVec 2),
      (∀ k, xk k ∈ minSet (weightedObjective fanRayOp horizBoundaryOp2 vertDiffOp2 1
        (spaceVariantWeights horizBoundaryOp2 vertDiffOp2 (1 / 2) 1 (PsiAcc k y)) y)) →
      Tendsto (fun k ↦ vecL1Norm (xW - xk k)) atTop (𝓝 0) := by
    intro xk hxk
    have heta_lim : Tendsto (fun k ↦ (accuracyErrOn S fanRayOp (PsiAcc k) 1).toReal)
        atTop (𝓝 0) := by
      simp_rw [(hPsiAcc_stats _).2.2]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_minimizer_noiseless_of_accuracyOn_tendsto_zero fanRayOp horizBoundaryOp2
      vertDiffOp2 zero_le_one hp_lt1 one_pos hxGT_S PsiAcc (fun k ↦ (hPsiAcc_stats k).1)
      heta_lim xk (by simpa only [hKxGT] using hxk) xW (by simpa only [hKxGT] using hxW_uniq)
  -- 4. Noisy convergence (`eNoisy ≠ 0`) via `tendsto_minimizerPsi_of_reconstructor_tendsto`
  have hPsi_noisy_conv : ∀ (xk : ℕ → ImageVec 2),
      (∀ k, xk k ∈ minSet (weightedObjective fanRayOp horizBoundaryOp2 vertDiffOp2 1
        (spaceVariantWeights horizBoundaryOp2 vertDiffOp2 (1 / 2) 1 (Psi k yNoisy)) yNoisy)) →
      Tendsto (fun k ↦ vecL1Norm (xk k - xWNoisy)) atTop (𝓝 0) := by
    intro xk hxk
    have hpsi_lim : ∀ e' : SinoVec 1, ‖e'‖ ≤ (1 / 2 : ℝ) →
        Tendsto (fun k ↦ vecL1Norm (Psi k (fanRayOp xGT + e') - xGT)) atTop (𝓝 0) := by
      intro e' _
      have heq_l1 : (fun k : ℕ ↦ vecL1Norm (Psi k (fanRayOp xGT + e') - xGT)) =
          fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ := by
        ext k; rw [vecL1Norm_def, Fin.sum_univ_two]
        have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        simp [Psi, xGT, abs_of_pos hk_pos]
      rw [heq_l1]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have he_le : ‖eNoisy‖ ≤ (1 / 2 : ℝ) := by rw [heNoisy_norm]; norm_num
    exact tendsto_minimizerPsi_of_reconstructor_tendsto fanRayOp horizBoundaryOp2 vertDiffOp2
      zero_le_one hp_lt1 one_pos xGT (1 / 2) Psi hpsi_lim he_le xk hxk xWNoisy hxWNoisy_uniq
  -- 5. Step-size bound and Chambolle-Pock convergence via `tendsto_cpAlgoIter_spaceVariant`
  have hnorm_M : ‖stackedGradOp fanRayOp horizBoundaryOp2 vertDiffOp2‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq :
        ‖stackedGradOp fanRayOp horizBoundaryOp2 vertDiffOp2 v‖ ^ 2 ≤ (4 * ‖v‖) ^ 2 := by
      rw [stackedGradOp_apply, WithLp.prod_norm_sq_eq_of_L2]
      change ‖fanRayOp v‖ ^ 2 +
        ‖grad2D horizBoundaryOp2 vertDiffOp2 v‖ ^ 2 ≤ (4 * ‖v‖) ^ 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_pow,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, fanRayOp_ofLp,
        grad2D_castAdd, grad2D_natAdd, horizBoundaryOp2_ofLp_zero, horizBoundaryOp2_ofLp_one,
        vertDiffOp2_ofLp_zero, vertDiffOp2_ofLp_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, zero_add]
      nlinarith [sq_nonneg (v.ofLp 0 - v.ofLp 1)]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num)
      (norm_nonneg v)))
  have hstep : (1 / 10 : ℝ) * (1 / 10 : ℝ) *
      ‖stackedGradOp fanRayOp horizBoundaryOp2 vertDiffOp2‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (stackedGradOp fanRayOp horizBoundaryOp2 vertDiffOp2), hnorm_M]
  have hker_bot : LinearMap.ker fanRayOp.toLinearMap ⊓
      LinearMap.ker (grad2D horizBoundaryOp2 vertDiffOp2).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v ⟨_, hvD⟩
    have hv0 : 2 * v.ofLp 0 = 0 := by
      have h0 := congrArg (fun u : DualGradVec 2 ↦ u.ofLp (Fin.castAdd 2 (0 : Fin 2)))
        (show grad2D horizBoundaryOp2 vertDiffOp2 v = 0 from hvD)
      rwa [grad2D_castAdd, horizBoundaryOp2_ofLp_zero] at h0
    have hv1 : v.ofLp 1 - v.ofLp 0 = 0 := by
      have h1 := congrArg (fun u : DualGradVec 2 ↦ u.ofLp (Fin.natAdd 2 (1 : Fin 2)))
        (show grad2D horizBoundaryOp2 vertDiffOp2 v = 0 from hvD)
      rwa [grad2D_natAdd, vertDiffOp2_ofLp_one] at h1
    apply WithLp.ofLp_injective; ext i; fin_cases i <;> dsimp <;> linarith
  have hcp : ∃ zStar : DualVec 1 2,
      primalDualGap fanRayOp horizBoundaryOp2 vertDiffOp2 1 wGT y xW zStar = 0 ∧
        Tendsto (cpAlgoIter fanRayOp horizBoundaryOp2 vertDiffOp2 1 wGT y (1 / 10) (1 / 10) 0 0 0)
          atTop (𝓝 (xW, xW, zStar)) := by
    obtain ⟨xStar, zStar, hxStar_min, hpdg, _, hlim⟩ :=
      tendsto_cpAlgoIter_spaceVariant fanRayOp horizBoundaryOp2 vertDiffOp2 one_pos (1 / 2)
        one_pos (fun _ ↦ xGT) y hker_bot (by norm_num) (by norm_num) hstep 0 0 0
    have hxStar_eq : xStar = xW := Set.mem_singleton_iff.mp (hxW_uniq ▸ hxStar_min)
    subst hxStar_eq; exact ⟨zStar, hpdg, hlim⟩
  exact ⟨hfin, fanRayOp_ne_zero, hDhne, hDvne, hS_sub, h0_S, hxGT_S, h0_ne_xGT, hKxGT,
    by rw [heNoisy_norm]; norm_num, by rw [heNoisy_norm]; norm_num, hxGT_gm, hwGT_lt1,
    hxIso_uniq, hxW_uniq, hxWNoisy_uniq, hPsiAcc_stats, hProp13, hProp14, hPsi_noisy_conv,
    hstep, hcp⟩

end Papers.arxiv_2404_16900


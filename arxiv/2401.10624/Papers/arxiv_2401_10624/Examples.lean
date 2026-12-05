module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Francois Glineur, Ion
   Necoara, "Proximal gradient methods with inexact oracle of degree q for composite
   optimization", arXiv:2401.10624, https://arxiv.org/abs/2401.10624. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, François Glineur, and Ion Necoara,
"Proximal gradient methods with inexact oracle of degree q for composite optimization",
arXiv:2401.10624 (arXiv:2401.10624v1), https://arxiv.org/abs/2401.10624 (Optimization Letters,
2024). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_10624/README.md.
-/

public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import Papers.arxiv_2401_10624.Defs

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Strong

/-!
# Examples of Inexact First-Order Oracles of Degree `q`

Concrete constructions of nonconvex (`Papers.arxiv_2401_10624.IsInexactOracleOfDegree`) and
convex (`Papers.arxiv_2401_10624.IsConvexInexactOracleOfDegree`) inexact first-order
`(δ, L)`-oracles of degree `q ∈ [0, 2)` on real inner product spaces, covering approximate and
mini-batch gradients with bounded-domain degree reduction, shifted-point gradients, parametric
Danskin max-type objectives, and weakly smooth (Hölder) objectives via both Fréchet gradients and
limiting subdifferentials.

## Main declarations

* `Papers.arxiv_2401_10624.isInexactOracleOfDegree_of_approx_grad`,
  `Papers.arxiv_2401_10624.miniBatchGrad`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_sum_miniBatchGrad`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_mean_miniBatchGrad`,
  `Papers.arxiv_2401_10624.IsInexactOracleOfDegree.of_degree_one_on_norm_le`.
* `Papers.arxiv_2401_10624.isInexactOracleOfDegree_of_shifted_grad`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_zero_of_shifted_grad`.
* `Papers.arxiv_2401_10624.danskinMaxObj`, `Papers.arxiv_2401_10624.danskinArgmax`,
  `Papers.arxiv_2401_10624.existsUnique_isMaxOn_danskinMaxObj`,
  `Papers.arxiv_2401_10624.convexOn_danskinMaxObj`,
  `Papers.arxiv_2401_10624.hasFDerivAt_danskinMaxObj`,
  `Papers.arxiv_2401_10624.norm_map_danskinArgmax_sub_le`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_danskinMaxObj`.
* `Papers.arxiv_2401_10624.holderOracleLip`, `Papers.arxiv_2401_10624.paperHolderOracleLip`,
  `Papers.arxiv_2401_10624.holder_rpow_le_quad_add_rpow`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_of_hasHolderGradOn`,
  `Papers.arxiv_2401_10624.isConvexInexactOracleOfDegree_of_hasHolderGradOn`,
  `Papers.arxiv_2401_10624.sub_sub_inner_le_of_holder_innerLimitingSubdiff`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_of_holder_innerLimitingSubdiff`,
  `Papers.arxiv_2401_10624.isConvexInexactOracleOfDegree_of_holder_innerLimitingSubdiff`,
  `Papers.arxiv_2401_10624.innerLimitingSubdiff_eq_singleton_of_holder`,
  `Papers.arxiv_2401_10624.hasFDerivAt_of_holder_innerLimitingSubdiff_univ`,
  `Papers.arxiv_2401_10624.differentiable_of_holder_innerLimitingSubdiff_univ`,
  `Papers.arxiv_2401_10624.not_isInexactOracleOfDegree_paperHolderOracleLip_counterexample`.

## Source correspondence

Read against `sn-article.tex` (`arXiv:2401.10624v1`):

* `\label{eq:ex1}`, Remark 1 (lines 173–202) &
  Section 5 bounded-domain interpolation (lines 744–748):
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_of_approx_grad`,
  `Papers.arxiv_2401_10624.miniBatchGrad`, `Papers.arxiv_2401_10624.miniBatchGrad_def`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_sum_miniBatchGrad`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_mean_miniBatchGrad`,
  `Papers.arxiv_2401_10624.IsInexactOracleOfDegree.of_degree_one_on_diam_le`,
  `Papers.arxiv_2401_10624.IsInexactOracleOfDegree.of_degree_one_on_norm_le`.
* `\label{eq:ex2}` & Remark 2 (lines 207–219):
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_of_shifted_grad`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_zero_of_shifted_grad`.
* `\label{eq:ex3}` & Remark 3 (lines 224–249):
  `Papers.arxiv_2401_10624.danskinMaxObj`, `Papers.arxiv_2401_10624.danskinMaxObj_def`,
  `Papers.arxiv_2401_10624.existsUnique_isMaxOn_danskinMaxObj`,
  `Papers.arxiv_2401_10624.danskinArgmax`, `Papers.arxiv_2401_10624.danskinArgmax_def`,
  `Papers.arxiv_2401_10624.danskinArgmax_mem`, `Papers.arxiv_2401_10624.isMaxOn_danskinArgmax`,
  `Papers.arxiv_2401_10624.eq_danskinArgmax_of_isMaxOn`,
  `Papers.arxiv_2401_10624.convexOn_danskinMaxObj`,
  `Papers.arxiv_2401_10624.hasFDerivAt_danskinMaxObj`,
  `Papers.arxiv_2401_10624.norm_danskinArgmax_sub_le`,
  `Papers.arxiv_2401_10624.norm_map_danskinArgmax_sub_le`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_danskinMaxObj`.
* `\label{eq:ex4}`, `\label{eq:hold}` (lines 255–286) & Section 4.2 convex note (line 615):
  `Papers.arxiv_2401_10624.holderOracleLip`, `Papers.arxiv_2401_10624.holderOracleLip_def`,
  `Papers.arxiv_2401_10624.paperHolderOracleLip`,
  `Papers.arxiv_2401_10624.paperHolderOracleLip_def`,
  `Papers.arxiv_2401_10624.holderOracleLip_eq_two_mul_paperHolderOracleLip`,
  `Papers.arxiv_2401_10624.holderOracleLip_nonneg`,
  `Papers.arxiv_2401_10624.holderOracleLip_nu_one`,
  `Papers.arxiv_2401_10624.holder_rpow_le_quad_add_rpow`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_of_hasHolderGradOn`,
  `Papers.arxiv_2401_10624.isConvexInexactOracleOfDegree_of_hasHolderGradOn`,
  `Papers.arxiv_2401_10624.sub_sub_inner_le_of_holder_innerLimitingSubdiff`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_of_holder_innerLimitingSubdiff`,
  `Papers.arxiv_2401_10624.isConvexInexactOracleOfDegree_of_holder_innerLimitingSubdiff`,
  `Papers.arxiv_2401_10624.innerLimitingSubdiff_eq_singleton_of_holder`,
  `Papers.arxiv_2401_10624.hasFDerivAt_of_holder_innerLimitingSubdiff_univ`,
  `Papers.arxiv_2401_10624.differentiable_of_holder_innerLimitingSubdiff_univ`,
  `Papers.arxiv_2401_10624.not_isInexactOracleOfDegree_paperHolderOracleLip_counterexample`.

## Formalization Notes

* **Factor of `2` in `L(δ)` in `\label{eq:ex4}` (`sn-article.tex`, lines 262 and 281,
  `arXiv:2401.10624v1`)**: Expanding `2 λ (H_ν / (1 + ν))^(1 / λ) ((1 - λ) / δ)^(1 / λ - 1)` on
  line 281 with `λ = (1 + ν - q) / (2 - q)` drops the leading factor `2`, printing
  `(1 + ν - q) / (2 - q)` (`Papers.arxiv_2401_10624.paperHolderOracleLip`) instead of
  `2 (1 + ν - q) / (2 - q)` (`Papers.arxiv_2401_10624.holderOracleLip`). For `ν = 1 / 2`,
  `H_ν = 3 / 2`, `q = 0`, `δ = 1 / 4`, `F(x) = max(x_0, 0)^(3 / 2)`, and `h = 0` on
  `EuclideanSpace ℝ (Fin 1)`, the printed constant `3 / 4` fails Definition 2 at `y = 0`, `x = e_0`
  (`1 ≤ 5 / 8`), formalized in
  `Papers.arxiv_2401_10624.not_isInexactOracleOfDegree_paperHolderOracleLip_counterexample`,
  whereas `holderOracleLip = 3 / 2` satisfies Definition 2 and Definition 3 sharply.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2401_10624
open Filter Set Topology Optimization
open scoped NNReal InnerProductSpace

/-! ### Smooth functions with approximate gradients, mini-batching, and bounded domains -/
section MiniBatchDefs
variable {ι H : Type*} [AddCommMonoid H] [Module ℝ H]
/-- Mini-batch gradient estimator `(B.card : ℝ)⁻¹ • ∑ j ∈ B, gradFi j x` averaging component
gradient fields `gradFi` over a finite batch `B : Finset ι`. -/
def miniBatchGrad (gradFi : ι → H → H) (B : Finset ι) (x : H) : H :=
  (B.card : ℝ)⁻¹ • ∑ j ∈ B, gradFi j x
/-- Definitional unfolding of `Papers.arxiv_2401_10624.miniBatchGrad`. -/
theorem miniBatchGrad_def (gradFi : ι → H → H) (B : Finset ι) (x : H) :
    miniBatchGrad gradFi B x = (B.card : ℝ)⁻¹ • ∑ j ∈ B, gradFi j x := rfl
@[simp, grind =] theorem miniBatchGrad_empty (gradFi : ι → H → H) (x : H) :
    miniBatchGrad gradFi ∅ x = 0 := by simp [miniBatchGrad_def]
@[simp, grind =] theorem miniBatchGrad_singleton (gradFi : ι → H → H) (i : ι) (x : H) :
    miniBatchGrad gradFi {i} x = gradFi i x := by simp [miniBatchGrad_def]
/-- Over `Finset.univ` (`[Fintype ι]`), `miniBatchGrad` equals `(Fintype.card ι : ℝ)⁻¹ • ∑ j, ...`.
-/
theorem miniBatchGrad_univ [Fintype ι] (gradFi : ι → H → H) (x : H) :
    miniBatchGrad gradFi Finset.univ x = (Fintype.card ι : ℝ)⁻¹ • ∑ j, gradFi j x := by
  simp [miniBatchGrad_def]
end MiniBatchDefs

section ApproxGrad
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma sub_sub_inner_le_half_mul_norm_sq_of_lipschitz_grad_on {F : H → ℝ} {gradF : H → H}
    {S : Set H} {L_F : ℝ} (hS : Convex ℝ S) (hL : 0 ≤ L_F)
    (hderiv : ∀ x ∈ S, HasFDerivAt F (innerSL ℝ (gradF x)) x)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖gradF x - gradF y‖ ≤ L_F * ‖x - y‖)
    {y x : H} (hy : y ∈ S) (hx : x ∈ S) :
    F x - F y - ⟪gradF y, x - y⟫_ℝ ≤ (L_F / 2) * ‖x - y‖ ^ 2 := by
  have hhg : HasHolderGradOn 1 L_F F gradF S :=
    hasHolderGradOn_iff.2 ⟨zero_le_one, le_rfl, hL, hderiv,
      fun u hu v hv ↦ by simpa only [Real.rpow_one] using hlip v hv u hu⟩
  have hcurv := (hhg.hasHolderCurvatureOn hS).apply_le hy hx
  rw [norm_sub_rev y x, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at hcurv; linarith

/-- **Inexact oracle from uniformly bounded gradient error:** on a convex subset `S` of a real
inner product space `H`, if `F : H → ℝ` has `L_F`-Lipschitz Fréchet gradient `gradF` on `S`
(`0 ≤ L_F`) and `g : H → H` satisfies `‖gradF x - g x‖ ≤ Δ` (`0 ≤ Δ`) on `S`, then `g` is a
`(Δ, L_F)`-oracle of degree `1` for `F` on `S`. -/
theorem isInexactOracleOfDegree_of_approx_grad {F : H → ℝ} {gradF g : H → H} {S : Set H}
    {L_F Δ : ℝ} (hS : Convex ℝ S) (hL : 0 ≤ L_F) (hΔ : 0 ≤ Δ)
    (hderiv : ∀ x ∈ S, HasFDerivAt F (innerSL ℝ (gradF x)) x)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖gradF x - gradF y‖ ≤ L_F * ‖x - y‖)
    (happrox : ∀ x ∈ S, ‖gradF x - g x‖ ≤ Δ) :
    IsInexactOracleOfDegree F S Δ L_F 1 g := by
  refine isInexactOracleOfDegree_iff.2 ⟨hΔ, hL, zero_le_one, one_lt_two, fun y hy x hx ↦ ?_⟩
  have hsm := sub_sub_inner_le_half_mul_norm_sq_of_lipschitz_grad_on hS hL hderiv hlip hy hx
  have hcs : ⟪gradF y - g y, x - y⟫_ℝ ≤ Δ * ‖x - y‖ :=
    (real_inner_le_norm (gradF y - g y) (x - y)).trans
      (mul_le_mul_of_nonneg_right (happrox y hy) (norm_nonneg _))
  have hsplit : F x - (F y + ⟪g y, x - y⟫_ℝ) =
      (F x - F y - ⟪gradF y, x - y⟫_ℝ) + ⟪gradF y - g y, x - y⟫_ℝ := by
    rw [inner_sub_left]; ring
  rw [hsplit, Real.rpow_one]; linarith

/-- **Finite-sum mini-batch inexact oracle:** for `x ↦ ∑ i, Fi i x` (`[Fintype ι]`) whose
component gradients sum to an `L_F`-Lipschitz gradient on convex `S`, any `miniBatchGrad gradFi B`
within `Δ` of `∑ i, gradFi i x` on `S` defines a `(Δ, L_F)`-oracle of degree `1`. -/
theorem isInexactOracleOfDegree_sum_miniBatchGrad {ι : Type*} [Fintype ι]
    {Fi : ι → H → ℝ} {gradFi : ι → H → H} {B : Finset ι} {S : Set H} {L_F Δ : ℝ}
    (hS : Convex ℝ S) (hL : 0 ≤ L_F) (hΔ : 0 ≤ Δ)
    (hderiv : ∀ i, ∀ x ∈ S, HasFDerivAt (Fi i) (innerSL ℝ (gradFi i x)) x)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖(∑ i, gradFi i x) - (∑ i, gradFi i y)‖ ≤ L_F * ‖x - y‖)
    (happrox : ∀ x ∈ S, ‖(∑ i, gradFi i x) - miniBatchGrad gradFi B x‖ ≤ Δ) :
    IsInexactOracleOfDegree (fun x ↦ ∑ i, Fi i x) S Δ L_F 1 (miniBatchGrad gradFi B) := by
  refine isInexactOracleOfDegree_of_approx_grad hS hL hΔ (fun x hx ↦ ?_) hlip happrox
  rw [map_sum]; exact HasFDerivAt.fun_sum fun i _ ↦ hderiv i x hx

/-- **Normalized finite-sum mini-batch inexact oracle:** for `(Fintype.card ι : ℝ)⁻¹ * ∑ i, Fi i x`,
when `miniBatchGrad gradFi B x` approximates `(Fintype.card ι : ℝ)⁻¹ • ∑ i, gradFi i x` within `Δ`
on convex `S`, it defines a `(Δ, L_F)`-oracle of degree `1`. -/
theorem isInexactOracleOfDegree_mean_miniBatchGrad {ι : Type*} [Fintype ι]
    {Fi : ι → H → ℝ} {gradFi : ι → H → H} {B : Finset ι} {S : Set H} {L_F Δ : ℝ}
    (hS : Convex ℝ S) (hL : 0 ≤ L_F) (hΔ : 0 ≤ Δ)
    (hderiv : ∀ i, ∀ x ∈ S, HasFDerivAt (Fi i) (innerSL ℝ (gradFi i x)) x)
    (hlip : ∀ x ∈ S, ∀ y ∈ S,
      ‖((Fintype.card ι : ℝ)⁻¹ • ∑ i, gradFi i x) -
        ((Fintype.card ι : ℝ)⁻¹ • ∑ i, gradFi i y)‖ ≤ L_F * ‖x - y‖)
    (happrox : ∀ x ∈ S,
      ‖((Fintype.card ι : ℝ)⁻¹ • ∑ i, gradFi i x) - miniBatchGrad gradFi B x‖ ≤ Δ) :
    IsInexactOracleOfDegree (fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, Fi i x) S Δ L_F 1
      (miniBatchGrad gradFi B) := by
  refine isInexactOracleOfDegree_of_approx_grad hS hL hΔ (fun x hx ↦ ?_) hlip happrox
  rw [map_smul, map_sum]
  exact (HasFDerivAt.fun_sum fun i _ ↦ hderiv i x hx).const_mul (Fintype.card ι : ℝ)⁻¹

/-- **Bounded-diameter degree-`q` interpolation:** if `g` is a `(δ, L)`-oracle of degree `1` for
`F` on `S`, `S` has diameter at most `D` (`0 ≤ D`), and `0 ≤ q ≤ 1`, then `g` is a
`(δ * D ^ (1 - q), L)`-oracle of degree `q` for `F` on `S`. -/
theorem IsInexactOracleOfDegree.of_degree_one_on_diam_le {F : H → ℝ} {S : Set H} {δ L D q : ℝ}
    {g : H → H} (h : IsInexactOracleOfDegree F S δ L 1 g) (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsInexactOracleOfDegree F S (δ * D ^ (1 - q)) L q g := by
  refine isInexactOracleOfDegree_iff.2 ⟨mul_nonneg h.δ_nonneg (Real.rpow_nonneg hD _),
    h.L_nonneg, hq0, by linarith, fun y hy x hx ↦ (h.upper_bound hy hx).trans ?_⟩
  rw [Real.rpow_one]; refine add_le_add_right ?_ _; rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h.δ_nonneg
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (Real.rpow_nonneg hD _) (Real.rpow_nonneg le_rfl _)
  · conv_lhs =>
      rw [show ‖x - y‖ = ‖x - y‖ ^ (1 - q) * ‖x - y‖ ^ q by
        rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg (x - y)) (hdiam x hx y hy) (sub_nonneg.2 hq1))
      (Real.rpow_nonneg (norm_nonneg (x - y)) q)
/-- **Bounded-norm degree-`q` interpolation:** if `g` is a `(δ, L)`-oracle of degree `1` for `F`
on `S`, every `x ∈ S` satisfies `‖x‖ ≤ R` (`0 ≤ R`), and `0 ≤ q ≤ 1`, then `g` is a
`(δ * (2 * R) ^ (1 - q), L)`-oracle of degree `q` for `F` on `S`. -/
theorem IsInexactOracleOfDegree.of_degree_one_on_norm_le {F : H → ℝ} {S : Set H} {δ L R q : ℝ}
    {g : H → H} (h : IsInexactOracleOfDegree F S δ L 1 g) (hR : 0 ≤ R)
    (hS : ∀ x ∈ S, ‖x‖ ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsInexactOracleOfDegree F S (δ * (2 * R) ^ (1 - q)) L q g :=
  h.of_degree_one_on_diam_le (by positivity)
    (fun x hx y hy ↦ (norm_sub_le x y).trans (by linarith [hS x hx, hS y hy])) hq0 hq1
end ApproxGrad

/-! ### Gradients evaluated at shifted points -/
section ShiftedGrad
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Inexact oracle of degree `1` from shifted gradient evaluation:** on a convex subset `S` of
`H`, if `F` has `L_F`-Lipschitz gradient `gradF` on `S` (`0 ≤ L_F`) and `shift : H → H` maps `S`
into `S` with `‖x - shift x‖ ≤ Δ` (`0 ≤ Δ`), then `x ↦ gradF (shift x)` is an `(L_F * Δ, L_F)`
inexact oracle of degree `1` for `F` on `S`. -/
theorem isInexactOracleOfDegree_of_shifted_grad {F : H → ℝ} {gradF shift : H → H} {S : Set H}
    {L_F Δ : ℝ} (hS : Convex ℝ S) (hL : 0 ≤ L_F) (hΔ : 0 ≤ Δ)
    (hderiv : ∀ x ∈ S, HasFDerivAt F (innerSL ℝ (gradF x)) x)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖gradF x - gradF y‖ ≤ L_F * ‖x - y‖)
    (hshift_mem : ∀ x ∈ S, shift x ∈ S) (hshift_dist : ∀ x ∈ S, ‖x - shift x‖ ≤ Δ) :
    IsInexactOracleOfDegree F S (L_F * Δ) L_F 1 (fun x ↦ gradF (shift x)) :=
  isInexactOracleOfDegree_of_approx_grad hS hL (mul_nonneg hL hΔ) hderiv hlip fun x hx ↦
    (hlip x hx (shift x) (hshift_mem x hx)).trans
      (mul_le_mul_of_nonneg_left (hshift_dist x hx) hL)
/-- **Degree-`0` comparison oracle for shifted gradient evaluation:** under the same shifted-point
assumptions on convex `S`, `x ↦ gradF (shift x)` is also an `(L_F * Δ ^ 2, 2 * L_F)`-oracle of
degree `0` (with doubled curvature parameter `2 * L_F`). -/
theorem isInexactOracleOfDegree_zero_of_shifted_grad {F : H → ℝ} {gradF shift : H → H} {S : Set H}
    {L_F Δ : ℝ} (hS : Convex ℝ S) (hL : 0 ≤ L_F) (hΔ : 0 ≤ Δ)
    (hderiv : ∀ x ∈ S, HasFDerivAt F (innerSL ℝ (gradF x)) x)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖gradF x - gradF y‖ ≤ L_F * ‖x - y‖)
    (hshift_mem : ∀ x ∈ S, shift x ∈ S) (hshift_dist : ∀ x ∈ S, ‖x - shift x‖ ≤ Δ) :
    IsInexactOracleOfDegree F S (L_F * Δ ^ 2) (2 * L_F) 0 (fun x ↦ gradF (shift x)) := by
  have hdeg1 := isInexactOracleOfDegree_of_shifted_grad hS hL hΔ hderiv hlip hshift_mem hshift_dist
  refine isInexactOracleOfDegree_iff.2
    ⟨mul_nonneg hL (sq_nonneg Δ), by positivity, le_rfl, zero_lt_two, fun y hy x hx ↦ ?_⟩
  have h1 := hdeg1.upper_bound hy hx
  rw [Real.rpow_one] at h1; rw [Real.rpow_zero, mul_one]
  have hyoung : L_F * Δ * ‖x - y‖ ≤ (L_F / 2) * ‖x - y‖ ^ 2 + (L_F / 2) * Δ ^ 2 := by
    nlinarith [sq_nonneg (‖x - y‖ - Δ)]
  linarith [mul_nonneg hL (sq_nonneg Δ)]
end ShiftedGrad

/-! ### Parametric Danskin max-type objectives with approximate inner maximizers -/
section DanskinMaxObj
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Parametric Danskin supremum objective `F(x) = sSup ((fun u ↦ G u + ⟪A u, x⟫_ℝ) '' U)` coupled
by a continuous linear operator `A : E →L[ℝ] H`. -/
def danskinMaxObj (G : E → ℝ) (A : E →L[ℝ] H) (U : Set E) (x : H) : ℝ :=
  sSup ((fun u ↦ G u + ⟪A u, x⟫_ℝ) '' U)
/-- Definitional unfolding of `Papers.arxiv_2401_10624.danskinMaxObj`. -/
theorem danskinMaxObj_def (G : E → ℝ) (A : E →L[ℝ] H) (U : Set E) (x : H) :
    danskinMaxObj G A U x = sSup ((fun u ↦ G u + ⟪A u, x⟫_ℝ) '' U) := rfl
/-- Canonical maximizer selection `u*(x)` of `u ↦ G u + ⟪A u, x⟫_ℝ` over `U : Set E`. -/
def danskinArgmax (G : E → ℝ) (A : E →L[ℝ] H) (U : Set E) (x : H) : E :=
  Classical.epsilon fun u ↦ u ∈ U ∧ IsMaxOn (fun v ↦ G v + ⟪A v, x⟫_ℝ) U u
/-- Definitional unfolding of `Papers.arxiv_2401_10624.danskinArgmax`. -/
theorem danskinArgmax_def (G : E → ℝ) (A : E →L[ℝ] H) (U : Set E) (x : H) :
    danskinArgmax G A U x =
      Classical.epsilon fun u ↦ u ∈ U ∧ IsMaxOn (fun v ↦ G v + ⟪A v, x⟫_ℝ) U u := rfl
private lemma strongConcaveOn_danskinInner {G : E → ℝ} {U : Set E} {κ : ℝ}
    (hGconc : StrongConcaveOn U κ G) (A : E →L[ℝ] H) (x : H) :
    StrongConcaveOn U κ (fun u ↦ G u + ⟪A u, x⟫_ℝ) := by
  refine ⟨hGconc.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have h1 := hGconc.2 hu hv ha hb hab; simp only [smul_eq_mul] at h1 ⊢
  rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith
private lemma continuousOn_danskinInner {G : E → ℝ} {U : Set E} (hGcont : ContinuousOn G U)
    (A : E →L[ℝ] H) (x : H) : ContinuousOn (fun u ↦ G u + ⟪A u, x⟫_ℝ) U :=
  hGcont.add ((A.continuous.inner continuous_const).continuousOn)
/-- **Global convexity of `danskinMaxObj`:** if `U` is nonempty and `G` is continuous and
`κ`-strongly concave (`0 < κ`) on `U`, then `danskinMaxObj G A U` is convex on `Set.univ`. -/
theorem convexOn_danskinMaxObj {G : E → ℝ} (A : E →L[ℝ] H) {U : Set E} {κ : ℝ}
    (hUne : U.Nonempty) (hκ : 0 < κ) (hGconc : StrongConcaveOn U κ G)
    (hGcont : ContinuousOn G U) : ConvexOn ℝ Set.univ (danskinMaxObj G A U) := by
  have hbdd : ∀ z : H, BddAbove ((fun u ↦ G u + ⟪A u, z⟫_ℝ) '' U) := fun z ↦
    bddAbove_image_of_strongConcaveOn (continuousOn_danskinInner hGcont A z)
      (strongConcaveOn_danskinInner hGconc A z) hκ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [danskinMaxObj_def, smul_eq_mul]
  refine csSup_le (hUne.image _) ?_; rintro _ ⟨u, hu, rfl⟩
  have hx_le := le_csSup (hbdd x) ⟨u, hu, rfl⟩
  have hy_le := le_csSup (hbdd y) ⟨u, hu, rfl⟩
  have hlin : G u + ⟪A u, a • x + b • y⟫_ℝ =
      a * (G u + ⟪A u, x⟫_ℝ) + b * (G u + ⟪A u, y⟫_ℝ) := by
    calc
      G u + ⟪A u, a • x + b • y⟫_ℝ = (a + b) * G u + (a * ⟪A u, x⟫_ℝ + b * ⟪A u, y⟫_ℝ) := by
        rw [hab, one_mul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = a * (G u + ⟪A u, x⟫_ℝ) + b * (G u + ⟪A u, y⟫_ℝ) := by ring
  dsimp only; rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
section CompleteInner
variable [CompleteSpace E]

/-- **Unique inner maximizer existence for `danskinMaxObj`:** on a nonempty closed subset `U` of a
complete real inner product space `E`, if `G` is continuous and `κ`-strongly concave (`0 < κ`) on
`U`, then `u ↦ G u + ⟪A u, x⟫_ℝ` has a unique maximizer on `U` for every `x : H`. -/
theorem existsUnique_isMaxOn_danskinMaxObj {G : E → ℝ} (A : E →L[ℝ] H) {U : Set E} {κ : ℝ}
    (hUne : U.Nonempty) (hUclosed : IsClosed U) (hκ : 0 < κ) (hGconc : StrongConcaveOn U κ G)
    (hGcont : ContinuousOn G U) (x : H) :
    ∃! u, u ∈ U ∧ IsMaxOn (fun v ↦ G v + ⟪A v, x⟫_ℝ) U u :=
  existsUnique_isMaxOn_of_strongConcaveOn hUne hUclosed (continuousOn_danskinInner hGcont A x)
    (strongConcaveOn_danskinInner hGconc A x) hκ
/-- Under strong concavity of `G` on a nonempty closed set `U`, `danskinArgmax G A U x ∈ U`. -/
theorem danskinArgmax_mem {G : E → ℝ} (A : E →L[ℝ] H) {U : Set E} {κ : ℝ}
    (hUne : U.Nonempty) (hUclosed : IsClosed U) (hκ : 0 < κ) (hGconc : StrongConcaveOn U κ G)
    (hGcont : ContinuousOn G U) (x : H) : danskinArgmax G A U x ∈ U :=
  (Classical.epsilon_spec
    (existsUnique_isMaxOn_danskinMaxObj A hUne hUclosed hκ hGconc hGcont x).exists).1
/-- Under strong concavity of `G` on a nonempty closed set `U`, `danskinArgmax G A U x` maximizes
`u ↦ G u + ⟪A u, x⟫_ℝ` on `U`. -/
theorem isMaxOn_danskinArgmax {G : E → ℝ} (A : E →L[ℝ] H) {U : Set E} {κ : ℝ}
    (hUne : U.Nonempty) (hUclosed : IsClosed U) (hκ : 0 < κ) (hGconc : StrongConcaveOn U κ G)
    (hGcont : ContinuousOn G U) (x : H) :
    IsMaxOn (fun v ↦ G v + ⟪A v, x⟫_ℝ) U (danskinArgmax G A U x) :=
  (Classical.epsilon_spec
    (existsUnique_isMaxOn_danskinMaxObj A hUne hUclosed hκ hGconc hGcont x).exists).2
/-- Any maximizer `u ∈ U` of `v ↦ G v + ⟪A v, x⟫_ℝ` on `U` equals `danskinArgmax G A U x`. -/
theorem eq_danskinArgmax_of_isMaxOn {G : E → ℝ} (A : E →L[ℝ] H) {U : Set E} {κ : ℝ}
    (hUne : U.Nonempty) (hUclosed : IsClosed U) (hκ : 0 < κ) (hGconc : StrongConcaveOn U κ G)
    (hGcont : ContinuousOn G U) {x : H} {u : E} (hu : u ∈ U)
    (hmax : IsMaxOn (fun v ↦ G v + ⟪A v, x⟫_ℝ) U u) : u = danskinArgmax G A U x :=
  (existsUnique_isMaxOn_danskinMaxObj A hUne hUclosed hκ hGconc hGcont x).unique ⟨hu, hmax⟩
    ⟨danskinArgmax_mem A hUne hUclosed hκ hGconc hGcont x,
      isMaxOn_danskinArgmax A hUne hUclosed hκ hGconc hGcont x⟩
/-- At every `x : H`, `danskinMaxObj G A U x` is attained at `danskinArgmax G A U x`. -/
theorem danskinMaxObj_eq_eval_danskinArgmax {G : E → ℝ} (A : E →L[ℝ] H) {U : Set E} {κ : ℝ}
    (hUne : U.Nonempty) (hUclosed : IsClosed U) (hκ : 0 < κ) (hGconc : StrongConcaveOn U κ G)
    (hGcont : ContinuousOn G U) (x : H) :
    danskinMaxObj G A U x = G (danskinArgmax G A U x) + ⟪A (danskinArgmax G A U x), x⟫_ℝ :=
  sSup_image_eq_of_isMaxOn (danskinArgmax_mem A hUne hUclosed hκ hGconc hGcont x)
    (isMaxOn_danskinArgmax A hUne hUclosed hκ hGconc hGcont x)

private def rieszPullback (A : E →L[ℝ] H) (x : H) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ x).comp A)
private lemma hasFDerivAt_danskinInner {G : E → ℝ} {gradG : E → E} {U : Set E}
    (hgradG : ∀ u ∈ U, HasGradientAt G (gradG u) u) (A : E →L[ℝ] H) (x : H)
    {u : E} (hu : u ∈ U) :
    HasFDerivAt (fun v ↦ G v + ⟪A v, x⟫_ℝ) (innerSL ℝ (gradG u + rieszPullback A x)) u := by
  have hdG : HasFDerivAt G (innerSL ℝ (gradG u)) u :=
    hasGradientAt_iff_hasFDerivAt_innerSL.1 (hgradG u hu)
  have htoDual : innerSL ℝ (rieszPullback A x) = (innerSL ℝ x).comp A := by
    ext v; change ⟪rieszPullback A x, v⟫_ℝ = ⟪x, A v⟫_ℝ; simp [rieszPullback]
  have hlin : HasFDerivAt (fun v ↦ ⟪A v, x⟫_ℝ) (innerSL ℝ (rieszPullback A x)) u := by
    let L : E →L[ℝ] ℝ := (innerSL ℝ x).comp A
    have h1 : HasFDerivAt (fun v ↦ L v) L u := L.hasFDerivAt
    have hfun : (fun v ↦ L v) = fun v ↦ ⟪A v, x⟫_ℝ := funext fun v ↦ real_inner_comm (A v) x
    dsimp only [L] at h1; rwa [hfun, ← htoDual] at h1
  rw [map_add]; exact hdG.fun_add hlin
private lemma norm_rieszPullback_sub_le (A : E →L[ℝ] H) (x y : H) :
    ‖rieszPullback A x - rieszPullback A y‖ ≤ ‖A‖ * ‖x - y‖ := by
  have hsub : rieszPullback A x - rieszPullback A y =
      (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ (x - y)).comp A) := by
    rw [rieszPullback, rieszPullback, ← map_sub]; congr 1; ext v; simp
  rw [hsub, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc
    ‖((innerSL ℝ (x - y)).comp A) v‖ = |⟪x - y, A v⟫_ℝ| := by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ * ‖A v‖ := abs_real_inner_le_norm (x - y) (A v)
    _ ≤ ‖x - y‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)
    _ = ‖A‖ * ‖x - y‖ * ‖v‖ := by ring

/-- **Lipschitz stability of `danskinArgmax`:** under `κ`-strong concavity (`0 < κ`) and
differentiability of `G` on a nonempty closed set `U`,
`‖danskinArgmax G A U x - danskinArgmax G A U y‖ ≤ (‖A‖ / κ) * ‖x - y‖` for all `x, y : H`. -/
theorem norm_danskinArgmax_sub_le {G : E → ℝ} {gradG : E → E} (A : E →L[ℝ] H) {U : Set E}
    {κ : ℝ} (hUne : U.Nonempty) (hUclosed : IsClosed U) (hκ : 0 < κ)
    (hGconc : StrongConcaveOn U κ G) (hgradG : ∀ u ∈ U, HasGradientAt G (gradG u) u) (x y : H) :
    ‖danskinArgmax G A U x - danskinArgmax G A U y‖ ≤ (‖A‖ / κ) * ‖x - y‖ := by
  have hGcont : ContinuousOn G U := fun u hu ↦ (hgradG u hu).continuousAt.continuousWithinAt
  have hux := danskinArgmax_mem A hUne hUclosed hκ hGconc hGcont x
  have huy := danskinArgmax_mem A hUne hUclosed hκ hGconc hGcont y
  have hstab := norm_sub_le_of_isMaxOn_strongConcaveOn hκ
    (strongConcaveOn_danskinInner hGconc A x) hux huy
    (isMaxOn_danskinArgmax A hUne hUclosed hκ hGconc hGcont x)
    (isMaxOn_danskinArgmax A hUne hUclosed hκ hGconc hGcont y)
    (hasFDerivAt_danskinInner hgradG A x hux) (hasFDerivAt_danskinInner hgradG A x huy)
    (hasFDerivAt_danskinInner hgradG A y huy)
  rw [show (gradG (danskinArgmax G A U y) + rieszPullback A x) -
      (gradG (danskinArgmax G A U y) + rieszPullback A y) =
      rieszPullback A x - rieszPullback A y by abel] at hstab
  exact hstab.trans ((div_le_div_of_nonneg_right (norm_rieszPullback_sub_le A x y) hκ.le).trans_eq
    (by ring))

/-- **`(‖A‖ ^ 2 / κ)`-Lipschitz continuity of `x ↦ A (danskinArgmax G A U x)`** for `κ`-strongly
concave differentiable `G` on nonempty closed `U`. -/
theorem norm_map_danskinArgmax_sub_le {G : E → ℝ} {gradG : E → E} (A : E →L[ℝ] H) {U : Set E}
    {κ : ℝ} (hUne : U.Nonempty) (hUclosed : IsClosed U) (hκ : 0 < κ)
    (hGconc : StrongConcaveOn U κ G) (hgradG : ∀ u ∈ U, HasGradientAt G (gradG u) u) (x y : H) :
    ‖A (danskinArgmax G A U x) - A (danskinArgmax G A U y)‖ ≤ (‖A‖ ^ 2 / κ) * ‖x - y‖ := by
  rw [← map_sub]
  exact ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_danskinArgmax_sub_le A hUne hUclosed hκ hGconc hgradG x y) (norm_nonneg A))).trans_eq
    (by ring)

/-- **Fréchet differentiability of `danskinMaxObj`:** for `κ`-strongly concave (`0 < κ`)
differentiable `G` on a nonempty closed subset `U`, `danskinMaxObj G A U` has Fréchet derivative
`innerSL ℝ (A (danskinArgmax G A U x))` at every `x : H`. -/
theorem hasFDerivAt_danskinMaxObj {G : E → ℝ} {gradG : E → E} (A : E →L[ℝ] H) {U : Set E}
    {κ : ℝ} (hUne : U.Nonempty) (hUclosed : IsClosed U) (hκ : 0 < κ)
    (hGconc : StrongConcaveOn U κ G) (hgradG : ∀ u ∈ U, HasGradientAt G (gradG u) u) (x : H) :
    HasFDerivAt (danskinMaxObj G A U) (innerSL ℝ (A (danskinArgmax G A U x))) x := by
  have hGcont : ContinuousOn G U := fun u hu ↦ (hgradG u hu).continuousAt.continuousWithinAt
  have hu_cont : ContinuousAt (danskinArgmax G A U) x := Metric.continuousAt_iff.2 fun ε hε ↦ by
    let C : ℝ := ‖A‖ / κ + 1; have hC : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC, fun z hz ↦ ?_⟩; rw [dist_eq_norm] at hz ⊢
    exact ((norm_danskinArgmax_sub_le A hUne hUclosed hκ hGconc hgradG z x).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hz hC).trans_eq (mul_div_cancel₀ ε hC.ne'))
  have hφ : ∀ p : H × E,
      HasFDerivAt (fun z : H ↦ G p.2 + ⟪A p.2, z⟫_ℝ) (innerSL ℝ (A p.2)) p.1 := fun p ↦ by
    have h0 : HasFDerivAt (fun _ : H ↦ G p.2) 0 p.1 := hasFDerivAt_const (𝕜 := ℝ) (G p.2) p.1
    have h1 : HasFDerivAt (fun z : H ↦ ⟪A p.2, z⟫_ℝ) (innerSL ℝ (A p.2)) p.1 :=
      (innerSL ℝ (A p.2)).hasFDerivAt
    simpa only [zero_add] using h0.fun_add h1
  exact hasFDerivAt_sSup_innerSL_of_isMaxOn (C := U)
    (φ := fun z u ↦ G u + ⟪A u, z⟫_ℝ) (gx := fun _ u ↦ A u) (u := danskinArgmax G A U)
    (Eventually.of_forall fun z ↦
      ⟨danskinArgmax_mem A hUne hUclosed hκ hGconc hGcont z,
        isMaxOn_danskinArgmax A hUne hUclosed hκ hGconc hGcont z⟩)
    hu_cont (Eventually.of_forall hφ) (A.continuous.comp continuous_snd).continuousAt

/-- **Inexact oracle of degree `1` for `danskinMaxObj` from approximate inner maximizers:** if
`uApprox : H → E` approximates `danskinArgmax G A U` within `Δ` (`0 ≤ Δ`) on `S : Set H`, then
`x ↦ A (uApprox x)` is a `(Δ * ‖A‖, ‖A‖ ^ 2 / κ)`-oracle of degree `1` for `danskinMaxObj G A U` on
`S`. -/
theorem isInexactOracleOfDegree_danskinMaxObj {G : E → ℝ} {gradG : E → E} (A : E →L[ℝ] H)
    {U : Set E} {S : Set H} {uApprox : H → E} {κ Δ : ℝ}
    (hUne : U.Nonempty) (hUclosed : IsClosed U) (hκ : 0 < κ)
    (hGconc : StrongConcaveOn U κ G) (hgradG : ∀ u ∈ U, HasGradientAt G (gradG u) u)
    (hΔ : 0 ≤ Δ) (huApprox : ∀ x ∈ S, ‖danskinArgmax G A U x - uApprox x‖ ≤ Δ) :
    IsInexactOracleOfDegree (danskinMaxObj G A U) S (Δ * ‖A‖) (‖A‖ ^ 2 / κ) 1
      (fun x ↦ A (uApprox x)) := by
  have hL : 0 ≤ ‖A‖ ^ 2 / κ := div_nonneg (sq_nonneg ‖A‖) hκ.le
  refine isInexactOracleOfDegree_iff.2
    ⟨mul_nonneg hΔ (norm_nonneg A), hL, zero_le_one, one_lt_two, fun y hy x _ ↦ ?_⟩
  have hsm := sub_sub_inner_le_half_mul_norm_sq_of_lipschitz_grad_on convex_univ hL
    (fun z _ ↦ hasFDerivAt_danskinMaxObj A hUne hUclosed hκ hGconc hgradG z)
    (fun u _ v _ ↦ norm_map_danskinArgmax_sub_le A hUne hUclosed hκ hGconc hgradG u v)
    (mem_univ y) (mem_univ x)
  have herr : ‖A (danskinArgmax G A U y) - A (uApprox y)‖ ≤ Δ * ‖A‖ := by
    rw [← map_sub, mul_comm]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (huApprox y hy) (norm_nonneg A))
  have hcs : ⟪A (danskinArgmax G A U y) - A (uApprox y), x - y⟫_ℝ ≤ Δ * ‖A‖ * ‖x - y‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
  have hsplit : danskinMaxObj G A U x - (danskinMaxObj G A U y + ⟪A (uApprox y), x - y⟫_ℝ) =
      (danskinMaxObj G A U x - danskinMaxObj G A U y -
        ⟪A (danskinArgmax G A U y), x - y⟫_ℝ) +
        ⟪A (danskinArgmax G A U y) - A (uApprox y), x - y⟫_ℝ := by
    rw [inner_sub_left]; ring
  rw [hsplit, Real.rpow_one]; linarith

end CompleteInner
end DanskinMaxObj
/-! ### Weakly smooth (Hölder) objectives and limiting-subdifferential oracles -/
section HolderOracleScale

/-- Sharp Hölder-to-degree-`q` oracle curvature parameter
`L(δ) = (2 * (1 + ν - q) / (2 - q)) * (H_ν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
  ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q))`. -/
def holderOracleLip (H_ν ν q δ : ℝ) : ℝ :=
  (2 * (1 + ν - q) / (2 - q)) * (H_ν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
    ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q))
/-- Definitional unfolding of `Papers.arxiv_2401_10624.holderOracleLip`. -/
theorem holderOracleLip_def (H_ν ν q δ : ℝ) :
    holderOracleLip H_ν ν q δ =
      (2 * (1 + ν - q) / (2 - q)) * (H_ν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
        ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q)) := rfl
/-- Un-doubled constant
`((1 + ν - q) / (2 - q)) * (H_ν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
  ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q))` printed without the leading factor of `2`. -/
def paperHolderOracleLip (H_ν ν q δ : ℝ) : ℝ :=
  ((1 + ν - q) / (2 - q)) * (H_ν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
    ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q))
/-- Definitional unfolding of `Papers.arxiv_2401_10624.paperHolderOracleLip`. -/
theorem paperHolderOracleLip_def (H_ν ν q δ : ℝ) :
    paperHolderOracleLip H_ν ν q δ =
      ((1 + ν - q) / (2 - q)) * (H_ν / (1 + ν)) ^ ((2 - q) / (1 + ν - q)) *
        ((1 - ν) / (δ * (2 - q))) ^ ((1 - ν) / (1 + ν - q)) := rfl
/-- Exact factor-of-`2` relation `holderOracleLip H_ν ν q δ = 2 * paperHolderOracleLip H_ν ν q δ`.
-/
theorem holderOracleLip_eq_two_mul_paperHolderOracleLip (H_ν ν q δ : ℝ) :
    holderOracleLip H_ν ν q δ = 2 * paperHolderOracleLip H_ν ν q δ := by
  rw [holderOracleLip_def, paperHolderOracleLip_def]; ring
/-- Nonnegativity of `holderOracleLip H_ν ν q δ` for `0 ≤ H_ν`, `0 ≤ ν ≤ 1`, `q < 1 + ν`, and
`0 ≤ δ`. -/
theorem holderOracleLip_nonneg {H_ν ν q δ : ℝ} (hH : 0 ≤ H_ν) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hq : q < 1 + ν) (hδ : 0 ≤ δ) : 0 ≤ holderOracleLip H_ν ν q δ := by
  rw [holderOracleLip_def]
  have h1ν : 0 < 1 + ν := by linarith
  have h1νq : 0 < 1 + ν - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  have h1mν : 0 ≤ 1 - ν := by linarith
  exact mul_nonneg
    (mul_nonneg (div_nonneg (by positivity) h2q.le) (Real.rpow_nonneg (div_nonneg hH h1ν.le) _))
    (Real.rpow_nonneg (div_nonneg h1mν (mul_nonneg hδ h2q.le)) _)
/-- At `ν = 1` and `q < 2`, `holderOracleLip H_ν 1 q δ` simplifies to `H_ν`. -/
@[simp, grind =]
theorem holderOracleLip_nu_one (H_ν : ℝ) {q : ℝ} (hq : q < 2) (δ : ℝ) :
    holderOracleLip H_ν 1 q δ = H_ν := by
  have h2q : 2 - q ≠ 0 := (sub_pos.2 hq).ne'
  rw [holderOracleLip_def, show (1 : ℝ) + 1 - q = 2 - q by ring, show (1 : ℝ) + 1 = 2 by norm_num,
    sub_self, zero_div, zero_div, Real.rpow_zero, mul_one, div_self h2q, Real.rpow_one]
  field_simp [h2q]

/-- **Weighted AM–GM radial Hölder-to-degree-`q` upper bound:** for `0 ≤ H_ν`, `0 ≤ ν ≤ 1`,
`q < 1 + ν`, `0 < δ`, and `0 ≤ r`,
`(H_ν / (1 + ν)) * r ^ (1 + ν) ≤ (holderOracleLip H_ν ν q δ / 2) * r ^ 2 + δ * r ^ q`. -/
theorem holder_rpow_le_quad_add_rpow {H_ν ν q δ r : ℝ} (hH : 0 ≤ H_ν) (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) (hq : q < 1 + ν) (hδ : 0 < δ) (hr : 0 ≤ r) :
    (H_ν / (1 + ν)) * r ^ (1 + ν) ≤ (holderOracleLip H_ν ν q δ / 2) * r ^ 2 + δ * r ^ q := by
  have h1ν : 0 < 1 + ν := by linarith
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [Real.zero_rpow h1ν.ne', mul_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    exact mul_nonneg hδ.le (Real.rpow_nonneg le_rfl q)
  rcases hH.eq_or_lt with rfl | hH_pos
  · rw [zero_div, zero_mul]
    exact add_nonneg
      (mul_nonneg (div_nonneg (holderOracleLip_nonneg le_rfl hν0 hν1 hq hδ.le) zero_le_two)
        (sq_nonneg r))
      (mul_nonneg hδ.le (Real.rpow_nonneg hr_pos.le q))
  rcases hν1.eq_or_lt with rfl | hν_lt
  · have hq2 : q < 2 := by linarith
    rw [holderOracleLip_nu_one H_ν hq2 δ, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    linarith [mul_nonneg hδ.le (Real.rpow_nonneg hr_pos.le q)]
  · have h1νq : 0 < 1 + ν - q := by linarith
    have h2q : 0 < 2 - q := by linarith
    have h1mν : 0 < 1 - ν := by linarith
    let w₁ : ℝ := (1 + ν - q) / (2 - q); let w₂ : ℝ := (1 - ν) / (2 - q)
    have hw₁ : 0 < w₁ := div_pos h1νq h2q; have hw₂ : 0 < w₂ := div_pos h1mν h2q
    have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [h2q.ne']; ring
    let b₁ : ℝ := H_ν / (1 + ν); let b₂ : ℝ := (1 - ν) / (δ * (2 - q))
    have hb₁ : 0 < b₁ := div_pos hH_pos h1ν; have hb₂ : 0 < b₂ := div_pos h1mν (mul_pos hδ h2q)
    let A : ℝ := b₁ ^ ((2 - q) / (1 + ν - q)) * b₂ ^ ((1 - ν) / (1 + ν - q))
    have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hb₁ _) (Real.rpow_pos_of_pos hb₂ _)
    let p₁ : ℝ := A * r ^ 2; let p₂ : ℝ := (δ / w₂) * r ^ q
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
      (mul_nonneg hA.le (sq_nonneg r))
      (mul_nonneg (div_pos hδ hw₂).le (Real.rpow_nonneg hr_pos.le q)) hw_sum
    have hA_pow : A ^ w₁ = b₁ * b₂ ^ w₂ := by
      dsimp [A, w₁, w₂]
      rw [Real.mul_rpow (Real.rpow_nonneg hb₁.le _) (Real.rpow_nonneg hb₂.le _),
        ← Real.rpow_mul hb₁.le, ← Real.rpow_mul hb₂.le,
        show (2 - q) / (1 + ν - q) * ((1 + ν - q) / (2 - q)) = 1 by
          field_simp [h1νq.ne', h2q.ne'],
        show (1 - ν) / (1 + ν - q) * ((1 + ν - q) / (2 - q)) = (1 - ν) / (2 - q) by
          field_simp [h1νq.ne', h2q.ne'],
        Real.rpow_one]
    have hp₁_pow : p₁ ^ w₁ = b₁ * b₂ ^ w₂ * r ^ (2 * w₁) := by
      dsimp [p₁]; rw [Real.mul_rpow hA.le (sq_nonneg r), hA_pow, ← Real.rpow_two,
        ← Real.rpow_mul hr_pos.le, mul_assoc]
    have hp₂_pow : p₂ ^ w₂ = (δ / w₂) ^ w₂ * r ^ (q * w₂) := by
      dsimp [p₂]; rw [Real.mul_rpow (div_pos hδ hw₂).le (Real.rpow_nonneg hr_pos.le q),
        ← Real.rpow_mul hr_pos.le]
    have hb₂_cancel : b₂ ^ w₂ * (δ / w₂) ^ w₂ = 1 := by
      rw [← Real.mul_rpow hb₂.le (div_pos hδ hw₂).le,
        show b₂ * (δ / w₂) = 1 by dsimp [b₂, w₂]; field_simp [h1mν.ne', hδ.ne', h2q.ne'],
        Real.one_rpow]
    have hexp : 2 * w₁ + q * w₂ = 1 + ν := by dsimp [w₁, w₂]; field_simp [h2q.ne']; ring
    have hlhs : p₁ ^ w₁ * p₂ ^ w₂ = (H_ν / (1 + ν)) * r ^ (1 + ν) := by
      rw [hp₁_pow, hp₂_pow,
        show b₁ * b₂ ^ w₂ * r ^ (2 * w₁) * ((δ / w₂) ^ w₂ * r ^ (q * w₂)) =
          b₁ * (b₂ ^ w₂ * (δ / w₂) ^ w₂) * (r ^ (2 * w₁) * r ^ (q * w₂)) by ring,
        hb₂_cancel, mul_one, ← Real.rpow_add hr_pos, hexp]
    have hrhs : w₁ * p₁ + w₂ * p₂ = (holderOracleLip H_ν ν q δ / 2) * r ^ 2 + δ * r ^ q := by
      have hL_eq : holderOracleLip H_ν ν q δ / 2 = w₁ * A := by
        dsimp [holderOracleLip, w₁, A, b₁, b₂]; ring
      have hw₂_eq : w₂ * p₂ = δ * r ^ q := by dsimp [p₂]; field_simp [hw₂.ne']
      rw [hL_eq, hw₂_eq]; dsimp [p₁]; ring
    rwa [hlhs, hrhs] at hamgm

end HolderOracleScale
section HolderGradOracle
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Inexact oracle of degree `q` from `HasHolderGradOn`:** on a convex subset `S` of `H`, if
`(F, gradF)` satisfies `HasHolderGradOn ν H_ν F gradF S`, `0 ≤ q < 1 + ν`, and `0 < δ`, then
`gradF` is a `(δ, holderOracleLip H_ν ν q δ)`-oracle of degree `q` for `F` on `S`. -/
theorem isInexactOracleOfDegree_of_hasHolderGradOn {F : H → ℝ} {gradF : H → H} {S : Set H}
    {H_ν ν q δ : ℝ} (hS : Convex ℝ S) (hhg : HasHolderGradOn ν H_ν F gradF S)
    (hq0 : 0 ≤ q) (hq : q < 1 + ν) (hδ : 0 < δ) :
    IsInexactOracleOfDegree F S δ (holderOracleLip H_ν ν q δ) q gradF := by
  refine isInexactOracleOfDegree_iff.2
    ⟨hδ.le, holderOracleLip_nonneg hhg.nonneg hhg.nu_nonneg hhg.nu_le_one hq hδ.le,
      hq0, by linarith [hhg.nu_le_one], fun y hy x hx ↦ ?_⟩
  have hcurv := (hhg.hasHolderCurvatureOn hS).apply_le hy hx; rw [norm_sub_rev y x] at hcurv
  linarith [holder_rpow_le_quad_add_rpow hhg.nonneg hhg.nu_nonneg hhg.nu_le_one hq hδ
    (norm_nonneg (x - y))]
/-- **Convex inexact oracle of degree `q` from `HasHolderGradOn`:** if `F` is convex on `S`,
`(F, gradF)` satisfies `HasHolderGradOn ν H_ν F gradF S`, `0 ≤ q < 1 + ν`, and `0 < δ`, then
`gradF` is a convex `(δ, holderOracleLip H_ν ν q δ)`-oracle of degree `q` for `F` on `S`. -/
theorem isConvexInexactOracleOfDegree_of_hasHolderGradOn {F : H → ℝ} {gradF : H → H} {S : Set H}
    {H_ν ν q δ : ℝ} (hconv : ConvexOn ℝ S F) (hhg : HasHolderGradOn ν H_ν F gradF S)
    (hq0 : 0 ≤ q) (hq : q < 1 + ν) (hδ : 0 < δ) :
    IsConvexInexactOracleOfDegree F S δ (holderOracleLip H_ν ν q δ) q gradF := by
  have hinex := isInexactOracleOfDegree_of_hasHolderGradOn hconv.1 hhg hq0 hq hδ
  refine isConvexInexactOracleOfDegree_iff.2
    ⟨hinex.δ_nonneg, hinex.L_nonneg, hinex.q_nonneg, hinex.q_lt_two, fun y hy x hx ↦
      ⟨?_, hinex.upper_bound hy hx⟩⟩
  have hlow := (strongConvexOn_zero.2 hconv).add_add_le_of_hasFDerivWithinAt hy hx
    (hhg.hasFDerivAt hy).hasFDerivWithinAt
  simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at hlow; linarith
end HolderGradOracle

section HolderLimitingSubdiff
/-- Whenever `0 < ν` and the primal limiting subdifferential of `z ↦ (F z : EReal)` satisfies a
pairwise `(ν, H_ν)`-Hölder bound on `S`, the limiting subdifferential at every `x ∈ S` collapses to
the singleton `{g x}`. -/
theorem innerLimitingSubdiff_eq_singleton_of_holder {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → ℝ} {g : H → H} {S : Set H} {H_ν ν : ℝ} (hν : 0 < ν)
    (hg : ∀ z ∈ S, g z ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) z)
    (hhold : ∀ x ∈ S, ∀ y ∈ S,
      ∀ gx ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x,
      ∀ gy ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) y,
      ‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν) {x : H} (hx : x ∈ S) :
    VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x = {g x} := by
  refine Subset.antisymm (fun gx hgx ↦ ?_) (singleton_subset_iff.2 (hg x hx))
  have h0 := hhold x hx x hx gx hgx (g x) (hg x hx)
  rw [sub_self, norm_zero, Real.zero_rpow hν.ne', mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
  exact mem_singleton_iff.2 h0
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma riemann_right_rpow_sum_le {ν : ℝ} (hν0 : 0 ≤ ν) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, (1 / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) / N) ^ ν ≤
      (((N + 1 : ℕ) : ℝ) / N) ^ (1 + ν) / (1 + ν) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1ν_pos : 0 < 1 + ν := by linarith
  let Φ : ℝ → ℝ := fun t ↦ t ^ (1 + ν) / (1 + ν)
  have hstep : ∀ k ∈ Finset.range N,
      (1 / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) / N) ^ ν ≤
        Φ (((k + 2 : ℕ) : ℝ) / N) - Φ (((k + 1 : ℕ) : ℝ) / N) := by
    intro k _
    set a : ℝ := ((k + 1 : ℕ) : ℝ) / N; set b : ℝ := ((k + 2 : ℕ) : ℝ) / N
    have ha_pos : 0 < a := div_pos (by positivity) hN_pos
    have hab : a < b := by
      dsimp [a, b]; rw [div_lt_div_iff_of_pos_right hN_pos]; exact_mod_cast Nat.lt_succ_self (k + 1)
    have hba : b - a = 1 / (N : ℝ) := by dsimp [a, b]; push_cast; ring
    have hderiv : ∀ t ∈ Icc a b, HasDerivAt Φ (t ^ ν) t := fun t ht ↦ by
      have hd := (Real.hasDerivAt_rpow_const (x := t) (p := 1 + ν)
        (Or.inl (ha_pos.trans_le ht.1).ne')).div_const (1 + ν)
      rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ h1ν_pos.ne'] at hd
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun t ↦ t ^ ν) hab
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    have hac : a ^ ν ≤ c ^ ν := Real.rpow_le_rpow ha_pos.le hc.1.le hν0
    rw [hba, eq_div_iff (one_div_pos.2 hN_pos).ne'] at hslope
    nlinarith [one_div_pos.2 hN_pos]
  calc
    ∑ k ∈ Finset.range N, (1 / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) / N) ^ ν
      ≤ ∑ k ∈ Finset.range N, (Φ (((k + 2 : ℕ) : ℝ) / N) - Φ (((k + 1 : ℕ) : ℝ) / N)) :=
        Finset.sum_le_sum hstep
    _ = Φ (((N + 1 : ℕ) : ℝ) / N) - Φ (((0 + 1 : ℕ) : ℝ) / N) :=
        Finset.sum_range_sub (fun j ↦ Φ (((j + 1 : ℕ) : ℝ) / N)) N
    _ ≤ Φ (((N + 1 : ℕ) : ℝ) / N) := by
        linarith [div_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ ((0 + 1 : ℕ) : ℝ) / N)
          (1 + ν)) h1ν_pos.le]

/-- **Fractional `(1 + ν)`-power upper bound from Hölder limiting subdifferentials:** on a convex
subset `S` of a finite-dimensional real inner product space `H`, if `F : H → ℝ` is locally
Lipschitz, `0 ≤ H_ν`, `0 ≤ ν`, `g z ∈ innerLimitingSubdiff (fun w ↦ (F w : EReal)) z` for all
`z ∈ S`, and all limiting subgradients on `S` satisfy `‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν`, then
`F x - F y - ⟪g y, x - y⟫_ℝ ≤ (H_ν / (1 + ν)) * ‖x - y‖ ^ (1 + ν)` for all `x, y ∈ S`. -/
theorem sub_sub_inner_le_of_holder_innerLimitingSubdiff {F : H → ℝ} {g : H → H} {S : Set H}
    {H_ν ν : ℝ} (hS : Convex ℝ S) (hFlip : LocallyLipschitz F) (hH : 0 ≤ H_ν) (hν0 : 0 ≤ ν)
    (hg : ∀ z ∈ S, g z ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) z)
    (hhold : ∀ x ∈ S, ∀ y ∈ S,
      ∀ gx ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x,
      ∀ gy ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) y,
      ‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν) {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    F x - F y - ⟪g y, x - y⟫_ℝ ≤ (H_ν / (1 + ν)) * ‖x - y‖ ^ (1 + ν) := by
  have h1ν : 0 < 1 + ν := by linarith
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow h1ν.ne']
  have hlipAt : ∀ z : H, VariationalAnalysis.IsLocallyLipschitzAt F z :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hFlip
  have hclarke_hold : ∀ z ∈ S, ∀ gz ∈ VariationalAnalysis.clarkeGradSubdiff F z,
      ‖gz - g y‖ ≤ H_ν * ‖y - z‖ ^ ν := by
    intro z hz gz hgz
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hlipAt z)] at hgz
    have hsub : VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) z ⊆
        Metric.closedBall (g y) (H_ν * ‖y - z‖ ^ ν) := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hhold z hz y hy w hw (g y) (hg y hy)
    have hmem := convexHull_min hsub (convex_closedBall (g y) _) hgz
    rwa [Metric.mem_closedBall, dist_eq_norm] at hmem
  have hN_bound : ∀ m : ℕ, F x - F y - ⟪g y, x - y⟫_ℝ ≤ (H_ν * ‖x - y‖ ^ (1 + ν)) *
      (((((m + 1) + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 + ν) / (1 + ν)) := by
    intro m
    let N : ℕ := m + 1; have hN_pos : 0 < N := Nat.succ_pos m
    have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    let p : ℕ → H := fun k ↦ y + ((k : ℝ) / N) • (x - y)
    have hp_sub : ∀ k : ℕ, p (k + 1) - p k = (1 / (N : ℝ)) • (x - y) := fun k ↦ by
      dsimp [p]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
    have hp_mem : ∀ k ≤ N, p k ∈ S := fun k hk ↦
      hS.add_smul_sub_mem hy hx ⟨div_nonneg (Nat.cast_nonneg k) hN_rpos.le,
        (div_le_one hN_rpos).2 (by exact_mod_cast hk)⟩
    have hstep : ∀ k ∈ Finset.range N,
        (F (p (k + 1)) - F (p k)) - (1 / (N : ℝ)) * ⟪g y, x - y⟫_ℝ ≤
          (H_ν * ‖x - y‖ ^ (1 + ν)) * ((1 / (N : ℝ)) * (((k + 1 : ℕ) : ℝ) / N) ^ ν) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.1 hk
      have hpk_ne : p k ≠ p (k + 1) := fun heq ↦ hxy <| sub_eq_zero.1 <|
        (smul_eq_zero.1 (hp_sub k ▸ sub_eq_zero.2 heq.symm)).resolve_left
          (one_div_pos.2 hN_rpos).ne'
      obtain ⟨z, hz_seg, gz, hgz, hmvt⟩ :=
        VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq hpk_ne
          fun w _ ↦ hlipAt w
      have hzS : z ∈ S :=
        hS.openSegment_subset (hp_mem k hk_lt.le) (hp_mem (k + 1) hk_lt) hz_seg
      rw [openSegment_eq_image'] at hz_seg; obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz_seg
      have hyz_norm : ‖y - (p k + θ • (p (k + 1) - p k))‖ ≤
          (((k + 1 : ℕ) : ℝ) / N) * ‖x - y‖ := by
        have hvec : p k + θ • (p (k + 1) - p k) - y = (((k : ℝ) + θ) / N) • (x - y) := by
          rw [hp_sub]; dsimp [p]; rw [add_assoc, add_sub_cancel_left, smul_smul, ← add_smul]
          congr 1; ring
        have hle_t : ((k : ℝ) + θ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
          rw [div_le_div_iff_of_pos_right hN_rpos]; push_cast; linarith
        rw [norm_sub_rev, hvec, norm_smul,
          Real.norm_of_nonneg (div_nonneg (by positivity) hN_rpos.le)]
        exact mul_le_mul_of_nonneg_right hle_t (norm_nonneg _)
      have hyz_rpow : ‖y - (p k + θ • (p (k + 1) - p k))‖ ^ ν ≤
          (((k + 1 : ℕ) : ℝ) / N) ^ ν * ‖x - y‖ ^ ν :=
        (Real.rpow_le_rpow (norm_nonneg _) hyz_norm hν0).trans_eq
          (Real.mul_rpow (by positivity) (norm_nonneg _))
      have hgz_bd : ‖gz - g y‖ ≤ H_ν * (((k + 1 : ℕ) : ℝ) / N) ^ ν * ‖x - y‖ ^ ν :=
        (hclarke_hold _ hzS gz hgz).trans
          ((mul_le_mul_of_nonneg_left hyz_rpow hH).trans_eq (by ring))
      rw [hp_sub, inner_smul_right] at hmvt
      have hpow : ‖x - y‖ ^ ν * ‖x - y‖ = ‖x - y‖ ^ (1 + ν) := by
        rw [add_comm (1 : ℝ) ν, Real.rpow_add (norm_pos_iff.2 (sub_ne_zero.2 hxy)), Real.rpow_one]
      have hcs : ⟪gz - g y, x - y⟫_ℝ ≤ H_ν * ‖x - y‖ ^ (1 + ν) * (((k + 1 : ℕ) : ℝ) / N) ^ ν :=
        ((real_inner_le_norm (gz - g y) (x - y)).trans
          (mul_le_mul_of_nonneg_right hgz_bd (norm_nonneg _))).trans_eq (by rw [← hpow]; ring)
      rw [show (F (p (k + 1)) - F (p k)) - (1 / (N : ℝ)) * ⟪g y, x - y⟫_ℝ =
          (1 / (N : ℝ)) * ⟪gz - g y, x - y⟫_ℝ by rw [hmvt, inner_sub_left]; ring]
      exact (mul_le_mul_of_nonneg_left hcs (one_div_pos.2 hN_rpos).le).trans_eq (by ring)
    have htel : F x - F y - ⟪g y, x - y⟫_ℝ =
        ∑ k ∈ Finset.range N, ((F (p (k + 1)) - F (p k)) - (1 / (N : ℝ)) * ⟪g y, x - y⟫_ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ F (p k)) N, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have hpN : p N = x := by dsimp [p]; rw [div_self hN_rpos.ne', one_smul, add_sub_cancel]
      rw [show p 0 = y by simp [p], hpN]; field_simp [hN_rpos.ne']
    rw [htel]; refine (Finset.sum_le_sum hstep).trans ?_; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (riemann_right_rpow_sum_le hν0 hN_pos)
      (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _))
  have hrat : Tendsto (fun m : ℕ ↦ (((m + 1) + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    rw [show (fun m : ℕ ↦ (((m + 1) + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        fun m : ℕ ↦ 1 + 1 / ((m : ℝ) + 1) from funext fun m ↦ by
      have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hm]]
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc : ContinuousAt
      (fun s : ℝ ↦ (H_ν * ‖x - y‖ ^ (1 + ν)) * (s ^ (1 + ν) / (1 + ν))) 1 :=
    continuousAt_const.mul ((Real.continuousAt_rpow_const 1 (1 + ν)
      (Or.inl one_ne_zero)).div_const (1 + ν))
  have hlim : Tendsto
      (fun m : ℕ ↦ (H_ν * ‖x - y‖ ^ (1 + ν)) *
        (((((m + 1) + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 + ν) / (1 + ν)))
      atTop (𝓝 ((H_ν / (1 + ν)) * ‖x - y‖ ^ (1 + ν))) := by
    simpa only [Function.comp_def, Real.one_rpow,
      show (H_ν * ‖x - y‖ ^ (1 + ν)) * (1 / (1 + ν)) = (H_ν / (1 + ν)) * ‖x - y‖ ^ (1 + ν) by ring]
      using hc.tendsto.comp hrat
  exact ge_of_tendsto' hlim hN_bound

/-- **Inexact oracle of degree `q` from Hölder limiting subdifferentials:** on a convex subset `S`
of a finite-dimensional real inner product space `H`, if `F` is locally Lipschitz, `0 ≤ H_ν`,
`0 ≤ ν ≤ 1`, `0 ≤ q < 1 + ν`, `0 < δ`, `g z ∈ innerLimitingSubdiff (fun w ↦ (F w : EReal)) z` on
`S`, and all limiting subgradients on `S` satisfy `‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν`, then `g` is a
`(δ, holderOracleLip H_ν ν q δ)`-oracle of degree `q` for `F` on `S`. -/
theorem isInexactOracleOfDegree_of_holder_innerLimitingSubdiff {F : H → ℝ} {g : H → H}
    {S : Set H} {H_ν ν q δ : ℝ} (hS : Convex ℝ S) (hFlip : LocallyLipschitz F)
    (hH : 0 ≤ H_ν) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hq0 : 0 ≤ q) (hq : q < 1 + ν) (hδ : 0 < δ)
    (hg : ∀ z ∈ S, g z ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) z)
    (hhold : ∀ x ∈ S, ∀ y ∈ S,
      ∀ gx ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x,
      ∀ gy ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) y,
      ‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν) :
    IsInexactOracleOfDegree F S δ (holderOracleLip H_ν ν q δ) q g := by
  refine isInexactOracleOfDegree_iff.2 ⟨hδ.le, holderOracleLip_nonneg hH hν0 hν1 hq hδ.le,
    hq0, by linarith, fun y hy x hx ↦ ?_⟩
  have hcurv := sub_sub_inner_le_of_holder_innerLimitingSubdiff hS hFlip hH hν0 hg hhold hx hy
  linarith [holder_rpow_le_quad_add_rpow hH hν0 hν1 hq hδ (norm_nonneg (x - y))]

/-- **Convex inexact oracle of degree `q` from Hölder limiting subdifferentials:** when `F` is
globally convex (`ConvexOn ℝ Set.univ F`) on finite-dimensional `H` and satisfies the Hölder
limiting-subdifferential hypotheses on convex `S`, `g` is a convex
`(δ, holderOracleLip H_ν ν q δ)`-oracle of degree `q` for `F` on `S`. -/
theorem isConvexInexactOracleOfDegree_of_holder_innerLimitingSubdiff {F : H → ℝ} {g : H → H}
    {S : Set H} {H_ν ν q δ : ℝ} (hFconv : ConvexOn ℝ Set.univ F) (hS : Convex ℝ S)
    (hH : 0 ≤ H_ν) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hq0 : 0 ≤ q) (hq : q < 1 + ν) (hδ : 0 < δ)
    (hg : ∀ z ∈ S, g z ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) z)
    (hhold : ∀ x ∈ S, ∀ y ∈ S,
      ∀ gx ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x,
      ∀ gy ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) y,
      ‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν) :
    IsConvexInexactOracleOfDegree F S δ (holderOracleLip H_ν ν q δ) q g := by
  have hinex := isInexactOracleOfDegree_of_holder_innerLimitingSubdiff hS hFconv.locallyLipschitz
    hH hν0 hν1 hq0 hq hδ hg hhold
  have hepi : Convex ℝ {p : H × ℝ | (F p.1 : EReal) ≤ p.2} := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have hc : F (a • p₁.1 + b • p₂.1) ≤ a * F p₁.1 + b * F p₂.1 := by
      simpa only [smul_eq_mul] using hFconv.2 (mem_univ _) (mem_univ _) ha hb hab
    exact hc.trans
      (add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb))
  refine isConvexInexactOracleOfDegree_iff.2
    ⟨hinex.δ_nonneg, hinex.L_nonneg, hinex.q_nonneg, hinex.q_lt_two, fun y hy x hx ↦
      ⟨?_, hinex.upper_bound hy hx⟩⟩
  have hsub := hg y hy
  rw [innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph hepi y,
    TauCeti.mem_subdifferential_coe_iff] at hsub
  have hle := hsub x; rw [innerₗ_apply_apply, real_inner_comm] at hle; linarith

/-- **Automatic Fréchet differentiability for `0 < ν` on `Set.univ`:** if `F : H → ℝ` is locally
Lipschitz on finite-dimensional `H`, `0 ≤ H_ν`, `0 < ν`, `g x ∈ innerLimitingSubdiff F x` for all
`x`, and all limiting subgradients satisfy `‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν`, then `F` has Fréchet
derivative `innerSL ℝ (g x)` at every `x : H`. -/
theorem hasFDerivAt_of_holder_innerLimitingSubdiff_univ {F : H → ℝ} {g : H → H} {H_ν ν : ℝ}
    (hFlip : LocallyLipschitz F) (hH : 0 ≤ H_ν) (hν : 0 < ν)
    (hg : ∀ x : H, g x ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x)
    (hhold : ∀ x y : H,
      ∀ gx ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x,
      ∀ gy ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) y,
      ‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν) (x : H) :
    HasFDerivAt F (innerSL ℝ (g x)) x := by
  have h1ν : 0 < 1 + ν := by linarith
  let C : ℝ := H_ν / (1 + ν) + H_ν
  have hbd : ∀ y : H, |F y - F x - ⟪g x, y - x⟫_ℝ| ≤ C * ‖y - x‖ ^ ν * ‖y - x‖ := by
    intro y
    have hup := sub_sub_inner_le_of_holder_innerLimitingSubdiff convex_univ hFlip hH hν.le
      (fun z _ ↦ hg z) (fun u _ v _ ↦ hhold u v) (mem_univ y) (mem_univ x)
    have hrev := sub_sub_inner_le_of_holder_innerLimitingSubdiff convex_univ hFlip hH hν.le
      (fun z _ ↦ hg z) (fun u _ v _ ↦ hhold u v) (mem_univ x) (mem_univ y)
    rw [norm_sub_rev x y] at hrev
    have hcs : ⟪g x - g y, y - x⟫_ℝ ≤ H_ν * ‖y - x‖ ^ ν * ‖y - x‖ :=
      (real_inner_le_norm (g x - g y) (y - x)).trans
        (mul_le_mul_of_nonneg_right (hhold x y (g x) (hg x) (g y) (hg y)) (norm_nonneg _))
    have hrpow : ‖y - x‖ ^ (1 + ν) = ‖y - x‖ ^ ν * ‖y - x‖ := by
      rcases (norm_nonneg (y - x)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow h1ν.ne', mul_zero]
      · rw [add_comm (1 : ℝ) ν, Real.rpow_add hpos, Real.rpow_one]
    rw [hrpow] at hup hrev
    have hneg : -(F y - F x - ⟪g x, y - x⟫_ℝ) =
        (F x - F y - ⟪g y, x - y⟫_ℝ) + ⟪g x - g y, y - x⟫_ℝ := by
      rw [inner_sub_left, show x - y = -(y - x) by abel, inner_neg_right]; ring
    refine abs_le.2 ⟨by dsimp [C]; linarith, ?_⟩
    dsimp [C]
    linarith [mul_nonneg hH (mul_nonneg (Real.rpow_nonneg (norm_nonneg (y - x)) ν)
      (norm_nonneg (y - x)))]
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  have hlim : Tendsto (fun y : H ↦ C * ‖y - x‖ ^ ν) (𝓝 x) (𝓝 0) := by
    have hn : Tendsto (fun y : H ↦ ‖y - x‖) (𝓝 x) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id (x := 𝓝 x))
    have hr : Tendsto (fun y : H ↦ ‖y - x‖ ^ ν) (𝓝 x) (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hν.ne'] using
        (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).tendsto.comp hn
    simpa only [mul_zero] using hr.const_mul C
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with y hy
  rw [Real.norm_eq_abs, innerSL_apply_apply]
  exact (hbd y).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))
/-- Under the global Hölder limiting-subdifferential condition with `0 < ν` on finite-dimensional
`H`, `F` is everywhere Fréchet differentiable (`Differentiable ℝ F`). -/
theorem differentiable_of_holder_innerLimitingSubdiff_univ {F : H → ℝ} {g : H → H} {H_ν ν : ℝ}
    (hFlip : LocallyLipschitz F) (hH : 0 ≤ H_ν) (hν : 0 < ν)
    (hg : ∀ x : H, g x ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x)
    (hhold : ∀ x y : H,
      ∀ gx ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) x,
      ∀ gy ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (F w : EReal)) y,
      ‖gx - gy‖ ≤ H_ν * ‖y - x‖ ^ ν) : Differentiable ℝ F :=
  fun x ↦ (hasFDerivAt_of_holder_innerLimitingSubdiff_univ hFlip hH hν hg hhold x).differentiableAt
end HolderLimitingSubdiff
/-! ### Counterexample to `paperHolderOracleLip` and sharpness of `holderOracleLip` -/
section PaperConstantCounterexample

/-- **Counterexample to `paperHolderOracleLip` and sharpness of `holderOracleLip`:** on
`EuclideanSpace ℝ (Fin 1)`, let `F(x) = max (x 0) 0 ^ (3 / 2)`, `h = 0`, `ν = 1 / 2`,
`H_ν = 3 / 2`, `q = 0`, `δ = 1 / 4`, and
`g(x) = EuclideanSpace.single 0 ((3 / 2) * max (x 0) 0 ^ (1 / 2))`. Then `F` is convex, `C¹`,
locally Lipschitz, nonnegative, and satisfies `HasHolderGradOn (1 / 2) (3 / 2) F g Set.univ` and
all `(1 / 2, 3 / 2)`-Hölder limiting-subdifferential hypotheses; `g` is a convex
`(1 / 4, holderOracleLip (3 / 2) (1 / 2) 0 (1 / 4))`-oracle of degree `0` on `{x | h x ≠ ⊤}`, yet
fails `IsInexactOracleOfDegree` with `paperHolderOracleLip (3 / 2) (1 / 2) 0 (1 / 4)`. -/
theorem not_isInexactOracleOfDegree_paperHolderOracleLip_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max (x 0) 0 ^ (3 / 2 : ℝ)
    let h : EuclideanSpace ℝ (Fin 1) → EReal := 0
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ EuclideanSpace.single 0 ((3 / 2 : ℝ) * max (x 0) 0 ^ (1 / 2 : ℝ))
    ConvexOn ℝ Set.univ F ∧ ContDiff ℝ 1 F ∧ (∀ x, HasFDerivAt F (innerSL ℝ (g x)) x) ∧
      LocallyLipschitz F ∧ (∀ x, 0 ≤ F x) ∧ HasHolderGradOn (1 / 2) (3 / 2) F g Set.univ ∧
      (∀ x, VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (F z : EReal)) x = {g x}) ∧
      (∀ x y, ∀ gx ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (F z : EReal)) x,
        ∀ gy ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (F z : EReal)) y,
        ‖gx - gy‖ ≤ (3 / 2 : ℝ) * ‖y - x‖ ^ (1 / 2 : ℝ)) ∧
      IsConvexInexactOracleOfDegree F {x | h x ≠ ⊤} (1 / 4)
        (holderOracleLip (3 / 2) (1 / 2) 0 (1 / 4)) 0 g ∧
      ¬ IsInexactOracleOfDegree F {x | h x ≠ ⊤} (1 / 4)
        (paperHolderOracleLip (3 / 2) (1 / 2) 0 (1 / 4)) 0 g := by
  intro F h g
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪e₀, x⟫_ℝ = x 0 := fun x ↦ by
    simp [e₀, PiLp.inner_apply]
  have hF_eq : F = fun x ↦ ((3 / 2 : ℝ) / (1 + (1 / 2 : ℝ))) *
      (max 0 ⟪e₀, x⟫_ℝ) ^ (1 + (1 / 2 : ℝ)) := by
    funext x; dsimp [F]; rw [he₀_inner x, max_comm]; norm_num
  have hg_eq : g = fun x ↦ ((3 / 2 : ℝ) * (max 0 ⟪e₀, x⟫_ℝ) ^ (1 / 2 : ℝ)) • e₀ := by
    funext x; ext i; fin_cases i; simp [g, e₀, he₀_inner x, max_comm]
  have hhg : HasHolderGradOn (1 / 2) (3 / 2) F g Set.univ := by
    rw [hF_eq, hg_eq]
    exact hasHolderGradOn_max_inner_rpow (by norm_num) (by norm_num) (by norm_num) he₀_norm
  have hderiv : ∀ x, HasFDerivAt F (innerSL ℝ (g x)) x := fun x ↦ hhg.hasFDerivAt (mem_univ x)
  have hg_cont : Continuous g := continuousOn_univ.1 (hhg.continuousOn_grad (by norm_num))
  have hc1 : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.2
    ⟨fun x ↦ (hderiv x).differentiableAt, by
      rw [show fderiv ℝ F = fun x ↦ innerSL ℝ (g x) from funext fun x ↦ (hderiv x).fderiv]
      exact (innerSL ℝ).continuous.comp hg_cont⟩
  have hconv : ConvexOn ℝ Set.univ F := by
    have hmax_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ max (x 0) 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap.convexOn convex_univ).sup
        (convexOn_const 0 convex_univ)
    have hrpow_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) :=
      convexOn_rpow (by norm_num)
    exact ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ (Real.rpow_le_rpow (le_max_right _ _)
      (hmax_conv.2 (mem_univ x) (mem_univ y) ha hb hab) (by norm_num)).trans
      (hrpow_conv.2 (le_max_right _ _) (le_max_right _ _) ha hb hab)⟩
  have hFlip : LocallyLipschitz F := hconv.locallyLipschitz
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ Real.rpow_nonneg (le_max_right (x 0) 0) _
  have hsub_eq : ∀ x,
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (F z : EReal)) x = {g x} := fun x ↦ by
    have hclarke := HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt (x := x)
      (Eventually.of_forall hderiv) hg_cont.continuousAt
    have hconv_hull := VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
      (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hFlip x)
    have hsub : VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (F z : EReal)) x ⊆ {g x} := by
      have h1 := subset_convexHull ℝ
        (VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (F z : EReal)) x)
      rwa [← hconv_hull, hclarke] at h1
    refine Subset.antisymm hsub (singleton_subset_iff.2
      (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ x ?_))
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
      VariationalAnalysis.mem_frechetSubdiff_coe_iff]
    intro ε hε; filter_upwards [(hderiv x).isLittleO.bound hε] with y hy
    rw [Real.norm_eq_abs] at hy; linarith [(abs_le.1 hy).1]
  have hhold : ∀ x y, ∀ gx ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (F z : EReal)) x,
      ∀ gy ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (F z : EReal)) y,
      ‖gx - gy‖ ≤ (3 / 2 : ℝ) * ‖y - x‖ ^ (1 / 2 : ℝ) := fun x y gx hgx gy hgy ↦ by
    rw [hsub_eq x, mem_singleton_iff] at hgx; rw [hsub_eq y, mem_singleton_iff] at hgy
    rw [hgx, hgy, norm_sub_rev]; exact hhg.norm_sub_le (mem_univ x) (mem_univ y)
  have hdom : {x | h x ≠ ⊤} = Set.univ := by ext x; simp [h]
  have hvalid : IsConvexInexactOracleOfDegree F {x | h x ≠ ⊤} (1 / 4)
      (holderOracleLip (3 / 2) (1 / 2) 0 (1 / 4)) 0 g :=
    hdom ▸ isConvexInexactOracleOfDegree_of_hasHolderGradOn hconv hhg le_rfl (by norm_num)
      (by norm_num)
  have hnot : ¬ IsInexactOracleOfDegree F {x | h x ≠ ⊤} (1 / 4)
      (paperHolderOracleLip (3 / 2) (1 / 2) 0 (1 / 4)) 0 g := fun horacle ↦ by
    have hpaper_val : paperHolderOracleLip (3 / 2) (1 / 2) 0 (1 / 4) = 3 / 4 := by
      rw [paperHolderOracleLip_def, show ((3 / 2 : ℝ) / (1 + 1 / 2)) = 1 by norm_num, Real.one_rpow,
        show ((1 - (1 / 2 : ℝ)) / ((1 / 4) * (2 - 0))) = 1 by norm_num, Real.one_rpow]; norm_num
    have hub := horacle.upper_bound (y := 0) (x := e₀) (by simp [hdom]) (by simp [hdom])
    have hF0 : F 0 = 0 := by
      rw [hF_eq]; dsimp only
      rw [inner_zero_right, max_self, Real.zero_rpow (by norm_num), mul_zero]
    have hFe₀ : F e₀ = 1 := by
      have h1 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      rw [hF_eq]; dsimp only; rw [h1, max_eq_right zero_le_one, Real.one_rpow]; norm_num
    have hg0 : g 0 = 0 := by
      rw [hg_eq]; dsimp only
      rw [inner_zero_right, max_self, Real.zero_rpow (by norm_num), mul_zero, zero_smul]
    rw [hF0, hFe₀, hg0, inner_zero_left, add_zero, sub_zero, sub_zero, he₀_norm, one_pow,
      Real.one_rpow, hpaper_val] at hub
    norm_num at hub
  exact ⟨hconv, hc1, hderiv, hFlip, hF_nn, hhg, hsub_eq, hhold, hvalid, hnot⟩
end PaperConstantCounterexample
end Papers.arxiv_2401_10624
end

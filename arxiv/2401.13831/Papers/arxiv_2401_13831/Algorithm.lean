module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Simone Sagratella,
   Valerio Giuseppe Sasso, Vladimir Shikhman, "Scalarization via utility functions in
   multi-objective optimization", arXiv:2401.13831, https://arxiv.org/abs/2401.13831. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ClusterSet
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2401_13831.Defs
public import Papers.arxiv_2401_13831.Framework

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Algorithmic Developments for Utility-Function Scalarization

Formalization of Section 4 of Lampariello–Sagratella–Sasso–Shikhman
(`arXiv:2401.13831`): `C^1`/Lipschitz gradients on `slaterOpenSet`, `\label{th: algorithm
results}` (i)–(v), and
`\label{th:convergence}` under standard Lean axioms. (Algorithm 2,
and `\label{prop:problequiv}` are in `Papers/arxiv_2401_13831/AlgorithmSlater.lean`.)

## Main declarations

- Smoothness & Lipschitz gradient on `slaterOpenSet`:
  `Papers.arxiv_2401_13831.differentiableOn_scalarObj_toReal_slaterOpenSet`,
  `Papers.arxiv_2401_13831.differentiableAt_scalarObj_toReal_of_mem_slaterOpenSet`,
  `Papers.arxiv_2401_13831.contDiffOn_scalarObj_toReal_slaterOpenSet`,
  `Papers.arxiv_2401_13831.locallyLipschitzOn_gradient_scalarObj_slaterOpenSet`.
- Stationary Slater points & upper level sets:
  `Papers.arxiv_2401_13831.isSlaterPoint_of_gt_barrier`,
  `Papers.arxiv_2401_13831.isScalarOpt_of_stationary_of_isBarrier`,
  `Papers.arxiv_2401_13831.convex_scalarObj_upperLevelSet`.
- Algorithm 1 & properties (`\label{alg:one}`, `\label{th: algorithm results}` (i)–(v)):
  `Papers.arxiv_2401_13831.IsArmijoStep`, `Papers.arxiv_2401_13831.isArmijoStep_def`,
  `Papers.arxiv_2401_13831.isArmijoStep_iff`,
  `Papers.arxiv_2401_13831.isArmijoStep_iff_toReal`,
  `Papers.arxiv_2401_13831.lt_barrier_of_isArmijoStep`,
  `Papers.arxiv_2401_13831.IsAlgOneSeq`, `Papers.arxiv_2401_13831.isAlgOneSeq_def`,
  `Papers.arxiv_2401_13831.isAlgOneSeq_iff`,
  `Papers.arxiv_2401_13831.exists_armijo_stepsize_of_feasible_dir`,
  `Papers.arxiv_2401_13831.scalarObj_strict_above_barrier_of_algOneSeq`,
  `Papers.arxiv_2401_13831.isSlaterPoint_of_algOneSeq`,
  `Papers.arxiv_2401_13831.scalarObj_zero_le_of_algOneSeq`,
  `Papers.arxiv_2401_13831.tendsto_alpha_norm_sq_zero`,
  `Papers.arxiv_2401_13831.armijo_of_le_lipschitz_bound`,
  `Papers.arxiv_2401_13831.projectedGradDir_ascent`.
- Backtracking & convergence:
  `Papers.arxiv_2401_13831.IsBacktrackStep`, `Papers.arxiv_2401_13831.isBacktrackStep_def`,
  `Papers.arxiv_2401_13831.isBacktrackStep_iff`,
  `Papers.arxiv_2401_13831.exists_isBacktrackStep`,
  `Papers.arxiv_2401_13831.le_of_isBacktrackStep`,
  `Papers.arxiv_2401_13831.exists_projectedGrad_backtracking_seq`,
  `Papers.arxiv_2401_13831.clusterSet_nonempty_of_algOneSeq`,
  `Papers.arxiv_2401_13831.isScalarOpt_of_mem_clusterSet_projectedGrad`.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 4, lines 1195–1406):
  `\label{th: h concave}`, and `\label{th:convergence}`.

## Formalization Notes

- `\label{th: algorithm results}` (iv) requires `x k + α • d k ∈ K` when `α > 1` (automatic for
  projected gradient when `α ≤ 1`).
- `\label{th:convergence}` requires a uniform positive lower bound `∃ η₀ > 0, ∀ k, η₀ ≤ αBase k`
  on the backtracking reset stepsizes. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology
open scoped Gradient InnerProductSpace NNReal

/-! ### Smoothness and Lipschitz gradients on `slaterOpenSet` -/

section SmoothnessAndGradient

private lemma slaterOpenSet_mapsTo_posOrthant {E ι : Type*} (f : E → ι → ℝ) (a : ι → ℝ) :
    MapsTo (fun x ↦ a - f x) (slaterOpenSet f a) (posOrthant ι) := fun _ hx ↦
  mem_posOrthant_iff.mpr fun j ↦ sub_pos.mpr ((mem_slaterOpenSet_iff.mp hx) j)

/-- Differentiability of `fun x ↦ (scalarObj u a f x).toReal` on `slaterOpenSet f a`. -/
theorem differentiableOn_scalarObj_toReal_slaterOpenSet {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal}
    (hf : ∀ j, DifferentiableOn ℝ (fun x ↦ f x j) (slaterOpenSet f a))
    (hu : DifferentiableOn ℝ (fun y ↦ (u y).toReal) (posOrthant ι)) :
    DifferentiableOn ℝ (fun x ↦ (scalarObj u a f x).toReal) (slaterOpenSet f a) := by
  have : Fintype ι := Fintype.ofFinite ι
  simpa only [Function.comp_def, ← scalarObj_apply] using
    hu.comp ((differentiableOn_pi.mpr hf).const_sub a) (slaterOpenSet_mapsTo_posOrthant f a)

/-- Pointwise differentiability of `fun z ↦ (scalarObj u a f z).toReal` on `slaterOpenSet f a`. -/
theorem differentiableAt_scalarObj_toReal_of_mem_slaterOpenSet {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι] {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hf : ∀ j, Differentiable ℝ (fun x ↦ f x j))
    (hu : DifferentiableOn ℝ (fun y ↦ (u y).toReal) (posOrthant ι))
    {x : E} (hx : x ∈ slaterOpenSet f a) :
    DifferentiableAt ℝ (fun z ↦ (scalarObj u a f z).toReal) x :=
  (differentiableOn_scalarObj_toReal_slaterOpenSet (fun j ↦ (hf j).differentiableOn)
    hu).differentiableAt ((isOpen_slaterOpenSet fun j ↦ (hf j).continuous).mem_nhds hx)

/-- `C^n` smoothness (in particular `C^1` for `n = 1`) of `fun x ↦ (scalarObj u a f x).toReal`
on `slaterOpenSet f a`. -/
theorem contDiffOn_scalarObj_toReal_slaterOpenSet {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (n : WithTop ℕ∞) {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hf : ∀ j, ContDiffOn ℝ n (fun x ↦ f x j) (slaterOpenSet f a))
    (hu : ContDiffOn ℝ n (fun y ↦ (u y).toReal) (posOrthant ι)) :
    ContDiffOn ℝ n (fun x ↦ (scalarObj u a f x).toReal) (slaterOpenSet f a) := by
  simpa only [Function.comp_def, ← scalarObj_apply] using
    hu.comp (contDiffOn_const.sub (contDiffOn_pi.mpr hf)) (slaterOpenSet_mapsTo_posOrthant f a)

private lemma fderiv_scalarObj_toReal_of_mem_slaterOpenSet {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal}
    (hf : ∀ j, Differentiable ℝ (fun x ↦ f x j))
    (hu : DifferentiableOn ℝ (fun y ↦ (u y).toReal) (posOrthant ι))
    {x : E} (hx : x ∈ slaterOpenSet f a) :
    fderiv ℝ (fun z ↦ (scalarObj u a f z).toReal) x =
      -((fderiv ℝ (fun y ↦ (u y).toReal) (a - f x)).comp (fderiv ℝ f x)) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hu_at := hu.differentiableAt
    (isOpen_posOrthant.mem_nhds (slaterOpenSet_mapsTo_posOrthant f a hx))
  have hg_at : HasFDerivAt (fun z ↦ a - f z) (-(fderiv ℝ f x)) x :=
    (hasFDerivAt_const a x).sub ((differentiable_pi.mpr hf x).hasFDerivAt) |>.congr_fderiv
      (by simp)
  have hfun : (fun z ↦ (scalarObj u a f z).toReal) = (fun y ↦ (u y).toReal) ∘ (fun z ↦ a - f z) :=
    funext fun z ↦ by simp [scalarObj_apply]
  rw [hfun, (hu_at.hasFDerivAt.comp x hg_at).fderiv, ContinuousLinearMap.comp_neg]

/-- Local Lipschitz continuity of `∇ (fun x ↦ (scalarObj u a f x).toReal)` on
`slaterOpenSet f a` when each `∇ (f · j)` is locally Lipschitz and
`fderiv ℝ (fun y ↦ (u y).toReal)` is locally Lipschitz on `posOrthant ι`. -/
theorem locallyLipschitzOn_gradient_scalarObj_slaterOpenSet {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hf_diff : ∀ j, Differentiable ℝ (fun x ↦ f x j))
    (hf_lip : ∀ j, LocallyLipschitz (∇ (fun x ↦ f x j)))
    (hu_diff : DifferentiableOn ℝ (fun y ↦ (u y).toReal) (posOrthant ι))
    (hu_lip : LocallyLipschitzOn (posOrthant ι) (fderiv ℝ (fun y ↦ (u y).toReal))) :
    LocallyLipschitzOn (slaterOpenSet f a) (∇ (fun x ↦ (scalarObj u a f x).toReal)) := by
  let uReal : (ι → ℝ) → ℝ := fun y ↦ (u y).toReal
  have hfderiv_pi_lip : LocallyLipschitz (fderiv ℝ f) := fun x₀ ↦ by
    have hfl : ∀ j, ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K (fderiv ℝ (fun z ↦ f z j)) t :=
      fun j ↦ let ⟨K, t, ht, hK⟩ := hf_lip j x₀; ⟨K, t, ht, fun x hx y hy ↦ by
        rw [← toDual_gradient, ← toDual_gradient,
          (InnerProductSpace.toDual ℝ E).isometry.edist_eq]; exact hK hx hy⟩
    choose Kj tj htj hKj using hfl
    refine ⟨Finset.univ.sup Kj, ⋂ j : ι, tj j, Filter.iInter_mem.mpr htj, fun x hx y hy ↦ ?_⟩
    rw [edist_dist, dist_eq_norm (fderiv ℝ f x), edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun v ↦ ?_)
    rw [sub_apply, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have hle_j : ‖fderiv ℝ (fun z ↦ f z j) x - fderiv ℝ (fun z ↦ f z j) y‖ ≤
        (Kj j : ℝ) * dist x y := by
      simpa [dist_eq_norm] using (hKj j).dist_le_mul x (mem_iInter.mp hx j) y (mem_iInter.mp hy j)
    have hfin : ‖(fderiv ℝ f x v - fderiv ℝ f y v) j‖ ≤
        ‖fderiv ℝ (fun z ↦ f z j) x - fderiv ℝ (fun z ↦ f z j) y‖ * ‖v‖ := by
      simpa [fderiv_apply (differentiable_pi.mpr hf_diff _)] using
        (fderiv ℝ (fun z ↦ f z j) x - fderiv ℝ (fun z ↦ f z j) y).le_opNorm v
    exact hfin.trans (mul_le_mul_of_nonneg_right (hle_j.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ j))) dist_nonneg)) (norm_nonneg _))
  have hg_lip : LocallyLipschitz (fun x ↦ a - f x) := fun x₀ ↦ by
    obtain ⟨K, t, ht, hKt⟩ := convex_univ.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt
      (Eventually.of_forall fun y ↦ (((hasFDerivAt_const a y).sub
        (differentiable_pi.mpr hf_diff y).hasFDerivAt).congr_fderiv
        (by simp)).hasFDerivWithinAt)
      hfderiv_pi_lip.continuous.neg.continuousAt.continuousWithinAt
    rw [nhdsWithin_univ] at ht; exact ⟨K, t, ht, hKt⟩
  have hopen_sl := isOpen_slaterOpenSet (a := a) fun j ↦ (hf_diff j).continuous
  intro x₀ hx₀
  let g : E → ι → ℝ := fun x ↦ a - f x
  have hg_x₀ : g x₀ ∈ posOrthant ι := slaterOpenSet_mapsTo_posOrthant f a hx₀
  obtain ⟨Ku, uSet, huSet, hKu⟩ := hu_lip hg_x₀
  rw [isOpen_posOrthant.nhdsWithin_eq hg_x₀] at huSet
  obtain ⟨Kg, tg, htg, hKg⟩ := hg_lip x₀; obtain ⟨Kf, tf, htf, hKf⟩ := hfderiv_pi_lip x₀
  let ML : ℝ≥0 := ⟨‖fderiv ℝ uReal (g x₀)‖ + 1, by positivity⟩
  let MA : ℝ≥0 := ⟨‖fderiv ℝ f x₀‖ + 1, by positivity⟩
  have hU_mem : slaterOpenSet f a ∩ (tg ∩ g ⁻¹' uSet ∩ tf ∩
      {x | ‖fderiv ℝ uReal (g x)‖ ≤ (ML : ℝ)} ∩ {x | ‖fderiv ℝ f x‖ ≤ (MA : ℝ)}) ∈
      𝓝[slaterOpenSet f a] x₀ := by
    rw [hopen_sl.nhdsWithin_eq hx₀]
    exact Filter.inter_mem (hopen_sl.mem_nhds hx₀) (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem htg (hg_lip.continuous.continuousAt huSet)) htf)
        (((hKu.continuousOn.continuousAt huSet).comp
          hg_lip.continuous.continuousAt).norm.eventually (Iic_mem_nhds (lt_add_one _))))
        (hfderiv_pi_lip.continuous.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))))
  refine ⟨ML * Kf + Ku * Kg * MA, _, hU_mem, fun x hx y hy ↦ ?_⟩
  rcases hx with ⟨hx_sl, ⟨⟨⟨⟨hx_g, hx_u⟩, hx_f⟩, hx_lu⟩, _⟩⟩
  rcases hy with ⟨hy_sl, ⟨⟨⟨⟨hy_g, hy_u⟩, hy_f⟩, _⟩, hy_af⟩⟩
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← (InnerProductSpace.toDual ℝ E).norm_map, map_sub, toDual_gradient, toDual_gradient,
    fderiv_scalarObj_toReal_of_mem_slaterOpenSet hf_diff hu_diff hx_sl,
    fderiv_scalarObj_toReal_of_mem_slaterOpenSet hf_diff hu_diff hy_sl]
  have hsub : -((fderiv ℝ uReal (g x)).comp (fderiv ℝ f x)) -
      -((fderiv ℝ uReal (g y)).comp (fderiv ℝ f y)) =
      -((fderiv ℝ uReal (g x)).comp (fderiv ℝ f x - fderiv ℝ f y) +
        (fderiv ℝ uReal (g x) - fderiv ℝ uReal (g y)).comp (fderiv ℝ f y)) := by
    ext v; simp [ContinuousLinearMap.comp_apply]; abel
  have hdg : ‖g x - g y‖ ≤ (Kg : ℝ) * ‖x - y‖ := by
    simpa [g, dist_eq_norm] using hKg.dist_le_mul x hx_g y hy_g
  have hdu := (by simpa [dist_eq_norm] using hKu.dist_le_mul (g x) hx_u (g y) hy_u :
    ‖fderiv ℝ uReal (g x) - fderiv ℝ uReal (g y)‖ ≤ (Ku : ℝ) * ‖g x - g y‖).trans
      (mul_le_mul_of_nonneg_left hdg (NNReal.coe_nonneg _))
  have hdf : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ (Kf : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hKf.dist_le_mul x hx_f y hy_f
  rw [hsub, norm_neg]
  calc ‖(fderiv ℝ uReal (g x)).comp (fderiv ℝ f x - fderiv ℝ f y) +
          (fderiv ℝ uReal (g x) - fderiv ℝ uReal (g y)).comp (fderiv ℝ f y)‖
      ≤ ‖fderiv ℝ uReal (g x)‖ * ‖fderiv ℝ f x - fderiv ℝ f y‖ +
          ‖fderiv ℝ uReal (g x) - fderiv ℝ uReal (g y)‖ * ‖fderiv ℝ f y‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ (ML : ℝ) * ((Kf : ℝ) * ‖x - y‖) + ((Ku : ℝ) * ((Kg : ℝ) * ‖x - y‖)) * (MA : ℝ) :=
        add_le_add (mul_le_mul hx_lu hdf (norm_nonneg _) ML.coe_nonneg)
          (mul_le_mul hdu hy_af (norm_nonneg _) (by positivity))
    _ = ((ML * Kf + Ku * Kg * MA : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring

end SmoothnessAndGradient

/-! ### Stationary Slater points and upper level sets -/

section StationaryAndUpperLevel

private lemma scalarObj_le_iff_toReal {E ι : Type*} {K : Set E} {u : (ι → ℝ) → EReal}
    {a : ι → ℝ} {f : E → ι → ℝ} (hu_dom : HasNonnegOrthantDom u) {x y : E}
    (hx : x ∈ disagFeasibleSet K f a) (hy : y ∈ disagFeasibleSet K f a) :
    scalarObj u a f x ≤ scalarObj u a f y ↔
      (scalarObj u a f x).toReal ≤ (scalarObj u a f y).toReal := by
  conv_lhs => rw [← scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu_dom hx,
    ← scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu_dom hy, EReal.coe_le_coe_iff]

private lemma isUtilityMonoOn_posOrthant {ι : Type*} {u : (ι → ℝ) → EReal}
    (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι)) : IsUtilityMonoOn u (posOrthant ι) :=
  isUtilityMonoOn_iff.mpr fun y hy δ hδ hyd ↦ (isUtilityMonoOn_iff.mp hu_mono) y
    (posOrthant_subset_nonnegOrthant ι hy) δ hδ (posOrthant_subset_nonnegOrthant ι hyd)

/-- Under `IsBarrierUtility u uBar`, any `x ∈ K` with `(uBar : EReal) < scalarObj u a f x` is a
Slater point for `\eqref{eq:ineq}`. -/
theorem isSlaterPoint_of_gt_barrier {E ι : Type*} {u : (ι → ℝ) → EReal} {uBar : ℝ} {K : Set E}
    {f : E → ι → ℝ} {a : ι → ℝ} (hu : IsBarrierUtility u uBar) {x : E} (hxK : x ∈ K)
    (hlt : (uBar : EReal) < scalarObj u a f x) : IsSlaterPoint K f a x := by
  obtain ⟨hu_dom, hu_bd, _⟩ := isBarrierUtility_iff.mp hu
  refine isSlaterPoint_iff_posOrthant.mpr ⟨hxK, ?_⟩
  by_cases hnn : a - f x ∈ nonnegOrthant ι
  · by_contra hnpos
    rw [scalarObj_apply, hu_bd (a - f x) ⟨hnn, hnpos⟩] at hlt; exact lt_irrefl _ hlt
  · rw [scalarObj_apply, hu_dom.eq_bot_of_notMem hnn] at hlt; exact False.elim (not_lt_bot hlt)

/-- `\label{th: h concave}`: any Slater point `xStar` with `⟪∇ h(xStar), x - xStar⟫_ℝ ≤ 0` for
all `x ∈ K` is a global maximizer of `scalarObj u a f` on `K`. -/
theorem isScalarOpt_of_stationary_of_isBarrier {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} {uBar : ℝ} {xStar : E} (hu_bar : IsBarrierUtility u uBar)
    (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι))
    (hu_pseudo : IsPseudoconcaveRealOn (posOrthant ι) (fun y ↦ (u y).toReal))
    (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j))
    (hxStar_sl : IsSlaterPoint K f a xStar)
    (hdiff : DifferentiableAt ℝ (fun z ↦ (scalarObj u a f z).toReal) xStar)
    (hstat : ∀ x ∈ K, ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) xStar, x - xStar⟫_ℝ ≤ 0) :
    IsScalarOpt K (scalarObj u a f) xStar := by
  obtain ⟨hu_dom, hu_bd, hu_int⟩ := isBarrierUtility_iff.mp hu_bar
  have hpseudo := isPseudoconcaveRealOn_scalarObj_slaterSet (a := a) hK hu_dom
    (isUtilityMonoOn_posOrthant hu_mono) hu_pseudo hf
  refine isScalarOpt_iff.mpr ⟨(isSlaterPoint_iff.mp hxStar_sl).1, fun x hxK ↦ ?_⟩
  by_cases hx_sl : IsSlaterPoint K f a x
  · exact (scalarObj_le_iff_toReal hu_dom hx_sl.mem_disagFeasibleSet
      hxStar_sl.mem_disagFeasibleSet).mpr (hpseudo.le_of_fderiv_nonpos
        (mem_slaterSet_iff.mpr hx_sl) (mem_slaterSet_iff.mpr hxStar_sl) hdiff
        (by rw [← inner_gradient_left]; exact hstat x hxK))
  · by_cases hnn : a - f x ∈ nonnegOrthant ι
    · rw [scalarObj_apply, hu_bd (a - f x) ⟨hnn, fun h ↦ hx_sl
        (isSlaterPoint_iff_posOrthant.mpr ⟨hxK, h⟩)⟩, scalarObj_apply]
      exact (hu_int (a - f xStar) (isSlaterPoint_iff_posOrthant.mp hxStar_sl).2).le
    · rw [scalarObj_apply, hu_dom.eq_bot_of_notMem hnn]; exact bot_le

/-- Convexity of `{x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x}` at a Slater point `x0`. -/
theorem convex_scalarObj_upperLevelSet {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal} {uBar : ℝ}
    (hK : Convex ℝ K) (hf_cont : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hf_conv : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hu_bar : IsBarrierUtility u uBar)
    (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι))
    (hu_pseudo : IsPseudoconcaveRealOn (posOrthant ι) (fun y ↦ (u y).toReal))
    (hu_cont : ContinuousOnDom u) {x0 : E} (hx0_sl : IsSlaterPoint K f a x0) :
    Convex ℝ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x} := by
  obtain ⟨hu_dom, _, hu_int⟩ := isBarrierUtility_iff.mp hu_bar
  have hsl_sub : slaterSet K f a ⊆ disagFeasibleSet K f a :=
    fun _ hx ↦ (mem_slaterSet_iff.mp hx).mem_disagFeasibleSet
  have hcont_obj : ContinuousOn (fun x ↦ (scalarObj u a f x).toReal) (slaterSet K f a) := by
    have hcont_r : ContinuousOn (fun y : ι → ℝ ↦ (u y).toReal) (nonnegOrthant ι) := by
      simpa [continuousOnDom_def, (hasNonnegOrthantDom_iff.mp hu_dom).2] using hu_cont
    have hsub : ContinuousOn (fun x ↦ a - f x) (slaterSet K f a) := continuousOn_const.sub
      (continuousOn_pi.mpr fun j ↦ (hf_cont j).mono (hsl_sub.trans disagFeasibleSet_subset))
    simpa only [Function.comp_def, ← scalarObj_apply] using hcont_r.comp hsub
      fun _ hx ↦ (mem_disagFeasibleSet_iff_nonnegOrthant.mp (hsl_sub hx)).2
  have heq : {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x} =
      {x ∈ slaterSet K f a | (scalarObj u a f x0).toReal ≤ (scalarObj u a f x).toReal} := by
    ext x; refine ⟨fun ⟨hxK, hle⟩ ↦ ?_, fun ⟨hx_sl, hle⟩ ↦ ?_⟩
    · have hx_sl := isSlaterPoint_of_gt_barrier hu_bar hxK
        ((by rw [scalarObj_apply]; exact hu_int _ (isSlaterPoint_iff_posOrthant.mp
          hx0_sl).2 : (uBar : EReal) < scalarObj u a f x0).trans_le hle)
      exact ⟨mem_slaterSet_iff.mpr hx_sl, (scalarObj_le_iff_toReal hu_dom
        hx0_sl.mem_disagFeasibleSet hx_sl.mem_disagFeasibleSet).mp hle⟩
    · exact ⟨(isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hx_sl)).1, (scalarObj_le_iff_toReal
        hu_dom hx0_sl.mem_disagFeasibleSet
        (mem_slaterSet_iff.mp hx_sl).mem_disagFeasibleSet).mpr hle⟩
  exact heq ▸ (isPseudoconcaveRealOn_scalarObj_slaterSet (a := a) hK hu_dom
    (isUtilityMonoOn_posOrthant hu_mono) hu_pseudo hf_conv).quasiconcaveOn_of_continuousOn
    hcont_obj (scalarObj u a f x0).toReal

end StationaryAndUpperLevel

/-! ### Algorithm 1 and properties -/

section AlgorithmOne

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Extended-real Armijo condition `h x + γ * α * ⟪∇ hReal x, d⟫_ℝ ≤ h (x + α • d)`. -/
def IsArmijoStep (u : (ι → ℝ) → EReal) (a : ι → ℝ) (f : E → ι → ℝ) (γ α : ℝ)
    (x d : E) : Prop :=
  scalarObj u a f x + ((γ * α * ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) x, d⟫_ℝ : ℝ) : EReal) ≤
    scalarObj u a f (x + α • d)

/-- Definitional equality for `IsArmijoStep`. -/
theorem isArmijoStep_def (u : (ι → ℝ) → EReal) (a : ι → ℝ) (f : E → ι → ℝ) (γ α : ℝ) (x d : E) :
    IsArmijoStep u a f γ α x d = (scalarObj u a f x +
      ((γ * α * ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) x, d⟫_ℝ : ℝ) : EReal) ≤
      scalarObj u a f (x + α • d)) := (rfl)

/-- Logical characterization of `IsArmijoStep`. -/
@[simp, grind =]
theorem isArmijoStep_iff {u : (ι → ℝ) → EReal} {a : ι → ℝ} {f : E → ι → ℝ} {γ α : ℝ} {x d : E} :
    IsArmijoStep u a f γ α x d ↔ scalarObj u a f x +
      ((γ * α * ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) x, d⟫_ℝ : ℝ) : EReal) ≤
      scalarObj u a f (x + α • d) := Iff.rfl

/-- On `disagFeasibleSet K f a`, `IsArmijoStep` reduces to the real Armijo inequality. -/
theorem isArmijoStep_iff_toReal {K : Set E} {u : (ι → ℝ) → EReal} {a : ι → ℝ} {f : E → ι → ℝ}
    (hu_dom : HasNonnegOrthantDom u) {γ α : ℝ} {x d : E}
    (hx : x ∈ disagFeasibleSet K f a) (hxα : x + α • d ∈ disagFeasibleSet K f a) :
    IsArmijoStep u a f γ α x d ↔ (scalarObj u a f x).toReal +
        γ * α * ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) x, d⟫_ℝ ≤
        (scalarObj u a f (x + α • d)).toReal := by
  rw [isArmijoStep_iff]; conv_lhs => rw [← scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet
    hu_dom hx, ← scalarObj_eq_coe_toReal_of_mem_disagFeasibleSet hu_dom hxα, ← EReal.coe_add,
    EReal.coe_le_coe_iff]

/-- Under `IsBarrierUtility u uBar`, an Armijo step with nonnegative increase stays above `uBar`.
-/
theorem lt_barrier_of_isArmijoStep {u : (ι → ℝ) → EReal} {uBar : ℝ} {a : ι → ℝ} {f : E → ι → ℝ}
    (hu_bar : IsBarrierUtility u uBar) {γ α : ℝ} {x d : E}
    (hx_gt : (uBar : EReal) < scalarObj u a f x)
    (hc : 0 ≤ γ * α * ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) x, d⟫_ℝ)
    (harm : IsArmijoStep u a f γ α x d) :
    scalarObj u a f x ≤ scalarObj u a f (x + α • d) ∧
      (uBar : EReal) < scalarObj u a f (x + α • d) := by
  have htop : scalarObj u a f x ≠ ⊤ := by
    rw [scalarObj_apply]
    exact (hasNonnegOrthantDom_iff.mp (isBarrierUtility_iff.mp hu_bar).1).1 _
  have hle_add : scalarObj u a f x ≤ scalarObj u a f x +
      ((γ * α * ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) x, d⟫_ℝ : ℝ) : EReal) := by
    rw [← EReal.coe_toReal htop (fun h ↦ not_lt_bot (h ▸ hx_gt)), ← EReal.coe_add,
      EReal.coe_le_coe_iff]; linarith
  exact ⟨hle_add.trans harm, hx_gt.trans_le (hle_add.trans harm)⟩

/-- Predicate for sequences `(x, d, α)` generated by Algorithm 1. -/
def IsAlgOneSeq (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) (u : (ι → ℝ) → EReal)
    (uBar β γ : ℝ) (x d : ℕ → E) (α : ℕ → ℝ) : Prop :=
  0 < β ∧ γ ∈ Ioo (0 : ℝ) 1 ∧ (x 0 ∈ K ∧ (uBar : EReal) < scalarObj u a f (x 0)) ∧
    (∀ k, β * ‖d k‖ ^ 2 ≤ ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) (x k), d k⟫_ℝ) ∧
    (∀ k, 0 < α k ∧ x k + α k • d k ∈ K ∧ IsArmijoStep u a f γ (α k) (x k) (d k)) ∧
    (∀ k, x (k + 1) = x k + α k • d k)

/-- Definitional equality for `IsAlgOneSeq`. -/
theorem isAlgOneSeq_def (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) (u : (ι → ℝ) → EReal)
    (uBar β γ : ℝ) (x d : ℕ → E) (α : ℕ → ℝ) :
    IsAlgOneSeq K f a u uBar β γ x d α =
      (0 < β ∧ γ ∈ Ioo (0 : ℝ) 1 ∧ (x 0 ∈ K ∧ (uBar : EReal) < scalarObj u a f (x 0)) ∧
        (∀ k, β * ‖d k‖ ^ 2 ≤ ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) (x k), d k⟫_ℝ) ∧
        (∀ k, 0 < α k ∧ x k + α k • d k ∈ K ∧ IsArmijoStep u a f γ (α k) (x k) (d k)) ∧
        (∀ k, x (k + 1) = x k + α k • d k)) := (rfl)

/-- Logical characterization of `IsAlgOneSeq`. -/
@[simp, grind =]
theorem isAlgOneSeq_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {u : (ι → ℝ) → EReal}
    {uBar β γ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ} :
    IsAlgOneSeq K f a u uBar β γ x d α ↔
      0 < β ∧ γ ∈ Ioo (0 : ℝ) 1 ∧ (x 0 ∈ K ∧ (uBar : EReal) < scalarObj u a f (x 0)) ∧
        (∀ k, β * ‖d k‖ ^ 2 ≤ ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) (x k), d k⟫_ℝ) ∧
        (∀ k, 0 < α k ∧ x k + α k • d k ∈ K ∧ IsArmijoStep u a f γ (α k) (x k) (d k)) ∧
        (∀ k, x (k + 1) = x k + α k • d k) := Iff.rfl

omit [CompleteSpace E] in
private lemma convex_segment_mem {K : Set E} (hK : Convex ℝ K) {x d : E} {tMax t : ℝ}
    (hx : x ∈ K) (hray : x + tMax • d ∈ K) (htMax : 0 < tMax) (ht : t ∈ Icc (0 : ℝ) tMax) :
    x + t • d ∈ K := by
  have heq : x + t • d = (1 - t / tMax) • x + (t / tMax) • (x + tMax • d) := by
    rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ htMax.ne']; abel
  exact heq ▸ hK hx hray (sub_nonneg.mpr ((div_le_one htMax).mpr ht.2)) (div_nonneg ht.1 htMax.le)
    (sub_add_cancel 1 _)

private lemma hasDerivAt_line_zero {g : E → ℝ} {x d : E} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t : ℝ ↦ g (x + t • d)) ⟪∇ g x, d⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hcomp := (by rwa [zero_smul, add_zero] :
    DifferentiableAt ℝ g (x + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hline
  rwa [zero_smul, add_zero, ← inner_gradient_left] at hcomp

/-- `\label{th: algorithm results}` (i): Along any feasible ascent ray at a Slater point `xk`,
there exists `αBar > 0` such that every `α ∈ (0, αBar]` stays in `K`, remains a Slater point, and
satisfies the Armijo increase condition. -/
theorem exists_armijo_stepsize_of_feasible_dir [Finite ι] {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} {u : (ι → ℝ) → EReal} (hu_dom : HasNonnegOrthantDom u) (hK : Convex ℝ K)
    {xk dk : E} (hf_cont : ∀ j, ContinuousAt (fun x ↦ f x j) xk)
    (hxk_sl : IsSlaterPoint K f a xk) (hray : ∃ tMax > (0 : ℝ), xk + tMax • dk ∈ K)
    {β γ : ℝ} (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hascent : β * ‖dk‖ ^ 2 ≤ ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) xk, dk⟫_ℝ)
    (hdiff : DifferentiableAt ℝ (fun z ↦ (scalarObj u a f z).toReal) xk) :
    ∃ αBar > 0, ∀ α ∈ Ioc (0 : ℝ) αBar,
      xk + α • dk ∈ K ∧ IsSlaterPoint K f a (xk + α • dk) ∧ IsArmijoStep u a f γ α xk dk := by
  obtain ⟨tMax, htMax, hxtMax⟩ := hray; obtain ⟨hxkK, hxk_lt⟩ := isSlaterPoint_iff.mp hxk_sl
  have hline_cont : Continuous (fun t : ℝ ↦ xk + t • dk) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨tSl, htSl, hball_sl⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr fun j ↦
    ((hf_cont j).comp_of_eq hline_cont.continuousAt (by rw [zero_smul, add_zero])).eventually
      (Iio_mem_nhds (by simpa using hxk_lt j)))
  by_cases hdk : dk = 0
  · subst hdk; refine ⟨min tMax (tSl / 2), lt_min htMax (half_pos htSl), fun α _ ↦
      ⟨by simpa using hxkK, by simpa using hxk_sl, by simp [IsArmijoStep]⟩⟩
  · let hReal : E → ℝ := fun z ↦ (scalarObj u a f z).toReal; let D : ℝ := ⟪∇ hReal xk, dk⟫_ℝ
    have hD_pos : 0 < D :=
      lt_of_lt_of_le (mul_pos hβ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdk))) hascent
    have harm_ev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), γ * D < (hReal (xk + t • dk) - hReal xk) / t := by
      filter_upwards [(hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_line_zero (d := dk) hdiff))
        (Ioi_mem_nhds (mul_lt_of_lt_one_left hD_pos hγ.2))] with t ht
      rwa [mem_preimage, mem_Ioi, slope_def_field, sub_zero, zero_smul, add_zero] at ht
    obtain ⟨tArm, htArm, hball_arm⟩ := Metric.mem_nhdsWithin_iff.mp harm_ev
    refine ⟨min tMax (min (tSl / 2) (tArm / 2)),
      lt_min htMax (lt_min (half_pos htSl) (half_pos htArm)), fun α hα ↦ ?_⟩
    have hα_K := convex_segment_mem hK hxkK hxtMax htMax ⟨hα.1.le, hα.2.trans (min_le_left _ _)⟩
    have hα_sl : IsSlaterPoint K f a (xk + α • dk) := isSlaterPoint_iff.mpr ⟨hα_K, hball_sl <|
      Metric.mem_ball.mpr (by
        simpa [Real.dist_eq, abs_of_pos hα.1] using lt_of_le_of_lt
          (hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self htSl))⟩
    have hdiv_lt : γ * D < (hReal (xk + α • dk) - hReal xk) / α := hball_arm
      ⟨Metric.mem_ball.mpr (by
        simpa [Real.dist_eq, abs_of_pos hα.1] using lt_of_le_of_lt
          (hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self htArm)),
       hα.1.ne'⟩
    refine ⟨hα_K, hα_sl, (isArmijoStep_iff_toReal hu_dom hxk_sl.mem_disagFeasibleSet
      hα_sl.mem_disagFeasibleSet).mpr (by have := (lt_div_iff₀ hα.1).mp hdiv_lt; linarith)⟩

/-- `\label{th: algorithm results}` (ii): along any Algorithm 1 sequence, `x k ∈ K`,
`scalarObj u a f (x k)` is nondecreasing, and `(uBar : EReal) < scalarObj u a f (x k)`. -/
theorem scalarObj_strict_above_barrier_of_algOneSeq {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} {uBar β γ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hu_bar : IsBarrierUtility u uBar) (hseq : IsAlgOneSeq K f a u uBar β γ x d α) :
    ∀ k, x k ∈ K ∧ scalarObj u a f (x k) ≤ scalarObj u a f (x (k + 1)) ∧
      (uBar : EReal) < scalarObj u a f (x k) := by
  obtain ⟨hβ, hγ, ⟨hx0K, hx0_gt⟩, hascent, hstep, hupd⟩ := hseq
  have hc_nn : ∀ k, 0 ≤ γ * α k * ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) (x k), d k⟫_ℝ :=
    fun k ↦ mul_nonneg (mul_nonneg hγ.1.le (hstep k).1.le)
      ((mul_nonneg hβ.le (sq_nonneg _)).trans (hascent k))
  have hmem_gt : ∀ k, x k ∈ K ∧ (uBar : EReal) < scalarObj u a f (x k) := fun k ↦ by
    induction k with
    | zero => exact ⟨hx0K, hx0_gt⟩
    | succ k ih => rw [hupd k]; exact ⟨(hstep k).2.1,
        (lt_barrier_of_isArmijoStep hu_bar ih.2 (hc_nn k) (hstep k).2.2).2⟩
  exact fun k ↦ ⟨(hmem_gt k).1, hupd k ▸
    (lt_barrier_of_isArmijoStep hu_bar (hmem_gt k).2 (hc_nn k) (hstep k).2.2).1, (hmem_gt k).2⟩

/-- `\label{th: algorithm results}` (ii): every iterate `x k` of Algorithm 1 is a Slater point. -/
theorem isSlaterPoint_of_algOneSeq {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} {uBar β γ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hu_bar : IsBarrierUtility u uBar) (hseq : IsAlgOneSeq K f a u uBar β γ x d α) :
    ∀ k, IsSlaterPoint K f a (x k) := fun k ↦
  let h := scalarObj_strict_above_barrier_of_algOneSeq hu_bar hseq k
  isSlaterPoint_of_gt_barrier hu_bar h.1 h.2.2

/-- Along any Algorithm 1 sequence, `scalarObj u a f (x 0) ≤ scalarObj u a f (x k)`. -/
theorem scalarObj_zero_le_of_algOneSeq {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} {uBar β γ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hu_bar : IsBarrierUtility u uBar) (hseq : IsAlgOneSeq K f a u uBar β γ x d α) (k : ℕ) :
    scalarObj u a f (x 0) ≤ scalarObj u a f (x k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (scalarObj_strict_above_barrier_of_algOneSeq hu_bar hseq k).2.1

end AlgorithmOne

section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- `\label{th: algorithm results}` (iii): under compact upper level sets (`[ProperSpace E]`,
closed `K`, continuous `f · j` on `K`, bounded `disagFeasibleSet K f a`, `ContinuousOnDom u`),
Algorithm 1 satisfies `α k * ‖d k‖ ^ 2 → 0`. -/
theorem tendsto_alpha_norm_sq_zero {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} {uBar β γ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hK_closed : IsClosed K) (hf_cont : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hbdd : Bornology.IsBounded (disagFeasibleSet K f a))
    (hu_bar : IsBarrierUtility u uBar) (hu_cont : ContinuousOnDom u)
    (hseq : IsAlgOneSeq K f a u uBar β γ x d α) :
    Tendsto (fun k ↦ α k * ‖d k‖ ^ 2) atTop (𝓝 0) := by
  have hu_dom := (isBarrierUtility_iff.mp hu_bar).1
  obtain ⟨hβ, hγ, _, hascent, hstep, hupd⟩ := isAlgOneSeq_iff.mp hseq
  have hsl := isSlaterPoint_of_algOneSeq hu_bar hseq
  have hfeas : ∀ k, x k ∈ disagFeasibleSet K f a := fun k ↦ (hsl k).mem_disagFeasibleSet
  obtain ⟨xStar, hxStar⟩ :=
    exists_isScalarOpt hK_closed hf_cont hbdd ⟨x 0, hfeas 0⟩ hu_dom hu_cont
  have hxStar_feas := mem_disagFeasibleSet_of_isScalarOpt hu_dom ⟨x 0, hfeas 0⟩ hxStar
  let hReal : E → ℝ := fun z ↦ (scalarObj u a f z).toReal
  have hmono : Monotone (fun k ↦ hReal (x k)) := monotone_nat_of_le_succ fun k ↦
    (scalarObj_le_iff_toReal hu_dom (hfeas k) (hfeas (k + 1))).mp
      (scalarObj_strict_above_barrier_of_algOneSeq hu_bar hseq k).2.1
  have hlim := tendsto_atTop_ciSup hmono ⟨hReal xStar, by
    rintro _ ⟨k, rfl⟩
    exact (scalarObj_le_iff_toReal hu_dom (hfeas k) hxStar_feas).mp
      (hxStar.le (isSlaterPoint_iff.mp (hsl k)).1)⟩
  have hdiff_tendsto : Tendsto (fun k ↦ hReal (x (k + 1)) - hReal (x k)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using
      (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  have hbound : ∀ k, α k * ‖d k‖ ^ 2 ≤ (hReal (x (k + 1)) - hReal (x k)) / (γ * β) := fun k ↦ by
    have harm := (isArmijoStep_iff_toReal hu_dom (hfeas k)
      (hupd k ▸ hfeas (k + 1))).mp (hstep k).2.2
    rw [← hupd k] at harm
    have h1 := mul_le_mul_of_nonneg_left (hascent k) (mul_nonneg hγ.1.le (hstep k).1.le)
    rw [le_div_iff₀ (mul_pos hγ.1 hβ)]; linarith
  exact squeeze_zero (fun k ↦ mul_nonneg (hstep k).1.le (sq_nonneg _)) hbound
    (by simpa only [zero_div] using hdiff_tendsto.div_const (γ * β))

end

section AlgorithmOne

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `\label{th: algorithm results}` (iv) (erratum: assumes `xk + α • dk ∈ K`): when `∇ hReal` is
`L`-Lipschitz on `L_{x0}` (`0 < L`), `xk ∈ L_{x0}`, `xk + α • dk ∈ K`, and
`0 < α ≤ 2 * (1 - γ) * β / L`, the Armijo condition holds at `(xk, dk, α)`. -/
theorem armijo_of_le_lipschitz_bound [Finite ι] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} {uBar : ℝ} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hf_cont : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hf_conv : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hu_bar : IsBarrierUtility u uBar)
    (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι))
    (hu_pseudo : IsPseudoconcaveRealOn (posOrthant ι) (fun y ↦ (u y).toReal))
    (hu_cont : ContinuousOnDom u) {x0 xk dk : E} {L β γ α : ℝ}
    (hx0_sl : IsSlaterPoint K f a x0)
    (hdiff : ∀ z ∈ slaterSet K f a,
      DifferentiableAt ℝ (fun w ↦ (scalarObj u a f w).toReal) z)
    (hlip : ∀ y ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x},
      ∀ z ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x},
        ‖∇ (fun w ↦ (scalarObj u a f w).toReal) y -
          ∇ (fun w ↦ (scalarObj u a f w).toReal) z‖ ≤ L * ‖y - z‖)
    (hL : 0 < L) (hxk_L : xk ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x})
    (hxkα_K : xk + α • dk ∈ K) (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hascent : β * ‖dk‖ ^ 2 ≤ ⟪∇ (fun w ↦ (scalarObj u a f w).toReal) xk, dk⟫_ℝ)
    (hα_pos : 0 < α) (hα_le : α ≤ 2 * (1 - γ) * β / L) :
    IsArmijoStep u a f γ α xk dk := by
  let hReal : E → ℝ := fun w ↦ (scalarObj u a f w).toReal
  let Lset : Set E := {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x}
  change xk ∈ Lset at hxk_L
  obtain ⟨hu_dom, _, hu_int⟩ := isBarrierUtility_iff.mp hu_bar
  have hx0_gt : (uBar : EReal) < scalarObj u a f x0 := by
    rw [scalarObj_apply]; exact hu_int (a - f x0) (isSlaterPoint_iff_posOrthant.mp hx0_sl).2
  have hL_sub_sl : ∀ z ∈ Lset, IsSlaterPoint K f a z :=
    fun z hz ↦ isSlaterPoint_of_gt_barrier hu_bar hz.1 (hx0_gt.trans_le hz.2)
  have hL_closed := (isClosed_scalarObj_upperLevelSet hK_closed hf_cont hu_dom hu_cont
    hx0_sl.mem_disagFeasibleSet).1
  have hL_conv := convex_scalarObj_upperLevelSet hK_conv hf_cont hf_conv hu_bar hu_mono hu_pseudo
    hu_cont hx0_sl
  by_cases hdk : dk = 0
  · subst hdk; simp [IsArmijoStep]
  · have hgrad_neg : ∀ w, ∇ (-hReal) w = -(∇ hReal w) := fun w ↦ (InnerProductSpace.toDual ℝ
      E).injective <| by rw [toDual_gradient, map_neg, toDual_gradient, fderiv_neg]
    have hdesc : ∀ t : ℝ, 0 ≤ t → t ≤ α → (∀ s ∈ Icc 0 t, xk + s • dk ∈ Lset) →
        hReal xk + γ * t * ⟪∇ hReal xk, dk⟫_ℝ ≤ hReal (xk + t • dk) := fun t ht0 htα hseg ↦ by
      have hneg := Optimization.descent_lemma_of_gradient_lipschitzOn_segment (f := -hReal)
        (S := Lset) (x := xk) (d := dk) (α := t) (L := L) ht0 hseg
        (fun z hz ↦ (hdiff z (mem_slaterSet_iff.mpr (hL_sub_sl z hz))).neg) (fun y hy z hz ↦ by
          rw [hgrad_neg y, hgrad_neg z, neg_sub_neg, ← norm_neg, neg_sub]; exact hlip y hy z hz)
      simp only [Pi.neg_apply, hgrad_neg xk, inner_neg_left] at hneg
      have hLt : L * t ≤ 2 * (1 - γ) * β := by
        simpa [mul_div_cancel₀ _ hL.ne'] using mul_le_mul_of_nonneg_left (htα.trans hα_le) hL.le
      have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2.le
      have hquad : (L / 2) * t ^ 2 * ‖dk‖ ^ 2 ≤ (1 - γ) * t * ⟪∇ hReal xk, dk⟫_ℝ := calc
        (L / 2) * t ^ 2 * ‖dk‖ ^ 2 = (L * t / 2) * t * ‖dk‖ ^ 2 := by ring
        _ ≤ ((2 * (1 - γ) * β) / 2) * t * ‖dk‖ ^ 2 := by gcongr
        _ = (1 - γ) * t * (β * ‖dk‖ ^ 2) := by ring
        _ ≤ (1 - γ) * t * ⟪∇ hReal xk, dk⟫_ℝ := by gcongr
      linarith
    let T : Set ℝ := {t ∈ Icc 0 α | xk + t • dk ∈ Lset}
    have hline_cont : Continuous (fun s : ℝ ↦ xk + s • dk) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hT_bdd : BddAbove T := ⟨α, fun _ ht ↦ ht.1.2⟩
    let tStar : ℝ := sSup T
    have htStar_mem : tStar ∈ T := (isClosed_Icc.inter (hL_closed.preimage hline_cont)).csSup_mem
      ⟨0, ⟨le_rfl, hα_pos.le⟩, by rw [mem_preimage, zero_smul, add_zero]; exact hxk_L⟩ hT_bdd
    have hseg_tStar : ∀ s ∈ Icc (0 : ℝ) tStar, xk + s • dk ∈ Lset := fun s hs ↦ by
      rcases eq_or_lt_of_le htStar_mem.1.1 with ht0 | ht_pos
      · obtain rfl : s = 0 := le_antisymm (hs.2.trans ht0.symm.le) hs.1; simpa using hxk_L
      · exact convex_segment_mem hL_conv hxk_L htStar_mem.2 ht_pos hs
    have hα_mem_T : α ∈ T := by
      by_contra hα_nmem
      have htStar_lt : tStar < α :=
        lt_of_le_of_ne htStar_mem.1.2 fun h ↦ hα_nmem (h ▸ htStar_mem)
      have hD_pos : 0 < ⟪∇ hReal xk, dk⟫_ℝ :=
        lt_of_lt_of_le (mul_pos hβ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdk))) hascent
      have hK_seg : ∀ s ∈ Icc (0 : ℝ) α, xk + s • dk ∈ K :=
        fun s hs ↦ convex_segment_mem hK_conv hxk_L.1 hxkα_K hα_pos hs
      have hstar_sl := hL_sub_sl _ htStar_mem.2
      have hsl_Ioo : ∀ᶠ s : ℝ in 𝓝[Ioo tStar α] tStar, ∀ j, f (xk + s • dk) j < a j :=
        nhdsWithin_mono tStar (Ioo_subset_Icc_self.trans (Icc_subset_Icc htStar_mem.1.1 le_rfl))
          (Filter.eventually_all.mpr fun j ↦ (((hf_cont j).comp hline_cont.continuousOn
            hK_seg).continuousWithinAt htStar_mem.1).eventually
            (Iio_mem_nhds ((isSlaterPoint_iff.mp hstar_sl).2 j)))
      have hne_nhds : (𝓝[Ioo tStar α] tStar).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo htStar_lt.ne]
        exact ⟨le_rfl, htStar_lt.le⟩
      have hx0_le_xk := (scalarObj_le_iff_toReal hu_dom hx0_sl.mem_disagFeasibleSet
        (hL_sub_sl xk hxk_L).mem_disagFeasibleSet).mp hxk_L.2
      have hlt_Ioo : ∀ᶠ s : ℝ in 𝓝[Ioo tStar α] tStar, hReal x0 < hReal (xk + s • dk) := by
        rcases eq_or_lt_of_le htStar_mem.1.1 with ht0 | ht_pos
        · rw [← ht0]
          have hslope := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_line_zero (d := dk)
            (hdiff xk (mem_slaterSet_iff.mpr (hL_sub_sl xk hxk_L))))).mono_left
            (nhdsWithin_mono (0 : ℝ) (s := Ioo 0 α) fun _ hs ↦ ne_of_gt (mem_Ioo.mp hs).1)
          filter_upwards [self_mem_nhdsWithin, hslope (Ioi_mem_nhds hD_pos)] with s hs_mem hs
          rw [mem_preimage, mem_Ioi, slope_def_field, sub_zero, zero_smul, add_zero] at hs
          exact hx0_le_xk.trans_lt (by have := (lt_div_iff₀ hs_mem.1).mp hs; linarith)
        · have harm_star := hdesc tStar ht_pos.le htStar_mem.1.2 hseg_tStar
          have hstar_gt : hReal x0 < hReal (xk + tStar • dk) := by
            have := mul_pos (mul_pos hγ.1 ht_pos) hD_pos; linarith
          have hcont_star : ContinuousAt (fun s : ℝ ↦ hReal (xk + s • dk)) tStar :=
            ContinuousAt.comp (g := hReal)
              (hdiff _ (mem_slaterSet_iff.mpr hstar_sl)).continuousAt hline_cont.continuousAt
          exact nhdsWithin_le_nhds (hcont_star.eventually (Ioi_mem_nhds hstar_gt))
      have : (𝓝[Ioo tStar α] tStar).NeBot := hne_nhds
      obtain ⟨s, hs_gt, hs_sl, hs_mem⟩ := (hlt_Ioo.and (hsl_Ioo.and self_mem_nhdsWithin)).exists
      have hs_sl_pt := isSlaterPoint_iff.mpr
        ⟨hK_seg s ⟨htStar_mem.1.1.trans hs_mem.1.le, hs_mem.2.le⟩, hs_sl⟩
      linarith [hs_mem.1, le_csSup hT_bdd (⟨⟨htStar_mem.1.1.trans hs_mem.1.le, hs_mem.2.le⟩,
        (isSlaterPoint_iff.mp hs_sl_pt).1, (scalarObj_le_iff_toReal hu_dom
          hx0_sl.mem_disagFeasibleSet hs_sl_pt.mem_disagFeasibleSet).mpr hs_gt.le⟩ : s ∈ T)]
    exact (isArmijoStep_iff_toReal hu_dom (hL_sub_sl xk hxk_L).mem_disagFeasibleSet
      (hL_sub_sl _ hα_mem_T.2).mem_disagFeasibleSet).mpr (hdesc α hα_pos.le le_rfl
      fun s hs ↦ convex_segment_mem hL_conv hxk_L hα_mem_T.2 hα_pos hs)

/-- `\label{th: algorithm results}` (v): for nonempty closed convex `K` and `τ > 0`, the
projected gradient direction `d = Optimization.metricProj K (x + τ • ∇ hReal x) - x` satisfies
`(1 / τ) * ‖d‖ ^ 2 ≤ ⟪∇ hReal x, d⟫_ℝ`, `x + d ∈ K`, and `x + t • d ∈ K` for `t ∈ Icc 0 1`. -/
theorem projectedGradDir_ascent {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {hReal : E → ℝ} {x : E} (hx : x ∈ K) {τ : ℝ} (hτ : 0 < τ) :
    let d := Optimization.metricProj K (x + τ • ∇ hReal x) - x
    (1 / τ) * ‖d‖ ^ 2 ≤ ⟪∇ hReal x, d⟫_ℝ ∧ x + d ∈ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ K := by
  intro d
  have hineq := Optimization.inner_neg_smul_metricProj_le hK_closed hK_conv hx (-∇ hReal x) hτ
  rw [smul_neg, sub_neg_eq_add, inner_neg_left] at hineq
  have hmem : x + d ∈ K := by
    rw [show x + d = Optimization.metricProj K (x + τ • ∇ hReal x) by dsimp [d]; abel]
    exact Optimization.metricProj_mem ⟨x, hx⟩ hK_closed hK_conv _
  exact ⟨by linarith, hmem, fun t ht ↦
    convex_segment_mem hK_conv hx (by simpa using hmem) zero_lt_one ht⟩

end AlgorithmOne

/-! ### Backtracking and convergence -/

section Backtracking

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Backtracking predicate: `j` is the least natural number such
that `α = δ ^ j * αBase` achieves feasibility `x + α • d ∈ K` and `IsArmijoStep u a f γ α x d`. -/
def IsBacktrackStep (K : Set E) (u : (ι → ℝ) → EReal) (a : ι → ℝ) (f : E → ι → ℝ)
    (γ δ αBase : ℝ) (x d : E) (j : ℕ) : Prop :=
  (∀ i < j, ¬ (x + (δ ^ i * αBase) • d ∈ K ∧ IsArmijoStep u a f γ (δ ^ i * αBase) x d)) ∧
    x + (δ ^ j * αBase) • d ∈ K ∧ IsArmijoStep u a f γ (δ ^ j * αBase) x d

/-- Definitional equality for `IsBacktrackStep`. -/
theorem isBacktrackStep_def (K : Set E) (u : (ι → ℝ) → EReal) (a : ι → ℝ) (f : E → ι → ℝ)
    (γ δ αBase : ℝ) (x d : E) (j : ℕ) :
    IsBacktrackStep K u a f γ δ αBase x d j =
      ((∀ i < j, ¬ (x + (δ ^ i * αBase) • d ∈ K ∧
          IsArmijoStep u a f γ (δ ^ i * αBase) x d)) ∧
        x + (δ ^ j * αBase) • d ∈ K ∧ IsArmijoStep u a f γ (δ ^ j * αBase) x d) := (rfl)

/-- Logical characterization of `IsBacktrackStep`. -/
@[simp, grind =]
theorem isBacktrackStep_iff {K : Set E} {u : (ι → ℝ) → EReal} {a : ι → ℝ} {f : E → ι → ℝ}
    {γ δ αBase : ℝ} {x d : E} {j : ℕ} :
    IsBacktrackStep K u a f γ δ αBase x d j ↔
      (∀ i < j, ¬ (x + (δ ^ i * αBase) • d ∈ K ∧
          IsArmijoStep u a f γ (δ ^ i * αBase) x d)) ∧
        x + (δ ^ j * αBase) • d ∈ K ∧ IsArmijoStep u a f γ (δ ^ j * αBase) x d := Iff.rfl

/-- Well-definedness of backtracking: along any feasible ascent
ray from a Slater point `xk`, there exists a backtracking exponent `j : ℕ`. -/
theorem exists_isBacktrackStep [Finite ι] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} (hu_dom : HasNonnegOrthantDom u) (hK : Convex ℝ K)
    {xk dk : E} (hf_cont : ∀ j, ContinuousAt (fun x ↦ f x j) xk)
    (hxk_sl : IsSlaterPoint K f a xk) (hray : ∃ tMax > (0 : ℝ), xk + tMax • dk ∈ K)
    {β γ δ αBase : ℝ} (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hascent : β * ‖dk‖ ^ 2 ≤ ⟪∇ (fun z ↦ (scalarObj u a f z).toReal) xk, dk⟫_ℝ)
    (hdiff : DifferentiableAt ℝ (fun z ↦ (scalarObj u a f z).toReal) xk)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hαBase : 0 < αBase) :
    ∃ j : ℕ, IsBacktrackStep K u a f γ δ αBase xk dk j := by
  classical
  obtain ⟨αBar, hαBar_pos, hαBar⟩ := exists_armijo_stepsize_of_feasible_dir hu_dom hK hf_cont
    hxk_sl hray hβ hγ hascent hdiff
  have hex : ∃ n : ℕ, xk + (δ ^ n * αBase) • dk ∈ K ∧
      IsArmijoStep u a f γ (δ ^ n * αBase) xk dk := by
    obtain ⟨n, hn⟩ := ((by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1.le hδ.2).mul_const αBase :
      Tendsto (fun n : ℕ ↦ δ ^ n * αBase) atTop (𝓝 0)).eventually
      (Iic_mem_nhds hαBar_pos)).exists
    have hstep := hαBar _ ⟨mul_pos (pow_pos hδ.1 n) hαBase, hn⟩; exact ⟨n, hstep.1, hstep.2.2⟩
  exact ⟨Nat.find hex, fun i hi ↦ Nat.find_min hex hi, Nat.find_spec hex⟩

/-- Uniform lower bound on the backtracking stepsize `δ ^ j * αBase`. -/
theorem le_of_isBacktrackStep [Finite ι] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} {uBar : ℝ} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hf_cont : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hf_conv : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hu_bar : IsBarrierUtility u uBar)
    (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι))
    (hu_pseudo : IsPseudoconcaveRealOn (posOrthant ι) (fun y ↦ (u y).toReal))
    (hu_cont : ContinuousOnDom u) {x0 xk dk : E} {L tMax β γ δ αBase : ℝ} {j : ℕ}
    (hx0_sl : IsSlaterPoint K f a x0)
    (hdiff : ∀ z ∈ slaterSet K f a,
      DifferentiableAt ℝ (fun w ↦ (scalarObj u a f w).toReal) z)
    (hlip : ∀ y ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x},
      ∀ z ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x},
        ‖∇ (fun w ↦ (scalarObj u a f w).toReal) y -
          ∇ (fun w ↦ (scalarObj u a f w).toReal) z‖ ≤ L * ‖y - z‖)
    (hL : 0 < L) (hxk_L : xk ∈ {x ∈ K | scalarObj u a f x0 ≤ scalarObj u a f x})
    (htMax : 0 < tMax) (hray : xk + tMax • dk ∈ K) (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hascent : β * ‖dk‖ ^ 2 ≤ ⟪∇ (fun w ↦ (scalarObj u a f w).toReal) xk, dk⟫_ℝ)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hαBase : 0 < αBase)
    (hbt : IsBacktrackStep K u a f γ δ αBase xk dk j) :
    min αBase (δ * min tMax (2 * (1 - γ) * β / L)) ≤ δ ^ j * αBase := by
  cases j with
  | zero => simp only [pow_zero, one_mul]; exact min_le_left _ _
  | succ i =>
      have hgt : min tMax (2 * (1 - γ) * β / L) < δ ^ i * αBase := by
        by_contra hle; rw [not_lt] at hle
        have hpos := mul_pos (pow_pos hδ.1 i) hαBase
        have hi_K := convex_segment_mem hK_conv hxk_L.1 hray htMax
          ⟨hpos.le, hle.trans (min_le_left _ _)⟩
        exact hbt.1 i (Nat.lt_succ_self i) ⟨hi_K, armijo_of_le_lipschitz_bound hK_closed hK_conv
          hf_cont hf_conv hu_bar hu_mono hu_pseudo hu_cont hx0_sl hdiff hlip hL hxk_L hi_K hβ
          hγ hascent hpos (hle.trans (min_le_right _ _))⟩
      exact (min_le_right _ _).trans (by
        rw [pow_succ', mul_assoc δ]; exact (mul_lt_mul_of_pos_left hgt hδ.1).le)

/-- Existence of a projected-gradient backtracking sequence starting from any Slater point `x0`.
-/
theorem exists_projectedGrad_backtracking_seq [Finite ι] {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} {u : (ι → ℝ) → EReal} {uBar : ℝ} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hf_diff : ∀ j, Differentiable ℝ (fun x ↦ f x j)) (hu_bar : IsBarrierUtility u uBar)
    (hu_diff : DifferentiableOn ℝ (fun y ↦ (u y).toReal) (posOrthant ι))
    {x0 : E} (hx0_sl : IsSlaterPoint K f a x0) {τ γ δ : ℝ} (hτ : 0 < τ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1) {αBase : ℕ → ℝ}
    (hαBase : ∀ k, 0 < αBase k) :
    ∃ (x d : ℕ → E) (j : ℕ → ℕ) (α : ℕ → ℝ),
      x 0 = x0 ∧ IsAlgOneSeq K f a u uBar (1 / τ) γ x d α ∧
      (∀ k, d k = Optimization.metricProj K
        (x k + τ • ∇ (fun z ↦ (scalarObj u a f z).toReal) (x k)) - x k) ∧
      (∀ k, IsBacktrackStep K u a f γ δ (αBase k) (x k) (d k) (j k)) ∧
      (∀ k, α k = δ ^ j k * αBase k) := by
  let hu_dom := (isBarrierUtility_iff.mp hu_bar).1
  let hu_int := (isBarrierUtility_iff.mp hu_bar).2.2
  let hReal : E → ℝ := fun z ↦ (scalarObj u a f z).toReal
  let pgDir : E → E := fun z ↦ Optimization.metricProj K (z + τ • ∇ hReal z) - z
  let State := {z : E // IsSlaterPoint K f a z}
  let nextAux : ∀ (k : ℕ) (s : State),
      {p : ℕ × State // IsBacktrackStep K u a f γ δ (αBase k) s.1 (pgDir s.1) p.1 ∧
        p.2.1 = s.1 + (δ ^ p.1 * αBase k) • pgDir s.1} := fun k s ↦ by
    have hpg := projectedGradDir_ascent (hReal := hReal) hK_closed hK_conv
      (isSlaterPoint_iff.mp s.2).1 hτ
    have hbt_ex := exists_isBacktrackStep hu_dom hK_conv (fun m ↦
      (hf_diff m).continuous.continuousAt) s.2 ⟨1, zero_lt_one, by simpa using hpg.2.1⟩
      (one_div_pos.mpr hτ) hγ hpg.1 (differentiableAt_scalarObj_toReal_of_mem_slaterOpenSet
        hf_diff hu_diff (mem_slaterOpenSet_iff.mpr (isSlaterPoint_iff.mp s.2).2)) hδ (hαBase k)
    let jk := Classical.choose hbt_ex; have hbt_j := Classical.choose_spec hbt_ex
    have hs_gt : (uBar : EReal) < scalarObj u a f s.1 := by
      rw [scalarObj_apply]; exact hu_int (a - f s.1) (isSlaterPoint_iff_posOrthant.mp s.2).2
    have hc := mul_nonneg (mul_nonneg hγ.1.le (mul_pos (pow_pos hδ.1 jk) (hαBase k)).le)
      ((mul_nonneg (one_div_pos.mpr hτ).le (sq_nonneg _)).trans hpg.1)
    exact ⟨⟨jk, ⟨s.1 + (δ ^ jk * αBase k) • pgDir s.1, isSlaterPoint_of_gt_barrier hu_bar
      hbt_j.2.1 (lt_barrier_of_isArmijoStep hu_bar hs_gt hc hbt_j.2.2).2⟩⟩, hbt_j, rfl⟩
  let state : ℕ → State := Nat.rec ⟨x0, hx0_sl⟩ fun k s ↦ (nextAux k s).1.2
  refine ⟨fun k ↦ (state k).1, fun k ↦ pgDir (state k).1, fun k ↦ (nextAux k (state k)).1.1,
    fun k ↦ δ ^ (nextAux k (state k)).1.1 * αBase k, rfl, isAlgOneSeq_iff.mpr
      ⟨one_div_pos.mpr hτ, hγ, ⟨(isSlaterPoint_iff.mp hx0_sl).1, by
        rw [scalarObj_apply]; exact hu_int (a - f x0) (isSlaterPoint_iff_posOrthant.mp hx0_sl).2⟩,
      fun k ↦ (projectedGradDir_ascent hK_closed hK_conv
        (isSlaterPoint_iff.mp (state k).2).1 hτ).1,
      fun k ↦ ⟨mul_pos (pow_pos hδ.1 _) (hαBase k), (nextAux k (state k)).2.1.2⟩,
      fun k ↦ (nextAux k (state k)).2.2⟩,
    fun _ ↦ rfl, fun k ↦ (nextAux k (state k)).2.1, fun _ ↦ rfl⟩

end Backtracking

section Convergence

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Nonemptiness of the cluster set of any Algorithm 1 sequence under compact level sets. -/
theorem clusterSet_nonempty_of_algOneSeq {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    {u : (ι → ℝ) → EReal} {uBar β γ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hK_closed : IsClosed K) (hf_cont : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hbdd : Bornology.IsBounded (disagFeasibleSet K f a))
    (hu_bar : IsBarrierUtility u uBar) (hu_cont : ContinuousOnDom u)
    (hseq : IsAlgOneSeq K f a u uBar β γ x d α) :
    (Optimization.clusterSet x).Nonempty :=
  Optimization.clusterSet_nonempty_of_isCompact
    (isCompact_scalarObj_upperLevelSet hK_closed hf_cont hbdd (isBarrierUtility_iff.mp hu_bar).1
      hu_cont (isSlaterPoint_of_algOneSeq hu_bar hseq 0).mem_disagFeasibleSet)
    (Eventually.of_forall fun k ↦ ⟨(scalarObj_strict_above_barrier_of_algOneSeq hu_bar hseq k).1,
      scalarObj_zero_le_of_algOneSeq hu_bar hseq k⟩)

/-- `\label{th:convergence}` (with erratum fix `∃ η₀ > 0, ∀ k, η₀ ≤ αBase k`): every cluster point
of a projected-gradient Algorithm 1 sequence with backtracking stepsizes is a global maximizer of
`scalarObj u a f` on `K`. -/
theorem isScalarOpt_of_mem_clusterSet_projectedGrad [Fintype ι] {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} {u : (ι → ℝ) → EReal} {uBar : ℝ} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hbdd : Bornology.IsBounded (disagFeasibleSet K f a))
    (hf_diff : ∀ j, Differentiable ℝ (fun x ↦ f x j))
    (hf_conv : ∀ j, ConvexOn ℝ K (fun x ↦ f x j))
    (hf_lip : ∀ j, LocallyLipschitz (∇ (fun x ↦ f x j)))
    (hu_bar : IsBarrierUtility u uBar) (hu_mono : IsUtilityMonoOn u (nonnegOrthant ι))
    (hu_pseudo : IsPseudoconcaveRealOn (posOrthant ι) (fun y ↦ (u y).toReal))
    (hu_cont : ContinuousOnDom u)
    (hu_diff : DifferentiableOn ℝ (fun y ↦ (u y).toReal) (posOrthant ι))
    (hu_lip : LocallyLipschitzOn (posOrthant ι) (fderiv ℝ (fun y ↦ (u y).toReal)))
    {τ γ δ η₀ : ℝ} {x d : ℕ → E} {αBase α : ℕ → ℝ} {j : ℕ → ℕ}
    (hτ : 0 < τ) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hη₀ : 0 < η₀) (hαBase : ∀ k, η₀ ≤ αBase k)
    (hseq : IsAlgOneSeq K f a u uBar (1 / τ) γ x d α)
    (hd : ∀ k, d k = Optimization.metricProj K
      (x k + τ • ∇ (fun z ↦ (scalarObj u a f z).toReal) (x k)) - x k)
    (hbt : ∀ k, IsBacktrackStep K u a f γ δ (αBase k) (x k) (d k) (j k))
    (hα : ∀ k, α k = δ ^ j k * αBase k) :
    ∀ xBar ∈ Optimization.clusterSet x, IsScalarOpt K (scalarObj u a f) xBar := by
  intro xBar hxBar
  let hReal : E → ℝ := fun z ↦ (scalarObj u a f z).toReal
  let Lset : Set E := {z ∈ K | scalarObj u a f (x 0) ≤ scalarObj u a f z}
  have hu_dom := (isBarrierUtility_iff.mp hu_bar).1
  have hf_cont : ∀ m, ContinuousOn (fun z ↦ f z m) K :=
    fun m ↦ (hf_diff m).continuous.continuousOn
  have hx0_sl := isSlaterPoint_of_algOneSeq hu_bar hseq 0
  have hx_mem_L : ∀ k, x k ∈ Lset := fun k ↦
    ⟨(scalarObj_strict_above_barrier_of_algOneSeq hu_bar hseq k).1,
      scalarObj_zero_le_of_algOneSeq hu_bar hseq k⟩
  have hxBar_L := Optimization.clusterSet_subset_of_eventually_mem
    (isClosed_scalarObj_upperLevelSet hK_closed hf_cont hu_dom hu_cont
      hx0_sl.mem_disagFeasibleSet).1 (Eventually.of_forall hx_mem_L) hxBar
  have hsl_of_L : ∀ z ∈ Lset, IsSlaterPoint K f a z := fun z hz ↦ isSlaterPoint_of_gt_barrier
    hu_bar hz.1 ((scalarObj_strict_above_barrier_of_algOneSeq hu_bar hseq 0).2.2.trans_le hz.2)
  have hxBar_sl := hsl_of_L xBar hxBar_L
  have hL_sub_open : Lset ⊆ slaterOpenSet f a := fun z hz ↦
    mem_slaterOpenSet_iff.mpr (isSlaterPoint_iff.mp (hsl_of_L z hz)).2
  have hgrad_lip := locallyLipschitzOn_gradient_scalarObj_slaterOpenSet (a := a) hf_diff hf_lip
    hu_diff hu_lip
  obtain ⟨KLip, hKLip⟩ := (hgrad_lip.mono hL_sub_open).exists_lipschitzOnWith_of_compact
    (isCompact_scalarObj_upperLevelSet hK_closed hf_cont hbdd hu_dom hu_cont
      hx0_sl.mem_disagFeasibleSet)
  let L : ℝ := max (KLip : ℝ) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlip_L : ∀ y ∈ Lset, ∀ z ∈ Lset, ‖∇ hReal y - ∇ hReal z‖ ≤ L * ‖y - z‖ :=
    fun y hy z hz ↦ by
      have h1 := hKLip.dist_le_mul y hy z hz; rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hdiff_sl : ∀ z ∈ slaterSet K f a, DifferentiableAt ℝ hReal z := fun z hz ↦
    differentiableAt_scalarObj_toReal_of_mem_slaterOpenSet hf_diff hu_diff
      (mem_slaterOpenSet_iff.mpr (isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hz)).2)
  have hγ := (isAlgOneSeq_iff.mp hseq).2.1
  let η : ℝ := min η₀ (δ * min 1 (2 * (1 - γ) * (1 / τ) / L))
  have hη_pos : 0 < η := lt_min hη₀ (mul_pos hδ.1 (lt_min zero_lt_one
    (div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hγ.2)) (one_div_pos.mpr hτ)) hL_pos)))
  have hα_ge : ∀ k, η ≤ α k := fun k ↦ by
    have hpg := projectedGradDir_ascent (hReal := hReal) hK_closed hK_conv
      (isSlaterPoint_iff.mp (isSlaterPoint_of_algOneSeq hu_bar hseq k)).1 hτ
    rw [← hd k] at hpg
    exact (min_le_min (hαBase k) le_rfl).trans (hα k ▸ le_of_isBacktrackStep hK_closed hK_conv
      hf_cont hf_conv hu_bar hu_mono hu_pseudo hu_cont hx0_sl hdiff_sl hlip_L hL_pos (hx_mem_L k)
      zero_lt_one (by simpa using hpg.2.1) (one_div_pos.mpr hτ) hγ hpg.1 hδ
      (hη₀.trans_le (hαBase k)) (hbt k))
  have hd_tendsto : Tendsto d atTop (𝓝 (0 : E)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_sq : Tendsto (fun k ↦ ‖d k‖ ^ 2) atTop (𝓝 0) := by
      have hη_sq := squeeze_zero (fun k ↦ mul_nonneg hη_pos.le (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hα_ge k) (sq_nonneg _))
        (tendsto_alpha_norm_sq_zero hK_closed hf_cont hbdd hu_bar hu_cont hseq)
      simpa only [zero_div, mul_div_cancel_left₀ _ hη_pos.ne'] using hη_sq.div_const η
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  let g : E → E := fun z ↦ Optimization.metricProj K (z + τ • ∇ hReal z) - z
  have hg_cont : ContinuousAt g xBar := ((Optimization.continuous_metricProj K).continuousAt.comp
    (continuousAt_id.add (continuousAt_const.smul (hgrad_lip.continuousOn.continuousAt
      ((isOpen_slaterOpenSet (a := a) fun m ↦ (hf_diff m).continuous).mem_nhds
        (hL_sub_open hxBar_L)))))).sub continuousAt_id
  have hg_zero : g xBar = 0 := eq_of_nhds_neBot ((Optimization.mem_clusterSet_iff.mp hxBar).map
    hg_cont (by rwa [tendsto_map'_iff, show g ∘ x = d from funext fun k ↦ (hd k).symm]))
  have hproj_iff := (Optimization.eq_metricProj_iff ⟨xBar, (isSlaterPoint_iff.mp hxBar_sl).1⟩
    hK_closed hK_conv).mp (sub_eq_zero.mp hg_zero).symm
  refine isScalarOpt_of_stationary_of_isBarrier hu_bar hu_mono hu_pseudo hK_conv hf_conv hxBar_sl
    (hdiff_sl xBar (mem_slaterSet_iff.mpr hxBar_sl)) fun y hy ↦ nonpos_of_mul_nonpos_right
    (by have := hproj_iff.2 y hy; rwa [show (xBar + τ • ∇ hReal xBar) - xBar = τ • ∇ hReal xBar
      by abel, real_inner_smul_left] at this) hτ

end Convergence

end Papers.arxiv_2401_13831

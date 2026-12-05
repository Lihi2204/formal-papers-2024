module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2411_09086.PiecewiseBV

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Weak* Solutions, Measure Pairing, and Steklov Density

Measure pairing on $C_0(\mathbb{R}, E)$, Stieltjes integration by parts, Steklov $C^1_c$ density,
the weak* regularity space $\mathcal{Z}$, the weak* residual measure $\mathcal{R}(u)$, and the
equivalent ODE, integral, and $C^1_c$ formulations of $BV$-weak* solutions from Section 2 of
Manas Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking scheme*
(`arXiv:2411.09086`), formalized under standard Lean axioms.

## Main declarations

* `measurePair`, `vectorMeasureToC0Dual`, `norm_vectorMeasureToC0Dual_le`,
  `measurePair_vectorMeasure_eq_neg_integral_deriv`, `steklovAvg`,
  `measurePair_eq_of_forall_contDiff_one`, `vectorMeasure_eq_of_forall_measurePair_eq`.
* `HasGelfandTimeDeriv`, `HasGelfandTimeDeriv.isFiniteMeasure_variation`, `MemBVWeakStarSpace`,
  `weakStarResidual`, `fluxDerivPair`, `IsBVWeakStarSolution`,
  `isBVWeakStarSolution_iff_residual_ae_zero`, `isBVWeakStarSolution_iff_forall_contDiff_one`.

## Source correspondence

* Measure pairing, Stieltjes IBP, and Steklov density: `measurePair`, `vectorMeasureToC0Dual`,
  `measurePair_vectorMeasure_eq_neg_integral_deriv`, `steklovAvg`,
  `measurePair_eq_of_forall_contDiff_one`, `vectorMeasure_eq_of_forall_measurePair_eq`.
* Weak* space $\mathcal{Z}$ (`\eqref{space}`), residual (`\label{def:resid}`, `\eqref{resid}`),
  and $BV$-weak* solutions (`\label{def:w*}`, `\eqref{w*ode}`, `\eqref{w*int}`, `\eqref{w*phi}`):
  `HasGelfandTimeDeriv`, `MemBVWeakStarSpace`, `weakStarResidual`, `IsBVWeakStarSolution`,
  `isBVWeakStarSolution_iff_residual_ae_zero`, `isBVWeakStarSolution_iff_forall_contDiff_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace ZeroAtInfty

/-! ### 1. Measure Pairing on $C_0(\mathbb{R}, E)$, Stieltjes IBP, and Steklov Density -/

section MeasurePairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairing of an $E$-valued vector measure $\mu$ against $\varphi : \mathbb{R} \to E$
via `innerSL ℝ`. -/
noncomputable def measurePair (μ : VectorMeasure ℝ E) (φ : ℝ → E) : ℝ :=
  ∫ᵛ x, φ x ∂[innerSL ℝ; μ]

/-- Definitional formula for `measurePair`. -/
theorem measurePair_def (μ : VectorMeasure ℝ E) (φ : ℝ → E) :
    measurePair μ φ = ∫ᵛ x, φ x ∂[innerSL ℝ; μ] := by
  rw [measurePair]

@[simp]
theorem measurePair_zero_left (φ : ℝ → E) : measurePair (0 : VectorMeasure ℝ E) φ = 0 := by
  simp [measurePair]

@[simp]
theorem measurePair_dirac (a : ℝ) (v : E) (φ : ℝ → E) :
    measurePair (VectorMeasure.dirac a v) φ = ⟪φ a, v⟫ := by
  simp [measurePair, innerSL_apply_apply ℝ]

theorem measurePair_add_left {μ ν : VectorMeasure ℝ E} {φ : ℝ → E}
    (hμ : μ.Integrable φ) (hν : ν.Integrable φ) :
    measurePair (μ + ν) φ = measurePair μ φ + measurePair ν φ :=
  VectorMeasure.integral_add_vectorMeasure hμ hν

theorem measurePair_finset_sum_left {ι : Type*} (s : Finset ι) (μ : ι → VectorMeasure ℝ E)
    {φ : ℝ → E} (hμ : ∀ i ∈ s, (μ i).Integrable φ) :
    measurePair (∑ i ∈ s, μ i) φ = ∑ i ∈ s, measurePair (μ i) φ :=
  VectorMeasure.integral_finsetSum_vectorMeasure hμ

theorem measurePair_smul_left (c : ℝ) (μ : VectorMeasure ℝ E) (φ : ℝ → E) :
    measurePair (c • μ) φ = c * measurePair μ φ := by
  simp [measurePair, smul_eq_mul]

private lemma integrable_of_cont_bdd {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : VectorMeasure ℝ F} [IsFiniteMeasure μ.variation] {φ : ℝ → G} (hcont : Continuous φ)
    (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) : μ.Integrable φ :=
  MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall hC)

private lemma integrable_of_cont_supp {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : VectorMeasure ℝ F} [IsFiniteMeasure μ.variation] {φ : ℝ → G} (hcont : Continuous φ)
    (hsupp : HasCompactSupport φ) : μ.Integrable φ := by
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
  exact integrable_of_cont_bdd hcont C hC

private lemma bv_norm_bound {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hg : BoundedVariationOn g Set.univ) : ∃ C, ∀ x, ‖g x‖ ≤ C :=
  ⟨‖g 0‖ + (eVariationOn g Set.univ).toReal, fun x ↦ by
    have hd := hg.dist_le (mem_univ (0 : ℝ)) (mem_univ x)
    rw [dist_comm, dist_eq_norm_sub] at hd
    exact (norm_le_norm_add_norm_sub' _ _).trans (by linarith)⟩

/-- Continuous dual embedding $\mu \mapsto (\varphi \mapsto \int \langle \varphi, d\mu \rangle)$
into `StrongDual ℝ C₀(ℝ, E)`. -/
noncomputable def vectorMeasureToC0Dual (μ : VectorMeasure ℝ E)
    [IsFiniteMeasure μ.variation] : StrongDual ℝ C₀(ℝ, E) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ measurePair μ φ
      map_add' := fun φ ψ ↦ VectorMeasure.integral_add
        (integrable_of_cont_bdd φ.continuous ‖φ‖ fun x ↦
          BoundedContinuousFunction.norm_coe_le_norm φ.toBCF x)
        (integrable_of_cont_bdd ψ.continuous ‖ψ‖ fun x ↦
          BoundedContinuousFunction.norm_coe_le_norm ψ.toBCF x)
      map_smul' := fun c φ ↦ by
        simpa [measurePair, smul_eq_mul] using
          VectorMeasure.integral_smul (B := innerSL ℝ) (μ := μ) (f := φ) c }
    (μ.variation.real Set.univ)
    fun φ ↦ by
      have hle := VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ) (B := innerSL ℝ)
        (C := ‖φ‖) (Eventually.of_forall fun x ↦
          BoundedContinuousFunction.norm_coe_le_norm φ.toBCF x)
      calc ‖measurePair μ φ‖
        _ ≤ ‖φ‖ * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ * μ.variation.real Set.univ := hle
        _ ≤ ‖φ‖ * 1 * μ.variation.real Set.univ := by gcongr; exact norm_innerSL_le ℝ
        _ = μ.variation.real Set.univ * ‖φ‖ := by ring

@[simp]
theorem vectorMeasureToC0Dual_apply (μ : VectorMeasure ℝ E) [IsFiniteMeasure μ.variation]
    (φ : C₀(ℝ, E)) : vectorMeasureToC0Dual μ φ = measurePair μ φ := by
  rw [vectorMeasureToC0Dual]; rfl

/-- Operator norm bound $\lVert \mu \rVert_{C_0^*} \le |\mu|(\mathbb{R})$. -/
theorem norm_vectorMeasureToC0Dual_le (μ : VectorMeasure ℝ E) [IsFiniteMeasure μ.variation] :
    ‖vectorMeasureToC0Dual μ‖ ≤ μ.variation.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

private lemma measurePair_vectorMeasure_coord_sum [CompleteSpace E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {g : ℝ → E} (hg : BoundedVariationOn g Set.univ) {φ : ℝ → E}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    measurePair hg.vectorMeasure φ =
      ∑ i, ⟪b i, ∫ᵛ x, ⟪b i, φ x⟫ ∂•hg.vectorMeasure⟫ := by
  have hcoord : ∀ x, φ x = ∑ i, ⟪b i, φ x⟫ • b i := fun x ↦ (b.sum_repr' (φ x)).symm
  conv_lhs => rw [measurePair_def, show φ = fun x ↦ ∑ i, ⟪b i, φ x⟫ • b i from funext hcoord]
  rw [VectorMeasure.integral_finsetSum (f := fun i x ↦ ⟪b i, φ x⟫ • b i) Finset.univ fun i _ ↦
      integrable_of_cont_supp (μ := hg.vectorMeasure)
        ((continuous_const.inner hφ.continuous).smul continuous_const)
        ((hcφ.comp_left (inner_zero_right (b i))).smul_right)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_i : hg.vectorMeasure.Integrable (fun x ↦ ⟪b i, φ x⟫) :=
    integrable_of_cont_supp (μ := hg.vectorMeasure) (continuous_const.inner hφ.continuous)
      (hcφ.comp_left (inner_zero_right (b i)))
  have hsmul_eq : (fun x ↦ ⟪b i, φ x⟫ • b i) =
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b i) ⟪b i, φ x⟫ := by
    ext x; simp
  rw [hsmul_eq, ← innerSL_apply_apply ℝ,
    VectorMeasure.continuousLinearMap_apply_integral (C := innerSL ℝ (b i)) hint_i,
    VectorMeasure.integral_continuousLinearMap_comp (f := fun x ↦ ⟪b i, φ x⟫)
      (C := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b i)) hint_i]
  refine congrArg (fun B ↦ ∫ᵛ x, ⟪b i, φ x⟫ ∂[B; hg.vectorMeasure]) ?_
  ext v; simp [innerSL_apply_apply ℝ, real_inner_comm]

private lemma inner_vectorMeasure_integral_eq_neg_integral_deriv [CompleteSpace E]
    (v : E) {g : ℝ → E} (hg : BoundedVariationOn g Set.univ) {ψ : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    ⟪v, ∫ᵛ x, ψ x ∂•hg.vectorMeasure⟫ = - ∫ x, ⟪g x, deriv ψ x • v⟫ := by
  have hae_right : g =ᵐ[volume] Function.rightLim g := by
    filter_upwards [compl_mem_ae_iff.mpr (hg.countable_not_continuousAt.measure_zero volume)]
      with x hx
    exact (rightLim_eq_of_tendsto ((not_not.mp hx).tendsto.mono_left nhdsWithin_le_nhds)).symm
  have hibp := VectorMeasure.integral_deriv_smul_apply_Iic_eq_neg_integral hg.vectorMeasure
    hψ_cd hψ_supp
  rw [show ∫ᵛ x, ψ x ∂•hg.vectorMeasure = - ∫ x, deriv ψ x • hg.vectorMeasure (Iic x) by
      rw [hibp, neg_neg], inner_neg_right]
  congr 1
  simp_rw [hg.vectorMeasure_Iic, smul_sub]
  have hd_int : Integrable (deriv ψ) :=
    (hψ_cd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hψ_supp.deriv
  obtain ⟨C, hC⟩ := bv_norm_bound hg.rightLim
  have hr_int : Integrable (fun x ↦ deriv ψ x • Function.rightLim g x) :=
    (hd_int.norm.const_mul C).mono'
      ((hψ_cd.continuous_deriv le_rfl).aestronglyMeasurable.smul
        hg.rightLim.stronglyMeasurable.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))
  have h0 : ∫ x, deriv ψ x = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x ↦ (hψ_cd.differentiable one_ne_zero x).hasDerivAt) hd_int
      (hψ_cd.continuous.integrable_of_hasCompactSupport hψ_supp)
  rw [integral_sub hr_int (hd_int.smul_const _), integral_smul_const, h0, zero_smul, sub_zero,
    ← innerSL_apply_apply ℝ, ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hr_int]
  exact integral_congr_ae <| hae_right.mono fun x hx ↦ by
    dsimp only
    rw [innerSL_apply_apply ℝ, inner_smul_right, inner_smul_right, real_inner_comm v, ← hx]

private lemma measurePair_vectorMeasure_eq_neg_integral_deriv_of_basis [CompleteSpace E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {g : ℝ → E} (hg : BoundedVariationOn g Set.univ) {φ : ℝ → E}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    measurePair hg.vectorMeasure φ = - ∫ x, ⟪g x, deriv φ x⟫ := by
  have hcd_i : ∀ i, ContDiff ℝ 1 (fun y ↦ ⟪b i, φ y⟫) := fun i ↦
    (funext fun y ↦ (innerSL_apply_apply ℝ (b i) (φ y)).symm) ▸ (innerSL ℝ (b i)).contDiff.comp hφ
  have hsupp_i : ∀ i, HasCompactSupport (fun y ↦ ⟪b i, φ y⟫) := fun i ↦
    hcφ.comp_left (inner_zero_right (b i))
  have hcoord : ∀ x, φ x = ∑ i, ⟪b i, φ x⟫ • b i := fun x ↦ (b.sum_repr' (φ x)).symm
  have hdcoord : ∀ x, deriv φ x = ∑ i, deriv (fun y ↦ ⟪b i, φ y⟫) x • b i := fun x ↦ by
    have hsum : HasDerivAt (fun y ↦ ∑ i, ⟪b i, φ y⟫ • b i)
        (∑ i, deriv (fun y ↦ ⟪b i, φ y⟫) x • b i) x :=
      HasDerivAt.fun_sum fun i _ ↦
        ((hcd_i i).differentiable one_ne_zero x).hasDerivAt.smul_const _
    have hfun : (fun y ↦ ∑ i, ⟪b i, φ y⟫ • b i) = φ := funext fun y ↦ (hcoord y).symm
    exact (hfun ▸ hsum).deriv
  rw [measurePair_vectorMeasure_coord_sum b hg hφ hcφ,
    Finset.sum_congr rfl fun i _ ↦ inner_vectorMeasure_integral_eq_neg_integral_deriv (b i) hg
      (hcd_i i) (hsupp_i i),
    Finset.sum_neg_distrib]
  congr 1
  obtain ⟨Cg, hCg⟩ := bv_norm_bound hg
  rw [← integral_finsetSum Finset.univ fun i _ ↦ by
    have hci : Continuous (fun x ↦ deriv (fun y ↦ ⟪b i, φ y⟫) x • b i) :=
      ((hcd_i i).continuous_deriv le_rfl).smul continuous_const
    have hs_i : HasCompactSupport (deriv fun y ↦ ⟪b i, φ y⟫) := (hsupp_i i).deriv
    exact ((hci.integrable_of_hasCompactSupport hs_i.smul_right).norm.const_mul Cg).mono'
      (hg.stronglyMeasurable.aestronglyMeasurable.inner hci.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hCg x) (norm_nonneg _)))]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦ by
    dsimp only; rw [← inner_sum, ← hdcoord x]

/-- **Stieltjes integration by parts** for $g \in BV(\mathbb{R}, E)$ and
$\varphi \in C^1_c(\mathbb{R}, E)$:
$\langle \mathbb{D} g, \varphi \rangle = -\int \langle g(x), \varphi'(x) \rangle\,dx$. -/
theorem measurePair_vectorMeasure_eq_neg_integral_deriv [CompleteSpace E] [FiniteDimensional ℝ E]
    {g : ℝ → E} (hg : BoundedVariationOn g Set.univ) {φ : ℝ → E}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    measurePair hg.vectorMeasure φ = - ∫ x, ⟪g x, deriv φ x⟫ :=
  measurePair_vectorMeasure_eq_neg_integral_deriv_of_basis (stdOrthonormalBasis ℝ E) hg hφ hcφ

/-- Steklov average $S_h \varphi(x) = h⁻¹ \int_x^{x+h} \varphi(y)\,dy$. -/
noncomputable def steklovAvg (h : ℝ) (φ : ℝ → E) (x : ℝ) : E :=
  h⁻¹ • ∫ y in x..(x + h), φ y

private lemma contDiff_one_steklovAvg [CompleteSpace E] {h : ℝ} {φ : ℝ → E} (hφ : Continuous φ) :
    ContDiff ℝ 1 (steklovAvg h φ) := by
  have hd : ∀ x, HasDerivAt (steklovAvg h φ) (h⁻¹ • (φ (x + h) - φ x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..(t + h), φ y) (φ (x + h)) x := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x + h)
          (hφ.intervalIntegrable _ _) hφ.stronglyMeasurable.stronglyMeasurableAtFilter
          hφ.continuousAt).scomp x ((hasDerivAt_id x).add_const h)
    have h2 := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x)
      (hφ.intervalIntegrable _ _) hφ.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
    have hsub := h1.sub h2
    have heq : ((fun t ↦ ∫ y in (0 : ℝ)..(t + h), φ y) - fun t ↦ ∫ y in (0 : ℝ)..t, φ y) =
        fun t ↦ ∫ y in t..(t + h), φ y := funext fun t ↦
      (Pi.sub_apply _ _ t).trans <|
        intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable _ _)
          (hφ.intervalIntegrable _ _)
    rw [heq] at hsub
    exact hsub.const_smul h⁻¹
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv (steklovAvg h φ) = fun x ↦ h⁻¹ • (φ (x + h) - φ x) from
    funext fun x ↦ (hd x).deriv]
  exact continuous_const.smul ((hφ.comp (continuous_id.add continuous_const)).sub hφ)

private lemma steklovAvg_eq_zero_outside_ball {h R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {φ : ℝ → E}
    (hR : tsupport φ ⊆ Metric.closedBall 0 R) {x : ℝ}
    (hx : x ∉ Icc (-(max R 0 + 1)) (max R 0 + 1)) : steklovAvg h φ x = 0 := by
  rw [steklovAvg, intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun hy' ↦ hx ⟨?_, ?_⟩,
    smul_zero]
  · have hyR := abs_le.mp (by simpa [Real.dist_eq] using hR hy')
    linarith [hy.2, hyR.1, le_max_left R 0]
  · have hyR := abs_le.mp (by simpa [Real.dist_eq] using hR hy')
    linarith [hy.1, hyR.2, le_max_left R 0]

private lemma hasCompactSupport_steklovAvg {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {φ : ℝ → E}
    (hsupp : HasCompactSupport φ) : HasCompactSupport (steklovAvg h φ) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(max R 0 + 1)) (b := max R 0 + 1))
    fun x hx ↦ by by_contra hxK; exact hx (steklovAvg_eq_zero_outside_ball hh hh1 hR hxK)

private lemma tendstoUniformly_steklovAvg [CompleteSpace E] {φ : ℝ → E} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    TendstoUniformly (fun h x ↦ steklovAvg h φ x) φ (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (hsupp.uniformContinuous_of_continuous hφ) (ε / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh0, hhδ⟩ x
  rw [dist_comm, dist_eq_norm, steklovAvg]
  have hconst : φ x = h⁻¹ • ∫ _ in x..(x + h), φ x := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh0.ne',
      one_smul]
  rw [hconst, ← smul_sub, ← intervalIntegral.integral_sub (hφ.intervalIntegrable _ _)
    intervalIntegrable_const, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh0.le)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h) (C := ε / 2)
    fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]
      exact (dist_eq_norm (φ y) (φ x) ▸ huc hdist).le
  rw [add_sub_cancel_left, abs_of_pos hh0] at hbd
  calc h⁻¹ * ‖∫ y in x..(x + h), (φ y - φ x)‖ ≤ h⁻¹ * (ε / 2 * h) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh0.le)
    _ = ε / 2 := by field_simp [hh0.ne']
    _ < ε := by linarith

/-- **Steklov density**: two finite-variation vector measures agreeing on all $C^1_c$ test
functions agree on all $C_c$ test functions. -/
theorem measurePair_eq_of_forall_contDiff_one [CompleteSpace E] {μ ν : VectorMeasure ℝ E}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ φ : ℝ → E, ContDiff ℝ 1 φ → HasCompactSupport φ → measurePair μ φ = measurePair ν φ)
    {φ : ℝ → E} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    measurePair μ φ = measurePair ν φ := by
  have hunif := tendstoUniformly_steklovAvg hφ hcφ
  have hlim : ∀ (ρ : VectorMeasure ℝ E) [IsFiniteMeasure ρ.variation],
      Tendsto (fun r ↦ measurePair ρ (steklovAvg r φ)) (𝓝[>] (0 : ℝ)) (𝓝 (measurePair ρ φ)) := by
    intro ρ _
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := ρ.variation.real Set.univ + 1
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / M) (div_pos hε (by positivity)),
      Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
    rw [Real.dist_eq, measurePair_def, measurePair_def, ← VectorMeasure.integral_sub
      (integrable_of_cont_supp (contDiff_one_steklovAvg hφ).continuous
        (hasCompactSupport_steklovAvg hr0 hr1.le hcφ)) (integrable_of_cont_supp hφ hcφ)]
    have hnorm := VectorMeasure.norm_integral_le_of_norm_le_const (μ := ρ) (B := innerSL ℝ)
      (C := ε / M) (Eventually.of_forall fun x ↦ by
        have hx := hr x; rw [dist_comm, dist_eq_norm] at hx; exact hx.le)
    calc |∫ᵛ x, (steklovAvg r φ - φ) x ∂[innerSL ℝ; ρ]|
      _ ≤ (ε / M) * 1 * ρ.variation.real Set.univ :=
          hnorm.trans (by gcongr; exact norm_innerSL_le ℝ)
      _ = ε * (ρ.variation.real Set.univ / M) := by ring
      _ < ε * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr (lt_add_one _)
      _ = ε := mul_one ε
  exact tendsto_nhds_unique ((hlim μ).congr' <|
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r ⟨hr0, hr1⟩ ↦
      h _ (contDiff_one_steklovAvg hφ) (hasCompactSupport_steklovAvg hr0 hr1.le hcφ)) (hlim ν)

private noncomputable def tentFun (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (min ((n + 1 : ℝ) * (x - (a - ((n + 1 : ℝ))⁻¹)))
    ((n + 1 : ℝ) * ((b + ((n + 1 : ℝ))⁻¹) - x))))

private lemma tentFun_tendsto_measurePair (ρ : VectorMeasure ℝ E)
    [IsFiniteMeasure ρ.variation] (a b : ℝ) (v : E) :
    Tendsto (fun n ↦ measurePair ρ (fun x ↦ tentFun a b n x • v)) atTop
      (𝓝 ⟪v, ρ (Icc a b)⟫) := by
  have hcont : ∀ n, Continuous (tentFun a b n) := fun n ↦ by unfold tentFun; fun_prop
  have hbd : ∀ n x, ‖tentFun a b n x • v‖ ≤ ‖v‖ := fun n x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ tentFun a b n x from le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))
  have hlim : ∀ x, Tendsto (fun n ↦ tentFun a b n x • v) atTop
      (𝓝 ((Icc a b).indicator (fun _ ↦ v) x)) := fun x ↦ by
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have h1 : 1 ≤ (n + 1 : ℝ) * (x - (a - ((n + 1 : ℝ))⁻¹)) := by
        calc (1 : ℝ) = (n + 1 : ℝ) * ((n + 1 : ℝ))⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hpos.le
      have h2 : 1 ≤ (n + 1 : ℝ) * ((b + ((n + 1 : ℝ))⁻¹) - x) := by
        calc (1 : ℝ) = (n + 1 : ℝ) * ((n + 1 : ℝ))⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hpos.le
      simp [tentFun, min_eq_left (le_min h1 h2)]
    · rw [indicator_of_notMem hx]
      rcases not_and_or.mp hx with hlt | hgt
      · obtain ⟨N, hN⟩ := exists_nat_gt ((a - x)⁻¹)
        refine tendsto_const_nhds.congr' <| (Filter.eventually_ge_atTop N).mono fun n hn ↦ ?_
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hinv : ((n + 1 : ℝ))⁻¹ < a - x := by
          rw [inv_lt_comm₀ hpos (sub_pos.mpr (not_le.mp hlt))]
          exact hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
        have h0 : tentFun a b n x = 0 := max_eq_left <| (min_le_right _ _).trans <|
          (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith))
        simp [h0]
      · obtain ⟨N, hN⟩ := exists_nat_gt ((x - b)⁻¹)
        refine tendsto_const_nhds.congr' <| (Filter.eventually_ge_atTop N).mono fun n hn ↦ ?_
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hinv : ((n + 1 : ℝ))⁻¹ < x - b := by
          rw [inv_lt_comm₀ hpos (sub_pos.mpr (not_le.mp hgt))]
          exact hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
        have h0 : tentFun a b n x = 0 := max_eq_left <| (min_le_right _ _).trans <|
          (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith))
        simp [h0]
  simpa [measurePair_def, VectorMeasure.integral_indicator measurableSet_Icc,
    VectorMeasure.setIntegral_const, innerSL_apply_apply ℝ] using
    VectorMeasure.tendsto_integral_filter_of_norm_le_const (μ := ρ) (B := innerSL ℝ)
      (Eventually.of_forall fun n ↦ ((hcont n).smul continuous_const).aestronglyMeasurable)
      ⟨‖v‖, Eventually.of_forall fun n ↦ Eventually.of_forall (hbd n)⟩
      (Eventually.of_forall hlim)

private lemma hasCompactSupport_tentFun (a b : ℝ) (n : ℕ) :
    HasCompactSupport (tentFun a b n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a - 1) (b := b + 1))
    fun x hx ↦ ?_
  by_contra hnot; apply hx
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hinv : ((n + 1 : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rcases not_and_or.mp hnot with h1 | h2
  · exact max_eq_left <| (min_le_right _ _).trans <| (min_le_left _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith [not_le.mp h1]))
  · exact max_eq_left <| (min_le_right _ _).trans <| (min_le_right _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith [not_le.mp h2]))

/-- Two finite-variation vector measures agreeing on all $C_c$ test functions are equal. -/
theorem vectorMeasure_eq_of_forall_measurePair_eq {μ ν : VectorMeasure ℝ E}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ φ : ℝ → E, Continuous φ → HasCompactSupport φ → measurePair μ φ = measurePair ν φ) :
    μ = ν :=
  VectorMeasure.ext_of_Icc _ _ fun a b _ ↦ ext_inner_left ℝ fun v ↦
    tendsto_nhds_unique
      ((funext fun n ↦ h _ ((by unfold tentFun; fun_prop : Continuous (tentFun a b n)).smul
        continuous_const) (hasCompactSupport_tentFun a b n).smul_right) ▸
        tentFun_tendsto_measurePair μ a b v)
      (tentFun_tendsto_measurePair ν a b v)

end MeasurePairing

/-! ### 2. Weak* Space $\mathcal{Z}$, Residual $\mathcal{R}(u)$, and $BV$-Weak* Solutions -/

section WeakStarSolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gelfand time-derivative predicate on a time set $I \subseteq \mathbb{R}$. -/
@[expose]
def HasGelfandTimeDeriv (g : ℝ → ℝ → E) (I : Set ℝ) (g' : ℝ → VectorMeasure ℝ E) : Prop :=
  (∃ M : ℝ≥0, ∀ t ∈ I, (g' t).variation Set.univ ≤ M) ∧
  ∀ φ : ℝ → E, Continuous φ → HasCompactSupport φ →
    ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ →
      IntervalIntegrable (fun s ↦ measurePair (g' s) φ) volume t₁ t₂ ∧
      ∫ x, ⟪g t₂ x - g t₁ x, φ x⟫ = ∫ s in t₁..t₂, measurePair (g' s) φ

omit [CompleteSpace E] in
/-- From `HasGelfandTimeDeriv`, each `g' t` ($t \in I$) has finite total variation. -/
theorem HasGelfandTimeDeriv.isFiniteMeasure_variation {g : ℝ → ℝ → E} {I : Set ℝ}
    {g' : ℝ → VectorMeasure ℝ E} (h : HasGelfandTimeDeriv g I g') {t : ℝ} (ht : t ∈ I) :
    IsFiniteMeasure (g' t).variation := by
  obtain ⟨M, hM⟩ := h.1; exact ⟨(hM t ht).trans_lt ENNReal.coe_lt_top⟩

/-- Weak* regularity space $\mathcal{Z}$ on a time set $I \subseteq \mathbb{R}$. -/
@[expose]
def MemBVWeakStarSpace (q f : E → E) (I : Set ℝ) (u : ℝ → ℝ → E) : Prop :=
  (∃ Vf : ℝ≥0, ∀ t ∈ I, eVariationOn (f ∘ u t) Set.univ ≤ Vf) ∧
  (∃ Vq : ℝ≥0, ∀ t ∈ I, eVariationOn (q ∘ u t) Set.univ ≤ Vq) ∧
  ∃ q' : ℝ → VectorMeasure ℝ E, HasGelfandTimeDeriv (fun t x ↦ q (u t x)) I q'

/-- The weak* residual measure $\mathcal{R}(u)(t) = q(u(\cdot, t))' + \mathbb{D}f(u(\cdot, t))$. -/
noncomputable def weakStarResidual {g : ℝ → E} (hf : BoundedVariationOn g Set.univ)
    (q't : VectorMeasure ℝ E) : VectorMeasure ℝ E :=
  q't + hf.vectorMeasure

omit [InnerProductSpace ℝ E] in
/-- Definitional formula for `weakStarResidual`. -/
theorem weakStarResidual_def {g : ℝ → E} (hf : BoundedVariationOn g Set.univ)
    (q't : VectorMeasure ℝ E) : weakStarResidual hf q't = q't + hf.vectorMeasure := by
  rw [weakStarResidual]

/-- Pairing of the spatial derivative measure $\mathbb{D}g$ against $\varphi$ when
`BoundedVariationOn g Set.univ`, and `0` otherwise. -/
noncomputable def fluxDerivPair (g : ℝ → E) (φ : ℝ → E) : ℝ := by
  classical
  exact if hg : BoundedVariationOn g Set.univ then measurePair hg.vectorMeasure φ else 0

theorem fluxDerivPair_of_bv {g : ℝ → E} (hg : BoundedVariationOn g Set.univ) (φ : ℝ → E) :
    fluxDerivPair g φ = measurePair hg.vectorMeasure φ := by
  classical rw [fluxDerivPair, dite_eq_left hg]

/-- A **$BV$-weak* solution** on $I \subseteq \mathbb{R}$. -/
@[expose]
def IsBVWeakStarSolution (q f : E → E) (I : Set ℝ) (u₀ : ℝ → E) (u : ℝ → ℝ → E) : Prop :=
  u 0 = u₀ ∧
  (∃ Vf : ℝ≥0, ∀ t ∈ I, eVariationOn (f ∘ u t) Set.univ ≤ Vf) ∧
  (∃ Vq : ℝ≥0, ∀ t ∈ I, eVariationOn (q ∘ u t) Set.univ ≤ Vq) ∧
  ∀ t ∈ I, 0 ≤ t → ∀ φ : ℝ → E, Continuous φ → HasCompactSupport φ →
    IntervalIntegrable (fun s ↦ fluxDerivPair (f ∘ u s) φ) volume 0 t ∧
    (∫ x, ⟪q (u t x) - q (u₀ x), φ x⟫) + ∫ s in (0 : ℝ)..t, fluxDerivPair (f ∘ u s) φ = 0

private lemma ae_zero_on_Ico_of_integral_zero {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hint : ∀ t ∈ Ico 0 T, IntervalIntegrable g volume 0 t)
    (hzero : ∀ t ∈ Ico 0 T, ∫ s in (0 : ℝ)..t, g s = 0) :
    ∀ᵐ s ∂(volume.restrict (Ico 0 T)), g s = 0 := by
  have hIcc : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Icc 0 (T - T / (n + 2 : ℝ)))), g s = 0 := fun n ↦ by
    have hTn_lt : T - T / (n + 2 : ℝ) < T := by
      linarith [div_pos hT (by positivity : (0 : ℝ) < n + 2)]
    have hTn_nn : 0 ≤ T - T / (n + 2 : ℝ) := by
      linarith [div_le_self hT.le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 2)]
    let b := T - T / (n + 2 : ℝ)
    have hInt : Integrable g (volume.restrict (Icc 0 b)) := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact (hint b ⟨hTn_nn, hTn_lt⟩).1
    have hwd : (volume.restrict (Icc 0 b)).withDensityᵥ g = 0 := by
      refine VectorMeasure.ext_of_Icc _ _ fun c d hcd ↦ ?_
      rw [withDensityᵥ_apply hInt measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Icc_inter_Icc, zero_apply]
      by_cases hle : max c 0 ≤ min d b
      · have h0 : 0 ≤ max c 0 := le_max_right c 0
        have hb : min d b ≤ b := min_le_right d b
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hle]
        have h1 := hzero (max c 0) ⟨h0, (hle.trans hb).trans_lt hTn_lt⟩
        have h2 := hzero (min d b) ⟨h0.trans hle, hb.trans_lt hTn_lt⟩
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hint (max c 0) ⟨h0, (hle.trans hb).trans_lt hTn_lt⟩)
          ((hint (min d b) ⟨h0.trans hle, hb.trans_lt hTn_lt⟩).mono_set
            (by rw [uIcc_of_le (h0.trans hle), uIcc_of_le hle]; exact Icc_subset_Icc_left h0))
        linarith
      · rw [Icc_eq_empty hle, setIntegral_empty]
    exact hInt.ae_eq_of_withDensityᵥ_eq (g := 0) (integrable_zero _ _ _)
      (hwd.trans withDensityᵥ_zero.symm)
  have hunion : Ico 0 T = ⋃ n : ℕ, Icc 0 (T - T / (n + 2 : ℝ)) := by
    ext x; simp only [mem_Ico, mem_iUnion, mem_Icc]
    refine ⟨fun ⟨hx0, hxT⟩ ↦ ?_, fun ⟨n, hx0, hxn⟩ ↦
      ⟨hx0, hxn.trans_lt (by linarith [div_pos hT (by positivity : (0 : ℝ) < n + 2)])⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (T / (T - x))
    refine ⟨n, hx0, ?_⟩
    have hdiv : T / (n + 2 : ℝ) < T - x := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ (sub_pos.mpr hxT)).mp (hn.trans (by linarith : (n : ℝ) < n + 2))
      linarith
    linarith
  rw [hunion, ae_restrict_iUnion_iff]; exact hIcc

/-- **Equivalence between the measure-ODE and integral weak* formulations** on $[0, T)$ ($T > 0$):
a trajectory in $\mathcal{Z}$ with initial trace $u_0$ is a $BV$-weak* solution iff its residual
vanishes for almost every $s \in [0, T)$. -/
theorem isBVWeakStarSolution_iff_residual_ae_zero [TopologicalSpace.SeparableSpace E]
    {q f : E → E} {T : ℝ} (hT : 0 < T) {u₀ : ℝ → E} {u : ℝ → ℝ → E}
    {q' : ℝ → VectorMeasure ℝ E} (hu0 : u 0 = u₀)
    (hVf : ∃ Vf : ℝ≥0, ∀ t ∈ Ico 0 T, eVariationOn (f ∘ u t) Set.univ ≤ Vf)
    (hVq : ∃ Vq : ℝ≥0, ∀ t ∈ Ico 0 T, eVariationOn (q ∘ u t) Set.univ ≤ Vq)
    (hq' : HasGelfandTimeDeriv (fun t x ↦ q (u t x)) (Ico 0 T) q')
    (hf_int : ∀ t ∈ Ico 0 T, ∀ φ : ℝ → E, Continuous φ → HasCompactSupport φ →
      IntervalIntegrable (fun s ↦ fluxDerivPair (f ∘ u s) φ) volume 0 t) :
    IsBVWeakStarSolution q f (Ico 0 T) u₀ u ↔
      ∀ᵐ s ∂(volume.restrict (Ico 0 T)),
        ∀ hs : BoundedVariationOn (f ∘ u s) Set.univ, weakStarResidual hs (q' s) = 0 := by
  have hbv : ∀ s ∈ Ico 0 T, BoundedVariationOn (f ∘ u s) Set.univ := fun s hs ↦ by
    obtain ⟨Vf, hVf'⟩ := hVf; exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf' s hs)
  constructor
  · intro hsol
    have hpair_ae : ∀ φ : ℝ → E, Continuous φ → HasCompactSupport φ →
        ∀ᵐ s ∂(volume.restrict (Ico 0 T)),
          ∀ hs : BoundedVariationOn (f ∘ u s) Set.univ,
            measurePair (weakStarResidual hs (q' s)) φ = 0 := fun φ hφ hcφ ↦ by
      have hg_ae := ae_zero_on_Ico_of_integral_zero hT
        (g := fun s ↦ measurePair (q' s) φ + fluxDerivPair (f ∘ u s) φ)
        (fun t ht ↦ (hq'.2 φ hφ hcφ 0 ⟨le_rfl, hT⟩ t ht ht.1).1.add (hf_int t ht φ hφ hcφ))
        (fun t ht ↦ by
          have hq_ftc : ∫ x, ⟪q (u t x) - q (u₀ x), φ x⟫ =
              ∫ s in (0 : ℝ)..t, measurePair (q' s) φ := by
            simpa only [hu0] using (hq'.2 φ hφ hcφ 0 ⟨le_rfl, hT⟩ t ht ht.1).2
          rw [intervalIntegral.integral_add (hq'.2 φ hφ hcφ 0 ⟨le_rfl, hT⟩ t ht ht.1).1
            (hf_int t ht φ hφ hcφ), ← hq_ftc]
          exact (hsol.2.2.2 t ht ht.1 φ hφ hcφ).2)
      filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ico] with s hs hsI hbv_s
      have : IsFiniteMeasure (q' s).variation := hq'.isFiniteMeasure_variation hsI
      rw [weakStarResidual_def, measurePair_add_left (integrable_of_cont_supp hφ hcφ)
        (integrable_of_cont_supp hφ hcφ), ← fluxDerivPair_of_bv hbv_s]
      exact hs
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
    have : Countable D := hD_cnt.to_subtype
    have hall : ∀ᵐ s ∂(volume.restrict (Ico 0 T)),
        ∀ (p : ℚ × ℚ × ℕ × D), ∀ hs : BoundedVariationOn (f ∘ u s) Set.univ,
          measurePair (weakStarResidual hs (q' s))
            (fun x ↦ tentFun (p.1 : ℝ) (p.2.1 : ℝ) p.2.2.1 x • (p.2.2.2 : E)) = 0 :=
      ae_all_iff.mpr fun ⟨a, b, n, v⟩ ↦ hpair_ae _
        ((by unfold tentFun; fun_prop : Continuous (tentFun (a : ℝ) (b : ℝ) n)).smul
          continuous_const)
        (hasCompactSupport_tentFun _ _ n).smul_right
    filter_upwards [hall, ae_restrict_mem measurableSet_Ico] with s hs hsI hbv_s
    have hq_fin : IsFiniteMeasure (q' s).variation := hq'.isFiniteMeasure_variation hsI
    have hf_fin : IsFiniteMeasure hbv_s.vectorMeasure.variation := inferInstance
    let ρ := weakStarResidual hbv_s (q' s)
    have hρ_fin : IsFiniteMeasure ρ.variation := ⟨by
      dsimp only [ρ]; rw [weakStarResidual_def]
      exact lt_of_le_of_lt (VectorMeasure.variation_add_le Set.univ)
        (ENNReal.add_lt_top.mpr ⟨hq_fin.measure_univ_lt_top, hf_fin.measure_univ_lt_top⟩)⟩
    refine VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
    rw [zero_apply]
    have hrat_eq : ∀ q₁ q₂ : ℚ, q₁ ≤ q₂ → ρ (Icc (q₁ : ℝ) (q₂ : ℝ)) = 0 := fun q₁ q₂ _ ↦ by
      refine ext_inner_left ℝ fun v ↦ ?_
      rw [inner_zero_right]
      have hD_zero : ∀ w : D, ⟪(w : E), ρ (Icc (q₁ : ℝ) (q₂ : ℝ))⟫ = 0 := fun w ↦
        tendsto_nhds_unique
          ((show (fun n ↦ measurePair ρ (fun x ↦ tentFun (q₁ : ℝ) (q₂ : ℝ) n x • (w : E))) = 0 from
            funext fun n ↦ hs ⟨q₁, q₂, n, w⟩ hbv_s) ▸ tentFun_tendsto_measurePair ρ q₁ q₂ w)
          tendsto_const_nhds
      have hcl : IsClosed {w : E | ⟪w, ρ (Icc (q₁ : ℝ) (q₂ : ℝ))⟫ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub_D : D ⊆ {w : E | ⟪w, ρ (Icc (q₁ : ℝ) (q₂ : ℝ))⟫ = 0} := fun w hw ↦ hD_zero ⟨w, hw⟩
      have huniv : univ ⊆ {w : E | ⟪w, ρ (Icc (q₁ : ℝ) (q₂ : ℝ))⟫ = 0} := by
        simpa only [hD_dense.closure_eq, hcl.closure_eq] using closure_mono hsub_D
      exact huniv (mem_univ v)
    choose r₁ hr₁_lo hr₁_hi using fun n : ℕ ↦
      exists_rat_btwn (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)] :
        a - ((n + 1 : ℝ))⁻¹ < a)
    choose r₂ hr₂_lo hr₂_hi using fun n : ℕ ↦
      exists_rat_btwn (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)] :
        b < b + ((n + 1 : ℝ))⁻¹)
    let hne : ∀ n, (Finset.range (n + 1)).Nonempty :=
      fun n ↦ ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    let u₁ : ℕ → ℚ := fun n ↦ (Finset.range (n + 1)).sup' (hne n) r₁
    let u₂ : ℕ → ℚ := fun n ↦ (Finset.range (n + 1)).inf' (hne n) r₂
    have hu₁_lt : ∀ n, (u₁ n : ℝ) < a := fun n ↦ by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (hne n) r₁
      rw [show u₁ n = r₁ k from hk]; exact hr₁_hi k
    have hu₂_gt : ∀ n, b < (u₂ n : ℝ) := fun n ↦ by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' (hne n) r₂
      rw [show u₂ n = r₂ k from hk]; exact hr₂_lo k
    have hS_anti : Antitone fun n ↦ Icc (u₁ n : ℝ) (u₂ n : ℝ) := fun m n hmn ↦
      Icc_subset_Icc
        (by exact_mod_cast Finset.sup'_mono r₁ (Finset.range_mono (Nat.succ_le_succ hmn)) _)
        (by exact_mod_cast Finset.inf'_mono r₂ (Finset.range_mono (Nat.succ_le_succ hmn)) _)
    have hS_inter : (⋂ n : ℕ, Icc (u₁ n : ℝ) (u₂ n : ℝ)) = Icc a b := by
      ext x; simp only [mem_iInter, mem_Icc]
      refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun ⟨hxa, hxb⟩ n ↦
        ⟨(hu₁_lt n).le.trans hxa, hxb.trans (hu₂_gt n).le⟩⟩
      · by_contra hlt; obtain ⟨n, hn⟩ := exists_nat_gt ((a - x)⁻¹)
        have hinv : ((n + 1 : ℝ))⁻¹ < a - x := (inv_lt_comm₀ (by positivity)
          (sub_pos.mpr (not_le.mp hlt))).mpr (hn.trans_le (by exact_mod_cast Nat.le_succ n))
        have hr_le : (r₁ n : ℝ) ≤ (u₁ n : ℝ) := by
          exact_mod_cast Finset.le_sup' r₁ (Finset.mem_range.mpr (Nat.lt_succ_self n))
        linarith [hr₁_lo n, (hx n).1]
      · by_contra hgt; obtain ⟨n, hn⟩ := exists_nat_gt ((x - b)⁻¹)
        have hinv : ((n + 1 : ℝ))⁻¹ < x - b := (inv_lt_comm₀ (by positivity)
          (sub_pos.mpr (not_le.mp hgt))).mpr (hn.trans_le (by exact_mod_cast Nat.le_succ n))
        have hr_ge : (u₂ n : ℝ) ≤ (r₂ n : ℝ) := by
          exact_mod_cast Finset.inf'_le r₂ (Finset.mem_range.mpr (Nat.lt_succ_self n))
        linarith [hr₂_hi n, (hx n).2]
    have htend := VectorMeasure.tendsto_vectorMeasure_iInter_atTop_nat (v := ρ) hS_anti
      (fun _ ↦ measurableSet_Icc)
    rw [hS_inter] at htend
    exact tendsto_nhds_unique htend <| tendsto_const_nhds.congr fun n ↦
      (hrat_eq (u₁ n) (u₂ n) (by exact_mod_cast (hu₁_lt n).le.trans (hab.trans (hu₂_gt n).le))).symm
  · intro hae
    refine ⟨hu0, hVf, hVq, fun t ht ht0 φ hφ hcφ ↦ ⟨hf_int t ht φ hφ hcφ, ?_⟩⟩
    have hq_ftc : ∫ x, ⟪q (u t x) - q (u₀ x), φ x⟫ =
        ∫ s in (0 : ℝ)..t, measurePair (q' s) φ := by
      simpa only [hu0] using (hq'.2 φ hφ hcφ 0 ⟨le_rfl, hT⟩ t ht ht0).2
    rw [hq_ftc,
      ← intervalIntegral.integral_add (hq'.2 φ hφ hcφ 0 ⟨le_rfl, hT⟩ t ht ht0).1
        (hf_int t ht φ hφ hcφ), intervalIntegral.integral_of_le ht0]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hsub : Ioc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.trans_lt ht.2⟩
    filter_upwards [ae_imp_of_ae_restrict (ae_mono (Measure.restrict_mono hsub le_rfl) hae)]
      with s hs hsIoc
    have hsI := hsub hsIoc
    have : IsFiniteMeasure (q' s).variation := hq'.isFiniteMeasure_variation hsI
    rw [fluxDerivPair_of_bv (hbv s hsI),
      ← measurePair_add_left (integrable_of_cont_supp hφ hcφ) (integrable_of_cont_supp hφ hcφ),
      ← weakStarResidual_def, hs hsIoc (hbv s hsI), measurePair_zero_left]

/-- **Equivalence between the $C_c$ and $C^1_c$ weak* formulations** via Stieltjes integration
by parts and Steklov density. -/
theorem isBVWeakStarSolution_iff_forall_contDiff_one [FiniteDimensional ℝ E] {q f : E → E}
    {I : Set ℝ} {u₀ : ℝ → E} {u : ℝ → ℝ → E}
    (hVf : ∃ Vf : ℝ≥0, ∀ t ∈ I, eVariationOn (f ∘ u t) Set.univ ≤ Vf)
    (hVq : ∃ Vq : ℝ≥0, ∀ t ∈ I, eVariationOn (q ∘ u t) Set.univ ≤ Vq)
    (hu0 : u 0 = u₀) (hI_conv : ∀ t ∈ I, 0 ≤ t → Icc 0 t ⊆ I)
    (hf_int : ∀ t ∈ I, 0 ≤ t → ∀ φ : ℝ → E, Continuous φ → HasCompactSupport φ →
      IntervalIntegrable (fun s ↦ fluxDerivPair (f ∘ u s) φ) volume 0 t) :
    IsBVWeakStarSolution q f I u₀ u ↔
      ∀ t ∈ I, 0 ≤ t → ∀ φ : ℝ → E, ContDiff ℝ 1 φ → HasCompactSupport φ →
        (∫ x, ⟪q (u t x) - q (u₀ x), φ x⟫) -
          ∫ s in (0 : ℝ)..t, ∫ x, ⟪f (u s x), deriv φ x⟫ = 0 := by
  obtain ⟨Vf, hVf'⟩ := hVf
  have hbv : ∀ s ∈ I, BoundedVariationOn (f ∘ u s) Set.univ := fun s hs ↦
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf' s hs)
  have hc1_eq : ∀ t ∈ I, 0 ≤ t → ∀ φ : ℝ → E, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ s in (0 : ℝ)..t, fluxDerivPair (f ∘ u s) φ) =
        - ∫ s in (0 : ℝ)..t, ∫ x, ⟪f (u s x), deriv φ x⟫ := fun t ht ht0 φ hφ hcφ ↦ by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsI := hI_conv t ht ht0 (uIcc_of_le ht0 ▸ hs)
    rw [fluxDerivPair_of_bv (hbv s hsI),
      measurePair_vectorMeasure_eq_neg_integral_deriv (hbv s hsI) hφ hcφ]; rfl
  refine ⟨fun hsol t ht ht0 φ hφ hcφ ↦ by
    have h1 := (hsol.2.2.2 t ht ht0 φ hφ.continuous hcφ).2
    rw [hc1_eq t ht ht0 φ hφ hcφ] at h1; linarith, fun hc1 ↦ ?_⟩
  refine ⟨hu0, ⟨Vf, hVf'⟩, hVq, fun t ht ht0 φ hφ hcφ ↦ ⟨hf_int t ht ht0 φ hφ hcφ, ?_⟩⟩
  have hunif := tendstoUniformly_steklovAvg hφ hcφ
  obtain ⟨Vq, hVq'⟩ := hVq
  have hbv_qt : BoundedVariationOn (q ∘ u t) Set.univ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hVq' t ht)
  have hbv_q0 : BoundedVariationOn (q ∘ u 0) Set.univ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hVq' 0 (hI_conv t ht ht0 ⟨le_rfl, ht0⟩))
  have hbv_diff : BoundedVariationOn (fun x ↦ q (u t x) - q (u₀ x)) Set.univ := by
    rw [← hu0]; exact hbv_qt.sub hbv_q0
  obtain ⟨Mq, hMq⟩ := bv_norm_bound hbv_diff
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hcφ
  obtain ⟨R, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let K : Set ℝ := Icc (-(max R 0 + 1)) (max R 0 + 1)
  have hK : IsCompact K := isCompact_Icc
  have hlim1 : Tendsto (fun r ↦ ∫ x, ⟪q (u t x) - q (u₀ x), steklovAvg r φ x⟫)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, ⟪q (u t x) - q (u₀ x), φ x⟫)) := by
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ ↦ Mq * Mφ)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r _ ↦
        hbv_diff.stronglyMeasurable.aestronglyMeasurable.inner
          (contDiff_one_steklovAvg hφ).continuous.aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r ⟨hr0, hr1⟩ ↦
        Eventually.of_forall fun x ↦ ?_)
      ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet)
      (Eventually.of_forall fun x ↦
        ((innerSL ℝ (q (u t x) - q (u₀ x))).continuous.tendsto (φ x)).comp (hunif.tendsto_at x))
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, Real.norm_eq_abs]
      have hst : ‖steklovAvg r φ x‖ ≤ Mφ := by
        rw [steklovAvg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + r)
          (C := Mφ) fun y _ ↦ hMφ y
        rw [add_sub_cancel_left, abs_of_pos hr0] at hbd
        calc r⁻¹ * ‖∫ y in x..(x + r), φ y‖ ≤ r⁻¹ * (Mφ * r) :=
              mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hr0.le)
          _ = Mφ := by field_simp [hr0.ne']
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hMq x) hst (norm_nonneg _) ((norm_nonneg _).trans (hMq 0)))
    · rw [indicator_of_notMem hxK, steklovAvg_eq_zero_outside_ball hr0 hr1.le hR hxK,
        inner_zero_right, norm_zero]
  have hlim2 : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, fluxDerivPair (f ∘ u s) (steklovAvg r φ))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in (0 : ℝ)..t, fluxDerivPair (f ∘ u s) φ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := (Vf : ℝ) * t + 1
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / M) (div_pos hε (by positivity)),
      Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (hf_int t ht ht0 _ (contDiff_one_steklovAvg hφ).continuous
        (hasCompactSupport_steklovAvg hr0 hr1.le hcφ)) (hf_int t ht ht0 φ hφ hcφ)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s ↦ fluxDerivPair (f ∘ u s) (steklovAvg r φ) - fluxDerivPair (f ∘ u s) φ)
      (C := (ε / M) * Vf) fun s hs ↦ by
        rw [uIoc_of_le ht0] at hs
        have hsI := hI_conv t ht ht0 ⟨hs.1.le, hs.2⟩
        rw [fluxDerivPair_of_bv (hbv s hsI), fluxDerivPair_of_bv (hbv s hsI), measurePair_def,
          measurePair_def, ← VectorMeasure.integral_sub
            (integrable_of_cont_supp (contDiff_one_steklovAvg hφ).continuous
              (hasCompactSupport_steklovAvg hr0 hr1.le hcφ)) (integrable_of_cont_supp hφ hcφ)]
        have hnorm := VectorMeasure.norm_integral_le_of_norm_le_const
          (μ := (hbv s hsI).vectorMeasure) (B := innerSL ℝ) (C := ε / M)
          (Eventually.of_forall fun x ↦ by
            have hx := hr x; rw [dist_comm, dist_eq_norm] at hx; exact hx.le)
        have hvar : (hbv s hsI).vectorMeasure.variation.real Set.univ ≤ Vf := by
          rw [Measure.real]
          exact ENNReal.toReal_le_of_le_ofReal Vf.coe_nonneg
            ((hbv s hsI).variation_vectorMeasure_univ_le.trans
              (by simpa [ENNReal.ofReal_coe_nnreal] using hVf' s hsI))
        calc ‖∫ᵛ x, (steklovAvg r φ - φ) x ∂[innerSL ℝ; (hbv s hsI).vectorMeasure]‖
          _ ≤ (ε / M) * 1 * Vf := hnorm.trans (by gcongr; exact norm_innerSL_le ℝ)
          _ = (ε / M) * Vf := by ring
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0] at hbd
    calc |∫ s in (0 : ℝ)..t,
          (fluxDerivPair (f ∘ u s) (steklovAvg r φ) - fluxDerivPair (f ∘ u s) φ)|
      _ ≤ (ε / M) * Vf * t := hbd
      _ = ε * ((Vf * t) / M) := by ring
      _ < ε * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr (lt_add_one _)
      _ = ε := mul_one ε
  refine tendsto_nhds_unique ((hlim1.add hlim2).congr' ?_) tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
  rw [hc1_eq t ht ht0 _ (contDiff_one_steklovAvg hφ) (hasCompactSupport_steklovAvg hr0 hr1.le hcφ),
    ← sub_eq_add_neg]
  exact hc1 t ht ht0 _ (contDiff_one_steklovAvg hφ) (hasCompactSupport_steklovAvg hr0 hr1.le hcφ)

end WeakStarSolutions

end Papers.arxiv_2411_09086

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BaillonBruckReich
public import Papers.arxiv_2407_06834.BilevelOptimal

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Biparametric Bilevel Optimality System, Joint Sensitivity, and Scalar Kernel Calculus

Formalization of Section 2.4 (`ex_article.tex:322–354`) of Miniguano-Trujillo, Pearson, and
Goddard, *"Efficient nonlocal linear image denoising: Bilevel optimization with Nonequispaced Fast
Fourier Transform and matrix-free preconditioning"* (`arXiv:2407.06834v2`), under standard Lean
axioms.

## Main declarations

- **Bounded difference-kernel operators on $L^2(\nu)$**:
  `nonlocalDiffCLM`, `coeFn_nonlocalDiffCLM`, `norm_nonlocalDiffCLM_le`,
  `nonlocalLaplacianCLM_eq_nonlocalDiffCLM`, `nonlocalDiffLinftyCLM`,
  `nonlocalDiffLinftyCLM_toLp`, `norm_nonlocalDiffLinftyCLM_le`.
- **Joint Fréchet sensitivity, $L^\infty$ bridges & reduced gradient (§2.4)**:
  `nonlocalLaplacianCLM_hasFDerivAt_of_toLp`, `nonlocalLaplacianCLM_hasDerivAt_of_eLpNorm`,
  `lowerLevelSolFDeriv`, `nonlocalSystemOp_lowerLevelSolFDeriv`,
  `lowerLevelSol_hasFDerivAt_prod`, `bilevelKernelObjFDeriv`,
  `bilevelKernelObjFDeriv_apply`, `bilevelKernelObj_hasFDerivAt`.
- **Full biparametric projected-gradient optimality system (§2.4)**:
  `kernelLaplacianGrad`, `inner_kernelLaplacianGrad`,
  `exists_biparametric_optimal_solution_convex`.
- **Scalar kernel-derivative calculus & intended-domain witness (§2.4)**:
  `nonlocalLaplacian_inner_hasDerivAt`, `biparametric_scalar_kernel_hasDerivAt`,
  `unitIccGaussianThetaKernel`, `unitIccGaussianThetaKernel_isBounded`,
  `unitIcc_biparametric_bilevel_witness`.

## Source correspondence

- Section 2.4, Eq. (2.7) (`ex_article.tex:322–340`):
  `nonlocalDiffCLM`, `lowerLevelSol_hasFDerivAt_prod`, `bilevelKernelObj_hasFDerivAt`,
  `exists_biparametric_optimal_solution_convex`.
- Scalar shape-parameter kernel-derivative identity (`ex_article.tex:341–354`):
  `nonlocalLaplacian_inner_hasDerivAt`, `biparametric_scalar_kernel_hasDerivAt`,
  `unitIcc_biparametric_bilevel_witness`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06834

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal NNReal

/-! ### 1. Bounded $L^\infty(\nu \times \nu) \to \mathcal{B}(L^2(\nu))$ Difference Operators -/

section NonlocalDiffOperator

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
private def diffSchurConst (K : Ω → Ω → ℝ) : ℝ≥0 :=
  (eLpNorm (Function.uncurry K) ∞ (ν.prod ν)).toNNReal * (ν Set.univ).toNNReal

private lemma memLp_top_schur_const_coe {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    ((diffSchurConst ν K : ℝ≥0) : ℝ≥0∞) =
      eLpNorm (Function.uncurry K) ∞ (ν.prod ν) * ν Set.univ := by
  rw [diffSchurConst, ENNReal.coe_mul, ENNReal.coe_toNNReal hK.eLpNorm_lt_top.ne,
    ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)]

omit [IsFiniteMeasure ν] in
private lemma memLp_top_schur_const_toReal {K : Ω → Ω → ℝ} :
    ((diffSchurConst ν K : ℝ≥0) : ℝ) =
      (ν Set.univ).toReal * (eLpNorm (Function.uncurry K) ∞ (ν.prod ν)).toReal := by
  rw [diffSchurConst, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.coe_toNNReal_eq_toReal, mul_comm]

omit [IsFiniteMeasure ν] in
private lemma memLp_top_ae_prod_enorm_le {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    ∀ᵐ z : Ω × Ω ∂(ν.prod ν), ‖K z.1 z.2‖ₑ ≤ eLpNorm (Function.uncurry K) ∞ (ν.prod ν) := by
  rw [eLpNorm_exponent_top hK.aestronglyMeasurable]
  exact ae_le_eLpNormEssSup

private lemma memLp_top_schur_row {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    ∀ᵐ x ∂ν, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ diffSchurConst ν K := by
  filter_upwards [Measure.ae_ae_of_ae_prod (memLp_top_ae_prod_enorm_le ν hK)] with x hx
  calc ∫⁻ y, ‖K x y‖ₑ ∂ν
      ≤ ∫⁻ _y, eLpNorm (Function.uncurry K) ∞ (ν.prod ν) ∂ν := lintegral_mono_ae hx
    _ = eLpNorm (Function.uncurry K) ∞ (ν.prod ν) * ν Set.univ := by simp
    _ = diffSchurConst ν K := (memLp_top_schur_const_coe ν hK).symm

private lemma memLp_top_schur_col {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂ν ≤ diffSchurConst ν K := by
  have hswap_meas : AEMeasurable (Prod.swap : Ω × Ω → Ω × Ω) (ν.prod ν) :=
    measurable_swap.aemeasurable
  have hswap : ∀ᵐ z : Ω × Ω ∂(ν.prod ν),
      ‖K z.2 z.1‖ₑ ≤ eLpNorm (Function.uncurry K) ∞ (ν.prod ν) :=
    ae_of_ae_map hswap_meas (by rw [Measure.prod_swap]; exact memLp_top_ae_prod_enorm_le ν hK)
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
  calc ∫⁻ x, ‖K x y‖ₑ ∂ν
      ≤ ∫⁻ _x, eLpNorm (Function.uncurry K) ∞ (ν.prod ν) ∂ν := lintegral_mono_ae hy
    _ = eLpNorm (Function.uncurry K) ∞ (ν.prod ν) * ν Set.univ := by simp
    _ = diffSchurConst ν K := (memLp_top_schur_const_coe ν hK).symm

private lemma ae_integrable_and_norm_degree_le {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    ∀ᵐ x ∂ν, Integrable (K x) ν ∧ ‖nonlocalDegree ν K x‖ ≤ (diffSchurConst ν K : ℝ) := by
  let M : ℝ := (eLpNorm (Function.uncurry K) ∞ (ν.prod ν)).toReal
  have hae_meas : ∀ᵐ x ∂ν, AEStronglyMeasurable (K x) ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hK.aestronglyMeasurable.ae_eq_mk] with x hx
    exact (hK.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      measurable_prodMk_left).aestronglyMeasurable.congr (hx.mono fun _ hy ↦ hy.symm)
  have hae_norm : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, ‖K x y‖ ≤ M := by
    filter_upwards [Measure.ae_ae_of_ae_prod (memLp_top_ae_prod_enorm_le ν hK)] with x hx
    filter_upwards [hx] with y hy
    simpa [M] using ENNReal.toReal_mono hK.eLpNorm_lt_top.ne hy
  filter_upwards [hae_meas, hae_norm] with x hx_meas hx_norm
  have hint : Integrable (K x) ν :=
    (integrable_const M).mono hx_meas (hx_norm.mono fun y hy ↦ by
      rwa [Real.norm_of_nonneg ENNReal.toReal_nonneg])
  refine ⟨hint, ?_⟩
  calc ‖nonlocalDegree ν K x‖
      = ‖∫ y, K x y ∂ν‖ := by rw [nonlocalDegree_def]
    _ ≤ ∫ y, ‖K x y‖ ∂ν := norm_integral_le_integral_norm (K x)
    _ ≤ ∫ _y : Ω, M ∂ν := integral_mono_ae hint.norm (integrable_const M) hx_norm
    _ = (diffSchurConst ν K : ℝ) := by
        rw [integral_const, smul_eq_mul, measureReal_def, memLp_top_schur_const_toReal]

private lemma memLp_top_degree_of_memLp {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    MemLp (nonlocalDegree ν K) ∞ ν := by
  have hfun : nonlocalDegree ν K = fun x ↦ ∫ y, Function.uncurry K (x, y) ∂ν :=
    funext fun x ↦ nonlocalDegree_def ν K x
  have hmeas : AEStronglyMeasurable (nonlocalDegree ν K) ν := by
    rw [hfun]
    exact hK.aestronglyMeasurable.integral_prod_right'
  exact memLp_top_of_bound hmeas (diffSchurConst ν K : ℝ)
    ((ae_integrable_and_norm_degree_le ν hK).mono fun _ hx ↦ hx.2)

/-- Bounded continuous linear difference-kernel operator on $L^2(\nu)$ induced by an arbitrary
(not necessarily symmetric or nonnegative) essentially bounded kernel
$K \in L^\infty(\nu \times \nu)$, acting almost everywhere as
$u \mapsto (x \mapsto \int_\Omega [u(y) - u(x)] K(x, y)\,d\nu(y))$. -/
def nonlocalDiffCLM {K : Ω → Ω → ℝ} (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  scalarKernelCLM K 2 hK.aestronglyMeasurable (memLp_top_schur_row ν hK)
    (memLp_top_schur_col ν hK) -
    Lp.mulOp ((memLp_top_degree_of_memLp ν hK).toLp (nonlocalDegree ν K))

/-- Almost-everywhere evaluation formula for `nonlocalDiffCLM`:
`(nonlocalDiffCLM ν hK u : Ω → ℝ) =ᵐ[ν] fun x ↦ ∫ y, (u y - u x) * K x y ∂ν`. -/
theorem coeFn_nonlocalDiffCLM {K : Ω → Ω → ℝ} (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν))
    (u : Lp ℝ 2 ν) :
    (nonlocalDiffCLM ν hK u : Ω → ℝ) =ᵐ[ν] fun x ↦ ∫ y, (u y - u x) * K x y ∂ν := by
  let S := scalarKernelCLM K 2 hK.aestronglyMeasurable (memLp_top_schur_row ν hK)
    (memLp_top_schur_col ν hK)
  let degLp := (memLp_top_degree_of_memLp ν hK).toLp (nonlocalDegree ν K)
  have hint_prod : Integrable (fun p : Ω × Ω ↦ K p.1 p.2 * u p.2) (ν.prod ν) :=
    memLp_one_iff_integrable.1 ((hK.mul ((Lp.memLp u).comp_snd ν)).mono_exponent one_le_two)
  have hsub : (nonlocalDiffCLM ν hK u : Ω → ℝ) =ᵐ[ν]
      (S u : Ω → ℝ) - (Lp.mulOp degLp u : Ω → ℝ) := Lp.coeFn_sub (S u) (Lp.mulOp degLp u)
  filter_upwards [hsub, coeFn_scalarKernelCLM u, Lp.coeFn_mulOp (E := ℝ) (p := 2) degLp u,
    MemLp.coeFn_toLp (memLp_top_degree_of_memLp ν hK), hint_prod.prod_right_ae,
    ae_integrable_and_norm_degree_le ν hK] with x hx_sub hxS hxM hx_deg hint_u hx_deg_int
  rw [hx_sub, Pi.sub_apply, hxS, hxM, smul_eq_mul, hx_deg, nonlocalDegree_def,
    ← integral_mul_const, ← integral_sub hint_u (hx_deg_int.1.mul_const (u x))]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)

/-- Operator-norm bound on `nonlocalDiffCLM` in terms of `ν(Ω)` and `‖K‖_{L^∞(ν × ν)}`. -/
theorem norm_nonlocalDiffCLM_le {K : Ω → Ω → ℝ} (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    ‖nonlocalDiffCLM ν hK‖ ≤
      2 * (ν Set.univ).toReal * (eLpNorm (Function.uncurry K) ∞ (ν.prod ν)).toReal := by
  let S := scalarKernelCLM K 2 hK.aestronglyMeasurable (memLp_top_schur_row ν hK)
    (memLp_top_schur_col ν hK)
  let degLp := (memLp_top_degree_of_memLp ν hK).toLp (nonlocalDegree ν K)
  have hS : ‖S‖ ≤ (diffSchurConst ν K : ℝ) := by
    simpa using (norm_scalarKernelCLM_le_max :
      ‖S‖ ≤ max (diffSchurConst ν K : ℝ) (diffSchurConst ν K : ℝ))
  have hdeg_norm : ‖degLp‖ ≤ (diffSchurConst ν K : ℝ) := by
    rw [Lp.norm_toLp]
    have hle : eLpNorm (nonlocalDegree ν K) ∞ ν ≤
        ENNReal.ofReal (diffSchurConst ν K : ℝ) := by
      rw [eLpNorm_exponent_top (memLp_top_degree_of_memLp ν hK).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound
        ((ae_integrable_and_norm_degree_le ν hK).mono fun _ hx ↦ hx.2)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (NNReal.coe_nonneg _))
  have hM : ‖Lp.mulOp (E := ℝ) (p := 2) degLp‖ ≤ (diffSchurConst ν K : ℝ) :=
    (Lp.norm_mulOp_le degLp).trans hdeg_norm
  calc ‖nonlocalDiffCLM ν hK‖
      ≤ ‖S‖ + ‖Lp.mulOp (E := ℝ) (p := 2) degLp‖ := norm_sub_le S _
    _ ≤ (diffSchurConst ν K : ℝ) + (diffSchurConst ν K : ℝ) := add_le_add hS hM
    _ = 2 * (ν Set.univ).toReal * (eLpNorm (Function.uncurry K) ∞ (ν.prod ν)).toReal := by
        rw [memLp_top_schur_const_toReal]; ring

/-- Agreement of `nonlocalLaplacianCLM` with `nonlocalDiffCLM` for every bounded nonlocal kernel. -/
theorem nonlocalLaplacianCLM_eq_nonlocalDiffCLM {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) :
    nonlocalLaplacianCLM ν hγ = nonlocalDiffCLM ν hγ.memLp_top := by
  ext u : 1
  exact Lp.ext (((coeFn_nonlocalLaplacianCLM ν hγ u).trans
    (.of_forall fun x ↦ nonlocalLaplacianPt_def ν γ u x)).trans
    (coeFn_nonlocalDiffCLM ν hγ.memLp_top u).symm)

private lemma nonlocalDiffCLM_congr_ae {K₁ K₂ : Ω → Ω → ℝ}
    (hK₁ : MemLp (Function.uncurry K₁) ∞ (ν.prod ν))
    (hK₂ : MemLp (Function.uncurry K₂) ∞ (ν.prod ν))
    (h : Function.uncurry K₁ =ᵐ[ν.prod ν] Function.uncurry K₂) :
    nonlocalDiffCLM ν hK₁ = nonlocalDiffCLM ν hK₂ := by
  ext u : 1
  apply Lp.ext
  filter_upwards [coeFn_nonlocalDiffCLM ν hK₁ u, coeFn_nonlocalDiffCLM ν hK₂ u,
    Measure.ae_ae_of_ae_prod h] with x hx1 hx2 hxy
  rw [hx1, hx2]
  exact integral_congr_ae (hxy.mono fun y hy ↦ congrArg ((u y - u x) * ·) hy)

private lemma ae_integrable_sub_mul_kernel {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) (u : Lp ℝ 2 ν) :
    ∀ᵐ x ∂ν, Integrable (fun y ↦ (u y - u x) * K x y) ν := by
  have hdiff : MemLp (fun p : Ω × Ω ↦ u p.2 - u p.1) 2 (ν.prod ν) :=
    ((Lp.memLp u).comp_snd ν).sub ((Lp.memLp u).comp_fst ν)
  have hprod : Integrable (fun p : Ω × Ω ↦ (u p.2 - u p.1) * K p.1 p.2) (ν.prod ν) :=
    memLp_one_iff_integrable.1 (((hK.mul hdiff).mono_exponent one_le_two).ae_eq
      (.of_forall fun p ↦ by
        change K p.1 p.2 * (u p.2 - u p.1) = (u p.2 - u p.1) * K p.1 p.2
        ring))
  exact hprod.prod_right_ae

omit [IsFiniteMeasure ν] in
private lemma memLp_curry_lp (k : Lp ℝ ∞ (ν.prod ν)) :
    MemLp (Function.uncurry (Function.curry (k : Ω × Ω → ℝ))) ∞ (ν.prod ν) :=
  Lp.memLp k

/-- Bounded continuous linear map sending a kernel class `k : Lp ℝ ∞ (ν.prod ν)` to its
difference-kernel operator on `Lp ℝ 2 ν`. -/
def nonlocalDiffLinftyCLM : Lp ℝ ∞ (ν.prod ν) →L[ℝ] (Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) :=
  LinearMap.mkContinuous
    { toFun := fun k ↦ nonlocalDiffCLM ν (memLp_curry_lp ν k)
      map_add' := fun k₁ k₂ ↦ by
        ext u : 1
        apply Lp.ext
        have hadd := Lp.coeFn_add (nonlocalDiffCLM ν (memLp_curry_lp ν k₁) u)
          (nonlocalDiffCLM ν (memLp_curry_lp ν k₂) u)
        filter_upwards [coeFn_nonlocalDiffCLM ν (memLp_curry_lp ν (k₁ + k₂)) u, hadd,
          coeFn_nonlocalDiffCLM ν (memLp_curry_lp ν k₁) u,
          coeFn_nonlocalDiffCLM ν (memLp_curry_lp ν k₂) u,
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add k₁ k₂),
          ae_integrable_sub_mul_kernel ν (memLp_curry_lp ν k₁) u,
          ae_integrable_sub_mul_kernel ν (memLp_curry_lp ν k₂) u] with
          x hx12 hxa hx1 hx2 hkx hint1 hint2
        change ((nonlocalDiffCLM ν (memLp_curry_lp ν (k₁ + k₂))) u : Ω → ℝ) x =
          ((nonlocalDiffCLM ν (memLp_curry_lp ν k₁) u +
            nonlocalDiffCLM ν (memLp_curry_lp ν k₂) u : Lp ℝ 2 ν) : Ω → ℝ) x
        rw [hx12, hxa, Pi.add_apply, hx1, hx2, ← integral_add hint1 hint2]
        exact integral_congr_ae (hkx.mono fun y hy ↦ by
          dsimp only [Function.curry_apply]; rw [hy, Pi.add_apply, mul_add])
      map_smul' := fun c k ↦ by
        ext u : 1
        apply Lp.ext
        have hsmul := Lp.coeFn_smul c (nonlocalDiffCLM ν (memLp_curry_lp ν k) u)
        filter_upwards [coeFn_nonlocalDiffCLM ν (memLp_curry_lp ν (c • k)) u, hsmul,
          coeFn_nonlocalDiffCLM ν (memLp_curry_lp ν k) u,
          Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c k)] with x hx_ck hxs hxk hkx
        change ((nonlocalDiffCLM ν (memLp_curry_lp ν (c • k))) u : Ω → ℝ) x =
          ((c • nonlocalDiffCLM ν (memLp_curry_lp ν k) u : Lp ℝ 2 ν) : Ω → ℝ) x
        rw [hx_ck, hxs, Pi.smul_apply, smul_eq_mul, hxk, ← integral_const_mul]
        exact integral_congr_ae (hkx.mono fun y hy ↦ by
          dsimp only [Function.curry_apply]; rw [hy, Pi.smul_apply, smul_eq_mul]; ring) }
    (2 * (ν Set.univ).toReal) fun k ↦ by
      have hb := norm_nonlocalDiffCLM_le ν (memLp_curry_lp ν k)
      rwa [Function.uncurry_curry, ← Lp.norm_def k] at hb

/-- Evaluating `nonlocalDiffLinftyCLM` on `hK.toLp (Function.uncurry K)` recovers
`nonlocalDiffCLM ν hK`. -/
@[simp]
theorem nonlocalDiffLinftyCLM_toLp {K : Ω → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) ∞ (ν.prod ν)) :
    nonlocalDiffLinftyCLM ν (hK.toLp (Function.uncurry K)) = nonlocalDiffCLM ν hK :=
  nonlocalDiffCLM_congr_ae ν (memLp_curry_lp ν (hK.toLp (Function.uncurry K))) hK
    (MemLp.coeFn_toLp hK)

/-- Operator-norm bound `‖nonlocalDiffLinftyCLM ν‖ ≤ 2 * (ν Set.univ).toReal`. -/
theorem norm_nonlocalDiffLinftyCLM_le :
    ‖nonlocalDiffLinftyCLM ν‖ ≤ 2 * (ν Set.univ).toReal :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end NonlocalDiffOperator

/-! ### 2. Joint Fréchet Sensitivity, $L^\infty$ Bridges & Reduced Gradient (§2.4) -/

section JointSensitivity

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

/-- Bridge from $L^\infty(\nu \times \nu)$ Fréchet differentiability of the kernel family
`θ ↦ (hγ θ).memLp_top.toLp _` to operator-norm Fréchet differentiability of
`θ ↦ nonlocalLaplacianCLM ν (hγ θ)`. -/
theorem nonlocalLaplacianCLM_hasFDerivAt_of_toLp
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    {K' : Θ →L[ℝ] Lp ℝ ∞ (ν.prod ν)} {θ₀ : Θ}
    (hK' : HasFDerivAt (fun θ ↦ (hγ θ).memLp_top.toLp (Function.uncurry (γ θ))) K' θ₀) :
    HasFDerivAt (fun θ ↦ nonlocalLaplacianCLM ν (hγ θ))
      ((nonlocalDiffLinftyCLM ν).comp K') θ₀ := by
  have hcomp := (nonlocalDiffLinftyCLM ν).hasFDerivAt.comp θ₀ hK'
  refine hcomp.congr_of_eventuallyEq (.of_forall fun θ ↦ ?_)
  change nonlocalLaplacianCLM ν (hγ θ) =
    nonlocalDiffLinftyCLM ν ((hγ θ).memLp_top.toLp (Function.uncurry (γ θ)))
  rw [nonlocalDiffLinftyCLM_toLp, nonlocalLaplacianCLM_eq_nonlocalDiffCLM]

/-- Scalar $L^\infty(\nu \times \nu)$ difference-quotient bridge: if
`h⁻¹ * (γ (θ₀ + h) - γ θ₀) → dγ` in `eLpNorm · ∞ (ν.prod ν)` as `h → 0` (`h ≠ 0`), then
`θ ↦ nonlocalLaplacianCLM ν (hγ θ)` has operator derivative `nonlocalDiffCLM ν hdγ` at `θ₀`. -/
theorem nonlocalLaplacianCLM_hasDerivAt_of_eLpNorm
    {γ : ℝ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    {dγ : Ω → Ω → ℝ} (hdγ : MemLp (Function.uncurry dγ) ∞ (ν.prod ν)) {θ₀ : ℝ}
    (hquot : Tendsto (fun h : ℝ ↦
      eLpNorm (Function.uncurry fun x y ↦ h⁻¹ * (γ (θ₀ + h) x y - γ θ₀ x y) - dγ x y)
        ∞ (ν.prod ν)) (𝓝[≠] 0) (𝓝 0)) :
    HasDerivAt (fun θ ↦ nonlocalLaplacianCLM ν (hγ θ)) (nonlocalDiffCLM ν hdγ) θ₀ := by
  let g : ℝ → Lp ℝ ∞ (ν.prod ν) := fun θ ↦ (hγ θ).memLp_top.toLp (Function.uncurry (γ θ))
  let g' : Lp ℝ ∞ (ν.prod ν) := hdγ.toLp (Function.uncurry dγ)
  have hg : HasDerivAt g g' θ₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ h : ℝ,
        ‖h⁻¹ • (g (θ₀ + h) - g θ₀) - g'‖ =
          (eLpNorm (Function.uncurry fun x y ↦ h⁻¹ * (γ (θ₀ + h) x y - γ θ₀ x y) - dγ x y)
            ∞ (ν.prod ν)).toReal := by
      intro h
      rw [Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      have h1 := Lp.coeFn_sub (h⁻¹ • (g (θ₀ + h) - g θ₀)) g'
      have h2 := Lp.coeFn_smul h⁻¹ (g (θ₀ + h) - g θ₀)
      have h3 := Lp.coeFn_sub (g (θ₀ + h)) (g θ₀)
      filter_upwards [h1, h2, h3, MemLp.coeFn_toLp (hγ (θ₀ + h)).memLp_top,
        MemLp.coeFn_toLp (hγ θ₀).memLp_top, MemLp.coeFn_toLp hdγ] with
        p hp1 hp2 hp3 hγ1 hγ0 hdγp
      rw [hp1, Pi.sub_apply, hp2, Pi.smul_apply, smul_eq_mul, hp3, Pi.sub_apply, hγ1, hγ0, hdγp]
      rfl
    simp_rw [hnorm_eq]
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hquot
  have hcomp := (nonlocalDiffLinftyCLM ν).hasFDerivAt.comp_hasDerivAt θ₀ hg
  have heq : (nonlocalDiffLinftyCLM ν) g' = nonlocalDiffCLM ν hdγ :=
    nonlocalDiffLinftyCLM_toLp ν hdγ
  rw [heq] at hcomp
  refine hcomp.congr_of_eventuallyEq (.of_forall fun θ ↦ ?_)
  change nonlocalLaplacianCLM ν (hγ θ) = nonlocalDiffLinftyCLM ν (g θ)
  rw [nonlocalDiffLinftyCLM_toLp, nonlocalLaplacianCLM_eq_nonlocalDiffCLM]

private lemma mul_div_add_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (b / (a + 1)) ≤ b := by
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity : 0 < a + 1)).2 (by nlinarith)

private lemma nonlocalSystemOp_equiv_symm {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (rhs : Lp ℝ 2 ν) :
    nonlocalSystemOp ν hγ μParam lam ((nonlocalSystemEquiv ν hγ hμ hlam).symm rhs) = rhs := by
  let E := nonlocalSystemEquiv ν hγ hμ hlam
  have hE : ∀ v w : Lp ℝ 2 ν, ⟪E v, w⟫_ℝ = ⟪nonlocalSystemOp ν hγ μParam lam w, v⟫_ℝ :=
    fun v w ↦ IsCoercive.continuousLinearEquivOfBilin_apply
      (nonlocalSystemBilin_isCoercive ν hγ hμ hlam) v w
  have hEsymm : ∀ v : Lp ℝ 2 ν, E v = nonlocalSystemOp ν hγ μParam lam v := by
    intro v
    apply ext_inner_right ℝ
    intro w
    rw [hE v w]
    have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_nonlocalSystemOp ν hγ μParam lam)
    have hsw : ⟪v, nonlocalSystemOp ν hγ μParam lam w⟫_ℝ =
        ⟪nonlocalSystemOp ν hγ μParam lam v, w⟫_ℝ := (hsymm v w).symm
    rwa [real_inner_comm] at hsw
  rw [← hEsymm]
  exact E.apply_symm_apply rhs

/-- Joint Fréchet derivative operator $Du(\lambda_0, \theta_0) : \mathbb{R} \times \Theta \to
L^2(\nu)$ solving $A(\lambda_0, \theta_0) [Du(d\lambda, d\theta)] = d\lambda (f - u_0) +
\mu L'(d\theta) u_0$. -/
def lowerLevelSolFDeriv {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    (L' : Θ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
    {μParam lam₀ : ℝ} (hμ : 0 ≤ μParam) (hlam₀ : 0 < lam₀) (f : Lp ℝ 2 ν) (θ₀ : Θ) :
    (ℝ × Θ) →L[ℝ] Lp ℝ 2 ν :=
  let u₀ := lowerLevelSol ν (hγ θ₀) hμ hlam₀ f
  (nonlocalSystemEquiv ν (hγ θ₀) hμ hlam₀).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ ℝ Θ).smulRight (f - u₀) +
      μParam • ((L'.flip u₀).comp (ContinuousLinearMap.snd ℝ ℝ Θ)))

/-- Linearized state equation satisfied by `lowerLevelSolFDeriv`:
$A(\lambda_0, \theta_0) [Du(\lambda_0, \theta_0)(d\lambda, d\theta)] =
d\lambda (f - u_0) + \mu L'(d\theta) u_0$. -/
theorem nonlocalSystemOp_lowerLevelSolFDeriv {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    (L' : Θ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
    {μParam lam₀ : ℝ} (hμ : 0 ≤ μParam) (hlam₀ : 0 < lam₀) (f : Lp ℝ 2 ν) (θ₀ : Θ)
    (dl : ℝ) (dθ : Θ) :
    nonlocalSystemOp ν (hγ θ₀) μParam lam₀
        (lowerLevelSolFDeriv ν hγ L' hμ hlam₀ f θ₀ (dl, dθ)) =
      dl • (f - lowerLevelSol ν (hγ θ₀) hμ hlam₀ f) +
        μParam • (L' dθ (lowerLevelSol ν (hγ θ₀) hμ hlam₀ f)) := by
  simpa [lowerLevelSolFDeriv] using nonlocalSystemOp_equiv_symm ν (hγ θ₀) hμ hlam₀
    (dl • (f - lowerLevelSol ν (hγ θ₀) hμ hlam₀ f) +
      μParam • (L' dθ (lowerLevelSol ν (hγ θ₀) hμ hlam₀ f)))

/-- Joint Fréchet differentiability of $(\lambda, \theta) \mapsto u(\lambda, \theta)$ at any
$(\lambda_0, \theta_0)$ with $\lambda_0 > 0$ when $\theta \mapsto \Delta_{\gamma_\theta}$ is
Fréchet differentiable at $\theta_0$. -/
theorem lowerLevelSol_hasFDerivAt_prod {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    {L' : Θ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {θ₀ : Θ}
    (hL' : HasFDerivAt (fun θ ↦ nonlocalLaplacianCLM ν (hγ θ)) L' θ₀)
    {μParam lam₀ : ℝ} (hμ : 0 ≤ μParam) (hlam₀ : 0 < lam₀) (f : Lp ℝ 2 ν) :
    HasFDerivAt
      (fun q : ℝ × Θ ↦ if hl : 0 < q.1 then lowerLevelSol ν (hγ q.2) hμ hl f else 0)
      (lowerLevelSolFDeriv ν hγ L' hμ hlam₀ f θ₀) (lam₀, θ₀) := by
  set u₀ := lowerLevelSol ν (hγ θ₀) hμ hlam₀ f
  set U' := lowerLevelSolFDeriv ν hγ L' hμ hlam₀ f θ₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let δ := (lam₀ / 2) * c
  have hδ : 0 < δ := mul_pos (half_pos hlam₀) hc
  let ε₁ := (δ / 3) / (μParam * ‖u₀‖ + 1)
  let ε₂ := (δ / 3) / (‖U'‖ + 1)
  let ε₃ := (δ / 3) / (μParam * ‖U'‖ + 1)
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have hε₃ : 0 < ε₃ := by positivity
  have h_lam : ∀ᶠ h : ℝ × Θ in 𝓝 0, lam₀ / 2 < lam₀ + h.1 := by
    have hc_lam : Continuous (fun h : ℝ × Θ ↦ lam₀ + h.1) := continuous_const.add continuous_fst
    exact hc_lam.tendsto' 0 lam₀ (add_zero lam₀) (isOpen_Ioi.mem_nhds (half_lt_self hlam₀))
  have h_oL : ∀ᶠ h : ℝ × Θ in 𝓝 0,
      ‖nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) - nonlocalLaplacianCLM ν (hγ θ₀) - L' h.2‖ ≤
        ε₁ * ‖h.2‖ :=
    (continuous_snd.tendsto' (0 : ℝ × Θ) (0 : Θ) rfl).eventually
      ((Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hL')) hε₁)
  have h_nh : ∀ᶠ h : ℝ × Θ in 𝓝 0, ‖h‖ < ε₂ :=
    (continuous_norm.tendsto' (0 : ℝ × Θ) 0 norm_zero).eventually (gt_mem_nhds hε₂)
  have h_cL : ∀ᶠ h : ℝ × Θ in 𝓝 0,
      ‖nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) - nonlocalLaplacianCLM ν (hγ θ₀)‖ < ε₃ := by
    have hcont : ContinuousAt (fun dθ : Θ ↦
        ‖nonlocalLaplacianCLM ν (hγ (θ₀ + dθ)) - nonlocalLaplacianCLM ν (hγ θ₀)‖) 0 := by
      have h1 : ContinuousAt (fun dθ : Θ ↦ nonlocalLaplacianCLM ν (hγ (θ₀ + dθ))) 0 := by
        have hθ : ContinuousAt (fun dθ : Θ ↦ θ₀ + dθ) 0 :=
          (continuous_const.add continuous_id).continuousAt
        exact ContinuousAt.comp (by simpa using hL'.continuousAt) hθ
      exact (h1.sub continuousAt_const).norm
    have h0 : ‖nonlocalLaplacianCLM ν (hγ (θ₀ + 0)) - nonlocalLaplacianCLM ν (hγ θ₀)‖ = 0 := by
      simp
    exact (continuous_snd.tendsto' (0 : ℝ × Θ) 0 rfl).eventually
      (hcont.tendsto.eventually (h0.symm ▸ gt_mem_nhds hε₃))
  filter_upwards [h_lam, h_oL, h_nh, h_cL] with h hlam_lo hoL hnh hcL
  have hlam : 0 < lam₀ + h.1 := lt_trans (half_pos hlam₀) hlam_lo
  simp only [Prod.fst_add, Prod.snd_add, dite_eq_left hlam, dite_eq_left hlam₀]
  set w := lowerLevelSol ν (hγ (θ₀ + h.2)) hμ hlam f - u₀
  set v := U' h
  have hAw : nonlocalSystemOp ν (hγ (θ₀ + h.2)) μParam (lam₀ + h.1) w =
      h.1 • (f - u₀) +
        μParam • (nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) u₀ -
          nonlocalLaplacianCLM ν (hγ θ₀) u₀) := by
    have hu_eq := lowerLevelSol_eq ν (hγ (θ₀ + h.2)) hμ hlam f
    have hu₀_eq : (-μParam) • nonlocalLaplacianCLM ν (hγ θ₀) u₀ + lam₀ • u₀ = lam₀ • f := by
      rw [← nonlocalSystemOp_apply]
      exact lowerLevelSol_eq ν (hγ θ₀) hμ hlam₀ f
    rw [map_sub, hu_eq, nonlocalSystemOp_apply]
    have hshift :
        (-μParam) • nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) u₀ + (lam₀ + h.1) • u₀ =
          ((-μParam) • nonlocalLaplacianCLM ν (hγ θ₀) u₀ + lam₀ • u₀) + h.1 • u₀ -
            μParam • (nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) u₀ -
              nonlocalLaplacianCLM ν (hγ θ₀) u₀) := by
      simp only [add_smul, smul_sub, neg_smul]; abel
    rw [hshift, hu₀_eq]
    simp only [add_smul, smul_sub]; abel
  have hAv₀ : nonlocalSystemOp ν (hγ θ₀) μParam lam₀ v =
      h.1 • (f - u₀) + μParam • (L' h.2 u₀) :=
    nonlocalSystemOp_lowerLevelSolFDeriv ν hγ L' hμ hlam₀ f θ₀ h.1 h.2
  have hArem : nonlocalSystemOp ν (hγ (θ₀ + h.2)) μParam (lam₀ + h.1) (w - v) =
      μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
          nonlocalLaplacianCLM ν (hγ θ₀) - L' h.2) u₀) -
        h.1 • v +
        μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
          nonlocalLaplacianCLM ν (hγ θ₀)) v) := by
    have hAv : nonlocalSystemOp ν (hγ (θ₀ + h.2)) μParam (lam₀ + h.1) v =
        nonlocalSystemOp ν (hγ θ₀) μParam lam₀ v + h.1 • v -
          μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
            nonlocalLaplacianCLM ν (hγ θ₀)) v) := by
      simp only [nonlocalSystemOp_apply, sub_apply, add_smul, smul_sub, neg_smul]
      abel
    rw [map_sub, hAw, hAv, hAv₀]
    simp only [sub_apply, smul_sub]
    abel
  have h1_bound :
      ‖μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
          nonlocalLaplacianCLM ν (hγ θ₀) - L' h.2) u₀)‖ ≤ (δ / 3) * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμ]
    have hop := ContinuousLinearMap.le_opNorm
      (nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) - nonlocalLaplacianCLM ν (hγ θ₀) - L' h.2) u₀
    have hh2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
    have hε_le : (μParam * ‖u₀‖) * ε₁ ≤ δ / 3 :=
      mul_div_add_one_le (mul_nonneg hμ (norm_nonneg u₀)) (by positivity)
    calc μParam * ‖(nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
            nonlocalLaplacianCLM ν (hγ θ₀) - L' h.2) u₀‖
        ≤ μParam * ((ε₁ * ‖h‖) * ‖u₀‖) := by
            gcongr
            exact hop.trans (mul_le_mul_of_nonneg_right
              (hoL.trans (mul_le_mul_of_nonneg_left hh2 hε₁.le)) (norm_nonneg u₀))
      _ = ((μParam * ‖u₀‖) * ε₁) * ‖h‖ := by ring
      _ ≤ (δ / 3) * ‖h‖ := mul_le_mul_of_nonneg_right hε_le (norm_nonneg h)
  have h2_bound : ‖h.1 • v‖ ≤ (δ / 3) * ‖h‖ := by
    rw [norm_smul]
    have hh1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    have hv_le : ‖v‖ ≤ ‖U'‖ * ‖h‖ := U'.le_opNorm h
    have hε_le : ‖U'‖ * ε₂ ≤ δ / 3 := mul_div_add_one_le (norm_nonneg U') (by positivity)
    calc ‖h.1‖ * ‖v‖
        ≤ ε₂ * (‖U'‖ * ‖h‖) :=
            mul_le_mul (hh1.trans hnh.le) hv_le (norm_nonneg v) hε₂.le
      _ = (‖U'‖ * ε₂) * ‖h‖ := by ring
      _ ≤ (δ / 3) * ‖h‖ := mul_le_mul_of_nonneg_right hε_le (norm_nonneg h)
  have h3_bound :
      ‖μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
          nonlocalLaplacianCLM ν (hγ θ₀)) v)‖ ≤ (δ / 3) * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμ]
    have hop := (nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
      nonlocalLaplacianCLM ν (hγ θ₀)).le_opNorm v
    have hv_le : ‖v‖ ≤ ‖U'‖ * ‖h‖ := U'.le_opNorm h
    have hε_le : (μParam * ‖U'‖) * ε₃ ≤ δ / 3 :=
      mul_div_add_one_le (mul_nonneg hμ (norm_nonneg U')) (by positivity)
    calc μParam * ‖(nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
            nonlocalLaplacianCLM ν (hγ θ₀)) v‖
        ≤ μParam * (ε₃ * (‖U'‖ * ‖h‖)) := by
            gcongr
            exact hop.trans (mul_le_mul hcL.le hv_le (norm_nonneg v) hε₃.le)
      _ = ((μParam * ‖U'‖) * ε₃) * ‖h‖ := by ring
      _ ≤ (δ / 3) * ‖h‖ := mul_le_mul_of_nonneg_right hε_le (norm_nonneg h)
  have hA_le : ‖nonlocalSystemOp ν (hγ (θ₀ + h.2)) μParam (lam₀ + h.1) (w - v)‖ ≤ δ * ‖h‖ := by
    rw [hArem]
    calc ‖μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
            nonlocalLaplacianCLM ν (hγ θ₀) - L' h.2) u₀) -
          h.1 • v +
          μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
            nonlocalLaplacianCLM ν (hγ θ₀)) v)‖
        ≤ ‖μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
              nonlocalLaplacianCLM ν (hγ θ₀) - L' h.2) u₀) - h.1 • v‖ +
            ‖μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
              nonlocalLaplacianCLM ν (hγ θ₀)) v)‖ := norm_add_le _ _
      _ ≤ ‖μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
              nonlocalLaplacianCLM ν (hγ θ₀) - L' h.2) u₀)‖ + ‖h.1 • v‖ +
            ‖μParam • ((nonlocalLaplacianCLM ν (hγ (θ₀ + h.2)) -
              nonlocalLaplacianCLM ν (hγ θ₀)) v)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (δ / 3) * ‖h‖ + (δ / 3) * ‖h‖ + (δ / 3) * ‖h‖ :=
            add_le_add (add_le_add h1_bound h2_bound) h3_bound
      _ = δ * ‖h‖ := by ring
  have hcoerc := mul_norm_le_norm_nonlocalSystemOp ν (hγ (θ₀ + h.2)) hμ (lam := lam₀ + h.1) (w - v)
  have hmul_le : (lam₀ / 2) * ‖w - v‖ ≤ (lam₀ / 2) * (c * ‖h‖) := by
    calc (lam₀ / 2) * ‖w - v‖
        ≤ (lam₀ + h.1) * ‖w - v‖ := mul_le_mul_of_nonneg_right hlam_lo.le (norm_nonneg _)
      _ ≤ ‖nonlocalSystemOp ν (hγ (θ₀ + h.2)) μParam (lam₀ + h.1) (w - v)‖ := hcoerc
      _ ≤ δ * ‖h‖ := hA_le
      _ = (lam₀ / 2) * (c * ‖h‖) := by simp only [δ, mul_assoc]
  exact le_of_mul_le_mul_left hmul_le (half_pos hlam₀)

/-- Continuous linear Fréchet derivative of the biparametric reduced objective
$J(u(\lambda, \theta); \lambda, \theta)$ at $(\lambda_0, \theta_0)$ (`ex_article.tex:336–340`):
$(d\lambda, d\theta) \mapsto d\lambda \langle f - u_0, p_0 \rangle +
\mu \langle p_0, L'(d\theta) u_0 \rangle$. -/
def bilevelKernelObjFDeriv {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    (L' : Θ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
    {μParam lam₀ : ℝ} (hμ : 0 ≤ μParam) (hlam₀ : 0 < lam₀) (f uc : Lp ℝ 2 ν) (θ₀ : Θ) :
    (ℝ × Θ) →L[ℝ] ℝ :=
  let u₀ := lowerLevelSol ν (hγ θ₀) hμ hlam₀ f
  let p₀ := adjointSol ν (hγ θ₀) hμ hlam₀ f uc
  (ContinuousLinearMap.fst ℝ ℝ Θ).smulRight ⟪f - u₀, p₀⟫_ℝ +
    μParam • ((innerSL ℝ p₀).comp ((L'.flip u₀).comp (ContinuousLinearMap.snd ℝ ℝ Θ)))

/-- Evaluation formula for `bilevelKernelObjFDeriv` on `(dl, dθ)`. -/
@[simp]
theorem bilevelKernelObjFDeriv_apply {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    (L' : Θ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
    {μParam lam₀ : ℝ} (hμ : 0 ≤ μParam) (hlam₀ : 0 < lam₀) (f uc : Lp ℝ 2 ν) (θ₀ : Θ)
    (dl : ℝ) (dθ : Θ) :
    bilevelKernelObjFDeriv ν hγ L' hμ hlam₀ f uc θ₀ (dl, dθ) =
      dl * ⟪f - lowerLevelSol ν (hγ θ₀) hμ hlam₀ f,
          adjointSol ν (hγ θ₀) hμ hlam₀ f uc⟫_ℝ +
        μParam * ⟪adjointSol ν (hγ θ₀) hμ hlam₀ f uc,
          L' dθ (lowerLevelSol ν (hγ θ₀) hμ hlam₀ f)⟫_ℝ := by
  simp [bilevelKernelObjFDeriv, smul_eq_mul]

/-- Joint Fréchet differentiability of $(\lambda, \theta) \mapsto J(u(\lambda, \theta); \lambda,
\theta)$ at $(\lambda_0, \theta_0)$ (`0 < lam₀`), matching
$\nabla_{\lambda, \theta} J = [\langle f - u, p \rangle,\;
\mu \partial_\theta \langle p, \mathcal{L}_\theta u \rangle]^\top$ (`ex_article.tex:335–340`). -/
theorem bilevelKernelObj_hasFDerivAt {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    {L' : Θ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {θ₀ : Θ}
    (hL' : HasFDerivAt (fun θ ↦ nonlocalLaplacianCLM ν (hγ θ)) L' θ₀)
    {μParam lam₀ : ℝ} (hμ : 0 ≤ μParam) (hlam₀ : 0 < lam₀) (f uc : Lp ℝ 2 ν) :
    HasFDerivAt (fun q : ℝ × Θ ↦ bilevelKernelObj ν γ hγ μParam hμ f uc q.1 q.2)
      (bilevelKernelObjFDeriv ν hγ L' hμ hlam₀ f uc θ₀) (lam₀, θ₀) := by
  let uExt : ℝ × Θ → Lp ℝ 2 ν :=
    fun q ↦ if hl : 0 < q.1 then lowerLevelSol ν (hγ q.2) hμ hl f else 0
  set u₀ := lowerLevelSol ν (hγ θ₀) hμ hlam₀ f
  set p₀ := adjointSol ν (hγ θ₀) hμ hlam₀ f uc
  set U' := lowerLevelSolFDeriv ν hγ L' hμ hlam₀ f θ₀
  have hu' : HasFDerivAt uExt U' (lam₀, θ₀) :=
    lowerLevelSol_hasFDerivAt_prod ν hγ hL' hμ hlam₀ f
  have hsub : HasFDerivAt (fun q : ℝ × Θ ↦ uExt q - uc) U' (lam₀, θ₀) := hu'.sub_const uc
  have hin : HasFDerivAt (fun q : ℝ × Θ ↦ (1 / 2 : ℝ) * ⟪uExt q - uc, uExt q - uc⟫_ℝ)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (uExt (lam₀, θ₀) - uc, uExt (lam₀, θ₀) - uc)).comp
        (U'.prod U'))) (lam₀, θ₀) :=
    (hsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)
  have hf_eq :
      (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (uExt (lam₀, θ₀) - uc, uExt (lam₀, θ₀) - uc)).comp
        (U'.prod U')) = bilevelKernelObjFDeriv ν hγ L' hμ hlam₀ f uc θ₀ := by
    apply ContinuousLinearMap.ext
    rintro ⟨dl, dθ⟩
    have hu_at : uExt (lam₀, θ₀) = u₀ := dite_eq_left hlam₀
    simp only [smul_apply, smul_eq_mul, fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hu_at, bilevelKernelObjFDeriv_apply]
    have hsym_u : ⟪U' (dl, dθ), u₀ - uc⟫_ℝ = ⟪u₀ - uc, U' (dl, dθ)⟫_ℝ := real_inner_comm _ _
    have hadj : ⟪u₀ - uc, U' (dl, dθ)⟫_ℝ =
        dl * ⟪f - u₀, p₀⟫_ℝ + μParam * ⟪p₀, L' dθ u₀⟫_ℝ := by
      have hadj_eq : u₀ - uc = nonlocalSystemOp ν (hγ θ₀) μParam lam₀ p₀ :=
        (adjointSol_eq ν (hγ θ₀) hμ hlam₀ f uc).symm
      have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
        (isSelfAdjoint_nonlocalSystemOp ν (hγ θ₀) μParam lam₀)
      have hsw : ⟪nonlocalSystemOp ν (hγ θ₀) μParam lam₀ p₀, U' (dl, dθ)⟫_ℝ =
          ⟪p₀, nonlocalSystemOp ν (hγ θ₀) μParam lam₀ (U' (dl, dθ))⟫_ℝ :=
        hsymm p₀ (U' (dl, dθ))
      rw [hadj_eq, hsw, nonlocalSystemOp_lowerLevelSolFDeriv ν hγ L' hμ hlam₀ f θ₀ dl dθ,
        inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm p₀ (f - u₀)]
    linarith [hsym_u, hadj]
  rw [hf_eq] at hin
  have hcongr : (fun q : ℝ × Θ ↦ bilevelKernelObj ν γ hγ μParam hμ f uc q.1 q.2) =ᶠ[𝓝 (lam₀, θ₀)]
      fun q : ℝ × Θ ↦ (1 / 2 : ℝ) * ⟪uExt q - uc, uExt q - uc⟫_ℝ := by
    have hopen : IsOpen {q : ℝ × Θ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds hlam₀] with q (hq : 0 < q.1)
    dsimp only [uExt]
    have hobj : bilevelKernelObj ν γ hγ μParam hμ f uc q.1 q.2 =
        (1 / 2 : ℝ) * ‖uc - lowerLevelSol ν (hγ q.2) hμ hq f‖ ^ 2 := dite_eq_left hq
    rw [hobj, dite_eq_left hq, real_inner_self_eq_norm_sq, norm_sub_rev]
  exact hin.congr_of_eventuallyEq hcongr

end JointSensitivity

/-! ### 3. Full Biparametric Projected-Gradient Optimality System (§2.4) -/

section BiparametricOptimalityConvex

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
/-- Riesz gradient in a real Hilbert parameter space $\Theta$ of the linear functional
$d\theta \mapsto \langle p, L'(d\theta) u \rangle_{L^2(\nu)}$. -/
def kernelLaplacianGrad {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] (L' : Θ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) (p u : Lp ℝ 2 ν) : Θ :=
  (InnerProductSpace.toDual ℝ Θ).symm ((innerSL ℝ p).comp (L'.flip u))

omit [IsFiniteMeasure ν] in
/-- Defining Riesz inner-product identity for `kernelLaplacianGrad`. -/
@[simp]
theorem inner_kernelLaplacianGrad {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] (L' : Θ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) (p u : Lp ℝ 2 ν) (dθ : Θ) :
    ⟪kernelLaplacianGrad ν L' p u, dθ⟫_ℝ = ⟪p, L' dθ u⟫_ℝ := by
  simp [kernelLaplacianGrad]

/-- Full biparametric bilevel optimality system on a nonempty compact convex parameter set
$\Theta \subseteq \mathcal{H}$ in a real Hilbert space (`ex_article.tex:322–333`): when $\mu > 0$,
$0 < \Lambda_{\min} \le \Lambda_{\max}$, and $\theta \mapsto \Delta_{\gamma_\theta}$ is Fréchet
differentiable, there exists a global optimal pair $(\lambda^*, \theta^*)$ with state $u^*$ and
adjoint $p^*$ satisfying both projected-gradient stationarity equations
$\mathrm{proj}_\Lambda(\lambda^* + c \langle u^* - f, p^* \rangle) = \lambda^*$ and
$\mathrm{proj}_\Theta(\theta^* - c \, \partial_\theta \langle p^*, \mathcal{L}_\theta u^* \rangle) =
\theta^*$ for all $c > 0$. -/
theorem exists_biparametric_optimal_solution_convex
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {ΘSet : Set Θ} (hΘ_compact : IsCompact ΘSet) (hΘ_ne : ΘSet.Nonempty)
    (hΘ_convex : Convex ℝ ΘSet)
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    {L' : Θ → Θ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}
    (hL' : ∀ θ ∈ ΘSet, HasFDerivAt (fun ϑ ↦ nonlocalLaplacianCLM ν (hγ ϑ)) (L' θ) θ)
    {μParam Λmin Λmax : ℝ} (hμ : 0 < μParam) (hΛmin : 0 < Λmin) (hΛ : Λmin ≤ Λmax)
    (f uc : Lp ℝ 2 ν) :
    ∃ (lam : ℝ) (hlam_pos : 0 < lam) (θ : Θ) (u p : Lp ℝ 2 ν),
      let g_θ : Θ := kernelLaplacianGrad ν (L' θ) p u
      lam ∈ Set.Icc Λmin Λmax ∧ θ ∈ ΘSet ∧
      u = lowerLevelSol ν (hγ θ) hμ.le hlam_pos f ∧
      (∀ v : Lp ℝ 2 ν, denoisingEnergy ν (γ θ) μParam lam f u ≤
        denoisingEnergy ν (γ θ) μParam lam f v) ∧
      (∀ (l : ℝ) (hl : 0 < l) (ϑ : Θ), l ∈ Set.Icc Λmin Λmax → ϑ ∈ ΘSet →
        (1 / 2 : ℝ) * ‖uc - u‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖uc - lowerLevelSol ν (hγ ϑ) hμ.le hl f‖ ^ 2) ∧
      nonlocalSystemOp ν (hγ θ) μParam lam u = lam • f ∧
      nonlocalSystemOp ν (hγ θ) μParam lam p = u - uc ∧
      (∀ dθ : Θ, ⟪g_θ, dθ⟫_ℝ = ⟪p, L' θ dθ u⟫_ℝ) ∧
      (∀ c : ℝ, 0 < c → projInterval Λmin Λmax (lam + c * ⟪u - f, p⟫_ℝ) = lam) ∧
      (∀ c : ℝ, 0 < c → convexProjection ΘSet (θ - c • g_θ) = θ) := by
  let K : Set (ℝ × Θ) := Set.Icc Λmin Λmax ×ˢ ΘSet
  let obj : ℝ × Θ → ℝ := fun q ↦ bilevelKernelObj ν γ hγ μParam hμ.le f uc q.1 q.2
  have hcont : ContinuousOn obj K := fun ⟨l, ϑ⟩ hq ↦
    (bilevelKernelObj_hasFDerivAt ν hγ (hL' ϑ hq.2) hμ.le (lt_of_lt_of_le hΛmin hq.1.1)
      f uc).continuousAt.continuousWithinAt
  obtain ⟨⟨lam, θ⟩, hmem, hmin⟩ := (isCompact_Icc.prod hΘ_compact).exists_isMinOn
    (Set.Nonempty.prod ⟨Λmin, Set.left_mem_Icc.2 hΛ⟩ hΘ_ne) hcont
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛmin hmem.1.1
  set u := lowerLevelSol ν (hγ θ) hμ.le hlam_pos f
  set p := adjointSol ν (hγ θ) hμ.le hlam_pos f uc
  set g_θ : Θ := kernelLaplacianGrad ν (L' θ) p u
  have hJ' := bilevelKernelObj_hasFDerivAt ν hγ (hL' θ hmem.2) hμ.le hlam_pos f uc
  have hK_conv : Convex ℝ K := (convex_Icc Λmin Λmax).prod hΘ_convex
  have hvar : ∀ l ∈ Set.Icc Λmin Λmax, ∀ ϑ ∈ ΘSet,
      0 ≤ (l - lam) * ⟪f - u, p⟫_ℝ + μParam * ⟪p, L' θ (ϑ - θ) u⟫_ℝ := by
    intro l hl ϑ hϑ
    have htan := sub_mem_posTangentConeAt_of_openSegment_subset
      (hK_conv.openSegment_subset hmem (Set.mk_mem_prod hl hϑ))
    have hnn := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hJ'.hasFDerivWithinAt htan
    simpa [Prod.mk_sub_mk, bilevelKernelObjFDeriv_apply] using hnn
  refine ⟨lam, hlam_pos, θ, u, p, hmem.1, hmem.2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = u
    · subst hv; exact le_rfl
    · exact (lowerLevelSol_unique_minimizer ν (hγ θ) hμ.le hlam_pos f v hv).le
  · intro l hl ϑ hl_mem hϑ_mem
    have hle : obj (lam, θ) ≤ obj (l, ϑ) := hmin (Set.mk_mem_prod hl_mem hϑ_mem)
    have h1 : obj (lam, θ) = (1 / 2 : ℝ) * ‖uc - u‖ ^ 2 := dite_eq_left hlam_pos
    have h2 : obj (l, ϑ) = (1 / 2 : ℝ) * ‖uc - lowerLevelSol ν (hγ ϑ) hμ.le hl f‖ ^ 2 :=
      dite_eq_left hl
    rwa [h1, h2] at hle
  · simpa [nonlocalSystemOp_apply] using lowerLevelSol_eq ν (hγ θ) hμ.le hlam_pos f
  · exact adjointSol_eq ν (hγ θ) hμ.le hlam_pos f uc
  · intro dθ
    exact inner_kernelLaplacianGrad ν (L' θ) p u dθ
  · rw [projInterval_eq_self_iff hΛ hmem.1]
    intro l hl
    have h0 := hvar l hl θ hmem.2
    simp only [sub_self, map_zero, zero_apply, inner_zero_right, mul_zero, add_zero] at h0
    have hneg : ⟪u - f, p⟫_ℝ = -⟪f - u, p⟫_ℝ := by rw [← inner_neg_left, neg_sub]
    rw [hneg, neg_mul]
    nlinarith
  · intro c hc
    rw [convexProjection_eq_iff_inner_le_zero hΘ_ne hΘ_compact.isClosed hΘ_convex]
    refine ⟨hmem.2, fun ϑ hϑ ↦ ?_⟩
    have h0 := hvar lam hmem.1 ϑ hϑ
    simp only [sub_self, zero_mul, zero_add] at h0
    have hg_nonneg : 0 ≤ ⟪g_θ, ϑ - θ⟫_ℝ := by
      rw [inner_kernelLaplacianGrad]
      exact nonneg_of_mul_nonneg_right h0 hμ
    have hsub_eq : (θ - c • g_θ) - θ = -(c • g_θ) := by abel
    rw [hsub_eq, inner_neg_left, inner_smul_left, conj_trivial]
    nlinarith

end BiparametricOptimalityConvex

/-! ### 4. Scalar Kernel-Derivative Calculus (`ex_article.tex:341–354`) & Witness -/

section ScalarKernelDerivative

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

private lemma inner_neg_nonlocalDiffCLM_eq_integral {dγ : Ω → Ω → ℝ}
    (hdγ : MemLp (Function.uncurry dγ) ∞ (ν.prod ν)) (p u : Lp ℝ 2 ν) :
    ⟪p, -(nonlocalDiffCLM ν hdγ u)⟫_ℝ =
      ∫ x, p x * (u x * ∫ y, dγ x y ∂ν - ∫ y, u y * dγ x y ∂ν) ∂ν := by
  rw [inner_neg_right, L2.inner_def]
  have hint_prod : Integrable (fun q : Ω × Ω ↦ u q.2 * dγ q.1 q.2) (ν.prod ν) :=
    memLp_one_iff_integrable.1
      (((hdγ.mul ((Lp.memLp u).comp_snd ν)).mono_exponent one_le_two).ae_eq
        (.of_forall fun q ↦ by change dγ q.1 q.2 * u q.2 = u q.2 * dγ q.1 q.2; ring))
  have hint_inner :
      ∫ x, ⟪p x, (nonlocalDiffCLM ν hdγ u : Ω → ℝ) x⟫_ℝ ∂ν =
        ∫ x, p x * (∫ y, (u y - u x) * dγ x y ∂ν) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_nonlocalDiffCLM ν hdγ u] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint_inner, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hint_prod.prod_right_ae, ae_integrable_and_norm_degree_le ν hdγ] with
    x hint_u hx_deg
  rw [← integral_const_mul (u x) (dγ x), ← integral_sub (hx_deg.1.const_mul (u x)) hint_u]
  have hneg_int : -(∫ y, (u y - u x) * dγ x y ∂ν) =
      ∫ y, (u x * dγ x y - u y * dγ x y) ∂ν := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
  rw [neg_mul_eq_mul_neg, hneg_int]

/-- Scalar kernel-derivative formula for $\mu \partial_\theta \langle p, -\mathcal{L}_\theta u
\rangle$ (`ex_article.tex:342–354`) when difference quotients of $\gamma_\theta$ converge to `dγ`
in $L^\infty(\nu \times \nu)$. -/
theorem nonlocalLaplacian_inner_hasDerivAt
    {γ : ℝ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    {dγ : Ω → Ω → ℝ} (hdγ : MemLp (Function.uncurry dγ) ∞ (ν.prod ν)) {θ₀ : ℝ}
    (hquot : Tendsto (fun h : ℝ ↦
      eLpNorm (Function.uncurry fun x y ↦ h⁻¹ * (γ (θ₀ + h) x y - γ θ₀ x y) - dγ x y)
        ∞ (ν.prod ν)) (𝓝[≠] 0) (𝓝 0))
    (μParam : ℝ) (p u : Lp ℝ 2 ν) :
    HasDerivAt (fun θ ↦ μParam * ⟪p, -(nonlocalLaplacianCLM ν (hγ θ) u)⟫_ℝ)
      (μParam * ∫ x, p x * (u x * ∫ y, dγ x y ∂ν - ∫ y, u y * dγ x y ∂ν) ∂ν) θ₀ := by
  have hL := nonlocalLaplacianCLM_hasDerivAt_of_eLpNorm ν hγ hdγ hquot
  let evNeg : (Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) →L[ℝ] ℝ :=
    (innerSL ℝ p).comp (-(ContinuousLinearMap.apply ℝ (Lp ℝ 2 ν) u))
  have hcomp := (evNeg.hasFDerivAt.comp_hasDerivAt θ₀ hL).const_mul μParam
  have hval : evNeg (nonlocalDiffCLM ν hdγ) =
      ∫ x, p x * (u x * ∫ y, dγ x y ∂ν - ∫ y, u y * dγ x y ∂ν) ∂ν := by
    simpa [evNeg] using inner_neg_nonlocalDiffCLM_eq_integral ν hdγ p u
  rw [hval] at hcomp
  exact hcomp.congr_of_eventuallyEq (.of_forall fun θ ↦ by simp [evNeg])

/-- Combined scalar kernel-derivative calculus theorem (`ex_article.tex:335–354`): when difference
quotients of $\gamma_\theta$ at $\theta_0 \in \mathbb{R}$ converge in $L^\infty(\nu \times \nu)$ to
`dγ`, both (i) $\theta \mapsto \mu \langle p, -\mathcal{L}_\theta u \rangle$ for arbitrary
$p, u \in L^2(\nu)$ and (ii) the reduced upper-level objective $\theta \mapsto J(u(\lambda_0,
\theta); \lambda_0, \theta)$ (`0 < lam₀`) are differentiable at $\theta_0$ with exact integral
derivatives. -/
theorem biparametric_scalar_kernel_hasDerivAt
    {γ : ℝ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    {dγ : Ω → Ω → ℝ} (hdγ : MemLp (Function.uncurry dγ) ∞ (ν.prod ν)) {θ₀ : ℝ}
    (hquot : Tendsto (fun h : ℝ ↦
      eLpNorm (Function.uncurry fun x y ↦ h⁻¹ * (γ (θ₀ + h) x y - γ θ₀ x y) - dγ x y)
        ∞ (ν.prod ν)) (𝓝[≠] 0) (𝓝 0))
    {μParam lam₀ : ℝ} (hμ : 0 ≤ μParam) (hlam₀ : 0 < lam₀) (f uc : Lp ℝ 2 ν) :
    let u₀ := lowerLevelSol ν (hγ θ₀) hμ hlam₀ f
    let p₀ := adjointSol ν (hγ θ₀) hμ hlam₀ f uc
    (∀ p u : Lp ℝ 2 ν,
      HasDerivAt (fun θ ↦ μParam * ⟪p, -(nonlocalLaplacianCLM ν (hγ θ) u)⟫_ℝ)
        (μParam * ∫ x, p x * (u x * ∫ y, dγ x y ∂ν - ∫ y, u y * dγ x y ∂ν) ∂ν) θ₀) ∧
    HasDerivAt (fun θ ↦ bilevelKernelObj ν γ hγ μParam hμ f uc lam₀ θ)
      (-μParam * ∫ x, p₀ x * (u₀ x * ∫ y, dγ x y ∂ν - ∫ y, u₀ y * dγ x y ∂ν) ∂ν) θ₀ := by
  dsimp only
  refine ⟨fun p u ↦ nonlocalLaplacian_inner_hasDerivAt ν hγ hdγ hquot μParam p u, ?_⟩
  set u₀ := lowerLevelSol ν (hγ θ₀) hμ hlam₀ f
  set p₀ := adjointSol ν (hγ θ₀) hμ hlam₀ f uc
  have hL : HasFDerivAt (fun θ ↦ nonlocalLaplacianCLM ν (hγ θ))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (nonlocalDiffCLM ν hdγ)) θ₀ :=
    (nonlocalLaplacianCLM_hasDerivAt_of_eLpNorm ν hγ hdγ hquot).hasFDerivAt
  have hJ := bilevelKernelObj_hasFDerivAt ν hγ hL hμ hlam₀ f uc
  have hcurve : HasDerivAt (fun θ : ℝ ↦ (lam₀, θ)) (0, 1) θ₀ :=
    (hasDerivAt_const θ₀ lam₀).prodMk (hasDerivAt_id θ₀)
  have hcomp := hJ.comp_hasDerivAt θ₀ hcurve
  have hderiv_val :
      bilevelKernelObjFDeriv ν hγ
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (nonlocalDiffCLM ν hdγ))
        hμ hlam₀ f uc θ₀ (0, 1) =
        -μParam * ∫ x, p₀ x * (u₀ x * ∫ y, dγ x y ∂ν - ∫ y, u₀ y * dγ x y ∂ν) ∂ν := by
    rw [bilevelKernelObjFDeriv_apply]
    simp only [zero_mul, zero_add, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul]
    have hneg : ⟪p₀, nonlocalDiffCLM ν hdγ u₀⟫_ℝ = -⟪p₀, -(nonlocalDiffCLM ν hdγ u₀)⟫_ℝ := by
      rw [inner_neg_right, neg_neg]
    rw [hneg, inner_neg_nonlocalDiffCLM_eq_integral ν hdγ p₀ u₀]
    ring
  rw [hderiv_val] at hcomp
  exact hcomp

end ScalarKernelDerivative

section BiparametricWitness

/-- Parameterized Gaussian kernel $\gamma_\theta(x, y) = \exp(-\theta \min(1, (x - y)^2))$
matching $\gamma_\theta(x, y) = \exp(-\theta (x - y)^2)$ on $[0, 1]^2$ (`ex_article.tex:2270`,
$\theta = \sigma^{-2}$). -/
def unitIccGaussianThetaKernel (θ x y : ℝ) : ℝ :=
  Real.exp (-θ * min 1 ((x - y) ^ 2))

/-- `unitIccGaussianThetaKernel θ` satisfies `IsBoundedNonlocalKernel` on
$([0, 1], \mathrm{volume}|_{[0,1]})$ for every $\theta \in \mathbb{R}$. -/
theorem unitIccGaussianThetaKernel_isBounded (θ : ℝ) :
    IsBoundedNonlocalKernel (volume.restrict (Set.Icc (0 : ℝ) 1))
      (unitIccGaussianThetaKernel θ) := by
  have hcont : Continuous (Function.uncurry (unitIccGaussianThetaKernel θ)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.min ((continuous_fst.sub continuous_snd).pow 2)))
  refine ⟨fun x y ↦ (Real.exp_pos _).le, fun x y ↦ ?_,
    memLp_top_of_bound hcont.aestronglyMeasurable (Real.exp |θ|) (.of_forall fun p ↦ ?_)⟩
  · dsimp only [unitIccGaussianThetaKernel]
    rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]
  · change ‖Real.exp (-θ * min 1 ((p.1 - p.2) ^ 2))‖ ≤ Real.exp |θ|
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have hr0 : 0 ≤ min (1 : ℝ) ((p.1 - p.2) ^ 2) := le_min zero_le_one (sq_nonneg _)
    have hr1 : min (1 : ℝ) ((p.1 - p.2) ^ 2) ≤ 1 := min_le_left _ _
    calc -θ * min 1 ((p.1 - p.2) ^ 2)
        ≤ |θ| * min 1 ((p.1 - p.2) ^ 2) :=
          mul_le_mul_of_nonneg_right (neg_le_abs θ) hr0
      _ ≤ |θ| * 1 := mul_le_mul_of_nonneg_left hr1 (abs_nonneg θ)
      _ = |θ| := mul_one _

/-- Joint non-vacuity witness on $([0, 1], \mathrm{volume}|_{[0,1]})$ for both
`exists_biparametric_optimal_solution_convex` and `biparametric_scalar_kernel_hasDerivAt` with
Gaussian kernel $\gamma_\theta(x, y) = \exp(-\theta (x - y)^2)$ on $[0, 1]^2$, $\Lambda = [1, 2]$,
$\Theta = [1, 2]$, $\mu = 1$, $f(x) = x$, and $u_c(x) = 1/2$. -/
theorem unitIcc_biparametric_bilevel_witness :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let hγ : ∀ θ, IsBoundedNonlocalKernel ν (unitIccGaussianThetaKernel θ) :=
      unitIccGaussianThetaKernel_isBounded
    let dγ : ℝ → ℝ → ℝ → ℝ := fun θ x y ↦
      -min 1 ((x - y) ^ 2) * unitIccGaussianThetaKernel θ x y
    let f : Lp ℝ 2 ν :=
      (memLp_of_bounded (a := 0) (b := 1) (.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx, id_eq]; exact hx
        · rw [Set.indicator_of_notMem hx]; exact ⟨le_rfl, zero_le_one⟩)
        (continuous_id.aestronglyMeasurable.indicator measurableSet_Icc) 2).toLp
        (Set.indicator (Set.Icc (0 : ℝ) 1) id)
    let uc : Lp ℝ 2 ν := (memLp_const (1 / 2 : ℝ)).toLp (fun _ ↦ (1 / 2 : ℝ))
    ∃ (lam θ : ℝ) (u p : Lp ℝ 2 ν),
      let g_θ : ℝ := -(∫ x, p x * (u x * ∫ y, dγ θ x y ∂ν - ∫ y, u y * dγ θ x y ∂ν) ∂ν)
      lam ∈ Set.Icc (1 : ℝ) 2 ∧ θ ∈ Set.Icc (1 : ℝ) 2 ∧
      nonlocalSystemOp ν (hγ θ) 1 lam u = lam • f ∧
      nonlocalSystemOp ν (hγ θ) 1 lam p = u - uc ∧
      (∀ c : ℝ, 0 < c → projInterval 1 2 (lam + c * ⟪u - f, p⟫_ℝ) = lam) ∧
      (∀ c : ℝ, 0 < c → convexProjection (Set.Icc (1 : ℝ) 2) (θ - c • g_θ) = θ) ∧
      HasDerivAt (fun ϑ ↦ (1 : ℝ) * ⟪p, -(nonlocalLaplacianCLM ν (hγ ϑ) u)⟫_ℝ)
        ((1 : ℝ) * ∫ x, p x * (u x * ∫ y, dγ θ x y ∂ν - ∫ y, u y * dγ θ x y ∂ν) ∂ν) θ := by
  dsimp only
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let _ : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let hγ := unitIccGaussianThetaKernel_isBounded
  let r : ℝ → ℝ → ℝ := fun x y ↦ min 1 ((x - y) ^ 2)
  let dγ : ℝ → ℝ → ℝ → ℝ := fun θ x y ↦ -r x y * unitIccGaussianThetaKernel θ x y
  have hdγ_mem : ∀ θ, MemLp (Function.uncurry (dγ θ)) ∞ (ν.prod ν) := fun θ ↦ by
    have hcont : Continuous (Function.uncurry (dγ θ)) :=
      (continuous_const.min ((continuous_fst.sub continuous_snd).pow 2)).neg.mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.min ((continuous_fst.sub continuous_snd).pow 2))))
    refine memLp_top_of_bound hcont.aestronglyMeasurable (Real.exp |θ|) (.of_forall fun q ↦ ?_)
    change ‖-r q.1 q.2 * unitIccGaussianThetaKernel θ q.1 q.2‖ ≤ Real.exp |θ|
    have hr0 : 0 ≤ r q.1 q.2 := le_min zero_le_one (sq_nonneg _)
    have hr1 : r q.1 q.2 ≤ 1 := min_le_left _ _
    dsimp only [unitIccGaussianThetaKernel]
    rw [norm_mul, norm_neg, Real.norm_of_nonneg hr0,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc r q.1 q.2 * Real.exp (-θ * min 1 ((q.1 - q.2) ^ 2))
        ≤ 1 * Real.exp |θ| := mul_le_mul hr1 (Real.exp_le_exp.2 <| by
          calc -θ * r q.1 q.2 ≤ |θ| * r q.1 q.2 := mul_le_mul_of_nonneg_right (neg_le_abs θ) hr0
            _ ≤ |θ| * 1 := mul_le_mul_of_nonneg_left hr1 (abs_nonneg θ)
            _ = |θ| := mul_one _) (Real.exp_pos _).le zero_le_one
      _ = Real.exp |θ| := one_mul _
  have hquot : ∀ θ₀ : ℝ, Tendsto (fun h : ℝ ↦
      eLpNorm (Function.uncurry fun x y ↦
        h⁻¹ * (unitIccGaussianThetaKernel (θ₀ + h) x y -
          unitIccGaussianThetaKernel θ₀ x y) - dγ θ₀ x y) ∞ (ν.prod ν)) (𝓝[≠] 0) (𝓝 0) := by
    intro θ₀
    have hbound : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        eLpNorm (Function.uncurry fun x y ↦
          h⁻¹ * (unitIccGaussianThetaKernel (θ₀ + h) x y -
            unitIccGaussianThetaKernel θ₀ x y) - dγ θ₀ x y) ∞ (ν.prod ν) ≤
          ENNReal.ofReal (Real.exp |θ₀| * |h|) := by
      have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)
      filter_upwards [hball, self_mem_nhdsWithin] with h hh_lt hh_ne
      have hh_le : |h| ≤ 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh_lt
        exact hh_lt.le
      have hae : ∀ᵐ q : ℝ × ℝ ∂(ν.prod ν),
          ‖(Function.uncurry fun x y ↦
            h⁻¹ * (unitIccGaussianThetaKernel (θ₀ + h) x y -
              unitIccGaussianThetaKernel θ₀ x y) - dγ θ₀ x y) q‖ ≤
            Real.exp |θ₀| * |h| := by
        refine .of_forall fun q ↦ ?_
        have hr0 : 0 ≤ r q.1 q.2 := le_min zero_le_one (sq_nonneg _)
        have hr1 : r q.1 q.2 ≤ 1 := min_le_left _ _
        have hh0 : h ≠ 0 := hh_ne
        have hrew : h⁻¹ * (unitIccGaussianThetaKernel (θ₀ + h) q.1 q.2 -
            unitIccGaussianThetaKernel θ₀ q.1 q.2) - dγ θ₀ q.1 q.2 =
            Real.exp (-θ₀ * r q.1 q.2) * h⁻¹ *
              (Real.exp (-h * r q.1 q.2) - 1 - (-h * r q.1 q.2)) := by
          simp only [unitIccGaussianThetaKernel, dγ, r]
          rw [show -(θ₀ + h) * min 1 ((q.1 - q.2) ^ 2) =
            (-θ₀ * min 1 ((q.1 - q.2) ^ 2)) + (-h * min 1 ((q.1 - q.2) ^ 2)) by ring, Real.exp_add]
          field_simp [hh0]
        change ‖h⁻¹ * (unitIccGaussianThetaKernel (θ₀ + h) q.1 q.2 -
            unitIccGaussianThetaKernel θ₀ q.1 q.2) - dγ θ₀ q.1 q.2‖ ≤ Real.exp |θ₀| * |h|
        rw [hrew, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_inv,
          Real.norm_eq_abs h]
        have hexp_bound : ‖Real.exp (-h * r q.1 q.2) - 1 - (-h * r q.1 q.2)‖ ≤
            ‖-h * r q.1 q.2‖ ^ 2 := by
          refine Real.norm_exp_sub_one_sub_id_le ?_
          rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg hr0]
          exact (mul_le_mul hh_le hr1 hr0 zero_le_one).trans_eq (one_mul 1)
        have hg_le : Real.exp (-θ₀ * r q.1 q.2) ≤ Real.exp |θ₀| :=
          Real.exp_le_exp.2 <| by
            calc -θ₀ * r q.1 q.2 ≤ |θ₀| * r q.1 q.2 :=
                  mul_le_mul_of_nonneg_right (neg_le_abs θ₀) hr0
              _ ≤ |θ₀| * 1 := mul_le_mul_of_nonneg_left hr1 (abs_nonneg θ₀)
              _ = |θ₀| := mul_one _
        have hr_sq : (r q.1 q.2) ^ 2 ≤ 1 := by nlinarith
        calc Real.exp (-θ₀ * r q.1 q.2) * |h|⁻¹ *
              ‖Real.exp (-h * r q.1 q.2) - 1 - (-h * r q.1 q.2)‖
            ≤ Real.exp |θ₀| * |h|⁻¹ * ‖-h * r q.1 q.2‖ ^ 2 := by
              gcongr
          _ = Real.exp |θ₀| * (|h|⁻¹ * |h| ^ 2) * (r q.1 q.2) ^ 2 := by
              rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg hr0]; ring
          _ = Real.exp |θ₀| * |h| * (r q.1 q.2) ^ 2 := by
              have habs_ne : |h| ≠ 0 := abs_ne_zero.2 hh0
              rw [sq, ← mul_assoc |h|⁻¹, inv_mul_cancel₀ habs_ne, one_mul]
          _ ≤ Real.exp |θ₀| * |h| * 1 := by gcongr
          _ = Real.exp |θ₀| * |h| := mul_one _
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun x y ↦
            h⁻¹ * (unitIccGaussianThetaKernel (θ₀ + h) x y -
              unitIccGaussianThetaKernel θ₀ x y) - dγ θ₀ x y) (ν.prod ν) :=
        (((hγ (θ₀ + h)).aestronglyMeasurable.sub (hγ θ₀).aestronglyMeasurable).const_smul
          h⁻¹).sub (hdγ_mem θ₀).aestronglyMeasurable
      simpa using eLpNorm_le_of_ae_bound (p := ∞) hmeas hae
    have hlim0 : Tendsto (fun h : ℝ ↦ ENNReal.ofReal (Real.exp |θ₀| * |h|)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ ENNReal.ofReal (Real.exp |θ₀| * |h|)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_abs)
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun _ ↦ bot_le) hbound
  let L' : ℝ → ℝ →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := fun θ ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (nonlocalDiffCLM ν (hdγ_mem θ))
  have hL' : ∀ θ ∈ Set.Icc (1 : ℝ) 2,
      HasFDerivAt (fun ϑ ↦ nonlocalLaplacianCLM ν (hγ ϑ)) (L' θ) θ := fun θ _ ↦
    (nonlocalLaplacianCLM_hasDerivAt_of_eLpNorm ν hγ (hdγ_mem θ) (hquot θ)).hasFDerivAt
  let fFun : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) id
  have hf_mem : MemLp fFun 2 ν :=
    memLp_of_bounded (a := 0) (b := 1) (.of_forall fun x ↦ by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, id_eq]; exact hx
      · rw [Set.indicator_of_notMem hx]; exact ⟨le_rfl, zero_le_one⟩)
      (continuous_id.aestronglyMeasurable.indicator measurableSet_Icc) 2
  let f : Lp ℝ 2 ν := hf_mem.toLp fFun
  let uc : Lp ℝ 2 ν := (memLp_const (1 / 2 : ℝ)).toLp (fun _ ↦ (1 / 2 : ℝ))
  obtain ⟨lam, hlam, θ, u, p, hlam_mem, hθ_mem, _, _, _, hstate, hadj, hg_inner,
      hproj_lam, hproj_θ⟩ :=
    exists_biparametric_optimal_solution_convex ν isCompact_Icc
      ⟨1, Set.left_mem_Icc.2 (by norm_num)⟩ (convex_Icc 1 2) hγ hL'
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) f uc
  have hg_eq :
      kernelLaplacianGrad ν (L' θ) p u =
        -(∫ x, p x * (u x * ∫ y, dγ θ x y ∂ν - ∫ y, u y * dγ θ x y ∂ν) ∂ν) := by
    have h1 := hg_inner (1 : ℝ)
    simp only [RCLike.inner_apply, conj_trivial, one_mul, L', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul] at h1
    rw [h1]
    have hneg : ⟪p, nonlocalDiffCLM ν (hdγ_mem θ) u⟫_ℝ =
        -⟪p, -(nonlocalDiffCLM ν (hdγ_mem θ) u)⟫_ℝ := by
      rw [inner_neg_right, neg_neg]
    rw [hneg, inner_neg_nonlocalDiffCLM_eq_integral ν (hdγ_mem θ) p u]
  rw [hg_eq] at hproj_θ
  have hscalar := (biparametric_scalar_kernel_hasDerivAt ν hγ (hdγ_mem θ) (hquot θ)
    (by norm_num : (0 : ℝ) ≤ 1) hlam f uc).1 p u
  exact ⟨lam, θ, u, p, hlam_mem, hθ_mem, hstate, hadj, hproj_lam, hproj_θ, hscalar⟩

end BiparametricWitness

end Papers.arxiv_2407_06834

end

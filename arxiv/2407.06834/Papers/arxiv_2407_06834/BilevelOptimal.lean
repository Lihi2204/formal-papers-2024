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

public import Papers.arxiv_2407_06834.NonlocalBilevel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous & Discrete Bilevel Parameter Learning and NFFT/DGT Representation

Formalization of Sections 2.4 (remaining optimality theorems and biparametric extension), 3
(NFFT trigonometric polynomial and Discrete Gauss Transform), and 5.5 (discretized multi-sample
bilevel parameter learning), together with an explicit non-degenerate intended-domain witness
over Lebesgue measure on $[0, 1]$, from Miniguano-Trujillo, Pearson, and Goddard, *"Efficient
nonlocal linear image denoising: Bilevel optimization with Nonequispaced Fast Fourier Transform and
matrix-free preconditioning"* (`arXiv:2407.06834v2`), under standard Lean axioms.

## Main declarations

- **Continuous bilevel optimality & biparametric control (§2.4)**:
  `adjointSol`, `adjointSol_eq`, `bilevelReducedObj`, `bilevelReducedObj_hasDerivAt`,
  `bilevelReducedObj_continuousOn`, `exists_bilevel_optimal_solution`,
  `bilevelKernelObj`, `lowerLevelSol_continuousOn_prod`, `exists_biparametric_optimal_solution`.
- **NFFT trigonometric polynomial & Discrete Gauss Transform (§3)**:
  `nfftIndexBox`, `nfftIndexBox_card`, `nfftIndexBox_min_pow_le_card`, `nfftEval`,
  `nfftAdjointEval`, `nfftEval_periodic_int`, `nfftEval_adjoint_inner`,
  `nfftEval_mul_nfftAdjointEval`, `discreteGaussTransform`, `discreteExtendedAnova_mulVec_eq`.
- **Discretized multi-sample bilevel parameter learning (§5.5) & Intended-domain witness**:
  `discreteLowerEnergy`, `discreteLowerSystemMat`, `discreteLowerSol`,
  `discreteLowerSol_eq`, `discreteLowerSol_unique_minimizer`,
  `exists_discrete_bilevel_optimal_solution`,
  `unitIccExtendedAnovaKernel`, `unitIccExtendedAnovaKernel_isBounded`,
  `unitIcc_continuous_bilevel_witness`.

## Source correspondence

- Section 2.4, Eq. (2.5b), Theorem 2.3, and Eq. (2.7): `adjointSol`,
  `bilevelReducedObj_hasDerivAt`, `exists_bilevel_optimal_solution`,
  `lowerLevelSol_continuousOn_prod`, `exists_biparametric_optimal_solution`.
- Section 3, Eqs. (3.1)–(3.2), and Section 2.6, Eq. (2.11): `nfftIndexBox`, `nfftEval`,
  `nfftAdjointEval`, `nfftEval_adjoint_inner`, `nfftEval_mul_nfftAdjointEval`,
  `discreteGaussTransform`, `discreteExtendedAnova_mulVec_eq`.
- Section 5.5, Eq. (5.1) and Eq. (5.1b): `discreteLowerEnergy`,
  `discreteLowerSystemMat`, `discreteLowerSol_unique_minimizer`,
  `exists_discrete_bilevel_optimal_solution`.

## Formalization Notes

None for the sections formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06834

open MeasureTheory Filter Finset
open scoped BigOperators InnerProductSpace Topology ENNReal NNReal

/-! ### 1. Continuous Bilevel Optimality & Biparametric Control (§2.4) -/

section BilevelOptimality

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

/-- Adjoint state $p(\lambda) \in L^2(\nu)$ solving $-\mu \Delta_\gamma p + \lambda p =
u(\lambda) - u_c$. -/
def adjointSol {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (f uc : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (existsUnique_nonlocalSystemOp ν hγ hμ hlam (lowerLevelSol ν hγ hμ hlam f - uc)).choose

/-- Adjoint equation $A(\lambda) p(\lambda) = u(\lambda) - u_c$. -/
theorem adjointSol_eq {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (f uc : Lp ℝ 2 ν) :
    nonlocalSystemOp ν hγ μParam lam (adjointSol ν hγ hμ hlam f uc) =
      lowerLevelSol ν hγ hμ hlam f - uc :=
  (existsUnique_nonlocalSystemOp ν hγ hμ hlam
    (lowerLevelSol ν hγ hμ hlam f - uc)).choose_spec.1

/-- Reduced upper-level objective $j(\lambda) = \frac{1}{2} \|u_c - u(\lambda)\|_{L^2(\nu)}^2$
(totalized to $0$ when $\lambda \le 0$). -/
def bilevelReducedObj {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (μParam : ℝ) (hμ : 0 ≤ μParam) (f uc : Lp ℝ 2 ν) (lam : ℝ) : ℝ :=
  if hl : 0 < lam then (1 / 2 : ℝ) * ‖uc - lowerLevelSol ν hγ hμ hl f‖ ^ 2 else 0

/-- Definitional unfolding lemma for `bilevelReducedObj`. -/
lemma bilevelReducedObj_def {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    (μParam : ℝ) (hμ : 0 ≤ μParam) (f uc : Lp ℝ 2 ν) (lam : ℝ) :
    bilevelReducedObj ν hγ μParam hμ f uc lam =
      if hl : 0 < lam then (1 / 2 : ℝ) * ‖uc - lowerLevelSol ν hγ hμ hl f‖ ^ 2 else 0 :=
  by rfl

/-- Exact derivative of the reduced objective at $\lambda > 0$:
$j'(\lambda) = \langle f - u(\lambda), p(\lambda) \rangle_{L^2(\nu)}$. -/
theorem bilevelReducedObj_hasDerivAt {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) (f uc : Lp ℝ 2 ν) :
    HasDerivAt (bilevelReducedObj ν hγ μParam hμ f uc)
      ⟪f - lowerLevelSol ν hγ hμ hlam f, adjointSol ν hγ hμ hlam f uc⟫_ℝ lam := by
  obtain ⟨u', hu'eq, hu'⟩ := lowerLevelSol_hasDerivAt ν hγ hμ hlam f
  let uExt : ℝ → Lp ℝ 2 ν := fun l ↦ if hl : 0 < l then lowerLevelSol ν hγ hμ hl f else 0
  have hu_at : uExt lam = lowerLevelSol ν hγ hμ hlam f := dite_eq_left hlam
  have hdiff_sub : HasDerivAt (fun l ↦ uExt l - uc) u' lam := hu'.sub_const uc
  have hnorm_sq : HasDerivAt (fun l ↦ ‖uExt l - uc‖ ^ 2)
      ((2 : ℝ) * ⟪uExt lam - uc, u'⟫_ℝ) lam := by
    simpa [real_inner_comm] using hdiff_sub.norm_sq
  have hcomp : HasDerivAt (fun l ↦ (1 / 2 : ℝ) * ‖uExt l - uc‖ ^ 2)
      ⟪uExt lam - uc, u'⟫_ℝ lam := by
    simpa using hnorm_sq.const_mul (1 / 2 : ℝ)
  have hderiv_eq : ⟪uExt lam - uc, u'⟫_ℝ =
      ⟪f - lowerLevelSol ν hγ hμ hlam f, adjointSol ν hγ hμ hlam f uc⟫_ℝ := by
    rw [hu_at, ← adjointSol_eq ν hγ hμ hlam f uc]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_nonlocalSystemOp ν hγ μParam lam)
    have hsw : ⟪nonlocalSystemOp ν hγ μParam lam (adjointSol ν hγ hμ hlam f uc), u'⟫_ℝ =
        ⟪adjointSol ν hγ hμ hlam f uc, nonlocalSystemOp ν hγ μParam lam u'⟫_ℝ :=
      hsym (adjointSol ν hγ hμ hlam f uc) u'
    rw [hsw, hu'eq, real_inner_comm]
  have hcongr :
      bilevelReducedObj ν hγ μParam hμ f uc =ᶠ[𝓝 lam]
        fun l ↦ (1 / 2 : ℝ) * ‖uExt l - uc‖ ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hlam] with l (hl : 0 < l)
    change (if hl' : 0 < l then (1 / 2 : ℝ) * ‖uc - lowerLevelSol ν hγ hμ hl' f‖ ^ 2
        else 0) =
      (1 / 2 : ℝ) * ‖(if hl' : 0 < l then lowerLevelSol ν hγ hμ hl' f else 0) - uc‖ ^ 2
    rw [dite_eq_left hl, dite_eq_left hl, norm_sub_rev]
  exact (hderiv_eq ▸ hcomp).congr_of_eventuallyEq hcongr

/-- Continuity of `bilevelReducedObj` on $(0, \infty)$, and hence on
$[\Lambda_{\min}, \Lambda_{\max}]$ when $0 < \Lambda_{\min}$. -/
theorem bilevelReducedObj_continuousOn {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam Λmin Λmax : ℝ} (hμ : 0 ≤ μParam) (hΛmin : 0 < Λmin) (f uc : Lp ℝ 2 ν) :
    ContinuousOn (bilevelReducedObj ν hγ μParam hμ f uc) (Set.Icc Λmin Λmax) := by
  intro lam hlam
  have hpos : 0 < lam := lt_of_lt_of_le hΛmin hlam.1
  exact (bilevelReducedObj_hasDerivAt ν hγ hμ hpos f uc).continuousAt.continuousWithinAt

private lemma lowerLevelSol_le_denoisingEnergy {γ : Ω → Ω → ℝ}
    (hγ : IsBoundedNonlocalKernel ν γ) {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam)
    (f v : Lp ℝ 2 ν) :
    denoisingEnergy ν γ μParam lam f (lowerLevelSol ν hγ hμ hlam f) ≤
      denoisingEnergy ν γ μParam lam f v := by
  by_cases hv : v = lowerLevelSol ν hγ hμ hlam f
  · subst hv; exact le_rfl
  · exact (lowerLevelSol_unique_minimizer ν hγ hμ hlam f v hv).le

private lemma projInterval_eq_of_isMinOn_hasDerivAt {φ : ℝ → ℝ} {Λmin Λmax lam d g : ℝ}
    (hΛ : Λmin ≤ Λmax) (hlam_mem : lam ∈ Set.Icc Λmin Λmax)
    (hmin : ∀ y ∈ Set.Icc Λmin Λmax, φ lam ≤ φ y) (hderiv : HasDerivAt φ d lam)
    (hg : g = -d) :
    ∀ c > 0, projInterval Λmin Λmax (lam + c * g) = lam := by
  rw [projInterval_eq_self_iff hΛ hlam_mem]
  intro l hl_mem
  have hderiv' : HasDerivAt φ d (lam + 0 * (l - lam)) := by simpa using hderiv
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (lam + t * (l - lam))) (d * (l - lam)) 0 := by
    simpa only [one_mul, Function.comp_def, id_eq] using
      hderiv'.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const (l - lam)).const_add lam)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ (φ (lam + t * (l - lam)) - φ (lam + 0 * (l - lam))) * (t - 0)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem_t : lam + t * (l - lam) ∈ Set.Icc Λmin Λmax :=
      ⟨by nlinarith [hlam_mem.1, hl_mem.1, ht.1, ht.2],
        by nlinarith [hlam_mem.2, hl_mem.2, ht.1, ht.2]⟩
    simp only [zero_mul, add_zero, sub_zero]
    exact mul_nonneg (sub_nonneg.2 (hmin _ hmem_t)) (inv_nonneg.2 ht.1.le)
  have htend : Tendsto
      (fun t ↦ (φ (lam + t * (l - lam)) - φ (lam + 0 * (l - lam))) * (t - 0)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (d * (l - lam))) :=
    ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1
      (hcomp.hasDerivWithinAt (s := Set.Ioi 0))).congr fun t ↦ by
        simp only [slope_def_field, div_eq_mul_inv, mul_comm]
  have hsign : 0 ≤ d * (l - lam) := ge_of_tendsto htend hpos
  rw [hg, neg_mul]
  linarith

/-- For $0 < \Lambda_{\min} \le \Lambda_{\max}$, $\mu \ge 0$, symmetric bounded kernel $\gamma$,
and $f, u_c \in L^2(\nu)$, the continuous bilevel problem admits an optimal solution
$(\lambda^*, u^*) \in [\Lambda_{\min}, \Lambda_{\max}] \times L^2(\nu)$ minimizing
$J(u; \lambda) = \frac{1}{2} \|u_c - u\|^2$ subject to $u = \arg\min_v \mathcal{E}(v; \lambda)$
and satisfying the first-order projected-gradient optimality system with adjoint $p^*$. -/
theorem exists_bilevel_optimal_solution {γ : Ω → Ω → ℝ} (hγ : IsBoundedNonlocalKernel ν γ)
    {μParam Λmin Λmax : ℝ} (hμ : 0 ≤ μParam) (hΛmin : 0 < Λmin) (hΛ : Λmin ≤ Λmax)
    (f uc : Lp ℝ 2 ν) :
    ∃ (lam : ℝ) (hlam_pos : 0 < lam) (u p : Lp ℝ 2 ν),
      lam ∈ Set.Icc Λmin Λmax ∧
      u = lowerLevelSol ν hγ hμ hlam_pos f ∧
      (∀ v : Lp ℝ 2 ν, denoisingEnergy ν γ μParam lam f u ≤ denoisingEnergy ν γ μParam lam f v) ∧
      (∀ (l : ℝ) (hl : 0 < l), l ∈ Set.Icc Λmin Λmax →
        (1 / 2 : ℝ) * ‖uc - u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖uc - lowerLevelSol ν hγ hμ hl f‖ ^ 2) ∧
      nonlocalSystemOp ν hγ μParam lam u = lam • f ∧
      nonlocalSystemOp ν hγ μParam lam p = u - uc ∧
      (∀ c > 0, projInterval Λmin Λmax (lam + c * ⟪u - f, p⟫_ℝ) = lam) := by
  have hne : (Set.Icc Λmin Λmax).Nonempty := ⟨Λmin, Set.left_mem_Icc.2 hΛ⟩
  obtain ⟨lam, hlam_mem, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (bilevelReducedObj_continuousOn ν hγ hμ hΛmin f uc)
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛmin hlam_mem.1
  refine ⟨lam, hlam_pos, lowerLevelSol ν hγ hμ hlam_pos f,
    adjointSol ν hγ hμ hlam_pos f uc, hlam_mem, rfl,
    lowerLevelSol_le_denoisingEnergy ν hγ hμ hlam_pos f, ?_, ?_, ?_, ?_⟩
  · intro l hl hlm
    have hle := hmin hlm
    simpa [bilevelReducedObj, dite_eq_left hlam_pos, dite_eq_left hl] using hle
  · simpa [nonlocalSystemOp_apply] using lowerLevelSol_eq ν hγ hμ hlam_pos f
  · exact adjointSol_eq ν hγ hμ hlam_pos f uc
  · exact projInterval_eq_of_isMinOn_hasDerivAt hΛ hlam_mem hmin
      (bilevelReducedObj_hasDerivAt ν hγ hμ hlam_pos f uc)
      (by rw [← inner_neg_left, neg_sub])

/-- Biparametric reduced objective $J(u(\lambda, \theta); \lambda, \theta) =
\frac{1}{2} \|u_c - u(\lambda, \theta)\|_{L^2(\nu)}^2$ on `(lam, theta)`. -/
@[expose] def bilevelKernelObj {Θ : Type*} (γ : Θ → Ω → Ω → ℝ)
    (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ)) (μParam : ℝ) (hμ : 0 ≤ μParam)
    (f uc : Lp ℝ 2 ν) (lam : ℝ) (θ : Θ) : ℝ :=
  if hl : 0 < lam then (1 / 2 : ℝ) * ‖uc - lowerLevelSol ν (hγ θ) hμ hl f‖ ^ 2 else 0

/-- Continuity of $(\lambda, \theta) \mapsto u(\lambda, \theta)$ when $\theta \mapsto \gamma_\theta$
is essentially bounded and continuous in $L^\infty(\nu \times \nu)$. -/
theorem lowerLevelSol_continuousOn_prod {Θ : Type*} [TopologicalSpace Θ]
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    (hγ_cont : ∀ θ₀, Tendsto
      (fun θ ↦ eLpNorm (Function.uncurry fun x y ↦ γ θ x y - γ θ₀ x y) ∞ (ν.prod ν))
      (𝓝 θ₀) (𝓝 0))
    {μParam Λmin Λmax : ℝ} (hμ : 0 ≤ μParam) (hΛmin : 0 < Λmin) (f : Lp ℝ 2 ν) :
    ContinuousOn (fun p : ℝ × Θ ↦
        if hl : 0 < p.1 then lowerLevelSol ν (hγ p.2) hμ hl f else 0)
      (Set.Icc Λmin Λmax ×ˢ Set.univ) := by
  intro ⟨lam₀, θ₀⟩ hmem
  have hlam₀ : 0 < lam₀ := lt_of_lt_of_le hΛmin hmem.1.1
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hu₀_eq := lowerLevelSol_eq ν (hγ θ₀) hμ hlam₀ f
  set u₀ := lowerLevelSol ν (hγ θ₀) hμ hlam₀ f
  let errNorm : Θ → ℝ := fun θ ↦
    (eLpNorm (Function.uncurry fun x y ↦ γ θ x y - γ θ₀ x y) ∞ (ν.prod ν)).toReal
  have h_ae : ∀ θ : Θ, ∀ᵐ x ∂ν,
      |(nonlocalLaplacianCLM ν (hγ θ) u₀ : Ω → ℝ) x -
        (nonlocalLaplacianCLM ν (hγ θ₀) u₀ : Ω → ℝ) x| ≤
        errNorm θ * (∫ y, |u₀ y| ∂ν + (ν Set.univ).toReal * |u₀ x|) := by
    intro θ
    have h1 := coeFn_nonlocalLaplacianCLM ν (hγ θ) u₀
    have h2 := coeFn_nonlocalLaplacianCLM ν (hγ θ₀) u₀
    let dγ : Ω → Ω → ℝ := fun x y ↦ γ θ x y - γ θ₀ x y
    let δ : ℝ := errNorm θ
    have hd_mem : MemLp (Function.uncurry dγ) ∞ (ν.prod ν) :=
      (hγ θ).memLp_top.sub (hγ θ₀).memLp_top
    have hae_prod : ∀ᵐ z : Ω × Ω ∂(ν.prod ν),
        ‖dγ z.1 z.2‖ₑ ≤ eLpNorm (Function.uncurry dγ) ∞ (ν.prod ν) := by
      rw [eLpNorm_exponent_top hd_mem.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    have hae_bound : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, |γ θ x y - γ θ₀ x y| ≤ δ := by
      filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with x hx
      filter_upwards [hx] with y hy
      simpa [dγ, δ, errNorm, Real.norm_eq_abs] using ENNReal.toReal_mono hd_mem.eLpNorm_lt_top.ne hy
    have hu₀_int : Integrable (fun y ↦ |u₀ y|) ν :=
      ((Lp.memLp u₀).integrable one_le_two).abs
    have hdiff : MemLp (fun p : Ω × Ω ↦ u₀ p.2 - u₀ p.1) 2 (ν.prod ν) :=
      ((Lp.memLp u₀).comp_snd ν).sub ((Lp.memLp u₀).comp_fst ν)
    have hae_int1 : ∀ᵐ x ∂ν, Integrable (fun y ↦ (u₀ y - u₀ x) * γ θ x y) ν := by
      have hprod : Integrable (fun p : Ω × Ω ↦ (u₀ p.2 - u₀ p.1) * γ θ p.1 p.2) (ν.prod ν) :=
        memLp_one_iff_integrable.1 ((((hγ θ).memLp_top.mul hdiff).mono_exponent one_le_two).ae_eq
          (.of_forall fun p ↦ by
            change γ θ p.1 p.2 * (u₀ p.2 - u₀ p.1) = (u₀ p.2 - u₀ p.1) * γ θ p.1 p.2
            ring))
      exact hprod.prod_right_ae
    have hae_int2 : ∀ᵐ x ∂ν, Integrable (fun y ↦ (u₀ y - u₀ x) * γ θ₀ x y) ν := by
      have hprod : Integrable (fun p : Ω × Ω ↦ (u₀ p.2 - u₀ p.1) * γ θ₀ p.1 p.2) (ν.prod ν) :=
        memLp_one_iff_integrable.1 ((((hγ θ₀).memLp_top.mul hdiff).mono_exponent one_le_two).ae_eq
          (.of_forall fun p ↦ by
            change γ θ₀ p.1 p.2 * (u₀ p.2 - u₀ p.1) = (u₀ p.2 - u₀ p.1) * γ θ₀ p.1 p.2
            ring))
      exact hprod.prod_right_ae
    filter_upwards [h1, h2, hae_int1, hae_int2, hae_bound] with x hx1 hx2 hint1 hint2 hx_bound
    rw [hx1, hx2, nonlocalLaplacianPt_def, nonlocalLaplacianPt_def, ← integral_sub hint1 hint2]
    have hsub_eq : (fun y ↦ (u₀ y - u₀ x) * γ θ x y - (u₀ y - u₀ x) * γ θ₀ x y) =
        fun y ↦ (u₀ y - u₀ x) * (γ θ x y - γ θ₀ x y) := by
      ext y; ring
    rw [hsub_eq]
    have hint_abs : Integrable (fun y ↦ δ * (|u₀ y| + |u₀ x|)) ν :=
      (hu₀_int.add (integrable_const |u₀ x|)).const_mul δ
    have hmono : ‖∫ y, (u₀ y - u₀ x) * (γ θ x y - γ θ₀ x y) ∂ν‖ ≤
        ∫ y, δ * (|u₀ y| + |u₀ x|) ∂ν := by
      calc ‖∫ y, (u₀ y - u₀ x) * (γ θ x y - γ θ₀ x y) ∂ν‖
            ≤ ∫ y, ‖(u₀ y - u₀ x) * (γ θ x y - γ θ₀ x y)‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ y, δ * (|u₀ y| + |u₀ x|) ∂ν := by
            refine integral_mono_ae ((hint1.sub hint2).congr (.of_forall fun y ↦ by
              change (u₀ y - u₀ x) * γ θ x y - (u₀ y - u₀ x) * γ θ₀ x y =
                (u₀ y - u₀ x) * (γ θ x y - γ θ₀ x y)
              ring)).norm hint_abs (hx_bound.mono fun y hy ↦ ?_)
            dsimp only
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            calc |u₀ y - u₀ x| * |γ θ x y - γ θ₀ x y|
                  ≤ (|u₀ y| + |u₀ x|) * δ :=
                    mul_le_mul (abs_sub _ _) hy (abs_nonneg _)
                      (add_nonneg (abs_nonneg _) (abs_nonneg _))
              _ = δ * (|u₀ y| + |u₀ x|) := mul_comm _ _
    rw [Real.norm_eq_abs] at hmono
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_add hu₀_int (integrable_const |u₀ x|), integral_const,
      smul_eq_mul, measureReal_def]
  have hL_lim : Tendsto
      (fun θ ↦ ‖nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀‖)
      (𝓝 θ₀) (𝓝 0) := by
    let cInt : ℝ := ∫ y, |u₀ y| ∂ν
    have hu₀_l2 : MemLp (fun x ↦ cInt + (ν Set.univ).toReal * |u₀ x|) 2 ν :=
      (memLp_const cInt).add ((Lp.memLp u₀).norm.const_mul (ν Set.univ).toReal)
    let C₀ : ℝ := ‖hu₀_l2.toLp (fun x ↦ cInt + (ν Set.univ).toReal * |u₀ x|)‖
    have hnorm_le : ∀ θ : Θ,
        ‖nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀‖ ≤
          errNorm θ * C₀ := by
      intro θ
      have hδ_nn : 0 ≤ errNorm θ := ENNReal.toReal_nonneg
      have hle_lp :
          ‖nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀‖ ≤
            ‖errNorm θ • hu₀_l2.toLp (fun x ↦ cInt + (ν Set.univ).toReal * |u₀ x|)‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        have h1 := Lp.coeFn_sub (nonlocalLaplacianCLM ν (hγ θ) u₀)
          (nonlocalLaplacianCLM ν (hγ θ₀) u₀)
        have h2 := Lp.coeFn_smul (errNorm θ)
          (hu₀_l2.toLp (fun x ↦ cInt + (ν Set.univ).toReal * |u₀ x|))
        have h3 := MemLp.coeFn_toLp hu₀_l2
        filter_upwards [h_ae θ, h1, h2, h3] with x hxa hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3]
        change ‖(nonlocalLaplacianCLM ν (hγ θ) u₀ : Ω → ℝ) x -
            (nonlocalLaplacianCLM ν (hγ θ₀) u₀ : Ω → ℝ) x‖ ≤
          ‖errNorm θ * (cInt + (ν Set.univ).toReal * |u₀ x|)‖
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hδ_nn
          (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
            (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))))]
        exact hxa
      rw [norm_smul, Real.norm_of_nonneg hδ_nn] at hle_lp
      exact hle_lp
    have hδ_lim : Tendsto errNorm (𝓝 θ₀) (𝓝 0) := by
      simpa [errNorm, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hγ_cont θ₀)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le (by simpa using hδ_lim.mul_const C₀)
  let ρ : ℝ := (lam₀ / 2) * ε
  have hρ_pos : 0 < ρ := by positivity
  have hL_ev : ∀ᶠ θ in 𝓝 θ₀,
      μParam * ‖nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀‖ < ρ / 2 := by
    have hmul : Tendsto (fun θ ↦ μParam *
        ‖nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀‖) (𝓝 θ₀) (𝓝 0) := by
      simpa using hL_lim.const_mul μParam
    exact hmul.eventually (gt_mem_nhds (half_pos hρ_pos))
  have hlam_ev : ∀ᶠ lam in 𝓝 lam₀,
      lam₀ / 2 < lam ∧ |lam - lam₀| * ‖f - u₀‖ < ρ / 2 := by
    have h1 : ∀ᶠ lam in 𝓝 lam₀, lam₀ / 2 < lam := isOpen_Ioi.mem_nhds (half_lt_self hlam₀)
    have h2 : Tendsto (fun lam ↦ |lam - lam₀| * ‖f - u₀‖) (𝓝 lam₀) (𝓝 0) := by
      have hc : Continuous (fun lam : ℝ ↦ |lam - lam₀| * ‖f - u₀‖) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).mul continuous_const
      simpa using (hc.continuousAt (x := lam₀)).tendsto
    exact h1.and (h2.eventually (gt_mem_nhds (half_pos hρ_pos)))
  filter_upwards [(hlam_ev.prod_nhds hL_ev).filter_mono nhdsWithin_le_nhds] with ⟨lam, θ⟩
    ⟨⟨hlam_lo, hlam_err⟩, hL_err⟩
  have hlam_pos : 0 < lam := lt_trans (half_pos hlam₀) hlam_lo
  rw [dite_eq_left hlam_pos, dite_eq_left hlam₀]
  have hres : nonlocalSystemOp ν (hγ θ) μParam lam
      (lowerLevelSol ν (hγ θ) hμ hlam_pos f - u₀) =
      (lam - lam₀) • (f - u₀) +
        μParam • (nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀) := by
    have hu_eq := lowerLevelSol_eq ν (hγ θ) hμ hlam_pos f
    rw [map_sub, nonlocalSystemOp_apply]
    have hA_eq :
        (-μParam) • nonlocalLaplacianCLM ν (hγ θ) (lowerLevelSol ν (hγ θ) hμ hlam_pos f) +
          lam • lowerLevelSol ν (hγ θ) hμ hlam_pos f = lam • f := by
      rw [← nonlocalSystemOp_apply]
      exact hu_eq
    rw [hA_eq, nonlocalSystemOp_apply]
    have h0 : (-μParam) • nonlocalLaplacianCLM ν (hγ θ₀) u₀ + lam₀ • u₀ = lam₀ • f := by
      rw [← nonlocalSystemOp_apply]
      exact hu₀_eq
    have hshift :
        ((-μParam) • nonlocalLaplacianCLM ν (hγ θ) u₀ + lam • u₀) =
          ((-μParam) • nonlocalLaplacianCLM ν (hγ θ₀) u₀ + lam₀ • u₀) +
            (lam - lam₀) • u₀ -
            μParam • (nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀) := by
      simp only [sub_smul, smul_sub, neg_smul]
      abel
    rw [hshift, h0]
    simp only [smul_sub, sub_smul]
    abel
  have hcoerc := mul_norm_le_norm_nonlocalSystemOp ν (hγ θ) hμ (lam := lam)
    (lowerLevelSol ν (hγ θ) hμ hlam_pos f - u₀)
  rw [hres] at hcoerc
  have hbound : lam * ‖lowerLevelSol ν (hγ θ) hμ hlam_pos f - u₀‖ < ρ := by
    calc lam * ‖lowerLevelSol ν (hγ θ) hμ hlam_pos f - u₀‖
          ≤ ‖(lam - lam₀) • (f - u₀) +
              μParam • (nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀)‖ :=
            hcoerc
      _ ≤ ‖(lam - lam₀) • (f - u₀)‖ +
            ‖μParam • (nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀)‖ :=
            norm_add_le _ _
      _ = |lam - lam₀| * ‖f - u₀‖ +
            μParam * ‖nonlocalLaplacianCLM ν (hγ θ) u₀ - nonlocalLaplacianCLM ν (hγ θ₀) u₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hμ]
      _ < ρ / 2 + ρ / 2 := add_lt_add hlam_err hL_err
      _ = ρ := add_halves ρ
  rw [dist_eq_norm]
  calc ‖lowerLevelSol ν (hγ θ) hμ hlam_pos f - u₀‖
        < ρ / lam := (lt_div_iff₀ hlam_pos).2 (by simpa [mul_comm] using hbound)
    _ ≤ ρ / (lam₀ / 2) := div_le_div_of_nonneg_left hρ_pos.le (half_pos hlam₀) hlam_lo.le
    _ = ε := by simp only [ρ]; field_simp [(half_pos hlam₀).ne']

/-- If $\Theta$ is compact and nonempty, and $\theta \mapsto \gamma_\theta$ is continuous in
$L^\infty(\nu \times \nu)$, then the biparametric bilevel optimization problem over
$(\lambda, \theta) \in [\Lambda_{\min}, \Lambda_{\max}] \times \Theta$ admits an optimal solution
$(\lambda^*, \theta^*, u^*)$ with adjoint state $p^*$ satisfying the $\lambda$-projected-gradient
optimality condition. -/
theorem exists_biparametric_optimal_solution {Θ : Type*} [TopologicalSpace Θ]
    {ΘSet : Set Θ} (hΘ_compact : IsCompact ΘSet) (hΘ_ne : ΘSet.Nonempty)
    {γ : Θ → Ω → Ω → ℝ} (hγ : ∀ θ, IsBoundedNonlocalKernel ν (γ θ))
    (hγ_cont : ∀ θ₀, Tendsto
      (fun θ ↦ eLpNorm (Function.uncurry fun x y ↦ γ θ x y - γ θ₀ x y) ∞ (ν.prod ν))
      (𝓝 θ₀) (𝓝 0))
    {μParam Λmin Λmax : ℝ} (hμ : 0 ≤ μParam) (hΛmin : 0 < Λmin) (hΛ : Λmin ≤ Λmax)
    (f uc : Lp ℝ 2 ν) :
    ∃ (lam : ℝ) (hlam_pos : 0 < lam) (θ : Θ) (u p : Lp ℝ 2 ν),
      lam ∈ Set.Icc Λmin Λmax ∧ θ ∈ ΘSet ∧
      u = lowerLevelSol ν (hγ θ) hμ hlam_pos f ∧
      (∀ v : Lp ℝ 2 ν, denoisingEnergy ν (γ θ) μParam lam f u ≤
        denoisingEnergy ν (γ θ) μParam lam f v) ∧
      (∀ (l : ℝ) (hl : 0 < l) (ϑ : Θ), l ∈ Set.Icc Λmin Λmax → ϑ ∈ ΘSet →
        (1 / 2 : ℝ) * ‖uc - u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖uc - lowerLevelSol ν (hγ ϑ) hμ hl f‖ ^ 2) ∧
      nonlocalSystemOp ν (hγ θ) μParam lam u = lam • f ∧
      nonlocalSystemOp ν (hγ θ) μParam lam p = u - uc ∧
      (∀ c > 0, projInterval Λmin Λmax (lam + c * ⟪u - f, p⟫_ℝ) = lam) := by
  let obj : ℝ × Θ → ℝ := fun q ↦ bilevelKernelObj ν γ hγ μParam hμ f uc q.1 q.2
  have hcont : ContinuousOn obj (Set.Icc Λmin Λmax ×ˢ ΘSet) := by
    have hu_cont := (lowerLevelSol_continuousOn_prod ν hγ hγ_cont hμ hΛmin f
      (Λmax := Λmax)).mono (Set.prod_mono_right (Set.subset_univ ΘSet))
    have hnorm : ContinuousOn
        (fun q : ℝ × Θ ↦ (1 / 2 : ℝ) * ‖uc -
          (if hl : 0 < q.1 then lowerLevelSol ν (hγ q.2) hμ hl f else 0)‖ ^ 2)
        (Set.Icc Λmin Λmax ×ˢ ΘSet) :=
      continuousOn_const.mul (((continuousOn_const.sub hu_cont).norm).pow 2)
    refine hnorm.congr fun q hq ↦ ?_
    have hpos : 0 < q.1 := lt_of_lt_of_le hΛmin hq.1.1
    simp only [obj, bilevelKernelObj, dite_eq_left hpos]
  obtain ⟨⟨lam, θ⟩, hmem, hmin⟩ := (isCompact_Icc.prod hΘ_compact).exists_isMinOn
    (Set.Nonempty.prod ⟨Λmin, Set.left_mem_Icc.2 hΛ⟩ hΘ_ne) hcont
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛmin hmem.1.1
  refine ⟨lam, hlam_pos, θ, lowerLevelSol ν (hγ θ) hμ hlam_pos f,
    adjointSol ν (hγ θ) hμ hlam_pos f uc, hmem.1, hmem.2, rfl,
    lowerLevelSol_le_denoisingEnergy ν (hγ θ) hμ hlam_pos f, ?_, ?_, ?_, ?_⟩
  · intro l hl ϑ hl_mem hϑ_mem
    have hle := hmin (Set.mk_mem_prod hl_mem hϑ_mem)
    simpa [obj, bilevelKernelObj, dite_eq_left hlam_pos, dite_eq_left hl] using hle
  · simpa [nonlocalSystemOp_apply] using lowerLevelSol_eq ν (hγ θ) hμ hlam_pos f
  · exact adjointSol_eq ν (hγ θ) hμ hlam_pos f uc
  · exact projInterval_eq_of_isMinOn_hasDerivAt hΛ hmem.1
      (fun l hl ↦ hmin (Set.mk_mem_prod hl hmem.2))
      (bilevelReducedObj_hasDerivAt ν (hγ θ) hμ hlam_pos f uc)
      (by rw [← inner_neg_left, neg_sub])

end BilevelOptimality

/-! ### 2. NFFT Trigonometric Polynomial & Discrete Gauss Transform (§3) -/

section NfftAndDgt

/-- Symmetric NFFT frequency box $I_{\mathbf{M}} = \prod_{s=1}^d \{-m_s/2, \dots, m_s/2 - 1\}$. -/
def nfftIndexBox {d : ℕ} (M : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun s ↦ Finset.Ico (-(M s / 2 : ℤ)) (M s / 2 : ℤ)

/-- Cardinality of `nfftIndexBox M` when every `M s` is even: $|I_{\mathbf{M}}| = \prod_s m_s$. -/
theorem nfftIndexBox_card {d : ℕ} (M : Fin d → ℕ) (hMeven : ∀ s, Even (M s)) :
    (nfftIndexBox M).card = ∏ s : Fin d, M s := by
  rw [nfftIndexBox, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  obtain ⟨r, hr⟩ := hMeven s
  have hM : (M s : ℤ) = 2 * (r : ℤ) := by omega
  rw [Int.card_Ico, show (M s / 2 : ℤ) - -(M s / 2 : ℤ) = 2 * (M s / 2 : ℤ) by ring]
  omega

/-- Exponential dimension bound `min_s M_s ^ d ≤ |I_M|` for even dimensions `M`. -/
theorem nfftIndexBox_min_pow_le_card {d : ℕ} (M : Fin d → ℕ) (hMeven : ∀ s, Even (M s))
    (mMin : ℕ) (hm : ∀ s, mMin ≤ M s) :
    mMin ^ d ≤ (nfftIndexBox M).card := by
  rw [nfftIndexBox_card M hMeven]
  calc mMin ^ d = ∏ _s : Fin d, mMin := by simp
    _ ≤ ∏ s : Fin d, M s := Finset.prod_le_prod fun s _ ↦ hm s

/-- Forward NFFT trigonometric polynomial evaluation:
$f(\mathbf{x}_j) = \sum_{\mathbf{k} \in I_{\mathbf{M}}} \hat{f}_{\mathbf{k}}
e^{-2\pi i \langle \mathbf{k}, \mathbf{x}_j \rangle}$. -/
def nfftEval {d : ℕ} (M : Fin d → ℕ) (fHat : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ k ∈ nfftIndexBox M, fHat k * Complex.exp (-2 * Real.pi * Complex.I *
    ∑ s : Fin d, (k s : ℂ) * (x s : ℂ))

/-- Adjoint NFFT evaluation:
$g_{\mathbf{k}} = \sum_j c_j e^{+2\pi i \langle \mathbf{k}, \mathbf{x}_j \rangle}$. -/
def nfftAdjointEval {d N : ℕ} (c : Fin N → ℂ) (nodes : Fin N → Fin d → ℝ)
    (k : Fin d → ℤ) : ℂ :=
  ∑ j : Fin N, c j * Complex.exp (2 * Real.pi * Complex.I *
    ∑ s : Fin d, (k s : ℂ) * (nodes j s : ℂ))

/-- Torus periodicity: `nfftEval M fHat` is $\mathbb{Z}^d$-periodic on $\mathbb{R}^d$. -/
theorem nfftEval_periodic_int {d : ℕ} (M : Fin d → ℕ) (fHat : (Fin d → ℤ) → ℂ)
    (x : Fin d → ℝ) (z : Fin d → ℤ) :
    nfftEval M fHat (fun s ↦ x s + (z s : ℝ)) = nfftEval M fHat x := by
  simp only [nfftEval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hexp_eq :
      -2 * Real.pi * Complex.I * ∑ s : Fin d, (k s : ℂ) * ((x s + (z s : ℝ) : ℝ) : ℂ) =
        (-2 * Real.pi * Complex.I * ∑ s : Fin d, (k s : ℂ) * (x s : ℂ)) +
          ((-(∑ s : Fin d, k s * z s : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Finset.sum_add_distrib,
      Int.cast_sum, Int.cast_mul, Int.cast_neg]
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact discrete Hilbert-space adjointness between forward NFFT and adjoint NFFT:
$\sum_j \overline{c_j} f(\mathbf{x}_j) = \sum_{\mathbf{k} \in I_{\mathbf{M}}}
\overline{g_{\mathbf{k}}} \hat{f}_{\mathbf{k}}$. -/
theorem nfftEval_adjoint_inner {d N : ℕ} (M : Fin d → ℕ) (fHat : (Fin d → ℤ) → ℂ)
    (c : Fin N → ℂ) (nodes : Fin N → Fin d → ℝ) :
    ∑ j : Fin N, star (c j) * nfftEval M fHat (nodes j) =
      ∑ k ∈ nfftIndexBox M, star (nfftAdjointEval c nodes k) * fHat k := by
  simp only [nfftEval, nfftAdjointEval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul']
  have hstar :
      star (Complex.exp (∑ s : Fin d, 2 * Real.pi * Complex.I *
          ((k s : ℂ) * (nodes j s : ℂ)))) =
        Complex.exp (∑ s : Fin d, -2 * Real.pi * Complex.I *
          ((k s : ℂ) * (nodes j s : ℂ))) := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hstar]
  ring

/-- NFFT-FGT Fourier-multiplier composition identity (`ex_article.tex:453`): applying an adjoint
NFFT to `alpha` at source nodes `y`, multiplying Fourier coefficients pointwise by `b`, and
applying a forward NFFT at target `x` evaluates `∑ j, alpha j * nfftEval M b (x - y j)`. -/
theorem nfftEval_mul_nfftAdjointEval {d Ny : ℕ} (M : Fin d → ℕ)
    (b : (Fin d → ℤ) → ℂ) (alpha : Fin Ny → ℂ)
    (y : Fin Ny → Fin d → ℝ) (x : Fin d → ℝ) :
    nfftEval M (fun k ↦ b k * nfftAdjointEval alpha y k) x =
      ∑ j : Fin Ny, alpha j * nfftEval M b (x - y j) := by
  unfold nfftEval nfftAdjointEval
  have hL :
      (∑ k ∈ nfftIndexBox M,
        (b k * ∑ j : Fin Ny, alpha j *
          Complex.exp (2 * Real.pi * Complex.I * ∑ s : Fin d, (k s : ℂ) * (y j s : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ s : Fin d, (k s : ℂ) * (x s : ℂ))) =
      ∑ k ∈ nfftIndexBox M, ∑ j : Fin Ny,
        b k * (alpha j * Complex.exp (2 * Real.pi * Complex.I *
          ∑ s : Fin d, (k s : ℂ) * (y j s : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ s : Fin d, (k s : ℂ) * (x s : ℂ)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * ∑ s : Fin d, (k s : ℂ) * (y j s : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ s : Fin d, (k s : ℂ) * (x s : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ s : Fin d, (k s : ℂ) * ((x - y j) s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [Pi.sub_apply, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  calc
    b k * (alpha j * Complex.exp (2 * Real.pi * Complex.I *
        ∑ s : Fin d, (k s : ℂ) * (y j s : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ s : Fin d, (k s : ℂ) * (x s : ℂ))
      = alpha j * (b k * (Complex.exp (2 * Real.pi * Complex.I *
          ∑ s : Fin d, (k s : ℂ) * (y j s : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ s : Fin d, (k s : ℂ) * (x s : ℂ)))) := by
        ring
    _ = alpha j * (b k * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ s : Fin d, (k s : ℂ) * ((x - y j) s : ℂ))) := by
        rw [hexp]

/-- Discrete Gauss Transform:
$g(\mathbf{x}) = \sum_{j=0}^{N_y-1} \alpha_j e^{-\hat{\sigma} \|\mathbf{x} - \mathbf{y}_j\|_2^2}$.
-/
def discreteGaussTransform {d Ny : ℕ} (sigmaHat : ℂ) (alpha : Fin Ny → ℂ)
    (y : Fin Ny → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ j : Fin Ny, alpha j * Complex.exp (-sigmaHat * (‖x - y j‖ ^ 2 : ℝ))

/-- Definitional unfolding lemma for `discreteGaussTransform`. -/
lemma discreteGaussTransform_def {d Ny : ℕ} (sigmaHat : ℂ) (alpha : Fin Ny → ℂ)
    (y : Fin Ny → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    discreteGaussTransform sigmaHat alpha y x =
      ∑ j : Fin Ny, alpha j * Complex.exp (-sigmaHat * (‖x - y j‖ ^ 2 : ℝ)) :=
  by rfl

/-- Exact representation of the discrete unnormalized extended Gaussian ANOVA matrix-vector product
$(\Gamma \mathbf{u})_i$ as an average of $L$ real-valued Discrete Gauss Transforms. -/
theorem discreteExtendedAnova_mulVec_eq {n L : ℕ} {dWin : Fin L → ℕ} (σ : ℝ)
    (W : ∀ ℓ : Fin L, Fin n → EuclideanSpace ℝ (Fin (dWin ℓ)))
    (u : Fin n → ℝ) (i : Fin n) :
    let Γ : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun r s ↦ (L : ℝ)⁻¹ * ∑ ℓ : Fin L,
        Real.exp (-σ⁻¹ ^ 2 * ‖W ℓ r - W ℓ s‖ ^ 2)
    ((Γ.mulVec u) i : ℂ) =
      (L : ℂ)⁻¹ * ∑ ℓ : Fin L,
        discreteGaussTransform (σ⁻¹ ^ 2 : ℝ) (fun j ↦ (u j : ℂ)) (W ℓ) (W ℓ i) := by
  dsimp only
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, discreteGaussTransform, Finset.mul_sum, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hexp :
      (Real.exp (-σ⁻¹ ^ 2 * ‖W ℓ i - W ℓ j‖ ^ 2) : ℂ) =
        Complex.exp (-((σ⁻¹ ^ 2 : ℝ) : ℂ) * (‖W ℓ i - W ℓ j‖ ^ 2 : ℝ)) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

end NfftAndDgt

/-! ### 3. Discretized Multi-Sample Bilevel Parameter Learning (§5.5) & Intended Witness -/

section DiscreteBilevel

/-- Discretized lower-level energy for sample $t$:
$E_t(\mathbf{v}; \lambda) = \frac{\mu}{2} \langle \mathbf{v}, L_t \mathbf{v} \rangle +
\frac{\lambda}{2} \|\mathbf{v} - \mathbf{f}_t\|_2^2$. -/
def discreteLowerEnergy {n : ℕ} (Lmat : Matrix (Fin n) (Fin n) ℝ) (μParam lam : ℝ)
    (f v : Fin n → ℝ) : ℝ :=
  (μParam / 2) * (v ⬝ᵥ (Lmat.mulVec v)) + (lam / 2) * ‖WithLp.toLp 2 (v - f)‖ ^ 2

/-- Discretized lower-level system matrix $A_t(\lambda) = \lambda I + \mu L_t$. -/
def discreteLowerSystemMat {n : ℕ} (Lmat : Matrix (Fin n) (Fin n) ℝ) (μParam lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  lam • (1 : Matrix (Fin n) (Fin n) ℝ) + μParam • Lmat

/-- Positive definiteness of $A_t(\lambda) = \lambda I + \mu L_t$ for PSD $L_t$, $\mu \ge 0$,
and $\lambda > 0$. -/
theorem posDef_discreteLowerSystemMat {n : ℕ} {Lmat : Matrix (Fin n) (Fin n) ℝ}
    (hL : Lmat.PosSemidef) {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam) :
    (discreteLowerSystemMat Lmat μParam lam).PosDef := by
  rw [discreteLowerSystemMat]
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef (hL.smul hμ)

/-- Unique discrete lower-level solution $\mathbf{u}_t(\lambda) = (\lambda I + \mu L_t)^{-1}
(\lambda \mathbf{f}_t)$. -/
def discreteLowerSol {n : ℕ} (Lmat : Matrix (Fin n) (Fin n) ℝ) (μParam lam : ℝ)
    (f : Fin n → ℝ) : Fin n → ℝ :=
  (discreteLowerSystemMat Lmat μParam lam)⁻¹.mulVec (lam • f)

/-- Lower-level linear system identity $A_t(\lambda) \mathbf{u}_t(\lambda) = \lambda \mathbf{f}_t$.
-/
theorem discreteLowerSol_eq {n : ℕ} {Lmat : Matrix (Fin n) (Fin n) ℝ}
    (hL : Lmat.PosSemidef) {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam)
    (f : Fin n → ℝ) :
    (discreteLowerSystemMat Lmat μParam lam).mulVec (discreteLowerSol Lmat μParam lam f) =
      lam • f := by
  have hunit := (posDef_discreteLowerSystemMat hL hμ hlam).isUnit
  let _ : Invertible (discreteLowerSystemMat Lmat μParam lam) := hunit.invertible
  rw [discreteLowerSol, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

/-- Strict quadratic minimization identity: for every $\mathbf{v} \ne \mathbf{u}_t(\lambda)$,
$E_t(\mathbf{u}_t(\lambda); \lambda) < E_t(\mathbf{v}; \lambda)$. -/
theorem discreteLowerSol_unique_minimizer {n : ℕ} {Lmat : Matrix (Fin n) (Fin n) ℝ}
    (hL : Lmat.PosSemidef) {μParam lam : ℝ} (hμ : 0 ≤ μParam) (hlam : 0 < lam)
    (f v : Fin n → ℝ) (hv : v ≠ discreteLowerSol Lmat μParam lam f) :
    discreteLowerEnergy Lmat μParam lam f (discreteLowerSol Lmat μParam lam f) <
      discreteLowerEnergy Lmat μParam lam f v := by
  set u := discreteLowerSol Lmat μParam lam f
  set h := v - u
  have hh : h ≠ 0 := sub_ne_zero.2 hv
  have hv_eq : v = u + h := (add_sub_cancel u v).symm
  have hsym : Lmat.IsSymm := Matrix.isHermitian_iff_isSymm.1 hL.isHermitian
  have hdot_norm : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := fun w ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  have hcross : μParam * (h ⬝ᵥ (Lmat.mulVec u)) + lam * (h ⬝ᵥ (u - f)) = 0 := by
    have hsys := discreteLowerSol_eq hL hμ hlam f
    rw [discreteLowerSystemMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hsys
    have hlin : μParam • (Lmat.mulVec u) + lam • (u - f) = 0 := by
      rw [smul_sub]
      have h1 : lam • u + μParam • (Lmat.mulVec u) = lam • f := hsys
      ext i
      have hi := congr_fun h1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply] at hi ⊢
      linarith
    have hdot := congrArg (dotProduct h) hlin
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using hdot
  have hexp :
      discreteLowerEnergy Lmat μParam lam f (u + h) =
        discreteLowerEnergy Lmat μParam lam f u +
          (μParam / 2) * (h ⬝ᵥ (Lmat.mulVec h)) + (lam / 2) * (h ⬝ᵥ h) := by
    have hsym_dot : u ⬝ᵥ (Lmat.mulVec h) = h ⬝ᵥ (Lmat.mulVec u) := by
      rw [hsym.dotProduct_mulVec_comm, dotProduct_comm]
    have hdot_sym : (u - f) ⬝ᵥ h = h ⬝ᵥ (u - f) := dotProduct_comm _ _
    have h_e1 : (u + h) ⬝ᵥ (Lmat.mulVec (u + h)) =
        u ⬝ᵥ (Lmat.mulVec u) + 2 * (h ⬝ᵥ (Lmat.mulVec u)) + h ⬝ᵥ (Lmat.mulVec h) := by
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym_dot]
      ring
    have h_e2 : ((u + h) - f) ⬝ᵥ ((u + h) - f) =
        (u - f) ⬝ᵥ (u - f) + 2 * (h ⬝ᵥ (u - f)) + h ⬝ᵥ h := by
      rw [show u + h - f = (u - f) + h by abel, dotProduct_add, add_dotProduct, add_dotProduct,
        hdot_sym]
      ring
    simp only [discreteLowerEnergy, hdot_norm]
    rw [h_e1, h_e2]
    have hzero : μParam * (h ⬝ᵥ (Lmat.mulVec u)) + lam * (h ⬝ᵥ (u - f)) = 0 := hcross
    linarith
  rw [hv_eq, hexp]
  have hLh : 0 ≤ h ⬝ᵥ (Lmat.mulVec h) := by
    simpa using hL.dotProduct_mulVec_nonneg h
  have hh_pos : 0 < h ⬝ᵥ h := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hh
    have hsum : 0 < ∑ k : Fin n, h k ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    simpa [dotProduct, sq] using hsum
  nlinarith [mul_nonneg (div_nonneg hμ two_pos.le) hLh, mul_pos (half_pos hlam) hh_pos]

/-- Continuity of $\lambda \mapsto \mathbf{u}_t(\lambda)$ on $[\Lambda_{\min}, \Lambda_{\max}]$
for $0 < \Lambda_{\min}$. -/
theorem discreteLowerSol_continuousOn {n : ℕ} {Lmat : Matrix (Fin n) (Fin n) ℝ}
    (hL : Lmat.PosSemidef) {μParam Λmin Λmax : ℝ} (hμ : 0 ≤ μParam) (hΛmin : 0 < Λmin)
    (f : Fin n → ℝ) :
    ContinuousOn (fun lam ↦ discreteLowerSol Lmat μParam lam f) (Set.Icc Λmin Λmax) := by
  intro lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛmin hlam.1
  have hA_cont : Continuous (fun l : ℝ ↦ discreteLowerSystemMat Lmat μParam l) :=
    (continuous_id.smul continuous_const).add continuous_const
  have hunit : IsUnit (discreteLowerSystemMat Lmat μParam lam) :=
    (posDef_discreteLowerSystemMat hL hμ hlam_pos).isUnit
  have hdet_ne : (discreteLowerSystemMat Lmat μParam lam).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).1 hunit |>.ne_zero
  have hdet_cont : Continuous (fun l : ℝ ↦ (discreteLowerSystemMat Lmat μParam l).det) :=
    Continuous.matrix_det hA_cont
  have hinv_cont : ContinuousAt (fun l : ℝ ↦ (discreteLowerSystemMat Lmat μParam l)⁻¹) lam := by
    have hadj : Continuous (fun l : ℝ ↦ (discreteLowerSystemMat Lmat μParam l).adjugate) :=
      Continuous.matrix_adjugate hA_cont
    have hdet_inv : ContinuousAt (fun l : ℝ ↦ ((discreteLowerSystemMat Lmat μParam l).det)⁻¹) lam :=
      (hdet_cont.continuousAt).inv₀ hdet_ne
    have hsmul : ContinuousAt (fun l : ℝ ↦
        ((discreteLowerSystemMat Lmat μParam l).det)⁻¹ •
          (discreteLowerSystemMat Lmat μParam l).adjugate) lam :=
      hdet_inv.smul hadj.continuousAt
    refine hsmul.congr (Eventually.of_forall fun l ↦ ?_)
    change (discreteLowerSystemMat Lmat μParam l).det⁻¹ •
        (discreteLowerSystemMat Lmat μParam l).adjugate =
      (discreteLowerSystemMat Lmat μParam l)⁻¹
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hmul_cont : ContinuousAt (fun l : ℝ ↦ discreteLowerSol Lmat μParam l f) lam := by
    have hpi : ∀ i : Fin n, ContinuousAt (fun l : ℝ ↦ discreteLowerSol Lmat μParam l f i) lam := by
      intro i
      change ContinuousAt (fun l : ℝ ↦
          ∑ j : Fin n, (discreteLowerSystemMat Lmat μParam l)⁻¹ i j * (l * f j)) lam
      refine tendsto_finsetSum _ fun j _ ↦ ?_
      have hij : ContinuousAt (fun l : ℝ ↦ (discreteLowerSystemMat Lmat μParam l)⁻¹ i j) lam :=
        ((continuous_apply j).comp (continuous_apply i :
          Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i)).continuousAt.comp hinv_cont
      exact hij.mul (continuousAt_id.mul continuousAt_const)
    exact continuousAt_pi.2 hpi
  exact hmul_cont.continuousWithinAt

/-- Discretized multi-sample bilevel parameter learning existence: for $T + 1 \ge 1$ image samples
$\{(\mathbf{u}_{t,c}, \mathbf{f}_t, L_t)\}$ with each $L_t$ positive semidefinite, $\mu \ge 0$, and
$0 < \Lambda_{\min} \le \Lambda_{\max}$, there exists a global optimal parameter $\lambda^* \in
[\Lambda_{\min}, \Lambda_{\max}]$ minimizing $\frac{1}{T + 1} \sum_t \|\mathbf{u}_{t,c} -
\mathbf{u}_t(\lambda)\|_2^2$ whose states $\mathbf{u}_t(\lambda^*)$ uniquely minimize each
sample's lower-level energy. -/
theorem exists_discrete_bilevel_optimal_solution {T : ℕ}
    (n : Fin (T + 1) → ℕ) (Lmat : ∀ t : Fin (T + 1), Matrix (Fin (n t)) (Fin (n t)) ℝ)
    (hL : ∀ t, (Lmat t).PosSemidef)
    (uc f : ∀ t : Fin (T + 1), Fin (n t) → ℝ)
    {μParam Λmin Λmax : ℝ} (hμ : 0 ≤ μParam) (hΛmin : 0 < Λmin) (hΛ : Λmin ≤ Λmax) :
    ∃ lam ∈ Set.Icc Λmin Λmax,
      (∀ (t : Fin (T + 1)) (v : Fin (n t) → ℝ),
        discreteLowerEnergy (Lmat t) μParam lam (f t)
          (discreteLowerSol (Lmat t) μParam lam (f t)) ≤
        discreteLowerEnergy (Lmat t) μParam lam (f t) v) ∧
      (∀ l ∈ Set.Icc Λmin Λmax,
        (T + 1 : ℝ)⁻¹ * ∑ t : Fin (T + 1),
          ‖WithLp.toLp 2 (uc t - discreteLowerSol (Lmat t) μParam lam (f t))‖ ^ 2 ≤
        (T + 1 : ℝ)⁻¹ * ∑ t : Fin (T + 1),
          ‖WithLp.toLp 2 (uc t - discreteLowerSol (Lmat t) μParam l (f t))‖ ^ 2) := by
  let obj : ℝ → ℝ := fun lam ↦ (T + 1 : ℝ)⁻¹ * ∑ t : Fin (T + 1),
    ‖WithLp.toLp 2 (uc t - discreteLowerSol (Lmat t) μParam lam (f t))‖ ^ 2
  have hcont : ContinuousOn obj (Set.Icc Λmin Λmax) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun t _ ↦ ?_)
    have hsol := discreteLowerSol_continuousOn (hL t) hμ hΛmin (f t) (Λmax := Λmax)
    have hsub := (continuousOn_const (c := uc t)).sub hsol
    have hlp : Continuous (fun v : Fin (n t) → ℝ ↦ ‖WithLp.toLp 2 v‖ ^ 2) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (n t) ↦ ℝ)).norm.pow 2
    exact hlp.comp_continuousOn hsub
  obtain ⟨lam, hlam_mem, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨Λmin, Set.left_mem_Icc.2 hΛ⟩ hcont
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛmin hlam_mem.1
  refine ⟨lam, hlam_mem, fun t v ↦ ?_, fun l hl ↦ hmin hl⟩
  by_cases hv : v = discreteLowerSol (Lmat t) μParam lam (f t)
  · subst hv; exact le_rfl
  · exact (discreteLowerSol_unique_minimizer (hL t) hμ hlam_pos (f t) v hv).le

end DiscreteBilevel

/-! ### 4. Non-Degenerate Intended-Domain Continuous Witness -/

section IntendedDomainWitness

/-- Continuous $1$-window extended Gaussian ANOVA kernel on $\Omega = \mathbb{R}$ (restricted to
$[0, 1]$ with Lebesgue measure $\nu = \mathrm{volume}|_{[0,1]}$) for a continuous signal $f$ and
shape parameter $\sigma > 0$. -/
def unitIccExtendedAnovaKernel (σ : ℝ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  extendedAnovaKernel 1 σ (fun _ z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f z)) x y

/-- `unitIccExtendedAnovaKernel σ f` satisfies `IsBoundedNonlocalKernel` on the finite measure
space $([0, 1], \mathrm{volume}|_{[0,1]})$ for every continuous signal $f : \mathbb{R} \to
\mathbb{R}$. -/
theorem unitIccExtendedAnovaKernel_isBounded (σ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IsBoundedNonlocalKernel (volume.restrict (Set.Icc (0 : ℝ) 1))
      (unitIccExtendedAnovaKernel σ f) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ unitIccExtendedAnovaKernel σ f p.1 p.2) := by
    have hsub : Continuous (fun p : ℝ × ℝ ↦
        ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ f p.1) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ f p.2)‖ ^ 2) := by
      have hc : Continuous (fun z : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f z)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ hf)
      exact ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).norm.pow 2
    have hexp : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (-σ⁻¹ ^ 2 * ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ f p.1) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ f p.2)‖ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul hsub)
    simpa [unitIccExtendedAnovaKernel, extendedAnovaKernel_def, extendedAnovaSubkernel_def]
      using hexp
  refine ⟨fun x y ↦ extendedAnovaKernel_nonneg 1 σ _ x y,
    fun x y ↦ extendedAnovaKernel_symm 1 σ _ x y,
    memLp_top_of_bound hcont.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)⟩
  rw [Function.uncurry_apply_pair, unitIccExtendedAnovaKernel,
    Real.norm_of_nonneg (extendedAnovaKernel_nonneg 1 σ _ p.1 p.2)]
  exact extendedAnovaKernel_le_one 1 σ _ p.1 p.2

/-- Non-degenerate intended-domain witness: on $\Omega = \mathbb{R}$ equipped with the finite
restricted Lebesgue measure $\nu = \mathrm{volume}|_{[0, 1]}$, with noisy signal $f(x) = x$, clean
signal $u_c(x) = 1/2$, $\sigma = 1$, $\mu = 1$, and $\Lambda = [1, 2]$, all hypotheses of
`exists_bilevel_optimal_solution` are jointly inhabited, yielding an optimal $\lambda^* \in [1, 2]$,
$u^* \in [0, 1]$ a.e., and adjoint $p^*$. -/
theorem unitIcc_continuous_bilevel_witness :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let _γ : ℝ → ℝ → ℝ := unitIccExtendedAnovaKernel 1 id
    have hγ := unitIccExtendedAnovaKernel_isBounded 1 continuous_id
    let f : Lp ℝ 2 ν :=
      (memLp_of_bounded (a := 0) (b := 1) (.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · simp [hx.1, hx.2]
        · simp [Set.indicator_of_notMem hx])
        (continuous_id.aestronglyMeasurable.indicator measurableSet_Icc) 2).toLp
        (Set.Icc (0 : ℝ) 1 |>.indicator id)
    let uc : Lp ℝ 2 ν :=
      (memLp_const (1 / 2 : ℝ)).toLp (fun _ ↦ (1 / 2 : ℝ))
    ∃ (lam : ℝ) (hlam : 0 < lam) (u p : Lp ℝ 2 ν),
      lam ∈ Set.Icc (1 : ℝ) 2 ∧
      u = lowerLevelSol ν hγ (by norm_num : (0 : ℝ) ≤ 1) hlam f ∧
      (∀ᵐ x ∂ν, 0 ≤ u x) ∧ (∀ᵐ x ∂ν, u x ≤ 1) ∧
      nonlocalSystemOp ν hγ 1 lam u = lam • f ∧
      nonlocalSystemOp ν hγ 1 lam p = u - uc := by
  dsimp only
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let _ : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hγ := unitIccExtendedAnovaKernel_isBounded 1 continuous_id
  let fFun : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) id
  have hf_mem : MemLp fFun 2 ν :=
    memLp_of_bounded (a := 0) (b := 1) (.of_forall fun x ↦ by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, id_eq]; exact hx
      · rw [Set.indicator_of_notMem hx]; exact ⟨le_rfl, zero_le_one⟩)
      (continuous_id.aestronglyMeasurable.indicator measurableSet_Icc) 2
  let f : Lp ℝ 2 ν := hf_mem.toLp fFun
  let uc : Lp ℝ 2 ν := (memLp_const (1 / 2 : ℝ)).toLp (fun _ ↦ (1 / 2 : ℝ))
  obtain ⟨lam, hlam, u, p, hmem, hu, _, _, hEq, hpEq, _⟩ :=
    exists_bilevel_optimal_solution ν hγ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 2) f uc
  have hf_ae : (f : ℝ → ℝ) =ᵐ[ν] fFun := MemLp.coeFn_toLp hf_mem
  have hf1 : ∀ᵐ x ∂ν, (0 : ℝ) ≤ f x := hf_ae.mono fun x hx ↦ by
    rw [hx]
    by_cases hx0 : x ∈ Set.Icc (0 : ℝ) 1
    · simp [fFun, hx0, hx0.1]
    · simp [fFun, hx0]
  have hf2 : ∀ᵐ x ∂ν, f x ≤ (1 : ℝ) := hf_ae.mono fun x hx ↦ by
    rw [hx]
    by_cases hx0 : x ∈ Set.Icc (0 : ℝ) 1
    · simp [fFun, hx0, hx0.2]
    · simp [fFun, hx0]
  have hmax := lowerLevelSol_mem_Icc_ae ν hγ (by norm_num : (0 : ℝ) ≤ 1) hlam f
    (by norm_num : (0 : ℝ) ≤ 1) hf1 hf2
  rw [← hu] at hmax
  exact ⟨lam, hlam, u, p, hmem, hu, hmax.1, hmax.2, hEq, hpEq⟩

end IntendedDomainWitness

end Papers.arxiv_2407_06834

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2405_14694.DirichletSpace
public import Papers.arxiv_2405_14694.OperatorClasses

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multiplication by $z$ on $D(\mu)$ and Finite-Rank Defect Characterization

Formalizes the bounded multiplication operator $M_z$ on the weighted Dirichlet space $D(\mu)$,
Aleman's defect identities, analyticity, complete hyperexpansivity, the $2$-isometry criterion,
and Proposition 2.1 (`\label{l1}`), showing that $\Delta_{M_z} = M_z^* M_z - I$ has finite rank
$k$ if and only if $\mu = \sum_{i=1}^k c_i \delta_{\zeta_i}$ with $c_i > 0$ and distinct
$\zeta_i \in \overline{\mathbb{D}}$, following Sections 1 and 2 of Joshi and Sholapurkar
(`arXiv:2405.14694`).

## Main declarations

* `Papers.«arxiv-2405.14694».dirichletShift`: bounded multiplication operator $M_z$ on $D(\mu)$.
* `Papers.«arxiv-2405.14694».norm_dirichletShift_sq_sub`,
  `Papers.«arxiv-2405.14694».inner_defectOperator_dirichletShift`,
  `Papers.«arxiv-2405.14694».inner_defectOperator_dirichletShift_monomial`: Aleman's identities
  $\|M_z f\|_{D(\mu)}^2 - \|f\|_{D(\mu)}^2 = \int_{\overline{\mathbb{D}}} |f(\zeta)|^2\,d\mu$
  and $\langle f, \Delta_{M_z} g \rangle_{D(\mu)} =
  \int_{\overline{\mathbb{D}}} \overline{f(\zeta)} g(\zeta)\,d\mu$.
* `Papers.«arxiv-2405.14694».isAnalyticOperator_dirichletShift`,
  `Papers.«arxiv-2405.14694».isCompletelyHyperexpansive_dirichletShift`,
  `Papers.«arxiv-2405.14694».isTwoIsometry_dirichletShift_iff`: operator-theoretic properties of
  $M_z$ on $D(\mu)$.
* `Papers.«arxiv-2405.14694».finrank_range_defectOperator_dirichletShift_iff`: Proposition 2.1
  characterizing $\mathrm{rank}(\Delta_{M_z}) = k$ via $k$-atomic measures on
  $\overline{\mathbb{D}}$.

## Source correspondence

* `CH_operators_and_deBR_spaces.tex` (Section 1, line 224):
  - Boundedness, complete hyperexpansivity, and $2$-isometry characterization of $M_z$ on
    $D(\mu)$: `dirichletShift`, `isAnalyticOperator_dirichletShift`,
    `isCompletelyHyperexpansive_dirichletShift`, `isTwoIsometry_dirichletShift_iff`.
* `CH_operators_and_deBR_spaces.tex` (Section 2, Proposition 2.1,
  `\label{l1}`, lines 248–369):
  - Aleman's identities (`\ref{rf1}`–`\ref{E3}`): `norm_dirichletShift_sq_sub`,
    `inner_defectOperator_dirichletShift`, `inner_defectOperator_dirichletShift_monomial`.
  - Finite-rank characterization: `finrank_range_defectOperator_dirichletShift_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_14694

section DirichletShiftDefinition

private abbrev shiftSub (ζ : ℂ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace

private lemma norm_dirichletEval_le_norm_add_two_quotient {ζ : ℂ}
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) {f : TauCeti.HardySpace} (hf : HasLocalDirichlet ζ f) :
    ‖dirichletEval ζ f‖ ≤ ‖f‖ + 2 * ‖dirichletQuotient ζ f‖ := by
  have hdecomp := dirichletEval_spec hf
  have h1 : dirichletEval ζ f • TauCeti.hardyBasis 0 =
      f - shiftSub ζ (dirichletQuotient ζ f) := eq_sub_of_add_eq hdecomp.symm
  calc ‖dirichletEval ζ f‖ = ‖dirichletEval ζ f • TauCeti.hardyBasis 0‖ := by
        rw [norm_smul, TauCeti.hardyBasis.orthonormal.1 0, mul_one]
    _ = ‖f - shiftSub ζ (dirichletQuotient ζ f)‖ := by rw [h1]
    _ ≤ ‖f‖ + ‖shiftSub ζ (dirichletQuotient ζ f)‖ := norm_sub_le _ _
    _ ≤ ‖f‖ + 2 * ‖dirichletQuotient ζ f‖ := by
        change ‖f‖ + ‖TauCeti.hardyShift (dirichletQuotient ζ f) -
          ζ • dirichletQuotient ζ f‖ ≤ _
        have hsub := norm_sub_le (TauCeti.hardyShift (dirichletQuotient ζ f))
          (ζ • dirichletQuotient ζ f)
        rw [TauCeti.norm_hardyShift_apply, norm_smul] at hsub
        have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
        nlinarith [norm_nonneg (dirichletQuotient ζ f)]

private lemma norm_dirichletEval_sq_le {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f : TauCeti.HardySpace} (hf : HasLocalDirichlet ζ f) :
    ‖dirichletEval ζ f‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + 8 * ‖dirichletQuotient ζ f‖ ^ 2 := by
  have hle := norm_dirichletEval_le_norm_add_two_quotient hζ hf
  have hsq1 := sq_nonneg (‖f‖ - 2 * ‖dirichletQuotient ζ f‖)
  have hsq2 := sq_nonneg (‖dirichletEval ζ f‖ - (‖f‖ + 2 * ‖dirichletQuotient ζ f‖))
  nlinarith [norm_nonneg (dirichletEval ζ f), norm_nonneg f, norm_nonneg (dirichletQuotient ζ f)]

private lemma aestronglyMeasurable_dirichletEval {μ : MeasureTheory.Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (f : DirichletMeasureSpace μ hμ) :
    AEStronglyMeasurable (fun ζ ↦ dirichletEval ζ f.1) μ := by
  have hrepr : Continuous fun x : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr x 0 :=
    (innerSL ℂ (TauCeti.hardyBasis 0)).continuous.congr fun x ↦
      (HilbertBasis.repr_apply_apply TauCeti.hardyBasis x 0).symm
  have hq : AEStronglyMeasurable (fun ζ ↦ dirichletQuotient ζ f.1) μ :=
    (Lp.aestronglyMeasurable (dirichletQuotientLp hμ f)).congr (coeFn_dirichletQuotientLp hμ f)
  refine ((aestronglyMeasurable_const (b := TauCeti.hardyBasis.repr f.1 0)).add
    (continuous_id.aestronglyMeasurable.mul (hrepr.comp_aestronglyMeasurable hq))).congr ?_
  filter_upwards [f.2.1] with ζ hf_ζ
  have hshift0 (q : TauCeti.HardySpace) :
      TauCeti.hardyBasis.repr (TauCeti.hardyShift q) 0 = 0 := by
    rw [TauCeti.hardyBasis_repr, TauCeti.coe_hardyShift_apply,
      TauCeti.fourierCoeff_fourierLp_smul]
    exact TauCeti.HardySpace.fourierCoeff_eq_zero q (by omega)
  have h0 := congrArg (fun x : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr x 0)
    (dirichletEval_spec hf_ζ)
  dsimp only at h0
  rw [map_add, lp.coeFn_add, Pi.add_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
    hshift0, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, zero_sub] at h0
  simp only [Pi.add_apply, Pi.mul_apply, id_eq]
  linear_combination h0

private lemma integrable_norm_dirichletEval_sq {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (f : DirichletMeasureSpace μ hμ) :
    MeasureTheory.Integrable (fun ζ ↦ ‖dirichletEval ζ f.1‖ ^ 2) μ := by
  refine ((integrable_const (2 * ‖f.1‖ ^ 2)).add (f.2.2.const_mul 8)).mono'
    ((aestronglyMeasurable_dirichletEval hμ f).norm.pow 2) ?_
  filter_upwards [ae_iff.mpr hμ, f.2.1] with ζ hζ hf
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_dirichletEval_sq_le hζ hf

private lemma hardyShift_isInDirichletSpace {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (f : DirichletMeasureSpace μ hμ) :
    IsInDirichletSpace μ (TauCeti.hardyShift f.1) := by
  have hae : ∀ᵐ ζ ∂μ, HasLocalDirichlet ζ (TauCeti.hardyShift f.1) :=
    f.2.1.mono fun _ h ↦ hasLocalDirichlet_hardyShift h
  have hint : MeasureTheory.Integrable
      (fun ζ ↦ ‖dirichletQuotient ζ (TauCeti.hardyShift f.1)‖ ^ 2) μ := by
    refine ((integrable_norm_dirichletEval_sq hμ f).add f.2.2).congr ?_
    filter_upwards [ae_iff.mpr hμ, f.2.1] with ζ hζ hf
    exact (norm_dirichletQuotient_hardyShift_sq hζ hf).symm
  exact ⟨hae, hint⟩

/-- The bounded multiplication operator `M_z` on the weighted Dirichlet space `D(μ)`. -/
def dirichletShift {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    DirichletMeasureSpace μ hμ →L[ℂ] DirichletMeasureSpace μ hμ :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨TauCeti.hardyShift f.1, hardyShift_isInDirichletSpace hμ f⟩
       map_add' := fun _ _ ↦ DirichletMeasureSpace.ext (map_add TauCeti.hardyShift _ _)
       map_smul' := fun c _ ↦ DirichletMeasureSpace.ext (map_smul TauCeti.hardyShift c _) } :
      DirichletMeasureSpace μ hμ →ₗ[ℂ] DirichletMeasureSpace μ hμ)
    (Real.sqrt (9 + 2 * (μ Set.univ).toReal))
    fun f ↦ by
      let Sf : DirichletMeasureSpace μ hμ :=
        ⟨TauCeti.hardyShift f.1, hardyShift_isInDirichletSpace hμ f⟩
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      change ‖Sf‖ ^ 2 ≤ (9 + 2 * (μ Set.univ).toReal) * ‖f‖ ^ 2
      rw [norm_dirichletMeasureSpace_sq hμ Sf, norm_dirichletMeasureSpace_sq hμ f]
      have hS_norm : ‖(Sf : TauCeti.HardySpace)‖ = ‖f.1‖ := TauCeti.norm_hardyShift_apply f.1
      have hq_eq : ∫ ζ, ‖dirichletQuotient ζ (Sf : TauCeti.HardySpace)‖ ^ 2 ∂μ =
          (∫ ζ, ‖dirichletEval ζ f.1‖ ^ 2 ∂μ) + ∫ ζ, ‖dirichletQuotient ζ f.1‖ ^ 2 ∂μ := by
        rw [← integral_add (integrable_norm_dirichletEval_sq hμ f) f.2.2]
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr hμ, f.2.1] with ζ hζ hf
        exact norm_dirichletQuotient_hardyShift_sq hζ hf
      have heval_le : ∫ ζ, ‖dirichletEval ζ f.1‖ ^ 2 ∂μ ≤
          2 * ‖f.1‖ ^ 2 * (μ Set.univ).toReal + 8 * ∫ ζ, ‖dirichletQuotient ζ f.1‖ ^ 2 ∂μ := by
        have hdom := integral_mono_ae (integrable_norm_dirichletEval_sq hμ f)
          ((integrable_const (2 * ‖f.1‖ ^ 2)).add (f.2.2.const_mul 8))
          (by
            filter_upwards [ae_iff.mpr hμ, f.2.1] with ζ hζ hf
            exact norm_dirichletEval_sq_le hζ hf)
        simp only [Pi.add_apply] at hdom
        rw [integral_add (integrable_const _) (f.2.2.const_mul 8),
          integral_const, smul_eq_mul, mul_comm (μ.real Set.univ), Measure.real,
          integral_const_mul] at hdom
        exact hdom
      rw [hS_norm, hq_eq]
      nlinarith [sq_nonneg ‖f.1‖,
        integral_nonneg (μ := μ) fun ζ ↦ sq_nonneg ‖dirichletQuotient ζ f.1‖,
        ENNReal.toReal_nonneg (a := μ Set.univ)]

@[simp]
theorem coe_dirichletShift_apply {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (f : DirichletMeasureSpace μ hμ) :
    ((dirichletShift hμ f : DirichletMeasureSpace μ hμ) : TauCeti.HardySpace) =
      TauCeti.hardyShift f.1 := by
  rw [dirichletShift, LinearMap.mkContinuous_apply]
  rfl

/-- **Aleman's norm identity** (eq. `\ref{rf1}`):
`‖M_z f‖_{D(μ)}^2 - ‖f‖_{D(μ)}^2 = ∫ ζ, ‖f(ζ)‖^2 dμ(ζ)`. -/
theorem norm_dirichletShift_sq_sub {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (f : DirichletMeasureSpace μ hμ) :
    ‖dirichletShift hμ f‖ ^ 2 - ‖f‖ ^ 2 = ∫ ζ, ‖dirichletEval ζ f.1‖ ^ 2 ∂μ := by
  rw [norm_dirichletMeasureSpace_sq hμ (dirichletShift hμ f),
    norm_dirichletMeasureSpace_sq hμ f, coe_dirichletShift_apply,
    TauCeti.norm_hardyShift_apply]
  have hq_eq : ∫ ζ, ‖dirichletQuotient ζ (TauCeti.hardyShift f.1)‖ ^ 2 ∂μ =
      (∫ ζ, ‖dirichletEval ζ f.1‖ ^ 2 ∂μ) + ∫ ζ, ‖dirichletQuotient ζ f.1‖ ^ 2 ∂μ := by
    rw [← integral_add (integrable_norm_dirichletEval_sq hμ f) f.2.2]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hμ, f.2.1] with ζ hζ hf
    exact norm_dirichletQuotient_hardyShift_sq hζ hf
  rw [hq_eq]
  ring

private lemma integrable_conj_dirichletEval_mul {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (f g : DirichletMeasureSpace μ hμ) :
    MeasureTheory.Integrable
      (fun ζ ↦ starRingEnd ℂ (dirichletEval ζ f.1) * dirichletEval ζ g.1) μ := by
  have hf := integrable_norm_dirichletEval_sq hμ f
  have hg := integrable_norm_dirichletEval_sq hμ g
  have hmeas : AEStronglyMeasurable
      (fun ζ ↦ starRingEnd ℂ (dirichletEval ζ f.1) * dirichletEval ζ g.1) μ :=
    (continuous_star.comp_aestronglyMeasurable (aestronglyMeasurable_dirichletEval hμ f)).mul
      (aestronglyMeasurable_dirichletEval hμ g)
  refine (hf.add hg).mono' hmeas (Eventually.of_forall fun ζ ↦ ?_)
  rw [norm_mul, Complex.norm_conj]
  dsimp only [Pi.add_apply]
  have hsq := sq_nonneg (‖dirichletEval ζ f.1‖ - ‖dirichletEval ζ g.1‖)
  nlinarith [norm_nonneg (dirichletEval ζ f.1), norm_nonneg (dirichletEval ζ g.1)]

/-- **Aleman's polarized defect identity** (eqs. `\ref{rf2}` and `\ref{E3}`):
`⟪f, Δ_{M_z} g⟫_{D(μ)} = ∫ ζ, conj(f(ζ)) g(ζ) dμ(ζ)`. -/
theorem inner_defectOperator_dirichletShift {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (f g : DirichletMeasureSpace μ hμ) :
    ⟪f, defectOperator (dirichletShift hμ) g⟫_ℂ =
      ∫ ζ, starRingEnd ℂ (dirichletEval ζ f.1) * dirichletEval ζ g.1 ∂μ := by
  rw [inner_defectOperator, inner_dirichletMeasureSpace_eq hμ (dirichletShift hμ f)
    (dirichletShift hμ g), inner_dirichletMeasureSpace_eq hμ f g, coe_dirichletShift_apply,
    coe_dirichletShift_apply]
  have hS : ⟪TauCeti.hardyShift f.1, TauCeti.hardyShift g.1⟫_ℂ = ⟪f.1, g.1⟫_ℂ :=
    (LinearMap.norm_map_iff_inner_map_map TauCeti.hardyShift.toLinearMap).mp
      TauCeti.norm_hardyShift_apply f.1 g.1
  have hq_int : MeasureTheory.Integrable
      (fun ζ ↦ ⟪dirichletQuotient ζ f.1, dirichletQuotient ζ g.1⟫_ℂ) μ := by
    have hmeas : AEStronglyMeasurable
        (fun ζ ↦ ⟪dirichletQuotient ζ f.1, dirichletQuotient ζ g.1⟫_ℂ) μ :=
      ((Lp.aestronglyMeasurable (dirichletQuotientLp hμ f)).congr
        (coeFn_dirichletQuotientLp hμ f)).inner
        ((Lp.aestronglyMeasurable (dirichletQuotientLp hμ g)).congr
          (coeFn_dirichletQuotientLp hμ g))
    refine (f.2.2.add g.2.2).mono' hmeas (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only [Pi.add_apply]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (dirichletQuotient ζ f.1) (dirichletQuotient ζ g.1)
    have hsq := sq_nonneg (‖dirichletQuotient ζ f.1‖ - ‖dirichletQuotient ζ g.1‖)
    nlinarith [norm_nonneg (dirichletQuotient ζ f.1), norm_nonneg (dirichletQuotient ζ g.1)]
  have hq_eq : ∫ ζ, ⟪dirichletQuotient ζ (TauCeti.hardyShift f.1),
      dirichletQuotient ζ (TauCeti.hardyShift g.1)⟫_ℂ ∂μ =
      (∫ ζ, starRingEnd ℂ (dirichletEval ζ f.1) * dirichletEval ζ g.1 ∂μ) +
        ∫ ζ, ⟪dirichletQuotient ζ f.1, dirichletQuotient ζ g.1⟫_ℂ ∂μ := by
    rw [← integral_add (integrable_conj_dirichletEval_mul hμ f g) hq_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hμ, f.2.1, g.2.1] with ζ hζ hf hg
    exact inner_dirichletQuotient_hardyShift hζ hf hg
  rw [hS, hq_eq]
  ring

/-- Moment formula (eq. `\ref{E3}`):
`⟪z^m, Δ_{M_z} z^n⟫_{D(μ)} = ∫ ζ, conj(ζ^m) ζ^n dμ(ζ)`. -/
theorem inner_defectOperator_dirichletShift_monomial {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (m n : ℕ) :
    ⟪dirichletMonomial hμ m, defectOperator (dirichletShift hμ) (dirichletMonomial hμ n)⟫_ℂ =
      ∫ ζ, starRingEnd ℂ (ζ ^ m) * ζ ^ n ∂μ := by
  rw [inner_defectOperator_dirichletShift hμ]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ] with ζ hζ
  rw [coe_dirichletMonomial, coe_dirichletMonomial, dirichletEval_hardyBasis hζ m,
    dirichletEval_hardyBasis hζ n]

end DirichletShiftDefinition

section DirichletShiftProperties

private lemma coe_dirichletShift_pow_apply {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (n : ℕ) (f : DirichletMeasureSpace μ hμ) :
    (((dirichletShift hμ ^ n) f : DirichletMeasureSpace μ hμ) : TauCeti.HardySpace) =
      (TauCeti.hardyShift ^ n) f.1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change (dirichletShift hμ (((dirichletShift hμ ^ k) f)) : TauCeti.HardySpace) =
      TauCeti.hardyShift ((TauCeti.hardyShift ^ k) f.1)
    rw [coe_dirichletShift_apply, ih]

/-- `M_z` on `D(μ)` is analytic (`⋂_{n ≥ 0} M_z^n D(μ) = {0}`). -/
theorem isAnalyticOperator_dirichletShift {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    IsAnalyticOperator (dirichletShift hμ) := by
  intro x hx
  apply DirichletMeasureSpace.ext
  apply TauCeti.hardyBasis.repr.injective
  ext n
  rw [coe_dirichletMeasureSpace_zero, map_zero, lp.coeFn_zero, Pi.zero_apply,
    TauCeti.hardyBasis_repr]
  obtain ⟨y, hy⟩ := hx (n + 1)
  have hcoe : x.1 = (TauCeti.hardyShift ^ (n + 1)) y.1 := by
    have hy' : (((dirichletShift hμ ^ (n + 1)) y : DirichletMeasureSpace μ hμ) :
        TauCeti.HardySpace) = x.1 :=
      congrArg (fun u : DirichletMeasureSpace μ hμ ↦ u.1) hy
    exact hy'.symm.trans (coe_dirichletShift_pow_apply hμ (n + 1) y)
  rw [hcoe, TauCeti.hardyShift_pow, TauCeti.coe_toeplitz_fourierLp_natCast_apply,
    TauCeti.fourierCoeff_fourierLp_smul]
  exact TauCeti.HardySpace.fourierCoeff_eq_zero y.1 (by omega)

private lemma dirichletEval_hardyShift_pow {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    (i : ℕ) {f : TauCeti.HardySpace} (hf : HasLocalDirichlet ζ f) :
    HasLocalDirichlet ζ ((TauCeti.hardyShift ^ i) f) ∧
      dirichletEval ζ ((TauCeti.hardyShift ^ i) f) = ζ ^ i * dirichletEval ζ f := by
  induction i with
  | zero => exact ⟨hf, by simp⟩
  | succ k ih =>
    rw [pow_succ']
    change HasLocalDirichlet ζ (TauCeti.hardyShift ((TauCeti.hardyShift ^ k) f)) ∧
      dirichletEval ζ (TauCeti.hardyShift ((TauCeti.hardyShift ^ k) f)) = _
    refine ⟨hasLocalDirichlet_hardyShift ih.1, ?_⟩
    rw [dirichletEval_hardyShift hζ ih.1, ih.2, pow_succ']
    ring

/-- Higher-order binomial defect formula for `M_z` on `D(μ)`:
`Re ⟪f, B_{m+1}(M_z) f⟫_{D(μ)} = - ∫ ζ, (1 - ‖ζ‖^2)^m * ‖f(ζ)‖^2 dμ(ζ)`. -/
theorem re_inner_hyperexpansiveForm_succ_dirichletShift {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (m : ℕ) (f : DirichletMeasureSpace μ hμ) :
    RCLike.re ⟪f, hyperexpansiveForm (m + 1) (dirichletShift hμ) f⟫_ℂ =
      -∫ ζ, (1 - ‖ζ‖ ^ 2) ^ m * ‖dirichletEval ζ f.1‖ ^ 2 ∂μ := by
  rw [inner_hyperexpansiveForm_succ_eq_defect, map_neg, map_sum, neg_inj]
  have hterm (i : ℕ) :
      RCLike.re (((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) *
        ⟪(dirichletShift hμ ^ i) f,
          defectOperator (dirichletShift hμ) ((dirichletShift hμ ^ i) f)⟫_ℂ) =
      ∫ ζ, (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * (‖ζ‖ ^ 2) ^ i *
        ‖dirichletEval ζ f.1‖ ^ 2 ∂μ := by
    rw [inner_defectOperator_dirichletShift hμ]
    have h1 : ((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) =
        (((-1 : ℝ) ^ i * (Nat.choose m i : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← RCLike.re_to_complex, ← integral_re]
    · rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hμ, f.2.1] with ζ hζ hf
      rw [coe_dirichletShift_pow_apply, (dirichletEval_hardyShift_pow hζ i hf).2,
        (starRingEnd ℂ).map_mul]
      have hprod : (starRingEnd ℂ) (ζ ^ i) * (starRingEnd ℂ) (dirichletEval ζ f.1) *
          (ζ ^ i * dirichletEval ζ f.1) =
          (((‖ζ‖ ^ 2) ^ i * ‖dirichletEval ζ f.1‖ ^ 2 : ℝ) : ℂ) := by
        calc (starRingEnd ℂ) (ζ ^ i) * (starRingEnd ℂ) (dirichletEval ζ f.1) *
              (ζ ^ i * dirichletEval ζ f.1)
            = ((starRingEnd ℂ) (ζ ^ i) * (ζ ^ i)) *
                ((starRingEnd ℂ) (dirichletEval ζ f.1) * dirichletEval ζ f.1) := by ring
          _ = (((‖ζ‖ ^ 2) ^ i * ‖dirichletEval ζ f.1‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.conj_mul', Complex.conj_mul', norm_pow]
                push_cast; ring
      rw [hprod, RCLike.re_to_complex, Complex.ofReal_re]; ring
    · exact integrable_conj_dirichletEval_mul hμ ((dirichletShift hμ ^ i) f)
        ((dirichletShift hμ ^ i) f)
  simp_rw [hterm]
  have hint (i : ℕ) : MeasureTheory.Integrable
      (fun ζ ↦ (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * (‖ζ‖ ^ 2) ^ i *
        ‖dirichletEval ζ f.1‖ ^ 2) μ := by
    refine (((integrable_conj_dirichletEval_mul hμ ((dirichletShift hμ ^ i) f)
      ((dirichletShift hμ ^ i) f)).re).const_mul ((-1 : ℝ) ^ i * (Nat.choose m i : ℝ))).congr ?_
    filter_upwards [ae_iff.mpr hμ, f.2.1] with ζ hζ hf
    rw [coe_dirichletShift_pow_apply, (dirichletEval_hardyShift_pow hζ i hf).2,
      (starRingEnd ℂ).map_mul]
    have hprod : (starRingEnd ℂ) (ζ ^ i) * (starRingEnd ℂ) (dirichletEval ζ f.1) *
        (ζ ^ i * dirichletEval ζ f.1) =
        (((‖ζ‖ ^ 2) ^ i * ‖dirichletEval ζ f.1‖ ^ 2 : ℝ) : ℂ) := by
      calc (starRingEnd ℂ) (ζ ^ i) * (starRingEnd ℂ) (dirichletEval ζ f.1) *
            (ζ ^ i * dirichletEval ζ f.1)
          = ((starRingEnd ℂ) (ζ ^ i) * (ζ ^ i)) *
              ((starRingEnd ℂ) (dirichletEval ζ f.1) * dirichletEval ζ f.1) := by ring
        _ = (((‖ζ‖ ^ 2) ^ i * ‖dirichletEval ζ f.1‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.conj_mul', Complex.conj_mul', norm_pow]
              push_cast; ring
    rw [hprod, RCLike.re_to_complex, Complex.ofReal_re]; ring
  have hsum_int : ∀ s : Finset ℕ,
      (∑ i ∈ s, ∫ ζ, (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * (‖ζ‖ ^ 2) ^ i *
        ‖dirichletEval ζ f.1‖ ^ 2 ∂μ) =
      ∫ ζ, ∑ i ∈ s, (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * (‖ζ‖ ^ 2) ^ i *
        ‖dirichletEval ζ f.1‖ ^ 2 ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hint_t : MeasureTheory.Integrable
          (fun ζ ↦ ∑ i ∈ t, (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * (‖ζ‖ ^ 2) ^ i *
            ‖dirichletEval ζ f.1‖ ^ 2) μ := by
        clear ha ih
        induction t using Finset.induction_on with
        | empty => simp
        | @insert b u hb ihu =>
          simp only [Finset.sum_insert hb]
          exact (hint b).add ihu
      simp only [Finset.sum_insert ha, ih]
      exact (integral_add (hint a) hint_t).symm
  rw [hsum_int]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ] with ζ _
  have hbin : (1 - ‖ζ‖ ^ 2) ^ m =
      ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * (‖ζ‖ ^ 2) ^ i := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_pow]
    ring
  rw [hbin, Finset.sum_mul]

/-- `M_z` on `D(μ)` is completely hyperexpansive for every finite positive Borel measure `μ`
supported on `closedBall 0 1`. -/
theorem isCompletelyHyperexpansive_dirichletShift {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    IsCompletelyHyperexpansive (dirichletShift hμ) := by
  intro n hn f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [re_inner_hyperexpansiveForm_succ_dirichletShift hμ m f, Left.neg_nonpos_iff]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_iff.mpr hμ] with ζ hζ
  have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
  have h1m : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  exact mul_nonneg (pow_nonneg h1m m) (sq_nonneg _)

/-- `M_z` on `D(μ)` is a `2`-isometry if and only if `μ` is supported on the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem isTwoIsometry_dirichletShift_iff {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    IsTwoIsometry (dirichletShift hμ) ↔ μ (Metric.sphere (0 : ℂ) 1)ᶜ = 0 := by
  rw [isTwoIsometry_iff_norm_sq]
  have hform (f : DirichletMeasureSpace μ hμ) :
      ‖f‖ ^ 2 - 2 * ‖dirichletShift hμ f‖ ^ 2 + ‖(dirichletShift hμ ^ 2) f‖ ^ 2 =
        -∫ ζ, (1 - ‖ζ‖ ^ 2) * ‖dirichletEval ζ f.1‖ ^ 2 ∂μ := by
    have h2 := re_inner_hyperexpansiveForm_succ_dirichletShift hμ 1 f
    rw [re_inner_hyperexpansiveForm_self, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h2
    simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self, Nat.cast_one, mul_one, one_mul, one_apply_eq_self] at h2
    norm_num at h2
    linarith
  simp_rw [hform, neg_eq_zero]
  constructor
  · intro h
    have h0 := h (dirichletMonomial hμ 0)
    have hcongr :
        (fun ζ ↦ (1 - ‖ζ‖ ^ 2) * ‖dirichletEval ζ (dirichletMonomial hμ 0).1‖ ^ 2) =ᵐ[μ]
          fun ζ ↦ 1 - ‖ζ‖ ^ 2 := by
      filter_upwards [ae_iff.mpr hμ] with ζ hζ
      rw [coe_dirichletMonomial, dirichletEval_hardyBasis hζ 0, pow_zero, norm_one, one_pow,
        mul_one]
    rw [integral_congr_ae hcongr] at h0
    have hint : MeasureTheory.Integrable (fun ζ : ℂ ↦ 1 - ‖ζ‖ ^ 2) μ :=
      (integrable_const (1 : ℝ)).sub
        ((integrable_const (1 : ℝ)).mono' (continuous_norm.pow 2).aestronglyMeasurable
          (by
            filter_upwards [ae_iff.mpr hμ] with ζ hζ
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
            nlinarith [norm_nonneg ζ]))
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (by
        filter_upwards [ae_iff.mpr hμ] with ζ hζ
        simp only [Pi.zero_apply]
        have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
        have hsq1 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
        linarith) hint).mp h0
    have hae_sphere : ∀ᵐ ζ ∂μ, ζ ∈ Metric.sphere (0 : ℂ) 1 := by
      filter_upwards [ae_iff.mpr hμ, hae] with ζ hζ h1
      simp only [Pi.zero_apply] at h1
      rw [mem_sphere_zero_iff_norm]
      have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
      nlinarith [norm_nonneg ζ]
    exact ae_iff.mp hae_sphere
  · intro hs f
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_iff.mpr hs] with ζ hζ
    simp [mem_sphere_zero_iff_norm.mp hζ]

end DirichletShiftProperties

section Proposition21

private def polyDirichlet {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    Polynomial ℂ →ₗ[ℂ] DirichletMeasureSpace μ hμ where
  toFun p := p.sum fun n a ↦ a • dirichletMonomial hμ n
  map_add' p q := by
    have hsupp : (p + q).support ⊆ p.support ∪ q.support := Polynomial.support_add
    rw [Polynomial.sum_def, Polynomial.sum_def, Polynomial.sum_def,
      Finset.sum_subset (s₁ := (p + q).support) (s₂ := p.support ∪ q.support) hsupp
        (fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_smul]),
      Finset.sum_subset (s₁ := p.support) (s₂ := p.support ∪ q.support) Finset.subset_union_left
        (fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_smul]),
      Finset.sum_subset (s₁ := q.support) (s₂ := p.support ∪ q.support) Finset.subset_union_right
        (fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply]
    have hsupp : (c • p).support ⊆ p.support := Polynomial.support_smul c p
    rw [Polynomial.sum_def, Polynomial.sum_def,
      Finset.sum_subset (s₁ := (c • p).support) (s₂ := p.support) hsupp
        (fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_smul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← mul_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private lemma coe_polyDirichlet {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (p : Polynomial ℂ) :
    ((polyDirichlet hμ p : DirichletMeasureSpace μ hμ) : TauCeti.HardySpace) =
      p.sum fun n a ↦ a • TauCeti.hardyBasis n := by
  change (dirichletCoeHardy hμ (p.sum fun n a ↦ a • dirichletMonomial hμ n)) = _
  rw [Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, dirichletCoeHardy_apply, coe_dirichletMonomial]

private lemma hasLocalDirichlet_polyDirichlet {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    (ζ : ℂ) (p : Polynomial ℂ) :
    HasLocalDirichlet ζ (polyDirichlet hμ p).1 := by
  rw [coe_polyDirichlet, Polynomial.sum_def]
  induction p.support using Finset.induction_on with
  | empty => simpa using hasLocalDirichlet_zero ζ
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    exact ((hasLocalDirichlet_hardyBasis ζ n).smul _).add ih

private lemma dirichletEval_polyDirichlet {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (p : Polynomial ℂ) :
    dirichletEval ζ (polyDirichlet hμ p).1 = p.eval ζ := by
  rw [coe_polyDirichlet, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  induction p.support using Finset.induction_on with
  | empty => simpa using dirichletEval_zero hζ
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    have h1 : HasLocalDirichlet ζ (p.coeff n • TauCeti.hardyBasis n) :=
      (hasLocalDirichlet_hardyBasis ζ n).smul _
    have h2 : HasLocalDirichlet ζ (∑ x ∈ s, p.coeff x • TauCeti.hardyBasis x) := by
      clear hn ih
      induction s using Finset.induction_on with
      | empty => simpa using hasLocalDirichlet_zero ζ
      | @insert m t hm iht =>
        rw [Finset.sum_insert hm]
        exact ((hasLocalDirichlet_hardyBasis ζ m).smul _).add iht
    rw [dirichletEval_add hζ h1 h2, dirichletEval_smul hζ _ (hasLocalDirichlet_hardyBasis ζ n),
      dirichletEval_hardyBasis hζ n, ih]

private def polyOfVec {k : ℕ} : (Fin (k + 1) → ℂ) →ₗ[ℂ] Polynomial ℂ where
  toFun v := ∑ i : Fin (k + 1), Polynomial.monomial i.1 (v i)
  map_add' u v := by
    simp only [Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply]
    exact (Polynomial.smul_monomial c i.1 (v i)).symm

private lemma polyOfVec_ne_zero {k : ℕ} {v : Fin (k + 1) → ℂ} (hv : v ≠ 0) :
    polyOfVec v ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), v i₀ ≠ 0 := Function.ne_iff.mp hv
  intro h0
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff i₀.1) h0
  dsimp only [polyOfVec, LinearMap.coe_mk, AddHom.coe_mk] at hc
  change (Polynomial.lcoeff ℂ i₀.1) (∑ i : Fin (k + 1), Polynomial.monomial i.1 (v i)) =
    (0 : Polynomial ℂ).coeff i₀.1 at hc
  rw [map_sum, Polynomial.coeff_zero] at hc
  have hsum : ∑ i : Fin (k + 1), (Polynomial.lcoeff ℂ i₀.1) (Polynomial.monomial i.1 (v i)) =
      v i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      simp [Fin.val_ne_of_ne hne]
    · intro hmem
      exact (hmem (Finset.mem_univ i₀)).elim
  rw [hsum] at hc
  exact hi₀ hc

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι)
    (ν : ι → MeasureTheory.Measure ℂ) (A : Set ℂ) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure_apply {ι : Type*} (s : Finset ι)
    (ν : ι → MeasureTheory.Measure ℂ) (g : ℂ → ℝ)
    (hint : ∀ i ∈ s, MeasureTheory.Integrable g (ν i)) :
    MeasureTheory.Integrable g (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hint a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_apply {ι : Type*} (s : Finset ι)
    (ν : ι → MeasureTheory.Measure ℂ) (g : ℂ → ℝ)
    (hint : ∀ i ∈ s, MeasureTheory.Integrable g (ν i)) :
    ∫ z, g z ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ z, g z ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hint a (Finset.mem_insert_self a t))
        (integrable_finset_sum_measure_apply t ν g fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)]

private lemma restrict_finset_eq_sum_dirac (μ : MeasureTheory.Measure ℂ)
    (S : Finset ℂ) :
    μ.restrict (S : Set ℂ) = ∑ z ∈ S, μ {z} • Measure.dirac z := by
  classical
  ext A hA
  rw [Measure.restrict_apply hA, measure_finset_sum_apply]
  have hset : A ∩ (S : Set ℂ) = ⋃ z ∈ S, if z ∈ A then ({z} : Set ℂ) else ∅ := by
    ext x
    simp only [mem_inter_iff, Finset.mem_coe, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxA, hxS⟩
      refine ⟨x, hxS, ?_⟩
      simp [hxA]
    · rintro ⟨z, hzS, hxz⟩
      split_ifs at hxz with hzA
      · obtain rfl := mem_singleton_iff.mp hxz
        exact ⟨hzA, hzS⟩
      · simp at hxz
  rw [hset, measure_biUnion_finset (fun x _ y _ hxy ↦ ?_) (fun z _ ↦ by split_ifs <;> simp)]
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    split_ifs with hzA <;> simp [hzA]
  · simp only [Function.onFun]
    split_ifs <;> simp [hxy]

private lemma finrank_range_defectOperator_of_atomic {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    {m : ℕ} (ζ : Fin m → ℂ) (c : Fin m → ℝ)
    (hinj : Function.Injective ζ) (hζ : ∀ i, ζ i ∈ Metric.closedBall (0 : ℂ) 1)
    (hc : ∀ i, 0 < c i)
    (hmeas : μ = ∑ i : Fin m, ENNReal.ofReal (c i) • Measure.dirac (ζ i)) :
    FiniteDimensional ℂ
        (LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap) ∧
      Module.finrank ℂ
        (LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap) = m := by
  have hμ_atom (i : Fin m) : μ {ζ i} = ENNReal.ofReal (c i) := by
    rw [hmeas, measure_finset_sum_apply,
      Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)]
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (fun h ↦ hinj.ne hji (Set.mem_singleton_iff.mp h)), mul_zero]
  have hμ_ne (i : Fin m) : μ {ζ i} ≠ 0 := by
    rw [hμ_atom i]
    exact (ENNReal.ofReal_pos.mpr (hc i)).ne'
  let κ : Fin m → DirichletMeasureSpace μ hμ :=
    fun i ↦ dirichletPointKernel hμ (ζ i) (Or.inr (hμ_ne i))
  have hli : LinearIndependent ℂ κ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    let pj : Polynomial ℂ :=
      ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ i))
    have hpj_self : pj.eval (ζ j) ≠ 0 := by
      dsimp only [pj]
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro i hi
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact hinj.ne (Finset.ne_of_mem_erase hi).symm
    have hpj_other : ∀ i : Fin m, i ≠ j → pj.eval (ζ i) = 0 := by
      intro i hij
      dsimp only [pj]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) ?_
      simp
    have hinner := congrArg (fun x : DirichletMeasureSpace μ hμ ↦
      ⟪x, polyDirichlet hμ pj⟫_ℂ) ha
    rw [inner_zero_left, sum_inner] at hinner
    have hsum_eq : ∑ i : Fin m, ⟪a i • κ i, polyDirichlet hμ pj⟫_ℂ =
        ∑ i : Fin m, starRingEnd ℂ (a i) * pj.eval (ζ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, inner_dirichletPointKernel, dirichletEval_polyDirichlet hμ (hζ i)]
    rw [hsum_eq, Finset.sum_eq_single j (fun i _ hij ↦ by rw [hpj_other i hij, mul_zero])
      (fun h ↦ (h (Finset.mem_univ j)).elim)] at hinner
    have hconj : starRingEnd ℂ (a j) = 0 :=
      (mul_eq_zero.mp hinner).resolve_right hpj_self
    exact (map_eq_zero (starRingEnd ℂ)).mp hconj
  let F : Submodule ℂ (DirichletMeasureSpace μ hμ) := Submodule.span ℂ (Set.range κ)
  let Δ := defectOperator (dirichletShift hμ)
  have hquad (f : DirichletMeasureSpace μ hμ) :
      RCLike.re ⟪f, Δ f⟫_ℂ = ∑ i : Fin m, c i * ‖⟪κ i, f⟫_ℂ‖ ^ 2 := by
    have hμ_int : ∀ (ν : MeasureTheory.Measure ℂ),
        ν = ∑ i : Fin m, ENNReal.ofReal (c i) • Measure.dirac (ζ i) →
        ∫ z, ‖dirichletEval z f.1‖ ^ 2 ∂ν =
          ∫ z, ‖dirichletEval z f.1‖ ^ 2 ∂
            (∑ i : Fin m, ENNReal.ofReal (c i) • Measure.dirac (ζ i)) := by
      rintro ν rfl; rfl
    calc RCLike.re ⟪f, Δ f⟫_ℂ
        = ∫ z, ‖dirichletEval z f.1‖ ^ 2 ∂μ :=
          (re_inner_defectOperator_self (dirichletShift hμ) f).trans
            (norm_dirichletShift_sq_sub hμ f)
      _ = ∫ z, ‖dirichletEval z f.1‖ ^ 2 ∂
            (∑ i : Fin m, ENNReal.ofReal (c i) • Measure.dirac (ζ i)) :=
          hμ_int μ hmeas
      _ = ∑ i : Fin m, c i * ‖⟪κ i, f⟫_ℂ‖ ^ 2 := by
          rw [integral_finset_sum_measure_apply _ _ _ (fun i _ ↦ ?_)]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc i).le,
              smul_eq_mul, inner_dirichletPointKernel]
          · rw [integrable_smul_measure (ENNReal.ofReal_pos.mpr (hc i)).ne'
              ENNReal.ofReal_ne_top]
            exact integrable_dirac (by simp)
  have hΔ_nonneg (x : DirichletMeasureSpace μ hμ) :
      0 ≤ RCLike.re ⟪x, Δ x⟫_ℂ := by
    have h1 := isCompletelyHyperexpansive_dirichletShift hμ 1 le_rfl x
    rw [hyperexpansiveForm_one, neg_apply, inner_neg_right, map_neg,
      Left.neg_nonpos_iff] at h1
    exact h1
  have hker_eq : LinearMap.ker Δ.toLinearMap = Fᗮ := by
    ext f
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
    constructor
    · intro hf u hu
      have h0 : RCLike.re ⟪f, Δ f⟫_ℂ = 0 := by rw [hf, inner_zero_right, map_zero]
      rw [hquad] at h0
      have hall : ∀ i : Fin m, ⟪κ i, f⟫_ℂ = 0 := by
        have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          mul_nonneg (hc i).le (sq_nonneg _)).mp h0
        intro i
        have hi := hsum0 i (Finset.mem_univ i)
        have hsq0 : ‖⟪κ i, f⟫_ℂ‖ ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left (hc i).ne'
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      induction hu using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨i, rfl⟩ := hy
        exact hall i
      | zero => exact inner_zero_left f
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a _ _ hx => rw [inner_smul_left, hx, mul_zero]
    · intro hf
      have hall : ∀ i : Fin m, ⟪κ i, f⟫_ℂ = 0 :=
        fun i ↦ hf (κ i) (Submodule.subset_span ⟨i, rfl⟩)
      have hself : RCLike.re ⟪f, Δ f⟫_ℂ = 0 := by
        rw [hquad]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [inner_zero_right]
      by_contra hne
      set α : ℂ := ⟪y, Δ f⟫_ℂ
      have hα_pos : 0 < Complex.normSq α := Complex.normSq_pos.mpr hne
      have hnonneg (t : ℝ) :
          0 ≤ RCLike.re ⟪((t : ℂ) * α) • y + f, Δ (((t : ℂ) * α) • y + f)⟫_ℂ :=
        hΔ_nonneg _
      have hexp (t : ℝ) :
          RCLike.re ⟪((t : ℂ) * α) • y + f, Δ (((t : ℂ) * α) • y + f)⟫_ℂ =
            (t ^ 2 * Complex.normSq α) * RCLike.re ⟪y, Δ y⟫_ℂ + 2 * t * Complex.normSq α := by
        have hsym : ⟪f, Δ y⟫_ℂ = star α := by
          rw [← inner_conj_symm,
            (isSelfAdjoint_defectOperator (dirichletShift hμ)).isSymmetric.apply_clm]
          rfl
        have hself_c : ⟪f, Δ f⟫_ℂ = 0 := by
          have him : RCLike.im ⟪f, Δ f⟫_ℂ = 0 := by
            have hc := (isSelfAdjoint_defectOperator (dirichletShift hμ)).isSymmetric.apply_clm f f
            rw [← inner_conj_symm] at hc
            exact Complex.conj_eq_iff_im.mp hc
          exact Complex.ext (by simpa using hself) (by simpa using him)
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          hsym, hself_c]
        simp only [add_zero]
        have hconj : starRingEnd ℂ α * α = ((Complex.normSq α : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have h1 : starRingEnd ℂ ((t : ℂ) * α) * ((t : ℂ) * α) =
            (((t ^ 2 * Complex.normSq α : ℝ)) : ℂ) := by
          rw [map_mul, Complex.conj_ofReal]
          calc (t : ℂ) * starRingEnd ℂ α * ((t : ℂ) * α)
              = ((t : ℂ) * (t : ℂ)) * (starRingEnd ℂ α * α) := by ring
            _ = (((t ^ 2 * Complex.normSq α : ℝ)) : ℂ) := by
                rw [hconj]; push_cast; ring
        have h2 : starRingEnd ℂ ((t : ℂ) * α) * α = (((t * Complex.normSq α : ℝ)) : ℂ) := by
          rw [map_mul, Complex.conj_ofReal]
          calc (t : ℂ) * starRingEnd ℂ α * α
              = (t : ℂ) * (starRingEnd ℂ α * α) := by ring
            _ = (((t * Complex.normSq α : ℝ)) : ℂ) := by
                rw [hconj]; push_cast; ring
        have h3 : (t : ℂ) * α * star α = (((t * Complex.normSq α : ℝ)) : ℂ) := by
          rw [mul_assoc, Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq]
          push_cast; ring
        rw [← mul_assoc, h1, h2, h3]
        simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      let R : ℝ := RCLike.re ⟪y, Δ y⟫_ℂ
      have hR : 0 ≤ R := hΔ_nonneg y
      have hbad := hnonneg (-1 / (R + 1))
      rw [hexp] at hbad
      have hR1 : R + 1 ≠ 0 := by positivity
      have halg : ((-1 / (R + 1)) ^ 2 * Complex.normSq α) * R +
          2 * (-1 / (R + 1)) * Complex.normSq α =
          -(R + 2) / (R + 1) ^ 2 * Complex.normSq α := by
        field_simp [hR1]; ring
      rw [halg] at hbad
      have hneg : -(R + 2) / (R + 1) ^ 2 * Complex.normSq α < 0 := by
        rw [neg_div, neg_mul, neg_lt_zero]
        positivity
      linarith
  have hF_fd : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range κ)
  have hF_closed : IsClosed (F : Set (DirichletMeasureSpace μ hμ)) :=
    Submodule.isClosed_of_finiteDimensional F
  have hF_orth_orth : Fᗮᗮ = F := by
    rw [F.orthogonal_orthogonal_eq_closure]
    exact hF_closed.submodule_topologicalClosure_eq
  have hrange_closure : (LinearMap.range Δ.toLinearMap).topologicalClosure = F := by
    have horth_range : (LinearMap.range Δ.toLinearMap)ᗮ = LinearMap.ker Δ.toLinearMap := by
      rw [Δ.orthogonal_range,
        (isSelfAdjoint_defectOperator (dirichletShift hμ)).adjoint_eq]
    rw [← (LinearMap.range Δ.toLinearMap).orthogonal_orthogonal_eq_closure,
      horth_range, hker_eq, hF_orth_orth]
  have hrange_le : LinearMap.range Δ.toLinearMap ≤ F := by
    rw [← hrange_closure]
    exact Submodule.le_topologicalClosure _
  have hrange_fd : FiniteDimensional ℂ (LinearMap.range Δ.toLinearMap) :=
    Submodule.finiteDimensional_of_le hrange_le
  have hrange_eq : LinearMap.range Δ.toLinearMap = F := by
    rw [← hrange_closure]
    exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq.symm
  refine ⟨hrange_fd, ?_⟩
  rw [hrange_eq]
  exact (finrank_span_eq_card hli).trans (Fintype.card_fin m)

/-- **Proposition 2.1 (`\label{l1}`)**: For a finite positive Borel measure `μ` supported on
`Metric.closedBall (0 : ℂ) 1`, the defect operator `Δ_{M_z} = M_z^* M_z - I` on `D(μ)` has finite
rank `k` if and only if `μ = ∑_{i=1}^k c_i δ_{ζ_i}` for some `c_i > 0` and pairwise distinct
`ζ_i ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem finrank_range_defectOperator_dirichletShift_iff {μ : MeasureTheory.Measure ℂ}
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (k : ℕ) :
    (FiniteDimensional ℂ
        (LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap) ∧
      Module.finrank ℂ
        (LinearMap.range (defectOperator (dirichletShift hμ)).toLinearMap) = k) ↔
      ∃ (ζ : Fin k → ℂ) (c : Fin k → ℝ),
        Function.Injective ζ ∧
        (∀ i, ζ i ∈ Metric.closedBall (0 : ℂ) 1) ∧
        (∀ i, 0 < c i) ∧
        μ = ∑ i : Fin k, ENNReal.ofReal (c i) • Measure.dirac (ζ i) := by
  constructor
  · rintro ⟨hfd, hrank⟩
    classical
    let Δ := defectOperator (dirichletShift hμ)
    let _ : Module.Finite ℂ (LinearMap.range Δ.toLinearMap) := hfd
    let ψ : (Fin (k + 1) → ℂ) →ₗ[ℂ] LinearMap.range Δ.toLinearMap :=
      ((Δ.toLinearMap.comp (polyDirichlet hμ)).comp polyOfVec).codRestrict
        (LinearMap.range Δ.toLinearMap) fun v ↦ ⟨polyDirichlet hμ (polyOfVec v), rfl⟩
    have hnot_inj : ¬ Function.Injective ψ := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fin_fun ℂ, hrank] at hle
      omega
    obtain ⟨v, hv_ne, hv0⟩ : ∃ v : Fin (k + 1) → ℂ, v ≠ 0 ∧ ψ v = 0 := by
      by_contra hall
      push Not at hall
      refine hnot_inj ((injective_iff_map_eq_zero ψ).mpr fun v hv ↦ ?_)
      by_contra hvn
      exact hall v hvn hv
    let q : Polynomial ℂ := polyOfVec v
    have hq_ne : q ≠ 0 := polyOfVec_ne_zero hv_ne
    have hΔq : Δ (polyDirichlet hμ q) = 0 := congrArg Subtype.val hv0
    have hint_q : ∫ ζ, ‖q.eval ζ‖ ^ 2 ∂μ = 0 := by
      have h0 : RCLike.re ⟪polyDirichlet hμ q, Δ (polyDirichlet hμ q)⟫_ℂ = 0 := by
        rw [hΔq, inner_zero_right, map_zero]
      rw [re_inner_defectOperator_self, norm_dirichletShift_sq_sub hμ] at h0
      refine (integral_congr_ae ?_).symm.trans h0
      filter_upwards [ae_iff.mpr hμ] with ζ hζ
      rw [dirichletEval_polyDirichlet hμ hζ q]
    have hq_ae_zero : ∀ᵐ ζ ∂μ, q.eval ζ = 0 := by
      have hint_int : MeasureTheory.Integrable (fun ζ : ℂ ↦ ‖q.eval ζ‖ ^ 2) μ := by
        refine (integrable_norm_dirichletEval_sq hμ (polyDirichlet hμ q)).congr ?_
        filter_upwards [ae_iff.mpr hμ] with ζ hζ
        rw [dirichletEval_polyDirichlet hμ hζ q]
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_int).mp hint_q
      filter_upwards [hae] with ζ hζ
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hζ)
    let R : Finset ℂ := q.roots.toFinset
    let S : Finset ℂ := R.filter (fun z ↦ z ∈ Metric.closedBall (0 : ℂ) 1 ∧ μ {z} ≠ 0)
    have hS_compl : μ (S : Set ℂ)ᶜ = 0 := by
      have hsub : (S : Set ℂ)ᶜ ⊆
          (Metric.closedBall (0 : ℂ) 1)ᶜ ∪ (R : Set ℂ)ᶜ ∪
            ⋃ z ∈ R.filter (fun z ↦ μ {z} = 0), ({z} : Set ℂ) := by
        intro z hz
        rw [mem_compl_iff, Finset.mem_coe, Finset.mem_filter] at hz
        simp only [mem_union, mem_compl_iff, Finset.mem_coe, mem_iUnion, exists_prop,
          Finset.mem_filter, mem_singleton_iff]
        by_cases hcb : z ∈ Metric.closedBall (0 : ℂ) 1
        · by_cases hR : z ∈ R
          · right
            refine ⟨z, ⟨hR, ?_⟩, rfl⟩
            by_contra hne
            exact hz ⟨hR, hcb, hne⟩
          · left; right; exact hR
        · left; left; exact hcb
      refine measure_mono_null hsub ?_
      refine measure_union_null (measure_union_null hμ ?_) ?_
      · refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hq_ae_zero)
        simp only [R, mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def, Set.mem_ofPred_eq] at hz ⊢
        exact hz
      · rw [← Finset.set_biUnion_coe, measure_biUnion_null_iff (Finset.countable_toSet _)]
        intro z hz
        rw [Finset.mem_coe, Finset.mem_filter] at hz
        exact hz.2
    have hμ_eq_sum : μ = ∑ z ∈ S, μ {z} • Measure.dirac z := by
      conv_lhs =>
        rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hS_compl),
          restrict_finset_eq_sum_dirac]
    let e : Fin S.card ≃ S := S.equivFin.symm
    let ζS : Fin S.card → ℂ := fun i ↦ (e i).1
    let cS : Fin S.card → ℝ := fun i ↦ (μ {ζS i}).toReal
    have hinjS : Function.Injective ζS := Subtype.val_injective.comp e.injective
    have hζS : ∀ i, ζS i ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro i
      have hei : (e i).1 ∈ R.filter (fun z ↦ z ∈ Metric.closedBall (0 : ℂ) 1 ∧ μ {z} ≠ 0) :=
        (e i).2
      exact (Finset.mem_filter.mp hei).2.1
    have hcS : ∀ i, 0 < cS i := by
      intro i
      have hei : (e i).1 ∈ R.filter (fun z ↦ z ∈ Metric.closedBall (0 : ℂ) 1 ∧ μ {z} ≠ 0) :=
        (e i).2
      exact ENNReal.toReal_pos (Finset.mem_filter.mp hei).2.2 (measure_ne_top μ _)
    have hmeasS : μ = ∑ i : Fin S.card, ENNReal.ofReal (cS i) • Measure.dirac (ζS i) := by
      rw [hμ_eq_sum, ← Finset.sum_coe_sort S, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [cS, ζS]
      rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have hm_eq_k : S.card = k :=
      ((finrank_range_defectOperator_of_atomic hμ ζS cS hinjS hζS hcS hmeasS).2).symm.trans hrank
    let eCast : Fin k ≃ S := (finCongr hm_eq_k.symm).trans e
    have hsum_cast :
        (∑ i : Fin k, ENNReal.ofReal (cS ((finCongr hm_eq_k.symm) i)) •
          Measure.dirac (ζS ((finCongr hm_eq_k.symm) i))) =
        ∑ i : Fin S.card, ENNReal.ofReal (cS i) • Measure.dirac (ζS i) :=
      (finCongr hm_eq_k.symm).sum_comp
        fun i ↦ ENNReal.ofReal (cS i) • Measure.dirac (ζS i)
    exact ⟨fun i ↦ (eCast i).1, fun i ↦ (μ {(eCast i).1}).toReal,
      Subtype.val_injective.comp eCast.injective,
      fun i ↦ hζS ((finCongr hm_eq_k.symm) i),
      fun i ↦ hcS ((finCongr hm_eq_k.symm) i),
      hmeasS.trans hsum_cast.symm⟩
  · rintro ⟨ζ, c, hinj, hζ, hc, hmeas⟩
    exact finrank_range_defectOperator_of_atomic hμ ζ c hinj hζ hc hmeas

end Proposition21

end Papers.arxiv_2405_14694

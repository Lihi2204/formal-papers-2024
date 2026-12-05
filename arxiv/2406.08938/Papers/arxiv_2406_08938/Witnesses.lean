module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_08938.ConvergenceRates
public import Papers.arxiv_2406_08938.EnergyHessians
public import Papers.arxiv_2406_08938.GaussianSchemes
public import Papers.arxiv_2406_08938.ProximalGradient
public import Papers.arxiv_2406_08938.WassersteinDistGrad
public import Papers.arxiv_2406_08938.WassersteinHessian

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Non-Degenerate Joint Domain Witnesses (`arXiv:2406.08938`)

Explicit, non-degenerate joint domain witnesses verifying simultaneous satisfiability of all
hypotheses and non-vacuous conclusions across the paper's main theorems:

* `Papers.«arxiv-2406.08938».prop_bound_md_witness`: Mirror descent convergence (`prop:bound_md`)
  along the genuine non-Dirac Gaussian trajectory `N(0, (1/4)^k)`.
* `Papers.«arxiv-2406.08938».prop_bound_pgd_witness`: Preconditioned Wasserstein gradient descent
  convergence (`prop:bound_pgd`) along `N(0, (1/4)^k)`.
* `Papers.«arxiv-2406.08938».prop_equivalence_schemes_witness`: Forward–Backward / Proximal
  Gradient scheme equivalence (`prop:equivalence_schemes`) on `N(0, 1)` with quadratic
  potential regularizer.
* `Papers.«arxiv-2406.08938».prop_cv_prox_grad_witness`: Global proximal-gradient and
  forward–backward convergence (`prop:cv_prox_grad`) along the Gaussian trajectory
  `N((1 - 3⁻ᵏ) / 2, (1/9)^k)`.
* `Papers.«arxiv-2406.08938».lemma_pushforward_ac_witness`: Pushforward absolute continuity
  preservation (`lemma:pushforward_ac`) on `N(0, 1)`.
* `Papers.«arxiv-2406.08938».prop_relative_smoothness_f_to_H_witness`: Relative smoothness of
  `F = V + H` wrt `H` and its NEM specialization (`prop:relative_smoothness_f_to_H`) on
  nondegenerate 1D Gaussians.
* `Papers.«arxiv-2406.08938».hasAccFreeHessianAt_of_closedForm_witness`: Closed-form
  acceleration-free Wasserstein Hessian (`prop:hessian`, `hasAccFreeHessianAt_of_closedForm`) on
  `N(0, 1)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal Gradient InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section SharedRealGaussianAndQuadratic

/-- Finite second moment of any 1D Gaussian `gaussianReal m v`. -/
theorem hasFiniteMoment_gaussianReal (m : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment 2 (gaussianReal m v) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) (0 : ℝ)]
  have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (aestronglyMeasurable_id : AEStronglyMeasurable id (gaussianReal m v))).1
    (memLp_id_gaussianReal (μ := m) (v := v) 2).eLpNorm_lt_top
  simpa only [ENNReal.coe_toReal, NNReal.coe_ofNat, ENNReal.toReal_ofNat, ENNReal.rpow_two,
    eNorm_eq_nnNorm, edist_zero_left, id_eq] using h2.ne

/-- One-dimensional Gaussian `gaussianReal m v` viewed in `WassersteinSpace 2 ℝ`. -/
@[expose] def gaussianRealWasserstein (m : ℝ) (v : ℝ≥0) : WassersteinSpace 2 ℝ :=
  WassersteinSpace.mk (gaussianReal m v).toProbabilityMeasure
    ((Measure.coe_toProbabilityMeasure (gaussianReal m v)).symm ▸
      hasFiniteMoment_gaussianReal m v)

/-- Underlying measure of `gaussianRealWasserstein m v` is `gaussianReal m v`. -/
@[simp]
theorem coe_gaussianRealWasserstein (m : ℝ) (v : ℝ≥0) :
    ((gaussianRealWasserstein m v : ProbabilityMeasure ℝ) : Measure ℝ) = gaussianReal m v := by
  rw [gaussianRealWasserstein, WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure]

/-- Dirac mass at `a : ℝ` in `WassersteinSpace 2 ℝ`. -/
@[expose] def diracWasserstein (a : ℝ) : WassersteinSpace 2 ℝ :=
  WassersteinSpace.mk (MeasureTheory.diracProba a) <| by
    have heq : ((MeasureTheory.diracProba a : ProbabilityMeasure ℝ) : Measure ℝ) =
        Measure.dirac a :=
      Measure.ext fun s hs ↦
        (MeasureTheory.diracProba_toMeasure_apply' a hs).trans (Measure.dirac_apply' a hs).symm
    exact heq.symm ▸ TauCeti.hasFiniteMoment_dirac 2 a

/-- Underlying measure of `diracWasserstein a` is `Measure.dirac a`. -/
@[simp]
theorem coe_diracWasserstein (a : ℝ) :
    ((diracWasserstein a : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac a := by
  rw [diracWasserstein, WassersteinSpace.coe_mk]
  ext s hs
  exact (MeasureTheory.diracProba_toMeasure_apply' a hs).trans (Measure.dirac_apply' a hs).symm

/-- Constant map `x ↦ a` in `Lp ℝ 2 η`. -/
@[expose] def constLp (η : WassersteinSpace 2 ℝ) (a : ℝ) :
    Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ) :=
  (memLp_const (p := 2) (μ := ((η : ProbabilityMeasure ℝ) : Measure ℝ)) a).toLp (fun _ ↦ a)

private lemma constLp_ae_eq (η : WassersteinSpace 2 ℝ) (a : ℝ) :
    (constLp η a : ℝ → ℝ) =ᵐ[((η : ProbabilityMeasure ℝ) : Measure ℝ)] fun _ ↦ a :=
  (memLp_const (p := 2) (μ := ((η : ProbabilityMeasure ℝ) : Measure ℝ)) a).coeFn_toLp

private lemma constLp_zero_eq (η : WassersteinSpace 2 ℝ) :
    constLp η 0 = 0 := by
  apply Lp.ext
  filter_upwards [constLp_ae_eq η 0, Lp.coeFn_zero ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ)]
    with x h1 h2
  rw [h1, h2, Pi.zero_apply]

private lemma norm_sq_constLp (η : WassersteinSpace 2 ℝ) (a : ℝ) :
    ‖constLp η a‖ ^ 2 = a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ ⟪constLp η a x, constLp η a x⟫_ℝ) =ᵐ[((η : ProbabilityMeasure ℝ) :
      Measure ℝ)] fun _ ↦ a ^ 2 :=
    (constLp_ae_eq η a).mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial]; ring
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma pushforwardMeasure_constLp (η : WassersteinSpace 2 ℝ) (a : ℝ) :
    pushforwardMeasure η (constLp η a) = diracWasserstein a := by
  apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [coe_pushforwardMeasure, Measure.map_congr (constLp_ae_eq η a), Measure.map_const,
    measure_univ, one_smul, coe_diracWasserstein]

private lemma pushforwardMeasure_smul_idLp_add_smul_constLp
    (m a b : ℝ) (v : ℝ≥0) :
    pushforwardMeasure (gaussianRealWasserstein m v)
        (b • idLp (gaussianRealWasserstein m v) +
          a • constLp (gaussianRealWasserstein m v) 1) =
      gaussianRealWasserstein (a + b * m) (NNReal.mk (b ^ 2) (sq_nonneg b) * v) := by
  let η := gaussianRealWasserstein m v
  have hae : (⇑(b • idLp η + a • constLp η 1) : ℝ → ℝ) =ᵐ[((η : ProbabilityMeasure ℝ) :
      Measure ℝ)] fun x ↦ a + b * x := by
    filter_upwards [Lp.coeFn_add (b • idLp η) (a • constLp η 1), Lp.coeFn_smul b (idLp η),
      idLp_ae_eq η, Lp.coeFn_smul a (constLp η 1), constLp_ae_eq η 1] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, id_eq, smul_eq_mul, h4, Pi.smul_apply, h5,
      smul_eq_mul, mul_one]
    ring
  apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [coe_pushforwardMeasure, Measure.map_congr hae, coe_gaussianRealWasserstein,
    coe_gaussianRealWasserstein, TauCeti.Probability.gaussianReal_map_const_add_const_mul]

private lemma pushforwardMeasure_smul_idLp_add_smul_constLp_of_eq {η : WassersteinSpace 2 ℝ}
    {m a b : ℝ} {v : ℝ≥0} (hη : η = gaussianRealWasserstein m v) :
    pushforwardMeasure η (b • idLp η + a • constLp η 1) =
      gaussianRealWasserstein (a + b * m) (NNReal.mk (b ^ 2) (sq_nonneg b) * v) := by
  subst hη
  exact pushforwardMeasure_smul_idLp_add_smul_constLp m a b v

private lemma compLp_constLp {η : WassersteinSpace 2 ℝ}
    (S : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ)) (a : ℝ) :
    compLp η S (constLp (pushforwardMeasure η S) a) = constLp η a := by
  apply Lp.ext
  have hmp := (measurePreserving_mk_pushforward S).quasiMeasurePreserving
  filter_upwards [compLp_ae_eq η S (constLp (pushforwardMeasure η S) a),
    hmp.ae_eq_comp (constLp_ae_eq (pushforwardMeasure η S) a), constLp_ae_eq η a,
    (Lp.aestronglyMeasurable S).aemeasurable.ae_eq_mk] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx4, hx2, hx3]

private lemma compLp_idLp_eq' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {η : WassersteinSpace 2 E} (S : Lp E 2 ((η : ProbabilityMeasure E) : Measure E)) :
    compLp η S (idLp (pushforwardMeasure η S)) = S := by
  apply Lp.ext
  have hmp := (measurePreserving_mk_pushforward S).quasiMeasurePreserving
  filter_upwards [compLp_ae_eq η S (idLp (pushforwardMeasure η S)),
    hmp.ae_eq_comp (idLp_ae_eq (pushforwardMeasure η S)),
    (Lp.aestronglyMeasurable S).aemeasurable.ae_eq_mk] with x hx1 hx2 hx3
  simp only [Function.comp_apply, id_eq] at hx2
  rw [hx1, hx3, hx2, ← hx3]

private lemma norm_sq_idLp_gaussianRealWasserstein (m : ℝ) (v : ℝ≥0) :
    ‖idLp (gaussianRealWasserstein m v)‖ ^ 2 = (v : ℝ) + m ^ 2 := by
  let η := gaussianRealWasserstein m v
  have hx_mem := memLp_id_gaussianReal (μ := m) (v := v) 2
  have hsq : ‖idLp η‖ ^ 2 = ∫ x : ℝ, x ^ 2 ∂(gaussianReal m v) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun x ↦ ⟪idLp η x, idLp η x⟫_ℝ) =ᵐ[((η : ProbabilityMeasure ℝ) : Measure ℝ)]
        fun x ↦ x ^ 2 :=
      (idLp_ae_eq η).mono fun x hx ↦ by
        dsimp only; rw [hx, id_eq, RCLike.inner_apply, conj_trivial]; ring
    rw [integral_congr_ae hae, coe_gaussianRealWasserstein]
  have hvar : Var[id; gaussianReal m v] = (v : ℝ) := variance_id_gaussianReal
  rw [variance_eq_sub hx_mem] at hvar
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
  linarith

private lemma eq_constLp_of_pushforwardMeasure_eq_dirac (η : WassersteinSpace 2 ℝ) (a : ℝ)
    {T : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ)}
    (hT : pushforwardMeasure η T = diracWasserstein a) :
    T = constLp η a := by
  have hmeas : MeasurableSet (({a} : Set ℝ)ᶜ) := (isClosed_singleton (x := a)).measurableSet.compl
  have hmap_zero : ((η : ProbabilityMeasure ℝ) : Measure ℝ).map T ({a}ᶜ) = 0 := by
    rw [← coe_pushforwardMeasure η T, hT, coe_diracWasserstein,
      Measure.dirac_apply' a hmeas, Set.indicator_of_notMem (by simp)]
  have hpre : ((η : ProbabilityMeasure ℝ) : Measure ℝ) (T ⁻¹' ({a}ᶜ)) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable (Lp.aestronglyMeasurable T).aemeasurable hmeas]
    exact hmap_zero
  have hae : (T : ℝ → ℝ) =ᵐ[((η : ProbabilityMeasure ℝ) : Measure ℝ)] fun _ ↦ a := by
    rw [Filter.EventuallyEq, ae_iff]
    exact hpre
  apply Lp.ext
  filter_upwards [hae, constLp_ae_eq η a] with x hx1 hx2
  exact hx1.trans hx2.symm

private lemma idLp_diracWasserstein_zero : idLp (diracWasserstein 0) = 0 := by
  apply Lp.ext
  have h0_ae : ∀ᵐ x ∂((diracWasserstein 0 : ProbabilityMeasure ℝ) : Measure ℝ), x = (0 : ℝ) := by
    rw [ae_iff, coe_diracWasserstein]
    have hset : {x : ℝ | ¬x = 0} = ({(0 : ℝ)} : Set ℝ)ᶜ := by ext x; simp
    rw [hset, Measure.dirac_apply' (0 : ℝ)
      (isClosed_singleton (x := (0 : ℝ))).measurableSet.compl, Set.indicator_of_notMem (by simp)]
  filter_upwards [idLp_ae_eq (diracWasserstein 0),
    Lp.coeFn_zero ℝ 2 ((diracWasserstein 0 : ProbabilityMeasure ℝ) : Measure ℝ),
    h0_ae] with x h1 h2 hx
  rw [h1, id_eq, h2, Pi.zero_apply, hx]

/-- Quadratic second-moment energy `halfNormSqEnergy η = (1 / 2) * ∫ ‖x‖^2 dη`. -/
@[expose] def halfNormSqEnergy {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (η : WassersteinSpace 2 E) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂((η : ProbabilityMeasure E) : Measure E)

/-- Definitional formula for `halfNormSqEnergy`. -/
theorem halfNormSqEnergy_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (η : WassersteinSpace 2 E) :
    halfNormSqEnergy η = (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂((η : ProbabilityMeasure E) : Measure E) :=
  rfl

private lemma halfNormSqEnergy_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (η : WassersteinSpace 2 E) : 0 ≤ halfNormSqEnergy η := by
  rw [halfNormSqEnergy_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

section QuadraticCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma pullbackReal_halfNormSqEnergy_const (c : ℝ) (μ : WassersteinSpace 2 E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    pullbackReal (fun η ↦ c * halfNormSqEnergy η) μ T = c * ((1 / 2 : ℝ) * ‖T‖ ^ 2) := by
  rw [pullbackReal_apply, halfNormSqEnergy_def, coe_pushforwardMeasure,
    integral_map (f := fun x : E ↦ ‖x‖ ^ 2) (Lp.aestronglyMeasurable T).aemeasurable (by fun_prop)]
  congr 2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact (integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (T x))).symm

private lemma pullbackReal_halfNormSqEnergy (μ : WassersteinSpace 2 E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    pullbackReal halfNormSqEnergy μ T = (1 / 2 : ℝ) * ‖T‖ ^ 2 := by
  simpa only [one_mul] using pullbackReal_halfNormSqEnergy_const 1 μ T

private lemma halfNormSqEnergy_diracWassersteinZero :
    halfNormSqEnergy diracWassersteinZero = 0 := by
  have hν_eq : diracWassersteinZero = diracWasserstein 0 := by
    apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [coe_diracWassersteinZero, coe_diracWasserstein]
  have h := pullbackReal_halfNormSqEnergy diracWassersteinZero (idLp diracWassersteinZero)
  rw [pullbackReal_apply, pushforwardMeasure_idLp, hν_eq, idLp_diracWasserstein_zero,
    norm_zero] at h
  rw [hν_eq, h]
  ring

private lemma hasGateauxDerivAt_halfNormSqEnergy_const (c : ℝ) (μ : WassersteinSpace 2 E)
    (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    HasGateauxDerivAt (pullbackReal (fun η ↦ c * halfNormSqEnergy η) μ)
      (innerSL ℝ (c • S)) S := fun v ↦ by
  have hquad : ∀ t : ℝ,
      pullbackReal (fun η ↦ c * halfNormSqEnergy η) μ (S + t • v) =
        c * ((1 / 2 : ℝ) * ‖S‖ ^ 2) + t * ⟪c • S, v⟫_ℝ +
          t ^ 2 * (c * ((1 / 2 : ℝ) * ‖v‖ ^ 2)) := fun t ↦ by
    rw [pullbackReal_halfNormSqEnergy_const, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_right, real_inner_smul_left]
    ring
  change HasDerivAt (fun t : ℝ ↦ pullbackReal (fun η ↦ c * halfNormSqEnergy η) μ (S + t • v))
    ((innerSL ℝ (c • S)) v) 0
  rw [funext hquad, innerSL_apply_apply]
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const ⟪c • S, v⟫_ℝ).const_add
    (c * ((1 / 2 : ℝ) * ‖S‖ ^ 2))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (c * ((1 / 2 : ℝ) * ‖v‖ ^ 2)))
  exact hd.congr_deriv (by simp)

private lemma hasGateauxDerivAt_halfNormSqEnergy (μ : WassersteinSpace 2 E)
    (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    HasGateauxDerivAt (pullbackReal halfNormSqEnergy μ) (innerSL ℝ S) S := by
  simpa only [one_mul, one_smul] using hasGateauxDerivAt_halfNormSqEnergy_const 1 μ S

private lemma gateauxGrad_pullbackReal_halfNormSqEnergy_const (c : ℝ)
    (μ : WassersteinSpace 2 E) (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    gateauxGrad (pullbackReal (fun η ↦ c * halfNormSqEnergy η) μ) S = c • S :=
  gateauxGrad_eq_of_hasGateauxDerivAt (hasGateauxDerivAt_halfNormSqEnergy_const c μ S)

private lemma gateauxGrad_pullbackReal_halfNormSqEnergy
    (μ : WassersteinSpace 2 E) (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    gateauxGrad (pullbackReal halfNormSqEnergy μ) S = S :=
  gateauxGrad_eq_of_hasGateauxDerivAt (hasGateauxDerivAt_halfNormSqEnergy μ S)

private lemma gateauxBregmanDiv_pullbackReal_halfNormSqEnergy_const (c : ℝ)
    (μ : WassersteinSpace 2 E) (T S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    gateauxBregmanDiv (pullbackReal (fun η ↦ c * halfNormSqEnergy η) μ) T S =
      c * ((1 / 2 : ℝ) * ‖T - S‖ ^ 2) := by
  rw [gateauxBregmanDiv_def, pullbackReal_halfNormSqEnergy_const,
    pullbackReal_halfNormSqEnergy_const, gateauxGrad_pullbackReal_halfNormSqEnergy_const,
    norm_sub_sq_real, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm T S]
  ring

private lemma gateauxBregmanDiv_pullbackReal_halfNormSqEnergy
    (μ : WassersteinSpace 2 E) (T S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    gateauxBregmanDiv (pullbackReal halfNormSqEnergy μ) T S = (1 / 2 : ℝ) * ‖T - S‖ ^ 2 := by
  simpa only [one_mul] using gateauxBregmanDiv_pullbackReal_halfNormSqEnergy_const 1 μ T S

private lemma convexOn_pullbackReal_halfNormSqEnergy_const {c : ℝ} (hc : 0 ≤ c)
    (μ : WassersteinSpace 2 E) :
    ConvexOn ℝ Set.univ (pullbackReal (fun η ↦ c * halfNormSqEnergy η) μ) := by
  refine (convexOn_iff_gateauxBregmanDiv_nonneg fun T ↦
    (hasGateauxDerivAt_halfNormSqEnergy_const c μ T).gateauxDifferentiableAt).2 fun T S ↦ ?_
  rw [gateauxBregmanDiv_pullbackReal_halfNormSqEnergy_const]
  positivity

private lemma convexOn_pullbackReal_halfNormSqEnergy (μ : WassersteinSpace 2 E) :
    ConvexOn ℝ Set.univ (pullbackReal halfNormSqEnergy μ) := by
  simpa only [one_mul] using convexOn_pullbackReal_halfNormSqEnergy_const zero_le_one μ

private lemma hasTangentWassersteinGradAt_halfNormSqEnergy (ρ : WassersteinSpace 2 E) :
    HasTangentWassersteinGradAt (fun η ↦ (halfNormSqEnergy η : EReal)) ρ (idLp ρ) := by
  refine ⟨hasWassersteinGradAt_iff_littleO.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
    fun ε hε ↦ ?_⟩, idLp_mem_wassersteinTangentSpace ρ⟩
  filter_upwards [Metric.ball_mem_nhds ρ (by positivity : 0 < 2 * ε)] with ν hν
  rw [Metric.mem_ball, dist_comm] at hν
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun γ hγ ↦ ?_⟩
  simp only [EReal.toReal_coe]
  have h1_mem : MemLp (fun z : E × E ↦ z.1) 2 γ :=
    ρ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst
  have h2_mem : MemLp (fun z : E × E ↦ z.2) 2 γ :=
    ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_snd
  have hg_ae : (fun z : E × E ↦ ⟪(idLp ρ) z.1, z.2 - z.1⟫_ℝ) =ᵐ[γ]
      fun z : E × E ↦ ⟪z.1, z.2 - z.1⟫_ℝ := by
    filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
      (idLp_ae_eq ρ)] with z hz
    simp only [Function.comp_apply, id_eq] at hz
    rw [hz]
  have h1_sq : Integrable (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.1‖ ^ 2) γ :=
    ((memLp_two_iff_integrable_sq_norm h1_mem.aestronglyMeasurable).1 h1_mem).const_mul _
  have h2_sq : Integrable (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2) γ :=
    ((memLp_two_iff_integrable_sq_norm h2_mem.aestronglyMeasurable).1 h2_mem).const_mul _
  have hint_in : Integrable (fun z : E × E ↦ ⟪z.1, z.2 - z.1⟫_ℝ) γ := by
    have hdiff := h2_mem.sub h1_mem
    have h1 := (memLp_two_iff_integrable_sq_norm h1_mem.aestronglyMeasurable).1 h1_mem
    have h2 := (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).1 hdiff
    refine (h1.add h2).mono' (h1_mem.aestronglyMeasurable.inner hdiff.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
    nlinarith [abs_real_inner_le_norm z.1 (z.2 - z.1), sq_nonneg (‖z.1‖ - ‖z.2 - z.1‖)]
  have hν_eq : halfNormSqEnergy ν = ∫ z : E × E, (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ∂γ := by
    rw [halfNormSqEnergy_def, ← integral_const_mul]
    exact (hγ.toIsCoupling.integral_comp_snd
      ((continuous_norm.pow 2).const_mul (1 / 2 : ℝ)).aestronglyMeasurable).symm
  have hρ_eq : halfNormSqEnergy ρ = ∫ z : E × E, (1 / 2 : ℝ) * ‖z.1‖ ^ 2 ∂γ := by
    rw [halfNormSqEnergy_def, ← integral_const_mul]
    exact (hγ.toIsCoupling.integral_comp_fst
      ((continuous_norm.pow 2).const_mul (1 / 2 : ℝ)).aestronglyMeasurable).symm
  have hpt : ∀ z : E × E, (1 / 2 : ℝ) * ‖z.2‖ ^ 2 - (1 / 2 : ℝ) * ‖z.1‖ ^ 2 -
      ⟪z.1, z.2 - z.1⟫_ℝ = (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 := fun z ↦ by
    have h := norm_sub_sq_real z.1 z.2
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [h]
  have hsub1 := integral_sub h2_sq h1_sq
  have hsub2 := integral_sub (h2_sq.sub h1_sq) hint_in
  dsimp only [Pi.sub_apply] at hsub1 hsub2
  have hval : halfNormSqEnergy ν - halfNormSqEnergy ρ -
      ∫ z, ⟪(idLp ρ) z.1, z.2 - z.1⟫_ℝ ∂γ = (1 / 2 : ℝ) * dist ρ ν ^ 2 := by
    rw [integral_congr_ae hg_ae, hν_eq, hρ_eq, ← hsub1, ← hsub2, integral_congr_ae (.of_forall hpt),
      integral_const_mul, ← TauCeti.WassersteinSpace.dist_sq_eq_integral hγ]
  rw [hval, abs_of_nonneg (by positivity)]
  nlinarith [dist_nonneg (x := ρ) (y := ν)]

private lemma hasTangentWassersteinGradAt_halfNormSqEnergy_const (c : ℝ)
    (ρ : WassersteinSpace 2 E) :
    HasTangentWassersteinGradAt (fun η ↦ ((c * halfNormSqEnergy η : ℝ) : EReal)) ρ
      (c • idLp ρ) := by
  have h := (hasTangentWassersteinGradAt_halfNormSqEnergy ρ).smul_sub (c + 1)
    (hasTangentWassersteinGradAt_halfNormSqEnergy ρ)
  have hfun : (fun η : WassersteinSpace 2 E ↦ (((c + 1) * halfNormSqEnergy η -
      halfNormSqEnergy η : ℝ) : EReal)) =
      fun η ↦ ((c * halfNormSqEnergy η : ℝ) : EReal) := by
    ext η; congr 1; ring
  have hgrad : (c + 1) • idLp ρ - idLp ρ = c • idLp ρ := by module
  rwa [hfun, hgrad] at h

private lemma map_smul_absolutelyContinuous {c : ℝ} (hc : c ≠ 0) {μ : Measure E}
    (hμ : μ ≪ volume) :
    μ.map (fun x : E ↦ c • x) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN_vol ↦ ?_
  have hm : Measurable (fun x : E ↦ c • x) := (continuous_const.smul continuous_id).measurable
  rw [Measure.map_apply hm hN_meas]
  let L : E →ₗ[ℝ] E := c⁻¹ • LinearMap.id
  have hpre : (fun x : E ↦ c • x) ⁻¹' N = L '' N := by
    ext x; constructor
    · intro hx; exact ⟨c • x, hx, by simp [L, hc]⟩
    · rintro ⟨y, hy, rfl⟩; simpa [L, hc] using hy
  have himg_vol : volume (L '' N) = 0 := by
    rw [Measure.addHaar_image_linearMap volume L N, hN_vol, mul_zero]
  exact hμ (hpre ▸ himg_vol)

private lemma satisfiesBregmanTriangle_halfNormSqEnergy_const {c : ℝ} (hc : c ≠ 0) :
    SatisfiesBregmanTriangle (E := E)
      (fun η ↦ pullbackReal (fun ρ ↦ c * halfNormSqEnergy ρ) η) := by
  refine satisfiesBregmanTriangle_of_pushforwardCompatible
    (fun ρ ↦ c * halfNormSqEnergy ρ) (fun _ x ↦ c • x) fun ρ hρ_ac ↦ ?_
  refine ⟨c • idLp ρ, hasTangentWassersteinGradAt_halfNormSqEnergy_const c ρ, ?_,
    (continuous_const.smul continuous_id).measurable, ?_,
    map_smul_absolutelyContinuous hc hρ_ac⟩
  · filter_upwards [Lp.coeFn_smul c (idLp ρ), idLp_ae_eq ρ] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, id_eq]
  · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨c⁻¹ • y, by simp [hc]⟩⟩
    have h := congrArg (c⁻¹ • ·) hxy
    simpa [hc] using h

private lemma satisfiesBregmanTriangle_halfNormSqEnergy :
    SatisfiesBregmanTriangle (E := E) (fun η ↦ pullbackReal halfNormSqEnergy η) := by
  simpa only [one_mul] using satisfiesBregmanTriangle_halfNormSqEnergy_const (E := E) one_ne_zero

end QuadraticCalculus

private lemma halfNormSqEnergy_gaussianRealWasserstein (m : ℝ) (v : ℝ≥0) :
    halfNormSqEnergy (gaussianRealWasserstein m v) = (1 / 2 : ℝ) * ((v : ℝ) + m ^ 2) := by
  have h := pullbackReal_halfNormSqEnergy (gaussianRealWasserstein m v)
    (idLp (gaussianRealWasserstein m v))
  rw [pullbackReal_apply, pushforwardMeasure_idLp, norm_sq_idLp_gaussianRealWasserstein] at h
  exact h

end SharedRealGaussianAndQuadratic

section MirrorAndPGDWitnesses

/-- **Witness 1 (`prop:bound_md`)**: non-degenerate joint domain witness on 1D non-Dirac Gaussians
`μ k = N(0, (1/4)^k)`, `F(η) = (1/2) ∫ x^2 dη`, `φ_raw(η) = ∫ x^2 dη`, `ν = δ₀`, `L = 1/2`,
`τ = 1`, `α = 1/2`, verifying all hypotheses of `prop_bound_md`, all three conclusion bounds,
and non-trivial optimality gap `0 < F(μ 0) - F(δ₀)` and `0 < W_{φ_raw}(δ₀, μ 0)`. -/
theorem prop_bound_md_witness :
    let F : WassersteinSpace 2 ℝ → ℝ := halfNormSqEnergy
    let φ_raw : WassersteinSpace 2 ℝ → ℝ := fun η ↦ (2 : ℝ) * halfNormSqEnergy η
    let G : WassersteinSpace 2 ℝ → ℝ → ℝ := fun _ x ↦ (2 : ℝ) * x
    let μ : ℕ → WassersteinSpace 2 ℝ := fun k ↦ gaussianRealWasserstein 0 ((1 / 4 : ℝ≥0) ^ k)
    let ν : WassersteinSpace 2 ℝ := diracWassersteinZero
    let T_step : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) :=
      fun k ↦ (1 / 2 : ℝ) • idLp (μ k)
    let τ : ℝ := 1
    let α : ℝ := 1 / 2
    (∀ k : ℕ, μ (k + 1) = pushforwardMeasure (μ k) (T_step k)) ∧
    (∀ k : ℕ, ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume) ∧
    0 < bregmanOptimalCost φ_raw G ν (μ 0) ∧
    0 < F (μ 0) - F ν ∧
    (∀ k : ℕ, 1 ≤ k →
      F (μ k) - F ν ≤ ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw G ν (μ 0)) ∧
    (∀ k : ℕ, 1 ≤ k →
      F (μ k) - F ν ≤ (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw G ν (μ 0) ∧
      (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw G ν (μ 0) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw G ν (μ 0)) ∧
    (∀ k : ℕ, bregmanOptimalCost φ_raw G ν (μ k) ≤
      (1 - τ * α) ^ k * bregmanOptimalCost φ_raw G ν (μ 0)) := by
  intro F φ_raw G μ ν T_step τ α
  let T_opt : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) := fun _ ↦ 0
  let gF : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) := fun k ↦ idLp (μ k)
  let gφ : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) :=
    fun k ↦ (2 : ℝ) • idLp (μ k)
  let L : ℝ := 1 / 2
  obtain ⟨hL, hτ, hτL, hα, hα_pos, hτα⟩ :
      0 < L ∧ 0 < τ ∧ τ ≤ 1 / L ∧ 0 ≤ α ∧ 0 < α ∧ τ * α < 1 := by norm_num [L, τ, α]
  have hμ_succ : ∀ k : ℕ, μ (k + 1) = pushforwardMeasure (μ k) (T_step k) := fun k ↦ by
    have h0 : (0 : ℝ) • constLp (μ k) 1 = 0 := zero_smul ℝ _
    have hpush := pushforwardMeasure_smul_idLp_add_smul_constLp 0 0 (1 / 2) ((1 / 4 : ℝ≥0) ^ k)
    have hvar : NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * ((1 / 4 : ℝ≥0) ^ k) =
        (1 / 4 : ℝ≥0) ^ (k + 1) := by
      ext; simp [pow_succ']; norm_num
    rw [hvar] at hpush
    simpa only [μ, T_step, h0, add_zero, mul_zero] using hpush.symm
  have hμ_ac : ∀ k : ℕ, ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume := fun k ↦ by
    rw [coe_gaussianRealWasserstein]
    exact gaussianReal_absolutelyContinuous 0 (pow_ne_zero k (by norm_num))
  have hgφ : ∀ k : ℕ, HasTangentWassersteinGradAt (fun η ↦ (φ_raw η : EReal)) (μ k) (gφ k) :=
    fun k ↦ hasTangentWassersteinGradAt_halfNormSqEnergy_const 2 (μ k)
  have hG_ae : ∀ k : ℕ,
      (G (μ k) : ℝ → ℝ) =ᵐ[((μ k : ProbabilityMeasure ℝ) : Measure ℝ)] (gφ k : ℝ → ℝ) :=
    fun k ↦ by
      filter_upwards [Lp.coeFn_smul (2 : ℝ) (idLp (μ k)), idLp_ae_eq (μ k)] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, id_eq, smul_eq_mul]
  have hG_meas : ∀ k : ℕ, Measurable (G (μ k)) :=
    fun _ ↦ (continuous_const.mul continuous_id).measurable
  have hG_bij : ∀ k : ℕ, Function.Bijective (G (μ k)) := fun _ ↦
    ⟨fun x y hxy ↦ by dsimp only [G] at hxy; linarith,
      fun y ↦ ⟨(1 / 2 : ℝ) * y, by dsimp only [G]; ring⟩⟩
  have hG_ac : ∀ k : ℕ, (((μ k : ProbabilityMeasure ℝ) : Measure ℝ).map (G (μ k))) ≪ volume :=
    fun k ↦ map_smul_absolutelyContinuous (two_ne_zero' ℝ) (hμ_ac k)
  have htri : SatisfiesBregmanTriangle (fun η ↦ pullbackReal φ_raw η) :=
    satisfiesBregmanTriangle_halfNormSqEnergy_const (E := ℝ) (two_ne_zero' ℝ)
  have hφ_conv : ∀ k : ℕ, ConvexOn ℝ Set.univ (pullbackReal φ_raw (μ k)) :=
    fun k ↦ convexOn_pullbackReal_halfNormSqEnergy_const (by norm_num) (μ k)
  have hφ_diff : ∀ k : ℕ, ∀ T : Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ),
      GateauxDifferentiableAt ℝ (pullbackReal φ_raw (μ k)) T := fun k T ↦
    (hasGateauxDerivAt_halfNormSqEnergy_const 2 (μ k) T).gateauxDifferentiableAt
  have hgF : ∀ k : ℕ, HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) (μ k) (gF k) :=
    fun k ↦ hasTangentWassersteinGradAt_halfNormSqEnergy (μ k)
  have hmin : ∀ k : ℕ, IsMinOn (fun T ↦ gateauxBregmanDiv (pullbackReal φ_raw (μ k)) T
      (idLp (μ k)) + τ * ⟪gF k, T - idLp (μ k)⟫_ℝ) Set.univ (T_step k) := fun k ↦ by
    rw [md_first_order_iff (hφ_conv k) (hφ_diff k) (gF k) τ (T_step k),
      gateauxGrad_pullbackReal_halfNormSqEnergy_const,
      gateauxGrad_pullbackReal_halfNormSqEnergy_const]
    dsimp only [T_step, gF, τ]
    module
  have hsmooth : ∀ k : ℕ, IsRelSmoothAlongCurve L F φ_raw (μ k) (idLp (μ k)) (T_step k) :=
    fun k s _ t _ ↦ by
      dsimp only [F, φ_raw, L]
      rw [gateauxBregmanDiv_pullbackReal_halfNormSqEnergy,
        gateauxBregmanDiv_pullbackReal_halfNormSqEnergy_const 2]
      linarith
  have hν_eq : ν = diracWasserstein 0 := by
    apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [coe_diracWassersteinZero, coe_diracWasserstein]
  have hT_opt : ∀ k : ℕ, IsBregmanTransportMin (fun η ↦ pullbackReal φ_raw η) (μ k) ν (T_opt k) :=
    fun k ↦ by
      have h0_push : pushforwardMeasure (μ k) (T_opt k) = ν := by
        rw [hν_eq, show T_opt k = constLp (μ k) 0 from (constLp_zero_eq (μ k)).symm]
        exact pushforwardMeasure_constLp (μ k) 0
      refine ⟨h0_push, fun T hT ↦ ?_⟩
      have hTeq : T = T_opt k := by
        rw [hν_eq] at hT
        exact (eq_constLp_of_pushforwardMeasure_eq_dirac (μ k) 0 hT).trans (constLp_zero_eq (μ k))
      rw [hTeq]
  have hrel_conv : ∀ k : ℕ, IsRelConvexAlongCurve α F φ_raw (μ k) (idLp (μ k)) (T_opt k) :=
    fun k s _ t _ ↦ by
      dsimp only [F, φ_raw, α]
      rw [gateauxBregmanDiv_pullbackReal_halfNormSqEnergy,
        gateauxBregmanDiv_pullbackReal_halfNormSqEnergy_const 2]
      linarith
  have hbound := prop_bound_md F φ_raw G hL hτ hτL hα hτα hμ_succ hμ_ac hgφ hG_ae hG_meas
    hG_bij hG_ac htri hφ_conv hφ_diff hgF hmin hsmooth hT_opt hrel_conv
  have hFν_val : F ν = 0 := halfNormSqEnergy_diracWassersteinZero
  have hmin_ν : ∀ k : ℕ, F ν ≤ F (μ k) := fun k ↦ by
    rw [hFν_val]; exact halfNormSqEnergy_nonneg (μ k)
  have hW0_pos : 0 < bregmanOptimalCost φ_raw G ν (μ 0) := by
    rw [bregmanOptimalCost_eq_of_isBregmanTransportMin φ_raw G (hμ_ac 0) (hgφ 0) (hG_ae 0)
      (hG_meas 0) (hG_bij 0) (hG_ac 0) (hT_opt 0),
      gateauxBregmanDiv_pullbackReal_halfNormSqEnergy_const 2]
    have h0 : ‖(T_opt 0 : Lp ℝ 2 _) - idLp (μ 0)‖ ^ 2 = 1 := by
      dsimp only [T_opt, μ]
      rw [zero_sub, norm_neg, norm_sq_idLp_gaussianRealWasserstein]
      norm_num
    rw [h0]; norm_num
  have hF0_pos : 0 < F (μ 0) - F ν := by
    have hF0_val : F (μ 0) = 1 / 2 := by
      dsimp only [F, μ]
      rw [pow_zero, halfNormSqEnergy_gaussianRealWasserstein]
      norm_num
    rw [hF0_val, hFν_val]; norm_num
  exact ⟨hμ_succ, hμ_ac, hW0_pos, hF0_pos, hbound.1, hbound.2.1 hα_pos,
    hbound.2.2 hα_pos hmin_ν⟩

/-- **Witness 2 (`prop:bound_pgd`)**: non-degenerate joint domain witness for Preconditioned
Wasserstein Gradient Descent on 1D non-Dirac Gaussians `μ k = N(0, (1/4)^k)`,
`F(η) = (1/2) ∫ x^2 dη`, `μ* = δ₀`, `φ_hstar(η, g) = (1/2) ‖g‖^2`, `τ = 1/2`, `L = 1`, `α = 1`,
verifying all hypotheses of `prop_bound_pgd`, all three rate bounds, and strict positivity of
`F(μ 0) - F(μ*)`. -/
theorem prop_bound_pgd_witness :
    let F : WassersteinSpace 2 ℝ → ℝ := halfNormSqEnergy
    let μ : ℕ → WassersteinSpace 2 ℝ := fun k ↦ gaussianRealWasserstein 0 ((1 / 4 : ℝ≥0) ^ k)
    let μ_star : WassersteinSpace 2 ℝ := diracWassersteinZero
    let φ_hstar : ∀ η : WassersteinSpace 2 ℝ,
        Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ) → ℝ :=
      fun _ g ↦ (1 / 2 : ℝ) * ‖g‖ ^ 2
    let gF : ∀ η : WassersteinSpace 2 ℝ, Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ) :=
      fun η ↦ idLp η
    let T_step : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) :=
      fun k ↦ (1 / 2 : ℝ) • idLp (μ k)
    let τ : ℝ := 1 / 2
    let α : ℝ := 1
    let hstar0 : ℝ := 0
    (∀ k : ℕ, μ (k + 1) = pushforwardMeasure (μ k) (T_step k)) ∧
    0 < F (μ 0) - F μ_star ∧
    (∀ k : ℕ, 1 ≤ k →
      φ_hstar (μ k) (gF (μ k)) - hstar0 ≤ ((1 - α * τ) / ((k : ℝ) * τ)) * (F (μ 0) - F μ_star)) ∧
    (∀ k : ℕ, 1 ≤ k →
      φ_hstar (μ k) (gF (μ k)) - hstar0 ≤
        (α / ((1 - τ * α)⁻¹ ^ k - 1)) * (F (μ 0) - F μ_star) ∧
      (α / ((1 - τ * α)⁻¹ ^ k - 1)) * (F (μ 0) - F μ_star) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * (F (μ 0) - F μ_star)) ∧
    (∀ k : ℕ, F (μ k) - F μ_star ≤ (1 - τ * α) ^ k * (F (μ 0) - F μ_star)) := by
  intro F μ μ_star φ_hstar gF T_step τ α hstar0
  let L : ℝ := 1
  let T_bar : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) := fun _ ↦ 0
  have hν_eq : μ_star = diracWasserstein 0 := by
    apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [coe_diracWassersteinZero, coe_diracWasserstein]
  have hF_star : F μ_star = 0 := halfNormSqEnergy_diracWassersteinZero
  have hmin_star : IsMinOn F Set.univ μ_star := fun η _ ↦ by
    rw [hF_star]; exact halfNormSqEnergy_nonneg η
  have hgF : ∀ η : WassersteinSpace 2 ℝ,
      HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) η (gF η) :=
    fun η ↦ hasTangentWassersteinGradAt_halfNormSqEnergy η
  obtain ⟨hL, hτ, hτL, hα, hα_pos, hτα⟩ :
      0 < L ∧ 0 < τ ∧ τ ≤ 1 / L ∧ 0 ≤ α ∧ 0 < α ∧ τ * α < 1 := by norm_num [L, τ, α]
  have hφ_grad (η : WassersteinSpace 2 ℝ) (S : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ)) :
      gateauxGrad (φ_hstar η) S = S := by
    have heq : φ_hstar η = pullbackReal halfNormSqEnergy η := funext fun T ↦ by
      rw [pullbackReal_halfNormSqEnergy]
    rw [heq, gateauxGrad_pullbackReal_halfNormSqEnergy]
  have hφ_div (η : WassersteinSpace 2 ℝ)
      (T S : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ)) :
      gateauxBregmanDiv (φ_hstar η) T S = (1 / 2 : ℝ) * ‖T - S‖ ^ 2 := by
    have heq : φ_hstar η = pullbackReal halfNormSqEnergy η := funext fun R ↦ by
      rw [pullbackReal_halfNormSqEnergy]
    rw [heq, gateauxBregmanDiv_pullbackReal_halfNormSqEnergy]
  have hμ_succ : ∀ k : ℕ, μ (k + 1) = pushforwardMeasure (μ k) (T_step k) := fun k ↦ by
    have h0 : (0 : ℝ) • constLp (μ k) 1 = 0 := zero_smul ℝ _
    have hpush := pushforwardMeasure_smul_idLp_add_smul_constLp 0 0 (1 / 2) ((1 / 4 : ℝ≥0) ^ k)
    have hvar : NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * ((1 / 4 : ℝ≥0) ^ k) =
        (1 / 4 : ℝ≥0) ^ (k + 1) := by
      ext; simp [pow_succ']; norm_num
    rw [hvar] at hpush
    simpa only [μ, T_step, h0, add_zero, mul_zero] using hpush.symm
  have hcompat : ∀ k : ℕ, φ_hstar (μ (k + 1)) (gF (μ (k + 1))) =
      φ_hstar (μ k) (compLp (μ k) (T_step k) (gF (pushforwardMeasure (μ k) (T_step k)))) :=
    fun k ↦ by
      have hcomp_id : compLp (μ k) (T_step k) (gF (pushforwardMeasure (μ k) (T_step k))) =
          T_step k := compLp_idLp_eq' (T_step k)
      rw [hcomp_id]
      dsimp only [φ_hstar, gF]
      have hid_norm (η : WassersteinSpace 2 ℝ) : (1 / 2 : ℝ) * ‖idLp η‖ ^ 2 = F η := by
        have h := pullbackReal_halfNormSqEnergy η (idLp η)
        rw [pullbackReal_apply, pushforwardMeasure_idLp] at h
        exact h.symm
      have hT_norm : (1 / 2 : ℝ) * ‖T_step k‖ ^ 2 = F (pushforwardMeasure (μ k) (T_step k)) := by
        have h := pullbackReal_halfNormSqEnergy (μ k) (T_step k)
        rw [pullbackReal_apply] at h
        exact h.symm
      rw [hid_norm, hT_norm, hμ_succ k]
  have hzero : ∀ k : ℕ, φ_hstar (μ k) 0 = hstar0 := fun k ↦ by
    simp [φ_hstar, hstar0]
  have hstep_eq : ∀ k : ℕ,
      T_step k = idLp (μ k) - τ • gateauxGrad (φ_hstar (μ k)) (gF (μ k)) := fun k ↦ by
    rw [hφ_grad]
    dsimp only [T_step, gF, τ]
    module
  have hconv_seg : ∀ k : ℕ, IsConvexAlongCurve F (μ k) (T_step k) (idLp (μ k)) := fun k ↦ by
    refine ((tfae_convexAlongCurve_firstOrder (F := F) (μ := μ k) (S := T_step k) (T := idLp (μ k))
      (g := fun t ↦ gF (pushforwardMeasure (μ k) ((1 - t) • T_step k + t • idLp (μ k))))
      (fun t _ ↦ hgF _)).out 2 1).1 fun t₁ _ t₂ _ ↦ ?_
    dsimp only [F]
    rw [gateauxBregmanDiv_pullbackReal_halfNormSqEnergy]
    positivity
  have hsmooth : ∀ k : ℕ, gateauxBregmanDiv (φ_hstar (μ k))
      (compLp (μ k) (T_step k) (gF (pushforwardMeasure (μ k) (T_step k)))) (gF (μ k)) ≤
      L * gateauxBregmanDiv (pullbackReal F (μ k)) (idLp (μ k)) (T_step k) := fun k ↦ by
    rw [compLp_idLp_eq' (T_step k), hφ_div]
    dsimp only [F, gF, L]
    rw [gateauxBregmanDiv_pullbackReal_halfNormSqEnergy, one_mul, norm_sub_rev]
  have hTbar_push : ∀ k : ℕ, pushforwardMeasure (μ k) (T_bar k) = μ_star := fun k ↦ by
    rw [hν_eq, show T_bar k = constLp (μ k) 0 from (constLp_zero_eq (μ k)).symm]
    exact pushforwardMeasure_constLp (μ k) 0
  have hα_cond : ∀ k : ℕ, α * gateauxBregmanDiv (pullbackReal F (μ k)) (idLp (μ k)) (T_bar k) ≤
      gateauxBregmanDiv (φ_hstar (μ k))
        (compLp (μ k) (T_bar k) (gF (pushforwardMeasure (μ k) (T_bar k)))) (gF (μ k)) :=
    fun k ↦ by
      have hcomp0 : compLp (μ k) (T_bar k) (gF (pushforwardMeasure (μ k) (T_bar k))) = 0 :=
        (compLp_idLp_eq' (T_bar k)).trans rfl
      rw [hcomp0, hφ_div]
      dsimp only [F, T_bar, gF, α]
      rw [gateauxBregmanDiv_pullbackReal_halfNormSqEnergy, one_mul, norm_sub_rev]
  have hbound := prop_bound_pgd F hmin_star φ_hstar gF hgF hL hτ hτL hα hτα hcompat hzero
    hstep_eq hμ_succ hconv_seg hsmooth hTbar_push hα_cond
  have hF0_pos : 0 < F (μ 0) - F μ_star := by
    have hF0_val : F (μ 0) = 1 / 2 := by
      dsimp only [F, μ]
      rw [pow_zero, halfNormSqEnergy_gaussianRealWasserstein]
      norm_num
    rw [hF0_val, hF_star]; norm_num
  have hmin_g : ∀ (k : ℕ) (g : Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ)),
      hstar0 ≤ φ_hstar (μ k) g := fun k g ↦ by dsimp only [φ_hstar, hstar0]; positivity
  exact ⟨hμ_succ, hF0_pos, hbound.1, hbound.2.1 hα_pos, hbound.2.2 hα_pos hmin_g⟩

end MirrorAndPGDWitnesses

section ProximalGradientWitnesses

private def quadShiftPotential (ρ : WassersteinSpace 2 ℝ) : EReal :=
  TauCeti.potentialEnergy (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2)
    ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)

private lemma quadShiftPotential_pushforward (η : WassersteinSpace 2 ℝ)
    (T : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ)) :
    quadShiftPotential (pushforwardMeasure η T) =
      (((1 / 2 : ℝ) * ‖T - constLp η 1‖ ^ 2 : ℝ) : EReal) := by
  let V : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - 1) ^ 2
  have hVm : Measurable V := by fun_prop
  have hT_mem : MemLp (fun x ↦ T x - 1) 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ) :=
    (Lp.memLp T).sub (memLp_const 1)
  have hV_int : Integrable (fun x ↦ V (T x)) ((η : ProbabilityMeasure ℝ) : Measure ℝ) :=
    (((memLp_two_iff_integrable_sq_norm hT_mem.aestronglyMeasurable).1 hT_mem).const_mul
      (1 / 2)).congr (.of_forall fun x ↦ by simp only [V, Real.norm_eq_abs, sq_abs])
  have hnorm_eq : (1 / 2 : ℝ) * ‖T - constLp η 1‖ ^ 2 =
      ∫ x, V (T x) ∂((η : ProbabilityMeasure ℝ) : Measure ℝ) := by
    have hsq : ‖T - constLp η 1‖ ^ 2 =
        ∫ x, (T x - 1) ^ 2 ∂((η : ProbabilityMeasure ℝ) : Measure ℝ) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub T (constLp η 1), constLp_ae_eq η 1] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2, RCLike.inner_apply, conj_trivial]; ring
    rw [hsq, ← integral_const_mul]
  rw [quadShiftPotential, coe_pushforwardMeasure,
    TauCeti.potentialEnergy_map hVm (Lp.aestronglyMeasurable T).aemeasurable,
    TauCeti.potentialEnergy_of_integrable hV_int, hnorm_eq]

private lemma quadShiftPotential_finite (ρ : WassersteinSpace 2 ℝ) :
    quadShiftPotential ρ ≠ ⊥ ∧ quadShiftPotential ρ ≠ ⊤ := by
  have h := quadShiftPotential_pushforward ρ (idLp ρ)
  rw [pushforwardMeasure_idLp] at h
  rw [h]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

private lemma quadShiftPotential_seg_convex (η : WassersteinSpace 2 ℝ)
    (S T : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    quadShiftPotential (pushforwardMeasure η ((1 - t) • S + t • T)) ≤
      ((1 - t : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η S) +
        (t : EReal) * quadShiftPotential (pushforwardMeasure η T) := by
  rw [quadShiftPotential_pushforward, quadShiftPotential_pushforward,
    quadShiftPotential_pushforward, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hconv : ConvexOn ℝ Set.univ (fun R : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ) ↦
      (1 / 2 : ℝ) * ‖R‖ ^ 2) := by
    have heq : (fun R : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ) ↦ (1 / 2 : ℝ) * ‖R‖ ^ 2) =
        pullbackReal halfNormSqEnergy η := funext fun R ↦ by
      rw [pullbackReal_halfNormSqEnergy]
    rw [heq]
    exact convexOn_pullbackReal_halfNormSqEnergy η
  have hlin : ((1 - t) • S + t • T) - constLp η 1 =
      (1 - t) • (S - constLp η 1) + t • (T - constLp η 1) := by
    calc ((1 - t) • S + t • T) - constLp η 1
        = ((1 - t) • S + t • T) - ((1 - t) + t) • constLp η 1 := by
          rw [sub_add_cancel, one_smul]
      _ = (1 - t) • (S - constLp η 1) + t • (T - constLp η 1) := by module
  rw [hlin]
  simpa only [smul_eq_mul] using
    hconv.2 (mem_univ (S - constLp η 1)) (mem_univ (T - constLp η 1))
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

private lemma quad_backward_complete_square {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T A B : H) :
    (1 / 2 : ℝ) * ‖T - A‖ ^ 2 + (1 / 4 : ℝ) * ‖T - B‖ ^ 2 =
      (3 / 4 : ℝ) * ‖T - ((2 / 3 : ℝ) • A + (1 / 3 : ℝ) • B)‖ ^ 2 +
        (1 / 6 : ℝ) * ‖A - B‖ ^ 2 := by
  let M : H := (2 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
  have h1 := norm_sub_sq_real T A
  have h2 := norm_sub_sq_real T B
  have h3 := norm_sub_sq_real T M
  have h4 := norm_sub_sq_real A B
  have hTM : ⟪T, M⟫_ℝ = (2 / 3 : ℝ) * ⟪T, A⟫_ℝ + (1 / 3 : ℝ) * ⟪T, B⟫_ℝ := by
    simp only [M, inner_add_right, real_inner_smul_right]
  have hMM : ‖M‖ ^ 2 = (4 / 9 : ℝ) * ‖A‖ ^ 2 + (4 / 9 : ℝ) * ⟪A, B⟫_ℝ + (1 / 9 : ℝ) * ‖B‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [M, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm B A]
    simp only [real_inner_self_eq_norm_sq]
    ring
  linarith [h1, h2, h3, h4, hTM, hMM]

private lemma quad_backward_isMinOn_and_unique (η : WassersteinSpace 2 ℝ)
    (A : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ)) :
    let target : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ) :=
      (2 / 3 : ℝ) • A + (1 / 3 : ℝ) • constLp η 1
    IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal halfNormSqEnergy η) T A : EReal) +
        ((1 / 2 : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η T)) Set.univ target ∧
      ∀ R₁ R₂ : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ),
        IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal halfNormSqEnergy η) T A : EReal) +
            ((1 / 2 : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η T)) Set.univ R₁ →
        IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal halfNormSqEnergy η) T A : EReal) +
            ((1 / 2 : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η T)) Set.univ R₂ →
        R₁ = R₂ := by
  intro target
  have hval : ∀ T : Lp ℝ 2 ((η : ProbabilityMeasure ℝ) : Measure ℝ),
      (gateauxBregmanDiv (pullbackReal halfNormSqEnergy η) T A : EReal) +
          ((1 / 2 : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η T) =
        (((3 / 4 : ℝ) * ‖T - target‖ ^ 2 + (1 / 6 : ℝ) * ‖A - constLp η 1‖ ^ 2 : ℝ) : EReal) :=
    fun T ↦ by
      rw [gateauxBregmanDiv_pullbackReal_halfNormSqEnergy, quadShiftPotential_pushforward,
        ← EReal.coe_mul, ← EReal.coe_add]
      congr 1
      have hsq := quad_backward_complete_square T A (constLp η 1)
      have hmul : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖T - constLp η 1‖ ^ 2) =
          (1 / 4 : ℝ) * ‖T - constLp η 1‖ ^ 2 := by ring
      linarith [hsq, hmul]
  have hmin : IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal halfNormSqEnergy η) T A : EReal) +
      ((1 / 2 : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η T)) Set.univ target := by
    intro T _
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [hval, hval, EReal.coe_le_coe_iff, sub_self, norm_zero]
    nlinarith [sq_nonneg ‖T - target‖]
  refine ⟨hmin, fun R₁ R₂ hR₁ hR₂ ↦ ?_⟩
  have h1 : ‖R₁ - target‖ ^ 2 = 0 := by
    have hle : (gateauxBregmanDiv (pullbackReal halfNormSqEnergy η) R₁ A : EReal) +
        ((1 / 2 : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η R₁) ≤
        (gateauxBregmanDiv (pullbackReal halfNormSqEnergy η) target A : EReal) +
        ((1 / 2 : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η target) :=
      hR₁ (mem_univ target)
    rw [hval, hval, EReal.coe_le_coe_iff, sub_self, norm_zero] at hle
    exact le_antisymm (by nlinarith) (sq_nonneg _)
  have h2 : ‖R₂ - target‖ ^ 2 = 0 := by
    have hle : (gateauxBregmanDiv (pullbackReal halfNormSqEnergy η) R₂ A : EReal) +
        ((1 / 2 : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η R₂) ≤
        (gateauxBregmanDiv (pullbackReal halfNormSqEnergy η) target A : EReal) +
        ((1 / 2 : ℝ) : EReal) * quadShiftPotential (pushforwardMeasure η target) :=
      hR₂ (mem_univ target)
    rw [hval, hval, EReal.coe_le_coe_iff, sub_self, norm_zero] at hle
    exact le_antisymm (by nlinarith) (sq_nonneg _)
  have e1 : R₁ = target := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h1))
  have e2 : R₂ = target := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h2))
  exact e1.trans e2.symm

/-- **Witness 3 (`prop:equivalence_schemes`)**: non-degenerate joint domain witness on
`μ_k = N(0, 1)`, `φ = G = (1/2) ∫ x^2`, `H = TauCeti.potentialEnergy (x ↦ (1/2)(x - 1)^2)`,
`τ = 1/2`, exhibiting explicit Forward–Backward maps `(S_next, T_next)` and composite Proximal
Gradient map `T_tilde = (1/3) id + 1/3`, verifying bidirectional equivalence via
`prop_equivalence_schemes` with `ν_next = N(0, 1/4)` and `μ_next = N(1/3, 1/9)`. -/
theorem prop_equivalence_schemes_witness :
    let φ : WassersteinSpace 2 ℝ → ℝ := halfNormSqEnergy
    let H : WassersteinSpace 2 ℝ → EReal := fun ρ ↦
      TauCeti.potentialEnergy (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2)
        ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)
    let τ : ℝ := 1 / 2
    let μ_k : WassersteinSpace 2 ℝ := gaussianRealWasserstein 0 1
    let gG : Lp ℝ 2 ((μ_k : ProbabilityMeasure ℝ) : Measure ℝ) := idLp μ_k
    let S_next : Lp ℝ 2 ((μ_k : ProbabilityMeasure ℝ) : Measure ℝ) := (1 / 2 : ℝ) • idLp μ_k
    let ν_next : WassersteinSpace 2 ℝ := pushforwardMeasure μ_k S_next
    let T_next : Lp ℝ 2 ((ν_next : ProbabilityMeasure ℝ) : Measure ℝ) :=
      (2 / 3 : ℝ) • idLp ν_next + (1 / 3 : ℝ) • constLp ν_next 1
    let μ_next : WassersteinSpace 2 ℝ := pushforwardMeasure ν_next T_next
    let T_tilde : Lp ℝ 2 ((μ_k : ProbabilityMeasure ℝ) : Measure ℝ) :=
      (1 / 3 : ℝ) • idLp μ_k + (1 / 3 : ℝ) • constLp μ_k 1
    ν_next = gaussianRealWasserstein 0 (1 / 4 : ℝ≥0) ∧
    μ_next = gaussianRealWasserstein (1 / 3) (1 / 9 : ℝ≥0) ∧
    T_tilde = compLp μ_k S_next T_next ∧
    IsForwardBackwardStep (fun η ↦ pullbackReal φ η) H τ μ_k gG S_next ν_next T_next μ_next ∧
    IsProxGradStep (fun η ↦ pullbackReal φ η) H τ μ_k gG T_tilde μ_next ∧
    (∃ T_opt : Lp ℝ 2 ((ν_next : ProbabilityMeasure ℝ) : Measure ℝ),
      IsForwardBackwardStep (fun η ↦ pullbackReal φ η) H τ μ_k gG S_next ν_next T_opt μ_next ∧
      IsProxGradStep (fun η ↦ pullbackReal φ η) H τ μ_k gG (compLp μ_k S_next T_opt) μ_next) := by
  intro φ H τ μ_k gG S_next ν_next T_next μ_next T_tilde
  let G_map : WassersteinSpace 2 ℝ → ℝ → ℝ := fun _ x ↦ x
  have hν_eq : ν_next = gaussianRealWasserstein 0 (1 / 4 : ℝ≥0) := by
    have hpush := pushforwardMeasure_smul_idLp_add_smul_constLp 0 0 (1 / 2) 1
    have hvar : NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
      ext; norm_num
    have h0 : (0 : ℝ) • constLp μ_k 1 = 0 := zero_smul ℝ _
    rw [hvar] at hpush
    simpa only [ν_next, S_next, μ_k, h0, add_zero, mul_zero] using hpush
  have hμ_next_eq : μ_next = gaussianRealWasserstein (1 / 3) (1 / 9 : ℝ≥0) := by
    have hpush := pushforwardMeasure_smul_idLp_add_smul_constLp_of_eq hν_eq
      (m := 0) (a := 1 / 3) (b := 2 / 3) (v := (1 / 4 : ℝ≥0))
    have hvar : NNReal.mk ((2 / 3 : ℝ) ^ 2) (sq_nonneg _) * (1 / 4 : ℝ≥0) = (1 / 9 : ℝ≥0) := by
      ext; norm_num
    rw [hvar, mul_zero, add_zero] at hpush
    simpa only [μ_next, T_next] using hpush
  have hT_comp : T_tilde = compLp μ_k S_next T_next := by
    have hmp := (measurePreserving_mk_pushforward S_next).quasiMeasurePreserving
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((1 / 3 : ℝ) • idLp μ_k) ((1 / 3 : ℝ) • constLp μ_k 1),
      Lp.coeFn_smul (1 / 3 : ℝ) (idLp μ_k), idLp_ae_eq μ_k,
      Lp.coeFn_smul (1 / 3 : ℝ) (constLp μ_k 1), constLp_ae_eq μ_k 1,
      compLp_ae_eq μ_k S_next T_next,
      hmp.ae_eq_comp (Lp.coeFn_add ((2 / 3 : ℝ) • idLp ν_next) ((1 / 3 : ℝ) • constLp ν_next 1)),
      hmp.ae_eq_comp (Lp.coeFn_smul (2 / 3 : ℝ) (idLp ν_next)),
      hmp.ae_eq_comp (idLp_ae_eq ν_next),
      hmp.ae_eq_comp (Lp.coeFn_smul (1 / 3 : ℝ) (constLp ν_next 1)),
      hmp.ae_eq_comp (constLp_ae_eq ν_next 1),
      Lp.coeFn_smul (1 / 2 : ℝ) (idLp μ_k),
      (Lp.aestronglyMeasurable S_next).aemeasurable.ae_eq_mk]
      with x hta hts1 hid htc1 hc1 hcomp hta2 hts2 hid2 htc2 hc2 hsn hmk
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, id_eq, smul_eq_mul] at *
    dsimp only [T_tilde, T_next]
    rw [hta, hts1, hid, htc1, hc1, hcomp, hmk]
    change _ = ((2 / 3 : ℝ) • idLp ν_next + (1 / 3 : ℝ) • constLp ν_next 1) _
    rw [hta2, hts2, hid2, htc2, hc2, ← hmk, hsn, hid]
    ring
  have hs_conv : ConvexOn ℝ Set.univ (pullbackReal φ μ_k) :=
    convexOn_pullbackReal_halfNormSqEnergy μ_k
  have hs_diff : ∀ T : Lp ℝ 2 ((μ_k : ProbabilityMeasure ℝ) : Measure ℝ),
      GateauxDifferentiableAt ℝ (pullbackReal φ μ_k) T := fun T ↦
    (hasGateauxDerivAt_halfNormSqEnergy μ_k T).gateauxDifferentiableAt
  have hs_foc : gateauxGrad (pullbackReal φ μ_k) S_next =
      gateauxGrad (pullbackReal φ μ_k) (idLp μ_k) - τ • gG := by
    dsimp only [φ]
    rw [gateauxGrad_pullbackReal_halfNormSqEnergy, gateauxGrad_pullbackReal_halfNormSqEnergy]
    dsimp only [S_next, τ, gG]; module
  have hs_min : IsMinOn (fun S ↦ gateauxBregmanDiv (pullbackReal φ μ_k) S (idLp μ_k) +
      τ * ⟪gG, S - idLp μ_k⟫_ℝ) Set.univ S_next :=
    (md_first_order_iff hs_conv hs_diff gG τ S_next).2 hs_foc
  have hν_ac : ((ν_next : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume := by
    rw [hν_eq, coe_gaussianRealWasserstein]
    exact gaussianReal_absolutelyContinuous 0 (by norm_num)
  have hgν : HasTangentWassersteinGradAt (fun ρ ↦ (φ ρ : EReal)) ν_next (idLp ν_next) :=
    hasTangentWassersteinGradAt_halfNormSqEnergy ν_next
  have hG_ae : (G_map ν_next : ℝ → ℝ) =ᵐ[((ν_next : ProbabilityMeasure ℝ) : Measure ℝ)]
      (idLp ν_next : ℝ → ℝ) := (idLp_ae_eq ν_next).symm
  have hG_meas : Measurable (G_map ν_next) := measurable_id
  have hG_bij : Function.Bijective (G_map ν_next) := Function.bijective_id
  have hG_ac : (((ν_next : ProbabilityMeasure ℝ) : Measure ℝ).map (G_map ν_next)) ≪ volume := by
    dsimp only [G_map]; rw [Measure.map_id']; exact hν_ac
  have hfb_back : IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal φ ν_next) T (idLp ν_next) :
      EReal) + (τ : EReal) * H (pushforwardMeasure ν_next T)) Set.univ T_next := by
    dsimp only [φ, H, τ]
    exact (quad_backward_isMinOn_and_unique ν_next (idLp ν_next)).1
  have hfb : IsForwardBackwardStep (fun η ↦ pullbackReal φ η) H τ μ_k gG
      S_next ν_next T_next μ_next :=
    ⟨hs_min, rfl, hfb_back, rfl⟩
  have heq_fwd := ((prop_equivalence_schemes φ G_map H τ gG S_next hs_min hs_foc hν_ac hgν hG_ae
    hG_meas hG_bij hG_ac).2 hfb).1
  have hpg : IsProxGradStep (fun η ↦ pullbackReal φ η) H τ μ_k gG T_tilde μ_next := by
    rwa [hT_comp]
  obtain ⟨T_opt, hfb_opt, hpg_opt, _⟩ :=
    (prop_equivalence_schemes φ G_map H τ gG S_next hs_min hs_foc hν_ac hgν hG_ae hG_meas hG_bij
      hG_ac).1 hpg
  exact ⟨hν_eq, hμ_next_eq, hT_comp, hfb, hpg, ⟨T_opt, hfb_opt, hpg_opt⟩⟩

/-- **Witness 4 (`prop:cv_prox_grad` and `prop:cv_prox_grad_of_forwardBackward`)**: non-degenerate
infinite-horizon Gaussian trajectory `μ k = N((1 - 3⁻ᵏ) / 2, (1/9)^k)` with `φ = G = (1/2) ∫ x^2`,
`H = potentialEnergy (x ↦ (1/2)(x - 1)^2)`, `ν = δ_{1/2}`, `L = 1`, `τ = 1/2`, `α = 1`,
verifying both `prop_cv_prox_grad_of_forwardBackward` and `prop_cv_prox_grad` with strict
initial suboptimality `0 < (G + H)(μ 0) - (G + H)(ν)`. -/
theorem prop_cv_prox_grad_witness :
    let φ_raw : WassersteinSpace 2 ℝ → ℝ := halfNormSqEnergy
    let φ_G : WassersteinSpace 2 ℝ → ℝ → ℝ := fun _ x ↦ x
    let G : WassersteinSpace 2 ℝ → ℝ := halfNormSqEnergy
    let H : WassersteinSpace 2 ℝ → EReal := fun ρ ↦
      TauCeti.potentialEnergy (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2)
        ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)
    let μ : ℕ → WassersteinSpace 2 ℝ := fun k ↦
      gaussianRealWasserstein ((1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ k)) ((1 / 9 : ℝ≥0) ^ k)
    let ν : WassersteinSpace 2 ℝ := diracWasserstein (1 / 2)
    let τ : ℝ := 1 / 2
    let α : ℝ := 1
    (∀ k : ℕ, ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume) ∧
    0 < (G (μ 0) + (H (μ 0)).toReal) - (G ν + (H ν).toReal) ∧
    0 < bregmanOptimalCost φ_raw φ_G ν (μ 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      (G (μ k) + (H (μ k)).toReal) - (G ν + (H ν).toReal) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw φ_G ν (μ 0)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (G (μ k) + (H (μ k)).toReal) - (G ν + (H ν).toReal) ≤
        (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw φ_G ν (μ 0) ∧
      (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw φ_G ν (μ 0) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw φ_G ν (μ 0)) := by
  intro φ_raw φ_G G H μ ν τ α
  let L : ℝ := 1
  let S_next : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) :=
    fun k ↦ (1 / 2 : ℝ) • idLp (μ k)
  let ν_next : ∀ k : ℕ, WassersteinSpace 2 ℝ := fun k ↦ pushforwardMeasure (μ k) (S_next k)
  let T_next : ∀ k : ℕ, Lp ℝ 2 ((ν_next k : ProbabilityMeasure ℝ) : Measure ℝ) :=
    fun k ↦ (2 / 3 : ℝ) • idLp (ν_next k) + (1 / 3 : ℝ) • constLp (ν_next k) 1
  let T_opt : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) :=
    fun k ↦ constLp (μ k) (1 / 2)
  let gG : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) := fun k ↦ idLp (μ k)
  let gφ : ∀ k : ℕ, Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) := fun k ↦ idLp (μ k)
  let gν : ∀ k : ℕ, Lp ℝ 2 ((ν_next k : ProbabilityMeasure ℝ) : Measure ℝ) :=
    fun k ↦ idLp (ν_next k)
  obtain ⟨hL, hτ, hτL, hα, hα_pos, hτα⟩ :
      0 < L ∧ 0 < τ ∧ τ ≤ 1 / L ∧ 0 ≤ α ∧ 0 < α ∧ τ * α < 1 := by norm_num [L, τ, α]
  have hμ_ac : ∀ k : ℕ, ((μ k : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume := fun k ↦ by
    rw [coe_gaussianRealWasserstein]
    exact gaussianReal_absolutelyContinuous _ (pow_ne_zero k (by norm_num))
  have hν_next_eq : ∀ k : ℕ, ν_next k = gaussianRealWasserstein
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ k)))
      ((1 / 4 : ℝ≥0) * (1 / 9 : ℝ≥0) ^ k) := fun k ↦ by
    have hpush := pushforwardMeasure_smul_idLp_add_smul_constLp
      ((1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ k)) 0 (1 / 2) ((1 / 9 : ℝ≥0) ^ k)
    have hvar : NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) = (1 / 4 : ℝ≥0) := by
      ext; norm_num
    have h0 : (0 : ℝ) • constLp (μ k) 1 = 0 := zero_smul ℝ _
    rw [hvar, zero_add] at hpush
    simpa only [ν_next, S_next, μ, h0, add_zero] using hpush
  have hν_ac : ∀ k : ℕ, ((ν_next k : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume := fun k ↦ by
    rw [hν_next_eq k, coe_gaussianRealWasserstein]
    exact gaussianReal_absolutelyContinuous _
      (mul_ne_zero (by norm_num) (pow_ne_zero k (by norm_num)))
  have hμ_step : ∀ k : ℕ, pushforwardMeasure (ν_next k) (T_next k) = μ (k + 1) := fun k ↦ by
    have hpush := pushforwardMeasure_smul_idLp_add_smul_constLp_of_eq (hν_next_eq k)
      (m := (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ k))) (a := 1 / 3) (b := 2 / 3)
      (v := (1 / 4 : ℝ≥0) * (1 / 9 : ℝ≥0) ^ k)
    have hmean : (1 / 3 : ℝ) + (2 / 3 : ℝ) *
        ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ k))) =
        (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (k + 1)) := by
      rw [pow_succ]; ring
    have hvar : NNReal.mk ((2 / 3 : ℝ) ^ 2) (sq_nonneg _) *
        ((1 / 4 : ℝ≥0) * (1 / 9 : ℝ≥0) ^ k) = (1 / 9 : ℝ≥0) ^ (k + 1) := by
      ext; simp [pow_succ']; ring
    rw [hmean, hvar] at hpush
    simpa only [T_next, μ] using hpush
  have hgφ : ∀ k : ℕ, HasTangentWassersteinGradAt (fun η ↦ (φ_raw η : EReal)) (μ k) (gφ k) :=
    fun k ↦ hasTangentWassersteinGradAt_halfNormSqEnergy (μ k)
  have hφG_ae : ∀ k : ℕ, (φ_G (μ k) : ℝ → ℝ) =ᵐ[((μ k : ProbabilityMeasure ℝ) : Measure ℝ)]
      (gφ k : ℝ → ℝ) := fun k ↦ (idLp_ae_eq (μ k)).symm
  have hφG_meas : ∀ k : ℕ, Measurable (φ_G (μ k)) := fun _ ↦ measurable_id
  have hφG_bij : ∀ k : ℕ, Function.Bijective (φ_G (μ k)) := fun _ ↦ Function.bijective_id
  have hφG_ac : ∀ k : ℕ, (((μ k : ProbabilityMeasure ℝ) : Measure ℝ).map (φ_G (μ k))) ≪ volume :=
    fun k ↦ by dsimp only [φ_G]; rw [Measure.map_id']; exact hμ_ac k
  have hgν : ∀ k : ℕ, HasTangentWassersteinGradAt (fun ρ ↦ (φ_raw ρ : EReal))
      (ν_next k) (gν k) := fun k ↦ hasTangentWassersteinGradAt_halfNormSqEnergy (ν_next k)
  have hφG_ν_ae : ∀ k : ℕ, (φ_G (ν_next k) : ℝ → ℝ) =ᵐ[((ν_next k : ProbabilityMeasure ℝ) :
      Measure ℝ)] (gν k : ℝ → ℝ) := fun k ↦ (idLp_ae_eq (ν_next k)).symm
  have hφG_ν_meas : ∀ k : ℕ, Measurable (φ_G (ν_next k)) := fun _ ↦ measurable_id
  have hφG_ν_bij : ∀ k : ℕ, Function.Bijective (φ_G (ν_next k)) := fun _ ↦ Function.bijective_id
  have hφG_ν_ac : ∀ k : ℕ,
      (((ν_next k : ProbabilityMeasure ℝ) : Measure ℝ).map (φ_G (ν_next k))) ≪ volume :=
    fun k ↦ by dsimp only [φ_G]; rw [Measure.map_id']; exact hν_ac k
  have htri : SatisfiesBregmanTriangle (fun η ↦ pullbackReal φ_raw η) :=
    satisfiesBregmanTriangle_halfNormSqEnergy
  have hφ_conv : ∀ k : ℕ, ConvexOn ℝ Set.univ (pullbackReal φ_raw (μ k)) :=
    fun k ↦ convexOn_pullbackReal_halfNormSqEnergy (μ k)
  have hφ_diff : ∀ k : ℕ, ∀ T : Lp ℝ 2 ((μ k : ProbabilityMeasure ℝ) : Measure ℝ),
      GateauxDifferentiableAt ℝ (pullbackReal φ_raw (μ k)) T := fun k T ↦
    (hasGateauxDerivAt_halfNormSqEnergy (μ k) T).gateauxDifferentiableAt
  have hgG : ∀ k : ℕ, HasTangentWassersteinGradAt (fun ρ ↦ (G ρ : EReal)) (μ k) (gG k) :=
    fun k ↦ hasTangentWassersteinGradAt_halfNormSqEnergy (μ k)
  have hfb : ∀ k : ℕ, IsForwardBackwardStep (fun η ↦ pullbackReal φ_raw η) H τ (μ k) (gG k)
      (S_next k) (ν_next k) (T_next k) (μ (k + 1)) := fun k ↦ by
    have hfoc : gateauxGrad (pullbackReal φ_raw (μ k)) (S_next k) =
        gateauxGrad (pullbackReal φ_raw (μ k)) (idLp (μ k)) - τ • gG k := by
      dsimp only [φ_raw]
      rw [gateauxGrad_pullbackReal_halfNormSqEnergy, gateauxGrad_pullbackReal_halfNormSqEnergy]
      dsimp only [S_next, τ, gG]; module
    refine ⟨(md_first_order_iff (hφ_conv k) (hφ_diff k) (gG k) τ (S_next k)).2 hfoc, rfl, ?_,
      (hμ_step k).symm⟩
    dsimp only [φ_raw, τ, H]
    exact (quad_backward_isMinOn_and_unique (ν_next k) (idLp (ν_next k))).1
  have hsmooth : ∀ k : ℕ, IsRelSmoothAlongCurve L G φ_raw (μ k) (idLp (μ k))
      (compLp (μ k) (S_next k) (T_next k)) := fun k s _ t _ ↦ by
    dsimp only [G, φ_raw, L]; rw [one_mul]
  have hT_opt : ∀ k : ℕ, IsBregmanTransportMin (fun η ↦ pullbackReal φ_raw η) (μ k) ν (T_opt k) :=
    fun k ↦ by
      refine ⟨pushforwardMeasure_constLp (μ k) (1 / 2), fun T hT ↦ ?_⟩
      rw [eq_constLp_of_pushforwardMeasure_eq_dirac (μ k) (1 / 2) hT]
  have hrel_conv : ∀ k : ℕ, IsRelConvexAlongCurve α G φ_raw (μ k) (idLp (μ k)) (T_opt k) :=
    fun k s _ t _ ↦ by
      dsimp only [G, φ_raw, α]; rw [one_mul]
  have hH_fin : ∀ k : ℕ, H (μ k) ≠ ⊥ ∧ H (μ k) ≠ ⊤ := fun k ↦ quadShiftPotential_finite (μ k)
  have hHν_fin : H ν ≠ ⊥ ∧ H ν ≠ ⊤ := quadShiftPotential_finite ν
  have hH_seg_id : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure (μ k)
          ((1 - t) • compLp (μ k) (S_next k) (T_next k) + t • idLp (μ k))) ≤
        ((1 - t : ℝ) : EReal) * H (μ (k + 1)) + (t : EReal) * H (μ k) := fun k t ht ↦ by
    have h1 : pushforwardMeasure (μ k) (compLp (μ k) (S_next k) (T_next k)) = μ (k + 1) := by
      rw [(pushforwardCompatible_bregmanDiv_comp φ_raw (S_next k) (hgν k) (T_next k)).1,
        hμ_step k]
    have h2 : pushforwardMeasure (μ k) (idLp (μ k)) = μ k := pushforwardMeasure_idLp (μ k)
    have hseg := quadShiftPotential_seg_convex (μ k)
      (compLp (μ k) (S_next k) (T_next k)) (idLp (μ k)) ht
    rw [h1, h2] at hseg
    exact hseg
  have hH_seg_opt : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure (μ k)
          ((1 - t) • compLp (μ k) (S_next k) (T_next k) + t • T_opt k)) ≤
        ((1 - t : ℝ) : EReal) * H (μ (k + 1)) + (t : EReal) * H ν := fun k t ht ↦ by
    have h1 : pushforwardMeasure (μ k) (compLp (μ k) (S_next k) (T_next k)) = μ (k + 1) := by
      rw [(pushforwardCompatible_bregmanDiv_comp φ_raw (S_next k) (hgν k) (T_next k)).1,
        hμ_step k]
    have h2 : pushforwardMeasure (μ k) (T_opt k) = ν := pushforwardMeasure_constLp (μ k) (1 / 2)
    have hseg := quadShiftPotential_seg_convex (μ k)
      (compLp (μ k) (S_next k) (T_next k)) (T_opt k) ht
    rw [h1, h2] at hseg
    exact hseg
  have hbound := prop_cv_prox_grad_of_forwardBackward φ_raw φ_G G H hL hτ hτL hα hτα hμ_ac hgφ
    hφG_ae hφG_meas hφG_bij hφG_ac hν_ac hgν hφG_ν_ae hφG_ν_meas hφG_ν_bij hφG_ν_ac htri
    hφ_conv hφ_diff hgG hfb hsmooth hT_opt hrel_conv hH_fin hHν_fin hH_seg_id hH_seg_opt
  have hW0_pos : 0 < bregmanOptimalCost φ_raw φ_G ν (μ 0) := by
    rw [bregmanOptimalCost_eq_of_isBregmanTransportMin φ_raw φ_G (hμ_ac 0) (hgφ 0) (hφG_ae 0)
      (hφG_meas 0) (hφG_bij 0) (hφG_ac 0) (hT_opt 0)]
    dsimp only [φ_raw]
    rw [gateauxBregmanDiv_pullbackReal_halfNormSqEnergy]
    have hn : 0 < ‖T_opt 0 - idLp (μ 0)‖ ^ 2 := by
      have hne : T_opt 0 ≠ idLp (μ 0) := fun heq ↦ by
        have hpush := congrArg (pushforwardMeasure (μ 0)) heq
        rw [(hT_opt 0).1, pushforwardMeasure_idLp] at hpush
        have hm0 : ((μ 0 : ProbabilityMeasure ℝ) : Measure ℝ) ({1 / 2}ᶜ) = 0 := by
          have := congrArg (fun ρ : WassersteinSpace 2 ℝ ↦
            ((ρ : ProbabilityMeasure ℝ) : Measure ℝ) ({(1 / 2 : ℝ)}ᶜ)) hpush
          dsimp only [ν] at this
          rw [coe_diracWasserstein, Measure.dirac_apply' (1 / 2 : ℝ)
            (isClosed_singleton (x := (1 / 2 : ℝ))).measurableSet.compl,
            Set.indicator_of_notMem (Set.notMem_compl_iff.2 rfl)] at this
          exact this.symm
        have hvol0 : volume ({(1 / 2 : ℝ)}ᶜ) = 0 := by
          dsimp only [μ] at hm0
          rw [coe_gaussianRealWasserstein] at hm0
          exact gaussianReal_absolutelyContinuous' _ (pow_ne_zero 0 (by norm_num)) hm0
        have hvol1 : volume (Ioo (1 : ℝ) 2) = 0 := measure_mono_null
          (fun x hx ↦ by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hx.1])
          hvol0
        rw [Real.volume_Ioo] at hvol1; norm_num at hvol1
      exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
    linarith
  have hobj_pos : 0 < (G (μ 0) + (H (μ 0)).toReal) - (G ν + (H ν).toReal) := by
    have hG0 : G (μ 0) = 1 / 2 := by
      dsimp only [G, μ]
      rw [pow_zero, pow_zero, sub_self, mul_zero, halfNormSqEnergy_gaussianRealWasserstein]
      norm_num
    have hH0 : (H (μ 0)).toReal = 1 := by
      have h1 := quadShiftPotential_pushforward (μ 0) (idLp (μ 0))
      rw [pushforwardMeasure_idLp] at h1
      change H (μ 0) = (((1 / 2 : ℝ) * ‖idLp (μ 0) - constLp (μ 0) 1‖ ^ 2 : ℝ) : EReal) at h1
      rw [h1, EReal.toReal_coe]
      have hid_sq : ‖idLp (μ 0)‖ ^ 2 = 1 := by
        dsimp only [μ]
        rw [norm_sq_idLp_gaussianRealWasserstein]
        norm_num
      have hinner1 : ⟪idLp (μ 0), constLp (μ 0) 1⟫_ℝ = 0 := by
        rw [L2.inner_def]
        have hae : (fun x ↦ ⟪idLp (μ 0) x, constLp (μ 0) 1 x⟫_ℝ) =ᵐ[
            ((μ 0 : ProbabilityMeasure ℝ) : Measure ℝ)] fun x ↦ x := by
          filter_upwards [idLp_ae_eq (μ 0), constLp_ae_eq (μ 0) 1] with x hx1 hx2
          rw [hx1, id_eq, hx2, RCLike.inner_apply, conj_trivial, one_mul]
        rw [integral_congr_ae hae]
        dsimp only [μ]
        rw [coe_gaussianRealWasserstein, integral_id_gaussianReal]
        norm_num
      have hsub_sq : ‖idLp (μ 0) - constLp (μ 0) 1‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, hid_sq, norm_sq_constLp, hinner1]; ring
      rw [hsub_sq]; norm_num
    have hGν : G ν = 1 / 8 := by
      have h := pullbackReal_halfNormSqEnergy (μ 0) (T_opt 0)
      rw [pullbackReal_apply, (hT_opt 0).1] at h
      have hn : ‖T_opt 0‖ ^ 2 = 1 / 4 := by
        dsimp only [T_opt]; rw [norm_sq_constLp]; norm_num
      dsimp only [G]; rw [h, hn]; norm_num
    have hHν : (H ν).toReal = 1 / 8 := by
      have h1 := quadShiftPotential_pushforward (μ 0) (T_opt 0)
      rw [(hT_opt 0).1] at h1
      change H ν = (((1 / 2 : ℝ) * ‖T_opt 0 - constLp (μ 0) 1‖ ^ 2 : ℝ) : EReal) at h1
      rw [h1, EReal.toReal_coe]
      have hsub : T_opt 0 - constLp (μ 0) 1 = constLp (μ 0) (-1 / 2) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (T_opt 0) (constLp (μ 0) 1), constLp_ae_eq (μ 0) (1 / 2),
          constLp_ae_eq (μ 0) 1, constLp_ae_eq (μ 0) (-1 / 2)] with x hx hx1 hx2 hx3
        rw [hx, Pi.sub_apply, hx1, hx2, hx3]; ring
      rw [hsub, norm_sq_constLp]; norm_num
    rw [hG0, hH0, hGν, hHν]; norm_num
  exact ⟨hμ_ac, hobj_pos, hW0_pos, hbound.1, hbound.2 hα_pos⟩

/-- **Witness 5 (`lemma:pushforward_ac`)**: non-degenerate joint domain witness on
`μ = N(0, 1)`, `V(x) = (1/2) x^2`, `U(x) = (1/2) (x - 1)^2`, `η = 1`, `L = 1`, `τ = 1/2`,
applying `lemma_pushforward_ac` directly and verifying that the forward step pushes `N(0, 1)` to
the nondegenerate Gaussian `N(1/2, 1/4) ≪ volume`. -/
theorem lemma_pushforward_ac_witness :
    let μ : WassersteinSpace 2 ℝ := gaussianRealWasserstein 0 1
    let V : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let U : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - 1) ^ 2
    let T : ℝ → ℝ := fun x ↦
      gradient (fenchelConjReal V) (gradient V x - (1 / 2 : ℝ) • gradient U x)
    ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume ∧
    ((μ : ProbabilityMeasure ℝ) : Measure ℝ).map T ≪ volume ∧
    ((μ : ProbabilityMeasure ℝ) : Measure ℝ).map T = gaussianReal (1 / 2) (1 / 4 : ℝ≥0) := by
  intro μ V U T
  have hμ : ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume := by
    rw [coe_gaussianRealWasserstein]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hη : (0 : ℝ) < 1 := one_pos
  have hV_sc : StrongConvexOn Set.univ (1 : ℝ) V := by
    rw [strongConvexOn_iff_convex]
    convert convexOn_const (0 : ℝ) convex_univ using 1
    ext x; simp only [V, Real.norm_eq_abs, sq_abs]; ring
  have hV_diff : Differentiable ℝ V := by fun_prop
  have hU_diff : Differentiable ℝ U := by fun_prop
  have hgradV : gradient V = id := by
    ext x
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) x x :=
      ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact hd.hasGradientAt'.gradient
  have hgradU : gradient U = fun x ↦ x - 1 := by
    ext x
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 1) ^ 2) (x - 1) x :=
      ((((hasDerivAt_id' x).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp)
    exact hd.hasGradientAt'.gradient
  have hV_grad_diff : ∀ x : ℝ, DifferentiableAt ℝ (gradient V) x := fun x ↦ by
    rw [hgradV]; exact differentiableAt_id
  have hU_grad_diff : ∀ x : ℝ, DifferentiableAt ℝ (gradient U) x := fun x ↦ by
    rw [hgradU]; exact differentiableAt_id.sub_const 1
  have hsmooth : IsRelSmoothOn Set.univ 1 V U := fun x _ y _ ↦ by
    rw [gateauxBregmanDiv_def, gateauxBregmanDiv_def,
      gateauxGrad_eq_gradient (hU_diff y), gateauxGrad_eq_gradient (hV_diff y),
      hgradU, hgradV]
    dsimp only [U, V, id_eq]
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
    linarith [show (1 / 2 : ℝ) * (x - 1) ^ 2 - (1 / 2 : ℝ) * (y - 1) ^ 2 -
        (x - y) * (y - 1) = (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * y ^ 2 - (x - y) * y by ring]
  have hτ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hτL : (1 / 2 : ℝ) * 1 < 1 := by norm_num
  have hres := lemma_pushforward_ac hμ hη hV_sc hV_diff hU_diff hV_grad_diff hU_grad_diff
    hsmooth hτ hτL
  obtain ⟨-, -, hleft, -, -, -⟩ :=
    hasGradientAt_fenchelConjReal_of_strongConvexOn hη hV_sc hV_diff
  have hT_eq : T = fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * x := by
    ext x
    dsimp only [T]
    rw [hgradV, hgradU, id_eq, smul_eq_mul]
    have hV_inv : ∀ y : ℝ, gradient (fenchelConjReal V) y = y := fun y ↦ by
      have h := hleft y
      rwa [hgradV, id_eq] at h
    rw [hV_inv]
    ring
  have hmap : ((μ : ProbabilityMeasure ℝ) : Measure ℝ).map T =
      gaussianReal (1 / 2) (1 / 4 : ℝ≥0) := by
    rw [hT_eq, coe_gaussianRealWasserstein]
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    have hvar : NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
      ext; norm_num
    rw [mul_zero, add_zero, hvar]
  exact ⟨hμ, hres.1, hmap⟩

end ProximalGradientWitnesses

section GaussianAndHessianWitnesses

/-- **Witness 6 (`prop:relative_smoothness_f_to_H`)**: non-degenerate joint domain witness applying
both `prop_relative_smoothness_f_to_H` and `prop_relative_smoothness_f_to_H_nem` on nondegenerate
`Fin 1` Gaussians `S = 1`, `Sk = (4/5) • 1`, `Sk1 = (80/81) • 1`, `λ = 1`, `τ = 1/2`, with
sharp relative smoothness constant `L = 1 + λ * σ_max(S⁻¹) = 2`. -/
theorem prop_relative_smoothness_f_to_H_witness :
    let lam : ℝ := 1
    let τ : ℝ := 1 / 2
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sk : Matrix (Fin 1) (Fin 1) ℝ := (4 / 5 : ℝ) • 1
    let Sk1 : Matrix (Fin 1) (Fin 1) ℝ := (80 / 81 : ℝ) • 1
    let M : Matrix (Fin 1) (Fin 1) ℝ := nemStepMatrix τ S Sk Sk1
    have hS : S.PosDef := Matrix.PosDef.one
    let L := 1 + lam * hS.inv.isHermitian.maxEigenvalue
    L = 2 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      let b := ((Matrix.isHermitian_one (α := ℝ) (n := Fin 1)).sub
        ((Matrix.PosDef.one (n := Fin 1)).smul
          (by norm_num : (0 : ℝ) < 10 / 9)).isHermitian).eigenvalues
      let f' := fun r : ℝ ↦ (S⁻¹ * (M - 1) * Sk).trace +
        r * ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace + ∑ j : Fin 1, b j / (1 - r * b j)
      let h' := fun r : ℝ ↦ ∑ j : Fin 1, b j / (1 - r * b j)
      gaussianInterpFreeEnergy S Sk M s - gaussianInterpFreeEnergy S Sk M t - f' t * (s - t) ≤
        L * (gaussianInterpEntropy Sk M s - gaussianInterpEntropy Sk M t - h' t * (s - t))) ∧
    ((∫ x : EuclideanSpace ℝ (Fin 1), (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk1) +
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk1)).toReal) -
      (∫ x : EuclideanSpace ℝ (Fin 1), (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk) +
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal) -
      ∫ x : EuclideanSpace ℝ (Fin 1),
        ⟪(S⁻¹ - Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk) ≤
      L * ((TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk1)).toReal -
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal -
        ∫ x : EuclideanSpace ℝ (Fin 1),
          ⟪(-Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ
            ∂(multivariateGaussian 0 Sk))) := by
  intro lam τ S Sk Sk1 M hS L
  have hlam : 0 < lam := by norm_num [lam]
  have hSk : Sk.PosDef := hS.smul (by norm_num : (0 : ℝ) < 4 / 5)
  have hSk1 : Sk1.PosDef := hS.smul (by norm_num : (0 : ℝ) < 80 / 81)
  have hSk_inv : Sk⁻¹ = (5 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_left_inv; simp [Sk, smul_smul]
  have hSk1_inv : Sk1⁻¹ = (81 / 80 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_left_inv; simp [Sk1, smul_smul]
  have hA₀ : nemOperator τ S Sk = (9 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [nemOperator_def, hSk_inv, show S⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) from inv_one,
      smul_smul, ← add_smul]
    norm_num [τ]
  have hcong : Sk1⁻¹ = (nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk := by
    rw [hSk1_inv, hA₀, Matrix.transpose_smul, Matrix.transpose_one]
    simp only [Sk, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
  have hM_eq : M = (10 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [M, nemStepMatrix_def, hA₀, Sk1, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    norm_num
  have hM : M.PosDef := by rw [hM_eq]; exact hS.smul (by norm_num : (0 : ℝ) < 10 / 9)
  have hsub_one {a : ℝ} (ha : 0 < 1 - a) :
      a • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (1 : ℝ) • 1 := by
    rw [Matrix.le_iff, ← sub_smul]; exact (hS.smul ha).posSemidef
  have hSk_le : Sk ≤ lam • 1 := by simpa only [lam, one_smul] using hsub_one (by norm_num)
  have hSk1_le : Sk1 ≤ lam • 1 := by simpa only [lam, one_smul] using hsub_one (by norm_num)
  have hcov : M * Sk * Mᵀ = Sk1 := (nem_cov_pushforward_iff τ hS hSk hSk1).2 hcong
  have hL_val : L = 2 := by
    have hmax : hS.inv.isHermitian.maxEigenvalue = 1 := by
      rw [Matrix.PosDef.maxEigenvalue_inv hS]
      dsimp only [S]
      rw [Matrix.IsHermitian.minEigenvalue_one, inv_one]
    dsimp only [L]; rw [hmax]; norm_num [lam]
  have hgen := prop_relative_smoothness_f_to_H hlam hS hSk hM hSk_le (hcov.symm ▸ hSk1_le)
  have hnem := prop_relative_smoothness_f_to_H_nem hlam hS hSk hSk1 hSk_le hSk1_le hcong
    hM.posSemidef
  have eig_congr {A B : Matrix (Fin 1) (Fin 1) ℝ} (hAB : A = B) (hA : A.IsHermitian)
      (hB : B.IsHermitian) : hA.eigenvalues = hB.eigenvalues := by
    subst hAB; rfl
  have hb_eq : (Matrix.isHermitian_one.sub hM.isHermitian).eigenvalues =
      ((Matrix.isHermitian_one (α := ℝ) (n := Fin 1)).sub
        ((Matrix.PosDef.one (n := Fin 1)).smul
          (by norm_num : (0 : ℝ) < 10 / 9)).isHermitian).eigenvalues :=
    eig_congr (by rw [hM_eq]) _ _
  refine ⟨hL_val, fun s hs t ht ↦ ?_, hnem⟩
  have h1 := hgen.1 s hs t ht
  dsimp only at h1 ⊢
  rwa [hb_eq] at h1

/-- **Witness 7 (`prop:hessian` / `hasAccFreeHessianAt_of_closedForm`)**: non-degenerate joint
domain witness on `μ = N(0, 1)`, `F(ν) = (1/2) ∫ x^2 dν`, `G _ x = x`, `K₁ _ _ = id`,
`K₂ _ _ _ = 0`, `S = v = idLp μ`, `t = 0`, `δ = 1`, verifying all hypotheses of
`hasAccFreeHessianAt_of_closedForm` and `⟪H_op v, v⟫_ℝ = 1`. -/
theorem hasAccFreeHessianAt_of_closedForm_witness :
    let μ : WassersteinSpace 2 ℝ := gaussianRealWasserstein 0 1
    let F : WassersteinSpace 2 ℝ → ℝ := halfNormSqEnergy
    let K₁ : WassersteinSpace 2 ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let K₂ : WassersteinSpace 2 ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ _ ↦ 0
    let S : Lp ℝ 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := idLp μ
    let v : Lp ℝ 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := idLp μ
    let t : ℝ := 0
    let hK₁_meas : AEStronglyMeasurable
        (fun x ↦ K₁ (pushforwardMeasure μ (S + t • v)) (S x + t • v x))
        ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := aestronglyMeasurable_const
    let hK₂_meas : AEStronglyMeasurable
        (Function.uncurry fun x y ↦
          K₂ (pushforwardMeasure μ (S + t • v)) (S x + t • v x) (S y + t • v y))
        (((μ : ProbabilityMeasure ℝ) : Measure ℝ).prod
          ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) := aestronglyMeasurable_const
    let H_op := accFreeHessianOp ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
      (fun x ↦ K₁ (pushforwardMeasure μ (S + t • v)) (S x + t • v x))
      (fun x y ↦ K₂ (pushforwardMeasure μ (S + t • v)) (S x + t • v x) (S y + t • v y))
      hK₁_meas hK₂_meas (C₁ := (1 : ℝ)) (C₂ := (0 : ℝ)) (by norm_num)
      (fun _ ↦ ContinuousLinearMap.norm_id_le) (fun _ _ ↦ by simp [K₂])
    HasAccFreeHessianAt F μ S v t H_op ∧
    ⟪H_op v, v⟫_ℝ = 1 := by
  intro μ F K₁ K₂ S v t hK₁_meas hK₂_meas H_op
  let G : WassersteinSpace 2 ℝ → ℝ → ℝ := fun _ x ↦ x
  let δ : ℝ := 1
  have hδ : 0 < δ := one_pos
  have h_grad : ∀ s ∈ Metric.ball t δ,
      ∃ g_s : Lp ℝ 2 ((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure ℝ) : Measure ℝ),
        HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) (pushforwardMeasure μ (S + s • v)) g_s ∧
        (g_s : ℝ → ℝ) =ᵐ[((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure ℝ) : Measure ℝ)]
          G (pushforwardMeasure μ (S + s • v)) := fun s _ ↦
    ⟨idLp _, hasTangentWassersteinGradAt_halfNormSqEnergy _, idLp_ae_eq _⟩
  have hΦ_diff : ∀ᵐ x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ), ∀ s ∈ Metric.ball t δ,
      DifferentiableAt ℝ (fun p : Lp ℝ 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) × ℝ ↦
        tG μ G p.1 p.2) (S + s • v, S x + s • v x) := .of_forall fun x s _ ↦ by
    change DifferentiableAt ℝ (fun p : Lp ℝ 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) × ℝ ↦ p.2) _
    exact differentiableAt_snd
  have hK₁_deriv : ∀ᵐ x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ), ∀ s ∈ Metric.ball t δ,
      HasFDerivAt (fun z ↦ G (pushforwardMeasure μ (S + s • v)) z)
        (K₁ (pushforwardMeasure μ (S + s • v)) (S x + s • v x)) (S x + s • v x) :=
    .of_forall fun x s _ ↦ hasFDerivAt_id (S x + s • v x)
  have hK₂_grad : ∀ᵐ x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ), ∀ s ∈ Metric.ball t δ, ∀ u : ℝ,
      ∃ g : Lp ℝ 2 ((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure ℝ) : Measure ℝ),
        HasTangentWassersteinGradAt (fun ν ↦ (⟪G ν (S x + s • v x), u⟫_ℝ : EReal))
          (pushforwardMeasure μ (S + s • v)) g ∧
        (g : ℝ → ℝ) =ᵐ[((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure ℝ) : Measure ℝ)]
          fun w ↦ (K₂ (pushforwardMeasure μ (S + s • v)) (S x + s • v x) w).adjoint u :=
    .of_forall fun x s _ u ↦ by
      let ρ := pushforwardMeasure μ (S + s • v)
      refine ⟨(0 : Lp ℝ 2 ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)), ?_, ?_⟩
      · refine ⟨hasWassersteinGradAt_iff_littleO.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
          fun ε hε ↦ .of_forall fun ν ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun γ hγ ↦ ?_⟩⟩,
          Submodule.zero_mem _⟩
        have hae : (fun z : ℝ × ℝ ↦
            ⟪(0 : Lp ℝ 2 ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) z.1, z.2 - z.1⟫_ℝ) =ᵐ[γ]
            fun _ ↦ 0 := by
          filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_zero ℝ 2 ((ρ : ProbabilityMeasure ℝ) : Measure ℝ))] with z hz
          simp only [Function.comp_apply] at hz; rw [hz]; simp
        rw [integral_congr_ae hae, integral_zero]
        dsimp only [G]
        simp only [EReal.toReal_coe, sub_self, abs_zero]
        exact mul_nonneg hε.le (dist_nonneg (x := ρ) (y := ν))
      · filter_upwards [Lp.coeFn_zero ℝ 2 ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)] with w hw
        rw [hw, Pi.zero_apply]
        simp [K₂]
  have hacc := hasAccFreeHessianAt_of_closedForm hδ h_grad hΦ_diff hK₁_deriv hK₂_grad hK₁_meas
    hK₂_meas (C₁ := (1 : ℝ)) (C₂ := (0 : ℝ)) (by norm_num)
    (fun _ _ _ ↦ ContinuousLinearMap.norm_id_le) (fun _ _ _ _ ↦ by simp [K₂])
  have hinner : ⟪H_op v, v⟫_ℝ = 1 := by
    rw [inner_accFreeHessianOp]
    have hae : (fun x : ℝ ↦ ⟪∫ y, K₂ (pushforwardMeasure μ (S + t • v)) (S x + t • v x)
        (S y + t • v y) (v y) ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) +
        K₁ (pushforwardMeasure μ (S + t • v)) (S x + t • v x) (v x), v x⟫_ℝ) =ᵐ[
          ((μ : ProbabilityMeasure ℝ) : Measure ℝ)] fun x ↦ ⟪v x, v x⟫_ℝ := by
      refine .of_forall fun x ↦ ?_
      simp [K₁, K₂]
    rw [integral_congr_ae hae, ← L2.inner_def, real_inner_self_eq_norm_sq]
    dsimp only [v, μ]
    rw [norm_sq_idLp_gaussianRealWasserstein]; norm_num
  exact ⟨hacc, hinner⟩

end GaussianAndHessianWitnesses

end Papers.arxiv_2406_08938

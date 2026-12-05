module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.IndependentLearningReturn

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coupled Infinite-Population Exploration Markov Chain and Watched Ergodicity

Formalization of the genuine coupled infinite-population exploration trajectory
`(μ_t, X_t, U_t, X_{t+1}, μ_{t+1})` driven by shared common randomness `w_t ~ P_w`, its exact
invariant law `infCoupledStationaryMeasure`, the Bayes action-independence conditioning identity
to `trainedMeasureInf P x ⊗ₘ pmfTargetKernel (T x u)`, and uniform geometric ergodicity of the
`(x, u)`-watched return-time kernel `returnKernel` for Section 2.2 (`\label{ind_learn_inf}`) of
Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field
Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Coupled step & exploration kernel**: `infCoupledAuxPMF`, `infNextPair`,
  `measurable_infNextPair`, `infCoupledStepKernel`, `isMarkovKernel_infCoupledStepKernel`,
  `infCoupledStepKernel_apply`, `infExploreCoupledKernel`, `isMarkovKernel_infExploreCoupledKernel`.
- **Stationary law & Bayes conditioning**: `infCoupledStationaryMeasure`,
  `isProbabilityMeasure_infCoupledStationaryMeasure`, `invariant_infExploreCoupledKernel`,
  `condProbMeasure_infCoupledStationaryMeasure_map`.
- **Watched return-time ergodicity**: `infExploreCoupledReturnKernel_ergodic`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

section CoupledInfExploration

/-- Given `(μ, x)` and policy `γ`, samples `(u, xNext)` with `u ~ γ x` and `xNext ~ T x u μ`. -/
def infCoupledAuxPMF {X U : Type*} (T : X → U → PMF X → PMF X) (γ : X → PMF U)
    (μ : PMF X) (x : X) : PMF (U × X) :=
  (γ x).bind fun u ↦ (T x u μ).map fun xNext ↦ (u, xNext)

/-- Unfolding formula for `infCoupledAuxPMF`. -/
lemma infCoupledAuxPMF_def {X U : Type*} (T : X → U → PMF X → PMF X) (γ : X → PMF U)
    (μ : PMF X) (x : X) :
    infCoupledAuxPMF T γ μ x =
      (γ x).bind fun u ↦ (T x u μ).map fun xNext ↦ (u, xNext) := (rfl)

/-- Pointwise `ℝ≥0∞` mass of `infCoupledAuxPMF`. -/
theorem infCoupledAuxPMF_apply {X U : Type*} (T : X → U → PMF X → PMF X) (γ : X → PMF U)
    (μ : PMF X) (x : X) (u : U) (xNext : X) :
    infCoupledAuxPMF T γ μ x (u, xNext) = γ x u * T x u μ xNext := by
  classical
  rw [infCoupledAuxPMF_def, PMF.bind_apply]
  have hterm : ∀ u' : U,
      γ x u' * ((T x u' μ).map fun y ↦ (u', y)) (u, xNext) =
        if u' = u then γ x u * T x u μ xNext else 0 := by
    intro u'
    rw [PMF.map_apply]
    by_cases hu : u' = u
    · subst hu
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      rw [tsum_eq_single xNext fun y hy ↦ by simp [Ne.symm hy]]
      simp
    · simp only [hu, ↓reduceIte, Prod.mk.injEq]
      have hz : (fun y : X ↦ if u = u' ∧ xNext = y then (T x u' μ) y else 0) = 0 := by
        funext y; simp [Ne.symm hu]
      rw [hz]
      simp
  simp_rw [hterm]
  rw [tsum_eq_single u fun u' hu' ↦ by simp [hu']]
  simp

/-- Pointwise real mass of `infCoupledAuxPMF`. -/
theorem toReal_infCoupledAuxPMF_apply {X U : Type*} (T : X → U → PMF X → PMF X) (γ : X → PMF U)
    (μ : PMF X) (x : X) (u : U) (xNext : X) :
    (infCoupledAuxPMF T γ μ x (u, xNext)).toReal = (γ x u).toReal * (T x u μ xNext).toReal := by
  rw [infCoupledAuxPMF_apply, ENNReal.toReal_mul]

/-- Deterministic coupling map lifting `((μ, x, w), (u, xNext))` to
`(μ, x, u, xNext, meanFieldStep T μ (γ w))`. -/
def infNextPair {W X U : Type*} (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (p : ((PMF X × X) × W) × (U × X)) : PMF X × X × U × X × PMF X :=
  (p.1.1.1, p.1.1.2, p.2.1, p.2.2, meanFieldStep T p.1.1.1 (γ p.1.2))

/-- Unfolding formula for `infNextPair`. -/
lemma infNextPair_def {W X U : Type*} (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (p : ((PMF X × X) × W) × (U × X)) :
    infNextPair T γ p =
      (p.1.1.1, p.1.1.2, p.2.1, p.2.2, meanFieldStep T p.1.1.1 (γ p.1.2)) := (rfl)

/-- Measurability of `infNextPair` from measurability of `(μ, w) ↦ meanFieldStep T μ (γ w)`. -/
theorem measurable_infNextPair {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [MeasurableSpace X] [MeasurableSpace U]
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2))) :
    Measurable (infNextPair T γ) :=
  (measurable_fst.fst.fst).prodMk <|
    (measurable_fst.fst.snd).prodMk <|
      (measurable_snd.fst).prodMk <|
        (measurable_snd.snd).prodMk <|
          hF.comp ((measurable_fst.fst.fst).prodMk measurable_fst.snd)

private lemma measurable_infCoupledAuxPMF {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U]
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X), Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal)) :
    Measurable (fun q : (PMF X × X) × W ↦
      (infCoupledAuxPMF T (γ q.2) q.1.1 q.1.2).toMeasure) := by
  classical
  cases nonempty_fintype X
  refine measurable_pmf_toMeasure_of_toReal fun p ↦ ?_
  have heq : (fun q : (PMF X × X) × W ↦
        (infCoupledAuxPMF T (γ q.2) q.1.1 q.1.2 p).toReal) =
      fun q ↦ ∑ x' : X, if q.1.2 = x' then
        (γ q.2 x' p.1).toReal * (T x' p.1 q.1.1 p.2).toReal else 0 := by
    funext q
    rw [toReal_infCoupledAuxPMF_apply]
    rw [Finset.sum_eq_single q.1.2 (fun x' _ hx' ↦ by simp [Ne.symm hx'])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun x' _ ↦ ?_
  refine Measurable.ite ((measurableSet_singleton x').preimage (measurable_fst.snd)) ?_
    measurable_const
  exact ((hγ_meas x' p.1).comp measurable_snd).mul
    ((hT_meas x' p.1 p.2).comp measurable_fst.fst)

private def infAuxUxKernel {W X U : Type*} [MeasurableSpace W]
    (mPMF : MeasurableSpace (PMF X)) [MeasurableSpace X] [MeasurableSpace U]
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U) :
    Kernel ((PMF X × X) × W) (U × X) :=
  @dite _ (Measurable (fun q : (PMF X × X) × W ↦
      (infCoupledAuxPMF T (γ q.2) q.1.1 q.1.2).toMeasure))
    (Classical.propDecidable _)
    (fun hm ↦ ⟨fun q ↦ (infCoupledAuxPMF T (γ q.2) q.1.1 q.1.2).toMeasure, hm⟩)
    (fun _ ↦ Kernel.const _ 0)

private lemma infAuxUxKernel_apply {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U]
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X), Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    (q : (PMF X × X) × W) :
    infAuxUxKernel mPMF T γ q = (infCoupledAuxPMF T (γ q.2) q.1.1 q.1.2).toMeasure := by
  have hm := measurable_infCoupledAuxPMF T γ hγ_meas hT_meas
  rw [infAuxUxKernel]
  split_ifs
  rfl

private lemma isMarkovKernel_infAuxUxKernel {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U]
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X), Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal)) :
    IsMarkovKernel (infAuxUxKernel mPMF T γ) := by
  refine ⟨fun q ↦ ?_⟩
  rw [infAuxUxKernel_apply T γ hγ_meas hT_meas q]
  infer_instance

/-- One-step coupled kernel from `(μ, x)` to `(μ, x, u, xNext, meanFieldStep T μ (γ w))`
under common-noise draw `w ~ P_w`. -/
def infCoupledStepKernel {W X U : Type*} [MeasurableSpace W] (mPMF : MeasurableSpace (PMF X))
    [MeasurableSpace X] [MeasurableSpace U] (P_w : Measure W)
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U) :
    Kernel (PMF X × X) (PMF X × X × U × X × PMF X) :=
  @dite _ (Measurable (infNextPair T γ)) (Classical.propDecidable _)
    (fun _hm ↦
      ((Kernel.id ×ₖ infAuxUxKernel mPMF T γ).map (infNextPair T γ)) ∘ₖ
        (Kernel.id ×ₖ Kernel.const (PMF X × X) P_w))
    (fun _ ↦ Kernel.const _ 0)

private lemma infCoupledStepKernel_def {W X U : Type*} [MeasurableSpace W]
    (mPMF : MeasurableSpace (PMF X)) [MeasurableSpace X] [MeasurableSpace U] (P_w : Measure W)
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U) :
    infCoupledStepKernel mPMF P_w T γ =
      @dite _ (Measurable (infNextPair T γ)) (Classical.propDecidable _)
        (fun _hm ↦
          ((Kernel.id ×ₖ infAuxUxKernel mPMF T γ).map (infNextPair T γ)) ∘ₖ
            (Kernel.id ×ₖ Kernel.const (PMF X × X) P_w))
        (fun _ ↦ Kernel.const _ 0) := (rfl)

/-- `infCoupledStepKernel` is a Markov kernel under `IsProbabilityMeasure P_w` and the standard
measurability conditions. -/
theorem isMarkovKernel_infCoupledStepKernel {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U]
    (P_w : Measure W) [IsProbabilityMeasure P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X), Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal)) :
    IsMarkovKernel (infCoupledStepKernel mPMF P_w T γ) := by
  have hmN := measurable_infNextPair T γ hF
  have : IsMarkovKernel (infAuxUxKernel mPMF T γ) :=
    isMarkovKernel_infAuxUxKernel T γ hγ_meas hT_meas
  have : IsMarkovKernel ((Kernel.id ×ₖ infAuxUxKernel mPMF T γ).map (infNextPair T γ)) :=
    Kernel.IsMarkovKernel.map _ hmN
  rw [infCoupledStepKernel_def]
  split_ifs
  exact Kernel.IsMarkovKernel.comp _ _

/-- Exact set-evaluation formula for `infCoupledStepKernel`:
`infCoupledStepKernel mPMF P_w T γ (μ, x) B` integrates the finite sum over `(u, xNext)` of
`γ w x u * T x u μ xNext * 1_{(μ, x, u, xNext, meanFieldStep T μ (γ w)) ∈ B}` against `P_w`. -/
theorem infCoupledStepKernel_apply {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype U] [MeasurableSpace U]
    (P_w : Measure W) [SFinite P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X), Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    (p : PMF X × X) {B : Set (PMF X × X × U × X × PMF X)} (hB : MeasurableSet B) :
    infCoupledStepKernel mPMF P_w T γ p B =
      ∫⁻ w : W, ∑ u : U, ∑ xNext : X,
        B.indicator (fun _ ↦ γ w p.2 u * T p.2 u p.1 xNext)
          (p.1, p.2, u, xNext, meanFieldStep T p.1 (γ w)) ∂P_w := by
  classical
  have hmN := measurable_infNextPair T γ hF
  have : IsMarkovKernel (infAuxUxKernel mPMF T γ) :=
    isMarkovKernel_infAuxUxKernel T γ hγ_meas hT_meas
  rw [infCoupledStepKernel_def]
  split_ifs
  rw [Kernel.comp_apply' _ _ p hB, Kernel.lintegral_prod _ _ p (Kernel.measurable_coe _ hB),
    Kernel.id_apply, Kernel.const_apply,
    lintegral_dirac' p ((Kernel.measurable_coe _ hB).lintegral_prod_right')]
  refine lintegral_congr fun w ↦ ?_
  rw [Kernel.map_apply' _ hmN (p, w) hB,
    show (Kernel.id : Kernel ((PMF X × X) × W) ((PMF X × X) × W)) =
      Kernel.deterministic id measurable_id from rfl,
    Kernel.deterministic_prod_apply' measurable_id _ (p, w) (hmN hB),
    infAuxUxKernel_apply T γ hγ_meas hT_meas (p, w)]
  simp only [id_eq]
  have hpre_eq : Prod.mk (p, w) ⁻¹' (infNextPair T γ ⁻¹' B) =
      {ux : U × X | (p.1, p.2, ux.1, ux.2, meanFieldStep T p.1 (γ w)) ∈ B} := rfl
  have hpre_m : MeasurableSet
      {ux : U × X | (p.1, p.2, ux.1, ux.2, meanFieldStep T p.1 (γ w)) ∈ B} :=
    hpre_eq ▸ hB.preimage (hmN.comp (measurable_const.prodMk measurable_id))
  rw [hpre_eq, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hpre_m,
    PMF.toOuterMeasure_apply_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun xNext _ ↦ ?_
  by_cases hmem : (p.1, p.2, u, xNext, meanFieldStep T p.1 (γ w)) ∈ B
  · simp [hmem, infCoupledAuxPMF_apply]
  · simp [hmem]

/-- Coupled Markov kernel on the full trajectory tuple `(μ_t, X_t, U_t, X_{t+1}, μ_{t+1})`,
advancing from `(μ_{t+1}, X_{t+1}) = (z.2.2.2.2, z.2.2.2.1)`. -/
def infExploreCoupledKernel {W X U : Type*} [MeasurableSpace W] (mPMF : MeasurableSpace (PMF X))
    [MeasurableSpace X] [MeasurableSpace U] (P_w : Measure W)
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U) :
    Kernel (PMF X × X × U × X × PMF X) (PMF X × X × U × X × PMF X) :=
  (infCoupledStepKernel mPMF P_w T γ).comap
    (fun z : PMF X × X × U × X × PMF X ↦ (z.2.2.2.2, z.2.2.2.1))
    (measurable_snd.snd.snd.snd.prodMk measurable_snd.snd.snd.fst)

/-- Unfolding formula for `infExploreCoupledKernel`. -/
lemma infExploreCoupledKernel_def {W X U : Type*} [MeasurableSpace W]
    (mPMF : MeasurableSpace (PMF X)) [MeasurableSpace X] [MeasurableSpace U] (P_w : Measure W)
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U) :
    infExploreCoupledKernel mPMF P_w T γ =
      (infCoupledStepKernel mPMF P_w T γ).comap
        (fun z : PMF X × X × U × X × PMF X ↦ (z.2.2.2.2, z.2.2.2.1))
        (measurable_snd.snd.snd.snd.prodMk measurable_snd.snd.snd.fst) := (rfl)

/-- Pointwise evaluation of `infExploreCoupledKernel` reduces to `infCoupledStepKernel` at
`(z.2.2.2.2, z.2.2.2.1)`. -/
theorem infExploreCoupledKernel_apply {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [MeasurableSpace X] [MeasurableSpace U] (P_w : Measure W)
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (z : PMF X × X × U × X × PMF X) :
    infExploreCoupledKernel mPMF P_w T γ z =
      infCoupledStepKernel mPMF P_w T γ (z.2.2.2.2, z.2.2.2.1) := by
  rw [infExploreCoupledKernel_def, Kernel.comap_apply]

/-- `infExploreCoupledKernel` is a Markov kernel whenever `infCoupledStepKernel` is. -/
theorem isMarkovKernel_infExploreCoupledKernel {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U]
    (P_w : Measure W) [IsProbabilityMeasure P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X), Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal)) :
    IsMarkovKernel (infExploreCoupledKernel mPMF P_w T γ) := by
  have : IsMarkovKernel (infCoupledStepKernel mPMF P_w T γ) :=
    isMarkovKernel_infCoupledStepKernel P_w T γ hF hγ_meas hT_meas
  rw [infExploreCoupledKernel_def]
  infer_instance

private def pmfSelfKernel {X : Type*} [Finite X] (mPMF : MeasurableSpace (PMF X))
    [MeasurableSpace X] : Kernel (PMF X) X :=
  @dite _ (∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal)) (Classical.propDecidable _)
    (fun hm ↦ ⟨fun μ ↦ μ.toMeasure, measurable_pmf_toMeasure_of_toReal hm⟩)
    (fun _ ↦ Kernel.const _ 0)

private lemma pmfSelfKernel_apply {X : Type*} [Finite X] {mPMF : MeasurableSpace (PMF X)}
    [MeasurableSpace X] (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (μ : PMF X) :
    pmfSelfKernel mPMF μ = μ.toMeasure := by
  rw [pmfSelfKernel]
  split_ifs
  rfl

private lemma isMarkovKernel_pmfSelfKernel {X : Type*} [Finite X]
    {mPMF : MeasurableSpace (PMF X)} [MeasurableSpace X]
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal)) :
    IsMarkovKernel (pmfSelfKernel mPMF) := by
  refine ⟨fun μ ↦ ?_⟩
  rw [pmfSelfKernel_apply hm_eval μ]
  infer_instance

/-- Stationary probability measure on `(μ_t, X_t, U_t, X_{t+1}, μ_{t+1})` induced by an
invariant measure `P` of `commonNoiseMfKernel`, drawing `X_t ~ μ_t` and stepping one step via
`infCoupledStepKernel`. -/
def infCoupledStationaryMeasure {W X U : Type*} [MeasurableSpace W]
    (mPMF : MeasurableSpace (PMF X)) [Finite X] [MeasurableSpace X] [MeasurableSpace U]
    (P_w : Measure W) (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (P : Measure (PMF X)) :
    Measure (PMF X × X × U × X × PMF X) :=
  infCoupledStepKernel mPMF P_w T γ ∘ₘ (P ⊗ₘ pmfSelfKernel mPMF)

private lemma infCoupledStationaryMeasure_def {W X U : Type*} [MeasurableSpace W]
    (mPMF : MeasurableSpace (PMF X)) [Finite X] [MeasurableSpace X] [MeasurableSpace U]
    (P_w : Measure W) (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (P : Measure (PMF X)) :
    infCoupledStationaryMeasure mPMF P_w T γ P =
      infCoupledStepKernel mPMF P_w T γ ∘ₘ (P ⊗ₘ pmfSelfKernel mPMF) := (rfl)

/-- `infCoupledStationaryMeasure` is a probability measure under standard hypotheses. -/
theorem isProbabilityMeasure_infCoupledStationaryMeasure {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U]
    (P_w : Measure W) [IsProbabilityMeasure P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P]
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X), Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal)) :
    IsProbabilityMeasure (infCoupledStationaryMeasure mPMF P_w T γ P) := by
  have : IsMarkovKernel (pmfSelfKernel mPMF) := isMarkovKernel_pmfSelfKernel hm_eval
  have : IsMarkovKernel (infCoupledStepKernel mPMF P_w T γ) :=
    isMarkovKernel_infCoupledStepKernel P_w T γ hF hγ_meas hT_meas
  rw [infCoupledStationaryMeasure_def]
  infer_instance

/-- Exact set-evaluation formula for `infCoupledStationaryMeasure`. -/
theorem infCoupledStationaryMeasure_apply {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype U] [MeasurableSpace U]
    (P_w : Measure W) [IsProbabilityMeasure P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P]
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X), Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    {B : Set (PMF X × X × U × X × PMF X)} (hB : MeasurableSet B) :
    infCoupledStationaryMeasure mPMF P_w T γ P B =
      ∫⁻ μ : PMF X, ∑ x' : X, μ x' *
        ∫⁻ w : W, ∑ u : U, ∑ xNext : X,
          B.indicator (fun _ ↦ γ w x' u * T x' u μ xNext)
            (μ, x', u, xNext, meanFieldStep T μ (γ w)) ∂P_w ∂P := by
  classical
  have : IsMarkovKernel (pmfSelfKernel mPMF) := isMarkovKernel_pmfSelfKernel hm_eval
  have : IsMarkovKernel (infCoupledStepKernel mPMF P_w T γ) :=
    isMarkovKernel_infCoupledStepKernel P_w T γ hF hγ_meas hT_meas
  rw [infCoupledStationaryMeasure_def, Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.lintegral_compProd (Kernel.measurable_coe _ hB)]
  refine lintegral_congr fun μ ↦ ?_
  rw [pmfSelfKernel_apply hm_eval μ]
  have hf_eq : ∀ x' : X, μ.toMeasure {x'} *
        (infCoupledStepKernel mPMF P_w T γ (μ, x') B) =
      μ x' * ∫⁻ w : W, ∑ u : U, ∑ xNext : X,
        B.indicator (fun _ ↦ γ w x' u * T x' u μ xNext)
          (μ, x', u, xNext, meanFieldStep T μ (γ w)) ∂P_w := fun x' ↦ by
    rw [μ.toMeasure_apply_singleton x' (measurableSet_singleton x'),
      infCoupledStepKernel_apply P_w T γ hF hγ_meas hT_meas (μ, x') hB]
  have hsum : ∫⁻ x' : X, infCoupledStepKernel mPMF P_w T γ (μ, x') B ∂μ.toMeasure =
      ∑ x' : X, μ.toMeasure {x'} * infCoupledStepKernel mPMF P_w T γ (μ, x') B := by
    have hdisj : Pairwise fun a b : X ↦ Disjoint ({a} : Set X) ({b} : Set X) :=
      fun _ _ h ↦ Set.disjoint_singleton.mpr h
    have huniv : (Set.univ : Set X) = ⋃ a : X, {a} := by ext a; simp
    rw [← setLIntegral_univ, huniv,
      lintegral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj]
    simp_rw [lintegral_singleton, mul_comm]
    exact tsum_fintype _
  rw [hsum]
  exact Finset.sum_congr rfl fun x' _ ↦ hf_eq x'

/-- **Invariance of `infCoupledStationaryMeasure`**: if `P` is invariant under
`commonNoiseMfKernel mPMF T P_w γ`, then `infCoupledStationaryMeasure mPMF P_w T γ P` is
invariant under `infExploreCoupledKernel mPMF P_w T γ`. -/
theorem invariant_infExploreCoupledKernel {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U]
    (P_w : Measure W) [IsProbabilityMeasure P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P]
    (hP_inv : (commonNoiseMfKernel mPMF T P_w γ).Invariant P)
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X), Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal)) :
    (infExploreCoupledKernel mPMF P_w T γ).Invariant
      (infCoupledStationaryMeasure mPMF P_w T γ P) := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype U
  have : IsMarkovKernel (pmfSelfKernel mPMF) := isMarkovKernel_pmfSelfKernel hm_eval
  have : IsMarkovKernel (infCoupledStepKernel mPMF P_w T γ) :=
    isMarkovKernel_infCoupledStepKernel P_w T γ hF hγ_meas hT_meas
  let proj : PMF X × X × U × X × PMF X → PMF X × X := fun z ↦ (z.2.2.2.2, z.2.2.2.1)
  have hproj_meas : Measurable proj :=
    measurable_snd.snd.snd.snd.prodMk measurable_snd.snd.snd.fst
  have hmap_init : (infCoupledStationaryMeasure mPMF P_w T γ P).map proj =
      P ⊗ₘ pmfSelfKernel mPMF := by
    ext C hC
    rw [Measure.map_apply hproj_meas hC,
      infCoupledStationaryMeasure_apply P_w T γ hm_eval hF hγ_meas hT_meas (hC.preimage hproj_meas)]
    have hinner_eq : ∀ μ : PMF X,
        (∑ x' : X, μ x' * ∫⁻ w : W, ∑ u : U, ∑ xNext : X,
          (proj ⁻¹' C).indicator (fun _ ↦ γ w x' u * T x' u μ xNext)
            (μ, x', u, xNext, meanFieldStep T μ (γ w)) ∂P_w) =
        ∫⁻ w : W, ∑ xNext : X,
          C.indicator (fun _ ↦ meanFieldStep T μ (γ w) xNext)
            (meanFieldStep T μ (γ w), xNext) ∂P_w := by
      intro μ
      have hf_meas : ∀ x' : X, Measurable (fun w : W ↦
          ∑ u : U, ∑ xNext : X,
            C.indicator (fun _ ↦ γ w x' u * T x' u μ xNext)
              (meanFieldStep T μ (γ w), xNext)) := fun x' ↦ by
        refine Finset.measurable_sum _ fun u _ ↦ Finset.measurable_sum _ fun xNext _ ↦ ?_
        have hmem : MeasurableSet {w : W | (meanFieldStep T μ (γ w), xNext) ∈ C} :=
          hC.preimage ((hF.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const)
        have hg : Measurable (fun w : W ↦ γ w x' u) := by
          have : (fun w : W ↦ γ w x' u) = fun w ↦ ENNReal.ofReal (γ w x' u).toReal :=
            funext fun w ↦ (ENNReal.ofReal_toReal ((γ w x').apply_ne_top u)).symm
          rw [this]; exact ENNReal.measurable_ofReal.comp (hγ_meas x' u)
        have heq_ite : (fun w : W ↦
              C.indicator (fun _ ↦ γ w x' u * T x' u μ xNext)
                (meanFieldStep T μ (γ w), xNext)) =
            fun w : W ↦ if (meanFieldStep T μ (γ w), xNext) ∈ C
              then γ w x' u * T x' u μ xNext else 0 := by
          funext w; by_cases hw : (meanFieldStep T μ (γ w), xNext) ∈ C <;> simp [hw]
        rw [heq_ite]
        exact Measurable.ite hmem (hg.mul_const _) measurable_const
      have hpre_simp : ∀ x' w u xNext,
          (proj ⁻¹' C).indicator (fun _ ↦ γ w x' u * T x' u μ xNext)
            (μ, x', u, xNext, meanFieldStep T μ (γ w)) =
            C.indicator (fun _ ↦ γ w x' u * T x' u μ xNext)
              (meanFieldStep T μ (γ w), xNext) := fun _ _ _ _ ↦ rfl
      simp_rw [hpre_simp]
      simp_rw [← lintegral_const_mul _ (hf_meas _)]
      rw [← lintegral_finsetSum _ fun x' _ ↦ (hf_meas x').const_mul _]
      refine lintegral_congr fun w ↦ ?_
      simp_rw [Finset.mul_sum]
      have hcomm1 : (∑ x' : X, ∑ u : U, ∑ xNext : X,
            μ x' * C.indicator (fun _ ↦ γ w x' u * T x' u μ xNext)
              (meanFieldStep T μ (γ w), xNext)) =
          ∑ x' : X, ∑ xNext : X, ∑ u : U,
            μ x' * C.indicator (fun _ ↦ γ w x' u * T x' u μ xNext)
              (meanFieldStep T μ (γ w), xNext) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hcomm1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun xNext _ ↦ ?_
      by_cases hc : (meanFieldStep T μ (γ w), xNext) ∈ C
      · simp only [hc, Set.indicator_of_mem]
        rw [meanFieldStep_def, PMF.bind_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [policyStepKernel_def, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
      · simp [hc]
    simp_rw [hinner_eq]
    let g : PMF X → ℝ≥0∞ := fun μ' ↦ pmfSelfKernel mPMF μ' (Prod.mk μ' ⁻¹' C)
    have hg_meas : Measurable g := Kernel.measurable_kernel_prodMk_left hC
    have hg_eq : ∀ μ' : PMF X,
        (∑ xNext : X, C.indicator (fun _ ↦ μ' xNext) (μ', xNext)) = g μ' := fun μ' ↦ by
      dsimp only [g]
      have hpre_m : MeasurableSet (Prod.mk μ' ⁻¹' C) :=
        hC.preimage (measurable_const.prodMk measurable_id)
      rw [pmfSelfKernel_apply hm_eval μ',
        PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hpre_m,
        PMF.toOuterMeasure_apply_fintype]
      refine Finset.sum_congr rfl fun xNext _ ↦ ?_
      by_cases hxN : (μ', xNext) ∈ C <;> simp [hxN]
    have hcomp_eq : ∀ μ : PMF X,
        (∫⁻ w : W, ∑ xNext : X,
          C.indicator (fun _ ↦ meanFieldStep T μ (γ w) xNext)
            (meanFieldStep T μ (γ w), xNext) ∂P_w) =
          ∫⁻ μ' : PMF X, g μ' ∂(commonNoiseMfKernel mPMF T P_w γ μ) := fun μ ↦ by
      simp_rw [hg_eq]
      have hFp : Measurable (fun w : W ↦ meanFieldStep T μ (γ w)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      rw [commonNoiseMfKernel_apply T P_w γ hF μ, lintegral_map hg_meas hFp]
    simp_rw [hcomp_eq]
    rw [← Measure.lintegral_bind (Kernel.aemeasurable _) hg_meas.aemeasurable, hP_inv.def,
      Measure.compProd_apply hC]
  rw [Kernel.Invariant, infExploreCoupledKernel_def, infCoupledStationaryMeasure_def]
  ext B hB
  have h1 : ((infCoupledStepKernel mPMF P_w T γ).comap proj hproj_meas) ∘ₘ
      infCoupledStationaryMeasure mPMF P_w T γ P =
      infCoupledStepKernel mPMF P_w T γ ∘ₘ
        ((infCoupledStationaryMeasure mPMF P_w T γ P).map proj) := by
    ext S hS
    rw [Measure.bind_apply hS (Kernel.aemeasurable _),
      Measure.bind_apply hS (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hS) hproj_meas]
    rfl
  rw [← infCoupledStationaryMeasure_def, h1, hmap_init]
  rfl

private lemma lintegral_pmf_eval_eq_ofReal {S X : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {K : S → PMF X} {x : X}
    (hm : Measurable (fun s ↦ (K s x).toReal)) :
    (∫⁻ s, K s x ∂μ) = ENNReal.ofReal (∫ s, (K s x).toReal ∂μ) := by
  have heq : (fun s ↦ K s x) = fun s ↦ ENNReal.ofReal (K s x).toReal :=
    funext fun s ↦ (ENNReal.ofReal_toReal ((K s).apply_ne_top x)).symm
  have hint : Integrable (fun s ↦ (K s x).toReal) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top ((K s).coe_le_one x))
  have hnn : 0 ≤ᵐ[μ] fun s ↦ (K s x).toReal := Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  rw [heq, ofReal_integral_eq_lintegral_ofReal hint hnn]

/-- **Coupled Bayes action-independence identity (`\label{learned_set_ind}`)**: conditioning the
stationary coupled measure `infCoupledStationaryMeasure mPMF P_w T γ P` on `{z | z.2.1 = x ∧
z.2.2.1 = u}` assigns positive mass `(∫ ν, (ν x).toReal ∂P) * (∫ w, (γ w x u).toReal ∂P_w)`
and pushes forward along `z ↦ (z.1, z.2.2.2.1)` (`(μ_t, X_{t+1})`) to
`trainedMeasureInf P x ⊗ₘ pmfTargetKernel (T x u)`. -/
theorem condProbMeasure_infCoupledStationaryMeasure_map {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    (P_w : Measure W) [IsProbabilityMeasure P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P] {x : X} {u : U}
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X),
      Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    (hx_pos : 0 < ∫ ν, (ν x).toReal ∂P)
    (hexp : 0 < ∫ w, (γ w x u).toReal ∂P_w) :
    let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
    let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
    πStat.real A = (∫ ν, (ν x).toReal ∂P) * (∫ w, (γ w x u).toReal ∂P_w) ∧
      0 < πStat.real A ∧
      IsProbabilityMeasure (condProbMeasure πStat A) ∧
      (condProbMeasure πStat A).map (fun z ↦ (z.1, z.2.2.2.1)) =
        trainedMeasureInf P x ⊗ₘ pmfTargetKernel (T x u) := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype U
  have : IsProbabilityMeasure (infCoupledStationaryMeasure mPMF P_w T γ P) :=
    isProbabilityMeasure_infCoupledStationaryMeasure P_w T γ hm_eval hF hγ_meas hT_meas
  have : IsMarkovKernel (pmfTargetKernel (T x u)) :=
    isMarkovKernel_pmfTargetKernel (hT_meas x u)
  have : IsProbabilityMeasure (trainedMeasureInf P x) :=
    isProbabilityMeasure_trainedMeasureInf (hm_eval x) hx_pos
  intro πStat A
  have hA_meas : MeasurableSet A :=
    ((measurableSet_singleton x).preimage measurable_snd.fst).inter
      ((measurableSet_singleton u).preimage measurable_snd.snd.fst)
  have hq_meas : Measurable (fun z : PMF X × X × U × X × PMF X ↦ (z.1, z.2.2.2.1)) :=
    measurable_fst.prodMk measurable_snd.snd.snd.fst
  have hm_eval_ennreal : ∀ x' : X, Measurable (fun μ : PMF X ↦ μ x') := fun x' ↦ by
    have : (fun μ : PMF X ↦ μ x') = fun μ ↦ ENNReal.ofReal (μ x').toReal :=
      funext fun μ ↦ (ENNReal.ofReal_toReal (μ.apply_ne_top x')).symm
    rw [this]
    exact ENNReal.measurable_ofReal.comp (hm_eval x')
  let cu : ℝ≥0∞ := ∫⁻ w : W, γ w x u ∂P_w
  let cx : ℝ≥0∞ := ∫⁻ ν : PMF X, ν x ∂P
  have hcu_eq : cu = ENNReal.ofReal (∫ w, (γ w x u).toReal ∂P_w) :=
    lintegral_pmf_eval_eq_ofReal (hγ_meas x u)
  have hcx_eq : cx = ENNReal.ofReal (∫ ν, (ν x).toReal ∂P) :=
    lintegral_pmf_eval_eq_ofReal (hm_eval x)
  have hcu_pos : cu ≠ 0 := by rw [hcu_eq]; exact (ENNReal.ofReal_pos.mpr hexp).ne'
  have hcu_top : cu ≠ ∞ := by rw [hcu_eq]; exact ENNReal.ofReal_ne_top
  have hinter : ∀ {B : Set (PMF X × X)}, MeasurableSet B →
      πStat ((fun z ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A) =
        cu * ∫⁻ μ : PMF X, μ x * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B) ∂P := by
    intro B hB
    have hS : MeasurableSet ((fun z : PMF X × X × U × X × PMF X ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A) :=
      (hB.preimage hq_meas).inter hA_meas
    rw [infCoupledStationaryMeasure_apply P_w T γ hm_eval hF hγ_meas hT_meas hS]
    have hinner : ∀ μ : PMF X,
        (∑ x' : X, μ x' * ∫⁻ w : W, ∑ u' : U, ∑ xNext : X,
          ((fun z ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A).indicator
            (fun _ ↦ γ w x' u' * T x' u' μ xNext)
            (μ, x', u', xNext, meanFieldStep T μ (γ w)) ∂P_w) =
          cu * (μ x * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B)) := fun μ ↦ by
      have hterm : ∀ x' : X,
          (μ x' * ∫⁻ w : W, ∑ u' : U, ∑ xNext : X,
            ((fun z ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A).indicator
              (fun _ ↦ γ w x' u' * T x' u' μ xNext)
              (μ, x', u', xNext, meanFieldStep T μ (γ w)) ∂P_w) =
            if x' = x then
              μ x * (cu * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B))
            else 0 := fun x' ↦ by
        by_cases hx' : x' = x
        · subst x'
          simp only [↓reduceIte]
          congr 1
          have hsum_w : ∀ w : W,
              (∑ u' : U, ∑ xNext : X,
                ((fun z ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A).indicator
                  (fun _ ↦ γ w x u' * T x u' μ xNext)
                  (μ, x, u', xNext, meanFieldStep T μ (γ w))) =
                γ w x u * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B) := fun w ↦ by
            have hsum_u : ∀ u' : U,
                (∑ xNext : X,
                  ((fun z ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A).indicator
                    (fun _ ↦ γ w x u' * T x u' μ xNext)
                    (μ, x, u', xNext, meanFieldStep T μ (γ w))) =
                  if u' = u then γ w x u * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B)
                  else 0 := fun u' ↦ by
              by_cases hu' : u' = u
              · subst u'
                simp only [↓reduceIte]
                have hpre_m : MeasurableSet (Prod.mk μ ⁻¹' B) :=
                  hB.preimage (measurable_const.prodMk measurable_id)
                rw [pmfTargetKernel_apply (hT_meas x u) μ,
                  PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hpre_m,
                  PMF.toOuterMeasure_apply_fintype, Finset.mul_sum]
                refine Finset.sum_congr rfl fun xNext _ ↦ ?_
                by_cases hxN : (μ, xNext) ∈ B <;> simp [A, hxN]
              · simp only [hu', ↓reduceIte]
                refine Finset.sum_eq_zero fun xNext _ ↦ Set.indicator_of_notMem ?_ _
                simp [A, hu']
            simp_rw [hsum_u]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp_rw [hsum_w]
          exact lintegral_mul_const _ (by
            have : (fun w : W ↦ γ w x u) = fun w ↦ ENNReal.ofReal (γ w x u).toReal :=
              funext fun w ↦ (ENNReal.ofReal_toReal ((γ w x).apply_ne_top u)).symm
            rw [this]
            exact ENNReal.measurable_ofReal.comp (hγ_meas x u))
        · have h0 : ∀ (w : W) (u' : U) (xNext : X),
              (μ, x', u', xNext, meanFieldStep T μ (γ w)) ∉
                (fun z ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A := fun _ _ _ hmem ↦ hx' hmem.2.1
          simp only [hx', ↓reduceIte, mul_eq_zero]
          right
          have hzero : (fun w : W ↦ ∑ u' : U, ∑ xNext : X,
              ((fun z ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A).indicator
                (fun _ ↦ γ w x' u' * T x' u' μ xNext)
                (μ, x', u', xNext, meanFieldStep T μ (γ w))) = fun _ ↦ 0 := by
            funext w
            refine Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun xNext _ ↦ ?_
            exact Set.indicator_of_notMem (h0 w u' xNext) _
          rw [hzero]
          exact lintegral_zero
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ac_rfl
    simp_rw [hinner]
    refine lintegral_const_mul _ ?_
    exact (hm_eval_ennreal x).mul (Kernel.measurable_kernel_prodMk_left hB)
  have hpiA : πStat A = cu * cx := by
    have h1 := hinter MeasurableSet.univ
    simp only [Set.preimage_univ, Set.univ_inter, measure_univ, mul_one] at h1
    exact h1
  have hrealA : πStat.real A = (∫ ν, (ν x).toReal ∂P) * (∫ w, (γ w x u).toReal ∂P_w) := by
    rw [Measure.real, hpiA, ENNReal.toReal_mul, hcu_eq, hcx_eq, ENNReal.toReal_ofReal hexp.le,
      ENNReal.toReal_ofReal hx_pos.le, mul_comm]
  have hposA : 0 < πStat.real A := hrealA.symm ▸ mul_pos hx_pos hexp
  refine ⟨hrealA, hposA, isProbabilityMeasure_condProbMeasure hposA, ?_⟩
  ext B hB
  rw [Measure.map_apply hq_meas hB, condProbMeasure_def, smul_apply,
    Measure.restrict_apply (hB.preimage hq_meas), smul_eq_mul,
    show ((fun z : PMF X × X × U × X × PMF X ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A) =
      (fun z ↦ (z.1, z.2.2.2.1)) ⁻¹' B ∩ A from rfl,
    hinter hB, hpiA, ENNReal.mul_inv (Or.inl hcu_pos) (Or.inl hcu_top)]
  have hcancel : (cu⁻¹ * cx⁻¹) *
        (cu * ∫⁻ μ : PMF X, μ x * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B) ∂P) =
      cx⁻¹ * ∫⁻ μ : PMF X, μ x * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B) ∂P := by
    calc (cu⁻¹ * cx⁻¹) *
          (cu * ∫⁻ μ : PMF X, μ x * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B) ∂P)
        = (cu⁻¹ * cu) *
            (cx⁻¹ * ∫⁻ μ : PMF X, μ x * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B) ∂P) := by
          ac_rfl
      _ = 1 * (cx⁻¹ * ∫⁻ μ : PMF X, μ x * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B) ∂P) := by
          rw [ENNReal.inv_mul_cancel hcu_pos hcu_top]
      _ = cx⁻¹ * ∫⁻ μ : PMF X, μ x * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B) ∂P :=
          one_mul _
  rw [hcancel, Measure.compProd_apply hB, trainedMeasureInf_def]
  have hd_meas : Measurable
      (fun μ : PMF X ↦ ENNReal.ofReal ((μ x).toReal / ∫ ν, (ν x).toReal ∂P)) :=
    ENNReal.measurable_ofReal.comp ((hm_eval x).div_const _)
  rw [lintegral_withDensity_eq_lintegral_mul P hd_meas (Kernel.measurable_kernel_prodMk_left hB)]
  have hd_eq : ∀ μ : PMF X,
      ENNReal.ofReal ((μ x).toReal / ∫ ν, (ν x).toReal ∂P) *
          pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B) =
        cx⁻¹ * (μ x * pmfTargetKernel (T x u) μ (Prod.mk μ ⁻¹' B)) := fun μ ↦ by
    rw [ENNReal.ofReal_div_of_pos hx_pos, ← hcx_eq,
      ENNReal.ofReal_toReal (μ.apply_ne_top x), div_eq_mul_inv]
    ac_rfl
  simp only [Pi.mul_apply, hd_eq]
  exact (lintegral_const_mul _
    ((hm_eval_ennreal x).mul (Kernel.measurable_kernel_prodMk_left hB))).symm

private lemma avoid_pow_le_pow_coupled {Z : Type*} [MeasurableSpace Z] (κ : Kernel Z Z)
    {A : Set Z} (hA : MeasurableSet A) :
    ∀ (m : ℕ) (z : Z), (κ.restrict hA.compl ^ m) z ≤ (κ ^ m) z := by
  intro m
  induction m with
  | zero =>
    intro z
    simp [Kernel.one_def, Kernel.id_apply]
  | succ m ih =>
    intro z
    refine Measure.le_iff.mpr fun B hB ↦ ?_
    have hpow1 : (κ.restrict hA.compl ^ (m + 1) : Kernel Z Z) =
        κ.restrict hA.compl ∘ₖ (κ.restrict hA.compl ^ m) := by
      simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add (κ.restrict hA.compl) 1 m
    have hpow2 : (κ ^ (m + 1) : Kernel Z Z) = κ ∘ₖ (κ ^ m) := by
      simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add κ 1 m
    rw [hpow1, hpow2, Kernel.comp_apply' _ _ z hB, Kernel.comp_apply' _ _ z hB]
    have hpt : ∀ y : Z, κ.restrict hA.compl y B ≤ κ y B := fun y ↦ by
      rw [Kernel.restrict_apply' κ hA.compl y hB]
      exact measure_mono Set.inter_subset_left
    exact lintegral_mono' (ih z) hpt

/-- **General bottleneck uniform geometric ergodicity transfer for `returnKernel`**: if every
state `y` in a measurable bottleneck fibre `E` has the same transition distribution `κ zStar`,
every state hits `E` in one step with probability `≥ ε₀ > 0`, and `returnKernel κ hA zStar E ≥
p_self > 0`, then `A` is uniformly visited in `L` steps, `π.real A > 0`, `returnKernel κ hA` is a
Markov kernel leaving `condProbMeasure π A` invariant, and `returnKernel κ hA` converges to
`condProbMeasure π A` in total variation at a uniform geometric rate `K_erg * ρ ^ k`. -/
theorem returnKernel_ergodic_of_const_fibre {Z : Type*} [MeasurableSpace Z]
    {κ : Kernel Z Z} [IsMarkovKernel κ] {π : Measure Z} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {A E : Set Z} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {zStar : Z} (hconst : ∀ y ∈ E, κ y = κ zStar)
    {ε₀ p_self : ℝ} (hε₀ : 0 < ε₀) (hp : 0 < p_self)
    (hhitE : ∀ z : Z, ENNReal.ofReal ε₀ ≤ κ z E)
    (hself : ENNReal.ofReal p_self ≤ returnKernel κ hA zStar E) :
    ∃ (L : ℕ) (δ_hit K_erg ρ : ℝ), 0 < L ∧ 0 < δ_hit ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ z : Z, ENNReal.ofReal δ_hit ≤ ((κ ^ L) z) A) ∧
      0 < π.real A ∧
      IsMarkovKernel (returnKernel κ hA) ∧
      IsProbabilityMeasure (condProbMeasure π A) ∧
      (returnKernel κ hA).Invariant (condProbMeasure π A) ∧
      ∀ (k : ℕ) (z : Z),
        tvDist (((returnKernel κ hA) ^ k) z) (condProbMeasure π A) ≤ K_erg * ρ ^ k := by
  have hm₀_ex : ∃ m₀ : ℕ, 0 < (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m₀)) zStar) E := by
    by_contra hnone
    push Not at hnone
    have hzero : returnKernel κ hA zStar E = 0 := by
      rw [returnKernel_def, Kernel.sum_apply, Measure.sum_apply _ hE]
      exact tsum_eq_zero_iff.mpr fun m ↦ le_antisymm (hnone m) bot_le
    have hlt := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) hself
    rw [hzero] at hlt
    exact (lt_irrefl (0 : ℝ≥0∞)) hlt
  obtain ⟨m₀, hm₀_pos⟩ := hm₀_ex
  have hstep_pos : 0 < ((κ ^ (m₀ + 1)) zStar) A := by
    have hle : (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m₀)) zStar) E ≤
        ((κ ^ (m₀ + 1)) zStar) A := by
      have hpow : (κ ^ (m₀ + 1) : Kernel Z Z) = κ ∘ₖ (κ ^ m₀) := by
        simpa only [Nat.add_comm m₀ 1, pow_one] using Kernel.pow_add κ 1 m₀
      rw [Kernel.comp_apply' _ _ zStar hE, hpow, Kernel.comp_apply' _ _ zStar hA]
      refine lintegral_mono' (avoid_pow_le_pow_coupled κ hA m₀ zStar) fun y ↦ ?_
      rw [Kernel.restrict_apply' κ hA y hE]
      exact measure_mono Set.inter_subset_right
    exact lt_of_lt_of_le hm₀_pos hle
  let q₀ : ℝ := (((κ ^ (m₀ + 1)) zStar) A).toReal
  have hq₀_top : ((κ ^ (m₀ + 1)) zStar) A ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt prob_le_one ENNReal.one_lt_top)
  have hq₀_pos : 0 < q₀ := ENNReal.toReal_pos hstep_pos.ne' hq₀_top
  have hq₀_eq : ENNReal.ofReal q₀ = ((κ ^ (m₀ + 1)) zStar) A :=
    ENNReal.ofReal_toReal hq₀_top
  let L : ℕ := m₀ + 2
  let δ_hit : ℝ := ε₀ * q₀
  have hL_pos : 0 < L := by omega
  have hδ_pos : 0 < δ_hit := mul_pos hε₀ hq₀_pos
  have hA_lb : ∀ z : Z, ENNReal.ofReal δ_hit ≤ ((κ ^ L) z) A := fun z ↦ by
    have hpowL : (κ ^ L : Kernel Z Z) = (κ ^ (m₀ + 1)) ∘ₖ κ := by
      simpa only [L, pow_one] using Kernel.pow_add κ (m₀ + 1) 1
    rw [hpowL, Kernel.comp_apply' _ _ z hA]
    have hfibre : ∀ y ∈ E, ((κ ^ (m₀ + 1)) y) A = ((κ ^ (m₀ + 1)) zStar) A := fun y hy ↦ by
      have hpow1 : (κ ^ (m₀ + 1) : Kernel Z Z) = (κ ^ m₀) ∘ₖ κ := by
        simpa only [pow_one] using Kernel.pow_add κ m₀ 1
      rw [hpow1, Kernel.comp_apply' _ _ y hA, Kernel.comp_apply' _ _ zStar hA, hconst y hy]
    calc ENNReal.ofReal δ_hit
        = ENNReal.ofReal q₀ * ENNReal.ofReal ε₀ := by
          rw [ENNReal.ofReal_mul hε₀.le, mul_comm]
      _ ≤ ((κ ^ (m₀ + 1)) zStar) A * κ z E := by
          rw [hq₀_eq]
          gcongr
          exact hhitE z
      _ = ∫⁻ _y in E, ((κ ^ (m₀ + 1)) zStar) A ∂(κ z) := by
          rw [setLIntegral_const, mul_comm]
      _ = ∫⁻ y in E, ((κ ^ (m₀ + 1)) y) A ∂(κ z) :=
          setLIntegral_congr_fun hE fun y hy ↦ (hfibre y hy).symm
      _ ≤ ∫⁻ y, ((κ ^ (m₀ + 1)) y) A ∂(κ z) := setLIntegral_le_lintegral _ _
  have hmk_ret : IsMarkovKernel (returnKernel κ hA) :=
    isMarkovKernel_returnKernel_of_pow hA hL_pos hδ_pos hA_lb
  have hπA_pos : 0 < π.real A := by
    have h1 : ENNReal.ofReal δ_hit ≤ π A := by
      rw [← hπ.pow_comp L, Measure.bind_apply hA (Kernel.aemeasurable _)]
      calc ENNReal.ofReal δ_hit
          = ∫⁻ _z, ENNReal.ofReal δ_hit ∂π := by simp
        _ ≤ ∫⁻ z, ((κ ^ L) z) A ∂π := lintegral_mono hA_lb
    rw [Measure.real]
    exact ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hδ_pos).trans_le h1).ne'
      (measure_ne_top π A)
  obtain ⟨hprob_cond, hinv_ret⟩ :=
    invariant_returnKernel_of_pow hπ hA hπA_pos hL_pos hδ_pos hA_lb
  have hD2 : IsDoeblinMinorized ((returnKernel κ hA) ^ 2) ((ε₀ / 2) * p_self)
      (returnKernel κ hA zStar) :=
    isDoeblinMinorized_returnKernel_sq_of_fibre hA hE hconst hε₀ hp hhitE hself
  obtain ⟨K_erg, ρ, hρ0, hρ1, herg⟩ :=
    tvDist_pow_le_of_doeblin_pow zero_lt_two (mul_pos (half_pos hε₀) hp) hD2 hinv_ret
  exact ⟨L, δ_hit, K_erg, ρ, hL_pos, hδ_pos, hρ0, hρ1, hA_lb, hπA_pos, hmk_ret, hprob_cond,
    hinv_ret, herg⟩

private lemma measurableSet_pmf_singleton_of_eval {X : Type*} [Finite X]
    {mPMF : MeasurableSpace (PMF X)}
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal)) (μStar : PMF X) :
    MeasurableSet ({μStar} : Set (PMF X)) := by
  classical
  cases nonempty_fintype X
  have heq : ({μStar} : Set (PMF X)) =
      ⋂ j : X, (fun μ : PMF X ↦ (μ j).toReal) ⁻¹' {(μStar j).toReal} := by
    ext μ
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun h j ↦ h ▸ rfl, fun h ↦ ?_⟩
    ext j
    exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top j) (μStar.apply_ne_top j)).mp (h j)
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ (measurableSet_singleton _).preimage (hm_eval j)

private lemma infExploreCoupledKernel_apply_bottleneck {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U]
    (P_w : Measure W) [SFinite P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X),
      Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    (μStar : PMF X) (xStar : X) (z : PMF X × X × U × X × PMF X) :
    infExploreCoupledKernel mPMF P_w T γ z
        {y | y.2.2.2.2 = μStar ∧ y.2.2.2.1 = xStar} =
      ∫⁻ w in {w | meanFieldStep T z.2.2.2.2 (γ w) = μStar},
        policyStepKernel T z.2.2.2.2 (γ w) z.2.2.2.1 xStar ∂P_w := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype U
  have hsing := measurableSet_pmf_singleton_of_eval hm_eval μStar
  have hE : MeasurableSet
      {y : PMF X × X × U × X × PMF X | y.2.2.2.2 = μStar ∧ y.2.2.2.1 = xStar} :=
    (hsing.preimage measurable_snd.snd.snd.snd).inter
      ((measurableSet_singleton xStar).preimage measurable_snd.snd.snd.fst)
  rw [infExploreCoupledKernel_apply, infCoupledStepKernel_apply P_w T γ hF hγ_meas hT_meas _ hE]
  have hS : MeasurableSet {w : W | meanFieldStep T z.2.2.2.2 (γ w) = μStar} :=
    hsing.preimage (hF.comp (measurable_const.prodMk measurable_id))
  have hsum : ∀ w : W,
      (∑ u' : U, ∑ xNext : X,
        {y : PMF X × X × U × X × PMF X | y.2.2.2.2 = μStar ∧ y.2.2.2.1 = xStar}.indicator
          (fun _ ↦ γ w z.2.2.2.1 u' * T z.2.2.2.1 u' z.2.2.2.2 xNext)
          (z.2.2.2.2, z.2.2.2.1, u', xNext, meanFieldStep T z.2.2.2.2 (γ w))) =
        {w | meanFieldStep T z.2.2.2.2 (γ w) = μStar}.indicator
          (fun w ↦ policyStepKernel T z.2.2.2.2 (γ w) z.2.2.2.1 xStar) w := fun w ↦ by
    by_cases hw : meanFieldStep T z.2.2.2.2 (γ w) = μStar
    · rw [Set.indicator_of_mem (show w ∈ {w | meanFieldStep T z.2.2.2.2 (γ w) = μStar} from hw),
        policyStepKernel_def, PMF.bind_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Finset.sum_eq_single xStar
        (fun xNext _ hxN ↦ Set.indicator_of_notMem (by intro hmem; exact hxN hmem.2) _)
        (fun hm ↦ absurd (Finset.mem_univ xStar) hm)]
      have hmem : (z.2.2.2.2, z.2.2.2.1, u', xStar, meanFieldStep T z.2.2.2.2 (γ w)) ∈
          {y : PMF X × X × U × X × PMF X | y.2.2.2.2 = μStar ∧ y.2.2.2.1 = xStar} := ⟨hw, rfl⟩
      exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem
        (show w ∉ {w | meanFieldStep T z.2.2.2.2 (γ w) = μStar} from hw)]
      refine Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun xNext _ ↦ ?_
      exact Set.indicator_of_notMem (by intro hmem; exact hw hmem.1) _
  simp_rw [hsum]
  exact lintegral_indicator hS _

/-- **Uniform geometric ergodicity of the watched coupled return-time kernel from a bottleneck
hit**: if every `(μ, x')` reaches a bottleneck pair `(μStar, xStar)` in one step with probability
at least `ε₀ > 0`, and `returnKernel κ hA zStar E ≥ p_self > 0` for `zStar = (μStar, xStar, u,
xStar, μStar)` and `E = {z | z.2.2.2.2 = μStar ∧ z.2.2.2.1 = xStar}`, then the watched
return-time chain `returnKernel (infExploreCoupledKernel mPMF P_w T γ) hA` is a uniformly
geometrically ergodic Markov kernel with unique invariant law `condProbMeasure πStat A`. -/
theorem infExploreCoupledReturnKernel_ergodic_of_self {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    (P_w : Measure W) [IsProbabilityMeasure P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P]
    (hP_inv : (commonNoiseMfKernel mPMF T P_w γ).Invariant P)
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X),
      Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    {x : X} {u : U} (μStar : PMF X) (xStar : X) {ε₀ p_self : ℝ} (hε₀ : 0 < ε₀)
    (hp : 0 < p_self)
    (hhit : ∀ (μ : PMF X) (x' : X), ENNReal.ofReal ε₀ ≤
      ∫⁻ w in {w | meanFieldStep T μ (γ w) = μStar},
        policyStepKernel T μ (γ w) x' xStar ∂P_w)
    (hself :
      let κ := infExploreCoupledKernel mPMF P_w T γ
      let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
      have hA : MeasurableSet A :=
        ((measurableSet_singleton x).preimage measurable_snd.fst).inter
          ((measurableSet_singleton u).preimage measurable_snd.snd.fst)
      ENNReal.ofReal p_self ≤ returnKernel κ hA (μStar, xStar, u, xStar, μStar)
        {z | z.2.2.2.2 = μStar ∧ z.2.2.2.1 = xStar}) :
    let κ := infExploreCoupledKernel mPMF P_w T γ
    let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
    let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
    have hA : MeasurableSet A :=
      ((measurableSet_singleton x).preimage measurable_snd.fst).inter
        ((measurableSet_singleton u).preimage measurable_snd.snd.fst)
    ∃ (L : ℕ) (δ_hit K_erg ρ : ℝ), 0 < L ∧ 0 < δ_hit ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ z : PMF X × X × U × X × PMF X, ENNReal.ofReal δ_hit ≤ ((κ ^ L) z) A) ∧
      0 < πStat.real A ∧
      IsMarkovKernel (returnKernel κ hA) ∧
      IsProbabilityMeasure (condProbMeasure πStat A) ∧
      (returnKernel κ hA).Invariant (condProbMeasure πStat A) ∧
      ∀ (k : ℕ) (z : PMF X × X × U × X × PMF X),
        tvDist (((returnKernel κ hA) ^ k) z) (condProbMeasure πStat A) ≤ K_erg * ρ ^ k := by
  classical
  intro κ πStat A hA
  have : IsMarkovKernel κ := isMarkovKernel_infExploreCoupledKernel P_w T γ hF hγ_meas hT_meas
  have : IsProbabilityMeasure πStat :=
    isProbabilityMeasure_infCoupledStationaryMeasure P_w T γ hm_eval hF hγ_meas hT_meas
  have hπ_inv : κ.Invariant πStat :=
    invariant_infExploreCoupledKernel P_w T γ hP_inv hm_eval hF hγ_meas hT_meas
  let E : Set (PMF X × X × U × X × PMF X) := {z | z.2.2.2.2 = μStar ∧ z.2.2.2.1 = xStar}
  have hE : MeasurableSet E :=
    ((measurableSet_pmf_singleton_of_eval hm_eval μStar).preimage
      measurable_snd.snd.snd.snd).inter
      ((measurableSet_singleton xStar).preimage measurable_snd.snd.snd.fst)
  have hconst : ∀ y ∈ E, κ y = κ (μStar, xStar, u, xStar, μStar) := fun y hy ↦ by
    dsimp only [κ]
    rw [infExploreCoupledKernel_apply, infExploreCoupledKernel_apply, hy.1, hy.2]
  have hhitE : ∀ z : PMF X × X × U × X × PMF X, ENNReal.ofReal ε₀ ≤ κ z E := fun z ↦ by
    dsimp only [κ, E]
    rw [infExploreCoupledKernel_apply_bottleneck P_w T γ hm_eval hF hγ_meas hT_meas μStar xStar z]
    exact hhit z.2.2.2.2 z.2.2.2.1
  exact returnKernel_ergodic_of_const_fibre hπ_inv hA hE hconst hε₀ hp hhitE hself

/-- **Bottleneck uniform geometric ergodicity of the watched coupled return-time kernel**:
specialized form of `infExploreCoupledReturnKernel_ergodic_of_self` establishing `returnKernel
(infExploreCoupledKernel mPMF P_w T γ) hA zStar E > 0` directly from:
1. uniform bottleneck reachability `hhit` to `(μStar, xStar)`,
2. reachability `(μStar, xStar) → (μStar, x)` on the hitting event when `xStar ≠ x`, and
3. positive `(x, u)`-transition mass from `(μStar, x)` back to `(μStar, xStar)` on the hitting
   event. -/
theorem infExploreCoupledReturnKernel_ergodic {W X U : Type*} [MeasurableSpace W]
    {mPMF : MeasurableSpace (PMF X)} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    (P_w : Measure W) [IsProbabilityMeasure P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P]
    (hP_inv : (commonNoiseMfKernel mPMF T P_w γ).Invariant P)
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X),
      Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    {x : X} {u : U} (μStar : PMF X) (xStar : X) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hhit : ∀ (μ : PMF X) (x' : X), ENNReal.ofReal ε₀ ≤
      ∫⁻ w in {w | meanFieldStep T μ (γ w) = μStar},
        policyStepKernel T μ (γ w) x' xStar ∂P_w)
    (hto_x : xStar ≠ x → 0 < ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
      policyStepKernel T μStar (γ w) xStar x ∂P_w)
    (hfrom_x : 0 < ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
      γ w x u * T x u μStar xStar ∂P_w) :
    let κ := infExploreCoupledKernel mPMF P_w T γ
    let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
    let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
    have hA : MeasurableSet A :=
      ((measurableSet_singleton x).preimage measurable_snd.fst).inter
        ((measurableSet_singleton u).preimage measurable_snd.snd.fst)
    ∃ (L : ℕ) (δ_hit K_erg ρ : ℝ), 0 < L ∧ 0 < δ_hit ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ z : PMF X × X × U × X × PMF X, ENNReal.ofReal δ_hit ≤ ((κ ^ L) z) A) ∧
      0 < πStat.real A ∧
      IsMarkovKernel (returnKernel κ hA) ∧
      IsProbabilityMeasure (condProbMeasure πStat A) ∧
      (returnKernel κ hA).Invariant (condProbMeasure πStat A) ∧
      ∀ (k : ℕ) (z : PMF X × X × U × X × PMF X),
        tvDist (((returnKernel κ hA) ^ k) z) (condProbMeasure πStat A) ≤ K_erg * ρ ^ k := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype U
  intro κ πStat A hA
  have : IsMarkovKernel κ := isMarkovKernel_infExploreCoupledKernel P_w T γ hF hγ_meas hT_meas
  let E : Set (PMF X × X × U × X × PMF X) := {z | z.2.2.2.2 = μStar ∧ z.2.2.2.1 = xStar}
  let zStar : PMF X × X × U × X × PMF X := (μStar, xStar, u, xStar, μStar)
  have hsing := measurableSet_pmf_singleton_of_eval hm_eval μStar
  have hE : MeasurableSet E :=
    (hsing.preimage measurable_snd.snd.snd.snd).inter
      ((measurableSet_singleton xStar).preimage measurable_snd.snd.snd.fst)
  have hS : MeasurableSet {w : W | meanFieldStep T μStar (γ w) = μStar} :=
    hsing.preimage (hF.comp (measurable_const.prodMk measurable_id))
  have h_from_eq : ∀ y : PMF X × X × U × X × PMF X,
      y.2.2.2.2 = μStar → y.2.2.2.1 = x →
        κ y (E ∩ A) = ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
          γ w x u * T x u μStar xStar ∂P_w := fun y hy1 hy2 ↦ by
    dsimp only [κ]
    rw [infExploreCoupledKernel_apply, hy1, hy2,
      infCoupledStepKernel_apply P_w T γ hF hγ_meas hT_meas (μStar, x) (hE.inter hA)]
    have hsum : ∀ w : W,
        (∑ u' : U, ∑ xNext : X,
          (E ∩ A).indicator (fun _ ↦ γ w x u' * T x u' μStar xNext)
            (μStar, x, u', xNext, meanFieldStep T μStar (γ w))) =
          {w | meanFieldStep T μStar (γ w) = μStar}.indicator
            (fun w ↦ γ w x u * T x u μStar xStar) w := fun w ↦ by
      by_cases hw : meanFieldStep T μStar (γ w) = μStar
      · rw [Set.indicator_of_mem
            (show w ∈ {w | meanFieldStep T μStar (γ w) = μStar} from hw),
          Finset.sum_eq_single u
            (fun u' _ hu' ↦ Finset.sum_eq_zero fun xNext _ ↦
              Set.indicator_of_notMem (by intro hmem; exact hu' hmem.2.2) _)
            (fun hm ↦ absurd (Finset.mem_univ u) hm),
          Finset.sum_eq_single xStar
            (fun xNext _ hxN ↦ Set.indicator_of_notMem (by intro hmem; exact hxN hmem.1.2) _)
            (fun hm ↦ absurd (Finset.mem_univ xStar) hm)]
        have hmem : (μStar, x, u, xStar, meanFieldStep T μStar (γ w)) ∈ E ∩ A :=
          ⟨⟨hw, rfl⟩, ⟨rfl, rfl⟩⟩
        exact Set.indicator_of_mem hmem _
      · rw [Set.indicator_of_notMem
          (show w ∉ {w | meanFieldStep T μStar (γ w) = μStar} from hw)]
        refine Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun xNext _ ↦ ?_
        exact Set.indicator_of_notMem (by intro hmem; exact hw hmem.1.1) _
    simp_rw [hsum]
    exact lintegral_indicator hS _
  have hself_pos : 0 < returnKernel κ hA zStar E := by
    by_cases hxx : xStar = x
    · calc (0 : ℝ≥0∞)
          < ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
              γ w x u * T x u μStar xStar ∂P_w := hfrom_x
        _ = κ zStar (E ∩ A) := (h_from_eq zStar rfl hxx).symm
        _ = κ.restrict hA zStar E := (Kernel.restrict_apply' κ hA zStar hE).symm
        _ ≤ returnKernel κ hA zStar E := by
            rw [returnKernel_eq_restrict_add_comp κ hA, add_apply, add_apply]
            exact le_self_add
    · let F : Set (PMF X × X × U × X × PMF X) := {y | y.2.2.2.2 = μStar ∧ y.2.2.2.1 = x}
      have hF_meas : MeasurableSet F :=
        (hsing.preimage measurable_snd.snd.snd.snd).inter
          ((measurableSet_singleton x).preimage measurable_snd.snd.snd.fst)
      let c : ℝ≥0∞ := ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
        γ w x u * T x u μStar xStar ∂P_w
      have hc_le : ∀ y ∈ F ∩ Aᶜ, c ≤ κ y (E ∩ A) := fun y hy ↦ by
        rw [h_from_eq y hy.1.1 hy.1.2]
      have hκ_FAc : κ zStar (F ∩ Aᶜ) =
          ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
            policyStepKernel T μStar (γ w) xStar x ∂P_w := by
        dsimp only [κ, zStar]
        rw [infExploreCoupledKernel_apply,
          infCoupledStepKernel_apply P_w T γ hF hγ_meas hT_meas (μStar, xStar)
            (hF_meas.inter hA.compl)]
        have hsum : ∀ w : W,
            (∑ u' : U, ∑ xNext : X,
              (F ∩ Aᶜ).indicator (fun _ ↦ γ w xStar u' * T xStar u' μStar xNext)
                (μStar, xStar, u', xNext, meanFieldStep T μStar (γ w))) =
              {w | meanFieldStep T μStar (γ w) = μStar}.indicator
                (fun w ↦ policyStepKernel T μStar (γ w) xStar x) w := fun w ↦ by
          by_cases hw : meanFieldStep T μStar (γ w) = μStar
          · rw [Set.indicator_of_mem
                (show w ∈ {w | meanFieldStep T μStar (γ w) = μStar} from hw),
              policyStepKernel_def, PMF.bind_apply, tsum_fintype]
            refine Finset.sum_congr rfl fun u' _ ↦ ?_
            rw [Finset.sum_eq_single x
              (fun xNext _ hxN ↦ Set.indicator_of_notMem (by intro hmem; exact hxN hmem.1.2) _)
              (fun hm ↦ absurd (Finset.mem_univ x) hm)]
            have hmem : (μStar, xStar, u', x, meanFieldStep T μStar (γ w)) ∈ F ∩ Aᶜ :=
              ⟨⟨hw, rfl⟩, fun hmemA ↦ hxx hmemA.1⟩
            exact Set.indicator_of_mem hmem _
          · rw [Set.indicator_of_notMem
              (show w ∉ {w | meanFieldStep T μStar (γ w) = μStar} from hw)]
            refine Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun xNext _ ↦ ?_
            exact Set.indicator_of_notMem (by intro hmem; exact hw hmem.1.1) _
        simp_rw [hsum]
        exact lintegral_indicator hS _
      have hge := returnKernel_measure_ge_of_fibre_ge κ hA hE hF_meas hc_le zStar
      rw [hκ_FAc] at hge
      exact lt_of_lt_of_le (ENNReal.mul_pos hfrom_x.ne' (hto_x hxx).ne') hge
  have hret_le_one : returnKernel κ hA zStar E ≤ 1 := by
    have htele : ∀ M : ℕ,
        (∑ m ∈ Finset.range M, (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) zStar) Set.univ) ≤
          1 := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        have hsum_add : (∑ m ∈ Finset.range (M + 1),
              (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) zStar) Set.univ) +
            (((κ.restrict hA.compl) ^ (M + 1)) zStar) Set.univ = 1 := by
          clear ih
          induction M with
          | zero =>
            rw [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
              Kernel.one_def, Kernel.comp_id,
              Kernel.restrict_apply' κ hA zStar MeasurableSet.univ,
              Kernel.restrict_apply' κ hA.compl zStar MeasurableSet.univ]
            simp_rw [Set.univ_inter]
            exact (measure_add_measure_compl hA).trans measure_univ
          | succ M ihM =>
            rw [Finset.sum_range_succ, add_assoc]
            have hstep : (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ (M + 1))) zStar) Set.univ +
                (((κ.restrict hA.compl) ^ (M + 2)) zStar) Set.univ =
                (((κ.restrict hA.compl) ^ (M + 1)) zStar) Set.univ := by
              have hpow : (κ.restrict hA.compl ^ (M + 2) : Kernel _ _) =
                  κ.restrict hA.compl ∘ₖ (κ.restrict hA.compl ^ (M + 1)) := by
                simpa only [Nat.add_comm (M + 1) 1, pow_one] using
                  Kernel.pow_add (κ.restrict hA.compl) 1 (M + 1)
              rw [hpow, Kernel.comp_apply' _ _ zStar MeasurableSet.univ,
                Kernel.comp_apply' _ _ zStar MeasurableSet.univ,
                ← lintegral_add_left (Kernel.measurable_coe _ MeasurableSet.univ)]
              have hsum1 : ∀ y, (κ.restrict hA y) Set.univ + (κ.restrict hA.compl y) Set.univ = 1 :=
                fun y ↦ by
                  rw [Kernel.restrict_apply' κ hA y MeasurableSet.univ,
                    Kernel.restrict_apply' κ hA.compl y MeasurableSet.univ,
                    Set.univ_inter, Set.univ_inter]
                  exact (measure_add_measure_compl hA).trans measure_univ
              simp_rw [hsum1, lintegral_one]
            rw [hstep, ihM]
        exact le_trans le_self_add hsum_add.le
    calc returnKernel κ hA zStar E
        ≤ returnKernel κ hA zStar Set.univ := measure_mono (Set.subset_univ E)
      _ = ∑' m : ℕ, (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) zStar) Set.univ := by
          rw [returnKernel_def, Kernel.sum_apply, Measure.sum_apply _ MeasurableSet.univ]
      _ ≤ 1 := ENNReal.tsum_le_of_sum_range_le htele
  have hp_top : returnKernel κ hA zStar E ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt hret_le_one ENNReal.one_lt_top)
  let p_self : ℝ := (returnKernel κ hA zStar E).toReal
  have hp_pos : 0 < p_self := ENNReal.toReal_pos hself_pos.ne' hp_top
  have hp_le : ENNReal.ofReal p_self ≤ returnKernel κ hA zStar E :=
    (ENNReal.ofReal_toReal hp_top).le
  exact infExploreCoupledReturnKernel_ergodic_of_self P_w T γ hP_inv hm_eval hF hγ_meas hT_meas
    μStar xStar hε₀ hp_pos hhit hp_le

end CoupledInfExploration

end

end Papers.arxiv_2408_00991

end

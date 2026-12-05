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

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Papers.arxiv_2408_00991.EmpiricalConcentration
public import Papers.arxiv_2408_00991.IndependentLearningInf

import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Population Exploration Markov Chain and Agent-Indexed Trained Measure

Formalization of the $N$-agent exploration Markov chain (`\label{finite_erg}`), the $\varepsilon^N$
Doeblin minorization remark, the agent-indexed trained empirical distribution `trainedMeasureFin`
(`\label{learned_model_fin}`), the Bayes action-independence derivation, and watched-chain
geometric ergodicity from Section 2.3 (`\label{ind_learn_fin}`) of Erhan Bayraktar and Ali D. Kara,
*Learning with Linear Function Approximations in Mean-Field Control*, `arXiv:2408.00991`
(JMLR 26 (2025), 1--38).

## Main declarations

- **$N$-agent exploration Markov chain & $\varepsilon^N$ minorization (`\label{finite_erg}`)**:
  `finAgentExploreStep`, `toReal_finAgentExploreStep_apply`, `finAgentExploreKernel`,
  `existsUnique_invariant_finAgentExploreKernel`, `finAgentExploreStep_apply_const_ge`,
  `isDoeblinMinorized_finAgentExploreKernel`,
  `existsUnique_invariant_and_ergodic_finAgentExploreKernel`.
- **Trained empirical distribution `P^i_x` & Bayes action-independence
  (`\label{learned_model_fin}`)**: `trainedMeasureFin`, `isProbabilityMeasure_trainedMeasureFin`,
  `trainedMeasureFin_real_apply`, `integral_trainedMeasureFin`, `jointFinStateActionMeasure`,
  `prodPMF_toMeasure_coord_eq`, `trainedMeasureFin_bayes_action_indep`, `finStateActionStep`,
  `finStateActionKernel`, `finStateActionReturnKernel_ergodic`.
- **Full `(xVec_t, uVec_t, xVec_{t+1})` exploration trajectory**: `finFullOneStep`,
  `finStateActionFullStep`, `finStateActionFullKernel`, `jointFinFullMeasure`,
  `invariant_finStateActionFullKernel`, `jointFinFullMeasure_bayes_action_indep`,
  `finStateActionFullReturnKernel_ergodic`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

section FinAgentExplorationAndMinorization

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (B : Set α) : MeasurableSet B := by
  classical
  cases nonempty_fintype α
  have heq : B = ⋃ a ∈ Finset.univ.filter (· ∈ B), ({a} : Set α) := by ext a; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_singleton a

private lemma measurable_of_finite_dom {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ measurableSet_of_finite _

/-- One-step joint state transition `PMF` of the `N`-agent exploration Markov chain
(`\label{finite_erg}`, TeX L963--965) under team exploration policy `γ : Fin N → X → PMF U`. -/
def finAgentExploreStep {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    (xVec : Fin N → X) : PMF (Fin N → X) :=
  prodPMF (fun i ↦ (γ i (xVec i)).bind (fun u ↦ T (xVec i) u (empiricalPMF xVec)))

/-- Unfolding formula for `finAgentExploreStep`. -/
lemma finAgentExploreStep_def {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) (xVec : Fin N → X) :
    finAgentExploreStep N T γ xVec =
      prodPMF (fun i ↦ (γ i (xVec i)).bind (fun u ↦ T (xVec i) u (empiricalPMF xVec))) := (rfl)

/-- Pointwise real transition probability of `finAgentExploreStep`. -/
theorem toReal_finAgentExploreStep_apply {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    (xVec yVec : Fin N → X) :
    (finAgentExploreStep N T γ xVec yVec).toReal =
      ∏ i : Fin N, ∑ u : U,
        (γ i (xVec i) u).toReal * (T (xVec i) u (empiricalPMF xVec) (yVec i)).toReal := by
  rw [finAgentExploreStep_def, toReal_prodPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa only [policyStepKernel_def] using
    toReal_policyStepKernel_apply T (empiricalPMF xVec) (fun _ ↦ γ i (xVec i)) (xVec i) (yVec i)

/-- Associated Markov kernel on `Fin N → X` induced by `finAgentExploreStep`. -/
def finAgentExploreKernel {X U : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    Kernel (Fin N → X) (Fin N → X) :=
  Kernel.ofPMF (finAgentExploreStep N T γ)

/-- Unfolding formula for `finAgentExploreKernel`. -/
lemma finAgentExploreKernel_def {X U : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    finAgentExploreKernel N T γ = Kernel.ofPMF (finAgentExploreStep N T γ) := (rfl)

/-- Pointwise measure evaluation of `finAgentExploreKernel`. -/
theorem finAgentExploreKernel_apply {X U : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) (xVec : Fin N → X) :
    finAgentExploreKernel N T γ xVec = (finAgentExploreStep N T γ xVec).toMeasure := by
  rw [finAgentExploreKernel_def, Kernel.ofPMF_apply]

/-- Singleton transition mass of `finAgentExploreKernel`. -/
theorem finAgentExploreKernel_apply_singleton {X U : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) (xVec yVec : Fin N → X) :
    finAgentExploreKernel N T γ xVec {yVec} = finAgentExploreStep N T γ xVec yVec := by
  rw [finAgentExploreKernel_def, Kernel.ofPMF_apply_singleton]

/-- `finAgentExploreKernel` is a Markov kernel. -/
instance isMarkovKernel_finAgentExploreKernel {X U : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    IsMarkovKernel (finAgentExploreKernel N T γ) := by
  rw [finAgentExploreKernel_def]
  infer_instance

/-- **Assumption 2.3 (`\label{finite_erg}`) stationary law**: when `finAgentExploreKernel N T γ`
is irreducible with respect to `Measure.count`, there exists a unique invariant probability
measure `πVec` on `Fin N → X`, every configuration `xVec` has strictly positive `πVec`-mass, and
its empirical pushforward `πVec.map empiricalPMF` is a probability measure assigning full mass to
`{μ | isEmpiricalPMF N μ}` (whenever measurable). -/
theorem existsUnique_invariant_finAgentExploreKernel {X U : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (mPMF : MeasurableSpace (PMF X))
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    [Kernel.IsIrreducible Measure.count (finAgentExploreKernel N T γ)] :
    (∃! πVec : Measure (Fin N → X),
      IsProbabilityMeasure πVec ∧ (finAgentExploreKernel N T γ).Invariant πVec) ∧
    ∀ πVec : Measure (Fin N → X),
      IsProbabilityMeasure πVec → (finAgentExploreKernel N T γ).Invariant πVec →
        (∀ xVec : Fin N → X, 0 < πVec {xVec}) ∧
        IsProbabilityMeasure (πVec.map empiricalPMF) ∧
        (MeasurableSet {μ : PMF X | isEmpiricalPMF N μ} →
          (πVec.map empiricalPMF) {μ : PMF X | isEmpiricalPMF N μ} = 1) := by
  have : DiscreteMeasurableSpace (Fin N → X) := ⟨fun B ↦ measurableSet_of_finite B⟩
  refine ⟨Kernel.existsUnique_invariant_probabilityMeasure (finAgentExploreKernel N T γ),
    fun πVec hprob hinv ↦ ⟨fun xVec ↦ hinv.apply_singleton_pos_of_isIrreducible xVec, ?_, ?_⟩⟩
  · exact (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite_dom empiricalPMF).aemeasurable).mpr hprob
  · intro hS_meas
    have : IsProbabilityMeasure πVec := hprob
    rw [Measure.map_apply (measurable_of_finite_dom empiricalPMF) hS_meas]
    have huniv :
        (empiricalPMF : (Fin N → X) → PMF X) ⁻¹' {μ : PMF X | isEmpiricalPMF N μ} = Set.univ := by
      ext xVec; simp [isEmpiricalPMF_iff]
    rw [huniv, measure_univ]

/-- **Section 2.3 Remark (`\label{finite_erg}`, TeX L966--970)**: if `T(x' | x, u, μ^N) ≥ ε` for
every empirical `μ^N`, then the probability of all `N` agents simultaneously transitioning to `x'`
in one step is at least `ε ^ N` (`> 0` when `0 < ε`). -/
theorem finAgentExploreStep_apply_const_ge {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    {x' : X} {ε : ℝ} (hε : 0 ≤ ε)
    (hlb : ∀ (x : X) (u : U) (μ : PMF X), isEmpiricalPMF N μ → ε ≤ (T x u μ x').toReal)
    (xVec : Fin N → X) :
    (finAgentExploreStep N T γ xVec (fun _ ↦ x')).toReal =
        (∏ i : Fin N, ∑ u : U,
          (γ i (xVec i) u).toReal * (T (xVec i) u (empiricalPMF xVec) x').toReal) ∧
      ε ^ N ≤ (finAgentExploreStep N T γ xVec (fun _ ↦ x')).toReal := by
  have hform := toReal_finAgentExploreStep_apply N T γ xVec (fun _ ↦ x')
  refine ⟨hform, ?_⟩
  rw [hform]
  have hterm : ∀ i : Fin N,
      ε ≤ ∑ u : U, (γ i (xVec i) u).toReal * (T (xVec i) u (empiricalPMF xVec) x').toReal := by
    intro i
    have hemp : isEmpiricalPMF N (empiricalPMF xVec) := (isEmpiricalPMF_iff N _).mpr ⟨xVec, rfl⟩
    calc ε = (∑ u : U, (γ i (xVec i) u).toReal) * ε := by rw [PMF.sum_toReal_eq_one, one_mul]
      _ = ∑ u : U, (γ i (xVec i) u).toReal * ε := Finset.sum_mul _ _ _
      _ ≤ ∑ u : U, (γ i (xVec i) u).toReal * (T (xVec i) u (empiricalPMF xVec) x').toReal :=
          Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (hlb (xVec i) u (empiricalPMF xVec) hemp)
              ENNReal.toReal_nonneg
  calc ε ^ N = ∏ _i : Fin N, ε := by rw [Finset.prod_const, Finset.card_fin]
    _ ≤ ∏ i : Fin N, ∑ u : U,
          (γ i (xVec i) u).toReal * (T (xVec i) u (empiricalPMF xVec) x').toReal :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hε) (fun i _ ↦ hterm i)

/-- Under the uniform empirical lower bound `T(x' | x, u, μ^N) ≥ ε`, `finAgentExploreKernel` is
Doeblin minorized by `ε ^ N • Measure.dirac (fun _ ↦ x')`. -/
theorem isDoeblinMinorized_finAgentExploreKernel {X U : Type*} [Fintype X] [Finite U]
    [MeasurableSpace X] [MeasurableSingletonClass X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) {x' : X} {ε : ℝ} (hε : 0 ≤ ε)
    (hlb : ∀ (x : X) (u : U) (μ : PMF X), isEmpiricalPMF N μ → ε ≤ (T x u μ x').toReal) :
    IsDoeblinMinorized (finAgentExploreKernel N T γ) (ε ^ N) (Measure.dirac (fun _ ↦ x')) := by
  cases nonempty_fintype U
  refine isDoeblinMinorized_iff.mpr ⟨pow_nonneg hε N, inferInstance, fun xVec B hB ↦ ?_⟩
  rw [Measure.dirac_apply' (fun _ ↦ x') hB]
  by_cases hmem : (fun _ : Fin N ↦ x') ∈ B
  · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    have hge := (finAgentExploreStep_apply_const_ge N T γ hε hlb xVec).2
    calc ENNReal.ofReal (ε ^ N)
        ≤ ENNReal.ofReal ((finAgentExploreStep N T γ xVec (fun _ ↦ x')).toReal) :=
          ENNReal.ofReal_le_ofReal hge
      _ = finAgentExploreStep N T γ xVec (fun _ ↦ x') :=
          ENNReal.ofReal_toReal ((finAgentExploreStep N T γ xVec).apply_ne_top _)
      _ = finAgentExploreKernel N T γ xVec {fun _ ↦ x'} :=
          (finAgentExploreKernel_apply_singleton N T γ xVec (fun _ ↦ x')).symm
      _ ≤ finAgentExploreKernel N T γ xVec B :=
          measure_mono (Set.singleton_subset_iff.mpr hmem)
  · simp [hmem]

/-- **Section 2.3 Remark (`\label{finite_erg}`, TeX L966--972)**: when `0 < ε`, the `ε ^ N`
minorization yields a unique invariant probability measure `πVec` and uniform geometric ergodicity
`tvDist (((finAgentExploreKernel N T γ) ^ t) xVec) πVec ≤ 2 * (1 - ε ^ N) ^ t`. -/
theorem existsUnique_invariant_and_ergodic_finAgentExploreKernel {X U : Type*} [Fintype X]
    [Finite U] [MeasurableSpace X] [MeasurableSingletonClass X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) {x' : X} {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ (x : X) (u : U) (μ : PMF X), isEmpiricalPMF N μ → ε ≤ (T x u μ x').toReal) :
    let κ := finAgentExploreKernel N T γ
    0 < ε ^ N ∧ 0 ≤ 1 - ε ^ N ∧ 1 - ε ^ N < 1 ∧
      (∃! πVec : Measure (Fin N → X), IsProbabilityMeasure πVec ∧ κ.Invariant πVec) ∧
      ∀ πVec : Measure (Fin N → X), IsProbabilityMeasure πVec → κ.Invariant πVec →
        ∀ (t : ℕ) (xVec : Fin N → X), tvDist ((κ ^ t) xVec) πVec ≤ 2 * (1 - ε ^ N) ^ t := by
  intro κ
  have : Nonempty (Fin N → X) := ⟨fun _ ↦ x'⟩
  have hεN : 0 < ε ^ N := pow_pos hε N
  have hD : IsDoeblinMinorized κ (ε ^ N) (Measure.dirac (fun _ ↦ x')) :=
    isDoeblinMinorized_finAgentExploreKernel N T γ hε.le hlb
  have hD1 : IsDoeblinMinorized (κ ^ 1) (ε ^ N) (Measure.dirac (fun _ ↦ x')) := by
    simpa [pow_one] using hD
  refine ⟨hεN, sub_nonneg.mpr hD.eps_le_one, sub_lt_self 1 hεN,
    hD1.existsUnique_invariant_pow zero_lt_one hεN, fun πVec hprob hinv t xVec ↦ ?_⟩
  have : IsProbabilityMeasure πVec := hprob
  have hcomp : (κ ^ t) xVec = (κ ^ t : Kernel (Fin N → X) (Fin N → X)) ∘ₘ Measure.dirac xVec :=
    (Measure.dirac_bind (κ ^ t).measurable xVec).symm
  rw [hcomp, ← hinv.pow_comp t]
  exact hD.tvDist_pow_comp_le t

end FinAgentExplorationAndMinorization

section TrainedMeasureFinAndBayes

/-- Agent-indexed trained empirical distribution `P^i_x` (`\label{learned_model_fin}`, TeX L983),
conditioning the joint state distribution `πVec` on `xVec i = x` and pushing forward along
`empiricalPMF`. -/
def trainedMeasureFin {X : Type*} {N : ℕ} [NeZero N] [MeasurableSpace X]
    (mPMF : MeasurableSpace (PMF X)) (πVec : Measure (Fin N → X)) (i : Fin N) (x : X) :
    Measure (PMF X) :=
  (condProbMeasure πVec {xVec | xVec i = x}).map empiricalPMF

/-- Unfolding formula for `trainedMeasureFin`. -/
lemma trainedMeasureFin_def {X : Type*} {N : ℕ} [NeZero N] [MeasurableSpace X]
    (mPMF : MeasurableSpace (PMF X)) (πVec : Measure (Fin N → X)) (i : Fin N) (x : X) :
    trainedMeasureFin mPMF πVec i x =
      (condProbMeasure πVec {xVec | xVec i = x}).map empiricalPMF := (rfl)

/-- `trainedMeasureFin mPMF πVec i x` is a probability measure whenever
`0 < πVec.real {xVec | xVec i = x}`. -/
theorem isProbabilityMeasure_trainedMeasureFin {X : Type*} {N : ℕ} [NeZero N] [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {mPMF : MeasurableSpace (PMF X)}
    {πVec : Measure (Fin N → X)} [IsFiniteMeasure πVec] {i : Fin N} {x : X}
    (hpos : 0 < πVec.real {xVec | xVec i = x}) :
    IsProbabilityMeasure (trainedMeasureFin mPMF πVec i x) := by
  have hc : IsProbabilityMeasure (condProbMeasure πVec {xVec | xVec i = x}) :=
    isProbabilityMeasure_condProbMeasure hpos
  rw [trainedMeasureFin_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_finite_dom empiricalPMF).aemeasurable).mpr hc

/-- Real-valued set mass of `trainedMeasureFin mPMF πVec i x` (`\label{learned_model_fin}`). -/
theorem trainedMeasureFin_real_apply {X : Type*} {N : ℕ} [NeZero N] [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {mPMF : MeasurableSpace (PMF X)}
    {πVec : Measure (Fin N → X)} {i : Fin N} {x : X}
    {A : Set (PMF X)} (hA : MeasurableSet A) :
    (trainedMeasureFin mPMF πVec i x).real A =
      πVec.real ({xVec | empiricalPMF xVec ∈ A} ∩ {xVec | xVec i = x}) /
        πVec.real {xVec | xVec i = x} := by
  rw [Measure.real, trainedMeasureFin_def,
    Measure.map_apply (measurable_of_finite_dom empiricalPMF) hA, condProbMeasure_def,
    smul_apply, Measure.restrict_apply (measurableSet_of_finite _), smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, Measure.real, Measure.real]
  rfl

/-- Integral formula with respect to `trainedMeasureFin mPMF πVec i x`. -/
theorem integral_trainedMeasureFin {X : Type*} {N : ℕ} [NeZero N] [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {mPMF : MeasurableSpace (PMF X)}
    {πVec : Measure (Fin N → X)} {i : Fin N} {x : X}
    {g : PMF X → ℝ} (hg : Measurable g) :
    ∫ μ, g μ ∂(trainedMeasureFin mPMF πVec i x) =
      (πVec.real {xVec | xVec i = x})⁻¹ *
        ∫ xVec in {xVec | xVec i = x}, g (empiricalPMF xVec) ∂πVec := by
  rw [trainedMeasureFin_def,
    integral_map (measurable_of_finite_dom empiricalPMF).aemeasurable hg.aestronglyMeasurable,
    condProbMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, Measure.real]

/-- Joint `(xVec, uVec)` distribution induced by state law `πVec` and team exploration policy
`γ`. -/
def jointFinStateActionMeasure {X U : Type*} {N : ℕ} [Finite X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace U]
    (πVec : Measure (Fin N → X)) (γ : Fin N → X → PMF U) :
    Measure ((Fin N → X) × (Fin N → U)) :=
  πVec ⊗ₘ Kernel.ofPMF (fun xVec ↦ prodPMF (fun j ↦ γ j (xVec j)))

/-- Unfolding formula for `jointFinStateActionMeasure`. -/
lemma jointFinStateActionMeasure_def {X U : Type*} {N : ℕ} [Finite X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace U]
    (πVec : Measure (Fin N → X)) (γ : Fin N → X → PMF U) :
    jointFinStateActionMeasure πVec γ =
      πVec ⊗ₘ Kernel.ofPMF (fun xVec ↦ prodPMF (fun j ↦ γ j (xVec j))) := (rfl)

/-- Coordinate marginal identity `(prodPMF P).toMeasure {uVec | uVec i = u} = P i u`. -/
lemma prodPMF_toMeasure_coord_eq {U : Type*} {N : ℕ} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Fin N → PMF U) (i : Fin N) (u : U) :
    (prodPMF P).toMeasure {uVec : Fin N → U | uVec i = u} = P i u := by
  calc (prodPMF P).toMeasure ((fun uVec : Fin N → U ↦ uVec i) ⁻¹' {u})
      = ((prodPMF P).map (fun uVec ↦ uVec i)).toMeasure {u} :=
        (PMF.toMeasure_map_apply _ _ _ (measurable_pi_apply i) (measurableSet_singleton u)).symm
    _ = (P i).toMeasure {u} := by rw [map_eval_prodPMF]
    _ = P i u := (P i).toMeasure_apply_singleton u (measurableSet_singleton u)

/-- **Bayes action-independence identity (`\label{learned_model_fin}`, TeX L978--984)**: under
positive exploration `0 < (γ i x u).toReal` and `0 < πVec.real {xVec | xVec i = x}`, conditioning
`(xVec, uVec)` on `(xVec i, uVec i) = (x, u)` cancels `(γ i x u)` and pushes forward along
`p ↦ empiricalPMF p.1` to `trainedMeasureFin mPMF πVec i x` (independent of `u`). -/
theorem trainedMeasureFin_bayes_action_indep {X U : Type*} {N : ℕ} [NeZero N] [Finite X]
    [Fintype U] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U] {mPMF : MeasurableSpace (PMF X)}
    {πVec : Measure (Fin N → X)} {γ : Fin N → X → PMF U}
    {i : Fin N} {x : X} {u : U} (hx_pos : 0 < πVec.real {xVec | xVec i = x})
    (hγ_pos : 0 < (γ i x u).toReal) :
    let A_iu : Set ((Fin N → X) × (Fin N → U)) := {p | p.1 i = x ∧ p.2 i = u}
    0 < (jointFinStateActionMeasure πVec γ).real A_iu ∧
      (jointFinStateActionMeasure πVec γ).real A_iu =
        (γ i x u).toReal * πVec.real {xVec | xVec i = x} ∧
      (condProbMeasure (jointFinStateActionMeasure πVec γ) A_iu).map
        (fun p ↦ empiricalPMF p.1) = trainedMeasureFin mPMF πVec i x := by
  intro A_iu
  let η : Kernel (Fin N → X) (Fin N → U) :=
    Kernel.ofPMF (fun xVec ↦ prodPMF (fun j ↦ γ j (xVec j)))
  have hproj_meas : Measurable (fun p : (Fin N → X) × (Fin N → U) ↦ empiricalPMF p.1) :=
    measurable_of_finite_dom _
  have hjoint_inter : ∀ (S : Set (Fin N → X)),
      jointFinStateActionMeasure πVec γ ((Prod.fst ⁻¹' S) ∩ A_iu) =
        γ i x u * πVec (S ∩ {xVec | xVec i = x}) := fun S ↦ by
    have hE : MeasurableSet ((Prod.fst ⁻¹' S) ∩ A_iu) := measurableSet_of_finite _
    rw [jointFinStateActionMeasure_def, Measure.compProd_apply hE]
    have hfib : ∀ xVec : Fin N → X,
        η xVec (Prod.mk xVec ⁻¹' ((Prod.fst ⁻¹' S) ∩ A_iu)) =
          (S ∩ {v | v i = x}).indicator (fun _ ↦ γ i x u) xVec := fun xVec ↦ by
      by_cases hxS : xVec ∈ S ∩ {v | v i = x}
      · have hx1 : xVec ∈ S := hxS.1
        have hx2 : xVec i = x := hxS.2
        have hpre : Prod.mk xVec ⁻¹' ((Prod.fst ⁻¹' S) ∩ A_iu) = {uVec | uVec i = u} := by
          ext uVec; simp [A_iu, hx1, hx2]
        rw [Set.indicator_of_mem hxS, hpre]
        dsimp only [η]
        rw [Kernel.ofPMF_apply, prodPMF_toMeasure_coord_eq, hx2]
      · have hpre : Prod.mk xVec ⁻¹' ((Prod.fst ⁻¹' S) ∩ A_iu) = ∅ := by
          ext uVec
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, A_iu]
          rintro ⟨h1, h2⟩
          exact hxS ⟨h1, h2.1⟩
        rw [Set.indicator_of_notMem hxS, hpre, measure_empty]
    rw [lintegral_congr hfib, lintegral_indicator (measurableSet_of_finite _), lintegral_const,
      Measure.restrict_apply_univ]
  have hmass : jointFinStateActionMeasure πVec γ A_iu =
      γ i x u * πVec {xVec | xVec i = x} := by
    simpa using hjoint_inter Set.univ
  have hreal : (jointFinStateActionMeasure πVec γ).real A_iu =
      (γ i x u).toReal * πVec.real {xVec | xVec i = x} := by
    rw [Measure.real, hmass, ENNReal.toReal_mul, Measure.real]
  refine ⟨hreal.symm ▸ mul_pos hγ_pos hx_pos, hreal, ?_⟩
  have hγ_ne0 : γ i x u ≠ 0 := fun h0 ↦ by simp [h0] at hγ_pos
  have hγ_top : γ i x u ≠ ∞ := (γ i x).apply_ne_top u
  ext B hB
  rw [Measure.map_apply hproj_meas hB, condProbMeasure_def, smul_apply,
    Measure.restrict_apply (hB.preimage hproj_meas), smul_eq_mul, hmass,
    show ((fun p : (Fin N → X) × (Fin N → U) ↦ empiricalPMF p.1) ⁻¹' B) =
      Prod.fst ⁻¹' (empiricalPMF ⁻¹' B) from rfl,
    hjoint_inter (empiricalPMF ⁻¹' B), trainedMeasureFin_def,
    Measure.map_apply (measurable_of_finite_dom empiricalPMF) hB, condProbMeasure_def,
    smul_apply, Measure.restrict_apply (measurableSet_of_finite _), smul_eq_mul,
    ENNReal.mul_inv (Or.inl hγ_ne0) (Or.inl hγ_top)]
  set c := πVec {xVec | xVec i = x}
  set d := πVec (empiricalPMF ⁻¹' B ∩ {xVec | xVec i = x})
  calc ((γ i x u)⁻¹ * c⁻¹) * (γ i x u * d)
      = ((γ i x u)⁻¹ * γ i x u) * (c⁻¹ * d) := by ac_rfl
    _ = c⁻¹ * d := by rw [ENNReal.inv_mul_cancel hγ_ne0 hγ_top, one_mul]

/-- One-step `(xVec, uVec)` transition `PMF` under team exploration policy `γ`. -/
def finStateActionStep {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    (z : (Fin N → X) × (Fin N → U)) : PMF ((Fin N → X) × (Fin N → U)) :=
  (prodPMF (fun m ↦ T (z.1 m) (z.2 m) (empiricalPMF z.1))).bind fun yVec ↦
    (prodPMF (fun m ↦ γ m (yVec m))).map fun vVec ↦ (yVec, vVec)

/-- Unfolding formula for `finStateActionStep`. -/
lemma finStateActionStep_def {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    (z : (Fin N → X) × (Fin N → U)) :
    finStateActionStep N T γ z =
      (prodPMF (fun m ↦ T (z.1 m) (z.2 m) (empiricalPMF z.1))).bind fun yVec ↦
        (prodPMF (fun m ↦ γ m (yVec m))).map fun vVec ↦ (yVec, vVec) := (rfl)

/-- Associated Markov kernel on `(Fin N → X) × (Fin N → U)`. -/
def finStateActionKernel {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    Kernel ((Fin N → X) × (Fin N → U)) ((Fin N → X) × (Fin N → U)) :=
  Kernel.ofPMF (finStateActionStep N T γ)

/-- Unfolding formula for `finStateActionKernel`. -/
lemma finStateActionKernel_def {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    finStateActionKernel N T γ = Kernel.ofPMF (finStateActionStep N T γ) := (rfl)

/-- `finStateActionKernel` is a Markov kernel. -/
instance isMarkovKernel_finStateActionKernel {X U : Type*} [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    IsMarkovKernel (finStateActionKernel N T γ) := by
  rw [finStateActionKernel_def]
  infer_instance

/-- **Doeblin minorization transfer to the `(x^i, u^i) = (x, u)`-sampled `N`-agent chain**: when
`T(x | ·, ·, μ^N) ≥ ε > 0` and `0 < (γ i x u).toReal`, `finStateActionKernel N T γ` is Doeblin
minorized with constant `ε ^ N` and `returnKernel (finStateActionKernel N T γ)` is uniformly
geometrically ergodic at rate `1 - ε ^ N * (γ i x u).toReal`. -/
theorem finStateActionReturnKernel_ergodic {X U : Type*} [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    {πSA : Measure ((Fin N → X) × (Fin N → U))} [IsProbabilityMeasure πSA]
    (hπSA : (finStateActionKernel N T γ).Invariant πSA)
    {i : Fin N} {x : X} {u : U} {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ (a : X) (b : U) (μ : PMF X), isEmpiricalPMF N μ → ε ≤ (T a b μ x).toReal)
    (hγ_pos : 0 < (γ i x u).toReal) :
    let A : Set ((Fin N → X) × (Fin N → U)) := {z | z.1 i = x ∧ z.2 i = u}
    have hA : MeasurableSet A :=
      ((measurableSet_singleton x).preimage ((measurable_pi_apply i).comp measurable_fst)).inter
        ((measurableSet_singleton u).preimage ((measurable_pi_apply i).comp measurable_snd))
    let κSA := finStateActionKernel N T γ
    let δ := ε ^ N * (γ i x u).toReal
    IsMarkovKernel (returnKernel κSA hA) ∧
      (returnKernel κSA hA).Invariant (condProbMeasure πSA A) ∧
      0 ≤ 1 - δ ∧ 1 - δ < 1 ∧
      ∀ (k : ℕ) (z : (Fin N → X) × (Fin N → U)),
        tvDist (((returnKernel κSA hA) ^ k) z) (condProbMeasure πSA A) ≤ 2 * (1 - δ) ^ k := by
  intro A hA κSA δ
  let νPMF : PMF ((Fin N → X) × (Fin N → U)) :=
    (prodPMF (fun m ↦ γ m x)).map fun vVec ↦ (fun _ ↦ x, vVec)
  have hD : IsDoeblinMinorized κSA (ε ^ N) νPMF.toMeasure := by
    refine isDoeblinMinorized_iff.mpr ⟨pow_nonneg hε.le N, inferInstance, fun z B hB ↦ ?_⟩
    dsimp only [κSA]
    rw [finStateActionKernel_def, Kernel.ofPMF_apply, finStateActionStep_def, PMF.toMeasure_bind,
      Measure.bind_apply hB (Kernel.aemeasurable _)]
    have hconst_ge : ENNReal.ofReal (ε ^ N) ≤
        prodPMF (fun m ↦ T (z.1 m) (z.2 m) (empiricalPMF z.1)) (fun _ ↦ x) := by
      rw [← ENNReal.ofReal_toReal ((prodPMF _).apply_ne_top _), toReal_prodPMF_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ε ^ N = ∏ _m : Fin N, ε := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ m : Fin N, (T (z.1 m) (z.2 m) (empiricalPMF z.1) x).toReal :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun m _ ↦
              hlb (z.1 m) (z.2 m) (empiricalPMF z.1) ((isEmpiricalPMF_iff N _).mpr ⟨z.1, rfl⟩)
    let g : (Fin N → X) → ℝ≥0∞ := fun yVec ↦
      Kernel.ofPMF (fun y' ↦ (prodPMF (fun m ↦ γ m (y' m))).map fun vVec ↦ (y', vVec)) yVec B
    let μT := (prodPMF (fun m ↦ T (z.1 m) (z.2 m) (empiricalPMF z.1))).toMeasure
    calc ENNReal.ofReal (ε ^ N) * νPMF.toMeasure B
        ≤ prodPMF (fun m ↦ T (z.1 m) (z.2 m) (empiricalPMF z.1)) (fun _ ↦ x) * g (fun _ ↦ x) := by
          dsimp only [g]; rw [Kernel.ofPMF_apply]; gcongr
      _ = μT {fun _ ↦ x} * g (fun _ ↦ x) := by
          dsimp only [μT]
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      _ = ∫⁻ yVec, ({fun _ : Fin N ↦ x} : Set (Fin N → X)).indicator
            (fun _ ↦ g (fun _ ↦ x)) yVec ∂μT := by
          rw [lintegral_indicator (measurableSet_singleton _), lintegral_const,
            Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ yVec, g yVec ∂μT := lintegral_mono fun yVec ↦ by
          by_cases hy : yVec = fun _ ↦ x
          · subst hy; simp
          · simp [hy]
  have hνA : νPMF.toMeasure.real A = (γ i x u).toReal := by
    have hmap : νPMF.toMeasure A = (prodPMF (fun m ↦ γ m x)).toMeasure {vVec | vVec i = u} := by
      dsimp only [νPMF]
      rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_finite_dom _) hA]
      congr 1; ext vVec; simp [A]
    rw [Measure.real, hmap, prodPMF_toMeasure_coord_eq]
  have hνA_pos : 0 < νPMF.toMeasure.real A := by rwa [hνA]
  obtain ⟨hmk, _, hinv, hd0, hd1, herg⟩ :=
    tvDist_pow_returnKernel_le hD (pow_pos hε N) hπSA hA hνA_pos
  rw [hνA] at hd0 hd1 herg
  exact ⟨hmk, hinv, hd0, hd1, herg⟩

end TrainedMeasureFinAndBayes

section FinFullExplorationTrajectory

/-- One-step full finite-population exploration `PMF` starting from `xVec : Fin N → X`,
sampling team actions `uVec ~ ∏ j, γ j (xVec j)` and next states
`yVec ~ ∏ j, T (xVec j) (uVec j) (empiricalPMF xVec)`, emitting `(xVec, uVec, yVec)`. -/
def finFullOneStep {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) (xVec : Fin N → X) :
    PMF ((Fin N → X) × (Fin N → U) × (Fin N → X)) :=
  (prodPMF (fun j ↦ γ j (xVec j))).bind fun uVec ↦
    (prodPMF (fun j ↦ T (xVec j) (uVec j) (empiricalPMF xVec))).map fun yVec ↦
      (xVec, uVec, yVec)

/-- Unfolding formula for `finFullOneStep`. -/
lemma finFullOneStep_def {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) (xVec : Fin N → X) :
    finFullOneStep N T γ xVec =
      (prodPMF (fun j ↦ γ j (xVec j))).bind fun uVec ↦
        (prodPMF (fun j ↦ T (xVec j) (uVec j) (empiricalPMF xVec))).map fun yVec ↦
          (xVec, uVec, yVec) := (rfl)

/-- Pointwise mass of `finFullOneStep` on its supported initial configuration `xVec`. -/
theorem finFullOneStep_apply_self {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    (xVec : Fin N → X) (uVec : Fin N → U) (yVec : Fin N → X) :
    finFullOneStep N T γ xVec (xVec, uVec, yVec) =
      prodPMF (fun j ↦ γ j (xVec j)) uVec *
        prodPMF (fun j ↦ T (xVec j) (uVec j) (empiricalPMF xVec)) yVec := by
  classical
  rw [finFullOneStep_def, PMF.bind_apply]
  have hterm : ∀ u' : Fin N → U,
      prodPMF (fun j ↦ γ j (xVec j)) u' *
          ((prodPMF (fun j ↦ T (xVec j) (u' j) (empiricalPMF xVec))).map
            (fun y' ↦ (xVec, u', y'))) (xVec, uVec, yVec) =
        if u' = uVec then
          prodPMF (fun j ↦ γ j (xVec j)) uVec *
            prodPMF (fun j ↦ T (xVec j) (uVec j) (empiricalPMF xVec)) yVec
        else 0 := fun u' ↦ by
    rw [PMF.map_apply]
    by_cases hu : u' = uVec
    · subst hu
      simp only [↓reduceIte]
      congr 1
      rw [tsum_eq_single yVec]
      · simp
      · intro y' hy'
        exact ite_eq_right fun h ↦ absurd (by simpa [Prod.mk.injEq] using h.symm) hy'
    · rw [ite_eq_right fun h ↦ absurd h hu, mul_eq_zero]
      right
      refine tsum_eq_zero_iff.mpr fun y' ↦ ite_eq_right fun h ↦ ?_
      simp only [Prod.mk.injEq] at h
      exact absurd h.2.1.symm hu
  simp_rw [hterm]
  rw [tsum_eq_single uVec fun u' hu' ↦ ite_eq_right fun h ↦ absurd h hu']
  simp

/-- Pointwise mass of `finFullOneStep` vanishes outside `xVec`. -/
theorem finFullOneStep_apply_of_ne {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    {xVec x' : Fin N → X} (hx : x' ≠ xVec) (uVec : Fin N → U) (yVec : Fin N → X) :
    finFullOneStep N T γ xVec (x', uVec, yVec) = 0 := by
  classical
  rw [finFullOneStep_def, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun u' ↦ ?_
  rw [PMF.map_apply, mul_eq_zero]
  right
  refine tsum_eq_zero_iff.mpr fun y' ↦ ite_eq_right fun h ↦ ?_
  simp only [Prod.mk.injEq] at h
  exact absurd h.1 hx

/-- Marginalizing `finFullOneStep N T γ xVec` to the next state configuration `z.2.2` recovers
`finAgentExploreStep N T γ xVec`. -/
theorem map_snd_snd_finFullOneStep {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) (xVec : Fin N → X) :
    (finFullOneStep N T γ xVec).map (fun z ↦ z.2.2) = finAgentExploreStep N T γ xVec := by
  rw [finFullOneStep_def, PMF.map_bind]
  have hsub : (fun uVec : Fin N → U ↦
      ((prodPMF (fun j ↦ T (xVec j) (uVec j) (empiricalPMF xVec))).map
        (fun yVec ↦ (xVec, uVec, yVec))).map (fun z ↦ z.2.2)) =
      fun uVec ↦ prodPMF (fun j ↦ T (xVec j) (uVec j) (empiricalPMF xVec)) := by
    funext uVec
    rw [PMF.map_comp, show (fun z : (Fin N → X) × (Fin N → U) × (Fin N → X) ↦ z.2.2) ∘
      (fun yVec ↦ (xVec, uVec, yVec)) = id from rfl, PMF.map_id]
  simp_rw [hsub]
  ext yVec
  rw [PMF.bind_apply, tsum_fintype, finAgentExploreStep_def, prodPMF_apply]
  have hmul : ∀ uVec : Fin N → U,
      prodPMF (fun j ↦ γ j (xVec j)) uVec *
          prodPMF (fun j ↦ T (xVec j) (uVec j) (empiricalPMF xVec)) yVec =
        ∏ j : Fin N, γ j (xVec j) (uVec j) * T (xVec j) (uVec j) (empiricalPMF xVec) (yVec j) :=
    fun uVec ↦ by rw [prodPMF_apply, prodPMF_apply, ← Finset.prod_mul_distrib]
  simp_rw [hmul]
  rw [← Fintype.prod_sum (fun j u ↦ γ j (xVec j) u * T (xVec j) u (empiricalPMF xVec) (yVec j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype]

/-- Full trajectory transition `PMF` on `(Fin N → X) × (Fin N → U) × (Fin N → X)`,
advancing from `z.2.2 = xVec_{t+1}` to `(xVec_{t+1}, uVec_{t+1}, xVec_{t+2})`. -/
def finStateActionFullStep {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    (z : (Fin N → X) × (Fin N → U) × (Fin N → X)) :
    PMF ((Fin N → X) × (Fin N → U) × (Fin N → X)) :=
  finFullOneStep N T γ z.2.2

/-- Unfolding formula for `finStateActionFullStep`. -/
lemma finStateActionFullStep_def {X U : Type*} [Fintype X] [Fintype U] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    (z : (Fin N → X) × (Fin N → U) × (Fin N → X)) :
    finStateActionFullStep N T γ z = finFullOneStep N T γ z.2.2 := (rfl)

/-- Associated Markov kernel on `(Fin N → X) × (Fin N → U) × (Fin N → X)`. -/
def finStateActionFullKernel {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    Kernel ((Fin N → X) × (Fin N → U) × (Fin N → X))
      ((Fin N → X) × (Fin N → U) × (Fin N → X)) :=
  Kernel.ofPMF (finStateActionFullStep N T γ)

/-- Unfolding formula for `finStateActionFullKernel`. -/
lemma finStateActionFullKernel_def {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    finStateActionFullKernel N T γ = Kernel.ofPMF (finStateActionFullStep N T γ) := (rfl)

/-- Pointwise measure evaluation of `finStateActionFullKernel`. -/
theorem finStateActionFullKernel_apply {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    (z : (Fin N → X) × (Fin N → U) × (Fin N → X)) :
    finStateActionFullKernel N T γ z = (finFullOneStep N T γ z.2.2).toMeasure := by
  rw [finStateActionFullKernel_def, Kernel.ofPMF_apply, finStateActionFullStep_def]

/-- `finStateActionFullKernel` is a Markov kernel. -/
instance isMarkovKernel_finStateActionFullKernel {X U : Type*} [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    IsMarkovKernel (finStateActionFullKernel N T γ) := by
  rw [finStateActionFullKernel_def]
  infer_instance

/-- Stationary law on `(Fin N → X) × (Fin N → U) × (Fin N → X)` obtained by sampling
`xVec_t ~ πVec` and evolving one step via `finFullOneStep N T γ xVec_t`. -/
def jointFinFullMeasure {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U]
    {N : ℕ} [NeZero N] (πVec : Measure (Fin N → X))
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    Measure ((Fin N → X) × (Fin N → U) × (Fin N → X)) :=
  Kernel.ofPMF (finFullOneStep N T γ) ∘ₘ πVec

/-- Unfolding formula for `jointFinFullMeasure`. -/
lemma jointFinFullMeasure_def {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U]
    {N : ℕ} [NeZero N] (πVec : Measure (Fin N → X))
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    jointFinFullMeasure πVec T γ = Kernel.ofPMF (finFullOneStep N T γ) ∘ₘ πVec := (rfl)

/-- `jointFinFullMeasure` is a probability measure whenever `πVec` is. -/
instance isProbabilityMeasure_jointFinFullMeasure {X U : Type*} [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace U]
    {N : ℕ} [NeZero N] (πVec : Measure (Fin N → X)) [IsProbabilityMeasure πVec]
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    IsProbabilityMeasure (jointFinFullMeasure πVec T γ) := by
  rw [jointFinFullMeasure_def]
  infer_instance

/-- Pushing `jointFinFullMeasure πVec T γ` forward to the next state configuration `z.2.2`
gives `finAgentExploreKernel N T γ ∘ₘ πVec` (hence `πVec` whenever `πVec` is invariant). -/
theorem jointFinFullMeasure_map_snd_snd {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U]
    {N : ℕ} [NeZero N] (πVec : Measure (Fin N → X))
    (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U) :
    (jointFinFullMeasure πVec T γ).map (fun z ↦ z.2.2) = finAgentExploreKernel N T γ ∘ₘ πVec := by
  ext B hB
  rw [Measure.map_apply measurable_snd.snd hB, jointFinFullMeasure_def,
    Measure.bind_apply (hB.preimage measurable_snd.snd) (Kernel.aemeasurable _),
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  refine lintegral_congr fun xVec ↦ ?_
  rw [Kernel.ofPMF_apply, ← PMF.toMeasure_map_apply _ _ _ measurable_snd.snd hB,
    map_snd_snd_finFullOneStep, finAgentExploreKernel_apply]

/-- **Invariance of `jointFinFullMeasure`**: if `πVec` is invariant under
`finAgentExploreKernel N T γ`, then `jointFinFullMeasure πVec T γ` is invariant under
`finStateActionFullKernel N T γ`. -/
theorem invariant_finStateActionFullKernel {X U : Type*} [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {N : ℕ} [NeZero N] {πVec : Measure (Fin N → X)}
    {T : X → U → PMF X → PMF X} {γ : Fin N → X → PMF U}
    (hπVec : (finAgentExploreKernel N T γ).Invariant πVec) :
    (finStateActionFullKernel N T γ).Invariant (jointFinFullMeasure πVec T γ) := by
  rw [Kernel.Invariant]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  simp_rw [finStateActionFullKernel_apply, ← Kernel.ofPMF_apply (finFullOneStep N T γ)]
  rw [← lintegral_map (Kernel.measurable_coe _ hB) measurable_snd.snd,
    jointFinFullMeasure_map_snd_snd, hπVec.def,
    ← Measure.bind_apply hB (Kernel.aemeasurable _), ← jointFinFullMeasure_def]

/-- **Full-trajectory Bayes action-independence identity (`\label{learned_model_fin}`, TeX
L978--984)**: conditioning `jointFinFullMeasure πVec T γ` on `{z | z.1 i = x ∧ z.2.1 i = u}`
assigns positive mass `(γ i x u).toReal * πVec.real {xVec | xVec i = x}` and pushes forward along
`z ↦ (empiricalPMF z.1, z.2.2 i)` to
`trainedMeasureFin mPMF πVec i x ⊗ₘ pmfTargetKernel (T x u)`. -/
theorem jointFinFullMeasure_bayes_action_indep {X U : Type*} {N : ℕ} [NeZero N]
    [Fintype X] [Fintype U] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U] {mPMF : MeasurableSpace (PMF X)}
    {πVec : Measure (Fin N → X)} [IsFiniteMeasure πVec]
    {T : X → U → PMF X → PMF X} {γ : Fin N → X → PMF U}
    {i : Fin N} {x : X} {u : U} (hx_pos : 0 < πVec.real {xVec | xVec i = x})
    (hγ_pos : 0 < (γ i x u).toReal)
    (hT_meas : ∀ j : X, Measurable (fun μ : PMF X ↦ (T x u μ j).toReal)) :
    let πFull := jointFinFullMeasure πVec T γ
    let A_iu : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
    πFull.real A_iu = (γ i x u).toReal * πVec.real {xVec | xVec i = x} ∧
      0 < πFull.real A_iu ∧
      IsProbabilityMeasure (condProbMeasure πFull A_iu) ∧
      (condProbMeasure πFull A_iu).map (fun z ↦ (empiricalPMF z.1, z.2.2 i)) =
        trainedMeasureFin mPMF πVec i x ⊗ₘ pmfTargetKernel (T x u) := by
  classical
  intro πFull A_iu
  have : IsProbabilityMeasure (trainedMeasureFin mPMF πVec i x) :=
    isProbabilityMeasure_trainedMeasureFin hx_pos
  have : IsMarkovKernel (pmfTargetKernel (T x u)) := isMarkovKernel_pmfTargetKernel hT_meas
  let q : (Fin N → X) × (Fin N → U) × (Fin N → X) → PMF X × X :=
    fun z ↦ (empiricalPMF z.1, z.2.2 i)
  have hq_meas : Measurable q :=
    (measurable_of_finite_dom _).prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have hA_meas : MeasurableSet A_iu := measurableSet_of_finite A_iu
  have hinter : ∀ {B : Set (PMF X × X)}, MeasurableSet B →
      πFull (q ⁻¹' B ∩ A_iu) =
        γ i x u * ∫⁻ xVec in {xVec | xVec i = x},
          pmfTargetKernel (T x u) (empiricalPMF xVec) (Prod.mk (empiricalPMF xVec) ⁻¹' B) ∂πVec :=
    fun {B} hB ↦ by
      have hS : MeasurableSet (q ⁻¹' B ∩ A_iu) := (hB.preimage hq_meas).inter hA_meas
      rw [show πFull = Kernel.ofPMF (finFullOneStep N T γ) ∘ₘ πVec from rfl,
        Measure.bind_apply hS (Kernel.aemeasurable _)]
      have hfib : ∀ xVec : Fin N → X,
          Kernel.ofPMF (finFullOneStep N T γ) xVec (q ⁻¹' B ∩ A_iu) =
            {xVec | xVec i = x}.indicator
              (fun xVec ↦ γ i x u *
                pmfTargetKernel (T x u) (empiricalPMF xVec) (Prod.mk (empiricalPMF xVec) ⁻¹' B))
              xVec := fun xVec ↦ by
        rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
          PMF.toOuterMeasure_apply_fintype]
        simp only [Set.indicator_apply, Fintype.sum_prod_type]
        by_cases hx : xVec i = x
        · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]
          rw [Finset.sum_eq_single xVec
            (fun x' _ hx' ↦ Finset.sum_eq_zero fun uVec _ ↦ Finset.sum_eq_zero fun yVec _ ↦ by
              by_cases hmem : (x', uVec, yVec) ∈ q ⁻¹' B ∩ A_iu
              · simp [hmem, finFullOneStep_apply_of_ne N T γ hx']
              · simp [hmem])
            (fun hm ↦ absurd (Finset.mem_univ xVec) hm)]
          have hinner_u : ∀ uVec : Fin N → U,
              (∑ yVec : Fin N → X,
                if (xVec, uVec, yVec) ∈ q ⁻¹' B ∩ A_iu then
                  finFullOneStep N T γ xVec (xVec, uVec, yVec) else 0) =
                if uVec i = u then
                  prodPMF (fun j ↦ γ j (xVec j)) uVec *
                    pmfTargetKernel (T x u) (empiricalPMF xVec)
                      (Prod.mk (empiricalPMF xVec) ⁻¹' B)
                else 0 := fun uVec ↦ by
            by_cases hu : uVec i = u
            · simp only [hu, ↓reduceIte]
              have hterm : ∀ yVec : Fin N → X,
                  (if (xVec, uVec, yVec) ∈ q ⁻¹' B ∩ A_iu then
                    finFullOneStep N T γ xVec (xVec, uVec, yVec) else 0) =
                    prodPMF (fun j ↦ γ j (xVec j)) uVec *
                      if yVec i ∈ Prod.mk (empiricalPMF xVec) ⁻¹' B then
                        prodPMF (fun j ↦ T (xVec j) (uVec j) (empiricalPMF xVec)) yVec
                      else 0 := fun yVec ↦ by
                by_cases hy : yVec i ∈ Prod.mk (empiricalPMF xVec) ⁻¹' B
                · have hmem : (xVec, uVec, yVec) ∈ q ⁻¹' B ∩ A_iu := ⟨hy, hx, hu⟩
                  simp [hmem, hy, finFullOneStep_apply_self]
                · have hnot : (xVec, uVec, yVec) ∉ q ⁻¹' B ∩ A_iu := fun h ↦ hy h.1
                  simp [hnot, hy]
              simp_rw [hterm, ← Finset.mul_sum]
              congr 1
              let P_y := prodPMF (fun j ↦ T (xVec j) (uVec j) (empiricalPMF xVec))
              have hB_m : MeasurableSet (Prod.mk (empiricalPMF xVec) ⁻¹' B) :=
                hB.preimage (measurable_const.prodMk measurable_id)
              have hmap_y : (P_y.map (fun yVec ↦ yVec i)).toMeasure
                  (Prod.mk (empiricalPMF xVec) ⁻¹' B) =
                  pmfTargetKernel (T x u) (empiricalPMF xVec)
                    (Prod.mk (empiricalPMF xVec) ⁻¹' B) := by
                have hpt : P_y.map (fun yVec ↦ yVec i) = T x u (empiricalPMF xVec) := by
                  dsimp only [P_y]
                  rw [map_eval_prodPMF, hx, hu]
                rw [hpt, pmfTargetKernel_apply hT_meas]
              rw [← hmap_y,
                PMF.toMeasure_map_apply _ _ _ (measurable_pi_apply i) hB_m,
                PMF.toMeasure_apply_eq_toOuterMeasure_apply _
                  (hB_m.preimage (measurable_pi_apply i)),
                PMF.toOuterMeasure_apply_fintype]
              rfl
            · simp only [hu, ↓reduceIte]
              refine Finset.sum_eq_zero fun yVec _ ↦ ite_eq_right fun hmem ↦ ?_
              exact absurd hmem.2.2 hu
          simp_rw [hinner_u]
          have hpull : (∑ uVec : Fin N → U,
              if uVec i = u then
                prodPMF (fun j ↦ γ j (xVec j)) uVec *
                  pmfTargetKernel (T x u) (empiricalPMF xVec) (Prod.mk (empiricalPMF xVec) ⁻¹' B)
              else 0) =
              (∑ uVec : Fin N → U,
                if uVec i = u then prodPMF (fun j ↦ γ j (xVec j)) uVec else 0) *
                pmfTargetKernel (T x u) (empiricalPMF xVec)
                  (Prod.mk (empiricalPMF xVec) ⁻¹' B) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun uVec _ ↦ ?_
            split_ifs <;> simp
          rw [hpull]
          congr 1
          have hcoord := prodPMF_toMeasure_coord_eq (fun j ↦ γ j (xVec j)) i u
          rw [hx] at hcoord
          rw [← hcoord,
            PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_of_finite _),
            PMF.toOuterMeasure_apply_fintype]
          rfl
        · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]
          refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun uVec _ ↦
            Finset.sum_eq_zero fun yVec _ ↦ ?_
          by_cases hx' : x' = xVec
          · subst hx'
            have hnot : (x', uVec, yVec) ∉ q ⁻¹' B ∩ A_iu := fun hmem ↦ hx hmem.2.1
            simp [hnot]
          · by_cases hmem : (x', uVec, yVec) ∈ q ⁻¹' B ∩ A_iu
            · simp [hmem, finFullOneStep_apply_of_ne N T γ hx']
            · simp [hmem]
      rw [lintegral_congr hfib, lintegral_indicator (measurableSet_of_finite _),
        lintegral_const_mul _ (measurable_of_finite_dom _)]
  have hpiA : πFull A_iu = γ i x u * πVec {xVec | xVec i = x} := by
    have h1 := hinter MeasurableSet.univ
    simp only [Set.preimage_univ, Set.univ_inter, measure_univ, lintegral_one,
      Measure.restrict_apply_univ] at h1
    exact h1
  have hrealA : πFull.real A_iu = (γ i x u).toReal * πVec.real {xVec | xVec i = x} := by
    rw [Measure.real, hpiA, ENNReal.toReal_mul, Measure.real]
  have hposA : 0 < πFull.real A_iu := hrealA.symm ▸ mul_pos hγ_pos hx_pos
  have hγ_ne0 : γ i x u ≠ 0 := fun h0 ↦ by simp [h0] at hγ_pos
  have hγ_top : γ i x u ≠ ∞ := (γ i x).apply_ne_top u
  have : IsFiniteMeasure πFull := by
    dsimp only [πFull]; rw [jointFinFullMeasure_def]; infer_instance
  refine ⟨hrealA, hposA, isProbabilityMeasure_condProbMeasure hposA, ?_⟩
  ext B hB
  rw [Measure.map_apply hq_meas hB, condProbMeasure_def, smul_apply,
    Measure.restrict_apply (hB.preimage hq_meas), smul_eq_mul,
    show q ⁻¹' B ∩ A_iu = q ⁻¹' B ∩ A_iu from rfl,
    hinter hB, hpiA, ENNReal.mul_inv (Or.inl hγ_ne0) (Or.inl hγ_top)]
  have hcancel : ((γ i x u)⁻¹ * (πVec {xVec | xVec i = x})⁻¹) *
        (γ i x u * ∫⁻ xVec in {xVec | xVec i = x},
          pmfTargetKernel (T x u) (empiricalPMF xVec) (Prod.mk (empiricalPMF xVec) ⁻¹' B) ∂πVec) =
      (πVec {xVec | xVec i = x})⁻¹ * ∫⁻ xVec in {xVec | xVec i = x},
        pmfTargetKernel (T x u) (empiricalPMF xVec) (Prod.mk (empiricalPMF xVec) ⁻¹' B) ∂πVec := by
    calc ((γ i x u)⁻¹ * (πVec {xVec | xVec i = x})⁻¹) *
          (γ i x u * ∫⁻ xVec in {xVec | xVec i = x},
            pmfTargetKernel (T x u) (empiricalPMF xVec)
              (Prod.mk (empiricalPMF xVec) ⁻¹' B) ∂πVec)
        = ((γ i x u)⁻¹ * γ i x u) * ((πVec {xVec | xVec i = x})⁻¹ *
            ∫⁻ xVec in {xVec | xVec i = x},
              pmfTargetKernel (T x u) (empiricalPMF xVec)
                (Prod.mk (empiricalPMF xVec) ⁻¹' B) ∂πVec) := by ac_rfl
      _ = (πVec {xVec | xVec i = x})⁻¹ * ∫⁻ xVec in {xVec | xVec i = x},
            pmfTargetKernel (T x u) (empiricalPMF xVec)
              (Prod.mk (empiricalPMF xVec) ⁻¹' B) ∂πVec := by
          rw [ENNReal.inv_mul_cancel hγ_ne0 hγ_top, one_mul]
  rw [hcancel, Measure.compProd_apply hB, trainedMeasureFin_def,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hB) (measurable_of_finite_dom _),
    condProbMeasure_def, lintegral_smul_measure, smul_eq_mul]

private lemma finFull_hit_A_fibre_ge {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    {N : ℕ} [NeZero N] {T : X → U → PMF X → PMF X} {γ : Fin N → X → PMF U}
    {i : Fin N} {x x' : X} {u : U} {ε : ℝ} (hε : 0 ≤ ε)
    (hlb : ∀ (a : X) (b : U) (μ : PMF X), isEmpiricalPMF N μ → ε ≤ (T a b μ x').toReal)
    {z : (Fin N → X) × (Fin N → U) × (Fin N → X)} (hz : z.2.2 i = x) :
    γ i x u * ENNReal.ofReal (ε ^ N) ≤
      finStateActionFullKernel N T γ z
        ({w | w.2.2 = fun _ ↦ x'} ∩ {w | w.1 i = x ∧ w.2.1 i = u}) := by
  classical
  let E : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {w | w.2.2 = fun _ ↦ x'}
  let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {w | w.1 i = x ∧ w.2.1 i = u}
  change γ i x u * ENNReal.ofReal (ε ^ N) ≤ finStateActionFullKernel N T γ z (E ∩ A)
  rw [finStateActionFullKernel_apply,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_of_finite _),
    PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Fintype.sum_prod_type]
  have hsingle_x :
      (∑ uVec : Fin N → U, ∑ yVec : Fin N → X,
        if (z.2.2, uVec, yVec) ∈ E ∩ A then
          finFullOneStep N T γ z.2.2 (z.2.2, uVec, yVec) else 0) ≤
        ∑ xVec : Fin N → X, ∑ uVec : Fin N → U, ∑ yVec : Fin N → X,
          if (xVec, uVec, yVec) ∈ E ∩ A then
            finFullOneStep N T γ z.2.2 (xVec, uVec, yVec) else 0 :=
    Finset.single_le_sum (f := fun xVec ↦ ∑ uVec : Fin N → U, ∑ yVec : Fin N → X,
      if (xVec, uVec, yVec) ∈ E ∩ A then finFullOneStep N T γ z.2.2 (xVec, uVec, yVec) else 0)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ bot_le)
      (Finset.mem_univ z.2.2)
  refine le_trans ?_ hsingle_x
  have hsingle_y :
      (∑ uVec : Fin N → U,
        if (z.2.2, uVec, fun _ ↦ x') ∈ E ∩ A then
          finFullOneStep N T γ z.2.2 (z.2.2, uVec, fun _ ↦ x') else 0) ≤
        ∑ uVec : Fin N → U, ∑ yVec : Fin N → X,
          if (z.2.2, uVec, yVec) ∈ E ∩ A then
            finFullOneStep N T γ z.2.2 (z.2.2, uVec, yVec) else 0 := by
    refine Finset.sum_le_sum fun uVec _ ↦ ?_
    exact Finset.single_le_sum
      (f := fun yVec : Fin N → X ↦ if (z.2.2, uVec, yVec) ∈ E ∩ A then
        finFullOneStep N T γ z.2.2 (z.2.2, uVec, yVec) else 0)
      (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ (fun _ : Fin N ↦ x'))
  refine le_trans ?_ hsingle_y
  have hterm : ∀ uVec : Fin N → U,
      (if uVec i = u then
        prodPMF (fun j ↦ γ j (z.2.2 j)) uVec * ENNReal.ofReal (ε ^ N) else 0) ≤
        if (z.2.2, uVec, fun _ ↦ x') ∈ E ∩ A then
          finFullOneStep N T γ z.2.2 (z.2.2, uVec, fun _ ↦ x') else 0 := fun uVec ↦ by
    by_cases hu : uVec i = u
    · have hmem : (z.2.2, uVec, fun _ ↦ x') ∈ E ∩ A := ⟨rfl, hz, hu⟩
      simp only [hu, hmem, ↓reduceIte, finFullOneStep_apply_self]
      gcongr
      rw [← ENNReal.ofReal_toReal ((prodPMF _).apply_ne_top _), toReal_prodPMF_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ε ^ N = ∏ _j : Fin N, ε := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ j : Fin N, (T (z.2.2 j) (uVec j) (empiricalPMF z.2.2) x').toReal :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hε) fun j _ ↦
              hlb (z.2.2 j) (uVec j) (empiricalPMF z.2.2)
                ((isEmpiricalPMF_iff N _).mpr ⟨z.2.2, rfl⟩)
    · have hnot : (z.2.2, uVec, fun _ ↦ x') ∉ E ∩ A := fun h ↦ hu h.2.2
      simp [hu, hnot]
  refine le_trans ?_ (Finset.sum_le_sum fun uVec _ ↦ hterm uVec)
  have hsum_u : (∑ uVec : Fin N → U,
      if uVec i = u then
        prodPMF (fun j ↦ γ j (z.2.2 j)) uVec * ENNReal.ofReal (ε ^ N)
      else 0) =
      (∑ uVec : Fin N → U, if uVec i = u then prodPMF (fun j ↦ γ j (z.2.2 j)) uVec else 0) *
        ENNReal.ofReal (ε ^ N) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun uVec _ ↦ by split_ifs <;> simp
  rw [hsum_u]
  have hcoord := prodPMF_toMeasure_coord_eq (fun j ↦ γ j (z.2.2 j)) i u
  rw [hz] at hcoord
  rw [← hcoord, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_of_finite _),
    PMF.toOuterMeasure_apply_fintype]
  rfl

private lemma finFull_restrict_compl_eq {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    {N : ℕ} [NeZero N] {T : X → U → PMF X → PMF X} {γ : Fin N → X → PMF U}
    {i : Fin N} {x : X} {u : U}
    (hA : MeasurableSet ({w : (Fin N → X) × (Fin N → U) × (Fin N → X) |
      w.1 i = x ∧ w.2.1 i = u}))
    {y : (Fin N → X) × (Fin N → U) × (Fin N → X)} (hy : y.2.2 i ≠ x) :
    (finStateActionFullKernel N T γ).restrict hA.compl y = finStateActionFullKernel N T γ y := by
  classical
  ext B hB
  rw [Kernel.restrict_apply' _ hA.compl y hB, finStateActionFullKernel_apply]
  simp only [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hB.inter hA.compl),
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hB, PMF.toOuterMeasure_apply_fintype,
    Set.indicator_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xVec _ ↦ Finset.sum_congr rfl fun uVec _ ↦
    Finset.sum_congr rfl fun yVec _ ↦ ?_
  by_cases hxV : xVec = y.2.2
  · subst hxV
    have hnotA : (y.2.2, uVec, yVec) ∉ ({w : (Fin N → X) × (Fin N → U) × (Fin N → X) |
        w.1 i = x ∧ w.2.1 i = u} : Set _) := fun hmem ↦ hy hmem.1
    by_cases hmemB : (y.2.2, uVec, yVec) ∈ B <;> simp [hmemB, hnotA]
  · simp [finFullOneStep_apply_of_ne N T γ hxV]

private lemma measure_restrict_compl_eq_self {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S : Set α} (hS : MeasurableSet S) (h0 : μ S = 0) :
    μ.restrict Sᶜ = μ := by
  ext B hB
  rw [Measure.restrict_apply hB]
  have hdisj : B = (B ∩ Sᶜ) ∪ (B ∩ S) := by ext y; simp; tauto
  have hB0 : μ (B ∩ S) = 0 := le_antisymm ((measure_mono Set.inter_subset_right).trans h0.le) bot_le
  have hdis : Disjoint (B ∩ Sᶜ) (B ∩ S) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  calc μ (B ∩ Sᶜ) = μ (B ∩ Sᶜ) + μ (B ∩ S) := by rw [hB0, add_zero]
    _ = μ ((B ∩ Sᶜ) ∪ (B ∩ S)) := (measure_union hdis (hB.inter hS)).symm
    _ = μ B := by rw [← hdisj]

private lemma avoid_pow_full_le_map {X U : Type*} [Fintype X] [Fintype U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    {N : ℕ} [NeZero N] {T : X → U → PMF X → PMF X} {γ : Fin N → X → PMF U}
    {i : Fin N} {x : X} {u : U} {xStarVec : Fin N → X}
    (hx_star : xStarVec i ≠ x) (zStar : (Fin N → X) × (Fin N → U) × (Fin N → X))
    (hz_star : zStar.2.2 = xStarVec) :
    let κExp := finAgentExploreKernel N T γ
    let κFull := finStateActionFullKernel N T γ
    let As : Set (Fin N → X) := {xVec | xVec i = x}
    let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {w | w.1 i = x ∧ w.2.1 i = u}
    have hAs : MeasurableSet As := (measurableSet_singleton x).preimage (measurable_pi_apply i)
    have hA : MeasurableSet A := measurableSet_of_finite A
    ∀ r : ℕ,
      (((κExp.restrict hAs.compl) ^ r) xStarVec As = 0) ∧
      ((κExp.restrict hAs.compl) ^ r) xStarVec ≤
        (((κFull.restrict hA.compl) ^ r) zStar).map (fun w ↦ w.2.2) := by
  intro κExp κFull As A hAs hA r
  induction r with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [Kernel.one_def, Kernel.id_apply, As, hx_star]
    · refine le_of_eq ?_
      ext B hB
      simp only [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.map_apply measurable_snd.snd hB,
        Measure.dirac_apply' _ (hB.preimage measurable_snd.snd), Measure.dirac_apply' _ hB]
      rw [← hz_star]
      rfl
  | succ r ih =>
    rcases ih with ⟨ih0, ih_le⟩
    have hpowE : ((κExp.restrict hAs.compl) ^ (r + 1) : Kernel _ _) =
        κExp.restrict hAs.compl ∘ₖ ((κExp.restrict hAs.compl) ^ r) := by
      simpa only [Nat.add_comm r 1, pow_one] using Kernel.pow_add (κExp.restrict hAs.compl) 1 r
    have hpowF : ((κFull.restrict hA.compl) ^ (r + 1) : Kernel _ _) =
        κFull.restrict hA.compl ∘ₖ ((κFull.restrict hA.compl) ^ r) := by
      simpa only [Nat.add_comm r 1, pow_one] using Kernel.pow_add (κFull.restrict hA.compl) 1 r
    refine ⟨?_, ?_⟩
    · rw [hpowE, Kernel.comp_apply' _ _ xStarVec hAs]
      have hz : ∀ y, κExp.restrict hAs.compl y As = 0 := fun y ↦ by
        rw [Kernel.restrict_apply' κExp hAs.compl y hAs, Set.inter_compl_self, measure_empty]
      simp [hz]
    · refine Measure.le_iff.mpr fun B hB ↦ ?_
      rw [Measure.map_apply measurable_snd.snd hB, hpowE, hpowF,
        Kernel.comp_apply' _ _ xStarVec hB,
        Kernel.comp_apply' _ _ zStar (hB.preimage measurable_snd.snd)]
      let μr := ((κExp.restrict hAs.compl) ^ r) xStarVec
      let νr := ((κFull.restrict hA.compl) ^ r) zStar
      have hrest : μr.restrict Asᶜ = μr := measure_restrict_compl_eq_self μr hAs ih0
      calc ∫⁻ y, κExp.restrict hAs.compl y B ∂μr
          = ∫⁻ y in Asᶜ, κExp.restrict hAs.compl y B ∂μr := by
            conv_lhs => rw [← hrest]
        _ ≤ ∫⁻ y in Asᶜ, κExp y B ∂μr := by
            refine setLIntegral_mono_ae (Kernel.measurable_coe _ hB).aemeasurable
              (Eventually.of_forall fun y _ ↦ ?_)
            rw [Kernel.restrict_apply' κExp hAs.compl y hB]
            exact measure_mono Set.inter_subset_left
        _ ≤ ∫⁻ y in Asᶜ, κExp y B ∂(νr.map (fun w ↦ w.2.2)) :=
            lintegral_mono' (Measure.restrict_mono Set.Subset.rfl ih_le) le_rfl
        _ = ∫⁻ w in {w | w.2.2 ∈ Asᶜ}, κExp w.2.2 B ∂νr := by
            simpa only [Set.preimage] using
              setLIntegral_map hAs.compl (Kernel.measurable_coe κExp hB) measurable_snd.snd
                (μ := νr)
        _ = ∫⁻ w in {w | w.2.2 ∈ Asᶜ}, κFull.restrict hA.compl w ((fun u ↦ u.2.2) ⁻¹' B) ∂νr := by
            refine setLIntegral_congr_fun (hAs.compl.preimage measurable_snd.snd) fun w hw ↦ ?_
            rw [finFull_restrict_compl_eq hA hw, finStateActionFullKernel_apply,
              ← PMF.toMeasure_map_apply _ _ _ measurable_snd.snd hB,
              map_snd_snd_finFullOneStep, finAgentExploreKernel_apply]
        _ ≤ ∫⁻ w, κFull.restrict hA.compl w ((fun u ↦ u.2.2) ⁻¹' B) ∂νr :=
            setLIntegral_le_lintegral _ _

/-- **Uniform geometric ergodicity of the watched full finite-population exploration chain**:
under `[Kernel.IsIrreducible Measure.count (finAgentExploreKernel N T γ)]`, uniform target lower
bound `ε ≤ (T a b μ x').toReal` for all empirical `μ` (`0 < ε`, TeX L967), and positive
exploration weight `0 < (γ i x u).toReal` (`\label{pos_expo}`), the `(x^i, u^i) = (x, u)`-watched
return-time kernel `returnKernel (finStateActionFullKernel N T γ) hA` hits `A` uniformly in `L`
steps and converges to `condProbMeasure (jointFinFullMeasure πVec T γ) A` in total variation at a
uniform geometric rate `K_erg * ρ ^ k`. -/
theorem finStateActionFullReturnKernel_ergodic {X U : Type*} [Fintype X] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (γ : Fin N → X → PMF U)
    [Kernel.IsIrreducible Measure.count (finAgentExploreKernel N T γ)]
    {πVec : Measure (Fin N → X)} [IsProbabilityMeasure πVec]
    (hπVec : (finAgentExploreKernel N T γ).Invariant πVec)
    {i : Fin N} {x : X} {u : U} (x' : X) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ (a : X) (b : U) (μ : PMF X), isEmpiricalPMF N μ → ε ≤ (T a b μ x').toReal)
    (hγ_pos : 0 < (γ i x u).toReal) :
    let κFull := finStateActionFullKernel N T γ
    let πFull := jointFinFullMeasure πVec T γ
    let A : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.1 i = x ∧ z.2.1 i = u}
    have hA : MeasurableSet A :=
      ((measurableSet_singleton x).preimage ((measurable_pi_apply i).comp measurable_fst)).inter
        ((measurableSet_singleton u).preimage ((measurable_pi_apply i).comp measurable_snd.fst))
    ∃ (L : ℕ) (δ_hit K_erg ρ : ℝ), 0 < L ∧ 0 < δ_hit ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ z : (Fin N → X) × (Fin N → U) × (Fin N → X), ENNReal.ofReal δ_hit ≤ ((κFull ^ L) z) A) ∧
      0 < πFull.real A ∧
      IsMarkovKernel (returnKernel κFull hA) ∧
      IsProbabilityMeasure (condProbMeasure πFull A) ∧
      (returnKernel κFull hA).Invariant (condProbMeasure πFull A) ∧
      ∀ (k : ℕ) (z : (Fin N → X) × (Fin N → U) × (Fin N → X)),
        tvDist (((returnKernel κFull hA) ^ k) z) (condProbMeasure πFull A) ≤ K_erg * ρ ^ k := by
  classical
  intro κFull πFull A hA
  let κExp := finAgentExploreKernel N T γ
  let xStarVec : Fin N → X := fun _ ↦ x'
  let zStar : (Fin N → X) × (Fin N → U) × (Fin N → X) := (xStarVec, fun _ ↦ u, xStarVec)
  let E : Set ((Fin N → X) × (Fin N → U) × (Fin N → X)) := {z | z.2.2 = xStarVec}
  have hE : MeasurableSet E := measurableSet_of_finite E
  have hπ_inv : κFull.Invariant πFull := invariant_finStateActionFullKernel hπVec
  have hconst : ∀ y ∈ E, κFull y = κFull zStar := fun y hy ↦ by
    dsimp only [κFull]
    rw [finStateActionFullKernel_apply, finStateActionFullKernel_apply, hy]
  have hεN : 0 < ε ^ N := pow_pos hε N
  have hhitE : ∀ z : (Fin N → X) × (Fin N → U) × (Fin N → X),
      ENNReal.ofReal (ε ^ N) ≤ κFull z E := fun z ↦ by
    dsimp only [κFull, E]
    rw [finStateActionFullKernel_apply,
      show {z : (Fin N → X) × (Fin N → U) × (Fin N → X) | z.2.2 = xStarVec} =
        (fun w ↦ w.2.2) ⁻¹' {xStarVec} from rfl,
      ← PMF.toMeasure_map_apply _ _ _ measurable_snd.snd (measurableSet_singleton xStarVec),
      map_snd_snd_finFullOneStep, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← ENNReal.ofReal_toReal ((finAgentExploreStep N T γ z.2.2).apply_ne_top xStarVec)]
    exact ENNReal.ofReal_le_ofReal (finAgentExploreStep_apply_const_ge N T γ hε.le hlb z.2.2).2
  have hγ_ne0 : γ i x u ≠ 0 := fun h0 ↦ by simp [h0] at hγ_pos
  have hc_pos : 0 < γ i x u * ENNReal.ofReal (ε ^ N) :=
    ENNReal.mul_pos hγ_ne0 (ENNReal.ofReal_pos.mpr hεN).ne'
  have hself_pos : 0 < returnKernel κFull hA zStar E := by
    by_cases hxx : x' = x
    · have hz : zStar.2.2 i = x := hxx
      have hge := finFull_hit_A_fibre_ge (T := T) (γ := γ) (u := u) (x' := x') hε.le hlb hz
      refine lt_of_lt_of_le hc_pos (le_trans hge ?_)
      rw [← Kernel.restrict_apply' κFull hA zStar hE, returnKernel_eq_restrict_add_comp κFull hA,
        add_apply, add_apply]
      exact le_self_add
    · let As : Set (Fin N → X) := {xVec | xVec i = x}
      have hAs : MeasurableSet As := (measurableSet_singleton x).preimage (measurable_pi_apply i)
      have hreach_ex : ∃ n : ℕ, 0 < ((κExp ^ n) xStarVec) As := by
        obtain ⟨n, hn⟩ := Kernel.exists_pos_pow_apply_singleton (κ := κExp) xStarVec (fun _ ↦ x)
        refine ⟨n, lt_of_lt_of_le hn (measure_mono ?_)⟩
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        rfl
      let n₀ := Nat.find hreach_ex
      have hn₀_pos : 0 < ((κExp ^ n₀) xStarVec) As := Nat.find_spec hreach_ex
      have hn₀_ne0 : n₀ ≠ 0 := by
        intro h0
        rw [h0, pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ hAs,
          Set.indicator_of_notMem (by simp [As, xStarVec, hxx])] at hn₀_pos
        exact lt_irrefl 0 hn₀_pos
      obtain ⟨r₀, hr₀_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_ne0
      have hmin : ∀ r ≤ r₀, ((κExp ^ r) xStarVec) As = 0 := fun r hr ↦ by
        have hlt : r < n₀ := by omega
        exact le_antisymm (not_lt.mp (Nat.find_min hreach_ex hlt)) bot_le
      have hexact : ∀ r ≤ r₀, ((κExp.restrict hAs.compl) ^ r) xStarVec = (κExp ^ r) xStarVec := by
        intro r hr
        induction r with
        | zero => simp [Kernel.one_def]
        | succ r ih =>
          have ih' := ih (Nat.le_of_succ_le hr)
          have hpow1 : ((κExp.restrict hAs.compl) ^ (r + 1) : Kernel _ _) =
              κExp.restrict hAs.compl ∘ₖ ((κExp.restrict hAs.compl) ^ r) := by
            simpa only [Nat.add_comm r 1, pow_one] using
              Kernel.pow_add (κExp.restrict hAs.compl) 1 r
          have hpow2 : (κExp ^ (r + 1) : Kernel _ _) = κExp ∘ₖ (κExp ^ r) := by
            simpa only [Nat.add_comm r 1, pow_one] using Kernel.pow_add κExp 1 r
          ext B hB
          rw [hpow1, hpow2, Kernel.comp_apply' _ _ xStarVec hB,
            Kernel.comp_apply' _ _ xStarVec hB, ih']
          have hpt : ∀ y, κExp.restrict hAs.compl y B = κExp y (B ∩ Asᶜ) := fun y ↦
            Kernel.restrict_apply' κExp hAs.compl y hB
          simp_rw [hpt]
          rw [← Kernel.comp_apply' _ _ xStarVec (hB.inter hAs.compl), ← hpow2]
          have h0 : ((κExp ^ (r + 1)) xStarVec) (B ∩ As) = 0 :=
            le_antisymm ((measure_mono Set.inter_subset_right).trans (hmin (r + 1) hr).le) bot_le
          have hdisj : B = (B ∩ Asᶜ) ∪ (B ∩ As) := by ext y; simp; tauto
          have hdis : Disjoint (B ∩ Asᶜ) (B ∩ As) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
          calc ((κExp ^ (r + 1)) xStarVec) (B ∩ Asᶜ)
              = ((κExp ^ (r + 1)) xStarVec) (B ∩ Asᶜ) + ((κExp ^ (r + 1)) xStarVec) (B ∩ As) := by
                rw [h0, add_zero]
            _ = ((κExp ^ (r + 1)) xStarVec) ((B ∩ Asᶜ) ∪ (B ∩ As)) :=
                (measure_union hdis (hB.inter hAs)).symm
            _ = ((κExp ^ (r + 1)) xStarVec) B := by rw [← hdisj]
            _ = ∫⁻ b, κExp b B ∂(κExp ^ r) xStarVec := by
                rw [hpow2, Kernel.comp_apply' _ _ xStarVec hB]
      let c_hit := γ i x u * ENNReal.ofReal (ε ^ N)
      let νr := ((κFull.restrict hA.compl) ^ r₀) zStar
      let μr := ((κExp.restrict hAs.compl) ^ r₀) xStarVec
      have hres := avoid_pow_full_le_map (T := T) (γ := γ) (i := i) (x := x) (u := u)
        (xStarVec := xStarVec) hxx zStar rfl r₀
      have hcomp_pow : ((κFull.restrict hA) ∘ₖ ((κFull.restrict hA.compl) ^ (r₀ + 1))) zStar E ≤
          returnKernel κFull hA zStar E := by
        rw [returnKernel_def, Kernel.sum_apply, Measure.sum_apply _ hE]
        exact le_tsum (fun m ↦ (((κFull.restrict hA) ∘ₖ ((κFull.restrict hA.compl) ^ m)) zStar) E)
          (r₀ + 1)
      have hpowF : ((κFull.restrict hA.compl) ^ (r₀ + 1) : Kernel _ _) =
          κFull.restrict hA.compl ∘ₖ ((κFull.restrict hA.compl) ^ r₀) := by
        simpa only [Nat.add_comm r₀ 1, pow_one] using Kernel.pow_add (κFull.restrict hA.compl) 1 r₀
      have hpowE : (κExp ^ (r₀ + 1) : Kernel _ _) = κExp ∘ₖ (κExp ^ r₀) := by
        simpa only [Nat.add_comm r₀ 1, pow_one] using Kernel.pow_add κExp 1 r₀
      have hc_mul_pos : 0 < c_hit * ((κExp ^ n₀) xStarVec) As :=
        ENNReal.mul_pos hc_pos.ne' hn₀_pos.ne'
      refine lt_of_lt_of_le hc_mul_pos (le_trans ?_ hcomp_pow)
      have hmu_rest : μr.restrict Asᶜ = μr := measure_restrict_compl_eq_self μr hAs hres.1
      have hAs_pre : MeasurableSet {w : (Fin N → X) × (Fin N → U) × (Fin N → X) | w.2.2 ∈ As} :=
        hAs.preimage measurable_snd.snd
      have hAsc_pre : MeasurableSet
          {w : (Fin N → X) × (Fin N → U) × (Fin N → X) | w.2.2 ∈ Asᶜ} :=
        hAs.compl.preimage measurable_snd.snd
      have hker_eq : ∀ w : (Fin N → X) × (Fin N → U) × (Fin N → X),
          κExp w.2.2 As = κFull w {w₁ | w₁.2.2 ∈ As} := fun w ↦ by
        rw [finStateActionFullKernel_apply,
          show {w₁ : (Fin N → X) × (Fin N → U) × (Fin N → X) | w₁.2.2 ∈ As} =
            (fun w₁ ↦ w₁.2.2) ⁻¹' As from rfl,
          ← PMF.toMeasure_map_apply _ _ _ measurable_snd.snd hAs,
          map_snd_snd_finFullOneStep, finAgentExploreKernel_apply]
      have h_lin : ∫⁻ y in Asᶜ, κExp y As ∂μr ≤
          ∫⁻ y in Asᶜ, κExp y As ∂(νr.map (fun w ↦ w.2.2)) :=
        lintegral_mono' (Measure.restrict_mono Set.Subset.rfl hres.2) le_rfl
      calc c_hit * ((κExp ^ n₀) xStarVec) As
          = c_hit * ∫⁻ y, κExp y As ∂μr := by
            rw [hr₀_eq, hpowE, Kernel.comp_apply' _ _ xStarVec hAs, ← hexact r₀ le_rfl]
        _ = c_hit * ∫⁻ y in Asᶜ, κExp y As ∂μr := by
            congr 1; conv_lhs => rw [← hmu_rest]
        _ ≤ c_hit * ∫⁻ y in Asᶜ, κExp y As ∂(νr.map (fun w ↦ w.2.2)) := by
            gcongr
        _ = c_hit * ∫⁻ w in {w | w.2.2 ∈ Asᶜ}, κExp w.2.2 As ∂νr := by
            congr 1
            simpa only [Set.preimage] using
              setLIntegral_map hAs.compl (Kernel.measurable_coe κExp hAs) measurable_snd.snd
                (μ := νr)
        _ = ∫⁻ w in {w | w.2.2 ∈ Asᶜ}, c_hit * κFull w {w₁ | w₁.2.2 ∈ As} ∂νr := by
            rw [← lintegral_const_mul _ (measurable_of_finite_dom _)]
            exact setLIntegral_congr_fun hAsc_pre fun w _ ↦ congrArg (c_hit * ·) (hker_eq w)
        _ = ∫⁻ w in {w | w.2.2 ∈ Asᶜ}, (∫⁻ _w₁ in {w₁ | w₁.2.2 ∈ As}, c_hit ∂(κFull w)) ∂νr := by
            refine setLIntegral_congr_fun hAsc_pre fun w _ ↦ ?_
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ w in {w | w.2.2 ∈ Asᶜ},
              (∫⁻ w₁ in {w₁ | w₁.2.2 ∈ As}, κFull w₁ (E ∩ A) ∂(κFull w)) ∂νr := by
            refine lintegral_mono fun w ↦ ?_
            refine setLIntegral_mono_ae (Kernel.measurable_coe κFull (hE.inter hA)).aemeasurable
              (Eventually.of_forall fun w₁ hw₁ ↦ ?_)
            exact finFull_hit_A_fibre_ge hε.le hlb hw₁
        _ ≤ ∫⁻ w in {w | w.2.2 ∈ Asᶜ}, (∫⁻ w₁, κFull.restrict hA w₁ E ∂(κFull.restrict hA.compl w))
              ∂νr := by
            refine setLIntegral_mono_ae (measurable_of_finite_dom _).aemeasurable
              (Eventually.of_forall fun w hw ↦ ?_)
            rw [finFull_restrict_compl_eq hA hw]
            calc ∫⁻ w₁ in {w₁ | w₁.2.2 ∈ As}, κFull w₁ (E ∩ A) ∂(κFull w)
                = ∫⁻ w₁ in {w₁ | w₁.2.2 ∈ As}, κFull.restrict hA w₁ E ∂(κFull w) := by
                  refine setLIntegral_congr_fun hAs_pre fun w₁ _ ↦ ?_
                  exact (Kernel.restrict_apply' κFull hA w₁ hE).symm
              _ ≤ ∫⁻ w₁, κFull.restrict hA w₁ E ∂(κFull w) := setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ w, (∫⁻ w₁, κFull.restrict hA w₁ E ∂(κFull.restrict hA.compl w)) ∂νr :=
            setLIntegral_le_lintegral _ _
        _ = (((κFull.restrict hA) ∘ₖ ((κFull.restrict hA.compl) ^ (r₀ + 1))) zStar) E := by
            rw [Kernel.comp_apply' _ _ zStar hE, hpowF, Kernel.comp_apply,
              Measure.lintegral_bind (Kernel.aemeasurable _)
                (Kernel.measurable_coe _ hE).aemeasurable]
  have hret_le_one : returnKernel κFull hA zStar E ≤ 1 := by
    have htele : ∀ M : ℕ,
        (∑ m ∈ Finset.range M, (((κFull.restrict hA) ∘ₖ ((κFull.restrict hA.compl) ^ m)) zStar)
          Set.univ) + (((κFull.restrict hA.compl) ^ M) zStar) Set.univ = 1 := fun M ↦ by
      induction M with
      | zero => simp [Kernel.one_def, Kernel.id_apply]
      | succ M ih =>
        have hpow : ((κFull.restrict hA.compl) ^ (M + 1) : Kernel _ _) =
            κFull.restrict hA.compl ∘ₖ ((κFull.restrict hA.compl) ^ M) := by
          simpa only [Nat.add_comm M 1, pow_one] using Kernel.pow_add (κFull.restrict hA.compl) 1 M
        have hstep : (((κFull.restrict hA) ∘ₖ ((κFull.restrict hA.compl) ^ M)) zStar) Set.univ +
            (((κFull.restrict hA.compl) ^ (M + 1)) zStar) Set.univ =
            (((κFull.restrict hA.compl) ^ M) zStar) Set.univ := by
          rw [hpow, Kernel.comp_apply' _ _ zStar MeasurableSet.univ,
            Kernel.comp_apply' _ _ zStar MeasurableSet.univ,
            ← lintegral_add_left (Kernel.measurable_coe _ MeasurableSet.univ)]
          have hsum1 : ∀ y, (κFull.restrict hA y) Set.univ + (κFull.restrict hA.compl y) Set.univ =
              1 := fun y ↦ by
            rw [Kernel.restrict_apply' κFull hA y MeasurableSet.univ,
              Kernel.restrict_apply' κFull hA.compl y MeasurableSet.univ,
              Set.univ_inter, Set.univ_inter]
            exact (measure_add_measure_compl hA).trans measure_univ
          simp_rw [hsum1, lintegral_one]
        rw [Finset.sum_range_succ, add_assoc, hstep, ih]
    calc returnKernel κFull hA zStar E
        ≤ returnKernel κFull hA zStar Set.univ := measure_mono (Set.subset_univ E)
      _ = ∑' m : ℕ, (((κFull.restrict hA) ∘ₖ ((κFull.restrict hA.compl) ^ m)) zStar) Set.univ := by
          rw [returnKernel_def, Kernel.sum_apply, Measure.sum_apply _ MeasurableSet.univ]
      _ ≤ 1 := ENNReal.tsum_le_of_sum_range_le fun M ↦ le_trans le_self_add (htele M).le
  have hp_top : returnKernel κFull hA zStar E ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt hret_le_one ENNReal.one_lt_top)
  let p_self : ℝ := (returnKernel κFull hA zStar E).toReal
  have hp_pos : 0 < p_self := ENNReal.toReal_pos hself_pos.ne' hp_top
  have hp_le : ENNReal.ofReal p_self ≤ returnKernel κFull hA zStar E :=
    (ENNReal.ofReal_toReal hp_top).le
  exact returnKernel_ergodic_of_const_fibre hπ_inv hA hE hconst hεN hp_pos hhitE hp_le

end FinFullExplorationTrajectory

end

end Papers.arxiv_2408_00991

end

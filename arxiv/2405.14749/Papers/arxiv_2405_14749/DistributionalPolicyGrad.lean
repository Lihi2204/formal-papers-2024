module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.DistributionalBellmanBridge
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Distributional Policy Gradient Theorem, Measure-to-PDF Derivative, and DPG (`arXiv:2405.14749v3`)

Formalization of the exact distributional policy gradient theory in Yu, Xiao, and Ying
(`arXiv:2405.14749v3`, Section 3 and Appendices A and B) under standard Lean axioms:

1. **Distributional policy gradient theorem (`theorem:DistPolicyGrad`)**: repaired `t`-step affine
   pushforward composition `signedChainPushforward`, one-step signed-measure Bellman relation,
   finite-horizon unrolling via `MDP.prefixPMF`/`MDP.trajMeasure`, absorbing-state cancellation,
   and infinite-horizon Lipschitz-duality convergence `O(γ^H)`.
2. **Measure-to-PDF derivative corollary (`corollary:MeasureToPDF`)**: mass-0 property, CDF
   derivative `∂_θ F_{Z_θ^s}(x) = ∇_θ η_θ^s((-∞, x])`, and `∂_x (dη (-∞, x]) = ∂_θ f(θ₀, x)`.
3. **Algorithm `algo:DPG`**: `dpgEval`, `dpgStep`, `dpgIter`, `dpgRun`, and stationarity.

## Main declarations

- `signedChainPushforward`, `signedChainPushforward_eq`,
  `signedChainPushforward_reversed_order_counterexample`, `stateSignedGradTerm`,
  `bellman_signedMeasure_grad`, `historyStageCost`, `expectedSubTrajOp`,
  `prefixExpectationSigned`, `distPolicyGrad_finite_unroll`, `distPolicyGrad_absorbing`,
  `distPolicyGrad_tendsto_lipschitz`, `signedIntegral_eq_jordan_sub`.
- `hasDerivAt_cdf_of_hasMeasureDeriv`, `hasDerivAt_measureDeriv_Iic_of_dominated`,
  `hasDerivAt_measureDeriv_Iic_of_continuous`.
- `dpgEval`, `dpgStep`, `dpgIter`, `dpgRun`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2405.14749v3`): Section 3
(`root.tex:278–341`) and Appendices A–B (`root.tex:694–718, 788–844`, `algo:DPG`,
`theorem:DistPolicyGrad`, `corollary:MeasureToPDF`).

## Formalization notes

In `theorem:DistPolicyGrad` (Section 3 and Appendix B, `root.tex:327, 794, 809–813`), the source
paper reverses the composition order `(b_{c_0, γ})_# ... (b_{c_{t-1}, γ})_# =`
`(b_{c_{t-1} + γ c_{t-2} + ... + γ^{t-1} c_0, γ^t})_#`.
Here `signedChainPushforward` proves the repaired composition
`(b_{c_0 + γ c_1 + ... + γ^{t-1} c_{t-1}, γ^t})_#` (`signedChainPushforward_eq`) together with a
concrete disproof of the reversed formula (`signedChainPushforward_reversed_order_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Interval Papers.arxiv_2405_14749

universe u

/-! ### 1. Distributional Policy Gradient Theorem (`theorem:DistPolicyGrad`) -/

section DistributionalPolicyGradient

private lemma signedMeasure_finset_sum_apply' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → SignedMeasure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction with
  | empty => simp | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma signedAffinePushforward_zero_one (ν : SignedMeasure ℝ) :
    signedAffinePushforward 0 1 ν = ν := by
  ext A hA; rw [signedAffinePushforward_apply 0 1 ν hA]
  rw [show affineBootstrap (0 : ℝ) 1 = id from by ext z; simp [affineBootstrap_apply],
    Set.preimage_id]

private lemma signedAffinePushforward_comp (c₁ γ₁ c₂ γ₂ : ℝ) (ν : SignedMeasure ℝ) :
    signedAffinePushforward c₁ γ₁ (signedAffinePushforward c₂ γ₂ ν) =
      signedAffinePushforward (c₁ + γ₁ * c₂) (γ₁ * γ₂) ν := by
  ext A hA
  rw [signedAffinePushforward_apply c₁ γ₁ _ hA,
    signedAffinePushforward_apply c₂ γ₂ ν ((measurable_affineBootstrap c₁ γ₁) hA),
    signedAffinePushforward_apply (c₁ + γ₁ * c₂) (γ₁ * γ₂) ν hA,
    ← Set.preimage_comp, affineBootstrap_comp]

/-- `t`-step iterated affine pushforward operator
`(b_{c_0, γ})_# ∘ (b_{c_1, γ})_# ∘ ⋯ ∘ (b_{c_{t-1}, γ})_#` on signed measures. -/
def signedChainPushforward (c : ℕ → ℝ) (γ : ℝ) : ℕ → SignedMeasure ℝ → SignedMeasure ℝ
  | 0, ν => ν
  | t + 1, ν =>
      signedAffinePushforward (c 0) γ (signedChainPushforward (fun k ↦ c (k + 1)) γ t ν)

lemma signedChainPushforward_zero (c : ℕ → ℝ) (γ : ℝ) (ν : SignedMeasure ℝ) :
    signedChainPushforward c γ 0 ν = ν := by rfl

lemma signedChainPushforward_succ (c : ℕ → ℝ) (γ : ℝ) (t : ℕ) (ν : SignedMeasure ℝ) :
    signedChainPushforward c γ (t + 1) ν =
      signedAffinePushforward (c 0) γ
        (signedChainPushforward (fun k ↦ c (k + 1)) γ t ν) := by rfl

/-- **Repaired composition law (`theorem:DistPolicyGrad`)**:
`(b_{c_0, γ})_# ∘ ⋯ ∘ (b_{c_{t-1}, γ})_# = (b_{∑_{k=0}^{t-1} γ^k c_k, γ^t})_#`. -/
theorem signedChainPushforward_eq (c : ℕ → ℝ) (γ : ℝ) (t : ℕ) (ν : SignedMeasure ℝ) :
    signedChainPushforward c γ t ν =
      signedAffinePushforward (∑ k ∈ Finset.range t, γ ^ k * c k) (γ ^ t) ν := by
  induction t generalizing c with
  | zero => simp [signedChainPushforward_zero, signedAffinePushforward_zero_one]
  | succ t ih =>
      rw [signedChainPushforward_succ, ih (fun k ↦ c (k + 1)), signedAffinePushforward_comp]
      congr 1
      · rw [Finset.sum_range_succ', pow_zero, one_mul, Finset.mul_sum, add_comm (c 0)]
        exact congrArg (· + c 0) (Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring)
      · rw [pow_succ']

@[simp] theorem signedChainPushforward_zero_measure (c : ℕ → ℝ) (γ : ℝ) (t : ℕ) :
    signedChainPushforward c γ t 0 = 0 := by
  rw [signedChainPushforward_eq, signedAffinePushforward_zero]

@[simp] theorem signedChainPushforward_add (c : ℕ → ℝ) (γ : ℝ) (t : ℕ) (μ ν : SignedMeasure ℝ) :
    signedChainPushforward c γ t (μ + ν) =
      signedChainPushforward c γ t μ + signedChainPushforward c γ t ν := by
  simp_rw [signedChainPushforward_eq, signedAffinePushforward_add]

@[simp] theorem signedChainPushforward_smul (c : ℕ → ℝ) (γ : ℝ) (t : ℕ) (w : ℝ)
    (ν : SignedMeasure ℝ) :
    signedChainPushforward c γ t (w • ν) = w • signedChainPushforward c γ t ν := by
  simp_rw [signedChainPushforward_eq, signedAffinePushforward_smul]

theorem signedChainPushforward_sum {ι : Type*} (s : Finset ι) (c : ℕ → ℝ) (γ : ℝ) (t : ℕ)
    (w : ι → ℝ) (μ : ι → SignedMeasure ℝ) :
    signedChainPushforward c γ t (∑ i ∈ s, w i • μ i) =
      ∑ i ∈ s, w i • signedChainPushforward c γ t (μ i) := by
  rw [signedChainPushforward_eq, signedAffinePushforward_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (signedChainPushforward_eq c γ t (μ i)).symm ▸ rfl

/-- Disproof of the reversed composition formula `(b_{c_0, γ})_# (b_{c_1, γ})_# =
(b_{c_1 + γ c_0, γ^2})_#` stated in `root.tex:327, 794, 809–813`. -/
theorem signedChainPushforward_reversed_order_counterexample :
    let c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    let γ : ℝ := 1 / 2
    signedChainPushforward c γ 2 (Measure.dirac 0).toSignedMeasure ≠
      signedAffinePushforward (c 1 + γ * c 0) (γ ^ 2) (Measure.dirac 0).toSignedMeasure := by
  intro c γ h
  have h1 : (signedChainPushforward c γ 2 (Measure.dirac 0).toSignedMeasure) {1 / 2} = 1 := by
    rw [signedChainPushforward_eq, signedAffinePushforward_apply _ _ _ (measurableSet_singleton _),
      Measure.toSignedMeasure_apply_measurable
        ((measurable_affineBootstrap _ _) (measurableSet_singleton _)), measureReal_def,
      Measure.dirac_apply_of_mem (by simp [c, γ, affineBootstrap_apply, Finset.sum_range_succ])]
    norm_num
  have h2 : (signedAffinePushforward (c 1 + γ * c 0) (γ ^ 2)
      (Measure.dirac 0).toSignedMeasure) {1 / 2} = 0 := by
    rw [signedAffinePushforward_apply _ _ _ (measurableSet_singleton _),
      Measure.toSignedMeasure_apply_measurable
        ((measurable_affineBootstrap _ _) (measurableSet_singleton _)), measureReal_def,
      Measure.dirac_apply' _ ((measurable_affineBootstrap _ _) (measurableSet_singleton _)),
      Set.indicator_of_notMem (by simp [c, γ, affineBootstrap_apply])]
    simp
  rw [h] at h1; linarith

section SignedGradIdentities

/-- Sum of policy derivatives `∑ a, dπ s a = 0` because `∑ a, π.prob θ s a = 1`. -/
theorem sum_fderiv_policy_prob_eq_zero {Θ S A : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype A] {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ} {s : S}
    (hdπ : ∀ a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) : ∑ a : A, dπ s a = 0 := by
  have hsum := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦ hdπ a
  rw [show (fun θ ↦ ∑ a : A, π.prob θ s a) = fun _ ↦ (1 : ℝ) from
    funext fun θ ↦ π.sum_prob_eq_one θ s] at hsum
  exact hsum.unique (hasFDerivAt_const (1 : ℝ) θ₀)

private lemma totalVariation_compl_eq_zero_of_null {α : Type*} [MeasurableSpace α]
    {ν : SignedMeasure α} {E : Set α} (hE : MeasurableSet E)
    (hnull : ∀ A : Set α, MeasurableSet A → A ⊆ Eᶜ → ν A = 0) :
    ν.totalVariation Eᶜ = 0 := by
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := ν.toJordanDecomposition_spec
  have hpos0 : ν.toJordanDecomposition.posPart Eᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, hpos,
      SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ hE.compl]
    exact hnull (i ∩ Eᶜ) (hi₁.inter hE.compl) Set.inter_subset_right
  have hneg0 : ν.toJordanDecomposition.negPart Eᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, hneg,
      SignedMeasure.toMeasureOfLEZero_real_apply _ hi₃ hi₁.compl hE.compl, neg_eq_zero]
    exact hnull (iᶜ ∩ Eᶜ) (hi₁.compl.inter hE.compl) Set.inter_subset_right
  rw [SignedMeasure.totalVariation, add_apply, hpos0, hneg0, add_zero]

variable {Θ : Type*} {S A : Type u} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

/-- State policy-gradient signed measure `g(s) = ∑ a, ∇_θ π_{θ₀}(a ∣ s) • η_{θ₀}^{(s, a)}`
in the direction `v : Θ`. -/
def stateSignedGradTerm (M : FiniteMDP S A) (π : ParamPolicy Θ S A)
    (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (s : S) : SignedMeasure ℝ :=
  ∑ a : A, dπ s a v • (actionReturnMeasure M (π.policy θ₀) s a).toSignedMeasure

lemma stateSignedGradTerm_def (M : FiniteMDP S A) (π : ParamPolicy Θ S A)
    (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (s : S) :
    stateSignedGradTerm M π dπ θ₀ v s =
      ∑ a : A, dπ s a v • (actionReturnMeasure M (π.policy θ₀) s a).toSignedMeasure := by rfl

@[simp, grind =] lemma stateSignedGradTerm_apply (M : FiniteMDP S A) (π : ParamPolicy Θ S A)
    (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (s : S) {E : Set ℝ} (hE : MeasurableSet E) :
    stateSignedGradTerm M π dπ θ₀ v s E =
      ∑ a : A, dπ s a v * (actionReturnMeasure M (π.policy θ₀) s a).real E := by
  rw [stateSignedGradTerm_def, signedMeasure_finset_sum_apply']
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hE]

/-- `stateSignedGradTerm` has total signed mass `0` (`g(s)(ℝ) = 0`). -/
theorem stateSignedGradTerm_univ (M : FiniteMDP S A) {π : ParamPolicy Θ S A}
    {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ} (v : Θ) {s : S}
    (hdπ : ∀ a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) :
    stateSignedGradTerm M π dπ θ₀ v s Set.univ = 0 := by
  rw [stateSignedGradTerm_apply M π dπ θ₀ v s MeasurableSet.univ]
  simp_rw [show ∀ a : A, (actionReturnMeasure M (π.policy θ₀) s a).real Set.univ = 1 from
    fun _ ↦ probReal_univ, mul_one]
  simpa only [FunLike.coe_sum, Finset.sum_apply, zero_apply] using
    congrArg (fun L : Θ →L[ℝ] ℝ ↦ L v) (sum_fderiv_policy_prob_eq_zero hdπ)

/-- `stateSignedGradTerm` has total variation zero outside `[M.zMin, M.zMax]`. -/
theorem stateSignedGradTerm_totalVariation_compl_Icc_eq_zero (M : FiniteMDP S A)
    (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (s : S) :
    (stateSignedGradTerm M π dπ θ₀ v s).totalVariation (Set.Icc M.zMin M.zMax)ᶜ = 0 := by
  refine totalVariation_compl_eq_zero_of_null measurableSet_Icc fun E hE hsub ↦ ?_
  rw [stateSignedGradTerm_apply M π dπ θ₀ v s hE]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  simp [Measure.real,
    measure_mono_null hsub (ae_iff.mp (actionReturnMeasure_ae_mem_Icc M (π.policy θ₀) s a))]

/-- If `HasMeasureGrad (fun θ ↦ stateReturnMeasure M (π.policy θ) s) (dη s) θ₀`, then
`dη s v` has total mass `0` and zero total variation outside `[M.zMin, M.zMax]`. -/
theorem hasMeasureGrad_stateReturnMeasure_mass_zero_and_support (M : FiniteMDP S A)
    {π : ParamPolicy Θ S A} {dη : S → Θ → SignedMeasure ℝ} {θ₀ : Θ} {s : S}
    (hgrad : HasMeasureGrad (fun θ ↦ stateReturnMeasure M (π.policy θ) s) (dη s) θ₀)
    (v : Θ) :
    dη s v ∅ = 0 ∧ dη s v Set.univ = 0 ∧
      (dη s v).totalVariation (Set.Icc M.zMin M.zMax)ᶜ = 0 := by
  refine ⟨by simp, ?_, ?_⟩
  · obtain ⟨L, hL_eq, hL_deriv⟩ := (hasMeasureGrad_iff.mp hgrad) Set.univ MeasurableSet.univ
    rw [show (fun θ ↦ (stateReturnMeasure M (π.policy θ) s).real Set.univ) = fun _ ↦ 1 from
      funext fun _ ↦ probReal_univ] at hL_deriv
    simpa [hL_deriv.unique (hasFDerivAt_const (1 : ℝ) θ₀)] using (hL_eq v).symm
  · refine totalVariation_compl_eq_zero_of_null measurableSet_Icc fun E hE hsub ↦ ?_
    obtain ⟨L, hL_eq, hL_deriv⟩ := (hasMeasureGrad_iff.mp hgrad) E hE
    have hfun : (fun θ ↦ (stateReturnMeasure M (π.policy θ) s).real E) = fun _ ↦ 0 :=
      funext fun θ ↦ by
        simp [Measure.real, measure_mono_null hsub
          (ae_iff.mp (stateReturnMeasure_ae_mem_Icc M (π.policy θ) s))]
    rw [hfun] at hL_deriv
    simpa [hL_deriv.unique (hasFDerivAt_const (0 : ℝ) θ₀)] using (hL_eq v).symm

/-- **One-step Bellman signed-measure gradient relation (`root.tex:800–804`)**:
`dη s₀ v = g(s₀) + ∑ a, π_{θ₀}(a ∣ s₀) ∑ s₁, P(s₁ ∣ s₀, a) (b_{C(s₀, a), γ})_# dη s₁ v`. -/
theorem bellman_signedMeasure_grad (M : FiniteMDP S A) {π : ParamPolicy Θ S A}
    {dπ : S → A → Θ →L[ℝ] ℝ} {dη : S → Θ → SignedMeasure ℝ} {θ₀ : Θ} {s₀ : S}
    (hdπ : ∀ a, HasFDerivAt (fun θ ↦ π.prob θ s₀ a) (dπ s₀ a) θ₀)
    (hdη : ∀ s, HasMeasureGrad (fun θ ↦ stateReturnMeasure M (π.policy θ) s) (dη s) θ₀)
    (v : Θ) :
    dη s₀ v = stateSignedGradTerm M π dπ θ₀ v s₀ +
      ∑ a : A, π.prob θ₀ s₀ a • ∑ s₁ : S, (M.trans s₀ a s₁).toReal •
        signedAffinePushforward (M.cost s₀ a) M.gamma (dη s₁ v) := by
  have hact : ∀ a : A, HasMeasureGrad (fun θ ↦ actionReturnMeasure M (π.policy θ) s₀ a)
      (fun w ↦ ∑ s₁ : S, (M.trans s₀ a s₁).toReal •
        signedAffinePushforward (M.cost s₀ a) M.gamma (dη s₁ w)) θ₀ := fun a ↦ by
    rw [show (fun θ ↦ actionReturnMeasure M (π.policy θ) s₀ a) = fun θ ↦
        ∑ s₁ : S, ENNReal.ofReal (M.trans s₀ a s₁).toReal •
          affinePushforward (M.cost s₀ a) M.gamma (stateReturnMeasure M (π.policy θ) s₁) from
      funext fun θ ↦ actionReturnMeasure_bellman_eq_sum_ofReal M (π.policy θ) s₀ a]
    simpa using hasMeasureGrad_finset_sum_smul Finset.univ
      (w := fun _ s₁ ↦ (M.trans s₀ a s₁).toReal) (dw := fun _ ↦ (0 : Θ →L[ℝ] ℝ))
      (η := fun s₁ θ ↦ affinePushforward (M.cost s₀ a) M.gamma
        (stateReturnMeasure M (π.policy θ) s₁))
      (dη := fun s₁ w ↦ signedAffinePushforward (M.cost s₀ a) M.gamma (dη s₁ w))
      (θ₀ := θ₀) (fun _ _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ hasFDerivAt_const _ θ₀)
      (fun s₁ _ ↦ hasMeasureGrad_affinePushforward (hdη s₁))
  have heq_s : (fun θ ↦ stateReturnMeasure M (π.policy θ) s₀) = fun θ ↦
      ∑ a : A, ENNReal.ofReal (π.prob θ s₀ a) • actionReturnMeasure M (π.policy θ) s₀ a :=
    funext fun θ ↦ by
      rw [stateReturnMeasure_eq_sum_ofReal_actionReturnMeasure]; simp_rw [ParamPolicy.prob_apply]
  have hst := hasMeasureGrad_finset_sum_smul Finset.univ
    (w := fun θ a ↦ π.prob θ s₀ a) (dw := fun a ↦ dπ s₀ a)
    (η := fun a θ ↦ actionReturnMeasure M (π.policy θ) s₀ a)
    (dη := fun a w ↦ ∑ s₁ : S, (M.trans s₀ a s₁).toReal •
      signedAffinePushforward (M.cost s₀ a) M.gamma (dη s₁ w))
    (θ₀ := θ₀) (fun θ a _ ↦ π.prob_nonneg θ s₀ a) (fun a _ ↦ hdπ a) (fun a _ ↦ hact a)
  rw [← heq_s] at hst; ext E hE
  obtain ⟨L₁, hL₁_eq, hL₁_deriv⟩ := (hasMeasureGrad_iff.mp (hdη s₀)) E hE
  obtain ⟨L₂, hL₂_eq, hL₂_deriv⟩ := (hasMeasureGrad_iff.mp hst) E hE
  have hv := congrArg (fun L : Θ →L[ℝ] ℝ ↦ L v) (hL₁_deriv.unique hL₂_deriv)
  rw [hL₁_eq v, hL₂_eq v] at hv
  rw [hv, Finset.sum_add_distrib, add_apply, add_apply, stateSignedGradTerm_def]

/-- Pointwise evaluation of the one-step Bellman signed-measure identity on any measurable set
`E : Set ℝ`. -/
theorem bellman_signedMeasure_grad_apply (M : FiniteMDP S A) {π : ParamPolicy Θ S A}
    {dπ : S → A → Θ →L[ℝ] ℝ} {dη : S → Θ → SignedMeasure ℝ} {θ₀ : Θ} {s₀ : S}
    (hdπ : ∀ a, HasFDerivAt (fun θ ↦ π.prob θ s₀ a) (dπ s₀ a) θ₀)
    (hdη : ∀ s, HasMeasureGrad (fun θ ↦ stateReturnMeasure M (π.policy θ) s) (dη s) θ₀)
    (v : Θ) {E : Set ℝ} (_hE : MeasurableSet E) :
    dη s₀ v E = stateSignedGradTerm M π dπ θ₀ v s₀ E +
      ∑ a : A, π.prob θ₀ s₀ a * ∑ s₁ : S, (M.trans s₀ a s₁).toReal *
        signedAffinePushforward (M.cost s₀ a) M.gamma (dη s₁ v) E := by
  have h := congrArg (fun ν : SignedMeasure ℝ ↦ ν E) (bellman_signedMeasure_grad M hdπ hdη v)
  rw [add_apply, signedMeasure_finset_sum_apply'] at h
  refine h.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun a _ ↦ ?_))
  rw [smul_apply, smul_eq_mul, signedMeasure_finset_sum_apply']
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun s₁ _ ↦ by rw [smul_apply, smul_eq_mul])

end SignedGradIdentities

section HistoryStageCosts

variable {S A : Type u}

/-- Stage cost sequence `k ↦ c(s_k, a_k)` (zero for `k ≥ t`) extracted from a finite `t`-step
history `h : MDP.History S A t`. -/
def historyStageCost (c : S → A → ℝ) : ∀ {t : ℕ}, MDP.History S A t → ℕ → ℝ
  | 0, _ => fun _ ↦ 0
  | t + 1, (h, a, _) => fun k ↦ if k < t then historyStageCost c h k
      else if k = t then c (MDP.History.lastState (t := t) h) a else 0

@[simp] lemma historyStageCost_zero (c : S → A → ℝ) (h : MDP.History S A 0) (k : ℕ) :
    historyStageCost c (t := 0) h k = 0 := by rfl

lemma historyStageCost_succ (c : S → A → ℝ) {t : ℕ} (h : MDP.History S A t) (a : A)
    (s' : S) (k : ℕ) : historyStageCost c (t := t + 1) (h, a, s') k =
      if k < t then historyStageCost c h k else if k = t then c h.lastState a else 0 := by rfl

private def prependHist {S' A' : Type u} (s : S') (a : A') :
    ∀ {t : ℕ}, MDP.History S' A' t → MDP.History S' A' (t + 1)
  | 0, s' => (s, a, s')
  | _ + 1, (h, a', s'') => (prependHist s a h, a', s'')

private lemma lastState_prependHist {S' A' : Type u} (s : S') (a : A') :
    ∀ {t : ℕ} (h : MDP.History S' A' t), (prependHist s a h).lastState = h.lastState
  | 0, _ | _ + 1, (_, _, _) => rfl

private lemma historyStageCost_prependHist_zero (c : S → A → ℝ) (s : S) (a : A) :
    ∀ {t : ℕ} (h : MDP.History S A t), historyStageCost c (prependHist s a h) 0 = c s a
  | 0, s' => (historyStageCost_succ c (t := 0) s a s' 0).trans (by simp)
  | t + 1, (h, a', s'') => (historyStageCost_succ c (t := t + 1)
      (prependHist s a (h : MDP.History S A t)) a' s'' 0).trans
      (by simp [historyStageCost_prependHist_zero c s a (h : MDP.History S A t)])

private lemma historyStageCost_prependHist_succ (c : S → A → ℝ) (s : S) (a : A) :
    ∀ {t : ℕ} (h : MDP.History S A t) (k : ℕ),
      historyStageCost c (prependHist s a h) (k + 1) = historyStageCost c h k
  | 0, s', k =>
      (historyStageCost_succ c (t := 0) s a s' (k + 1)).trans (by simp [historyStageCost_zero])
  | t + 1, (h, a', s''), k => by
      let h₀ : MDP.History S A t := h
      refine (historyStageCost_succ c (t := t + 1) (prependHist s a h₀) a' s'' (k + 1)).trans
        (Eq.trans ?_ (historyStageCost_succ c h₀ a' s'' k).symm)
      rcases lt_trichotomy k t with hlt | rfl | hgt
      · simp [hlt, Nat.succ_lt_succ hlt, historyStageCost_prependHist_succ c s a h₀ k]
      · simp [lastState_prependHist]
      · have : ¬ k + 1 < t + 1 ∧ ¬ k < t ∧ k ≠ t := by omega
        simp [this.1, this.2.1, this.2.2]

private lemma historyStageCost_trajToHistory (c : S → A → ℝ) :
    ∀ {t : ℕ} (ω : ℕ → S × A) {k : ℕ}, k < t →
      historyStageCost c (MDP.trajToHistory t ω) k = c (ω k).1 (ω k).2
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | t + 1, ω, k, hk => by
      rw [MDP.trajToHistory_succ]
      refine (historyStageCost_succ c (MDP.trajToHistory t ω) (ω t).2 (ω (t + 1)).1 k).trans ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · simp [hlt, historyStageCost_trajToHistory c ω hlt]
      · have hlast : (MDP.trajToHistory k ω).lastState = (ω k).1 := by cases k <;> rfl
        simp [hlast]

private lemma prefixPMF_stationary_succ' (P : S → A → PMF S) (π : S → PMF A) (s : S) :
    ∀ T : ℕ, MDP.prefixPMF P (MDP.StationaryPolicy.toHistoryPolicy π) s (T + 1) =
      (π s).bind fun a ↦ (P s a).bind fun s' ↦
        (MDP.prefixPMF P (MDP.StationaryPolicy.toHistoryPolicy π) s' T).map (prependHist s a)
  | 0 => by
      let H := MDP.History S A; let πH := MDP.StationaryPolicy.toHistoryPolicy π
      refine (@PMF.pure_bind (H 0) (H 1) s fun h ↦ (πH 0 h).bind fun a ↦
        @PMF.map S (H 1) (fun s' ↦ (h, a, s')) (P h.lastState a)).trans
        (congrArg (PMF.bind (π s)) (funext fun a ↦
          ((@PMF.bind_pure_comp S (H 1) (fun s' ↦ ((s, a, s') : H 1)) (P s a)).symm.trans
            (congrArg (PMF.bind (P s a)) (funext fun s' ↦
              ((@PMF.bind_pure_comp (H 0) (H 1) (prependHist s a) (PMF.pure s')).trans
                (@PMF.pure_bind (H 0) (H 1) s' _)).symm)))))
  | T + 1 => by
      let H := MDP.History S A; let πH := MDP.StationaryPolicy.toHistoryPolicy π
      let step : ∀ t : ℕ, H t → PMF (H (t + 1)) := fun t h ↦ (πH t h).bind fun a' ↦
        @PMF.map S (H (t + 1)) (fun s'' ↦ ((h, a', s'') : H (t + 1))) (P h.lastState a')
      change (MDP.prefixPMF P πH s (T + 1)).bind (step (T + 1)) = (π s).bind fun a ↦
        (P s a).bind fun s' ↦ @PMF.map (H (T + 1)) (H (T + 2)) (prependHist s a)
          ((MDP.prefixPMF P πH s' T).bind (step T))
      rw [prefixPMF_stationary_succ' P π s T, @PMF.bind_bind A (H (T + 1)) (H (T + 2))]
      refine congrArg (PMF.bind (π s)) (funext fun a ↦ ?_)
      rw [@PMF.bind_bind S (H (T + 1)) (H (T + 2))]
      refine congrArg (PMF.bind (P s a)) (funext fun s' ↦ ?_)
      rw [@PMF.bind_map (H T) (H (T + 1)) (H (T + 2)),
        @PMF.map_bind (H T) (H (T + 1)) (H (T + 2))]
      refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
      change step (T + 1) (prependHist s a h) =
        @PMF.map (H (T + 1)) (H (T + 2)) (prependHist s a) (step T h)
      dsimp only [step, πH]
      rw [MDP.StationaryPolicy.toHistoryPolicy_apply, MDP.StationaryPolicy.toHistoryPolicy_apply,
        lastState_prependHist, @PMF.map_bind A (H (T + 1)) (H (T + 2))]
      exact congrArg (PMF.bind _) (funext fun a' ↦
        (@PMF.map_comp S (H (T + 1)) (H (T + 2)) (fun s'' ↦ ((h, a', s'') : H (T + 1)))
          (P h.lastState a') (prependHist s a)).symm)

end HistoryStageCosts

section FiniteTrajectoryOperators

variable {S A : Type u} [Fintype S] [Fintype A]

/-- Recursive `t`-step expected distributional operator acting on signed-measure families
`ν : S → SignedMeasure ℝ`. -/
def expectedSubTrajOp (M : FiniteMDP S A) (π : S → PMF A) (ν : S → SignedMeasure ℝ) :
    ℕ → S → SignedMeasure ℝ
  | 0 => ν
  | t + 1 => fun s ↦ ∑ a : A, (π s a).toReal • ∑ s' : S, (M.trans s a s').toReal •
      signedAffinePushforward (M.cost s a) M.gamma (expectedSubTrajOp M π ν t s')

@[simp] lemma expectedSubTrajOp_zero (M : FiniteMDP S A) (π : S → PMF A)
    (ν : S → SignedMeasure ℝ) (s : S) : expectedSubTrajOp M π ν 0 s = ν s := by rfl

@[simp] lemma expectedSubTrajOp_succ (M : FiniteMDP S A) (π : S → PMF A)
    (ν : S → SignedMeasure ℝ) (t : ℕ) (s : S) : expectedSubTrajOp M π ν (t + 1) s =
      ∑ a : A, (π s a).toReal • ∑ s' : S, (M.trans s a s').toReal •
        signedAffinePushforward (M.cost s a) M.gamma (expectedSubTrajOp M π ν t s') := by rfl

private lemma expectedSubTrajOp_add (M : FiniteMDP S A) (π : S → PMF A)
    (ν₁ ν₂ : S → SignedMeasure ℝ) (t : ℕ) (s : S) :
    expectedSubTrajOp M π (fun x ↦ ν₁ x + ν₂ x) t s =
      expectedSubTrajOp M π ν₁ t s + expectedSubTrajOp M π ν₂ t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [expectedSubTrajOp_succ, ih, signedAffinePushforward_add, smul_add,
      Finset.sum_add_distrib]

private lemma expectedSubTrajOp_shift (M : FiniteMDP S A) (π : S → PMF A)
    (ν : S → SignedMeasure ℝ) (t : ℕ) (s : S) :
    expectedSubTrajOp M π (expectedSubTrajOp M π ν 1) t s =
      expectedSubTrajOp M π ν (t + 1) s := by
  induction t generalizing s with
  | zero => rfl | succ t ih => simp only [expectedSubTrajOp_succ, ih]

/-- `MDP.prefixPMF`-weighted expectation of the `t`-step chain pushforward
`𝔼_{h ~ prefixPMF s₀ t}[ B^{h}(ν(h.lastState)) ]`. -/
def prefixExpectationSigned (M : FiniteMDP S A) (π : S → PMF A)
    (ν : S → SignedMeasure ℝ) (t : ℕ) (s₀ : S) : SignedMeasure ℝ :=
  ∑ h : MDP.History S A t,
    (MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π) s₀ t h).toReal •
      signedChainPushforward (historyStageCost M.cost h) M.gamma t (ν h.lastState)

lemma prefixExpectationSigned_def (M : FiniteMDP S A) (π : S → PMF A)
    (ν : S → SignedMeasure ℝ) (t : ℕ) (s₀ : S) :
    prefixExpectationSigned M π ν t s₀ = ∑ h : MDP.History S A t,
      (MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π) s₀ t h).toReal •
        signedChainPushforward (historyStageCost M.cost h) M.gamma t (ν h.lastState) := by rfl

private lemma sum_toReal_bind_smul {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] [Module ℝ M] (p : PMF α) (q : α → PMF β) (F : β → M) :
    ∑ b : β, ((p.bind q) b).toReal • F b =
      ∑ a : α, (p a).toReal • ∑ b : β, (q a b).toReal • F b := by
  have hcoord : ∀ b : β, ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal :=
    fun b ↦ by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦
        ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
      exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hcoord, Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ ↦ mul_smul _ _ _

private lemma sum_toReal_map_smul {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] [Module ℝ M] (p : PMF α) (g : α → β) (F : β → M) :
    ∑ b : β, ((p.map g) b).toReal • F b = ∑ a : α, (p a).toReal • F (g a) := by
  classical
  rw [← PMF.bind_pure_comp, sum_toReal_bind_smul]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg ((p a).toReal • ·)
    (by simp [PMF.pure_apply, Function.comp_apply, apply_ite ENNReal.toReal])

/-- Equivalence between recursive `expectedSubTrajOp` and `MDP.prefixPMF`-weighted
expectation `prefixExpectationSigned`. -/
theorem expectedSubTrajOp_eq_prefixExpectationSigned (M : FiniteMDP S A) (π : S → PMF A)
    (ν : S → SignedMeasure ℝ) (t : ℕ) (s₀ : S) :
    expectedSubTrajOp M π ν t s₀ = prefixExpectationSigned M π ν t s₀ := by
  induction t generalizing s₀ with
  | zero =>
      classical
      rw [expectedSubTrajOp_zero, prefixExpectationSigned_def]
      let s₀' : MDP.History S A 0 := s₀
      have hp : ∀ h : MDP.History S A 0,
          MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π) s₀ 0 h =
            if h = s₀' then 1 else 0 := fun h ↦
        (congrArg (fun p : PMF S ↦ p (h : S))
          (MDP.prefixPMF_zero M.trans (MDP.StationaryPolicy.toHistoryPolicy π) s₀)).trans
          (PMF.pure_apply s₀ (h : S))
      refine Eq.symm ((Finset.sum_eq_single s₀' (fun h _ hh ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_)
      · rw [hp h, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hh), ENNReal.toReal_zero, zero_smul]
      · rw [hp s₀', ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), ENNReal.toReal_one, one_smul,
          signedChainPushforward_zero]; rfl
  | succ t ih =>
      rw [expectedSubTrajOp_succ, prefixExpectationSigned_def,
        prefixPMF_stationary_succ' M.trans π s₀ t, sum_toReal_bind_smul]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg ((π s₀ a).toReal • ·) ?_
      rw [sum_toReal_bind_smul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ congrArg ((M.trans s₀ a s₁).toReal • ·) ?_
      rw [sum_toReal_map_smul, ih s₁, prefixExpectationSigned_def, signedAffinePushforward_sum]
      refine Finset.sum_congr rfl fun h _ ↦ congrArg
        ((MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π) s₁ t h).toReal • ·) ?_
      rw [lastState_prependHist, signedChainPushforward_succ,
        historyStageCost_prependHist_zero M.cost s₀ a h,
        show (fun k ↦ historyStageCost M.cost (prependHist s₀ a h) (k + 1)) =
          historyStageCost M.cost h from funext (historyStageCost_prependHist_succ M.cost s₀ a h)]

/-- Zero-cost absorbing state condition: `C(sAbs, a) = 0` and `P(· ∣ sAbs, a) = δ_{sAbs}` for
all `a : A`. -/
def IsZeroCostAbsorbingState (M : FiniteMDP S A) (sAbs : S) : Prop :=
  (∀ a : A, M.cost sAbs a = 0) ∧ (∀ a : A, M.trans sAbs a = PMF.pure sAbs)

@[simp, grind =] lemma isZeroCostAbsorbingState_iff (M : FiniteMDP S A) (sAbs : S) :
    IsZeroCostAbsorbingState M sAbs ↔
      (∀ a : A, M.cost sAbs a = 0) ∧ (∀ a : A, M.trans sAbs a = PMF.pure sAbs) := Iff.rfl

end FiniteTrajectoryOperators

section SignedMeasureIntegrals

private lemma integrable_continuous_of_variation_compl_Icc {ν : SignedMeasure ℝ} {a b : ℝ}
    (hsupp : ν.totalVariation (Set.Icc a b)ᶜ = 0) {g : ℝ → ℝ} (hg : Continuous g) :
    ν.Integrable g := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  rcases lt_or_ge b a with hba | _hab
  · have h0 : ν.totalVariation = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (show (Set.Icc a b)ᶜ = Set.univ from by simp [Set.Icc_eq_empty_of_lt hba]) ▸ hsupp
    rw [h0]; exact integrable_zero_measure
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hg.continuousOn
    refine Integrable.of_bound hg.aestronglyMeasurable C ?_
    filter_upwards [ae_iff.mpr hsupp] with z hz using hC z hz

/-- Lipschitz-duality bound for a mass-0 signed measure pushed forward by `b_{c, r}`:
`|∫ φ d((b_{c, r})_# ν)| ≤ K * |r| * (b - a) * ν.totalVariation.real Set.univ`. -/
theorem abs_integral_signedAffinePushforward_le {ν : SignedMeasure ℝ} {a b c r : ℝ}
    {K : ℝ≥0} {φ : ℝ → ℝ} (hab : a ≤ b) (hmass : ν Set.univ = 0)
    (hsupp : ν.totalVariation (Set.Icc a b)ᶜ = 0) (hφ : LipschitzWith K φ) :
    |∫ᵛ y, φ y ∂<•(signedAffinePushforward c r ν)| ≤
      (K : ℝ) * |r| * (b - a) * ν.totalVariation.real Set.univ := by
  have : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  have hint_comp := integrable_continuous_of_variation_compl_Icc hsupp
    (hφ.continuous.comp (continuous_affineBootstrap c r))
  have hpush_eq : signedAffinePushforward c r ν = ν.map (affineBootstrap c r) := by
    ext E hE; exact (signedAffinePushforward_apply c r ν hE).trans
      (VectorMeasure.map_apply ν (measurable_affineBootstrap c r) hE).symm
  have hmap : ∫ᵛ y, φ y ∂<•(signedAffinePushforward c r ν) =
      ∫ᵛ z, φ (affineBootstrap c r z) ∂<•ν :=
    hpush_eq ▸ VectorMeasure.integral_map (measurable_affineBootstrap c r)
      hφ.continuous.aestronglyMeasurable hint_comp
  have hsub : ∫ᵛ z, φ (affineBootstrap c r z) ∂<•ν =
      ∫ᵛ z, (φ (affineBootstrap c r z) - φ (affineBootstrap c r a)) ∂<•ν := by
    have h := VectorMeasure.integral_sub (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip)
      hint_comp (integrable_const (φ (affineBootstrap c r a)))
    rw [VectorMeasure.integral_const, hmass, map_zero, sub_zero] at h; exact h.symm
  have hbound : ∀ᵐ z ∂ν.variation,
      ‖φ (affineBootstrap c r z) - φ (affineBootstrap c r a)‖ ≤ (K : ℝ) * |r| * (b - a) := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    filter_upwards [ae_iff.mpr hsupp] with z hz
    rw [Real.norm_eq_abs]
    calc |φ (affineBootstrap c r z) - φ (affineBootstrap c r a)|
        ≤ (K : ℝ) * |affineBootstrap c r z - affineBootstrap c r a| := by
          simpa only [Real.dist_eq] using hφ.dist_le_mul _ _
      _ = (K : ℝ) * |r| * |z - a| := by
          rw [affineBootstrap_apply, affineBootstrap_apply, add_sub_add_left_eq_sub,
            ← mul_sub, abs_mul, mul_assoc]
      _ ≤ (K : ℝ) * |r| * (b - a) := by
          gcongr; rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; exact sub_le_sub_right hz.2 a
  have hle := VectorMeasure.norm_integral_le_of_norm_le_const
    (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip) hbound
  have hop : ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp [mul_comm]
  rw [← hsub, ← hmap, Real.norm_eq_abs] at hle
  have hc_nn : 0 ≤ (K : ℝ) * |r| * (b - a) :=
    mul_nonneg (mul_nonneg K.coe_nonneg (abs_nonneg r)) (sub_nonneg.mpr hab)
  refine hle.trans (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hop hc_nn) measureReal_nonneg) ?_)
  rw [mul_one, ← SignedMeasure.totalVariation_eq_variation]

/-- Jordan-decomposition identity `∫ᵛ z, φ z ∂<•ν = ∫ z, φ z ∂ν⁺ - ∫ z, φ z ∂ν⁻`. -/
theorem signedIntegral_eq_jordan_sub (ν : SignedMeasure ℝ) {φ : ℝ → ℝ}
    (hφ : ν.Integrable φ) :
    ∫ᵛ z, φ z ∂<•ν =
      ∫ z, φ z ∂ν.toJordanDecomposition.posPart -
        ∫ z, φ z ∂ν.toJordanDecomposition.negPart := by
  have hpos_int : ν.toJordanDecomposition.posPart.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hφ.mono_measure (SignedMeasure.totalVariation_eq_variation ν ▸
      by rw [SignedMeasure.totalVariation]; exact Measure.le_add_right le_rfl)
  have hneg_int : ν.toJordanDecomposition.negPart.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hφ.mono_measure (SignedMeasure.totalVariation_eq_variation ν ▸
      by rw [SignedMeasure.totalVariation]; exact Measure.le_add_left le_rfl)
  conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  rw [VectorMeasure.integral_sub_vectorMeasure hpos_int hneg_int,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

end SignedMeasureIntegrals

section TrajectoryGradientTheorems

variable {S A : Type u} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

/-- Trajectory-measure integral representation of `prefixExpectationSigned` on any measurable
set `E : Set ℝ`. -/
theorem prefixExpectationSigned_apply_eq_integral_trajMeasure (M : FiniteMDP S A)
    (π : S → PMF A) (ν : S → SignedMeasure ℝ) (t : ℕ) (s₀ : S) {E : Set ℝ}
    (_hE : MeasurableSet E) :
    prefixExpectationSigned M π ν t s₀ E =
      ∫ ω, signedAffinePushforward
          (∑ k ∈ Finset.range t, M.gamma ^ k * M.cost (ω k).1 (ω k).2)
          (M.gamma ^ t) (ν (ω t).1) E
        ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π) s₀) := by
  let f : MDP.History S A t → ℝ := fun h ↦
    signedChainPushforward (historyStageCost M.cost h) M.gamma t (ν h.lastState) E
  have hcomp : (fun ω : ℕ → S × A ↦ signedAffinePushforward
      (∑ k ∈ Finset.range t, M.gamma ^ k * M.cost (ω k).1 (ω k).2) (M.gamma ^ t) (ν (ω t).1) E) =
      fun ω ↦ f (MDP.trajToHistory t ω) := by
    ext ω; simp only [f, signedChainPushforward_eq]
    rw [show (MDP.trajToHistory t ω).lastState = (ω t).1 from by cases t <;> rfl]
    refine congrArg (fun c ↦ signedAffinePushforward c (M.gamma ^ t) (ν (ω t).1) E) ?_
    exact Finset.sum_congr rfl fun k hk ↦ congrArg (M.gamma ^ k * ·)
      (historyStageCost_trajToHistory M.cost ω (Finset.mem_range.mp hk)).symm
  rw [hcomp, ← integral_map (MDP.measurable_trajToHistory t).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, MDP.map_trajMeasure_eq_prefixPMF,
    integral_fintype Integrable.of_finite, prefixExpectationSigned_def,
    signedMeasure_finset_sum_apply']
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [f]; ring

/-- **Exact finite-horizon unrolling (`theorem:DistPolicyGrad`, Steps `(i)–(v)` of
`root.tex:800–806`)**: for every `H : ℕ`,
`dη s₀ v = (∑ t < H, 𝔼_{prefixPMF t}[B^τ g(s_t)]) + 𝔼_{prefixPMF H}[B^τ dη(s_H, v)]`. -/
theorem distPolicyGrad_finite_unroll {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (M : FiniteMDP S A) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ}
    {dη : S → Θ → SignedMeasure ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
    (hdη : ∀ s, HasMeasureGrad (fun θ ↦ stateReturnMeasure M (π.policy θ) s) (dη s) θ₀)
    (v : Θ) (s₀ : S) (H : ℕ) :
    dη s₀ v =
      (∑ t ∈ Finset.range H, prefixExpectationSigned M (π.policy θ₀)
          (fun s ↦ stateSignedGradTerm M π dπ θ₀ v s) t s₀) +
        prefixExpectationSigned M (π.policy θ₀) (fun s ↦ dη s v) H s₀ := by
  let g : S → SignedMeasure ℝ := fun s ↦ stateSignedGradTerm M π dπ θ₀ v s
  let π₀ := π.policy θ₀
  have h1step : ∀ s, dη s v = g s + expectedSubTrajOp M π₀ (fun s' ↦ dη s' v) 1 s := fun s ↦ by
    simpa [g, π₀, expectedSubTrajOp_succ, expectedSubTrajOp_zero] using
      bellman_signedMeasure_grad M (hdπ s) hdη v
  have hunroll : ∀ N : ℕ, dη s₀ v = (∑ t ∈ Finset.range N, expectedSubTrajOp M π₀ g t s₀) +
      expectedSubTrajOp M π₀ (fun s' ↦ dη s' v) N s₀ := fun N ↦ by
    induction N with
    | zero => simp [expectedSubTrajOp_zero]
    | succ N ih =>
        have hexp : expectedSubTrajOp M π₀ (fun s ↦ dη s v) N s₀ = expectedSubTrajOp M π₀ g N s₀ +
            expectedSubTrajOp M π₀ (fun s ↦ dη s v) (N + 1) s₀ := by
          conv_lhs => rw [show (fun s ↦ dη s v) =
            fun s ↦ g s + expectedSubTrajOp M π₀ (fun s' ↦ dη s' v) 1 s from funext h1step]
          rw [expectedSubTrajOp_add, expectedSubTrajOp_shift]
        rw [ih, hexp, Finset.sum_range_succ, add_assoc]
  rw [hunroll H]; simp_rw [expectedSubTrajOp_eq_prefixExpectationSigned]; rfl

/-- Pointwise trajectory-measure integral form of the finite-horizon unrolling. -/
theorem distPolicyGrad_finite_unroll_apply_trajMeasure {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (M : FiniteMDP S A) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ}
    {dη : S → Θ → SignedMeasure ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
    (hdη : ∀ s, HasMeasureGrad (fun θ ↦ stateReturnMeasure M (π.policy θ) s) (dη s) θ₀)
    (v : Θ) (s₀ : S) (H : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    dη s₀ v E =
      (∑ t ∈ Finset.range H, ∫ ω, signedAffinePushforward
          (∑ k ∈ Finset.range t, M.gamma ^ k * M.cost (ω k).1 (ω k).2)
          (M.gamma ^ t) (stateSignedGradTerm M π dπ θ₀ v (ω t).1) E
        ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀)) +
        ∫ ω, signedAffinePushforward
          (∑ k ∈ Finset.range H, M.gamma ^ k * M.cost (ω k).1 (ω k).2)
          (M.gamma ^ H) (dη (ω H).1 v) E
        ∂(MDP.trajMeasure M.trans
          (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) := by
  have h := congrArg (fun ν : SignedMeasure ℝ ↦ ν E) (distPolicyGrad_finite_unroll M hdπ hdη v s₀ H)
  rw [add_apply, signedMeasure_finset_sum_apply',
    prefixExpectationSigned_apply_eq_integral_trajMeasure M (π.policy θ₀) _ H s₀ hE] at h
  exact h.trans (congrArg (· + _) (Finset.sum_congr rfl fun t _ ↦
    prefixExpectationSigned_apply_eq_integral_trajMeasure M (π.policy θ₀) _ t s₀ hE))

/-- At a zero-cost absorbing state, `stateReturnMeasure M π₀ sAbs = Measure.dirac 0`. -/
theorem stateReturnMeasure_of_absorbing (M : FiniteMDP S A) (π₀ : S → PMF A) {sAbs : S}
    (habs : IsZeroCostAbsorbingState M sAbs) :
    stateReturnMeasure M π₀ sAbs = Measure.dirac 0 := by
  have hfix : stateReturnMeasure M π₀ sAbs =
      (stateReturnMeasure M π₀ sAbs).map (fun z : ℝ ↦ (0 : ℝ) + M.gamma * z) := by
    have hact : ∀ a : A, actionReturnMeasure M π₀ sAbs a =
        affinePushforward 0 M.gamma (stateReturnMeasure M π₀ sAbs) := fun a ↦ by
      rw [actionReturnMeasure_bellman_eq_state, habs.2 a]; classical
      simp [PMF.pure_apply, habs.1 a]
    conv_lhs => rw [stateReturnMeasure_eq_sum_actionReturnMeasure]
    simp_rw [hact, ← Finset.sum_smul]
    rw [show ∑ a : A, π₀ sAbs a = 1 from (tsum_fintype _).symm.trans (π₀ sAbs).tsum_coe,
      one_smul, affinePushforward_def, show affineBootstrap (0 : ℝ) M.gamma =
        fun z : ℝ ↦ (0 : ℝ) + M.gamma * z from funext (affineBootstrap_apply 0 M.gamma)]
  have hd_le : TauCeti.wassersteinEDist 1 (stateReturnMeasure M π₀ sAbs) (Measure.dirac 0) ≤
      ENNReal.ofReal M.gamma *
        TauCeti.wassersteinEDist 1 (stateReturnMeasure M π₀ sAbs) (Measure.dirac 0) := by
    have hdirac : (Measure.dirac (0 : ℝ)).map (fun z : ℝ ↦ (0 : ℝ) + M.gamma * z) =
        Measure.dirac 0 := by rw [Measure.map_dirac' (by fun_prop)]; simp
    conv_lhs => rw [hfix, ← hdirac]
    exact wassersteinEDist_map_affine_le (stateReturnMeasure M π₀ sAbs) (Measure.dirac 0) 0
      M.gamma_nonneg
  have hfin : TauCeti.wassersteinEDist 1 (stateReturnMeasure M π₀ sAbs) (Measure.dirac 0) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc M.zMin M.zMax)
        (stateReturnMeasure_ae_mem_Icc M π₀ sAbs) (p := 1))).1
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc 0 0)
        ((ae_dirac_iff measurableSet_Icc).2 (by simp)) (p := 1))
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hd_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal M.gamma_nonneg] at hr
  have h0 : (TauCeti.wassersteinEDist 1 (stateReturnMeasure M π₀ sAbs) (Measure.dirac 0)).toReal =
      0 := by
    nlinarith [M.gamma_lt_one, ENNReal.toReal_nonneg
      (a := TauCeti.wassersteinEDist 1 (stateReturnMeasure M π₀ sAbs) (Measure.dirac 0))]
  exact (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top _ _).1
    (((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right hfin)

/-- At a zero-cost absorbing state, `actionReturnMeasure M π₀ sAbs a = Measure.dirac 0`. -/
theorem actionReturnMeasure_of_absorbing (M : FiniteMDP S A) (π₀ : S → PMF A) {sAbs : S}
    (habs : IsZeroCostAbsorbingState M sAbs) (a : A) :
    actionReturnMeasure M π₀ sAbs a = Measure.dirac 0 := by
  rw [actionReturnMeasure_bellman_eq_state, habs.2 a]; classical
  simp [PMF.pure_apply, habs.1 a, stateReturnMeasure_of_absorbing M π₀ habs]

/-- At a zero-cost absorbing state, any `HasMeasureGrad` for `stateReturnMeasure` vanishes. -/
theorem measureGrad_of_absorbing {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (M : FiniteMDP S A) (π : ParamPolicy Θ S A) {dη : S → Θ → SignedMeasure ℝ} {θ₀ : Θ}
    {sAbs : S} (habs : IsZeroCostAbsorbingState M sAbs)
    (hgrad : HasMeasureGrad (fun θ ↦ stateReturnMeasure M (π.policy θ) sAbs) (dη sAbs) θ₀)
    (v : Θ) : dη sAbs v = 0 := by
  ext E hE
  obtain ⟨L, hL_eq, hL_deriv⟩ := (hasMeasureGrad_iff.mp hgrad) E hE
  rw [show (fun θ ↦ (stateReturnMeasure M (π.policy θ) sAbs).real E) =
      fun _ ↦ (Measure.dirac (0 : ℝ)).real E from funext fun θ ↦
    congrArg (·.real E) (stateReturnMeasure_of_absorbing M (π.policy θ) habs)] at hL_deriv
  simp [← hL_eq v, hL_deriv.unique (hasFDerivAt_const _ θ₀)]

/-- **Finite absorbing-horizon distributional policy gradient (`theorem:DistPolicyGrad`)**:
if every `H`-step prefix reachable from `s₀` under `π_{θ₀}` ends in a zero-cost absorbing
state, the remainder vanishes identically and `dη s₀ v` equals the exact `H`-step sum. -/
theorem distPolicyGrad_absorbing {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (M : FiniteMDP S A) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ}
    {dη : S → Θ → SignedMeasure ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
    (hdη : ∀ s, HasMeasureGrad (fun θ ↦ stateReturnMeasure M (π.policy θ) s) (dη s) θ₀)
    (v : Θ) (s₀ : S) (H : ℕ)
    (hreach : ∀ h : MDP.History S A H,
      MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀ H h ≠ 0 →
      IsZeroCostAbsorbingState M h.lastState) :
    dη s₀ v = ∑ t ∈ Finset.range H, prefixExpectationSigned M (π.policy θ₀)
      (fun s ↦ stateSignedGradTerm M π dπ θ₀ v s) t s₀ := by
  have hrem : prefixExpectationSigned M (π.policy θ₀) (fun s ↦ dη s v) H s₀ = 0 := by
    rw [prefixExpectationSigned_def]; refine Finset.sum_eq_zero fun h _ ↦ ?_
    by_cases hp :
        MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀ H h = 0
    · simp [hp]
    · rw [measureGrad_of_absorbing M π (hreach h hp) (hdη h.lastState) v,
        signedChainPushforward_zero_measure, smul_zero]
  rw [distPolicyGrad_finite_unroll M hdπ hdη v s₀ H, hrem, add_zero]

/-- **Infinite-horizon Lipschitz-duality convergence (`theorem:DistPolicyGrad`)**:
for every Lipschitz test function `φ : ℝ → ℝ`, the `H`-step partial sums converge to
`∫ᵛ z, φ z ∂<•(dη s₀ v)` at geometric rate `O(γ^H)`. -/
theorem distPolicyGrad_tendsto_lipschitz {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (M : FiniteMDP S A) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ}
    {dη : S → Θ → SignedMeasure ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
    (hdη : ∀ s, HasMeasureGrad (fun θ ↦ stateReturnMeasure M (π.policy θ) s) (dη s) θ₀)
    (v : Θ) (s₀ : S) {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    Tendsto (fun H ↦ ∑ t ∈ Finset.range H, ∫ᵛ z, φ z ∂<•(prefixExpectationSigned M
        (π.policy θ₀) (fun s ↦ stateSignedGradTerm M π dπ θ₀ v s) t s₀))
      atTop (𝓝 (∫ᵛ z, φ z ∂<•(dη s₀ v))) := by
  have : Nonempty S := ⟨s₀⟩
  have : Nonempty A := let ⟨a, _⟩ := (π.policy θ₀ s₀).support_nonempty; ⟨a⟩
  let π₀ := π.policy θ₀
  let g : S → SignedMeasure ℝ := fun s ↦ stateSignedGradTerm M π dπ θ₀ v s
  have hms : ∀ s : S, dη s v Set.univ = 0 ∧
      (dη s v).totalVariation (Set.Icc M.zMin M.zMax)ᶜ = 0 := fun s ↦
    let h := hasMeasureGrad_stateReturnMeasure_mass_zero_and_support M (hdη s) v; ⟨h.2.1, h.2.2⟩
  let C_v := Finset.univ.sup' Finset.univ_nonempty fun s : S ↦ (dη s v).totalVariation.real univ
  have hint_comp_tv : ∀ (ν : SignedMeasure ℝ), ν.totalVariation (Set.Icc M.zMin M.zMax)ᶜ = 0 →
      ∀ c r : ℝ, (signedAffinePushforward c r ν).Integrable φ := fun ν hν c r ↦ by
    have : IsFiniteMeasure (signedAffinePushforward c r ν).variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
    rw [show signedAffinePushforward c r ν = ν.map (affineBootstrap c r) from by
      ext E hE; exact (signedAffinePushforward_apply c r ν hE).trans
        (VectorMeasure.map_apply ν (measurable_affineBootstrap c r) hE).symm]
    exact VectorMeasure.Integrable.map hφ.continuous.aestronglyMeasurable
      (integrable_continuous_of_variation_compl_Icc hν
        (hφ.continuous.comp (continuous_affineBootstrap c r)))
  have hint_pref : ∀ (ν : S → SignedMeasure ℝ),
      (∀ s, (ν s).totalVariation (Set.Icc M.zMin M.zMax)ᶜ = 0) →
      ∀ t, (prefixExpectationSigned M π₀ ν t s₀).Integrable φ := fun ν hν t ↦ by
    rw [prefixExpectationSigned_def]
    exact VectorMeasure.Integrable.finsetSum_vectorMeasure fun h _ ↦
      VectorMeasure.Integrable.smul_vectorMeasure (by
        rw [signedChainPushforward_eq]; exact hint_comp_tv _ (hν h.lastState) _ _) _
  have hint_term : ∀ t, (prefixExpectationSigned M π₀ g t s₀).Integrable φ :=
    hint_pref _ fun s ↦ stateSignedGradTerm_totalVariation_compl_Icc_eq_zero M π dπ θ₀ v s
  have hrem_bound : ∀ H : ℕ,
      |∫ᵛ z, φ z ∂<•(prefixExpectationSigned M π₀ (fun s ↦ dη s v) H s₀)| ≤
        (K : ℝ) * M.gamma ^ H * (M.zMax - M.zMin) * C_v := fun H ↦ by
    let pH := MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ H
    let T : MDP.History S A H → SignedMeasure ℝ := fun h ↦
      signedChainPushforward (historyStageCost M.cost h) M.gamma H (dη h.lastState v)
    have hint_summand : ∀ h ∈ (Finset.univ : Finset (MDP.History S A H)),
        ((pH h).toReal • T h).Integrable φ := fun h _ ↦
      VectorMeasure.Integrable.smul_vectorMeasure (by
        dsimp only [T]; rw [signedChainPushforward_eq]
        exact hint_comp_tv _ (hms h.lastState).2 _ _) _
    rw [prefixExpectationSigned_def]
    change |∫ᵛ z, φ z ∂<•(∑ h : MDP.History S A H, (pH h).toReal • T h)| ≤ _
    rw [VectorMeasure.integral_finsetSum_vectorMeasure hint_summand]
    calc |∑ h : MDP.History S A H, ∫ᵛ z, φ z ∂<•((pH h).toReal • T h)|
        ≤ ∑ h : MDP.History S A H, |∫ᵛ z, φ z ∂<•((pH h).toReal • T h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ h : MDP.History S A H, (pH h).toReal * |∫ᵛ z, φ z ∂<•(T h)| :=
          Finset.sum_congr rfl fun h _ ↦ by
            rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, abs_mul,
              abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ h : MDP.History S A H, (pH h).toReal *
            ((K : ℝ) * M.gamma ^ H * (M.zMax - M.zMin) * C_v) := by
          refine Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [show T h = signedAffinePushforward
            (∑ k ∈ Finset.range H, M.gamma ^ k * historyStageCost M.cost h k)
            (M.gamma ^ H) (dη h.lastState v) from signedChainPushforward_eq _ _ _ _]
          have h1 := abs_integral_signedAffinePushforward_le M.zMin_le_zMax
            (hms h.lastState).1 (hms h.lastState).2 hφ
            (c := ∑ k ∈ Finset.range H, M.gamma ^ k * historyStageCost M.cost h k)
            (r := M.gamma ^ H)
          rw [abs_of_nonneg (pow_nonneg M.gamma_nonneg H)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (Finset.le_sup'
            (fun s : S ↦ (dη s v).totalVariation.real univ) (Finset.mem_univ h.lastState))
            (mul_nonneg (mul_nonneg K.coe_nonneg (pow_nonneg M.gamma_nonneg H))
              (sub_nonneg.mpr M.zMin_le_zMax)))
      _ = (K : ℝ) * M.gamma ^ H * (M.zMax - M.zMin) * C_v := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hdiff_eq : ∀ H : ℕ, (∑ t ∈ Finset.range H, ∫ᵛ z, φ z ∂<•(prefixExpectationSigned M
      π₀ g t s₀)) - ∫ᵛ z, φ z ∂<•(dη s₀ v) =
      -(∫ᵛ z, φ z ∂<•(prefixExpectationSigned M π₀ (fun s ↦ dη s v) H s₀)) := fun H ↦ by
    have hint_eq := congrArg (fun ν : SignedMeasure ℝ ↦ ∫ᵛ z, φ z ∂<•ν)
      (distPolicyGrad_finite_unroll M hdπ hdη v s₀ H)
    rw [VectorMeasure.integral_add_vectorMeasure
        (VectorMeasure.Integrable.finsetSum_vectorMeasure (s := Finset.range H) fun t _ ↦
          hint_term t) (hint_pref _ (fun s ↦ (hms s).2) H),
      VectorMeasure.integral_finsetSum_vectorMeasure fun t _ ↦ hint_term t] at hint_eq
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun H ↦ (K : ℝ) * M.gamma ^ H * (M.zMax - M.zMin) * C_v)
    (fun _ ↦ norm_nonneg _)
    (fun H ↦ by rw [Real.norm_eq_abs, hdiff_eq H, abs_neg]; exact hrem_bound H)
    (by simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one M.gamma_nonneg
      M.gamma_lt_one).const_mul (K : ℝ)).mul_const (M.zMax - M.zMin)).mul_const C_v)

end TrajectoryGradientTheorems

end DistributionalPolicyGradient

/-! ### 2. Measure-to-PDF Corollary (`corollary:MeasureToPDF`) -/

section MeasureToPDF

/-- If `HasMeasureDeriv η dη θ₀` holds on a family of probability measures `η : ℝ → Measure ℝ`,
then `dη ∅ = 0`, `dη Set.univ = 0`, and `HasDerivAt (fun θ ↦ cdf (η θ) x) (dη (Set.Iic x)) θ₀`. -/
theorem hasDerivAt_cdf_of_hasMeasureDeriv {η : ℝ → Measure ℝ}
    [∀ θ, IsProbabilityMeasure (η θ)] {dη : SignedMeasure ℝ} {θ₀ : ℝ}
    (hη : HasMeasureDeriv η dη θ₀) (x : ℝ) : dη ∅ = 0 ∧ dη Set.univ = 0 ∧
      HasDerivAt (fun θ ↦ ProbabilityTheory.cdf (η θ) x) (dη (Set.Iic x)) θ₀ := by
  refine ⟨by simp, ?_, ?_⟩
  · have hu := (hasMeasureDeriv_iff.mp hη) Set.univ MeasurableSet.univ
    rw [show (fun θ ↦ (η θ).real Set.univ) = fun _ ↦ 1 from funext fun _ ↦ probReal_univ] at hu
    exact hu.unique (hasDerivAt_const θ₀ (1 : ℝ))
  · rw [show (fun θ ↦ ProbabilityTheory.cdf (η θ) x) = fun θ ↦ (η θ).real (Set.Iic x) from
      funext fun θ ↦ cdf_eq_real (η θ) x]
    exact (hasMeasureDeriv_iff.mp hη) (Set.Iic x) measurableSet_Iic

/-- Multi-parameter `HasMeasureGrad` version for `cdf`. -/
theorem hasFDerivAt_cdf_of_hasMeasureGrad {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {η : Θ → Measure ℝ} [∀ θ, IsProbabilityMeasure (η θ)]
    {dη : Θ → SignedMeasure ℝ} {θ₀ : Θ} (hη : HasMeasureGrad η dη θ₀) (x : ℝ) :
    (∀ v, dη v ∅ = 0 ∧ dη v Set.univ = 0) ∧ ∃ L : Θ →L[ℝ] ℝ, (∀ v, L v = dη v (Set.Iic x)) ∧
      HasFDerivAt (fun θ ↦ ProbabilityTheory.cdf (η θ) x) L θ₀ := by
  refine ⟨fun v ↦ ⟨by simp, ?_⟩, ?_⟩
  · obtain ⟨L, hL_eq, hL_deriv⟩ := (hasMeasureGrad_iff.mp hη) Set.univ MeasurableSet.univ
    rw [show (fun θ ↦ (η θ).real Set.univ) = fun _ ↦ 1 from
      funext fun _ ↦ probReal_univ] at hL_deriv
    simpa [hL_deriv.unique (hasFDerivAt_const (1 : ℝ) θ₀)] using (hL_eq v).symm
  · rw [show (fun θ ↦ ProbabilityTheory.cdf (η θ) x) = fun θ ↦ (η θ).real (Set.Iic x) from
      funext fun θ ↦ cdf_eq_real (η θ) x]
    exact (hasMeasureGrad_iff.mp hη) (Set.Iic x) measurableSet_Iic

/-- **Measure-to-PDF derivative formula (`corollary:MeasureToPDF`, dominated version)**:
`HasDerivAt (fun x ↦ dη (Set.Iic x)) (df θ₀ x₀) x₀`. -/
theorem hasDerivAt_measureDeriv_Iic_of_dominated {η : ℝ → Measure ℝ} {dη : SignedMeasure ℝ}
    {f df : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {s : Set ℝ} {θ₀ a b x₀ : ℝ}
    (hs : s ∈ 𝓝 θ₀) (hab : a < x₀) (hxb : x₀ < b) (hη : HasMeasureDeriv η dη θ₀)
    (hf_deriv : ∀ θ ∈ s, ∀ u ∈ Set.Icc a b,
      HasDerivAt (fun x ↦ (η θ).real (Set.Iic x)) (f θ u) u)
    (hf_cont : ∀ θ ∈ s, ContinuousOn (f θ) (Set.Icc a b))
    (hdf_cont : ContinuousOn (df θ₀) (Set.Icc a b))
    (hdf_deriv : ∀ θ ∈ s, ∀ u ∈ Set.Icc a b, HasDerivAt (fun t ↦ f t u) (df θ u) θ)
    (hbound_int : IntervalIntegrable bound volume a b)
    (hbound : ∀ θ ∈ s, ∀ u ∈ Set.Icc a b, ‖df θ u‖ ≤ bound u) :
    HasDerivAt (fun x ↦ dη (Set.Iic x)) (df θ₀ x₀) x₀ := by
  have hdiff_eq : ∀ x ∈ Set.Icc a b, dη (Set.Iic x) - dη (Set.Iic a) =
      ∫ u in a..x, df θ₀ u := fun x hx ↦ by
    have hax : [[a, x]] ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2
    have hF : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (f θ) (volume.restrict (Ι a x)) := by
      filter_upwards [hs] with θ hθ
      exact ((hf_cont θ hθ).mono (Set.uIoc_subset_uIcc.trans hax)).aestronglyMeasurable
        measurableSet_uIoc
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF
      (((hf_cont θ₀ (mem_of_mem_nhds hs)).mono hax).intervalIntegrable)
      ((hdf_cont.mono (Set.uIoc_subset_uIcc.trans hax)).aestronglyMeasurable measurableSet_uIoc)
      (ae_of_all _ fun u hu θ hθ ↦ hbound θ hθ u (hax (Set.uIoc_subset_uIcc hu)))
      (hbound_int.mono_set (by rwa [Set.uIcc_of_le (hab.le.trans hxb.le)]))
      (ae_of_all _ fun u hu θ hθ ↦ hdf_deriv θ hθ u (hax (Set.uIoc_subset_uIcc hu)))).2
    have hcongr : (fun θ ↦ ∫ u in a..x, f θ u) =ᶠ[𝓝 θ₀]
        fun θ ↦ (η θ).real (Set.Iic x) - (η θ).real (Set.Iic a) := by
      filter_upwards [hs] with θ hθ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hf_deriv θ hθ u (hax hu)) (((hf_cont θ hθ).mono hax).intervalIntegrable)
    have hR : HasDerivAt (fun θ ↦ (η θ).real (Set.Iic x) - (η θ).real (Set.Iic a))
        (dη (Set.Iic x) - dη (Set.Iic a)) θ₀ :=
      ((hasMeasureDeriv_iff.mp hη) (Set.Iic x) measurableSet_Iic).sub
        ((hasMeasureDeriv_iff.mp hη) (Set.Iic a) measurableSet_Iic)
    exact hR.unique (hleib.congr_of_eventuallyEq hcongr.symm)
  have hftc := intervalIntegral.integral_hasDerivAt_right (hdf_cont.mono (by
      rw [Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hxb.le)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hdf_cont.mono Set.Ioo_subset_Icc_self) x₀ ⟨hab, hxb⟩)
    (hdf_cont.continuousAt (Icc_mem_nhds hab hxb))
  refine (hftc.const_add (dη (Set.Iic a))).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hab hxb] with x hx; linarith [hdiff_eq x hx]

/-- **Measure-to-PDF derivative formula (`corollary:MeasureToPDF`, continuous `(θ, x) ↦ ∂_θ f`
version)**: automatic local domination from joint continuity of `df` on `s ×ˢ Set.Icc a b`. -/
theorem hasDerivAt_measureDeriv_Iic_of_continuous {η : ℝ → Measure ℝ} {dη : SignedMeasure ℝ}
    {f df : ℝ → ℝ → ℝ} {s : Set ℝ} {θ₀ a b x₀ : ℝ}
    (hs : s ∈ 𝓝 θ₀) (hab : a < x₀) (hxb : x₀ < b) (hη : HasMeasureDeriv η dη θ₀)
    (hf_deriv : ∀ θ ∈ s, ∀ u ∈ Set.Icc a b,
      HasDerivAt (fun x ↦ (η θ).real (Set.Iic x)) (f θ u) u)
    (hf_cont : ∀ θ ∈ s, ContinuousOn (f θ) (Set.Icc a b))
    (hdf_cont : ContinuousOn (Function.uncurry df) (s ×ˢ Set.Icc a b))
    (hdf_deriv : ∀ θ ∈ s, ∀ u ∈ Set.Icc a b, HasDerivAt (fun t ↦ f t u) (df θ u) θ) :
    HasDerivAt (fun x ↦ dη (Set.Iic x)) (df θ₀ x₀) x₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
  have hsub : Metric.closedBall θ₀ (r / 2) ⊆ s :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  obtain ⟨B, hB⟩ := ((isCompact_closedBall θ₀ (r / 2)).prod
    isCompact_Icc).exists_bound_of_continuousOn (hdf_cont.mono (Set.prod_mono hsub Subset.rfl))
  exact hasDerivAt_measureDeriv_Iic_of_dominated (s := Metric.closedBall θ₀ (r / 2))
    (bound := fun _ ↦ B) (Metric.closedBall_mem_nhds θ₀ (half_pos hr_pos)) hab hxb hη
    (fun θ hθ u hu ↦ hf_deriv θ (hsub hθ) u hu) (fun θ hθ ↦ hf_cont θ (hsub hθ))
    (hdf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun u hu ↦ ⟨mem_of_mem_nhds hs, hu⟩)
    (fun θ hθ u hu ↦ hdf_deriv θ (hsub hθ) u hu)
    intervalIntegrable_const (fun θ hθ u hu ↦ hB (θ, u) ⟨hθ, hu⟩)

end MeasureToPDF

/-! ### 3. Algorithm `algo:DPG` -/

section AlgorithmDPG

/-- Exact distributional policy evaluation step (`algo:DPG`, `root.tex:298–301`). -/
def dpgEval {S A : Type u} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (π : S → PMF A) : (S × A → Measure ℝ) × (S → Measure ℝ) :=
  let ηSA := distReturnLaw M.trans M.cost M.gamma π; (ηSA, distStateLaw π ηSA)

theorem dpgEval_eq {S A : Type u} [Fintype S] [Fintype A] [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (π : S → PMF A) :
    (dpgEval M π).1 = (fun sa ↦ actionReturnMeasure M π sa.1 sa.2) ∧
      (dpgEval M π).2 = stateReturnMeasure M π ∧
      distBellmanOp M.trans M.cost M.gamma π (dpgEval M π).1 = (dpgEval M π).1 := by
  refine ⟨(actionReturnMeasure_eq_distReturnLaw_fn M π).symm, funext fun s ↦ ?_,
    distBellmanOp_distReturnLaw M.trans M.cost M.gamma_nonneg M.gamma_lt_one π⟩
  change distStateLaw π (distReturnLaw M.trans M.cost M.gamma π) s = stateReturnMeasure M π s
  rw [← actionReturnMeasure_eq_distReturnLaw_fn M π, ← stateReturnMeasure_eq_distStateLaw M π s]

section
variable {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
/-- Single distributional policy gradient descent step `θ ↦ θ - δ • gradRisk θ` (`algo:DPG`). -/
def dpgStep (δ : ℝ) (gradRisk : Θ → Θ) (θ : Θ) : Θ := θ - δ • gradRisk θ
@[simp, grind =] lemma dpgStep_apply (δ : ℝ) (gradRisk : Θ → Θ) (θ : Θ) :
    dpgStep δ gradRisk θ = θ - δ • gradRisk θ := by rfl
/-- `t`-step unrolled DPG parameter sequence (`algo:DPG` without early stopping). -/
def dpgIter (δ : ℝ) (gradRisk : Θ → Θ) (θ₁ : Θ) : ℕ → Θ
  | 0 => θ₁ | t + 1 => dpgStep δ gradRisk (dpgIter δ gradRisk θ₁ t)
@[simp] lemma dpgIter_zero (δ : ℝ) (gradRisk : Θ → Θ) (θ₁ : Θ) :
    dpgIter δ gradRisk θ₁ 0 = θ₁ := by rfl
@[simp] lemma dpgIter_succ (δ : ℝ) (gradRisk : Θ → Θ) (θ₁ : Θ) (t : ℕ) :
    dpgIter δ gradRisk θ₁ (t + 1) = dpgStep δ gradRisk (dpgIter δ gradRisk θ₁ t) := by rfl
end

section
variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
/-- Exact stopping-criterion DPG loop (`algo:DPG`): runs up to `T` updates, stopping when
`‖gradRisk θ‖ < ε`. -/
def dpgRun (δ ε : ℝ) (gradRisk : Θ → Θ) : ℕ → Θ → Θ
  | 0, θ => θ
  | T + 1, θ => if ‖gradRisk θ‖ < ε then θ else dpgRun δ ε gradRisk T (dpgStep δ gradRisk θ)
@[simp] lemma dpgRun_zero (δ ε : ℝ) (gradRisk : Θ → Θ) (θ : Θ) :
    dpgRun δ ε gradRisk 0 θ = θ := by rfl
lemma dpgRun_succ (δ ε : ℝ) (gradRisk : Θ → Θ) (T : ℕ) (θ : Θ) :
    dpgRun δ ε gradRisk (T + 1) θ =
      if ‖gradRisk θ‖ < ε then θ else dpgRun δ ε gradRisk T (dpgStep δ gradRisk θ) := by rfl
/-- Stationarity invariance of `dpgIter`: if `gradRisk θ₁ = 0`, every iterate remains at `θ₁`. -/
theorem dpgIter_eq_self_of_grad_eq_zero (δ : ℝ) {gradRisk : Θ → Θ} {θ₁ : Θ}
    (h0 : gradRisk θ₁ = 0) (t : ℕ) : dpgIter δ gradRisk θ₁ t = θ₁ := by
  induction t with | zero => rfl | succ t ih => simp [ih, h0]
end

end AlgorithmDPG

end Papers.arxiv_2405_14749

end

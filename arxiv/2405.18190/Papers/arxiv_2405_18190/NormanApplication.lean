module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johann Bauer, Sheldon West, Eduardo Alonso,
   Mark Broom, "Mutation-Bias Learning in Games", arXiv:2405.18190 (v1),
   https://arxiv.org/abs/2405.18190. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.SmallStep.Defs
public import PaperLib.Probability.MarkovChain.SmallStep.Flow
public import PaperLib.Probability.MarkovChain.SmallStep.NormanODE
public import PaperLib.Probability.MarkovChain.SmallStep.NormanVariance
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2405_18190.Defs
public import TauCeti.Probability.MarkovChain.MarkovProperty

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutation-Bias Learning in Games: Norman's Approximation Theorem and MBL-DPU Convergence

This module bridges Norman's small-step Markov approximation theory
(`PaperLib.Probability.MarkovChain.SmallStep`) to the direct policy update learning rule
(MBL-DPU) from Bauer, West, Alonso, and Broom, *Mutation-Bias Learning in Games*
(`arXiv:2405.18190v1`), under standard Lean axioms:

- **Paper-level bridge to Norman's theorem**: `norman_theorem` (parts (A) and (B)) and
  `norman_approx_in_prob` (uniform convergence in probability as $\theta \to 0$,
  $n_\theta \theta \to T$).
- **Markov-chain conjugation**: pushforward identity `markovChainLaw_mblDPUKernelEuclid_eq_map`
  and Euclidean/sup-norm probability transfer lemmas between `mblDPUKernel` and
  `mblDPUKernelEuclid`.
- **Verification of Norman's conditions for MBL-DPU**: geometry of `euclidJointSimplex A`,
  exact $\theta$-independent drift (`mblDPU_smallStepDrift_eq`) and covariance
  (`mblDPU_smallStepCov_eq`), analyticity (`ContDiff ℝ ⊤`) of `rmdFieldEuclid` and
  `mblDPUCovEuclid` yielding `(b.1)`–`(b.4)`, uniform third-moment bound (`mblDPU_norman_c`),
  and identification of `normanFlow` with `rmdFlow` (`normanFlow_rmdFieldEuclid_eq_rmdFlow`).
- **Finite-horizon convergence of MBL-DPU**: canonical step-size interval `mblDPUStepInterval`,
  sharp bound-indexed approximation (`mbl_dpu_uniform_approx_of_bounds`,
  `prop_mbl_rmd_of_bounds`), `mbl_dpu_uniform_approx_of_stepInterval`, `prop_mbl_dpu_conv`,
  `prop_mbl_rmd_euclid`, and `prop_mbl_rmd`.

## Source correspondence

Anchored to `article_arxiv.tex` (`arXiv:2405.18190v1`):
- Appendix A.1 `\label{thm:Norman}` (L1641–1716), `\label{rem:approxInProb}` (L1719–1726):
  `norman_theorem`, `norman_approx_in_prob`.
- Appendix A.2 `\label{prop:MBL-DPU_conv}` (L1868–1977): `rmdFieldEuclid`,
  `mblDPUSecondMomentEuclid`, `mblDPUCovEuclid`, `mblDPU_smallStepDrift_eq`,
  `mblDPU_smallStepCov_eq`, `contDiff_rmdFieldEuclid`, `mblDPU_drift_norman_b`,
  `contDiff_mblDPUCovEuclid`, `mblDPU_cov_lipschitz`, `mblDPU_norman_c`,
  `normanFlow_rmdFieldEuclid_eq_rmdFlow`, `mbl_dpu_uniform_approx_of_bounds`, `prop_mbl_dpu_conv`.
- Section 3 `\label{prop:MBL-RMD}` (L751–767): `prop_mbl_rmd`, `prop_mbl_rmd_euclid`,
  `mbl_dpu_uniform_approx_of_stepInterval`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter GameTheory MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_18190

/-! ### 1. Paper-level bridge to Norman's approximation theorem -/

section NormanBridge

private lemma exists_pos_ofReal_le {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ c := by
  by_cases htop : c = ⊤
  · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
  · exact ⟨c.toReal, ENNReal.toReal_pos hc.ne' htop, (ENNReal.ofReal_toReal htop).le⟩

/-- Norman's small-step Markov approximation theorem (parts (A) and (B)) in a separable real
Hilbert space `E`: under conditions `(a.1)`, `(a.2)`, `(b.1)`–`(b.3)`, and `(c)` on measurable
invariant subsets `I_θ θ ⊆ I` of a nonempty closed convex set `I`, for every `T ≥ 0`, (A) the
chain variance `smallStepVar (κ θ) n x` is `O(θ)` uniformly over `x ∈ I_θ θ` and `n * θ ≤ T`, and
(B) `normanFlow` preserves `I` for all `t ≥ 0`, solves `f' = w ∘ f` uniquely inside `I`, and
tracks `smallStepMean (κ θ) n x` within `O(θ)` uniformly over `x ∈ I_θ θ` and `n * θ ≤ T`. -/
theorem norman_theorem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (J : Set ℝ) (hJ_sub : J ⊆ Set.Ioi 0) (hJ_ne : (𝓝[J] (0 : ℝ)).NeBot)
    (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I) (hI_conv : Convex ℝ I)
    (I_θ : ℝ → Set E) (hIθ_sub : ∀ θ ∈ J, I_θ θ ⊆ I)
    (hIθ_ne : ∀ θ ∈ J, (I_θ θ).Nonempty)
    (hIθ_meas : ∀ θ ∈ J, MeasurableSet (I_θ θ))
    (κ : ℝ → Kernel E E) [∀ θ, IsMarkovKernel (κ θ)]
    (hκ_supp : ∀ θ ∈ J, ∀ x ∈ I_θ θ, ∀ᵐ y ∂(κ θ x), y ∈ I_θ θ)
    (w : E → E) (w' : E → E →L[ℝ] E)
    (ha1 : ∀ x ∈ I, Tendsto (fun θ ↦ Metric.infDist x (I_θ θ)) (𝓝[J] (0 : ℝ)) (𝓝 0))
    (ha2 : ∃ K_w ≥ 0, ∃ θ_w > 0, ∀ θ ∈ J, θ < θ_w → ∀ x ∈ I_θ θ,
      ‖smallStepDrift (κ θ) θ x - w x‖ ≤ K_w * θ)
    (hb1 : ∀ x ∈ I, HasFDerivWithinAt w (w' x) I x)
    (hb2 : ∃ B : ℝ≥0, ∀ x ∈ I, ‖w' x‖₊ ≤ B)
    (hb3 : ∃ L : ℝ≥0, LipschitzOnWith L w' I)
    (hc : ∃ R : ℝ, ∃ θ_c > 0, ∀ θ ∈ J, θ < θ_c → ∀ x ∈ I_θ θ,
      Integrable (fun y ↦ ‖smallStepIncrement θ x y‖ ^ 3) (κ θ x) ∧
        smallStepThirdMoment (κ θ) θ x ≤ R)
    (T : ℝ) (hT : 0 ≤ T) :
    let hw : ∃ B : ℝ≥0, LipschitzOnWith B w I :=
      ⟨hb2.choose, hI_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hb1 hb2.choose_spec⟩
    let φ : ℝ → E → E := normanFlow I hI_ne hI_closed hI_conv w hw
    (∃ C_A ≥ 0, ∃ θ_A > 0, ∀ θ ∈ J, θ < θ_A → ∀ x ∈ I_θ θ, ∀ n : ℕ, (n : ℝ) * θ ≤ T →
        smallStepVar (κ θ) n x ≤ C_A * θ) ∧
      (∀ x ∈ I, φ 0 x = x ∧ ∀ t ≥ 0,
        φ t x ∈ I ∧ HasDerivAt (fun s ↦ φ s x) (w (φ t x)) t) ∧
      (∀ {γ : ℝ → E} {s : Set ℝ} {t : ℝ},
        IsIntegralCurveOn γ (fun _ y ↦ w y) s → Set.uIcc 0 t ⊆ s →
        (∀ τ ∈ Set.uIcc 0 t, γ τ ∈ I) → γ t = φ t (γ 0)) ∧
      (∃ C_B ≥ 0, ∃ θ_B > 0, ∀ θ ∈ J, θ < θ_B → ∀ x ∈ I_θ θ, ∀ n : ℕ, (n : ℝ) * θ ≤ T →
        ‖smallStepMean (κ θ) n x - φ ((n : ℝ) * θ) x‖ ≤ C_B * θ) := by
  intro hw φ
  refine ⟨?_, ?_, fun hγ hst hmem ↦ eq_normanFlow_of_mem_I _ _ _ _ _ hw hγ hst hmem, ?_⟩
  · obtain ⟨C_A, hCA, θ_A, hθA, hvar⟩ := norman_variance_bound J hJ_sub I hI_closed hI_conv
      I_θ hIθ_sub hIθ_meas κ hκ_supp w w' ha2 hb1 hb2 hc T hT
    exact ⟨C_A, hCA, θ_A, hθA, fun θ hθJ hθlt x hx n hnT ↦ (hvar θ hθJ hθlt x hx n hnT).2.2.2⟩
  · intro x hx
    refine ⟨normanFlow_zero _ _ _ _ _ hw x, fun t ht ↦ ?_⟩
    have hmem : φ t x ∈ I := normanFlow_mem_of_norman J hJ_sub hJ_ne I hI_ne hI_closed hI_conv
      I_θ hIθ_sub hIθ_ne hIθ_meas κ hκ_supp w w' ha1 ha2 hb1 hb2 hb3 hc ht hx
    exact ⟨hmem, hasDerivAt_normanFlow _ _ _ _ _ hw hmem⟩
  · exact norman_mean_ode_approx J hJ_sub hJ_ne I hI_ne hI_closed hI_conv
      I_θ hIθ_sub hIθ_ne hIθ_meas κ hκ_supp w w' ha1 ha2 hb1 hb2 hb3 hc T hT

/-- Uniform convergence in probability of small-step Markov chains to `normanFlow`: under Norman's
hypotheses, for every `T ≥ 0`, every schedule `n : ℝ → ℕ` with `(n θ : ℝ) * θ → T` along
`𝓝[J] 0`, and every `ε > 0`, the supremum over `x ∈ I_θ θ` of
`ℙ_x(‖X_{n θ} - φ(T, x)‖ > ε)` converges to `0` along `𝓝[J] 0`. -/
theorem norman_approx_in_prob
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (J : Set ℝ) (hJ_sub : J ⊆ Set.Ioi 0) (hJ_ne : (𝓝[J] (0 : ℝ)).NeBot)
    (I : Set E) (hI_ne : I.Nonempty) (hI_closed : IsClosed I) (hI_conv : Convex ℝ I)
    (I_θ : ℝ → Set E) (hIθ_sub : ∀ θ ∈ J, I_θ θ ⊆ I)
    (hIθ_ne : ∀ θ ∈ J, (I_θ θ).Nonempty)
    (hIθ_meas : ∀ θ ∈ J, MeasurableSet (I_θ θ))
    (κ : ℝ → Kernel E E) [∀ θ, IsMarkovKernel (κ θ)]
    (hκ_supp : ∀ θ ∈ J, ∀ x ∈ I_θ θ, ∀ᵐ y ∂(κ θ x), y ∈ I_θ θ)
    (w : E → E) (w' : E → E →L[ℝ] E)
    (ha1 : ∀ x ∈ I, Tendsto (fun θ ↦ Metric.infDist x (I_θ θ)) (𝓝[J] (0 : ℝ)) (𝓝 0))
    (ha2 : ∃ K_w ≥ 0, ∃ θ_w > 0, ∀ θ ∈ J, θ < θ_w → ∀ x ∈ I_θ θ,
      ‖smallStepDrift (κ θ) θ x - w x‖ ≤ K_w * θ)
    (hb1 : ∀ x ∈ I, HasFDerivWithinAt w (w' x) I x)
    (hb2 : ∃ B : ℝ≥0, ∀ x ∈ I, ‖w' x‖₊ ≤ B)
    (hb3 : ∃ L : ℝ≥0, LipschitzOnWith L w' I)
    (hc : ∃ R : ℝ, ∃ θ_c > 0, ∀ θ ∈ J, θ < θ_c → ∀ x ∈ I_θ θ,
      Integrable (fun y ↦ ‖smallStepIncrement θ x y‖ ^ 3) (κ θ x) ∧
        smallStepThirdMoment (κ θ) θ x ≤ R)
    (T : ℝ) (hT : 0 ≤ T) {n : ℝ → ℕ}
    (hn : Tendsto (fun θ ↦ (n θ : ℝ) * θ) (𝓝[J] (0 : ℝ)) (𝓝 T))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun θ ↦ ⨆ x ∈ I_θ θ,
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (κ θ)
          {ω | ε < ‖ω (n θ) -
            normanFlow I hI_ne hI_closed hI_conv w
              ⟨hb2.choose, hI_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hb1 hb2.choose_spec⟩
              T x‖})
      (𝓝[J] (0 : ℝ)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro c hc_pos
  obtain ⟨η, hη_pos, hη_le⟩ := exists_pos_ofReal_le hc_pos
  obtain ⟨θ₀, hθ₀, δ, hδ, happrox⟩ := norman_approx_inProb J hJ_sub hJ_ne I hI_ne hI_closed
    hI_conv I_θ hIθ_sub hIθ_ne hIθ_meas κ hκ_supp w w' ha1 ha2 hb1 hb2 hb3 hc T hT hε hη_pos
  have hev_n : ∀ᶠ θ in 𝓝[J] (0 : ℝ), |(n θ : ℝ) * θ - T| < δ := by
    filter_upwards [hn.eventually (Metric.ball_mem_nhds T hδ)] with θ hθ
    simpa only [Metric.mem_ball, Real.dist_eq] using hθ
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hθ₀), hev_n]
    with θ hθJ hθ_lt hnδ
  exact iSup₂_le fun x hx ↦ (happrox θ hθJ hθ_lt (n θ) hnδ x hx).trans hη_le

end NormanBridge

/-! ### 2. Markov chain conjugation between product and Euclidean MBL-DPU kernels -/

section MarkovConjugation

private lemma finset_sum_measure_eval {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (μ : α → Measure β) (t : Set β) :
    (∑ a ∈ s, μ a) t = ∑ a ∈ s, μ a t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Pushing forward the path law of `mblDPUKernel` started from `Measure.dirac x` along
`toEuclideanJoint` yields the path law of `mblDPUKernelEuclid` started from
`Measure.dirac (toEuclideanJoint x)`. -/
theorem markovChainLaw_mblDPUKernelEuclid_eq_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) (x : ∀ i, A i → ℝ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)).map
        (fun ω n ↦ toEuclideanJoint (ω n)) =
      TauCeti.Probability.markovChainLaw (Measure.dirac (toEuclideanJoint x))
        (mblDPUKernelEuclid r M c θ) := by
  have hm : Measurable (toEuclideanJoint (ι := ι) (A := A)) :=
    toEuclideanJoint.continuous.measurable
  have hcomp : ∀ s : ∀ i, A i → ℝ,
      (mblDPUKernel r M c θ s).map toEuclideanJoint =
        mblDPUKernelEuclid r M c θ (toEuclideanJoint s) := by
    intro s
    ext S hS
    rw [Measure.map_apply hm hS, mblDPUKernel_apply, mblDPUKernelEuclid_apply,
      finset_sum_measure_eval, finset_sum_measure_eval]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, ContinuousLinearEquiv.symm_apply_apply]
    rw [Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
    rfl
  rw [Measure.markovChainLaw_map_comp (Measure.dirac x) (mblDPUKernel r M c θ)
      (mblDPUKernelEuclid r M c θ) hm hcomp,
    Measure.map_dirac' hm x]

/-- Exact equality of Euclidean-norm deviation probabilities under `mblDPUKernel` and its
Euclidean-space conjugate `mblDPUKernelEuclid`. -/
theorem markovChainLaw_mblDPUKernel_euclid_prob_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ)
    (x y : ∀ i, A i → ℝ) (n : ℕ) (ε : ℝ) :
    TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
        {ω | ε < ‖toEuclideanJoint (ω n) - toEuclideanJoint y‖} =
      TauCeti.Probability.markovChainLaw (Measure.dirac (toEuclideanJoint x))
        (mblDPUKernelEuclid r M c θ) {ω | ε < ‖ω n - toEuclideanJoint y‖} := by
  have hΦ : Measurable (fun ω : ℕ → ∀ i, A i → ℝ ↦ fun k ↦ toEuclideanJoint (ω k)) :=
    Measurable.of_eval fun k ↦ toEuclideanJoint.continuous.measurable.comp (measurable_pi_apply k)
  have hS : MeasurableSet {ω : ℕ → EuclideanSpace ℝ (Σ i, A i) | ε < ‖ω n - toEuclideanJoint y‖} :=
    measurableSet_lt measurable_const (((measurable_pi_apply n).sub measurable_const).norm)
  rw [← markovChainLaw_mblDPUKernelEuclid_eq_map r M c θ x, Measure.map_apply hΦ hS]
  rfl

/-- Sup-norm deviation probabilities of `mblDPUKernel` are bounded above by the corresponding
Euclidean-norm deviation probabilities of `mblDPUKernelEuclid`. -/
theorem markovChainLaw_mblDPUKernel_sup_le_euclid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ)
    (x y : ∀ i, A i → ℝ) (n : ℕ) (ε : ℝ) :
    TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
        {ω | ε < ‖ω n - y‖} ≤
      TauCeti.Probability.markovChainLaw (Measure.dirac (toEuclideanJoint x))
        (mblDPUKernelEuclid r M c θ) {ω | ε < ‖ω n - toEuclideanJoint y‖} := by
  rw [← markovChainLaw_mblDPUKernel_euclid_prob_eq r M c θ x y n ε]
  refine measure_mono fun ω hω ↦ ?_
  change ε < ‖toEuclideanJoint (ω n) - toEuclideanJoint y‖
  refine lt_of_lt_of_le hω ?_
  rw [← map_sub]
  exact norm_le_norm_toEuclideanJoint (ω n - y)

end MarkovConjugation

/-! ### 3. Verification of Norman's conditions for MBL-DPU -/

section NormanVerification

/-- The replicator–mutator vector field `rmdField M c (expectedPayoffFitness r)` transported onto
`EuclideanSpace ℝ (Σ i, A i)` via `toEuclideanJoint`. -/
noncomputable def rmdFieldEuclid {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (u : EuclideanSpace ℝ (Σ i, A i)) : EuclideanSpace ℝ (Σ i, A i) :=
  toEuclideanJoint (rmdField M c (expectedPayoffFitness r) (toEuclideanJoint.symm u))

/-- Definitional equality for `rmdFieldEuclid`. -/
theorem rmdFieldEuclid_def {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) :
    rmdFieldEuclid r M c =
      fun u ↦ toEuclideanJoint (rmdField M c (expectedPayoffFitness r) (toEuclideanJoint.symm u)) :=
  rfl

/-- Pointwise evaluation formula for `rmdFieldEuclid`. -/
@[simp]
theorem rmdFieldEuclid_apply {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (u : EuclideanSpace ℝ (Σ i, A i)) :
    rmdFieldEuclid r M c u =
      toEuclideanJoint (rmdField M c (expectedPayoffFitness r) (toEuclideanJoint.symm u)) :=
  rfl

/-- The $\theta$-independent limiting rescaled second-moment operator of MBL-DPU on
`EuclideanSpace ℝ (Σ i, A i)`. -/
noncomputable def mblDPUSecondMomentEuclid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ)
    (c : ∀ i, A i → ℝ) (u : EuclideanSpace ℝ (Σ i, A i)) :
    EuclideanSpace ℝ (Σ i, A i) →L[ℝ] EuclideanSpace ℝ (Σ i, A i) :=
  ∑ a : ∀ j, A j,
    (∏ j : ι, u ⟨j, a j⟩) •
      rankOneOp (toEuclideanJoint (mblDPUIncrement r M c (toEuclideanJoint.symm u) a))

/-- Definitional equality for `mblDPUSecondMomentEuclid`. -/
theorem mblDPUSecondMomentEuclid_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ)
    (c : ∀ i, A i → ℝ) :
    mblDPUSecondMomentEuclid r M c =
      fun u ↦ ∑ a : ∀ j, A j,
        (∏ j : ι, u ⟨j, a j⟩) •
          rankOneOp (toEuclideanJoint (mblDPUIncrement r M c (toEuclideanJoint.symm u) a)) :=
  rfl

/-- Pointwise evaluation formula for `mblDPUSecondMomentEuclid`. -/
@[simp]
theorem mblDPUSecondMomentEuclid_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ)
    (c : ∀ i, A i → ℝ) (u : EuclideanSpace ℝ (Σ i, A i)) :
    mblDPUSecondMomentEuclid r M c u =
      ∑ a : ∀ j, A j,
        (∏ j : ι, u ⟨j, a j⟩) •
          rankOneOp (toEuclideanJoint (mblDPUIncrement r M c (toEuclideanJoint.symm u) a)) :=
  rfl

/-- The $\theta$-independent limiting rescaled covariance operator of MBL-DPU on
`EuclideanSpace ℝ (Σ i, A i)`. -/
noncomputable def mblDPUCovEuclid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ)
    (c : ∀ i, A i → ℝ) (u : EuclideanSpace ℝ (Σ i, A i)) :
    EuclideanSpace ℝ (Σ i, A i) →L[ℝ] EuclideanSpace ℝ (Σ i, A i) :=
  mblDPUSecondMomentEuclid r M c u - rankOneOp (rmdFieldEuclid r M c u)

/-- Definitional equality for `mblDPUCovEuclid`. -/
theorem mblDPUCovEuclid_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ)
    (c : ∀ i, A i → ℝ) (u : EuclideanSpace ℝ (Σ i, A i)) :
    mblDPUCovEuclid r M c u =
      mblDPUSecondMomentEuclid r M c u - rankOneOp (rmdFieldEuclid r M c u) :=
  rfl

/-- `euclidJointSimplex A` is nonempty whenever every action set `A i` is nonempty. -/
theorem nonempty_euclidJointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] :
    (euclidJointSimplex A).Nonempty :=
  (nonempty_jointSimplex A).image _

/-- `euclidJointSimplex A` is compact in `EuclideanSpace ℝ (Σ i, A i)`. -/
theorem isCompact_euclidJointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    IsCompact (euclidJointSimplex A) :=
  (isCompact_jointSimplex A).image toEuclideanJoint.continuous

/-- `euclidJointSimplex A` is closed in `EuclideanSpace ℝ (Σ i, A i)`. -/
theorem isClosed_euclidJointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    IsClosed (euclidJointSimplex A) :=
  (isCompact_euclidJointSimplex A).isClosed

/-- `euclidJointSimplex A` is convex in `EuclideanSpace ℝ (Σ i, A i)`. -/
theorem convex_euclidJointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    Convex ℝ (euclidJointSimplex A) :=
  (convex_jointSimplex A).linear_image toEuclideanJoint.toLinearMap

/-- `euclidJointSimplex A` is Borel measurable in `EuclideanSpace ℝ (Σ i, A i)`. -/
theorem measurableSet_euclidJointSimplex {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, Fintype (A i)] :
    MeasurableSet (euclidJointSimplex A) :=
  (isClosed_euclidJointSimplex A).measurableSet

private lemma smallStepIncrement_mblDPUStep_euclid {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    {θ : ℝ} (hθ : θ ≠ 0) (u : EuclideanSpace ℝ (Σ i, A i)) (a : ∀ j, A j) :
    smallStepIncrement θ u
        (toEuclideanJoint (mblDPUStep r M c θ (toEuclideanJoint.symm u) a)) =
      toEuclideanJoint (mblDPUIncrement r M c (toEuclideanJoint.symm u) a) := by
  rw [smallStepIncrement_apply]
  have hu : toEuclideanJoint (toEuclideanJoint.symm u) = u := toEuclideanJoint.apply_symm_apply u
  calc
    θ⁻¹ • (toEuclideanJoint (mblDPUStep r M c θ (toEuclideanJoint.symm u) a) - u)
      = θ⁻¹ • (toEuclideanJoint (mblDPUStep r M c θ (toEuclideanJoint.symm u) a) -
          toEuclideanJoint (toEuclideanJoint.symm u)) := by rw [hu]
    _ = toEuclideanJoint (θ⁻¹ • (mblDPUStep r M c θ (toEuclideanJoint.symm u) a -
          toEuclideanJoint.symm u)) := by rw [← map_sub, ← map_smul]
    _ = toEuclideanJoint (mblDPUIncrement r M c (toEuclideanJoint.symm u) a) := by
          rw [inv_smul_mblDPUStep_sub r M c _ hθ a]

/-- Exact drift identification (Norman condition `(a.2)`): for every `θ ≠ 0` and every
`u ∈ euclidJointSimplex A`, the rescaled drift of `mblDPUKernelEuclid` coincides identically with
`rmdFieldEuclid`, independently of `θ`. -/
theorem mblDPU_smallStepDrift_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    {u : EuclideanSpace ℝ (Σ i, A i)} (hu : u ∈ euclidJointSimplex A) :
    smallStepDrift (mblDPUKernelEuclid r M c θ) θ u = rmdFieldEuclid r M c u := by
  classical
  set x : ∀ i, A i → ℝ := toEuclideanJoint.symm u
  have hx : x ∈ JointSimplex A := mem_euclidJointSimplex_iff.1 hu
  rw [smallStepDrift_def, integral_mblDPUKernelEuclid, rmdFieldEuclid_apply]
  have hterm :
      ∑ a : ∀ j, A j,
          actionProfileProb x a •
            smallStepIncrement θ u (toEuclideanJoint (mblDPUStep r M c θ x a)) =
        toEuclideanJoint (∑ a : ∀ j, A j, (∏ j : ι, x j (a j)) • mblDPUIncrement r M c x a) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [actionProfileProb_eq_of_mem hx a, smallStepIncrement_mblDPUStep_euclid r M c hθ u a,
      map_smul]
  rw [hterm]
  refine congrArg toEuclideanJoint ?_
  ext i h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmdField_apply, mblDPUIncrement_apply]
  have hsplit :
      (∑ a : ∀ j, A j,
          (∏ j : ι, x j (a j)) *
            (((if h = a i then (1 : ℝ) else 0) - x i h) * r i a + M i * (c i h - x i h))) =
        (∑ a : ∀ j, A j,
            (∏ j : ι, x j (a j)) * ((if a i = h then (1 : ℝ) else 0) * r i a)) -
          (∑ a : ∀ j, A j, (∏ j : ι, x j (a j)) * (x i h * r i a)) +
          (∑ a : ∀ j, A j, (∏ j : ι, x j (a j)) * (M i * (c i h - x i h))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hah : a i = h
    · simp [hah]; ring
    · simp [hah, Ne.symm hah]; ring
  rw [hsplit]
  have h1 :
      (∑ a : ∀ j, A j, (∏ j : ι, x j (a j)) * ((if a i = h then (1 : ℝ) else 0) * r i a)) =
        x i h * expectedPayoffFitness r x i h := by
    have hite :
        (∑ a : ∀ j, A j, (∏ j : ι, x j (a j)) * ((if a i = h then (1 : ℝ) else 0) * r i a)) =
          ∑ a : ∀ j, A j, if a i = h then (∏ j : ι, x j (a j)) * r i a else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    rw [hite, ← Finset.sum_filter, expectedPayoffFitness_eq_sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hah : a i = h := (Finset.mem_filter.mp ha).2
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x j (a j)) (Finset.mem_univ i), hah]
    ring
  have h2 :
      (∑ a : ∀ j, A j, (∏ j : ι, x j (a j)) * (x i h * r i a)) =
        x i h * ∑ k : A i, x i k * expectedPayoffFitness r x i k := by
    rw [sum_self_mul_expectedPayoffFitness_eq, multilinearPayoff_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 :
      (∑ a : ∀ j, A j, (∏ j : ι, x j (a j)) * (M i * (c i h - x i h))) =
        M i * (c i h - x i h) := by
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun j k ↦ x j k),
      Finset.prod_eq_one fun j _ ↦ JointSimplex.sum_eq_one hx j, one_mul]
  rw [h1, h2, h3]
  ring

/-- Exact second-moment identification: for every `θ ≠ 0` and `u ∈ euclidJointSimplex A`,
`smallStepSecondMoment (mblDPUKernelEuclid r M c θ) θ u` equals
`mblDPUSecondMomentEuclid r M c u`. -/
theorem mblDPU_smallStepSecondMoment_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    {u : EuclideanSpace ℝ (Σ i, A i)} (hu : u ∈ euclidJointSimplex A) :
    smallStepSecondMoment (mblDPUKernelEuclid r M c θ) θ u =
      mblDPUSecondMomentEuclid r M c u := by
  have hx : toEuclideanJoint.symm u ∈ JointSimplex A := mem_euclidJointSimplex_iff.1 hu
  rw [smallStepSecondMoment_def, integral_mblDPUKernelEuclid, mblDPUSecondMomentEuclid_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [actionProfileProb_eq_of_mem hx a, smallStepIncrement_mblDPUStep_euclid r M c hθ u a]
  rfl

/-- Exact covariance identification (Norman condition `(a.3)`): for every `θ ≠ 0` and
`u ∈ euclidJointSimplex A`, `smallStepCov (mblDPUKernelEuclid r M c θ) θ u` coincides with the
$\theta$-independent operator `mblDPUCovEuclid r M c u`. -/
theorem mblDPU_smallStepCov_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    {u : EuclideanSpace ℝ (Σ i, A i)} (hu : u ∈ euclidJointSimplex A) :
    smallStepCov (mblDPUKernelEuclid r M c θ) θ u = mblDPUCovEuclid r M c u := by
  rw [smallStepCov_def, mblDPUCovEuclid_def, mblDPU_smallStepSecondMoment_eq r M c hθ hu,
    mblDPU_smallStepDrift_eq r M c hθ hu]

private lemma contDiff_expectedPayoffFitness_euclid {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (i : ι) (h : A i) :
    ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Σ j, A j) ↦
      expectedPayoffFitness r (toEuclideanJoint.symm u) i h) := by
  classical
  have heq :
      (fun u : EuclideanSpace ℝ (Σ j, A j) ↦
          expectedPayoffFitness r (toEuclideanJoint.symm u) i h) =
        fun u ↦ ∑ a : (∀ j, A j) with a i = h,
          (∏ j ∈ Finset.univ.erase i, u ⟨j, a j⟩) * r i a :=
    funext fun u ↦ expectedPayoffFitness_eq_sum_filter r (toEuclideanJoint.symm u) i h
  rw [heq]
  exact ContDiff.sum fun a _ ↦
    (contDiff_prod fun j _ ↦
      contDiff_piLp_apply (p := 2) (i := (⟨j, a j⟩ : Σ k, A k))).mul contDiff_const

/-- Analyticity (`ContDiff ℝ ⊤`) of the Euclidean replicator–mutator vector field
`rmdFieldEuclid`. -/
theorem contDiff_rmdFieldEuclid {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) :
    ContDiff ℝ ⊤ (rmdFieldEuclid r M c) := by
  refine contDiff_piLp' (p := 2) fun p ↦ ?_
  have heq :
      (fun u : EuclideanSpace ℝ (Σ i, A i) ↦ rmdFieldEuclid r M c u p) =
        fun u ↦ u p * (expectedPayoffFitness r (toEuclideanJoint.symm u) p.1 p.2 -
          ∑ k : A p.1, u ⟨p.1, k⟩ * expectedPayoffFitness r (toEuclideanJoint.symm u) p.1 k) +
          M p.1 * (c p.1 p.2 - u p) :=
    funext fun _ ↦ rfl
  rw [heq]
  have hcoord (q : Σ i, A i) : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Σ i, A i) ↦ u q) :=
    contDiff_piLp_apply (p := 2) (i := q)
  exact ((hcoord p).mul ((contDiff_expectedPayoffFitness_euclid r p.1 p.2).sub
    (ContDiff.sum fun k _ ↦ (hcoord ⟨p.1, k⟩).mul
      (contDiff_expectedPayoffFitness_euclid r p.1 k)))).add
    (contDiff_const.mul (contDiff_const.sub (hcoord p)))

private lemma exists_lipschitzOnWith_of_contDiff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {g : E → F} (hg : ContDiff ℝ 1 g) :
    ∃ L : ℝ≥0, LipschitzOnWith L g K := by
  have hder : ∀ x ∈ K, HasFDerivWithinAt g (fderiv ℝ g x) K x := fun x _ ↦
    (hg.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨Real.toNNReal (max B 0), hK_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hder
    fun x hx ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
  exact (hB x hx).trans (le_max_left _ _)

/-- Norman drift regularity conditions `(b.1)`–`(b.3)` for `rmdFieldEuclid` on
`euclidJointSimplex A`: differentiability, uniform boundedness of `fderiv`, and Lipschitz
continuity of `fderiv`. -/
theorem mblDPU_drift_norman_b {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) :
    (∀ u ∈ euclidJointSimplex A,
      HasFDerivWithinAt (rmdFieldEuclid r M c) (fderiv ℝ (rmdFieldEuclid r M c) u)
        (euclidJointSimplex A) u) ∧
    (∃ B : ℝ≥0, ∀ u ∈ euclidJointSimplex A, ‖fderiv ℝ (rmdFieldEuclid r M c) u‖₊ ≤ B) ∧
    (∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ (rmdFieldEuclid r M c)) (euclidJointSimplex A)) := by
  have hcd : ContDiff ℝ ⊤ (rmdFieldEuclid r M c) := contDiff_rmdFieldEuclid r M c
  refine ⟨fun u _ ↦ (hcd.differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := (isCompact_euclidJointSimplex A).exists_bound_of_continuousOn
      (hcd.continuous_fderiv (by simp)).continuousOn
    refine ⟨Real.toNNReal (max B 0), fun u hu ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hB u hu).trans (le_max_left _ _)
  · exact exists_lipschitzOnWith_of_contDiff (isCompact_euclidJointSimplex A)
      (convex_euclidJointSimplex A) (hcd.fderiv_right le_top)

/-- Analyticity (`ContDiff ℝ ⊤`) of the limiting covariance operator `mblDPUCovEuclid`. -/
theorem contDiff_mblDPUCovEuclid {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) :
    ContDiff ℝ ⊤ (mblDPUCovEuclid r M c) := by
  classical
  have hrank : ContDiff ℝ ⊤ (rankOneOp (E := EuclideanSpace ℝ (Σ i, A i))) := by
    rw [show rankOneOp (E := EuclideanSpace ℝ (Σ i, A i)) =
      fun v ↦ (innerSL ℝ v).smulRight v from funext rankOneOp_def]
    exact (innerSL ℝ).contDiff.smulRight contDiff_id
  have hinc (a : ∀ j, A j) :
      ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Σ i, A i) ↦
        toEuclideanJoint (mblDPUIncrement r M c (toEuclideanJoint.symm u) a)) := by
    refine contDiff_piLp' (p := 2) fun p ↦ ?_
    have heq :
        (fun u : EuclideanSpace ℝ (Σ i, A i) ↦
            toEuclideanJoint (mblDPUIncrement r M c (toEuclideanJoint.symm u) a) p) =
          fun u ↦ ((if p.2 = a p.1 then (1 : ℝ) else 0) - u p) * r p.1 a +
            M p.1 * (c p.1 p.2 - u p) :=
      funext fun u ↦ by
        simp only [toEuclideanJoint_apply, mblDPUIncrement_apply, toEuclideanJoint_symm_apply]
    rw [heq]
    have hcoord : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Σ i, A i) ↦ u p) :=
      contDiff_piLp_apply (p := 2) (i := p)
    exact ((contDiff_const.sub hcoord).mul contDiff_const).add
      (contDiff_const.mul (contDiff_const.sub hcoord))
  have hsecond : ContDiff ℝ ⊤ (mblDPUSecondMomentEuclid r M c) := by
    rw [mblDPUSecondMomentEuclid_def]
    refine ContDiff.sum fun a _ ↦ ?_
    have hwt : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Σ k, A k) ↦ ∏ j : ι, u ⟨j, a j⟩) :=
      contDiff_prod fun j _ ↦ contDiff_piLp_apply (p := 2) (i := (⟨j, a j⟩ : Σ k, A k))
    exact hwt.smul (hrank.comp (hinc a))
  rw [show mblDPUCovEuclid r M c =
    fun u ↦ mblDPUSecondMomentEuclid r M c u - rankOneOp (rmdFieldEuclid r M c u) from
      funext (mblDPUCovEuclid_def r M c)]
  exact hsecond.sub (hrank.comp (contDiff_rmdFieldEuclid r M c))

/-- Norman covariance regularity condition `(b.4)`: `mblDPUCovEuclid` is Lipschitz on
`euclidJointSimplex A`. -/
theorem mblDPU_cov_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) :
    ∃ L_s : ℝ≥0, LipschitzOnWith L_s (mblDPUCovEuclid r M c) (euclidJointSimplex A) :=
  exists_lipschitzOnWith_of_contDiff (isCompact_euclidJointSimplex A)
    (convex_euclidJointSimplex A) ((contDiff_mblDPUCovEuclid r M c).of_le le_top)

/-- Uniform third-moment bound (Norman condition `(c)`) for `mblDPUKernelEuclid`: whenever
`0 ≤ r i a ≤ C`, `0 ≤ M i ≤ Mbar`, and `c ∈ JointSimplex A`, the cubed rescaled increment norm is
integrable and uniformly bounded by `(√(card (Σ i, A i)) * (C + Mbar)) ^ 3` for every `θ ≠ 0` and
`u ∈ euclidJointSimplex A`. -/
theorem mblDPU_norman_c {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ} {C Mbar : ℝ}
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le : ∀ i a, r i a ≤ C)
    (hM_nonneg : ∀ i, 0 ≤ M i) (hM_le : ∀ i, M i ≤ Mbar)
    (hc : c ∈ JointSimplex A) {θ : ℝ} (hθ : θ ≠ 0)
    {u : EuclideanSpace ℝ (Σ i, A i)} (hu : u ∈ euclidJointSimplex A) :
    Integrable (fun v ↦ ‖smallStepIncrement θ u v‖ ^ 3) (mblDPUKernelEuclid r M c θ u) ∧
      smallStepThirdMoment (mblDPUKernelEuclid r M c θ) θ u ≤
        (√(Fintype.card (Σ i, A i) : ℝ) * (C + Mbar)) ^ 3 := by
  classical
  refine ⟨integrable_mblDPUKernelEuclid r M c θ u _, ?_⟩
  set x : ∀ i, A i → ℝ := toEuclideanJoint.symm u
  have hx : x ∈ JointSimplex A := mem_euclidJointSimplex_iff.1 hu
  have hnorm_inc (a : ∀ j, A j) :
      ‖toEuclideanJoint (mblDPUIncrement r M c x a)‖ ≤
        √(Fintype.card (Σ i, A i) : ℝ) * (C + Mbar) := by
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      have hCM : 0 ≤ C + Mbar :=
        add_nonneg ((hr_nonneg i₀ a).trans (hr_le i₀ a)) ((hM_nonneg i₀).trans (hM_le i₀))
      have hsup : ‖mblDPUIncrement r M c x a‖ ≤ C + Mbar := by
        rw [pi_norm_le_iff_of_nonneg hCM]
        intro i
        rw [pi_norm_le_iff_of_nonneg hCM]
        intro h
        rw [Real.norm_eq_abs, mblDPUIncrement_apply]
        have h1 : |((if h = a i then (1 : ℝ) else 0) - x i h)| ≤ 1 := by
          split_ifs
          · rw [abs_of_nonneg (by linarith [JointSimplex.le_one hx i h])]
            linarith [JointSimplex.nonneg hx i h]
          · rw [zero_sub, abs_neg, abs_of_nonneg (JointSimplex.nonneg hx i h)]
            exact JointSimplex.le_one hx i h
        have h2 : |c i h - x i h| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [JointSimplex.nonneg hc i h, JointSimplex.le_one hx i h],
            by linarith [JointSimplex.le_one hc i h, JointSimplex.nonneg hx i h]⟩
        calc
          |((if h = a i then (1 : ℝ) else 0) - x i h) * r i a + M i * (c i h - x i h)|
              ≤ |((if h = a i then (1 : ℝ) else 0) - x i h) * r i a| +
                  |M i * (c i h - x i h)| := abs_add_le _ _
          _ = |((if h = a i then (1 : ℝ) else 0) - x i h)| * r i a +
                M i * |c i h - x i h| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hr_nonneg i a), abs_of_nonneg (hM_nonneg i)]
          _ ≤ 1 * r i a + M i * 1 :=
                add_le_add (mul_le_mul_of_nonneg_right h1 (hr_nonneg i a))
                  (mul_le_mul_of_nonneg_left h2 (hM_nonneg i))
          _ ≤ C + Mbar := by linarith [hr_le i a, hM_le i]
      exact (norm_toEuclideanJoint_le _).trans
        (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _))
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      have hcard : Fintype.card (Σ i, A i) = 0 := Fintype.card_eq_zero
      have hzero : toEuclideanJoint (mblDPUIncrement r M c x a) = 0 := by
        ext ⟨i, _⟩
        exact (IsEmpty.false i).elim
      rw [hzero, norm_zero, hcard, Nat.cast_zero, Real.sqrt_zero, zero_mul]
  rw [smallStepThirdMoment_def, integral_mblDPUKernelEuclid]
  calc
    ∑ a : ∀ j, A j,
        actionProfileProb x a •
          ‖smallStepIncrement θ u (toEuclideanJoint (mblDPUStep r M c θ x a))‖ ^ 3
      = ∑ a : ∀ j, A j,
          actionProfileProb x a * ‖toEuclideanJoint (mblDPUIncrement r M c x a)‖ ^ 3 :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [smul_eq_mul, smallStepIncrement_mblDPUStep_euclid r M c hθ u a]
    _ ≤ ∑ a : ∀ j, A j,
          actionProfileProb x a * (√(Fintype.card (Σ i, A i) : ℝ) * (C + Mbar)) ^ 3 :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm_inc a) 3)
            (actionProfileProb_nonneg x a)
    _ = (∑ a : ∀ j, A j, actionProfileProb x a) *
          (√(Fintype.card (Σ i, A i) : ℝ) * (C + Mbar)) ^ 3 := (Finset.sum_mul _ _ _).symm
    _ = (√(Fintype.card (Σ i, A i) : ℝ) * (C + Mbar)) ^ 3 := by
        rw [sum_actionProfileProb_eq_one, one_mul]

/-- Exact identification of `normanFlow` for `rmdFieldEuclid` with the Euclidean image of
`rmdFlow` for all `t ≥ 0` and `x ∈ JointSimplex A`. -/
theorem normanFlow_rmdFieldEuclid_eq_rmdFlow {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    (hw : ∃ B : ℝ≥0, LipschitzOnWith B (rmdFieldEuclid r M c) (euclidJointSimplex A))
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) {t : ℝ} (ht : 0 ≤ t) :
    normanFlow (euclidJointSimplex A) (nonempty_euclidJointSimplex A)
        (isClosed_euclidJointSimplex A) (convex_euclidJointSimplex A)
        (rmdFieldEuclid r M c) hw t (toEuclideanJoint x) =
      toEuclideanJoint (rmdFlow M c (expectedPayoffFitness r)
        (lipschitzOnWith_expectedPayoffFitness r) t x) := by
  let γ : ℝ → EuclideanSpace ℝ (Σ i, A i) := fun s ↦
    toEuclideanJoint (rmdFlow M c (expectedPayoffFitness r)
      (lipschitzOnWith_expectedPayoffFitness r) s x)
  have hmem_simp : ∀ τ ∈ Set.uIcc 0 t,
      rmdFlow M c (expectedPayoffFitness r) (lipschitzOnWith_expectedPayoffFitness r) τ x ∈
        JointSimplex A := fun τ hτ ↦
    rmdFlow_mem_jointSimplex hc hM (lipschitzOnWith_expectedPayoffFitness r) hx
      ((Set.uIcc_of_le ht ▸ hτ).1)
  have hγ : IsIntegralCurveOn γ (fun _ y ↦ rmdFieldEuclid r M c y) (Set.uIcc 0 t) := by
    intro τ hτ
    have hd := hasDerivAt_rmdFlow M c (expectedPayoffFitness r)
      (lipschitzOnWith_expectedPayoffFitness r) (hmem_simp τ hτ)
    have hcomp := toEuclideanJoint.hasFDerivAt.comp_hasDerivAt τ hd
    have hrhs : toEuclideanJoint.toContinuousLinearMap
        (rmdField M c (expectedPayoffFitness r)
          (rmdFlow M c (expectedPayoffFitness r)
            (lipschitzOnWith_expectedPayoffFitness r) τ x)) = rmdFieldEuclid r M c (γ τ) := by
      simp only [rmdFieldEuclid_apply, γ, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    exact (hrhs ▸ hcomp).hasDerivWithinAt
  have heq := eq_normanFlow_of_mem_I (euclidJointSimplex A) (nonempty_euclidJointSimplex A)
    (isClosed_euclidJointSimplex A) (convex_euclidJointSimplex A)
    (rmdFieldEuclid r M c) hw hγ Set.Subset.rfl fun τ hτ ↦ ⟨_, hmem_simp τ hτ, rfl⟩
  simpa only [γ, rmdFlow_zero] using heq.symm

end NormanVerification

/-! ### 4. Main convergence propositions for MBL-DPU -/

section MainConvergence

private lemma nhdsWithin_Ioo_zero_neBot {b : ℝ} (hb : 0 < b) :
    (𝓝[Set.Ioo 0 b] (0 : ℝ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [closure_Ioo hb.ne]
  exact ⟨le_rfl, hb.le⟩

private lemma mul_le_one_of_lt_inv {a b : ℝ} (hb : 0 < b) (hab : a < b⁻¹) : a * b ≤ 1 :=
  (mul_lt_mul_of_pos_right hab hb).le.trans_eq (inv_mul_cancel₀ hb.ne')

/-- Explicit strictly positive upper bound `(∑ i, ∑ a, |r i a|) + (∑ i, |M i|) + 1` controlling
the admissible learning-rate range of MBL-DPU. -/
noncomputable def mblDPUStepSizeBound {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) : ℝ :=
  (∑ i : ι, ∑ a : ∀ j, A j, |r i a|) + (∑ i : ι, |M i|) + 1

/-- Definitional equality for `mblDPUStepSizeBound`. -/
theorem mblDPUStepSizeBound_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) :
    mblDPUStepSizeBound r M = (∑ i : ι, ∑ a : ∀ j, A j, |r i a|) + (∑ i : ι, |M i|) + 1 :=
  rfl

/-- Strict positivity of `mblDPUStepSizeBound`. -/
theorem mblDPUStepSizeBound_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) :
    0 < mblDPUStepSizeBound r M := by
  have h1 : 0 ≤ ∑ i : ι, ∑ a : ∀ j, A j, |r i a| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∑ i : ι, |M i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [mblDPUStepSizeBound_def]
  linarith

/-- Canonical open learning-rate interval `(0, (mblDPUStepSizeBound r M)⁻¹)` ensuring simplex
invariance and Norman approximation for MBL-DPU. -/
noncomputable def mblDPUStepInterval {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) : Set ℝ :=
  Set.Ioo 0 ((mblDPUStepSizeBound r M)⁻¹)

/-- Definitional equality for `mblDPUStepInterval`. -/
theorem mblDPUStepInterval_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) :
    mblDPUStepInterval r M = Set.Ioo 0 ((mblDPUStepSizeBound r M)⁻¹) :=
  rfl

/-- Every learning rate in `mblDPUStepInterval r M` is strictly positive. -/
theorem mblDPUStepInterval_subset_Ioi {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) :
    mblDPUStepInterval r M ⊆ Set.Ioi 0 :=
  fun _ h ↦ h.1

/-- `0` is an accumulation point of `mblDPUStepInterval r M`. -/
theorem nhdsWithin_mblDPUStepInterval_neBot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) :
    (𝓝[mblDPUStepInterval r M] (0 : ℝ)).NeBot :=
  nhdsWithin_Ioo_zero_neBot (inv_pos.2 (mblDPUStepSizeBound_pos r M))

private lemma mblDPUStepSizeBound_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) :
    let C : ℝ := ∑ i : ι, ∑ a : ∀ j, A j, |r i a|
    let Mbar : ℝ := (∑ i : ι, |M i|) + 1
    C + Mbar = mblDPUStepSizeBound r M ∧ 0 < C + Mbar ∧
      (∀ i a, r i a ≤ C) ∧ (∀ i, M i ≤ Mbar) := by
  intro C Mbar
  have hCM : C + Mbar = mblDPUStepSizeBound r M := by
    dsimp only [C, Mbar]; rw [mblDPUStepSizeBound_def]; ring
  refine ⟨hCM, hCM.symm ▸ mblDPUStepSizeBound_pos r M, fun i a ↦ ?_, fun i ↦ ?_⟩
  · calc
      r i a ≤ |r i a| := le_abs_self _
      _ ≤ ∑ b : ∀ j, A j, |r i b| :=
        Finset.single_le_sum (f := fun b ↦ |r i b|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
      _ ≤ C := Finset.single_le_sum (f := fun j ↦ ∑ b : ∀ k, A k, |r j b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  · have h1 : M i ≤ ∑ j : ι, |M j| :=
      (le_abs_self _).trans
        (Finset.single_le_sum (f := fun j ↦ |M j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    dsimp only [Mbar]
    linarith

/-- Almost-sure simplex preservation of `mblDPUKernel` for every learning rate in
`mblDPUStepInterval r M`. -/
theorem mblDPUKernel_ae_mem_jointSimplex_of_mem_stepInterval {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    {θ : ℝ} (hθ : θ ∈ mblDPUStepInterval r M) {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) :
    ∀ᵐ y ∂(mblDPUKernel r M c θ x), y ∈ JointSimplex A := by
  rcases mblDPUStepSizeBound_decomp r M with ⟨hCM, hCM_pos, hr_le, hM_le⟩
  have hθ_le : θ * ((∑ i : ι, ∑ a : ∀ j, A j, |r i a|) + ((∑ i : ι, |M i|) + 1)) ≤ 1 :=
    mul_le_one_of_lt_inv hCM_pos (by simpa only [mblDPUStepInterval_def, hCM] using hθ.2)
  exact mblDPUKernel_ae_mem_jointSimplex hr hr_le hM hM_le hθ.1.le hθ_le hc hx

/-- Sharp finite-horizon uniform approximation of MBL-DPU by `rmdFlow` on the explicit
learning-rate interval `J = Set.Ioo 0 ((C + Mbar)⁻¹)` for bounds `0 ≤ r i a ≤ C` and
`0 ≤ M i ≤ Mbar` with `0 < C + Mbar`, controlling both Euclidean-norm and sup-norm deviations. -/
theorem mbl_dpu_uniform_approx_of_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ} {C Mbar : ℝ}
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le : ∀ i a, r i a ≤ C)
    (hM_nonneg : ∀ i, 0 ≤ M i) (hM_le : ∀ i, M i ≤ Mbar)
    (hCM_pos : 0 < C + Mbar) (hc : c ∈ JointSimplex A)
    (T : ℝ) (hT : 0 ≤ T) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let J : Set ℝ := Set.Ioo 0 ((C + Mbar)⁻¹)
    ∃ θ₀ > 0, ∃ δ > 0, ∀ θ ∈ J, θ < θ₀ → ∀ n : ℕ, |(n : ℝ) * θ - T| < δ →
      ∀ x ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖toEuclideanJoint (ω n) -
            toEuclideanJoint (rmdFlow M c (expectedPayoffFitness r)
              (lipschitzOnWith_expectedPayoffFitness r) T x)‖} ≤ ENNReal.ofReal η ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖ω n - rmdFlow M c (expectedPayoffFitness r)
              (lipschitzOnWith_expectedPayoffFitness r) T x‖} ≤ ENNReal.ofReal η := by
  intro J
  have hκ_supp : ∀ θ ∈ J, ∀ u ∈ euclidJointSimplex A,
      ∀ᵐ v ∂(mblDPUKernelEuclid r M c θ u), v ∈ euclidJointSimplex A := fun θ hθ u hu ↦
    mblDPUKernelEuclid_ae_mem hr_nonneg hr_le hM_nonneg hM_le hθ.1.le
      (mul_le_one_of_lt_inv hCM_pos hθ.2) hc hu
  have ha1 : ∀ u ∈ euclidJointSimplex A,
      Tendsto (fun _ : ℝ ↦ Metric.infDist u (euclidJointSimplex A)) (𝓝[J] (0 : ℝ)) (𝓝 0) :=
    fun u hu ↦ by rw [Metric.infDist_zero_of_mem hu]; exact tendsto_const_nhds
  have ha2 : ∃ K_w ≥ 0, ∃ θ_w > 0, ∀ θ ∈ J, θ < θ_w → ∀ u ∈ euclidJointSimplex A,
      ‖smallStepDrift (mblDPUKernelEuclid r M c θ) θ u - rmdFieldEuclid r M c u‖ ≤ K_w * θ :=
    ⟨0, le_rfl, 1, zero_lt_one, fun θ hθ _ u hu ↦ by
      rw [mblDPU_smallStepDrift_eq r M c hθ.1.ne' hu, sub_self, norm_zero, zero_mul]⟩
  rcases mblDPU_drift_norman_b r M c with ⟨hb1, hb2, hb3⟩
  have hcond_c : ∃ R : ℝ, ∃ θ_c > 0, ∀ θ ∈ J, θ < θ_c → ∀ u ∈ euclidJointSimplex A,
      Integrable (fun v ↦ ‖smallStepIncrement θ u v‖ ^ 3) (mblDPUKernelEuclid r M c θ u) ∧
        smallStepThirdMoment (mblDPUKernelEuclid r M c θ) θ u ≤ R :=
    ⟨(√(Fintype.card (Σ i, A i) : ℝ) * (C + Mbar)) ^ 3, 1, zero_lt_one,
      fun θ hθ _ u hu ↦ mblDPU_norman_c hr_nonneg hr_le hM_nonneg hM_le hc hθ.1.ne' hu⟩
  obtain ⟨θ₀, hθ₀, δ, hδ, happrox⟩ := norman_approx_inProb J (fun _ h ↦ h.1)
    (nhdsWithin_Ioo_zero_neBot (inv_pos.2 hCM_pos)) (euclidJointSimplex A)
    (nonempty_euclidJointSimplex A) (isClosed_euclidJointSimplex A) (convex_euclidJointSimplex A)
    (fun _ ↦ euclidJointSimplex A) (fun _ _ ↦ Set.Subset.rfl)
    (fun _ _ ↦ nonempty_euclidJointSimplex A) (fun _ _ ↦ measurableSet_euclidJointSimplex A)
    (mblDPUKernelEuclid r M c) hκ_supp (rmdFieldEuclid r M c) (fderiv ℝ (rmdFieldEuclid r M c))
    ha1 ha2 hb1 hb2 hb3 hcond_c T hT hε hη
  refine ⟨θ₀, hθ₀, δ, hδ, fun θ hθJ hθ_lt n hnδ x hx ↦ ?_⟩
  have heucl := happrox θ hθJ hθ_lt n hnδ (toEuclideanJoint x) ⟨x, hx, rfl⟩
  rw [normanFlow_rmdFieldEuclid_eq_rmdFlow r hc hM_nonneg _ hx hT] at heucl
  exact ⟨by rwa [markovChainLaw_mblDPUKernel_euclid_prob_eq],
    (markovChainLaw_mblDPUKernel_sup_le_euclid r M c θ x _ n ε).trans heucl⟩

/-- Direct quantitative uniform approximation of MBL-DPU by `rmdFlow` on the canonical learning-rate
interval `mblDPUStepInterval r M`, without existential unpacking of `J`. -/
theorem mbl_dpu_uniform_approx_of_stepInterval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (T : ℝ) (hT : 0 ≤ T) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ θ₀ > 0, ∃ δ > 0, ∀ θ ∈ mblDPUStepInterval r M, θ < θ₀ →
      ∀ n : ℕ, |(n : ℝ) * θ - T| < δ → ∀ x ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖toEuclideanJoint (ω n) -
            toEuclideanJoint (rmdFlow M c (expectedPayoffFitness r)
              (lipschitzOnWith_expectedPayoffFitness r) T x)‖} ≤ ENNReal.ofReal η ∧
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖ω n - rmdFlow M c (expectedPayoffFitness r)
              (lipschitzOnWith_expectedPayoffFitness r) T x‖} ≤ ENNReal.ofReal η := by
  rcases mblDPUStepSizeBound_decomp r M with ⟨hCM, hCM_pos, hr_le, hM_le⟩
  have hJ : Set.Ioo 0 (((∑ i : ι, ∑ a : ∀ j, A j, |r i a|) + ((∑ i : ι, |M i|) + 1))⁻¹) =
      mblDPUStepInterval r M := by
    rw [mblDPUStepInterval_def, hCM]
  simpa only [hJ] using mbl_dpu_uniform_approx_of_bounds hr hr_le hM hM_le hCM_pos hc T hT hε hη

/-- Sharp uniform convergence in probability of MBL-DPU to `rmdFlow` on the explicit learning-rate
interval `Set.Ioo 0 ((C + Mbar)⁻¹)` for bounds `0 ≤ r i a ≤ C` and `0 ≤ M i ≤ Mbar` with
`0 < C + Mbar`. -/
theorem prop_mbl_rmd_of_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ} {C Mbar : ℝ}
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le : ∀ i a, r i a ≤ C)
    (hM_nonneg : ∀ i, 0 ≤ M i) (hM_le : ∀ i, M i ≤ Mbar)
    (hCM_pos : 0 < C + Mbar) (hc : c ∈ JointSimplex A)
    (T : ℝ) (hT : 0 ≤ T) {n : ℝ → ℕ}
    (hn : Tendsto (fun θ ↦ (n θ : ℝ) * θ) (𝓝[Set.Ioo 0 ((C + Mbar)⁻¹)] (0 : ℝ)) (𝓝 T))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun θ ↦ ⨆ x ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖toEuclideanJoint (ω (n θ)) -
            toEuclideanJoint (rmdFlow M c (expectedPayoffFitness r)
              (lipschitzOnWith_expectedPayoffFitness r) T x)‖})
      (𝓝[Set.Ioo 0 ((C + Mbar)⁻¹)] (0 : ℝ)) (𝓝 0) ∧
    Tendsto
      (fun θ ↦ ⨆ x ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖ω (n θ) - rmdFlow M c (expectedPayoffFitness r)
            (lipschitzOnWith_expectedPayoffFitness r) T x‖})
      (𝓝[Set.Ioo 0 ((C + Mbar)⁻¹)] (0 : ℝ)) (𝓝 0) := by
  let J : Set ℝ := Set.Ioo 0 ((C + Mbar)⁻¹)
  constructor <;>
  · rw [ENNReal.tendsto_nhds_zero]
    intro b hb_pos
    obtain ⟨η, hη_pos, hη_le⟩ := exists_pos_ofReal_le hb_pos
    obtain ⟨θ₀, hθ₀, δ, hδ, happrox⟩ :=
      mbl_dpu_uniform_approx_of_bounds hr_nonneg hr_le hM_nonneg hM_le hCM_pos hc T hT hε hη_pos
    have hev_n : ∀ᶠ θ in 𝓝[J] (0 : ℝ), |(n θ : ℝ) * θ - T| < δ := by
      filter_upwards [hn.eventually (Metric.ball_mem_nhds T hδ)] with θ hθ
      simpa only [Metric.mem_ball, Real.dist_eq] using hθ
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hθ₀), hev_n]
      with θ hθJ hθ_lt hnδ
    first
    | exact iSup₂_le fun x hx ↦ (happrox θ hθJ hθ_lt (n θ) hnδ x hx).1.trans hη_le
    | exact iSup₂_le fun x hx ↦ (happrox θ hθJ hθ_lt (n θ) hnδ x hx).2.trans hη_le

/-- Finite-horizon uniform convergence in probability of MBL-DPU to `rmdFlow` in the Euclidean
norm along `𝓝[mblDPUStepInterval r M] 0`. -/
theorem prop_mbl_rmd_euclid {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (T : ℝ) (hT : 0 ≤ T) {n : ℝ → ℕ}
    (hn : Tendsto (fun θ ↦ (n θ : ℝ) * θ) (𝓝[mblDPUStepInterval r M] (0 : ℝ)) (𝓝 T))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun θ ↦ ⨆ x ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖toEuclideanJoint (ω (n θ)) -
            toEuclideanJoint (rmdFlow M c (expectedPayoffFitness r)
              (lipschitzOnWith_expectedPayoffFitness r) T x)‖})
      (𝓝[mblDPUStepInterval r M] (0 : ℝ)) (𝓝 0) := by
  rcases mblDPUStepSizeBound_decomp r M with ⟨hCM, hCM_pos, hr_le, hM_le⟩
  have hJ : Set.Ioo 0 (((∑ i : ι, ∑ a : ∀ j, A j, |r i a|) + ((∑ i : ι, |M i|) + 1))⁻¹) =
      mblDPUStepInterval r M := by
    rw [mblDPUStepInterval_def, hCM]
  exact (prop_mbl_rmd_of_bounds hr hr_le hM hM_le hCM_pos hc T hT (hJ.symm ▸ hn) hε).1 |>
    (hJ ▸ ·)

/-- Finite-horizon uniform convergence in probability of MBL-DPU to `rmdFlow` in the product sup
norm along `𝓝[mblDPUStepInterval r M] 0`. -/
theorem prop_mbl_rmd {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A)
    (T : ℝ) (hT : 0 ≤ T) {n : ℝ → ℕ}
    (hn : Tendsto (fun θ ↦ (n θ : ℝ) * θ) (𝓝[mblDPUStepInterval r M] (0 : ℝ)) (𝓝 T))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun θ ↦ ⨆ x ∈ JointSimplex A,
        TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
          {ω | ε < ‖ω (n θ) - rmdFlow M c (expectedPayoffFitness r)
            (lipschitzOnWith_expectedPayoffFitness r) T x‖})
      (𝓝[mblDPUStepInterval r M] (0 : ℝ)) (𝓝 0) := by
  rcases mblDPUStepSizeBound_decomp r M with ⟨hCM, hCM_pos, hr_le, hM_le⟩
  have hJ : Set.Ioo 0 (((∑ i : ι, ∑ a : ∀ j, A j, |r i a|) + ((∑ i : ι, |M i|) + 1))⁻¹) =
      mblDPUStepInterval r M := by
    rw [mblDPUStepInterval_def, hCM]
  exact (prop_mbl_rmd_of_bounds hr hr_le hM hM_le hCM_pos hc T hT (hJ.symm ▸ hn) hε).2 |>
    (hJ ▸ ·)

/-- Existence of a valid learning-rate set `J ⊆ (0, ∞)` with `0` as an accumulation point on which
MBL-DPU preserves `JointSimplex A` almost surely and uniformly approximates `rmdFlow` in
probability in both Euclidean and sup norms at every finite horizon `T ≥ 0`. -/
theorem prop_mbl_dpu_conv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    (hr : ∀ i a, 0 ≤ r i a) (hM : ∀ i, 0 ≤ M i) (hc : c ∈ JointSimplex A) :
    ∃ J : Set ℝ, J ⊆ Set.Ioi 0 ∧ (𝓝[J] (0 : ℝ)).NeBot ∧
      (∀ θ ∈ J, ∀ x ∈ JointSimplex A, ∀ᵐ y ∂(mblDPUKernel r M c θ x), y ∈ JointSimplex A) ∧
      (∀ T ≥ 0, ∀ {n : ℝ → ℕ}, Tendsto (fun θ ↦ (n θ : ℝ) * θ) (𝓝[J] (0 : ℝ)) (𝓝 T) →
        ∀ {ε : ℝ}, 0 < ε →
          Tendsto
            (fun θ ↦ ⨆ x ∈ JointSimplex A,
              TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
                {ω | ε < ‖toEuclideanJoint (ω (n θ)) -
                  toEuclideanJoint (rmdFlow M c (expectedPayoffFitness r)
                    (lipschitzOnWith_expectedPayoffFitness r) T x)‖})
            (𝓝[J] (0 : ℝ)) (𝓝 0) ∧
          Tendsto
            (fun θ ↦ ⨆ x ∈ JointSimplex A,
              TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
                {ω | ε < ‖ω (n θ) - rmdFlow M c (expectedPayoffFitness r)
                  (lipschitzOnWith_expectedPayoffFitness r) T x‖})
            (𝓝[J] (0 : ℝ)) (𝓝 0)) ∧
      (∀ T ≥ 0, ∀ ε > 0, ∀ η > 0,
        ∃ θ₀ > 0, ∃ δ > 0, ∀ θ ∈ J, θ < θ₀ → ∀ n : ℕ, |(n : ℝ) * θ - T| < δ →
          ∀ x ∈ JointSimplex A,
            TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
              {ω | ε < ‖toEuclideanJoint (ω n) -
                toEuclideanJoint (rmdFlow M c (expectedPayoffFitness r)
                  (lipschitzOnWith_expectedPayoffFitness r) T x)‖} ≤ ENNReal.ofReal η ∧
            TauCeti.Probability.markovChainLaw (Measure.dirac x) (mblDPUKernel r M c θ)
              {ω | ε < ‖ω n - rmdFlow M c (expectedPayoffFitness r)
                  (lipschitzOnWith_expectedPayoffFitness r) T x‖} ≤ ENNReal.ofReal η) :=
  ⟨mblDPUStepInterval r M, mblDPUStepInterval_subset_Ioi r M,
    nhdsWithin_mblDPUStepInterval_neBot r M,
    fun _ hθ _ hx ↦ mblDPUKernel_ae_mem_jointSimplex_of_mem_stepInterval hr hM hc hθ hx,
    fun T hT _ hn _ hε ↦ ⟨prop_mbl_rmd_euclid hr hM hc T hT hn hε,
      prop_mbl_rmd hr hM hc T hT hn hε⟩,
    fun T hT _ hε _ hη ↦ mbl_dpu_uniform_approx_of_stepInterval hr hM hc T hT hε hη⟩

end MainConvergence

end Papers.arxiv_2405_18190

end

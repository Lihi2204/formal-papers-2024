module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsenii Mustafin, Aleksei Pakharev, Alex
   Olshevsky, Ioannis Ch. Paschalidis, "MDP Geometry, Normalization and Reward Balancing
   Solvers", arXiv:2407.06712 (v1), https://arxiv.org/abs/2407.06712. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06712.RewardBalancing
public import Papers.arxiv_2407_06712.StochasticConvergence

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Source Statement Counterexamples and Joint Non-Vacuity Witnesses

Machine-checked counterexamples on canonical Markov Decision Process carriers (`PMF`, `Policy`,
`SampleSpace`, `sampleMeasure`, `rbsSeq`, `stochRbsReward`, `stochRbsGreedyPolicy`,
`cumStochNoise`) for the compiled mathematical statement discrepancies in *MDP Geometry,
Normalization and Reward Balancing Solvers* (`arXiv:2407.06712v1`) documented in
`README.md#formalization-notes`, together with a joint non-vacuity witness on a
non-degenerate multi-state stochastic MDP, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.06712».errata_subgaussian_linear_rMax_counterexample`: refutes the linear
  $r_{\max} / (k (1 - \gamma^2))$ sub-Gaussian variance parameter for cumulative RB-S noise.
* `Papers.«arxiv-2407.06712».errata_stoch_conv_missing_rMax_counterexample`: refutes the
  $r_{\max}$-free iteration bound $t \ge \frac{1}{1-\gamma} \log \frac{1}{\varepsilon (1-\gamma)}$
  in Stochastic RB-S convergence.
* `Papers.«arxiv-2407.06712».errata_stoch_conv_swapped_confidence_counterexample`: refutes the
  $1 - \tau$ success-probability conclusion when $\log(2m / (1 - \tau))$ is used in the batch
  size, even under the repaired iteration bound and factor-$16$ batch constant.
* `Papers.«arxiv-2407.06712».errata_action_filtering_pos_threshold_counterexample`: refutes the
  unsigned action-filtering threshold $r_t^a < 2 r_{\max} \gamma^t / (1 - \gamma)$ on an MDP with
  a unique optimal policy.
* `Papers.«arxiv-2407.06712».exists_nonvacuous_mdp_witness`: constructs a non-degenerate
  three-state, five-action stochastic MDP jointly satisfying all standing assumptions, unique
  policy optimality, and the hypotheses and conclusions of `stochRbs_eps_optimal_prob` and
  `rbsSeq`.

## Source correspondence

* Appendix B.4, Proposition B.4 (`main.tex`, lines 869–872 vs.
  line 895): `errata_subgaussian_linear_rMax_counterexample`.
* Section 4.1, Theorem 4.6 (`thm:stoch_conv`, `main.tex`, lines 465–470 vs. lines 930–1005):
  `errata_stoch_conv_missing_rMax_counterexample` and
  `errata_stoch_conv_swapped_confidence_counterexample`.
* Appendix C.3, Algorithm 4 (`alg:rbs_with_action_filtering`, `main.tex`, lines 1089 and
  1107–1110): `errata_action_filtering_pos_threshold_counterexample`.
-/

public section

namespace Papers.arxiv_2407_06712

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Internal Evaluation Helpers on Finite MDPs -/

private lemma shiftRewardsMax_eq_self_of_nonpos_of_eq_zero {A : Type*} [Fintype A] [Nonempty A]
    {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) {a₀ : A} (ha₀ : r a₀ = 0) : shiftRewardsMax r = r := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty r = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun a _ ↦ hr a) (ha₀ ▸ Finset.le_sup' r (Finset.mem_univ a₀))
  ext a; rw [shiftRewardsMax_apply, hsup, sub_zero]

private lemma stateMaxReward_eq_of_le_of_witness {S A : Type*} [Fintype A] {st : A → S}
    (hst : Function.Surjective st) {r : A → ℝ} {s : S} {c : ℝ} {a₀ : A} (hsa₀ : st a₀ = s)
    (ha₀ : r a₀ = c) (hle : ∀ a : A, st a = s → r a ≤ c) : stateMaxReward st hst r s = c :=
  le_antisymm ((stateMaxReward_le_iff hst r s c).mpr hle)
    (ha₀ ▸ hsa₀ ▸ le_stateMaxReward hst r a₀)

private lemma rMax_eq_of_stateMaxReward {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
    {st : A → S} (hst : Function.Surjective st) {r : A → ℝ} {c : ℝ} {s₀ : S}
    (hs₀ : stateMaxReward st hst r s₀ = -c) (hle : ∀ s : S, -c ≤ stateMaxReward st hst r s) :
    rMax st hst r = c := by
  rw [rMax_def, neg_eq_iff_eq_neg]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ s₀)).trans_eq hs₀)
    (Finset.le_inf' _ _ fun s _ ↦ hle s)

private lemma twoStatePMF_apply_eq (p₀ p₁ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hsum : p₀ + p₁ = 1) (s : Fin 2) :
    twoStatePMF p₀ p₁ hp₀ hp₁ hsum s = ENNReal.ofReal (if s = 0 then p₀ else p₁) := by
  change PMF.ofFintype _ _ s = _; rw [PMF.ofFintype_apply]

private lemma twoStatePMF_toReal_eq (p₀ p₁ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hsum : p₀ + p₁ = 1) (s : Fin 2) :
    (twoStatePMF p₀ p₁ hp₀ hp₁ hsum s).toReal = if s = 0 then p₀ else p₁ := by
  rw [twoStatePMF_apply_eq]
  split_ifs <;> [exact ENNReal.toReal_ofReal hp₀; exact ENNReal.toReal_ofReal hp₁]

private lemma sum_pure_toReal_mul {S : Type*} [Fintype S] (s₀ : S) (f : S → ℝ) :
    ∑ s' : S, (PMF.pure s₀ s').toReal * f s' = f s₀ := by
  classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-! ### 1. Missing Square on `rMax` in the Sub-Gaussian Noise Variance Parameter -/

/-- Nonpositive two-action reward vector `(0, -200)` with `rMax = 200` on `Fin 2`. -/
def subgErrataReward : Fin 2 → ℝ := ![0, -200]

/-- Transition kernel on `Fin 2` with a uniform coin flip at action `0` and an absorbing state at
action `1`. -/
noncomputable def subgErrataPMF : Fin 2 → PMF (Fin 2)
  | 0 => twoStatePMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  | 1 => PMF.pure 1

private lemma subgErrata_stateMaxReward (s : Fin 2) :
    stateMaxReward id Function.surjective_id subgErrataReward s = subgErrataReward s :=
  stateMaxReward_eq_of_le_of_witness Function.surjective_id rfl rfl fun _ ha ↦ ha ▸ le_rfl

private lemma subgErrata_rMax : rMax id Function.surjective_id subgErrataReward = 200 := by
  refine rMax_eq_of_stateMaxReward Function.surjective_id (s₀ := 1) ?_ fun s ↦ ?_
  · rw [subgErrata_stateMaxReward]; norm_num [subgErrataReward]
  · rw [subgErrata_stateMaxReward]; fin_cases s <;> norm_num [subgErrataReward]

/-- Counterexample showing that the cumulative RB-S martingale noise $Z_t(a)$ is not sub-Gaussian
with the unsquared parameter $\sigma^2 = r_{\max} / (k (1 - \gamma^2))$. -/
theorem errata_subgaussian_linear_rMax_counterexample :
    let γ : ℝ := 1 / 2
    0 < γ ∧ γ < 1 ∧ (∀ a : Fin 2, subgErrataReward a ≤ 0) ∧ subgErrataReward 0 = 0 ∧
      shiftRewardsMax subgErrataReward = subgErrataReward ∧
      rMax id Function.surjective_id subgErrataReward = 200 ∧
      ¬ HasSubgaussianMGF
        (fun ω ↦ cumStochNoise id subgErrataPMF Function.surjective_id γ subgErrataReward
          1 1 1 ω 0)
        (Real.toNNReal (rMax id Function.surjective_id subgErrataReward /
          ((1 : ℕ) * (1 - γ ^ 2))))
        (sampleMeasure subgErrataPMF 1 1) := by
  intro γ
  have hr_nonpos : ∀ a : Fin 2, subgErrataReward a ≤ 0 := fun a ↦ by
    fin_cases a <;> norm_num [subgErrataReward]
  refine ⟨by norm_num [γ], by norm_num [γ], hr_nonpos, rfl,
    shiftRewardsMax_eq_self_of_nonpos_of_eq_zero hr_nonpos (a₀ := 0) rfl, subgErrata_rMax, ?_⟩
  intro hsg
  set X : SampleSpace (Fin 2) (Fin 2) 1 1 → ℝ :=
    fun ω ↦ cumStochNoise id subgErrataPMF Function.surjective_id γ subgErrataReward 1 1 1 ω 0
  set μ := sampleMeasure subgErrataPMF 1 1
  let E : Set (SampleSpace (Fin 2) (Fin 2) 1 1) := {ω | ω (0, 0, 0) = 0}
  have hX_on_E : ∀ ω ∈ E, X ω = 50 := fun ω hω ↦ by
    have hω0 : ω (0, 0, 0) = 0 := hω
    dsimp [X]; rw [cumStochNoise_apply, Finset.sum_range_one,
      stochNoise_apply_lt _ _ _ _ _ _ _ Nat.zero_lt_one, stochRbsReward_zero_fun,
      Fin.sum_univ_one, Fin.sum_univ_two]
    have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
    rw [h0, hω0, subgErrata_stateMaxReward 0, subgErrata_stateMaxReward 1]
    dsimp only [subgErrataPMF]
    rw [twoStatePMF_toReal_eq, twoStatePMF_toReal_eq]; norm_num [γ, subgErrataReward]
  have hμE : μ.real E = 1 / 2 := by
    have h1 : μ E = ENNReal.ofReal (1 / 2) := by
      rw [sampleMeasure_eval_singleton subgErrataPMF 1 1 (0, 0, 0) 0]
      exact twoStatePMF_apply_eq (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) 0
    simp [Measure.real, h1]
  have hsub : E ⊆ {ω | Real.exp 5 ≤ Real.exp ((1 / 10 : ℝ) * X ω)} := fun ω hω ↦ by
    change Real.exp 5 ≤ Real.exp ((1 / 10 : ℝ) * X ω); rw [hX_on_E ω hω]; norm_num
  have hmarkov : Real.exp 5 * μ.real E ≤ mgf X μ (1 / 10) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
      (Real.exp_pos 5).le).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (hsg.integrable_exp_mul (1 / 10)) (Real.exp 5))
  have hmgf_ub : mgf X μ (1 / 10) ≤ Real.exp (4 / 3) := by
    refine (hsg.mgf_le (1 / 10)).trans_eq ?_
    rw [subgErrata_rMax, Real.coe_toNNReal _ (by norm_num [γ])]; congr 1; norm_num [γ]
  have hexp_le : Real.exp 5 * (1 / 2) ≤ Real.exp (4 / 3) := by linarith [hμE ▸ hmarkov, hmgf_ub]
  have hexp_split : Real.exp 5 = Real.exp (4 / 3) * Real.exp (11 / 3) := by
    rw [← Real.exp_add]; norm_num
  have h11 : (14 / 3 : ℝ) ≤ Real.exp (11 / 3) := by linarith [Real.add_one_le_exp (11 / 3 : ℝ)]
  nlinarith [Real.exp_pos (4 / 3)]

/-! ### 2a. Missing `rMax` Factor in the Stochastic RB-S Iteration Bound -/

/-- State assignment for the four-state, five-action deterministic chain counterexample. -/
def missingRMaxSt : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]

/-- Surjectivity of `missingRMaxSt`. -/
lemma missingRMaxSt_surjective : Function.Surjective missingRMaxSt
  | 0 => ⟨0, rfl⟩ | 1 => ⟨2, rfl⟩ | 2 => ⟨3, rfl⟩ | 3 => ⟨4, rfl⟩

private def missingRMaxDest : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]

/-- Transition kernel for the four-state deterministic chain counterexample. -/
noncomputable def missingRMaxPMF (a : Fin 5) : PMF (Fin 4) := PMF.pure (missingRMaxDest a)

/-- Nonpositive reward vector `(-10, 0, 0, 0, -100)` with `rMax = 100`. -/
def missingRMaxReward : Fin 5 → ℝ := ![-10, 0, 0, 0, -100]

private def missingRMaxGoodPolicy : Policy missingRMaxSt :=
  ⟨![0, 2, 3, 4], fun s ↦ by fin_cases s <;> rfl⟩

private def missingRMaxBadPolicy : Policy missingRMaxSt :=
  ⟨![1, 2, 3, 4], fun s ↦ by fin_cases s <;> rfl⟩

private lemma missingRMax_stateMaxReward :
    stateMaxReward missingRMaxSt missingRMaxSt_surjective missingRMaxReward =
      ![0, 0, 0, -100] := by
  ext s; refine stateMaxReward_eq_of_le_of_witness missingRMaxSt_surjective
    (a₀ := (![1, 2, 3, 4] : Fin 4 → Fin 5) s) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    fun a ha ↦ by fin_cases s <;> fin_cases a <;> norm_num [missingRMaxSt, missingRMaxReward] at *

private lemma missingRMax_rMax :
    rMax missingRMaxSt missingRMaxSt_surjective missingRMaxReward = 100 := by
  refine rMax_eq_of_stateMaxReward missingRMaxSt_surjective (s₀ := 3) ?_ fun s ↦ ?_
  · rw [missingRMax_stateMaxReward]; norm_num
  · rw [missingRMax_stateMaxReward]; fin_cases s <;> norm_num

private lemma missingRMax_policyVal_good :
    policyVal missingRMaxPMF missingRMaxReward (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) missingRMaxGoodPolicy = ![-20, -50, -100, -200] := by
  symm; apply policyVal_unique; ext s
  rw [policyBellman_apply, missingRMaxPMF, sum_pure_toReal_mul]
  fin_cases s <;> norm_num [missingRMaxGoodPolicy, missingRMaxReward, missingRMaxDest]

private lemma missingRMax_policyVal_bad :
    policyVal missingRMaxPMF missingRMaxReward (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) missingRMaxBadPolicy = ![-25, -50, -100, -200] := by
  symm; apply policyVal_unique; ext s
  rw [policyBellman_apply, missingRMaxPMF, sum_pure_toReal_mul]
  fin_cases s <;> norm_num [missingRMaxBadPolicy, missingRMaxReward, missingRMaxDest]

/-- Counterexample showing that omitting the $r_{\max}$ factor inside the iteration bound
$t \ge \frac{1}{1-\gamma} \log \frac{1}{\varepsilon (1-\gamma)}$ causes Stochastic RB-S to output
a policy that is neither $\varepsilon$-optimal nor $2\varepsilon$-optimal with probability $1$. -/
theorem errata_stoch_conv_missing_rMax_counterexample :
    let γ : ℝ := 1 / 2
    let hγ₀ : 0 ≤ γ := by norm_num
    let hγ₁ : γ < 1 := by norm_num
    let ε : ℝ := 1
    let τ : ℝ := 1 / 2
    let t : ℕ := 2
    let T : ℕ := 2
    let k : ℕ := max 1 ⌈4 * (100 : ℝ) ^ 2 * Real.log (2 * 5 / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ))⌉₊
    0 < γ ∧ γ < 1 ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ 0 < τ ∧ τ < 1 ∧ 0 < ε ∧
      (∀ a : Fin 5, missingRMaxReward a ≤ 0) ∧ (∃ a : Fin 5, missingRMaxReward a = 0) ∧
      shiftRewardsMax missingRMaxReward = missingRMaxReward ∧
      rMax missingRMaxSt missingRMaxSt_surjective missingRMaxReward = 100 ∧ 0 < k ∧ t ≤ T ∧
      4 * (rMax missingRMaxSt missingRMaxSt_surjective missingRMaxReward) ^ 2 *
        Real.log (2 * Fintype.card (Fin 5) / (1 - τ)) /
        (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ) ∧
      Real.log (1 / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ) ∧
      (sampleMeasure missingRMaxPMF k T).real
        {ω | IsEpsOptimalLe missingRMaxPMF missingRMaxReward missingRMaxSt_surjective
          hγ₀ hγ₁ (2 * ε) (stochRbsGreedyPolicy missingRMaxSt missingRMaxSt_surjective γ
            missingRMaxReward k T t ω)} = 0 ∧
      (sampleMeasure missingRMaxPMF k T).real
        {ω | IsEpsOptimalPolicy missingRMaxPMF missingRMaxReward missingRMaxSt_surjective
          hγ₀ hγ₁ ε (stochRbsGreedyPolicy missingRMaxSt missingRMaxSt_surjective γ
            missingRMaxReward k T t ω)} = 0 := by
  intro γ hγ₀ hγ₁ ε τ t T k
  have hr_nonpos : ∀ a : Fin 5, missingRMaxReward a ≤ 0 := fun a ↦ by
    fin_cases a <;> norm_num [missingRMaxReward]
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hk_bound : 4 * (rMax missingRMaxSt missingRMaxSt_surjective missingRMaxReward) ^ 2 *
      Real.log (2 * Fintype.card (Fin 5) / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ) := by
    rw [missingRMax_rMax]
    simpa [Fintype.card_fin] using (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have ht_bound : Real.log (1 / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ) := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by nlinarith)
    have heq : Real.log (1 / (ε * (1 - γ))) / (1 - γ) = 2 * Real.log 2 := by
      norm_num [ε, γ]; ring
    rw [heq]; dsimp [t]; linarith
  let E : Set (SampleSpace (Fin 4) (Fin 5) k T) :=
    {ω | ∀ p : Fin T × Fin k × Fin 5, ω p = missingRMaxDest p.2.2}
  have hE_compl_null : sampleMeasure missingRMaxPMF k T Eᶜ = 0 := by
    have hEc : Eᶜ = ⋃ p : Fin T × Fin k × Fin 5, {ω | ω p = missingRMaxDest p.2.2}ᶜ := by
      ext ω; simp [E]
    rw [hEc]; refine measure_iUnion_null fun p ↦ ?_
    have hm : MeasurableSet {ω : SampleSpace (Fin 4) (Fin 5) k T |
        ω p = missingRMaxDest p.2.2} := measurable_pi_apply p (measurableSet_singleton _)
    have hp1 : sampleMeasure missingRMaxPMF k T {ω | ω p = missingRMaxDest p.2.2} = 1 := by
      rw [sampleMeasure_eval_singleton, missingRMaxPMF, PMF.pure_apply]; simp
    rw [measure_compl hm (measure_ne_top _ _), measure_univ, hp1, tsub_self]
  have hbad_on_E : ∀ ω ∈ E,
      ¬ IsEpsOptimalLe missingRMaxPMF missingRMaxReward missingRMaxSt_surjective hγ₀ hγ₁
        (2 * ε) (stochRbsGreedyPolicy missingRMaxSt missingRMaxSt_surjective γ
          missingRMaxReward k T t ω) := by
    intro ω hω
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    let rAt (l : ℕ) :=
      stochRbsReward missingRMaxSt missingRMaxSt_surjective γ missingRMaxReward k T l ω
    have hdet_step : ∀ {l : ℕ} (hl : l < T) (a : Fin 5),
        rAt (l + 1) a = rAt l a -
          stateMaxReward missingRMaxSt missingRMaxSt_surjective (rAt l) (missingRMaxSt a) +
          γ * stateMaxReward missingRMaxSt missingRMaxSt_surjective (rAt l) (missingRMaxDest a) :=
      fun {l} hl a ↦ by
        dsimp [rAt]; rw [stochRbsReward_succ_lt _ _ _ _ _ _ hl, actionStateMax_apply]
        have hsum : ∑ i : Fin k, stateMaxReward missingRMaxSt missingRMaxSt_surjective (rAt l)
            (ω (⟨l, hl⟩, i, a)) = (k : ℝ) * stateMaxReward missingRMaxSt missingRMaxSt_surjective
              (rAt l) (missingRMaxDest a) := by simp_rw [hω (⟨l, hl⟩, _, a)]; simp
        dsimp [rAt] at hsum; rw [hsum]; field_simp [hk_ne]
    let r₁ := rAt 1
    have hr1_eq : ∀ a : Fin 5, r₁ a = (![-10, 0, 0, -50, -50] : Fin 5 → ℝ) a := fun a ↦ by
      change rAt (0 + 1) a = _; rw [hdet_step (by decide : 0 < T) a]
      dsimp [rAt]; rw [stochRbsReward_zero_fun, missingRMax_stateMaxReward]
      fin_cases a <;> norm_num [γ, missingRMaxReward, missingRMaxSt, missingRMaxDest]
    have hR1_0 : stateMaxReward missingRMaxSt missingRMaxSt_surjective r₁ 0 = 0 :=
      stateMaxReward_eq_of_le_of_witness missingRMaxSt_surjective (a₀ := 1) rfl (hr1_eq 1)
        fun a ha ↦ by rw [hr1_eq a]; fin_cases a <;> norm_num [missingRMaxSt] at *
    have hR1_1 : stateMaxReward missingRMaxSt missingRMaxSt_surjective r₁ 1 = 0 :=
      stateMaxReward_eq_of_le_of_witness missingRMaxSt_surjective (a₀ := 2) rfl (hr1_eq 2)
        fun a ha ↦ by rw [hr1_eq a]; fin_cases a <;> norm_num [missingRMaxSt] at *
    let r₂ := rAt 2
    have hr2_0 : r₂ 0 = -10 := by
      change rAt (1 + 1) 0 = -10; rw [hdet_step (by decide : 1 < T) 0]
      change r₁ 0 - stateMaxReward _ _ r₁ 0 + γ * stateMaxReward _ _ r₁ 0 = -10
      rw [hr1_eq 0, hR1_0]; norm_num
    have hr2_1 : r₂ 1 = 0 := by
      change rAt (1 + 1) 1 = 0; rw [hdet_step (by decide : 1 < T) 1]
      change r₁ 1 - stateMaxReward _ _ r₁ 0 + γ * stateMaxReward _ _ r₁ 1 = 0
      rw [hr1_eq 1, hR1_0, hR1_1]; norm_num
    have hR2_0 : stateMaxReward missingRMaxSt missingRMaxSt_surjective r₂ 0 = 0 :=
      stateMaxReward_eq_of_le_of_witness missingRMaxSt_surjective (a₀ := 1) rfl hr2_1
        fun a ha ↦ by
          rcases (by decide : ∀ b : Fin 5, missingRMaxSt b = 0 → b = 0 ∨ b = 1) a ha with
            rfl | rfl <;> linarith
    have hπ₂_eq : stochRbsGreedyPolicy missingRMaxSt missingRMaxSt_surjective γ missingRMaxReward
        k T t ω = missingRMaxBadPolicy := by
      set π₂ := stochRbsGreedyPolicy missingRMaxSt missingRMaxSt_surjective γ missingRMaxReward
        k T t ω
      ext s; fin_cases s
      · have hrew := (stochRbsGreedyPolicy_apply_eq missingRMaxSt missingRMaxSt_surjective γ
          missingRMaxReward k T 2 ω 0).trans hR2_0
        rcases (by decide : ∀ b : Fin 5, missingRMaxSt b = 0 → b = 0 ∨ b = 1) (π₂ 0)
            (π₂.apply_st 0) with h0 | h1
        · rw [h0] at hrew; linarith [hr2_0]
        · change (π₂ 0 : ℕ) = (missingRMaxBadPolicy 0 : ℕ); rw [h1]; rfl
      · have h := (by decide : ∀ b : Fin 5, missingRMaxSt b = 1 → b = 2) (π₂ 1) (π₂.apply_st 1)
        change (π₂ 1 : ℕ) = (missingRMaxBadPolicy 1 : ℕ); rw [h]; rfl
      · have h := (by decide : ∀ b : Fin 5, missingRMaxSt b = 2 → b = 3) (π₂ 2) (π₂.apply_st 2)
        change (π₂ 2 : ℕ) = (missingRMaxBadPolicy 2 : ℕ); rw [h]; rfl
      · have h := (by decide : ∀ b : Fin 5, missingRMaxSt b = 3 → b = 4) (π₂ 3) (π₂.apply_st 3)
        change (π₂ 3 : ℕ) = (missingRMaxBadPolicy 3 : ℕ); rw [h]; rfl
    intro hopt_le
    have h0 := (isEpsOptimalLe_iff _ _ _ _ _ _ _).mp hopt_le 0
    have hgood := policyVal_le_optVal missingRMaxPMF missingRMaxReward missingRMaxSt_surjective
      hγ₀ hγ₁ missingRMaxGoodPolicy 0
    rw [missingRMax_policyVal_good] at hgood; rw [hπ₂_eq, missingRMax_policyVal_bad] at h0
    norm_num [ε] at hgood h0; linarith
  have hnull_le : sampleMeasure missingRMaxPMF k T
      {ω | IsEpsOptimalLe missingRMaxPMF missingRMaxReward missingRMaxSt_surjective hγ₀ hγ₁
        (2 * ε) (stochRbsGreedyPolicy missingRMaxSt missingRMaxSt_surjective γ missingRMaxReward
          k T t ω)} = 0 :=
    measure_mono_null (t := Eᶜ) (fun ω hω hE ↦ hbad_on_E ω hE hω) hE_compl_null
  have hnull_strict : sampleMeasure missingRMaxPMF k T
      {ω | IsEpsOptimalPolicy missingRMaxPMF missingRMaxReward missingRMaxSt_surjective hγ₀ hγ₁ ε
        (stochRbsGreedyPolicy missingRMaxSt missingRMaxSt_surjective γ missingRMaxReward
          k T t ω)} = 0 :=
    measure_mono_null (t := Eᶜ) (fun ω hω hE ↦ hbad_on_E ω hE
      ((isEpsOptimalLe_iff _ _ _ _ _ _ _).mpr fun s ↦ by
        linarith [(isEpsOptimalPolicy_iff _ _ _ _ _ _ _).mp hω s,
          show (0 : ℝ) < ε by norm_num [ε]])) hE_compl_null
  exact ⟨by norm_num [γ], by norm_num [γ], by norm_num [τ], by norm_num [τ], by norm_num [τ],
    by norm_num [τ], by norm_num [ε], hr_nonpos, ⟨1, rfl⟩,
    shiftRewardsMax_eq_self_of_nonpos_of_eq_zero hr_nonpos (a₀ := 1) rfl, missingRMax_rMax,
    hk_pos, le_rfl, hk_bound, ht_bound, by rw [Measure.real, hnull_le, ENNReal.toReal_zero],
    by rw [Measure.real, hnull_strict, ENNReal.toReal_zero]⟩

/-! ### 2b & 3. Two-State Stochastic MDP: Swapped Confidence & Action Filtering Sign -/

/-- State assignment for the two-state, three-action stochastic MDP counterexample. -/
def confErrataSt : Fin 3 → Fin 2 := ![0, 0, 1]

/-- Surjectivity of `confErrataSt`. -/
lemma confErrataSt_surjective : Function.Surjective confErrataSt
  | 0 => ⟨0, rfl⟩ | 1 => ⟨2, rfl⟩

/-- Transition kernel for the two-state stochastic MDP counterexample. -/
noncomputable def confErrataPMF : Fin 3 → PMF (Fin 2)
  | 0 => PMF.pure 0
  | 1 => twoStatePMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  | 2 => PMF.pure 1

/-- Nonpositive reward vector `(-1/10, 0, -1)` with `rMax = 1`. -/
noncomputable def confErrataReward : Fin 3 → ℝ := ![-1 / 10, 0, -1]

/-- Unique optimal policy `(0 ↦ 0, 1 ↦ 2)` for the two-state stochastic MDP counterexample. -/
def confErrataOptPolicy : Policy confErrataSt := ⟨![0, 2], fun s ↦ by fin_cases s <;> rfl⟩

private def confErrataSuboptPolicy : Policy confErrataSt :=
  ⟨![1, 2], fun s ↦ by fin_cases s <;> rfl⟩

private lemma confErrata_stateMaxReward :
    stateMaxReward confErrataSt confErrataSt_surjective confErrataReward = ![0, -1] := by
  ext s; fin_cases s
  · exact stateMaxReward_eq_of_le_of_witness confErrataSt_surjective (a₀ := 1) rfl rfl
      fun a ha ↦ by fin_cases a <;> norm_num [confErrataSt, confErrataReward] at *
  · exact stateMaxReward_eq_of_le_of_witness confErrataSt_surjective (a₀ := 2) rfl rfl
      fun a ha ↦ by fin_cases a <;> norm_num [confErrataSt, confErrataReward] at *

private lemma confErrata_rMax :
    rMax confErrataSt confErrataSt_surjective confErrataReward = 1 := by
  refine rMax_eq_of_stateMaxReward confErrataSt_surjective (s₀ := 1) ?_ fun s ↦ ?_
  · rw [confErrata_stateMaxReward]; norm_num
  · rw [confErrata_stateMaxReward]; fin_cases s <;> norm_num

private lemma confErrata_policy_cases (π : Policy confErrataSt) :
    π = confErrataOptPolicy ∨ π = confErrataSuboptPolicy := by
  have h1 : π 1 = 2 := (by decide : ∀ b : Fin 3, confErrataSt b = 1 → b = 2) (π 1) (π.apply_st 1)
  rcases (by decide : ∀ b : Fin 3, confErrataSt b = 0 → b = 0 ∨ b = 1) (π 0) (π.apply_st 0) with
    h0 | h0
  · left; ext s; fin_cases s <;> simp [confErrataOptPolicy, h0, h1]
  · right; ext s; fin_cases s <;> simp [confErrataSuboptPolicy, h0, h1]

private lemma confErrata_policyVal_opt :
    policyVal confErrataPMF confErrataReward (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) confErrataOptPolicy = ![-1 / 5, -2] := by
  symm; apply policyVal_unique; ext s; rw [policyBellman_apply]; fin_cases s
  · change confErrataReward 0 + (1 / 2) * ∑ s', (PMF.pure 0 s').toReal * ![-1 / 5, -2] s' = _
    rw [sum_pure_toReal_mul]; norm_num [confErrataReward]
  · change confErrataReward 2 + (1 / 2) * ∑ s', (PMF.pure 1 s').toReal * ![-1 / 5, -2] s' = _
    rw [sum_pure_toReal_mul]; norm_num [confErrataReward]

private lemma confErrata_policyVal_subopt :
    policyVal confErrataPMF confErrataReward (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) confErrataSuboptPolicy = ![-2 / 3, -2] := by
  symm; apply policyVal_unique; ext s; rw [policyBellman_apply]; fin_cases s
  · dsimp only [confErrataSuboptPolicy]
    change confErrataReward 1 + (1 / 2) * ∑ s', (confErrataPMF 1 s').toReal * ![-2 / 3, -2] s' = _
    dsimp only [confErrataPMF]
    rw [Fin.sum_univ_two, twoStatePMF_toReal_eq, twoStatePMF_toReal_eq]
    norm_num [confErrataReward]
  · change confErrataReward 2 + (1 / 2) * ∑ s', (PMF.pure 1 s').toReal * ![-2 / 3, -2] s' = _
    rw [sum_pure_toReal_mul]; norm_num [confErrataReward]

/-- Counterexample showing that when the batch bound uses $\log(2m / (1 - \tau))$, the greedy
RB-S policy can fail to achieve $\varepsilon$-optimality with probability $1 - \tau$ even under
the repaired step bound and the factor-$16$ batch constant (confirming confidence $\tau$ rather
than $1 - \tau$ in that parameterization). -/
theorem errata_stoch_conv_swapped_confidence_counterexample :
    let γ : ℝ := 1 / 2
    let hγ₀ : 0 ≤ γ := by norm_num
    let hγ₁ : γ < 1 := by norm_num
    let ε : ℝ := 1 / 5
    let t : ℕ := max 1 ⌈Real.log (2 * 1 / (ε * (1 - γ))) / (1 - γ)⌉₊
    let T : ℕ := t
    let k : ℕ := max 1 ⌈16 * (1 : ℝ) ^ 2 * Real.log (2 * 3 / (1 - 1 / 2)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ))⌉₊
    0 < γ ∧ γ < 1 ∧ 0 < ε ∧ (∀ a : Fin 3, confErrataReward a ≤ 0) ∧
      (∃ a : Fin 3, confErrataReward a = 0) ∧
      shiftRewardsMax confErrataReward = confErrataReward ∧
      rMax confErrataSt confErrataSt_surjective confErrataReward = 1 ∧ 0 < k ∧ 0 < t ∧ t ≤ T ∧
      ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
        Real.log (2 * rMax confErrataSt confErrataSt_surjective confErrataReward /
          (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ) ∧
        16 * (rMax confErrataSt confErrataSt_surjective confErrataReward) ^ 2 *
          Real.log (2 * Fintype.card (Fin 3) / (1 - τ)) /
          (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ) ∧
        4 * (rMax confErrataSt confErrataSt_surjective confErrataReward) ^ 2 *
          Real.log (2 * Fintype.card (Fin 3) / (1 - τ)) /
          (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ) ∧
        (sampleMeasure confErrataPMF k T).real
          {ω | IsEpsOptimalLe confErrataPMF confErrataReward confErrataSt_surjective hγ₀ hγ₁ ε
            (stochRbsGreedyPolicy confErrataSt confErrataSt_surjective γ confErrataReward
              k T t ω)} < 1 - τ ∧
        (sampleMeasure confErrataPMF k T).real
          {ω | IsEpsOptimalPolicy confErrataPMF confErrataReward confErrataSt_surjective hγ₀ hγ₁ ε
            (stochRbsGreedyPolicy confErrataSt confErrataSt_surjective γ confErrataReward
              k T t ω)} < 1 - τ := by
  intro γ hγ₀ hγ₁ ε t T k
  have hr_nonpos : ∀ a : Fin 3, confErrataReward a ≤ 0 := fun a ↦ by
    fin_cases a <;> norm_num [confErrataReward]
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have ht_bound : Real.log (2 * rMax confErrataSt confErrataSt_surjective confErrataReward /
      (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ) := by
    rw [confErrata_rMax]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  set μ := sampleMeasure confErrataPMF k T
  let B : Set (SampleSpace (Fin 2) (Fin 3) k T) := Set.univ.pi fun p : Fin T × Fin k × Fin 3 ↦
    if p.2.2 = 2 then Set.univ else ({0} : Set (Fin 2))
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun p ↦ by
    split_ifs <;> [exact MeasurableSet.univ; exact measurableSet_singleton 0]
  let f : Fin T × Fin k × Fin 3 → ℝ≥0∞ := fun p ↦
    (confErrataPMF p.2.2).toMeasure (if p.2.2 = 2 then Set.univ else ({0} : Set (Fin 2)))
  have hμB_prod : μ B = ∏ p : Fin T × Fin k × Fin 3, f p := by
    dsimp [μ, B, f]; rw [sampleMeasure_def, Measure.pi_pi]
  have hf_val : ∀ p : Fin T × Fin k × Fin 3,
      f p = if p.2.2 = 1 then ENNReal.ofReal (1 / 2) else 1 := fun ⟨_, _, a⟩ ↦ by
    fin_cases a
    · dsimp [f, confErrataPMF]
      rw [PMF.toMeasure_apply_singleton _ 0 (measurableSet_singleton 0), PMF.pure_apply]; simp
    · dsimp [f, confErrataPMF]
      rw [PMF.toMeasure_apply_singleton _ 0 (measurableSet_singleton 0), twoStatePMF_apply_eq]
      simp
    · dsimp [f, confErrataPMF]; simp
  have hf_ne_zero : ∀ p, f p ≠ 0 := fun p ↦ by rw [hf_val]; split_ifs <;> norm_num
  have hf_le_one : ∀ p, f p ≤ 1 := fun p ↦ by
    rw [hf_val]; split_ifs <;> [exact ENNReal.ofReal_le_one.mpr (by norm_num); exact le_rfl]
  have hμB_ne_zero : μ B ≠ 0 := by
    rw [hμB_prod, Finset.prod_ne_zero_iff]; exact fun p _ ↦ hf_ne_zero p
  have hμB_le : μ B ≤ ENNReal.ofReal (1 / 2) := by
    rw [hμB_prod]
    let p₀ : Fin T × Fin k × Fin 3 := (⟨0, ht_pos⟩, ⟨0, hk_pos⟩, 1)
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ p₀)]
    have hp₀ : f p₀ = ENNReal.ofReal (1 / 2) := by rw [hf_val]; rfl
    have hrest : ∏ p ∈ Finset.univ.erase p₀, f p ≤ 1 := Finset.prod_le_one fun p _ ↦ hf_le_one p
    calc f p₀ * ∏ p ∈ Finset.univ.erase p₀, f p
        ≤ f p₀ * 1 := by gcongr
      _ = ENNReal.ofReal (1 / 2) := by rw [mul_one, hp₀]
  have hrealB_pos : 0 < μ.real B := ENNReal.toReal_pos hμB_ne_zero (measure_ne_top μ B)
  have hrealB_le_half : μ.real B ≤ 1 / 2 := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμB_le
    rwa [ENNReal.toReal_ofReal (by norm_num)] at hle
  have hinv_on_B : ∀ ω ∈ B, ∀ l ≤ t,
      stochRbsReward confErrataSt confErrataSt_surjective γ confErrataReward k T l ω 0 = -1 / 10 ∧
        stochRbsReward confErrataSt confErrataSt_surjective γ confErrataReward k T l ω 1 = 0 ∧
        stateMaxReward confErrataSt confErrataSt_surjective
          (stochRbsReward confErrataSt confErrataSt_surjective γ confErrataReward k T l ω) 0 =
          0 := by
    intro ω hω l hl
    have hmax0 : ∀ r : Fin 3 → ℝ, r 0 = -1 / 10 → r 1 = 0 →
        stateMaxReward confErrataSt confErrataSt_surjective r 0 = 0 := fun r hr0 hr1 ↦
      stateMaxReward_eq_of_le_of_witness confErrataSt_surjective (a₀ := 1) rfl hr1 fun a ha ↦ by
        rcases (by decide : ∀ b : Fin 3, confErrataSt b = 0 → b = 0 ∨ b = 1) a ha with
          rfl | rfl <;> linarith
    induction l with
    | zero =>
      exact ⟨by simp [stochRbsReward_zero, confErrataReward],
        by simp [stochRbsReward_zero, confErrataReward],
        hmax0 _ (by simp [stochRbsReward_zero, confErrataReward])
          (by simp [stochRbsReward_zero, confErrataReward])⟩
    | succ l ih =>
      have hl_lt : l < T := hl
      obtain ⟨ih0, ih1, hRl_0⟩ := ih hl_lt.le
      have hstep_a : ∀ (a : Fin 3), a ≠ 2 → confErrataSt a = 0 →
          stochRbsReward confErrataSt confErrataSt_surjective γ confErrataReward k T (l + 1) ω a =
            stochRbsReward confErrataSt confErrataSt_surjective γ confErrataReward k T l ω a := by
        intro a ha2 hsta
        rw [stochRbsReward_succ_lt _ _ _ _ _ _ hl_lt, actionStateMax_apply, hsta, hRl_0]
        have hsum : ∑ i : Fin k, stateMaxReward confErrataSt confErrataSt_surjective
            (stochRbsReward confErrataSt confErrataSt_surjective γ confErrataReward k T l ω)
            (ω (⟨l, hl_lt⟩, i, a)) = 0 := Finset.sum_eq_zero fun i _ ↦ by
          rw [show ω (⟨l, hl_lt⟩, i, a) = 0 by simpa [ha2] using hω (⟨l, hl_lt⟩, i, a) trivial]
          exact hRl_0
        rw [hsum]; ring
      have h0' := (hstep_a 0 (by decide) rfl).trans ih0
      have h1' := (hstep_a 1 (by decide) rfl).trans ih1
      exact ⟨h0', h1', hmax0 _ h0' h1'⟩
  have hdisj : {ω | IsEpsOptimalLe confErrataPMF confErrataReward confErrataSt_surjective
      hγ₀ hγ₁ ε (stochRbsGreedyPolicy confErrataSt confErrataSt_surjective γ confErrataReward
        k T t ω)} ⊆ Bᶜ := fun ω hopt hωB ↦ by
    obtain ⟨hrt0, -, hRt_0⟩ := hinv_on_B ω hωB t le_rfl
    have hπ_eq : stochRbsGreedyPolicy confErrataSt confErrataSt_surjective γ confErrataReward
        k T t ω = confErrataSuboptPolicy :=
      (confErrata_policy_cases _).resolve_left fun hgood ↦ by
        have hrew := stochRbsGreedyPolicy_apply_eq confErrataSt confErrataSt_surjective γ
          confErrataReward k T t ω 0
        rw [hRt_0, hgood] at hrew
        change stochRbsReward _ _ _ _ _ _ t ω 0 = 0 at hrew; linarith [hrt0]
    have h0 := (isEpsOptimalLe_iff _ _ _ _ _ _ _).mp hopt 0
    have hopt0 := policyVal_le_optVal confErrataPMF confErrataReward confErrataSt_surjective
      hγ₀ hγ₁ confErrataOptPolicy 0
    rw [confErrata_policyVal_opt] at hopt0; rw [hπ_eq, confErrata_policyVal_subopt] at h0
    norm_num [ε] at hopt0 h0; linarith
  let τ : ℝ := μ.real B / 2
  have hτ_mem : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
  have hlog_le : Real.log (2 * Fintype.card (Fin 3) / (1 - τ)) ≤
      Real.log (2 * 3 / (1 - 1 / 2)) := by
    rw [Fintype.card_fin]; push_cast
    exact Real.log_le_log (div_pos (by norm_num) (by linarith [hτ_mem.2]))
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by dsimp [τ]; linarith))
  have hlog_nn : 0 ≤ Real.log (2 * Fintype.card (Fin 3) / (1 - τ)) := by
    rw [Fintype.card_fin]; push_cast
    exact Real.log_nonneg ((one_le_div (by linarith [hτ_mem.2])).mpr (by linarith [hτ_mem.1]))
  have hk16 : 16 * (rMax confErrataSt confErrataSt_surjective confErrataReward) ^ 2 *
      Real.log (2 * Fintype.card (Fin 3) / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ) := by
    rw [confErrata_rMax]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
      (by positivity)).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
  have hk4 : 4 * (rMax confErrataSt confErrataSt_surjective confErrataReward) ^ 2 *
      Real.log (2 * Fintype.card (Fin 3) / (1 - τ)) / (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn)
      (by positivity)).trans hk16
  have hprob_le : μ.real {ω | IsEpsOptimalLe confErrataPMF confErrataReward
      confErrataSt_surjective hγ₀ hγ₁ ε
      (stochRbsGreedyPolicy confErrataSt confErrataSt_surjective γ confErrataReward k T t ω)} <
      1 - τ := by
    have hle := (measureReal_mono hdisj (measure_ne_top μ _)).trans_eq
      (probReal_compl_eq_one_sub hB_meas)
    dsimp [τ]; linarith
  refine ⟨by norm_num [γ], by norm_num [γ], by norm_num [ε], hr_nonpos, ⟨1, rfl⟩,
    shiftRewardsMax_eq_self_of_nonpos_of_eq_zero hr_nonpos (a₀ := 1) rfl, confErrata_rMax,
    hk_pos, ht_pos, le_rfl, τ, hτ_mem, ht_bound, hk16, hk4, hprob_le, ?_⟩
  exact (measureReal_mono (fun ω hω ↦ (isEpsOptimalLe_iff _ _ _ _ _ _ _).mpr
    fun s ↦ ((isEpsOptimalPolicy_iff _ _ _ _ _ _ _).mp hω s).le)
    (measure_ne_top μ _)).trans_lt hprob_le

/-- Counterexample showing that on a non-degenerate MDP with a unique optimal policy, every
optimal action at every state and every iteration $t \in \mathbb{N}$ satisfies the unsigned
inequality $r_t^a < 2 r_{\max} \gamma^t / (1 - \gamma)$, so filtering by that unsigned criterion
discards all optimal actions. -/
theorem errata_action_filtering_pos_threshold_counterexample :
    let γ : ℝ := 1 / 2
    let hγ₀ : 0 ≤ γ := by norm_num
    let hγ₁ : γ < 1 := by norm_num
    0 < γ ∧ γ < 1 ∧ (∀ a : Fin 3, confErrataReward a ≤ 0) ∧ confErrataReward 1 = 0 ∧
      shiftRewardsMax confErrataReward = confErrataReward ∧
      rMax confErrataSt confErrataSt_surjective confErrataReward = 1 ∧
      0 < rMax confErrataSt confErrataSt_surjective confErrataReward ∧
      IsOptimalPolicy confErrataPMF confErrataReward hγ₀ hγ₁ confErrataOptPolicy ∧
      (∀ π : Policy confErrataSt,
        IsOptimalPolicy confErrataPMF confErrataReward hγ₀ hγ₁ π ↔ π = confErrataOptPolicy) ∧
      ∀ (t : ℕ) (s : Fin 2),
        rbsSeq confErrataSt confErrataPMF confErrataSt_surjective γ confErrataReward t
          (confErrataOptPolicy s) <
          2 * rMax confErrataSt confErrataSt_surjective confErrataReward *
            (γ ^ t / (1 - γ)) := by
  intro γ hγ₀ hγ₁
  have hr_nonpos : ∀ a : Fin 3, confErrataReward a ≤ 0 := fun a ↦ by
    fin_cases a <;> norm_num [confErrataReward]
  have hopt : IsOptimalPolicy confErrataPMF confErrataReward hγ₀ hγ₁ confErrataOptPolicy := by
    rw [isOptimalPolicy_iff]; intro π' s
    rcases confErrata_policy_cases π' with rfl | rfl
    · exact le_rfl
    · rw [confErrata_policyVal_opt, confErrata_policyVal_subopt]; fin_cases s <;> norm_num
  have huniq : ∀ π : Policy confErrataSt,
      IsOptimalPolicy confErrataPMF confErrataReward hγ₀ hγ₁ π ↔ π = confErrataOptPolicy := by
    intro π; refine ⟨fun hπ ↦ ?_, fun h ↦ h ▸ hopt⟩
    rcases confErrata_policy_cases π with rfl | rfl
    · rfl
    · exfalso
      have h0 := (isOptimalPolicy_iff _ _ _ _ _).mp hπ confErrataOptPolicy 0
      rw [confErrata_policyVal_opt, confErrata_policyVal_subopt] at h0; norm_num at h0
  refine ⟨by norm_num [γ], by norm_num [γ], hr_nonpos, rfl,
    shiftRewardsMax_eq_self_of_nonpos_of_eq_zero hr_nonpos (a₀ := 1) rfl, confErrata_rMax,
    by rw [confErrata_rMax]; norm_num, hopt, huniq, fun t s ↦ ?_⟩
  have hle0 := rbsSeq_nonpos confErrataSt confErrataPMF confErrataSt_surjective hγ₀ hγ₁ hr_nonpos
    t (confErrataOptPolicy s)
  have hpos : 0 < 2 * rMax confErrataSt confErrataSt_surjective confErrataReward *
      (γ ^ t / (1 - γ)) := by
    rw [confErrata_rMax]
    have hγ_pos : 0 < γ := by norm_num [γ]
    have h1γ_pos : 0 < 1 - γ := by norm_num [γ]
    positivity
  exact hle0.trans_lt hpos

/-! ### 4. Joint Non-Vacuity Witness on a Non-Degenerate Three-State Stochastic MDP -/

private noncomputable def threeStatePMF (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun s : Fin 3 ↦
    ENNReal.ofReal (if s = 0 then p₀ else if s = 1 then p₁ else p₂)) (by
      rw [Fin.sum_univ_three]
      have h0 : (if (0 : Fin 3) = 0 then p₀ else if (0 : Fin 3) = 1 then p₁ else p₂) = p₀ := rfl
      have h1 : (if (1 : Fin 3) = 0 then p₀ else if (1 : Fin 3) = 1 then p₁ else p₂) = p₁ := rfl
      have h2 : (if (2 : Fin 3) = 0 then p₀ else if (2 : Fin 3) = 1 then p₁ else p₂) = p₂ := rfl
      rw [h0, h1, h2, ← ENNReal.ofReal_add hp₀ hp₁,
        ← ENNReal.ofReal_add (add_nonneg hp₀ hp₁) hp₂, hsum, ENNReal.ofReal_one])

private lemma threeStatePMF_toReal (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) (s : Fin 3) :
    (threeStatePMF p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum s).toReal =
      if s = 0 then p₀ else if s = 1 then p₁ else p₂ := by
  dsimp only [threeStatePMF]; rw [PMF.ofFintype_apply]; fin_cases s
  · exact ENNReal.toReal_ofReal hp₀
  · exact ENNReal.toReal_ofReal hp₁
  · exact ENNReal.toReal_ofReal hp₂

private def witnessSt : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

private lemma witnessSt_surjective : Function.Surjective witnessSt
  | 0 => ⟨0, rfl⟩ | 1 => ⟨2, rfl⟩ | 2 => ⟨4, rfl⟩

private noncomputable def witnessPMF : Fin 5 → PMF (Fin 3)
  | 0 => threeStatePMF (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 1 | 2 => threeStatePMF (1 / 4) (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 3 | 4 => threeStatePMF (1 / 4) (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

private noncomputable def witnessReward : Fin 5 → ℝ := ![0, -2, -7 / 8, -3, -21 / 8]

private def witnessOptPolicy : Policy witnessSt := ⟨![0, 2, 4], fun s ↦ by fin_cases s <;> rfl⟩

private lemma witness_rMax : rMax witnessSt witnessSt_surjective witnessReward = 21 / 8 := by
  have hs : stateMaxReward witnessSt witnessSt_surjective witnessReward =
      ![0, -7 / 8, -21 / 8] := by
    ext s; fin_cases s
    · exact stateMaxReward_eq_of_le_of_witness witnessSt_surjective (a₀ := 0) rfl rfl
        fun a ha ↦ by fin_cases a <;> norm_num [witnessSt, witnessReward] at *
    · exact stateMaxReward_eq_of_le_of_witness witnessSt_surjective (a₀ := 2) rfl rfl
        fun a ha ↦ by fin_cases a <;> norm_num [witnessSt, witnessReward] at *
    · exact stateMaxReward_eq_of_le_of_witness witnessSt_surjective (a₀ := 4) rfl rfl
        fun a ha ↦ by fin_cases a <;> norm_num [witnessSt, witnessReward] at *
  refine rMax_eq_of_stateMaxReward witnessSt_surjective (s₀ := 2) (by rw [hs]; norm_num)
    fun s ↦ by rw [hs]; fin_cases s <;> norm_num

private lemma witness_policyVal_opt :
    policyVal witnessPMF witnessReward (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) witnessOptPolicy = ![-1, -2, -4] := by
  symm; apply policyVal_unique; ext s; rw [policyBellman_apply, Fin.sum_univ_three]
  fin_cases s <;> dsimp [witnessOptPolicy, witnessPMF] <;>
    rw [threeStatePMF_toReal, threeStatePMF_toReal, threeStatePMF_toReal] <;>
    norm_num [witnessReward]

private lemma witness_advantage_opt (a : Fin 5) :
    advantage witnessPMF witnessReward witnessSt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) a witnessOptPolicy =
      (![0, -17 / 8, 0, -19 / 8, 0] : Fin 5 → ℝ) a := by
  rw [advantage_def, witness_policyVal_opt, advantageVal_def, Fin.sum_univ_three]
  fin_cases a <;> dsimp [witnessPMF, witnessSt] <;>
    rw [threeStatePMF_toReal, threeStatePMF_toReal, threeStatePMF_toReal] <;>
    norm_num [witnessReward]

/-- Joint non-vacuity sanity witness: there exists a non-degenerate three-state, five-action MDP
with strictly interior stochastic self-loop probabilities $0 < P(\mathrm{st}(a) \mid a) < 1$,
nonpositive rewards attaining zero, positive $r_{\max}$, a unique optimal policy, and parameters
simultaneously satisfying all hypotheses and conclusions of `stochRbs_eps_optimal_prob` and
`rbsSeq`. -/
theorem exists_nonvacuous_mdp_witness :
    ∃ (st : Fin 5 → Fin 3) (P : Fin 5 → PMF (Fin 3)) (hst : Function.Surjective st)
      (r₀ : Fin 5 → ℝ) (γ τ ε : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (k T t : ℕ),
      0 < γ ∧ 0 < τ ∧ τ < 1 ∧ 0 < ε ∧
      (∀ (a : Fin 5) (s : Fin 3), 0 < (P a s).toReal ∧ (P a s).toReal < 1) ∧
      (∀ a : Fin 5, 0 < (P a (st a)).toReal ∧ (P a (st a)).toReal < 1) ∧
      (∀ a : Fin 5, r₀ a ≤ 0) ∧ (∃ a : Fin 5, r₀ a = 0) ∧ shiftRewardsMax r₀ = r₀ ∧
      0 < rMax st hst r₀ ∧ (∃! π : Policy st, IsOptimalPolicy P r₀ hγ₀ hγ₁ π) ∧
      0 < k ∧ 0 < t ∧ t ≤ T ∧
      8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card (Fin 5) / (1 - τ)) /
        (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ) ∧
      Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ) ∧
      τ ≤ (sampleMeasure P k T).real
        {ω | IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε (stochRbsGreedyPolicy st hst γ r₀ k T t ω)} ∧
      (∀ a : Fin 5, rbsSeq st P hst γ r₀ t a ≤ 0) ∧
      AffineEquivalent st P γ r₀ (rbsSeq st P hst γ r₀ t) := by
  let γ : ℝ := 1 / 2
  let hγ₀ : 0 ≤ γ := by norm_num
  let hγ₁ : γ < 1 := by norm_num
  let τ : ℝ := 3 / 4
  let ε : ℝ := 1 / 10
  let k : ℕ := minBatchSize (Fintype.card (Fin 5))
    (rMax witnessSt witnessSt_surjective witnessReward) γ τ ε
  let t : ℕ := max 1 (minSteps (rMax witnessSt witnessSt_surjective witnessReward) γ ε)
  have hr_nonpos : ∀ a : Fin 5, witnessReward a ≤ 0 := fun a ↦ by
    fin_cases a <;> norm_num [witnessReward]
  have hk_pos : 0 < k :=
    lt_of_lt_of_le Nat.zero_lt_one (by dsimp [k]; rw [minBatchSize_def]; exact le_max_left _ _)
  have hk_bound : 8 * (rMax witnessSt witnessSt_surjective witnessReward) ^ 2 *
      Real.log (2 * Fintype.card (Fin 5) / (1 - τ)) / (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      dsimp [k]; rw [minBatchSize_def]; exact le_max_right 1 _))
  have ht_bound : Real.log (2 * rMax witnessSt witnessSt_surjective witnessReward /
      (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      dsimp [t]; rw [minSteps_def]; exact le_max_right 1 _))
  have hopt_opt : IsOptimalPolicy witnessPMF witnessReward hγ₀ hγ₁ witnessOptPolicy := by
    rw [isOptimalPolicy_iff_forall_advantage_nonpos]
    intro a; rw [witness_advantage_opt a]; fin_cases a <;> norm_num
  have hint : ∀ (a : Fin 5) (s : Fin 3),
      0 < (witnessPMF a s).toReal ∧ (witnessPMF a s).toReal < 1 := fun a s ↦ by
    fin_cases a <;> fin_cases s <;> (dsimp [witnessPMF]; rw [threeStatePMF_toReal]; norm_num)
  refine ⟨witnessSt, witnessPMF, witnessSt_surjective, witnessReward, γ, τ, ε, hγ₀, hγ₁, k, t, t,
    by norm_num [γ], by norm_num [τ], by norm_num [τ], by norm_num [ε], hint,
    fun a ↦ hint a (witnessSt a), hr_nonpos, ⟨0, rfl⟩,
    shiftRewardsMax_eq_self_of_nonpos_of_eq_zero hr_nonpos (a₀ := 0) rfl,
    by rw [witness_rMax]; norm_num, ⟨witnessOptPolicy, hopt_opt, fun π hπ ↦ ?_⟩,
    hk_pos, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _), le_rfl, hk_bound, ht_bound,
    stochRbs_eps_optimal_prob witnessSt witnessPMF witnessSt_surjective hγ₀ hγ₁
      (by norm_num [τ]) (by norm_num [ε]) hr_nonpos hk_pos le_rfl hk_bound ht_bound,
    rbsSeq_nonpos witnessSt witnessPMF witnessSt_surjective hγ₀ hγ₁ hr_nonpos t,
    affineEquivalent_rbsSeq witnessSt witnessPMF witnessSt_surjective γ witnessReward t⟩
  dsimp only at hπ
  have hval_eq : policyVal witnessPMF witnessReward hγ₀ hγ₁ π =
      policyVal witnessPMF witnessReward hγ₀ hγ₁ witnessOptPolicy := by
    rw [(policyVal_eq_optVal_iff_isOptimalPolicy witnessPMF witnessReward witnessSt_surjective
        hγ₀ hγ₁ π).mpr hπ,
      (policyVal_eq_optVal_iff_isOptimalPolicy witnessPMF witnessReward witnessSt_surjective
        hγ₀ hγ₁ witnessOptPolicy).mpr hopt_opt]
  have hadv0 : ∀ s : Fin 3, (![0, -17 / 8, 0, -19 / 8, 0] : Fin 5 → ℝ) (π s) = 0 := fun s ↦ by
    rw [← witness_advantage_opt (π s), advantage_def, ← hval_eq, ← advantage_def,
      advantage_apply_self]
  ext s; fin_cases s
  · rcases (by decide : ∀ b : Fin 5, witnessSt b = 0 → b = 0 ∨ b = 1) (π 0) (π.apply_st 0) with
      h0 | h1
    · change (π 0 : ℕ) = (witnessOptPolicy 0 : ℕ); rw [h0]; rfl
    · have h := hadv0 0; rw [h1] at h; norm_num at h
  · rcases (by decide : ∀ b : Fin 5, witnessSt b = 1 → b = 2 ∨ b = 3) (π 1) (π.apply_st 1) with
      h2 | h3
    · change (π 1 : ℕ) = (witnessOptPolicy 1 : ℕ); rw [h2]; rfl
    · have h := hadv0 1; rw [h3] at h; norm_num at h
  · have h4 := (by decide : ∀ b : Fin 5, witnessSt b = 2 → b = 4) (π 2) (π.apply_st 2)
    change (π 2 : ℕ) = (witnessOptPolicy 2 : ℕ); rw [h4]; rfl

end Papers.arxiv_2407_06712

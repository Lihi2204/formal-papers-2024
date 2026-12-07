module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Cagla Keceli, Alba V.
   Olivares-Nadal, "Thompson Sampling for Infinite-Horizon Discounted Decision Processes",
   arXiv:2405.08253 (v1), https://arxiv.org/abs/2405.08253. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08253.ValueFunctions

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Thompson Sampling Posterior Update, Decision Rule, and Uniform Identifiability

Formalizes Thompson sampling (TS) on the canonical adaptive control probability space: Bayesian
posterior updates (`bayesDenom`, `bayesPosterior`, `expectedPosterior`), history likelihoods
(`historyInitState`, `likelihood`), one-step relative entropy integral formulas, the TS and oracle
policies with degenerate-prior optimality equivalence, and uniform identifiability under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.08253».historyInitState`, `Papers.«arxiv-2405.08253».likelihood`,
  `Papers.«arxiv-2405.08253».bayesDenom`, `Papers.«arxiv-2405.08253».bayesPosterior`,
  `Papers.«arxiv-2405.08253».expectedPosterior`: cumulative history likelihoods, exact Bayesian
  posterior Markov kernel, and expected posterior weights.
* `Papers.«arxiv-2405.08253».toReal_jointKL_eq_integral_llr`,
  `Papers.«arxiv-2405.08253».toReal_jointKL_eq_integral_log_ratio`: one-step relative entropy
  log-likelihood-ratio integral identities.
* `Papers.«arxiv-2405.08253».thompsonPolicy`, `Papers.«arxiv-2405.08253».oraclePolicy`,
  `Papers.«arxiv-2405.08253».discountedValue0_thompsonPolicy_eq_of_degeneratePrior`: TS and oracle
  policies and degenerate-prior optimality.
* `Papers.«arxiv-2405.08253».ParametricMDP.IsUniformlyIdentifiable`,
  `Papers.«arxiv-2405.08253».ParametricMDP.kl_inf_pos_iff_exists_kl_lower_bound`: uniform
  identifiability and KL positivity characterization.

## Source correspondence

* `Thompson-Sampling.tex` (`arXiv:2405.08253v4`):
  Section 4.1–4.2 (posterior update, relative entropy, TS decision rule, Lemma `degeneratePrior`),
  Section 6.3 (Assumption `relativeEntropy`), and Appendix A (degenerate-prior proof).

-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2405_08253

/-- Initial state `X_0` extracted from a period-`t` history `h : History 𝒳 𝒰 P Rset t`. -/
def historyInitState {𝒳 𝒰 P : Type*} {Rset : Set ℝ} (t : ℕ) (h : History 𝒳 𝒰 P Rset t) : 𝒳 :=
  (historyTrunc (Nat.zero_le t) h).2
/-- Definitional formula for `historyInitState`. -/
theorem historyInitState_def {𝒳 𝒰 P : Type*} {Rset : Set ℝ} (t : ℕ) (h : History 𝒳 𝒰 P Rset t) :
    historyInitState t h = (historyTrunc (Nat.zero_le t) h).2 := by rfl
/-- At period `0`, `historyInitState 0 h` is the current state `h.2`. -/
@[simp, grind =] theorem historyInitState_zero {𝒳 𝒰 P : Type*} {Rset : Set ℝ}
    (h : History 𝒳 𝒰 P Rset 0) : historyInitState 0 h = h.2 := by
  rw [historyInitState_def, historyTrunc_def]; simp
private lemma historyInitState_succ {𝒳 𝒰 P : Type*} {Rset : Set ℝ} (t : ℕ)
    (h : History 𝒳 𝒰 P Rset (t + 1)) :
    historyInitState (t + 1) h = (h.1 ⟨0, Nat.zero_lt_succ t⟩).1 := by
  rw [historyInitState_def, historyTrunc_def]; simp

/-- Extending `h` by `(h.2, γ_t, u, r)` and next state `x'` preserves `historyInitState`. -/
@[simp, grind =] theorem historyInitState_snoc {𝒳 𝒰 P : Type*} {Rset : Set ℝ} (t : ℕ)
    (h : History 𝒳 𝒰 P Rset t) (γ_t : P) (u : 𝒰) (r : ↥Rset) (x' : 𝒳) :
    historyInitState (t + 1) (Fin.snoc h.1 (h.2, γ_t, u, r), x') = historyInitState t h := by
  cases t with
  | zero =>
    rw [historyInitState_succ, historyInitState_zero]
    dsimp only; rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  | succ k =>
    rw [historyInitState_succ, historyInitState_succ]; dsimp only
    rw [show (⟨0, Nat.zero_lt_succ (k + 1)⟩ : Fin (k + 2)) =
      (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc]

/-- Along any sample path `ω`, `historyInitState t (historyProj t ω)` equals `stateVar 0 ω`. -/
@[grind =] theorem historyInitState_historyProj {𝒳 𝒰 P : Type*} {Rset : Set ℝ} (t : ℕ)
    (ω : SampleSpace 𝒳 𝒰 P Rset) : historyInitState t (historyProj t ω) = stateVar 0 ω := by
  rw [historyInitState_def, historyTrunc_historyProj (Nat.zero_le t), historyProj_zero_snd]
/-- Measurability of `historyInitState t`. -/
@[fun_prop] theorem measurable_historyInitState {𝒳 𝒰 P : Type*} {Rset : Set ℝ}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace P] (t : ℕ) :
    Measurable (historyInitState (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) :=
  measurable_snd.comp (measurable_historyTrunc (Nat.zero_le t))

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

/-- History-dependent likelihood `\mathcal{L}_t^\gamma(h)` of parameter `γ` up to period `t`. -/
noncomputable def likelihood (γ : P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) : ℝ :=
  ∏ j : Fin t, M.f γ (h.1 j).1 (h.1 j).2.2.1 (h.1 j).2.2.2 *
    M.q γ (h.1 j).1 (h.1 j).2.2.1 (historyTrunc (Nat.succ_le_of_lt j.2) h).2
/-- Definitional formula for `likelihood`. -/
theorem likelihood_def (γ : P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) :
    likelihood M γ t h = ∏ j : Fin t, M.f γ (h.1 j).1 (h.1 j).2.2.1 (h.1 j).2.2.2 *
      M.q γ (h.1 j).1 (h.1 j).2.2.1 (historyTrunc (Nat.succ_le_of_lt j.2) h).2 := by rfl
/-- At period `0`, the empty product gives `likelihood M γ 0 h = 1`. -/
@[simp, grind =] theorem likelihood_zero (γ : P) (h : History 𝒳 𝒰 P M.Rset 0) :
    likelihood M γ 0 h = 1 := by rw [likelihood_def]; simp

/-- One-step multiplicative recursion for `likelihood` when extending a history `h`. -/
@[simp, grind =] theorem likelihood_snoc (γ : P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t)
    (γ_t : P) (u : 𝒰) (r : ↥M.Rset) (x' : 𝒳) :
    likelihood M γ (t + 1) (Fin.snoc h.1 (h.2, γ_t, u, r), x') =
      likelihood M γ t h * (M.f γ h.2 u r * M.q γ h.2 u x') := by
  rw [likelihood_def, Fin.prod_univ_castSucc, likelihood_def]; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hfst : Fin.snoc (α := fun _ ↦ Stage 𝒳 𝒰 P M.Rset) h.1 (h.2, γ_t, u, r) i.castSucc =
        h.1 i := Fin.snoc_castSucc _ _ _
    have htrunc : (historyTrunc (Nat.succ_le_of_lt i.castSucc.2)
        (Fin.snoc h.1 (h.2, γ_t, u, r), x')).2 = (historyTrunc (Nat.succ_le_of_lt i.2) h).2 := by
      rw [historyTrunc_def, historyTrunc_def]; dsimp only [Fin.val_castSucc]
      split_ifs with h1 h2 h2
      · rw [show (⟨i.1 + 1, h1⟩ : Fin (t + 1)) = (⟨i.1 + 1, h2⟩ : Fin t).castSucc from rfl,
          Fin.snoc_castSucc]
      · have hidx : (⟨i.1 + 1, h1⟩ : Fin (t + 1)) = Fin.last t :=
          Fin.ext (Nat.le_antisymm (Nat.succ_le_of_lt i.2) (Nat.not_lt.mp h2))
        rw [hidx, Fin.snoc_last]
      all_goals exact (h1 (Nat.succ_lt_succ i.2)).elim
    dsimp only; rw [hfst, htrunc]
  · dsimp only; rw [Fin.snoc_last, historyTrunc_def]; simp

/-- Trajectory evaluation of `likelihood` along `historyProj t ω`. -/
theorem likelihood_historyProj (γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    likelihood M γ t (historyProj t ω) =
      ∏ s ∈ Finset.range t, M.f γ (stateVar s ω) (controlVar s ω) (rewardVar s ω) *
        M.q γ (stateVar s ω) (controlVar s ω) (stateVar (s + 1) ω) := by
  rw [likelihood_def]
  have hterm (j : Fin t) : M.f γ ((historyProj t ω).1 j).1 ((historyProj t ω).1 j).2.2.1
      ((historyProj t ω).1 j).2.2.2 *
      M.q γ ((historyProj t ω).1 j).1 ((historyProj t ω).1 j).2.2.1
        (historyTrunc (Nat.succ_le_of_lt j.2) (historyProj t ω)).2 =
      M.f γ (stateVar j.1 ω) (controlVar j.1 ω) (rewardVar j.1 ω) *
        M.q γ (stateVar j.1 ω) (controlVar j.1 ω) (stateVar (j.1 + 1) ω) := by
    rw [historyTrunc_historyProj (Nat.succ_le_of_lt j.2), historyProj_eq_snd]
    simp [historyProj_apply, stateVar_apply, controlVar_apply, rewardVar_apply]
  simp_rw [hterm]; exact Fin.prod_univ_eq_prod_range
    (fun s ↦ M.f γ (stateVar s ω) (controlVar s ω) (rewardVar s ω) *
      M.q γ (stateVar s ω) (controlVar s ω) (stateVar (s + 1) ω)) t

/-- One-step trajectory recursion for `likelihood` along `historyProj`. -/
theorem likelihood_historyProj_succ (γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    likelihood M γ (t + 1) (historyProj (t + 1) ω) = likelihood M γ t (historyProj t ω) *
      (M.f γ (stateVar t ω) (controlVar t ω) (rewardVar t ω) *
        M.q γ (stateVar t ω) (controlVar t ω) (stateVar (t + 1) ω)) := by
  rw [likelihood_historyProj, Finset.prod_range_succ, ← likelihood_historyProj]
/-- Nonnegativity of the history likelihood. -/
theorem likelihood_nonneg (γ : P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) :
    0 ≤ likelihood M γ t h := by
  rw [likelihood_def]
  exact Finset.prod_nonneg fun j _ ↦ mul_nonneg (M.f_nonneg _ _ _ _) (M.q_nonneg _ _ _ _)

/-- Measurability of `likelihood M γ t` on `History 𝒳 𝒰 P M.Rset t`. -/
@[fun_prop] theorem measurable_likelihood (γ : P) (t : ℕ) : Measurable (likelihood M γ t) := by
  rw [show likelihood M γ t = fun h ↦ ∏ j : Fin t, M.f γ (h.1 j).1 (h.1 j).2.2.1 (h.1 j).2.2.2 *
      M.q γ (h.1 j).1 (h.1 j).2.2.1 (historyTrunc (Nat.succ_le_of_lt j.2) h).2 from rfl]
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  have hj : Measurable (fun h : History 𝒳 𝒰 P M.Rset t ↦ h.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  exact ((M.f_measurable γ).comp (((measurable_fst.comp hj).prodMk
    (measurable_snd.snd.fst.comp hj)).prodMk (measurable_snd.snd.snd.comp hj))).mul
    ((M.q_measurable γ).comp (((measurable_fst.comp hj).prodMk
      (measurable_snd.snd.fst.comp hj)).prodMk
      (measurable_snd.comp (measurable_historyTrunc (Nat.succ_le_of_lt j.2)))))

/-- Strict positivity of `likelihood` when each step's densities are strictly positive. -/
theorem likelihood_pos_of_pos (γ : P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t)
    (hf : ∀ j : Fin t, 0 < M.f γ (h.1 j).1 (h.1 j).2.2.1 (h.1 j).2.2.2)
    (hq : ∀ j : Fin t, 0 < M.q γ (h.1 j).1 (h.1 j).2.2.1
      (historyTrunc (Nat.succ_le_of_lt j.2) h).2) : 0 < likelihood M γ t h := by
  rw [likelihood_def]; exact Finset.prod_pos fun j _ ↦ mul_pos (hf j) (hq j)

/-- Almost surely under `trajMeasure M π μ θ x₀`, `0 < likelihood M θ t (historyProj t ω)`. -/
theorem ae_likelihood_pos (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳)
    (t : ℕ) : ∀ᵐ ω ∂trajMeasure M π μ θ x₀, 0 < likelihood M θ t (historyProj t ω) := by
  induction t with
  | zero => filter_upwards with ω; simp
  | succ t ih =>
    let S : Set (SampleSpace 𝒳 𝒰 P M.Rset) := {ω | M.f θ (stateVar t ω) (controlVar t ω)
      (rewardVar t ω) * M.q θ (stateVar t ω) (controlVar t ω) (stateVar (t + 1) ω) = 0}
    have hS : MeasurableSet S := measurableSet_eq_fun (((M.f_measurable θ).comp
      (((measurable_stateVar t).prodMk (measurable_controlVar t)).prodMk
        (measurable_rewardVar t))).mul ((M.q_measurable θ).comp (((measurable_stateVar t).prodMk
          (measurable_controlVar t)).prodMk (measurable_stateVar (t + 1))))) measurable_const
    have hnull : trajMeasure M π μ θ x₀ S = 0 := by
      classical
      let g (h : History 𝒳 𝒰 P M.Rset t) (z : P × 𝒰 × ↥M.Rset × 𝒳) : ℝ≥0∞ :=
        if M.f θ h.2 z.2.1 z.2.2.1 * M.q θ h.2 z.2.1 z.2.2.2 = 0 then 1 else 0
      have hg : Measurable (Function.uncurry g) := Measurable.ite (measurableSet_eq_fun
        (((M.f_measurable θ).comp ((measurable_fst.snd.prodMk measurable_snd.snd.fst).prodMk
          measurable_snd.snd.snd.fst)).mul ((M.q_measurable θ).comp
            ((measurable_fst.snd.prodMk measurable_snd.snd.fst).prodMk
              measurable_snd.snd.snd.snd))) measurable_const) measurable_const measurable_const
      have hind (ω : SampleSpace 𝒳 𝒰 P M.Rset) : S.indicator 1 ω = g (historyProj t ω)
          (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω) := by
        dsimp only [S, g]; rw [historyProj_eq_snd]; split_ifs with h0
        · exact Set.indicator_of_mem h0 1
        · exact Set.indicator_of_notMem h0 1
      rw [← lintegral_indicator_one hS]; simp_rw [hind]
      rw [lintegral_one_step_eq_lintegral_periodKernel M π μ θ x₀ t hg]
      have hper (h : History 𝒳 𝒰 P M.Rset t) : ∫⁻ z, g h z ∂periodKernel M π μ θ t h = 0 := by
        have hg_h : Measurable (g h) := hg.comp measurable_prodMk_left
        rw [lintegral_periodKernel M π μ θ t h hg_h]
        have hjoint (γ : P) (u : 𝒰) : ∫⁻ r, ∫⁻ y, g h (γ, u, r, y)
            ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u) = 0 := by
          let φ (z : ↥M.Rset × 𝒳) : ℝ≥0∞ :=
            if M.f θ h.2 u z.1 * M.q θ h.2 u z.2 = 0 then 1 else 0
          have hφ : Measurable φ := Measurable.ite (measurableSet_eq_fun
            (((M.measurable_f θ h.2 u).comp measurable_fst).mul
              ((M.measurable_q θ h.2 u).comp measurable_snd)) measurable_const)
            measurable_const measurable_const
          change ∫⁻ r, ∫⁻ y, φ (r, y)
              ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u) = 0
          rw [← M.lintegral_jointKernel θ (h.2, u) hφ,
            M.lintegral_jointKernel_eq_prod θ (h.2, u) hφ]
          have hzero (z : ↥M.Rset × 𝒳) :
              ENNReal.ofReal (M.f θ h.2 u z.1 * M.q θ h.2 u z.2) * φ z = 0 := by
            dsimp only [φ]; split_ifs with hz <;> simp [hz]
          simp_rw [hzero, lintegral_zero]
        simp_rw [hjoint, lintegral_zero]
      simp_rw [hper, lintegral_zero]
    filter_upwards [ih, measure_eq_zero_iff_ae_notMem.mp hnull] with ω hih hω
    rw [likelihood_historyProj_succ]
    exact mul_pos hih (lt_of_le_of_ne (mul_nonneg (M.f_nonneg _ _ _ _) (M.q_nonneg _ _ _ _))
      (Ne.symm hω))

omit [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰] [Nonempty P] in
private lemma sum_measureReal_singleton_eq_one (ν : Measure P) [IsProbabilityMeasure ν] :
    ∑ γ : P, ν.real {γ} = 1 := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset P) : Set P)
      (fun γ : P ↦ ({γ} : Set P)) := fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab
  rw [← measureReal_biUnion_finset hdisj (fun γ _ ↦ measurableSet_singleton γ),
    show (⋃ γ ∈ (Finset.univ : Finset P), ({γ} : Set P)) = Set.univ by ext; simp, probReal_univ]
omit [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [Nonempty P] in
private lemma eq_dirac_of_measure_singleton_eq_one (ν : Measure P) [IsProbabilityMeasure ν]
    {θ : P} (hθ : ν {θ} = 1) : ν = Measure.dirac θ := by
  have hcompl : ν ({θ}ᶜ) = 0 := (prob_compl_eq_zero_iff (measurableSet_singleton θ)).mpr hθ
  ext s hs; rw [← measure_inter_add_sdiff s (measurableSet_singleton θ)]
  have hsub : s \ {θ} ⊆ {θ}ᶜ := fun _ hx ↦ hx.2
  rw [measure_mono_null hsub hcompl, add_zero, Measure.dirac_apply' θ hs]
  by_cases hm : θ ∈ s
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hm), hθ,
      Set.indicator_of_mem hm, Pi.one_apply]
  · have hinter : s ∩ {θ} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hm (hx.2 ▸ hx.1)
    rw [hinter, measure_empty, Set.indicator_of_notMem hm]

/-- Normalizing denominator in Bayes' theorem for period `t`. -/
noncomputable def bayesDenom (π₀ : Kernel 𝒳 P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) : ℝ :=
  ∑ γ : P, likelihood M γ t h * (π₀ (historyInitState t h)).real {γ}
/-- Definitional formula for `bayesDenom`. -/
theorem bayesDenom_def (π₀ : Kernel 𝒳 P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) :
    bayesDenom M π₀ t h =
      ∑ γ : P, likelihood M γ t h * (π₀ (historyInitState t h)).real {γ} := by rfl
/-- Nonnegativity of `bayesDenom`. -/
theorem bayesDenom_nonneg (π₀ : Kernel 𝒳 P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) :
    0 ≤ bayesDenom M π₀ t h := by
  rw [bayesDenom_def]
  exact Finset.sum_nonneg fun γ _ ↦ mul_nonneg (likelihood_nonneg M γ t h) measureReal_nonneg
private lemma mul_measureReal_le_bayesDenom (π₀ : Kernel 𝒳 P) (γ : P) (t : ℕ)
    (h : History 𝒳 𝒰 P M.Rset t) :
    likelihood M γ t h * (π₀ (historyInitState t h)).real {γ} ≤ bayesDenom M π₀ t h := by
  rw [bayesDenom_def]
  exact Finset.single_le_sum (fun δ _ ↦ mul_nonneg (likelihood_nonneg M δ t h) measureReal_nonneg)
    (Finset.mem_univ γ)
/-- Measurability of `bayesDenom M π₀ t` on `History 𝒳 𝒰 P M.Rset t`. -/
@[fun_prop] theorem measurable_bayesDenom (π₀ : Kernel 𝒳 P) (t : ℕ) :
    Measurable (bayesDenom M π₀ t) := by
  rw [show bayesDenom M π₀ t = fun h ↦
      ∑ γ : P, likelihood M γ t h * (π₀ (historyInitState t h)).real {γ} from rfl]
  refine Finset.measurable_sum Finset.univ fun γ _ ↦ (measurable_likelihood M γ t).mul ?_
  have hprior : Measurable (fun x : 𝒳 ↦ (π₀ x).real {γ}) := by
    simp_rw [measureReal_def]
    exact ENNReal.measurable_toReal.comp (Kernel.measurable_coe π₀ (measurableSet_singleton γ))
  exact hprior.comp (measurable_historyInitState t)
/-- At period `0`, `bayesDenom M π₀ 0 h = 1` for any Markov prior kernel `π₀`. -/
@[simp, grind =] theorem bayesDenom_zero (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    (h : History 𝒳 𝒰 P M.Rset 0) : bayesDenom M π₀ 0 h = 1 := by
  rw [bayesDenom_def]; simp_rw [likelihood_zero, one_mul, historyInitState_zero]
  exact sum_measureReal_singleton_eq_one (π₀ h.2)
/-- Strict positivity of `bayesDenom` whenever `θ` has positive likelihood and prior weight. -/
theorem bayesDenom_pos_of_pos (π₀ : Kernel 𝒳 P) {θ : P} {t : ℕ} {h : History 𝒳 𝒰 P M.Rset t}
    (hl : 0 < likelihood M θ t h) (hπ₀ : 0 < (π₀ (historyInitState t h)).real {θ}) :
    0 < bayesDenom M π₀ t h :=
  lt_of_lt_of_le (mul_pos hl hπ₀) (mul_measureReal_le_bayesDenom M π₀ θ t h)
/-- Almost surely under `trajMeasure`, `0 < bayesDenom` when `(π₀ x₀).real {θ} > 0`. -/
theorem ae_bayesDenom_pos (π₀ : Kernel 𝒳 P) (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} {x₀ : 𝒳} (hπ₀ : 0 < (π₀ x₀).real {θ}) (t : ℕ) :
    ∀ᵐ ω ∂trajMeasure M π μ θ x₀, 0 < bayesDenom M π₀ t (historyProj t ω) := by
  filter_upwards [ae_likelihood_pos M π μ θ x₀ t, ae_stateVar_zero M π μ θ x₀] with ω hl hx₀
  refine bayesDenom_pos_of_pos M π₀ hl ?_; rwa [historyInitState_historyProj, hx₀]

private noncomputable def bayesWeight (π₀ : Kernel 𝒳 P) (t : ℕ)
    (h : History 𝒳 𝒰 P M.Rset t) (γ : P) : ℝ≥0∞ := by
  classical
  exact if 0 < bayesDenom M π₀ t h then
    ENNReal.ofReal (likelihood M γ t h / bayesDenom M π₀ t h) else 1
private lemma measurable_uncurry_bayesWeight (π₀ : Kernel 𝒳 P) (t : ℕ) :
    Measurable (Function.uncurry (bayesWeight M π₀ t)) := by
  classical
  refine measurable_from_prod_countable_left fun γ ↦ ?_
  dsimp only [Function.uncurry, bayesWeight]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_bayesDenom M π₀ t))
    (ENNReal.measurable_ofReal.comp
      ((measurable_likelihood M γ t).div (measurable_bayesDenom M π₀ t))) measurable_const
private lemma bayesWeight_mul_prior_of_pos (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀] {t : ℕ}
    {h : History 𝒳 𝒰 P M.Rset t} (hpos : 0 < bayesDenom M π₀ t h) (γ : P) :
    bayesWeight M π₀ t h γ * π₀ (historyInitState t h) {γ} = ENNReal.ofReal
      (likelihood M γ t h * (π₀ (historyInitState t h)).real {γ} / bayesDenom M π₀ t h) := by
  have hw : bayesWeight M π₀ t h γ =
      ENNReal.ofReal (likelihood M γ t h / bayesDenom M π₀ t h) := by
    dsimp only [bayesWeight]; exact ite_eq_left_iff.mpr fun hc ↦ (hc hpos).elim
  rw [hw, show π₀ (historyInitState t h) {γ} = ENNReal.ofReal
      ((π₀ (historyInitState t h)).real {γ}) by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ {γ})],
    ← ENNReal.ofReal_mul (div_nonneg (likelihood_nonneg M γ t h) hpos.le), div_mul_eq_mul_div]

/-- Bayesian posterior belief update rule `\pi_t(\cdot \mid H_t)` induced by Markov prior `π₀`. -/
noncomputable def bayesPosterior (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀] : PosteriorRule M where
  kernel t := Kernel.withDensity
    (π₀.comap (historyInitState t) (measurable_historyInitState t)) (bayesWeight M π₀ t)
  isMarkovKernel t := by
    refine ⟨fun h ↦ ⟨?_⟩⟩
    rw [Kernel.withDensity_apply _ (measurable_uncurry_bayesWeight M π₀ t), Kernel.comap_apply,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    by_cases hpos : 0 < bayesDenom M π₀ t h
    · rw [lintegral_fintype]; simp_rw [bayesWeight_mul_prior_of_pos M π₀ hpos]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun γ _ ↦
          div_nonneg (mul_nonneg (likelihood_nonneg M γ t h) measureReal_nonneg) hpos.le),
        ← Finset.sum_div, ← bayesDenom_def, div_self hpos.ne', ENNReal.ofReal_one]
    · have hw (γ : P) : bayesWeight M π₀ t h γ = 1 := by
        dsimp only [bayesWeight]; exact ite_eq_right_iff.mpr fun hc ↦ (hpos hc).elim
      simp_rw [hw, lintegral_const, measure_univ, one_mul]
private lemma bayesPosterior_kernel_eq (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀] (t : ℕ)
    (h : History 𝒳 𝒰 P M.Rset t) : (bayesPosterior M π₀).kernel t h =
      (π₀ (historyInitState t h)).withDensity (bayesWeight M π₀ t h) := by
  change Kernel.withDensity (π₀.comap (historyInitState t) (measurable_historyInitState t))
      (bayesWeight M π₀ t) h = _
  rw [Kernel.withDensity_apply _ (measurable_uncurry_bayesWeight M π₀ t), Kernel.comap_apply]
private lemma bayesPosterior_kernel_of_not_pos (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀] {t : ℕ}
    {h : History 𝒳 𝒰 P M.Rset t} (hnp : ¬ 0 < bayesDenom M π₀ t h) :
    (bayesPosterior M π₀).kernel t h = π₀ (historyInitState t h) := by
  rw [bayesPosterior_kernel_eq, show bayesWeight M π₀ t h = 1 from funext fun γ ↦ by
    dsimp only [bayesWeight]; exact ite_eq_right_iff.mpr fun hc ↦ (hnp hc).elim, withDensity_one]
/-- At period `0`, `(bayesPosterior M π₀).kernel 0 (Fin.elim0, x₀)` equals the prior `π₀ x₀`. -/
@[simp, grind =] theorem bayesPosterior_zero_apply (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    (x₀ : 𝒳) : (bayesPosterior M π₀).kernel 0 (Fin.elim0, x₀) = π₀ x₀ := by
  have hw : bayesWeight M π₀ 0 (Fin.elim0, x₀) = 1 := funext fun γ ↦ by
    dsimp only [bayesWeight]; rw [bayesDenom_zero, likelihood_zero, div_one]
    split_ifs <;> [exact ENNReal.ofReal_one; rfl]
  rw [bayesPosterior_kernel_eq, historyInitState_zero, hw, withDensity_one]
private lemma bayesPosterior_singleton_of_pos (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀] {t : ℕ}
    {h : History 𝒳 𝒰 P M.Rset t} (hpos : 0 < bayesDenom M π₀ t h) (γ : P) :
    ((bayesPosterior M π₀).kernel t h) {γ} = ENNReal.ofReal
      (likelihood M γ t h * (π₀ (historyInitState t h)).real {γ} / bayesDenom M π₀ t h) := by
  rw [bayesPosterior_kernel_eq, withDensity_apply _ (measurableSet_singleton γ),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm,
    bayesWeight_mul_prior_of_pos M π₀ hpos γ]

/-- Real-valued singleton evaluation of `bayesPosterior` via Bayes' theorem. -/
theorem bayesPosterior_real_singleton_of_pos (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀] {t : ℕ}
    {h : History 𝒳 𝒰 P M.Rset t} (hpos : 0 < bayesDenom M π₀ t h) (γ : P) :
    ((bayesPosterior M π₀).kernel t h).real {γ} =
      likelihood M γ t h * (π₀ (historyInitState t h)).real {γ} / bayesDenom M π₀ t h := by
  rw [measureReal_def, bayesPosterior_singleton_of_pos M π₀ hpos γ, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg (likelihood_nonneg M γ t h) measureReal_nonneg) hpos.le)]
/-- Likelihood-ratio upper bound on `bayesPosterior` when `θ` has positive likelihood, prior. -/
theorem bayesPosterior_real_singleton_le_div (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀] {θ : P}
    {t : ℕ} {h : History 𝒳 𝒰 P M.Rset t} (hl : 0 < likelihood M θ t h)
    (hπ₀ : 0 < (π₀ (historyInitState t h)).real {θ}) (γ : P) :
    ((bayesPosterior M π₀).kernel t h).real {γ} ≤
      (likelihood M γ t h * (π₀ (historyInitState t h)).real {γ}) /
        (likelihood M θ t h * (π₀ (historyInitState t h)).real {θ}) := by
  rw [bayesPosterior_real_singleton_of_pos M π₀ (bayesDenom_pos_of_pos M π₀ hl hπ₀) γ]
  exact div_le_div_of_nonneg_left (mul_nonneg (likelihood_nonneg M γ t h) measureReal_nonneg)
    (mul_pos hl hπ₀) (mul_measureReal_le_bayesDenom M π₀ θ t h)
/-- Almost-sure Bayes' rule formula under `trajMeasure M π μ θ x₀` when `0 < (π₀ x₀).real {θ}`. -/
theorem ae_bayesPosterior_real_singleton (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    (π : PosteriorRule M) (μ : RandomizedPolicy M) {θ : P} {x₀ : 𝒳}
    (hπ₀ : 0 < (π₀ x₀).real {θ}) (t : ℕ) (γ : P) :
    ∀ᵐ ω ∂trajMeasure M π μ θ x₀,
      ((bayesPosterior M π₀).kernel t (historyProj t ω)).real {γ} =
        likelihood M γ t (historyProj t ω) * (π₀ x₀).real {γ} /
          bayesDenom M π₀ t (historyProj t ω) := by
  filter_upwards [ae_bayesDenom_pos M π₀ π μ hπ₀ t, ae_stateVar_zero M π μ θ x₀] with ω hpos hx₀
  rw [bayesPosterior_real_singleton_of_pos M π₀ hpos γ, historyInitState_historyProj, hx₀]

/-- Deterministic expected period-`t` posterior belief `\pi_t(\gamma)`. -/
noncomputable def expectedPosterior (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (x₀ : 𝒳) (t : ℕ) (γ : P) : ℝ :=
  ∫ ω, (π.kernel t (historyProj t ω)).real {γ} ∂trajMeasure M π μ θ x₀
/-- Definitional formula for `expectedPosterior`. -/
theorem expectedPosterior_def (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳)
    (t : ℕ) (γ : P) : expectedPosterior M π μ θ x₀ t γ =
      ∫ ω, (π.kernel t (historyProj t ω)).real {γ} ∂trajMeasure M π μ θ x₀ := by rfl

/-- Tower-law identity equating `expectedPosterior` to `(trajMeasure ...).real {Θ_t = γ}`. -/
theorem expectedPosterior_eq_prob_paramVar_eq (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (x₀ : 𝒳) (t : ℕ) (γ : P) : expectedPosterior M π μ θ x₀ t γ =
      (trajMeasure M π μ θ x₀).real {ω | paramVar t ω = γ} := by
  classical
  have hS : MeasurableSet {ω : SampleSpace 𝒳 𝒰 P M.Rset | paramVar t ω = γ} :=
    (measurable_paramVar t) (measurableSet_singleton γ)
  rw [expectedPosterior_def, ← integral_indicator_one hS]
  let g (_ : History 𝒳 𝒰 P M.Rset t) (z : P × 𝒰 × ↥M.Rset × 𝒳) : ℝ := if z.1 = γ then 1 else 0
  have hg : Measurable (Function.uncurry g) := Measurable.ite
    (measurableSet_eq_fun measurable_snd.fst measurable_const) measurable_const measurable_const
  have hind (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
      ({ω' | paramVar t ω' = γ} : Set _).indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ) ω =
        g (historyProj t ω)
          (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω) := by
    dsimp only [g]; split_ifs with hγ <;> [exact Set.indicator_of_mem hγ 1;
      exact Set.indicator_of_notMem hγ 1]
  simp_rw [hind]; rw [integral_one_step_eq_integral_periodKernel_real M π μ θ x₀ t hg
    ⟨1, fun _ _ ↦ by dsimp [g]; split_ifs <;> norm_num⟩]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only; symm
  have hg_h : Measurable (g (historyProj t ω)) :=
    hg.comp (measurable_prodMk_left (x := historyProj t ω))
  rw [integral_periodKernel_real M π μ θ t (historyProj t ω) hg_h
    ⟨1, fun _ ↦ by dsimp [g]; split_ifs <;> norm_num⟩]
  have hinner (δ : P) : (∫ u, ∫ r, ∫ x', g (historyProj t ω) (δ, u, r, x')
      ∂M.transitionKernel θ ((historyProj t ω).2, u) ∂M.rewardKernel θ ((historyProj t ω).2, u)
      ∂μ.kernel t (historyProj t ω, δ)) = ({γ} : Set P).indicator (1 : P → ℝ) δ := by
    dsimp only [g]
    have hu (u : 𝒰) : (∫ r, ∫ _ : 𝒳, (if δ = γ then (1 : ℝ) else 0)
        ∂M.transitionKernel θ ((historyProj t ω).2, u)
        ∂M.rewardKernel θ ((historyProj t ω).2, u)) = if δ = γ then 1 else 0 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_congr_ae (ae_of_all _ hu), integral_const, probReal_univ, smul_eq_mul, one_mul]
    split_ifs with hδ <;> [exact (Set.indicator_of_mem hδ 1).symm;
      exact (Set.indicator_of_notMem hδ 1).symm]
  rw [integral_congr_ae (ae_of_all _ hinner), integral_indicator_one (measurableSet_singleton γ)]

/-- Complement identity `1 - expectedPosterior ... θ = (trajMeasure ...).real {Θ_t ≠ θ}`. -/
theorem one_sub_expectedPosterior_eq_prob_paramVar_ne (π : PosteriorRule M)
    (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳) (t : ℕ) :
    1 - expectedPosterior M π μ θ x₀ t θ =
      (trajMeasure M π μ θ x₀).real {ω | paramVar t ω ≠ θ} := by
  rw [expectedPosterior_eq_prob_paramVar_eq]
  let s : Set (SampleSpace 𝒳 𝒰 P M.Rset) := {ω | paramVar t ω = θ}
  have hs : MeasurableSet s := (measurable_paramVar t) (measurableSet_singleton θ)
  have hsum : (trajMeasure M π μ θ x₀).real s + (trajMeasure M π μ θ x₀).real sᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hs.compl, Set.union_compl_self, probReal_univ]
  rw [show {ω : SampleSpace 𝒳 𝒰 P M.Rset | paramVar t ω ≠ θ} = sᶜ by ext ω; simp [s]]; linarith

namespace ParametricMDP

private lemma prod_ac_jointKernel_of_pos {γ : P} {x : 𝒳} {u : 𝒰}
    (hfγ : ∀ r, 0 < M.f γ x u r) (hqγ : ∀ y, 0 < M.q γ x u y) :
    M.lam.prod M.eta ≪ M.jointKernel γ (x, u) := by
  rw [M.jointKernel_eq_withDensity_prod γ (x, u)]
  exact withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp
    (((M.measurable_f γ x u).comp measurable_fst).mul
      ((M.measurable_q γ x u).comp measurable_snd))).aemeasurable
    (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.mpr (mul_pos (hfγ z.1) (hqγ z.2))).ne')
/-- Strict positivity of `M.f γ x u` and `M.q γ x u` implies
`M.jointKernel θ (x, u) ≪ M.jointKernel γ (x, u)`. -/
theorem jointKernel_ac_of_pos {θ γ : P} {x : 𝒳} {u : 𝒰}
    (hfγ : ∀ r, 0 < M.f γ x u r) (hqγ : ∀ y, 0 < M.q γ x u y) :
    M.jointKernel θ (x, u) ≪ M.jointKernel γ (x, u) :=
  (M.jointKernel_ac θ (x, u)).trans (M.prod_ac_jointKernel_of_pos hfγ hqγ)
/-- Integral representation of `(M.jointKL θ γ x u).toReal` in terms of `MeasureTheory.llr`. -/
theorem toReal_jointKL_eq_integral_llr {θ γ : P} {x : 𝒳} {u : 𝒰}
    (hac : M.jointKernel θ (x, u) ≪ M.jointKernel γ (x, u)) :
    (M.jointKL θ γ x u).toReal =
      ∫ z, llr (M.jointKernel θ (x, u)) (M.jointKernel γ (x, u)) z ∂M.jointKernel θ (x, u) := by
  rw [M.jointKL_def]
  exact InformationTheory.toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ])

/-- When the densities of `θ` and `γ` at `(x, u)` are strictly positive, `llr` agrees almost
everywhere with the log-ratio of joint densities. -/
theorem llr_jointKernel_ae_eq_log_ratio {θ γ : P} {x : 𝒳} {u : 𝒰}
    (hfθ : ∀ r, 0 < M.f θ x u r) (hqθ : ∀ y, 0 < M.q θ x u y)
    (hfγ : ∀ r, 0 < M.f γ x u r) (hqγ : ∀ y, 0 < M.q γ x u y) :
    llr (M.jointKernel θ (x, u)) (M.jointKernel γ (x, u)) =ᵐ[M.jointKernel θ (x, u)]
      fun z ↦ Real.log ((M.f θ x u z.1 * M.q θ x u z.2) / (M.f γ x u z.1 * M.q γ x u z.2)) := by
  let ξ := M.lam.prod M.eta
  have hdiv_ξ : (M.jointKernel θ (x, u)).rnDeriv (M.jointKernel γ (x, u)) =ᵐ[ξ]
      fun z ↦ (M.jointKernel θ (x, u)).rnDeriv ξ z / (M.jointKernel γ (x, u)).rnDeriv ξ z :=
    (M.prod_ac_jointKernel_of_pos hfγ hqγ).ae_le
      (Measure.rnDeriv_eq_div (M.jointKernel_ac θ (x, u)) (M.jointKernel_ac γ (x, u)))
  refine (M.jointKernel_ac θ (x, u)).ae_le ?_
  filter_upwards [hdiv_ξ, M.rnDeriv_jointKernel θ (x, u), M.rnDeriv_jointKernel γ (x, u)]
    with z hz hθ hγ
  rw [llr_def]; dsimp only
  rw [hz, hθ, hγ, ENNReal.toReal_div, ENNReal.toReal_ofReal (mul_pos (hfθ z.1) (hqθ z.2)).le,
    ENNReal.toReal_ofReal (mul_pos (hfγ z.1) (hqγ z.2)).le]
/-- Integral representation of `(M.jointKL θ γ x u).toReal` as the one-step expectation of the
log-ratio of joint densities when both parameter densities are strictly positive. -/
theorem toReal_jointKL_eq_integral_log_ratio {θ γ : P} {x : 𝒳} {u : 𝒰}
    (hfθ : ∀ r, 0 < M.f θ x u r) (hqθ : ∀ y, 0 < M.q θ x u y)
    (hfγ : ∀ r, 0 < M.f γ x u r) (hqγ : ∀ y, 0 < M.q γ x u y) :
    (M.jointKL θ γ x u).toReal =
      ∫ z, Real.log ((M.f θ x u z.1 * M.q θ x u z.2) / (M.f γ x u z.1 * M.q γ x u z.2))
        ∂M.jointKernel θ (x, u) := by
  rw [M.toReal_jointKL_eq_integral_llr (M.jointKernel_ac_of_pos hfγ hqγ)]
  exact integral_congr_ae (M.llr_jointKernel_ae_eq_log_ratio hfθ hqθ hfγ hqγ)

end ParametricMDP

/-- Thompson sampling policy `\tau` applying `μ_opt γ x_t` for the sampled parameter `γ = Θ_t`. -/
noncomputable def thompsonPolicy {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) : RandomizedPolicy M :=
  stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible
/-- Definitional formula for `thompsonPolicy`. -/
theorem thompsonPolicy_def {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) :
    thompsonPolicy M hopt = stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible := by rfl
/-- Evaluation of `thompsonPolicy` at `(h, γ)` is the Dirac mass at `μ_opt γ h.2`. -/
@[simp, grind =] theorem thompsonPolicy_kernel_apply {β : ℝ} {ν : P → 𝒳 → ℝ}
    {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) (γ : P) :
    (thompsonPolicy M hopt).kernel t (h, γ) = Measure.dirac (μ_opt γ h.2) := by
  rw [thompsonPolicy_def, stationaryPolicy_kernel_apply]
/-- Oracle `\theta`-optimal policy `\mu^\theta` applying `μ_opt θ x_t` regardless of `Θ_t`. -/
noncomputable def oraclePolicy {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) : RandomizedPolicy M :=
  stationaryPolicy M (fun _ x ↦ μ_opt θ x) (fun _ ↦ hopt.μ_measurable θ)
    (fun _ x ↦ hopt.μ_admissible θ x)
/-- Definitional formula for `oraclePolicy`. -/
theorem oraclePolicy_def {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) :
    oraclePolicy M hopt θ = stationaryPolicy M (fun _ x ↦ μ_opt θ x)
      (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x) := by rfl
/-- Evaluation of `oraclePolicy` at `(h, γ)` is the Dirac mass at `μ_opt θ h.2`. -/
@[simp, grind =] theorem oraclePolicy_kernel_apply {β : ℝ} {ν : P → 𝒳 → ℝ}
    {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P)
    (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) (γ : P) :
    (oraclePolicy M hopt θ).kernel t (h, γ) = Measure.dirac (μ_opt θ h.2) := by
  rw [oraclePolicy_def, stationaryPolicy_kernel_apply]

/-- Under degenerate prior `(π₀ x₀) {θ} = 1`, `bayesPosterior` from `x₀` equals `dirac θ`. -/
theorem bayesPosterior_eq_dirac_of_degeneratePrior (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {θ : P} {x₀ : 𝒳} (hπ₀ : (π₀ x₀) {θ} = 1) {t : ℕ} {h : History 𝒳 𝒰 P M.Rset t}
    (hx : historyInitState t h = x₀) :
    (bayesPosterior M π₀).kernel t h = Measure.dirac θ := by
  have hprior_dir : π₀ (historyInitState t h) = Measure.dirac θ :=
    hx ▸ eq_dirac_of_measure_singleton_eq_one (π₀ x₀) hπ₀
  have hdir_one : (Measure.dirac θ).real {θ} = 1 := by
    rw [measureReal_def, Measure.dirac_apply' θ (measurableSet_singleton θ),
      Set.indicator_of_mem (Set.mem_singleton θ), Pi.one_apply, ENNReal.toReal_one]
  by_cases hpos : 0 < bayesDenom M π₀ t h
  · have hdenom : bayesDenom M π₀ t h = likelihood M θ t h := by
      rw [bayesDenom_def, hprior_dir]
      refine (Finset.sum_eq_single θ (fun γ _ hγ ↦ ?_)
        (fun habs ↦ (habs (Finset.mem_univ θ)).elim)).trans (by rw [hdir_one, mul_one])
      rw [measureReal_def, Measure.dirac_apply' θ (measurableSet_singleton γ),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hγ.symm),
        ENNReal.toReal_zero, mul_zero]
    refine eq_dirac_of_measure_singleton_eq_one _ ?_
    rw [bayesPosterior_singleton_of_pos M π₀ hpos θ, hprior_dir, hdenom,
      hdir_one, mul_one, div_self (hdenom ▸ hpos).ne', ENNReal.ofReal_one]
  · rw [bayesPosterior_kernel_of_not_pos M π₀ hpos, hprior_dir]

/-- Degenerate-prior path-law equivalence between Thompson sampling and `oraclePolicy`. -/
theorem trajMeasure_thompsonPolicy_eq_oraclePolicy_of_degeneratePrior (π₀ : Kernel 𝒳 P)
    [IsMarkovKernel π₀] {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) {θ : P} {x₀ : 𝒳} (hπ₀ : (π₀ x₀) {θ} = 1) :
    trajMeasure M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀ =
      trajMeasure M (bayesPosterior M π₀) (oraclePolicy M hopt θ) θ x₀ := by
  let π := bayesPosterior M π₀; let τ := thompsonPolicy M hopt; let μ_θ := oraclePolicy M hopt θ
  refine trajMeasure_eq_of_step_laws M π μ_θ θ x₀ (trajMeasure M π τ θ x₀)
    (trajMeasure_stateVar_zero_eq_one M π τ θ x₀) fun t ↦ ?_
  rw [map_historyProj_step_trajMeasure M π τ θ x₀ t]; refine Measure.compProd_congr ?_
  have hae : ∀ᵐ h ∂(trajMeasure M π τ θ x₀).map (historyProj t), historyInitState t h = x₀ := by
    rw [ae_map_iff (measurable_historyProj t).aemeasurable
      (measurableSet_eq_fun (measurable_historyInitState t) measurable_const)]
    filter_upwards [ae_stateVar_zero M π τ θ x₀] with ω hω; rw [historyInitState_historyProj, hω]
  filter_upwards [hae] with h hx; ext s hs
  have h1 : Measurable (s.indicator (1 : P × 𝒰 × ↥M.Rset × 𝒳 → ℝ≥0∞)) :=
    measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_periodKernel M π τ θ t h h1, lintegral_periodKernel M π μ_θ θ t h h1,
    bayesPosterior_eq_dirac_of_degeneratePrior M π₀ hπ₀ hx]
  have hm (pol : RandomizedPolicy M) : Measurable (fun γ : P ↦
      ∫⁻ u, ∫⁻ r, ∫⁻ x', s.indicator 1 (γ, u, r, x') ∂M.transitionKernel θ (h.2, u)
        ∂M.rewardKernel θ (h.2, u) ∂pol.kernel t (h, γ)) := Measurable.of_discrete
  rw [lintegral_dirac' θ (hm τ), lintegral_dirac' θ (hm μ_θ)]
  simp only [τ, μ_θ, thompsonPolicy_kernel_apply, oraclePolicy_kernel_apply]
/-- Degenerate-prior value optimality of Thompson sampling for `0 ≤ β < 1`. -/
theorem discountedValue0_thompsonPolicy_eq_of_degeneratePrior (π₀ : Kernel 𝒳 P)
    [IsMarkovKernel π₀] {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) {θ : P} {x₀ : 𝒳} (hπ₀ : (π₀ x₀) {θ} = 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    discountedValue0 M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ β x₀ = ν θ x₀ := by
  rw [discountedValue0_def,
    trajMeasure_thompsonPolicy_eq_oraclePolicy_of_degeneratePrior M π₀ hopt hπ₀,
    ← discountedValue0_def, oraclePolicy_def]
  exact discountedValue0_eq_of_constOptimal M (bayesPosterior M π₀) hβ0 hβ1 hopt θ x₀

namespace ParametricMDP

private lemma eta_univ_pos_aux : 0 < M.eta Set.univ := by
  rw [pos_iff_ne_zero]; intro h0; obtain ⟨u₀⟩ := M.nonempty_control
  have h1 := M.q_lintegral_eq_one (Classical.arbitrary P) (Classical.arbitrary 𝒳) u₀
  rw [Measure.measure_univ_eq_zero.mp h0, lintegral_zero_measure] at h1; exact zero_ne_one h1
private lemma lam_univ_pos_aux : 0 < M.lam Set.univ := by
  rw [pos_iff_ne_zero]; intro h0; obtain ⟨u₀⟩ := M.nonempty_control
  have h1 := M.f_lintegral_eq_one (Classical.arbitrary P) (Classical.arbitrary 𝒳) u₀
  rw [Measure.measure_univ_eq_zero.mp h0, lintegral_zero_measure] at h1; exact zero_ne_one h1

/-- Uniform density and relative-entropy identifiability condition around true parameter `θ`. -/
structure IsUniformlyIdentifiable (θ : P) : Prop where
  /-- Uniform positive lower bound on the reward density across all states, controls, rewards. -/
  f_inf_pos : ∀ γ, 0 < sInf (Set.range fun p : 𝒳 × 𝒰 × ↥M.Rset ↦ M.f γ p.1 p.2.1 p.2.2)
  /-- Uniform positive lower bound on the transition density across all states and controls. -/
  q_inf_pos : ∀ γ, 0 < sInf (Set.range fun p : 𝒳 × 𝒰 × 𝒳 ↦ M.q γ p.1 p.2.1 p.2.2)
  /-- Uniform positive lower bound on the one-step relative entropy from any `γ ≠ θ`. -/
  kl_inf_pos : ∀ γ, γ ≠ θ → 0 < ⨅ (x : 𝒳) (u : 𝒰), M.jointKL θ γ x u

/-- Equivalence between `kl_inf_pos` and the point-quantified positive constant formulation. -/
theorem kl_inf_pos_iff_exists_kl_lower_bound (θ : P) :
    (∀ γ, γ ≠ θ → 0 < ⨅ (x : 𝒳) (u : 𝒰), M.jointKL θ γ x u) ↔
      ∀ γ, γ ≠ θ → ∀ (_ : 𝒳) (_ : 𝒰),
        ∃ ε > 0, ENNReal.ofReal ε < ⨅ (x' : 𝒳) (u' : 𝒰), M.jointKL θ γ x' u' := by
  refine ⟨fun h γ hγ _ _ ↦ ?_, fun h γ hγ ↦ ?_⟩
  · set I : ℝ≥0∞ := ⨅ (x' : 𝒳) (u' : 𝒰), M.jointKL θ γ x' u'
    by_cases htop : I = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hr : 0 < I.toReal := ENNReal.toReal_pos (h γ hγ).ne' htop
      exact ⟨I.toReal / 2, half_pos hr, ((ENNReal.ofReal_lt_ofReal_iff hr).mpr
        (half_lt_self hr)).trans_eq (ENNReal.ofReal_toReal htop)⟩
  · obtain ⟨u₀⟩ := M.nonempty_control
    obtain ⟨_, _, hlt⟩ := h γ hγ (Classical.arbitrary 𝒳) u₀; exact lt_of_le_of_lt zero_le hlt

namespace IsUniformlyIdentifiable

variable {M} {θ : P}

/-- Existence of a uniform positive lower bound on `M.f γ` across all `(x, u, r)`. -/
theorem exists_f_lower_bound (h : M.IsUniformlyIdentifiable θ) (γ : P) :
    ∃ c > 0, ∀ (x : 𝒳) (u : 𝒰) (r : ↥M.Rset), c ≤ M.f γ x u r :=
  have := M.nonempty_control
  ⟨_, h.f_inf_pos γ, fun x u r ↦ csInf_le
    ⟨0, by rintro _ ⟨p, rfl⟩; exact M.f_nonneg γ p.1 p.2.1 p.2.2⟩ ⟨(x, u, r), rfl⟩⟩
/-- Existence of a uniform positive lower bound on `M.q γ` across all `(x, u, y)`. -/
theorem exists_q_lower_bound (h : M.IsUniformlyIdentifiable θ) (γ : P) :
    ∃ c > 0, ∀ (x : 𝒳) (u : 𝒰) (y : 𝒳), c ≤ M.q γ x u y :=
  have := M.nonempty_control
  ⟨_, h.q_inf_pos γ, fun x u y ↦ csInf_le
    ⟨0, by rintro _ ⟨p, rfl⟩; exact M.q_nonneg γ p.1 p.2.1 p.2.2⟩ ⟨(x, u, y), rfl⟩⟩
/-- Pointwise strict positivity of the reward density `M.f γ x u r`. -/
theorem f_pos (h : M.IsUniformlyIdentifiable θ) (γ : P) (x : 𝒳) (u : 𝒰) (r : ↥M.Rset) :
    0 < M.f γ x u r := by
  obtain ⟨c, hc, hle⟩ := h.exists_f_lower_bound γ; exact lt_of_lt_of_le hc (hle x u r)
/-- Pointwise strict positivity of the transition density `M.q γ x u y`. -/
theorem q_pos (h : M.IsUniformlyIdentifiable θ) (γ : P) (x : 𝒳) (u : 𝒰) (y : 𝒳) :
    0 < M.q γ x u y := by
  obtain ⟨c, hc, hle⟩ := h.exists_q_lower_bound γ; exact lt_of_lt_of_le hc (hle x u y)
/-- Mutual absolute continuity `M.jointKernel θ (x, u) ≪ M.jointKernel γ (x, u)`. -/
theorem jointKernel_ac_jointKernel (h : M.IsUniformlyIdentifiable θ) (γ : P) (x : 𝒳) (u : 𝒰) :
    M.jointKernel θ (x, u) ≪ M.jointKernel γ (x, u) :=
  M.jointKernel_ac_of_pos (h.f_pos γ x u) (h.q_pos γ x u)
/-- Strict positivity of `M.jointKL θ γ x u` for any `γ ≠ θ` and `(x, u)`. -/
theorem jointKL_pos (h : M.IsUniformlyIdentifiable θ) {γ : P} (hγ : γ ≠ θ) (x : 𝒳) (u : 𝒰) :
    0 < M.jointKL θ γ x u :=
  lt_of_lt_of_le (h.kl_inf_pos γ hγ) (iInf_le_of_le x (iInf_le _ u))
/-- Point-quantified strict positive lower bound on the infimum of `M.jointKL θ γ` for `γ ≠ θ`. -/
theorem exists_kl_lower_bound (h : M.IsUniformlyIdentifiable θ) :
    ∀ γ, γ ≠ θ → ∀ (_ : 𝒳) (_ : 𝒰),
      ∃ ε > 0, ENNReal.ofReal ε < ⨅ (x' : 𝒳) (u' : 𝒰), M.jointKL θ γ x' u' :=
  (M.kl_inf_pos_iff_exists_kl_lower_bound θ).mp h.kl_inf_pos
/-- Finiteness of `M.eta Set.univ < ⊤` forced by the uniform positive lower bound on `M.q`. -/
theorem eta_univ_lt_top (h : M.IsUniformlyIdentifiable θ) : M.eta Set.univ < ⊤ := by
  obtain ⟨u₀⟩ := M.nonempty_control; obtain ⟨c, hc, hle⟩ := h.exists_q_lower_bound θ
  have hmul : ENNReal.ofReal c * M.eta Set.univ ≤ 1 := (lintegral_const _).symm.le.trans
    ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hle (Classical.arbitrary 𝒳) u₀ y)).trans_eq
      (M.q_lintegral_eq_one θ _ u₀))
  rw [lt_top_iff_ne_top]; intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hmul
  exact ENNReal.one_ne_top (top_le_iff.mp hmul)
/-- Strict positivity of `M.eta Set.univ` under `IsUniformlyIdentifiable`. -/
theorem eta_univ_pos (h : M.IsUniformlyIdentifiable θ) : 0 < M.eta Set.univ :=
  (ENNReal.toReal_pos_iff.mp (ENNReal.toReal_pos M.eta_univ_pos_aux.ne' h.eta_univ_lt_top.ne)).1
/-- Finiteness of `M.lam Set.univ < ⊤` forced by the uniform positive lower bound on `M.f`. -/
theorem lam_univ_lt_top (h : M.IsUniformlyIdentifiable θ) : M.lam Set.univ < ⊤ := by
  obtain ⟨u₀⟩ := M.nonempty_control; obtain ⟨c, hc, hle⟩ := h.exists_f_lower_bound θ
  have hmul : ENNReal.ofReal c * M.lam Set.univ ≤ 1 := (lintegral_const _).symm.le.trans
    ((lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal (hle (Classical.arbitrary 𝒳) u₀ r)).trans_eq
      (M.f_lintegral_eq_one θ _ u₀))
  rw [lt_top_iff_ne_top]; intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hmul
  exact ENNReal.one_ne_top (top_le_iff.mp hmul)
/-- Strict positivity of `M.lam Set.univ` under `IsUniformlyIdentifiable`. -/
theorem lam_univ_pos (h : M.IsUniformlyIdentifiable θ) : 0 < M.lam Set.univ :=
  (ENNReal.toReal_pos_iff.mp (ENNReal.toReal_pos M.lam_univ_pos_aux.ne' h.lam_univ_lt_top.ne)).1
/-- Deterministic positivity of `bayesDenom` whenever initial prior weight on `θ` is positive. -/
theorem bayesDenom_pos (h : M.IsUniformlyIdentifiable θ) (π₀ : Kernel 𝒳 P) {t : ℕ}
    {hist : History 𝒳 𝒰 P M.Rset t} (hπ₀ : 0 < (π₀ (historyInitState t hist)).real {θ}) :
    0 < bayesDenom M π₀ t hist :=
  bayesDenom_pos_of_pos M π₀
    (likelihood_pos_of_pos M θ t hist (fun _ ↦ h.f_pos θ _ _ _) (fun _ ↦ h.q_pos θ _ _ _)) hπ₀

end IsUniformlyIdentifiable
end ParametricMDP
end Papers.arxiv_2405_08253

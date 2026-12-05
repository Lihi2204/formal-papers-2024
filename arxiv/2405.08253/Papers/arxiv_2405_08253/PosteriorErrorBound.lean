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

public import PaperLib.Probability.Martingale.Azuma
public import Papers.arxiv_2405_08253.ThompsonSampling

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Exponential Posterior Error Bound under Uniform Identifiability

Formalizes `arXiv:2405.08253v4` Section 5 (Lemma 5.2) unconditionally under
`IsUniformlyIdentifiable θ` and `0 < (π₀ x₀).real {θ}` via two-step Hellinger affinity
contraction under standard Lean axioms, together with the log-likelihood-ratio submartingale
decomposition and Azuma-Hoeffding tail bound under uniform upper density bounds.

## Main declarations

* `Papers.«arxiv-2405.08253».likelihoodRatioSqrt`, `Papers.«arxiv-2405.08253».maxPolicyAffinity`,
  `Papers.«arxiv-2405.08253».exists_two_step_hellinger_contraction`: square-root likelihood-ratio
  process and two-step Hellinger affinity contraction under uniform identifiability.
* `Papers.«arxiv-2405.08253».kim_posterior_error_bound`,
  `Papers.«arxiv-2405.08253».kim_expectedPosterior_error_bound`,
  `Papers.«arxiv-2405.08253».kim_paramVar_ne_prob_bound`: unconditional exponential posterior error
  and incorrect-sampling probability bounds.
* `Papers.«arxiv-2405.08253».stepDensityRatio`, `Papers.«arxiv-2405.08253».llrSumProcess`,
  `Papers.«arxiv-2405.08253».llrMartingale`, `Papers.«arxiv-2405.08253».llrPredictableDrift`,
  `Papers.«arxiv-2405.08253».submartingale_llrSumProcess`,
  `Papers.«arxiv-2405.08253».kim_posterior_error_bound_of_bounded_densities`: Doob-Meyer
  submartingale decomposition and Azuma-Hoeffding bound under explicit uniform upper density bounds.

## Source correspondence

* `TS_DIH_20260921_noformat.tex` (`arXiv:2405.08253v4`):
  Section 5 (Assumption 2, Lemma 5.2) and the appendix proof of Lemma 5.2. See
  `README.md#formalization-notes` for details on the Hellinger-contraction repair of the
  unbounded-LLR step.
-/

public section

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2405_08253

private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have ha := hf a (Finset.mem_cons_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hadd : √(f a + ∑ i ∈ s, f i) ≤ √(f a) + √(∑ i ∈ s, f i) := by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt (Finset.sum_nonneg hs)]
      linarith [mul_nonneg (Real.sqrt_nonneg (f a)) (Real.sqrt_nonneg (∑ i ∈ s, f i))]
    rw [Finset.sum_cons, Finset.sum_cons]; exact hadd.trans (by linarith [ih hs])

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ hne ih =>
    simp_rw [Finset.sup'_cons hne]
    exact (hf a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma exp_decay_of_two_step {f : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hf0 : f 0 ≤ 1) (hf1 : f 1 ≤ 1) (hstep : ∀ t, f (t + 2) ≤ ρ * f t) :
    ∃ C > 0, ∃ b > 0, ∀ t : ℕ, f t ≤ C * Real.exp (-b * (t : ℝ)) := by
  have hpow (t : ℕ) : f t ≤ ρ ^ (t / 2) := by
    induction t using Nat.strongRecOn with
    | ind n ih => match n with
      | 0 => simpa using hf0 | 1 => simpa using hf1
      | k + 2 => rw [Nat.add_div_right k zero_lt_two, pow_succ']
                 exact (hstep k).trans (mul_le_mul_of_nonneg_left (ih k (by omega)) hρ0.le)
  let b : ℝ := -Real.log ρ / 2
  have hb : 0 < b := by dsimp [b]; linarith [Real.log_neg hρ0 hρ1]
  refine ⟨Real.exp b, Real.exp_pos b, b, hb, fun t ↦ (hpow t).trans ?_⟩
  have hρ : ρ = Real.exp (-2 * b) := by
    dsimp [b]; rw [show -2 * (-Real.log ρ / 2) = Real.log ρ by ring, Real.exp_log hρ0]
  have hdiv : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : t ≤ 2 * (t / 2) + 1)
  rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)

private lemma integrable_bd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
private lemma integral_const_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) : ∫ _, c ∂μ = c := by
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
private lemma lintegral_const_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ≥0∞) : ∫⁻ _, c ∂μ = c := by
  rw [lintegral_const, measure_univ, mul_one]

section MainBody
variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

private noncomputable abbrev jDens (γ : P) (x : 𝒳) (u : 𝒰) (r : ↥M.Rset) (y : 𝒳) : ℝ :=
  M.f γ x u r * M.q γ x u y
private noncomputable abbrev jSqrt (θ γ : P) (x : 𝒳) (u : 𝒰) (r : ↥M.Rset) (y : 𝒳) : ℝ :=
  √(jDens M γ x u r y / jDens M θ x u r y)
private noncomputable abbrev jLog (θ γ : P) (x : 𝒳) (u : 𝒰) (r : ↥M.Rset) (y : 𝒳) : ℝ :=
  Real.log (jDens M θ x u r y / jDens M γ x u r y)
private lemma measurable_jDens_at (γ : P) (x : 𝒳) (u : 𝒰) :
    Measurable (fun z : ↥M.Rset × 𝒳 ↦ jDens M γ x u z.1 z.2) :=
  ((M.measurable_f γ x u).comp measurable_fst).mul ((M.measurable_q γ x u).comp measurable_snd)
private lemma measurable_jDens_step (γ : P) :
    Measurable (fun p : 𝒳 × 𝒰 × ↥M.Rset × 𝒳 ↦ jDens M γ p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  ((M.f_measurable γ).comp ((measurable_fst.prodMk measurable_snd.fst).prodMk
    measurable_snd.snd.fst)).mul ((M.q_measurable γ).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.snd))
private lemma integrable_prob_singleton (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (x₀ : 𝒳) (t : ℕ) (γ : P) :
    Integrable (fun ω ↦ (π.kernel t (historyProj t ω)).real {γ}) (trajMeasure M π μ θ x₀) :=
  integrable_bd (by
    simp_rw [measureReal_def]; exact ENNReal.measurable_toReal.comp
      ((Kernel.measurable_coe (π.kernel t) (measurableSet_singleton γ)).comp
        (measurable_historyProj t))) 1 fun _ ↦ by
    rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-! ### Part 1: Unconditional Lemma `KimLemma` via two-step Hellinger contraction -/

/-- Square-root likelihood ratio `√(L_t^γ(h) / L_t^θ(h))` at period-`t` history `h`. -/
noncomputable def likelihoodRatioSqrt (θ γ : P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) : ℝ :=
  √(likelihood M γ t h / likelihood M θ t h)
/-- Definitional formula for `likelihoodRatioSqrt`. -/
theorem likelihoodRatioSqrt_def (θ γ : P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) :
    likelihoodRatioSqrt M θ γ t h = √(likelihood M γ t h / likelihood M θ t h) := by rfl
/-- At period `0`, `likelihoodRatioSqrt M θ γ 0 h = 1`. -/
@[simp, grind =] theorem likelihoodRatioSqrt_zero (θ γ : P) (h : History 𝒳 𝒰 P M.Rset 0) :
    likelihoodRatioSqrt M θ γ 0 h = 1 := by simp [likelihoodRatioSqrt_def]
/-- Nonnegativity of `likelihoodRatioSqrt`. -/
theorem likelihoodRatioSqrt_nonneg (θ γ : P) (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) :
    0 ≤ likelihoodRatioSqrt M θ γ t h := Real.sqrt_nonneg _
/-- Measurability of `likelihoodRatioSqrt M θ γ t`. -/
@[fun_prop] theorem measurable_likelihoodRatioSqrt (θ γ : P) (t : ℕ) :
    Measurable (likelihoodRatioSqrt M θ γ t) := Real.continuous_sqrt.measurable.comp
  ((measurable_likelihood M γ t).div (measurable_likelihood M θ t))
/-- One-step trajectory recursion for `likelihoodRatioSqrt` along `historyProj`. -/
theorem likelihoodRatioSqrt_historyProj_succ (θ γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    likelihoodRatioSqrt M θ γ (t + 1) (historyProj (t + 1) ω) =
      likelihoodRatioSqrt M θ γ t (historyProj t ω) *
        √((M.f γ (stateVar t ω) (controlVar t ω) (rewardVar t ω) *
            M.q γ (stateVar t ω) (controlVar t ω) (stateVar (t + 1) ω)) /
          (M.f θ (stateVar t ω) (controlVar t ω) (rewardVar t ω) *
            M.q θ (stateVar t ω) (controlVar t ω) (stateVar (t + 1) ω))) := by
  rw [likelihoodRatioSqrt_def, likelihoodRatioSqrt_def, likelihood_historyProj_succ,
    likelihood_historyProj_succ, mul_div_mul_comm,
    Real.sqrt_mul (div_nonneg (likelihood_nonneg M γ t _) (likelihood_nonneg M θ t _))]

/-- Pointwise posterior-error dominance by `likelihoodRatioSqrt` under identifiability. -/
theorem one_sub_bayesPosterior_real_singleton_le_sum (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    [DecidableEq P] {θ : P} (h_id : M.IsUniformlyIdentifiable θ) {t : ℕ}
    {h : History 𝒳 𝒰 P M.Rset t} (hπ₀ : 0 < (π₀ (historyInitState t h)).real {θ}) :
    1 - ((bayesPosterior M π₀).kernel t h).real {θ} ≤ ∑ γ ∈ Finset.univ.erase θ,
      √((π₀ (historyInitState t h)).real {γ} / (π₀ (historyInitState t h)).real {θ}) *
        likelihoodRatioSqrt M θ γ t h := by
  have hlθ := likelihood_pos_of_pos M θ t h (fun _ ↦ h_id.f_pos θ _ _ _)
    (fun _ ↦ h_id.q_pos θ _ _ _)
  have hden := h_id.bayesDenom_pos π₀ hπ₀
  let u := likelihood M θ t h * (π₀ (historyInitState t h)).real {θ}
  let v := ∑ γ ∈ Finset.univ.erase θ, likelihood M γ t h * (π₀ (historyInitState t h)).real {γ}
  have hu : 0 < u := mul_pos hlθ hπ₀
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (likelihood_nonneg _ _ _ _) measureReal_nonneg
  have hden_eq : bayesDenom M π₀ t h = u + v := by
    rw [bayesDenom_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ θ)]
  have hsub : 1 - ((bayesPosterior M π₀).kernel t h).real {θ} = v / (u + v) := by
    rw [bayesPosterior_real_singleton_of_pos M π₀ hden θ, hden_eq]
    change 1 - u / (u + v) = v / (u + v); field_simp [(hden_eq ▸ hden).ne']; ring
  have hdiv : v / (u + v) ≤ √(v / u) := by
    rw [← Real.sqrt_sq (div_nonneg hv (by linarith : 0 < u + v).le), div_pow]
    exact Real.sqrt_le_sqrt
      ((div_le_div_iff₀ (pow_pos (by linarith) 2) hu).mpr (by nlinarith [mul_nonneg hu.le hv]))
  have hquot : v / u = ∑ γ ∈ Finset.univ.erase θ,
      ((π₀ (historyInitState t h)).real {γ} / (π₀ (historyInitState t h)).real {θ}) *
        (likelihood M γ t h / likelihood M θ t h) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    dsimp only [u]
    rw [mul_comm (likelihood M γ t h), mul_comm (likelihood M θ t h), mul_div_mul_comm]
  refine (hsub ▸ hdiv).trans ?_; rw [hquot]
  refine (sqrt_sum_le_sum_sqrt _ fun _ _ ↦ mul_nonneg (div_nonneg measureReal_nonneg hπ₀.le)
    (div_nonneg (likelihood_nonneg M _ t h) hlθ.le)).trans_eq (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [Real.sqrt_mul (div_nonneg measureReal_nonneg hπ₀.le), likelihoodRatioSqrt_def]

/-- Maximum one-step Hellinger affinity between `θ` and `γ` over optimal controls `μ_opt θ' x`. -/
noncomputable def maxPolicyAffinity (μ_opt : P → 𝒳 → 𝒰) (θ γ : P) (x : 𝒳) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun θ' : P ↦
    hellingerAffinity (M.jointKernel θ (x, μ_opt θ' x)) (M.jointKernel γ (x, μ_opt θ' x))
/-- Definitional formula for `maxPolicyAffinity`. -/
theorem maxPolicyAffinity_def (μ_opt : P → 𝒳 → 𝒰) (θ γ : P) (x : 𝒳) :
    maxPolicyAffinity M μ_opt θ γ x = Finset.univ.sup' Finset.univ_nonempty fun θ' : P ↦
      hellingerAffinity (M.jointKernel θ (x, μ_opt θ' x)) (M.jointKernel γ (x, μ_opt θ' x)) :=
  by rfl
/-- Pointwise dominance of `maxPolicyAffinity` over every candidate parameter `θ'`. -/
theorem hellingerAffinity_le_maxPolicyAffinity (μ_opt : P → 𝒳 → 𝒰) (θ γ θ' : P) (x : 𝒳) :
    hellingerAffinity (M.jointKernel θ (x, μ_opt θ' x)) (M.jointKernel γ (x, μ_opt θ' x)) ≤
      maxPolicyAffinity M μ_opt θ γ x :=
  Finset.le_sup' (fun δ : P ↦
    hellingerAffinity (M.jointKernel θ (x, μ_opt δ x)) (M.jointKernel γ (x, μ_opt δ x)))
    (Finset.mem_univ θ')
/-- Nonnegativity of `maxPolicyAffinity`. -/
theorem maxPolicyAffinity_nonneg (μ_opt : P → 𝒳 → 𝒰) (θ γ : P) (x : 𝒳) :
    0 ≤ maxPolicyAffinity M μ_opt θ γ x := (hellingerAffinity_nonneg _ _).trans
  (hellingerAffinity_le_maxPolicyAffinity M μ_opt θ γ (Classical.arbitrary P) x)
/-- `maxPolicyAffinity` never exceeds `1`. -/
theorem maxPolicyAffinity_le_one (μ_opt : P → 𝒳 → 𝒰) (θ γ : P) (x : 𝒳) :
    maxPolicyAffinity M μ_opt θ γ x ≤ 1 := Finset.sup'_le _ _ fun _ _ ↦ hellingerAffinity_le_one _ _
/-- Under `IsUniformlyIdentifiable θ` and `γ ≠ θ`, `maxPolicyAffinity M μ_opt θ γ x < 1`. -/
theorem maxPolicyAffinity_lt_one (μ_opt : P → 𝒳 → 𝒰) {θ γ : P}
    (h_id : M.IsUniformlyIdentifiable θ) (hγ : γ ≠ θ) (x : 𝒳) :
    maxPolicyAffinity M μ_opt θ γ x < 1 := (Finset.sup'_lt_iff _).mpr fun θ' _ ↦
  M.hellingerAffinity_jointKernel_lt_one_of_kl_pos (h_id.jointKL_pos hγ x (μ_opt θ' x))
/-- Measurability of `maxPolicyAffinity M μ_opt θ γ` under `IsBellmanOptimal`. -/
theorem measurable_maxPolicyAffinity {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ γ : P) :
    Measurable (maxPolicyAffinity M μ_opt θ γ) := measurable_finset_sup' Finset.univ_nonempty
  fun θ' _ ↦ (M.measurable_hellingerAffinity_jointKernel θ γ).comp
    (measurable_id.prodMk (hopt.μ_measurable θ'))
/-- Under `IsUniformlyIdentifiable θ` and `γ ≠ θ`,
`∫ y, (1 - (maxPolicyAffinity M μ_opt θ γ y) ^ 2) ∂M.eta > 0`. -/
theorem integral_one_sub_maxPolicyAffinity_sq_pos {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) {θ γ : P}
    (h_id : M.IsUniformlyIdentifiable θ) (hγ : γ ≠ θ) :
    0 < ∫ y, (1 - (maxPolicyAffinity M μ_opt θ γ y) ^ 2) ∂M.eta := by
  have : IsFiniteMeasure M.eta := ⟨h_id.eta_univ_lt_top⟩
  let g : 𝒳 → ℝ := fun y ↦ 1 - (maxPolicyAffinity M μ_opt θ γ y) ^ 2
  have hg_pos (y : 𝒳) : 0 < g y := by
    dsimp only [g]
    nlinarith [maxPolicyAffinity_nonneg M μ_opt θ γ y, maxPolicyAffinity_lt_one M μ_opt h_id hγ y]
  have hg_int : Integrable g M.eta := integrable_bd
    (measurable_const.sub ((measurable_maxPolicyAffinity M hopt θ γ).pow_const 2)) 1 fun y ↦ by
      rw [abs_of_pos (hg_pos y)]; dsimp only [g]
      nlinarith [sq_nonneg (maxPolicyAffinity M μ_opt θ γ y)]
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hg_pos y).le) hg_int,
    show Function.support g = Set.univ from Set.eq_univ_iff_forall.mpr fun y ↦ (hg_pos y).ne']
  exact h_id.eta_univ_pos

private lemma lintegral_jSqrt_jointKernel {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (γ : P) (x : 𝒳) (u : 𝒰) :
    (∫⁻ r, ∫⁻ y, ENNReal.ofReal (jSqrt M θ γ x u r y)
      ∂M.transitionKernel θ (x, u) ∂M.rewardKernel θ (x, u)) = ENNReal.ofReal
        (hellingerAffinity (M.jointKernel θ (x, u)) (M.jointKernel γ (x, u))) := by
  let φ : ↥M.Rset × 𝒳 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (jSqrt M θ γ x u z.1 z.2)
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
    ((measurable_jDens_at M γ x u).div (measurable_jDens_at M θ x u)))
  change (∫⁻ r, ∫⁻ y, φ (r, y) ∂M.transitionKernel θ (x, u) ∂M.rewardKernel θ (x, u)) = _
  rw [← M.lintegral_jointKernel θ (x, u) hφ, M.lintegral_jointKernel_eq_prod θ (x, u) hφ]
  have hcongr (z : ↥M.Rset × 𝒳) : ENNReal.ofReal (jDens M θ x u z.1 z.2) * φ z =
      ENNReal.ofReal (√(jDens M θ x u z.1 z.2 * jDens M γ x u z.1 z.2)) := by
    have hpθ := mul_pos (h_id.f_pos θ x u z.1) (h_id.q_pos θ x u z.2)
    dsimp only [φ, jSqrt]; rw [← ENNReal.ofReal_mul hpθ.le, ← Real.sqrt_sq hpθ.le,
      ← Real.sqrt_mul (sq_nonneg _), sq, mul_assoc, mul_div_cancel₀ _ hpθ.ne']
  have hint_prod (δ : P) :
      Integrable (fun z : ↥M.Rset × 𝒳 ↦ jDens M δ x u z.1 z.2) (M.lam.prod M.eta) := by
    refine ⟨(measurable_jDens_at M δ x u).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [show (∫⁻ z, ‖jDens M δ x u z.1 z.2‖ₑ ∂(M.lam.prod M.eta)) = ∫⁻ _, 1 ∂M.jointKernel δ (x, u)
      from by rw [M.lintegral_jointKernel_eq_prod δ (x, u) measurable_const]; exact
        lintegral_congr fun z ↦ by rw [mul_one, Real.eNorm_of_nonneg
          (mul_nonneg (M.f_nonneg _ _ _ _) (M.q_nonneg _ _ _ _))]]
    rw [lintegral_const_prob]; exact ENNReal.one_lt_top
  have hint : Integrable (fun z ↦ √(jDens M θ x u z.1 z.2 * jDens M γ x u z.1 z.2))
      (M.lam.prod M.eta) := ((hint_prod θ).add (hint_prod γ)).mono'
    (Real.continuous_sqrt.measurable.comp ((measurable_jDens_at M θ x u).mul
      (measurable_jDens_at M γ x u))).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      have ha := mul_nonneg (M.f_nonneg θ x u z.1) (M.q_nonneg θ x u z.2)
      have hb := mul_nonneg (M.f_nonneg γ x u z.1) (M.q_nonneg γ x u z.2)
      dsimp only [Pi.add_apply, jDens] at ha hb ⊢
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (add_nonneg ha hb)]
      exact Real.sqrt_le_sqrt
        (by nlinarith [sq_nonneg (jDens M θ x u z.1 z.2 - jDens M γ x u z.1 z.2)]))
  simp_rw [hcongr]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _),
    ← M.hellingerAffinity_jointKernel_eq_integral θ γ x u]

private lemma lintegral_one_step_sqrt_ratio (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ γ : P) (x₀ : 𝒳) (t : ℕ) {ψ : 𝒳 → ℝ≥0∞} (hψ : Measurable ψ) {B : 𝒳 → ℝ≥0∞}
    (hC : ∀ (h : History 𝒳 𝒰 P M.Rset t) (δ : P),
      (∫⁻ u, ∫⁻ r, ∫⁻ y, ENNReal.ofReal (jSqrt M θ γ h.2 u r y) * ψ y
        ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u) ∂μ.kernel t (h, δ)) ≤
        B h.2) :
    (∫⁻ ω, ENNReal.ofReal (likelihoodRatioSqrt M θ γ (t + 1) (historyProj (t + 1) ω)) *
      ψ (stateVar (t + 1) ω) ∂trajMeasure M π μ θ x₀) ≤
      ∫⁻ ω, ENNReal.ofReal (likelihoodRatioSqrt M θ γ t (historyProj t ω)) * B (stateVar t ω)
        ∂trajMeasure M π μ θ x₀ := by
  let g (h : History 𝒳 𝒰 P M.Rset t) (z : P × 𝒰 × ↥M.Rset × 𝒳) : ℝ≥0∞ :=
    ENNReal.ofReal (likelihoodRatioSqrt M θ γ t h) *
      (ENNReal.ofReal (jSqrt M θ γ h.2 z.2.1 z.2.2.1 z.2.2.2) * ψ z.2.2.2)
  have hg : Measurable (Function.uncurry g) :=
    (ENNReal.measurable_ofReal.comp ((measurable_likelihoodRatioSqrt M θ γ t).comp
      measurable_fst)).mul (((ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
        ((measurable_jDens_step M γ).div (measurable_jDens_step M θ)))).comp
        (measurable_fst.snd.prodMk measurable_snd.snd)).mul (hψ.comp measurable_snd.snd.snd.snd))
  have hstep (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
      ENNReal.ofReal (likelihoodRatioSqrt M θ γ (t + 1) (historyProj (t + 1) ω)) *
        ψ (stateVar (t + 1) ω) = g (historyProj t ω)
          (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω) := by
    rw [likelihoodRatioSqrt_historyProj_succ,
      ENNReal.ofReal_mul (likelihoodRatioSqrt_nonneg M θ γ t _), mul_assoc]
    simp only [g, jSqrt, jDens, historyProj_eq_snd, paramVar_apply, controlVar_apply,
      rewardVar_apply, stateVar_apply]
  simp_rw [hstep]; rw [lintegral_one_step_eq_lintegral_periodKernel M π μ θ x₀ t hg]
  refine lintegral_mono fun ω ↦ ?_
  rw [lintegral_periodKernel M π μ θ t (historyProj t ω)
    (show Measurable (g (historyProj t ω)) from hg.comp measurable_prodMk_left)]
  let c := ENNReal.ofReal (likelihoodRatioSqrt M θ γ t (historyProj t ω))
  have hinner (δ : P) : (∫⁻ u, ∫⁻ r, ∫⁻ y, g (historyProj t ω) (δ, u, r, y)
      ∂M.transitionKernel θ ((historyProj t ω).2, u)
      ∂M.rewardKernel θ ((historyProj t ω).2, u) ∂μ.kernel t (historyProj t ω, δ)) ≤
      c * B (stateVar t ω) := by
    simp_rw [show ∀ u r, (∫⁻ y, g (historyProj t ω) (δ, u, r, y)
        ∂M.transitionKernel θ ((historyProj t ω).2, u)) = c * ∫⁻ y, ENNReal.ofReal
          (jSqrt M θ γ (historyProj t ω).2 u r y) * ψ y
        ∂M.transitionKernel θ ((historyProj t ω).2, u) from
      fun _ _ ↦ lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
    simp_rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top, ← historyProj_eq_snd]
    exact mul_le_mul_right (hC (historyProj t ω) δ) c
  exact (lintegral_mono hinner).trans (lintegral_const_prob _ _).le

private lemma lintegral_likelihoodRatioSqrt_le_one (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (γ : P) (x₀ : 𝒳) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (likelihoodRatioSqrt M θ γ t (historyProj t ω))
      ∂trajMeasure M π μ θ x₀ ≤ 1 := by
  induction t with
  | zero =>
    simp_rw [likelihoodRatioSqrt_zero, ENNReal.ofReal_one, lintegral_const_prob]
    exact le_rfl
  | succ t ih =>
    have hstep := lintegral_one_step_sqrt_ratio M π μ θ γ x₀ t measurable_const
      (ψ := fun _ ↦ 1) (B := fun _ ↦ 1) fun h δ ↦ (lintegral_mono fun u ↦ by
        simp_rw [mul_one, lintegral_jSqrt_jointKernel M h_id γ h.2 u]
        exact ENNReal.ofReal_le_one.mpr (hellingerAffinity_le_one _ _)).trans
        (lintegral_const_prob _ _).le
    simp_rw [mul_one] at hstep; exact hstep.trans ih

/-- Integrability of `likelihoodRatioSqrt M θ γ t (historyProj t ·)` under `trajMeasure`. -/
theorem integrable_likelihoodRatioSqrt (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (γ : P) (x₀ : 𝒳) (t : ℕ) :
    Integrable (fun ω ↦ likelihoodRatioSqrt M θ γ t (historyProj t ω))
      (trajMeasure M π μ θ x₀) := by
  refine ⟨((measurable_likelihoodRatioSqrt M θ γ t).comp
    (measurable_historyProj t)).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [show (∫⁻ ω, ‖likelihoodRatioSqrt M θ γ t (historyProj t ω)‖ₑ ∂trajMeasure M π μ θ x₀) =
      ∫⁻ ω, ENNReal.ofReal (likelihoodRatioSqrt M θ γ t (historyProj t ω))
        ∂trajMeasure M π μ θ x₀ from
    lintegral_congr fun _ ↦ Real.eNorm_of_nonneg (likelihoodRatioSqrt_nonneg M θ γ t _)]
  exact (lintegral_likelihoodRatioSqrt_le_one M π μ h_id γ x₀ t).trans_lt ENNReal.one_lt_top

/-- Uniform expectation bound `∫ ω, likelihoodRatioSqrt M θ γ t (historyProj t ω) ∂Q ≤ 1`. -/
theorem integral_likelihoodRatioSqrt_le_one (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (γ : P) (x₀ : 𝒳) (t : ℕ) :
    ∫ ω, likelihoodRatioSqrt M θ γ t (historyProj t ω) ∂trajMeasure M π μ θ x₀ ≤ 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ likelihoodRatioSqrt_nonneg M θ γ t _)
    ((measurable_likelihoodRatioSqrt M θ γ t).comp
      (measurable_historyProj t)).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using lintegral_likelihoodRatioSqrt_le_one M π μ h_id γ x₀ t)

private lemma lintegral_jSqrt_mul_contraction {θ γ : P} (h_id : M.IsUniformlyIdentifiable θ)
    {α : 𝒳 → ℝ} (hα_meas : Measurable α) {δ : ℝ} (h1_sub_δ_nn : 0 ≤ 1 - δ)
    (hα2_int : ∀ x u, Integrable (fun y ↦ (α y) ^ 2) (M.transitionKernel γ (x, u)))
    (hα2_le : ∀ x u, ∫ y, (α y) ^ 2 ∂M.transitionKernel γ (x, u) ≤ 1 - δ) (x : 𝒳) (u : 𝒰) :
    (∫⁻ r, ∫⁻ y, ENNReal.ofReal (jSqrt M θ γ x u r y) * ENNReal.ofReal (α y)
      ∂M.transitionKernel θ (x, u) ∂M.rewardKernel θ (x, u)) ≤ ENNReal.ofReal (1 - δ / 2) := by
  let ψ : ↥M.Rset × 𝒳 → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (jSqrt M θ γ x u z.1 z.2) * ENNReal.ofReal (α z.2)
  have hψ : Measurable ψ := (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
    ((measurable_jDens_at M γ x u).div (measurable_jDens_at M θ x u)))).mul
    (ENNReal.measurable_ofReal.comp (hα_meas.comp measurable_snd))
  change (∫⁻ r, ∫⁻ y, ψ (r, y) ∂M.transitionKernel θ (x, u) ∂M.rewardKernel θ (x, u)) ≤ _
  rw [← M.lintegral_jointKernel θ (x, u) hψ, M.lintegral_jointKernel_eq_prod θ (x, u) hψ]
  have hint1 : (∫⁻ z, ENNReal.ofReal (jDens M θ x u z.1 z.2) ∂(M.lam.prod M.eta)) = 1 := by
    have hk := M.lintegral_jointKernel_eq_prod θ (x, u) (g := fun _ ↦ 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at hk; exact hk.symm
  have hint2 : (∫⁻ z, ENNReal.ofReal (jDens M γ x u z.1 z.2) *
      ENNReal.ofReal ((α z.2) ^ 2) ∂(M.lam.prod M.eta)) ≤ ENNReal.ofReal (1 - δ) := by
    let φ₂ : ↥M.Rset × 𝒳 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((α z.2) ^ 2)
    have hφ₂ : Measurable φ₂ :=
      ENNReal.measurable_ofReal.comp ((hα_meas.pow_const 2).comp measurable_snd)
    change (∫⁻ z, ENNReal.ofReal (jDens M γ x u z.1 z.2) * φ₂ z ∂(M.lam.prod M.eta)) ≤ _
    rw [← M.lintegral_jointKernel_eq_prod γ (x, u) hφ₂, M.lintegral_jointKernel γ (x, u) hφ₂]
    simp_rw [φ₂, lintegral_const_prob,
      ← ofReal_integral_eq_lintegral_ofReal (hα2_int x u) (ae_of_all _ fun y ↦ sq_nonneg (α y))]
    exact ENNReal.ofReal_le_ofReal (hα2_le x u)
  have ham (z : ↥M.Rset × 𝒳) : ENNReal.ofReal (jDens M θ x u z.1 z.2) * ψ z ≤
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (jDens M θ x u z.1 z.2) +
        ENNReal.ofReal (jDens M γ x u z.1 z.2) * ENNReal.ofReal ((α z.2) ^ 2)) := by
    have ha := mul_pos (h_id.f_pos θ x u z.1) (h_id.q_pos θ x u z.2)
    have hb := mul_nonneg (M.f_nonneg γ x u z.1) (M.q_nonneg γ x u z.2)
    dsimp only [ψ, jSqrt]
    rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le,
      ← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.sqrt_nonneg _)), ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add ha.le (mul_nonneg hb (sq_nonneg _)), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show jDens M θ x u z.1 z.2 * √(jDens M γ x u z.1 z.2 / jDens M θ x u z.1 z.2) =
        √(jDens M θ x u z.1 z.2) * √(jDens M γ x u z.1 z.2) by
      dsimp only [jDens]
      rw [Real.sqrt_div hb]
      have hs : √(M.f θ x u z.1 * M.q θ x u z.2) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      field_simp [hs]
      rw [Real.sq_sqrt ha.le, mul_comm]]
    nlinarith [sq_nonneg (√(jDens M θ x u z.1 z.2) - √(jDens M γ x u z.1 z.2) * α z.2),
      Real.sq_sqrt ha.le, Real.sq_sqrt hb]
  refine (lintegral_mono ham).trans ?_
  have hf_meas : Measurable (fun z : ↥M.Rset × 𝒳 ↦ ENNReal.ofReal (jDens M θ x u z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_jDens_at M θ x u)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hf_meas _, hint1]
  refine (mul_le_mul_right (add_le_add_right hint2 1) _).trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h1_sub_δ_nn,
    ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- Two-step Hellinger affinity contraction for `likelihoodRatioSqrt` under Thompson sampling. -/
theorem exists_two_step_hellinger_contraction (π : PosteriorRule M)
    {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    {θ γ : P} (h_id : M.IsUniformlyIdentifiable θ) (hγ : γ ≠ θ) (x₀ : 𝒳) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, (∫ ω, likelihoodRatioSqrt M θ γ 1 (historyProj 1 ω)
      ∂trajMeasure M π (thompsonPolicy M hopt) θ x₀ ≤ 1) ∧
      ∀ t : ℕ, ∫ ω, likelihoodRatioSqrt M θ γ (t + 2) (historyProj (t + 2) ω)
        ∂trajMeasure M π (thompsonPolicy M hopt) θ x₀ ≤
        ρ * ∫ ω, likelihoodRatioSqrt M θ γ t (historyProj t ω)
          ∂trajMeasure M π (thompsonPolicy M hopt) θ x₀ := by
  let τ := thompsonPolicy M hopt; let Q := trajMeasure M π τ θ x₀
  let α : 𝒳 → ℝ := maxPolicyAffinity M μ_opt θ γ
  have hα_meas := measurable_maxPolicyAffinity M hopt θ γ
  have hα_nn := maxPolicyAffinity_nonneg M μ_opt θ γ
  have hα_le := maxPolicyAffinity_le_one M μ_opt θ γ
  obtain ⟨cq, hcq_pos, hcq_le⟩ := h_id.exists_q_lower_bound γ
  let δ : ℝ := cq * ∫ y, (1 - (α y) ^ 2) ∂M.eta
  have hδ_pos := mul_pos hcq_pos (integral_one_sub_maxPolicyAffinity_sq_pos M hopt h_id hγ)
  have hfin_eta : IsFiniteMeasure M.eta := ⟨h_id.eta_univ_lt_top⟩
  have hgap_int : Integrable (fun y ↦ 1 - (α y) ^ 2) M.eta := integrable_bd
    (measurable_const.sub (hα_meas.pow_const 2)) 1 fun y ↦ by
      rw [abs_of_nonneg (by nlinarith [hα_nn y, hα_le y])]; nlinarith [sq_nonneg (α y)]
  have hα2_int (x : 𝒳) (u : 𝒰) : Integrable (fun y ↦ (α y) ^ 2) (M.transitionKernel γ (x, u)) :=
    integrable_bd (hα_meas.pow_const 2) 1 fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hα_nn y, hα_le y]
  have hα2_le (x : 𝒳) (u : 𝒰) : ∫ y, (α y) ^ 2 ∂M.transitionKernel γ (x, u) ≤ 1 - δ := by
    have h1 := integral_sub (integrable_const (1 : ℝ)) (hα2_int x u); rw [integral_const_prob] at h1
    have hq_int : Integrable (fun y ↦ M.q γ x u y * (1 - (α y) ^ 2)) M.eta :=
      (M.integrable_q γ x u).mono' ((M.measurable_q γ x u).mul
        (measurable_const.sub (hα_meas.pow_const 2))).aestronglyMeasurable (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (M.q_nonneg γ x u y) (by nlinarith [hα_nn y, hα_le y]))]
          exact mul_le_of_le_one_right (M.q_nonneg γ x u y) (by nlinarith [sq_nonneg (α y)]))
    have hge : δ ≤ ∫ y, (1 - (α y) ^ 2) ∂M.transitionKernel γ (x, u) := by
      rw [M.integral_transitionKernel_real γ (x, u)]
      dsimp only [δ]
      rw [← integral_const_mul]
      exact integral_mono (hgap_int.const_mul cq) hq_int fun y ↦
        mul_le_mul_of_nonneg_right (hcq_le x u y) (by nlinarith [hα_nn y, hα_le y])
    linarith
  have h1_sub_δ_nn : 0 ≤ 1 - δ := by
    obtain ⟨u₀⟩ := M.nonempty_control
    exact (integral_nonneg fun y ↦ sq_nonneg (α y)).trans (hα2_le (Classical.arbitrary 𝒳) u₀)
  let ρ : ℝ := 1 - δ / 2
  refine ⟨ρ, ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩,
    integral_likelihoodRatioSqrt_le_one M π τ h_id γ x₀ 1, fun t ↦ ?_⟩
  have hlin_step2 := lintegral_one_step_sqrt_ratio M π τ θ γ x₀ (t + 1) measurable_const
    (ψ := fun _ ↦ 1) (B := fun x ↦ ENNReal.ofReal (α x)) fun h δ' ↦ by
      have hm_u : Measurable (fun u : 𝒰 ↦ ∫⁻ r, ∫⁻ y,
          ENNReal.ofReal (jSqrt M θ γ h.2 u r y) * 1
            ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u)) := by
        simp_rw [mul_one, lintegral_jSqrt_jointKernel M h_id γ h.2]
        exact ENNReal.measurable_ofReal.comp
          ((M.measurable_hellingerAffinity_jointKernel θ γ).comp
            (measurable_const.prodMk measurable_id))
      rw [thompsonPolicy_kernel_apply, lintegral_dirac' _ hm_u]; simp_rw [mul_one]
      rw [lintegral_jSqrt_jointKernel M h_id γ h.2 (μ_opt δ' h.2)]
      exact ENNReal.ofReal_le_ofReal (hellingerAffinity_le_maxPolicyAffinity M μ_opt θ γ δ' h.2)
  simp_rw [mul_one] at hlin_step2
  have hlin_step1 := lintegral_one_step_sqrt_ratio M π τ θ γ x₀ t
    (ENNReal.measurable_ofReal.comp hα_meas) (B := fun _ ↦ ENNReal.ofReal ρ) fun h δ' ↦
      (lintegral_mono (lintegral_jSqrt_mul_contraction M h_id hα_meas h1_sub_δ_nn hα2_int hα2_le
        h.2)).trans (lintegral_const_prob _ _).le
  rw [(lintegral_mul_const (μ := Q) (ENNReal.ofReal ρ)
    (f := fun ω ↦ ENNReal.ofReal (likelihoodRatioSqrt M θ γ t (historyProj t ω)))
    (ENNReal.measurable_ofReal.comp ((measurable_likelihoodRatioSqrt M θ γ t).comp
      (measurable_historyProj t)))).trans (mul_comm _ _)] at hlin_step1
  have hfin_t : (∫⁻ ω, ENNReal.ofReal (likelihoodRatioSqrt M θ γ t (historyProj t ω)) ∂Q) ≠ ⊤ :=
    ((lintegral_likelihoodRatioSqrt_le_one M π τ h_id γ x₀ t).trans_lt ENNReal.one_lt_top).ne
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ likelihoodRatioSqrt_nonneg M θ γ _ _)
      ((measurable_likelihoodRatioSqrt M θ γ (t + 2)).comp
        (measurable_historyProj (t + 2))).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ likelihoodRatioSqrt_nonneg M θ γ t _)
      ((measurable_likelihoodRatioSqrt M θ γ t).comp
        (measurable_historyProj t)).aestronglyMeasurable]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_t)
    (hlin_step2.trans hlin_step1)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [ρ]; linarith)]

/-- Identity equating `∫ ω, (1 - (π.kernel t (historyProj t ω)).real {θ}) ∂Q` to
`1 - expectedPosterior M π μ θ x₀ t θ`. -/
theorem integral_one_sub_posterior_eq_one_sub_expectedPosterior (π : PosteriorRule M)
    (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳) (t : ℕ) :
    (∫ ω, (1 - (π.kernel t (historyProj t ω)).real {θ}) ∂trajMeasure M π μ θ x₀) =
      1 - expectedPosterior M π μ θ x₀ t θ := by
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_prob_singleton M π μ θ x₀ t θ),
    integral_const_prob, expectedPosterior_def]

/-- Unconditional exponential convergence of the expected posterior error under Thompson sampling
assuming only `ParametricMDP.IsUniformlyIdentifiable θ` and `0 < (π₀ x₀).real {θ}`. -/
theorem kim_posterior_error_bound (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    ∃ a_θ > 0, ∃ b_θ > 0, ∀ t : ℕ,
      (∫ ω, (1 - ((bayesPosterior M π₀).kernel t (historyProj t ω)).real {θ})
        ∂trajMeasure M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀) ≤
        a_θ * Real.exp (-b_θ * (t : ℝ)) := by
  classical
  let π := bayesPosterior M π₀; let τ := thompsonPolicy M hopt; let Q := trajMeasure M π τ θ x₀
  have hsum_bound : ∀ S : Finset P, (∀ γ ∈ S, γ ≠ θ) → ∃ C > 0, ∃ b > 0, ∀ t : ℕ,
      (∑ γ ∈ S, √((π₀ x₀).real {γ} / (π₀ x₀).real {θ}) *
        ∫ ω, likelihoodRatioSqrt M θ γ t (historyProj t ω) ∂Q) ≤ C * Real.exp (-b * (t : ℝ)) := by
    intro S; induction S using Finset.cons_induction with
    | empty =>
      intro _
      exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ ↦ by simp only [Finset.sum_empty]; positivity⟩
    | cons γ s _ ih =>
      intro hne
      obtain ⟨C₁, hC₁, b₁, hb₁, hbd₁⟩ := ih fun δ hδ ↦ hne δ (Finset.mem_cons_of_mem hδ)
      obtain ⟨ρ, hρ, h1, hstep⟩ :=
        exists_two_step_hellinger_contraction M π hopt h_id (hne γ (Finset.mem_cons_self _ _)) x₀
      obtain ⟨C₀, hC₀, b₀, hb₀, hbd₀⟩ := exp_decay_of_two_step
        (f := fun t ↦ ∫ ω, likelihoodRatioSqrt M θ γ t (historyProj t ω) ∂Q)
        hρ.1 hρ.2 (integral_likelihoodRatioSqrt_le_one M π τ h_id γ x₀ 0) h1 hstep
      let w : ℝ := √((π₀ x₀).real {γ} / (π₀ x₀).real {θ})
      refine ⟨w * C₀ + C₁, by positivity, min b₀ b₁, lt_min hb₀ hb₁, fun t ↦ ?_⟩
      rw [Finset.sum_cons]; have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have he0 := Real.exp_le_exp.mpr (by nlinarith [min_le_left b₀ b₁] : -b₀ * t ≤ -min b₀ b₁ * t)
      have he1 := Real.exp_le_exp.mpr (by nlinarith [min_le_right b₀ b₁] : -b₁ * t ≤ -min b₀ b₁ * t)
      have h0 : w * ∫ ω, likelihoodRatioSqrt M θ γ t (historyProj t ω) ∂Q ≤
          w * (C₀ * Real.exp (-min b₀ b₁ * (t : ℝ))) := mul_le_mul_of_nonneg_left
        ((hbd₀ t).trans (mul_le_mul_of_nonneg_left he0 hC₀.le)) (Real.sqrt_nonneg _)
      linarith [(hbd₁ t).trans (mul_le_mul_of_nonneg_left he1 hC₁.le)]
  obtain ⟨a_θ, ha_θ, b_θ, hb_θ, hS⟩ :=
    hsum_bound (Finset.univ.erase θ) (fun _ hγ ↦ Finset.ne_of_mem_erase hγ)
  refine ⟨a_θ, ha_θ, b_θ, hb_θ, fun t ↦ ?_⟩
  have hint_rhs : Integrable (fun ω ↦ ∑ γ ∈ Finset.univ.erase θ,
      √((π₀ x₀).real {γ} / (π₀ x₀).real {θ}) *
        likelihoodRatioSqrt M θ γ t (historyProj t ω)) Q := integrable_finsetSum _ fun γ _ ↦
    (integrable_likelihoodRatioSqrt M π τ h_id γ x₀ t).const_mul _
  have hae_le : (fun ω ↦ 1 - (π.kernel t (historyProj t ω)).real {θ}) ≤ᵐ[Q]
      fun ω ↦ ∑ γ ∈ Finset.univ.erase θ, √((π₀ x₀).real {γ} / (π₀ x₀).real {θ}) *
        likelihoodRatioSqrt M θ γ t (historyProj t ω) := by
    filter_upwards [ae_stateVar_zero M π τ θ x₀] with ω hx₀
    have hinit : historyInitState t (historyProj t ω) = x₀ := by
      rw [historyInitState_historyProj, hx₀]
    have hle := one_sub_bayesPosterior_real_singleton_le_sum M π₀ h_id
      (h := historyProj t ω) (by rwa [hinit]); rwa [hinit] at hle
  calc (∫ ω, (1 - (π.kernel t (historyProj t ω)).real {θ}) ∂Q)
      ≤ ∫ ω, (∑ γ ∈ Finset.univ.erase θ, √((π₀ x₀).real {γ} / (π₀ x₀).real {θ}) *
          likelihoodRatioSqrt M θ γ t (historyProj t ω)) ∂Q :=
        integral_mono_ae ((integrable_const 1).sub (integrable_prob_singleton M π τ θ x₀ t θ))
          hint_rhs hae_le
    _ = ∑ γ ∈ Finset.univ.erase θ, √((π₀ x₀).real {γ} / (π₀ x₀).real {θ}) *
          ∫ ω, likelihoodRatioSqrt M θ γ t (historyProj t ω) ∂Q := by
        rw [integral_finsetSum _ fun γ _ ↦
          (integrable_likelihoodRatioSqrt M π τ h_id γ x₀ t).const_mul _]
        exact Finset.sum_congr rfl fun γ _ ↦ integral_const_mul _ _
    _ ≤ a_θ * Real.exp (-b_θ * (t : ℝ)) := hS t

/-- Iterated-expectation form of `kim_posterior_error_bound`. -/
theorem kim_expectedPosterior_error_bound (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    ∃ a_θ > 0, ∃ b_θ > 0, ∀ t : ℕ,
      1 - expectedPosterior M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀ t θ ≤
        a_θ * Real.exp (-b_θ * (t : ℝ)) := by
  obtain ⟨a_θ, ha, b_θ, hb, hbd⟩ := kim_posterior_error_bound M π₀ hopt h_id x₀ hπ₀
  exact ⟨a_θ, ha, b_θ, hb, fun t ↦ by
    rw [← integral_one_sub_posterior_eq_one_sub_expectedPosterior]; exact hbd t⟩

/-- Sampling-event probability bound
`(trajMeasure ...).real {ω | paramVar t ω ≠ θ} ≤ a * exp(-b * t)`. -/
theorem kim_paramVar_ne_prob_bound (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    ∃ a_θ > 0, ∃ b_θ > 0, ∀ t : ℕ,
      (trajMeasure M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀).real
        {ω | paramVar t ω ≠ θ} ≤ a_θ * Real.exp (-b_θ * (t : ℝ)) := by
  obtain ⟨a_θ, ha, b_θ, hb, hbd⟩ := kim_expectedPosterior_error_bound M π₀ hopt h_id x₀ hπ₀
  exact ⟨a_θ, ha, b_θ, hb, fun t ↦ by
    rw [← one_sub_expectedPosterior_eq_prob_paramVar_ne]; exact hbd t⟩

/-! ### Part 2: Appendix A LLR submartingale decomposition and Azuma bound -/

/-- One-step joint density ratio `Λ_s^γ` (`1` at `s = 0`, period-`(s-1)` ratio for `s ≥ 1`). -/
noncomputable def stepDensityRatio (θ γ : P) (s : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ :=
  if s = 0 then 1 else jDens M θ (stateVar (s - 1) ω) (controlVar (s - 1) ω)
    (rewardVar (s - 1) ω) (stateVar s ω) / jDens M γ (stateVar (s - 1) ω)
      (controlVar (s - 1) ω) (rewardVar (s - 1) ω) (stateVar s ω)
/-- Definitional formula for `stepDensityRatio`. -/
theorem stepDensityRatio_def (θ γ : P) (s : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    stepDensityRatio M θ γ s ω = if s = 0 then 1 else
      (M.f θ (stateVar (s - 1) ω) (controlVar (s - 1) ω) (rewardVar (s - 1) ω) *
        M.q θ (stateVar (s - 1) ω) (controlVar (s - 1) ω) (stateVar s ω)) /
      (M.f γ (stateVar (s - 1) ω) (controlVar (s - 1) ω) (rewardVar (s - 1) ω) *
        M.q γ (stateVar (s - 1) ω) (controlVar (s - 1) ω) (stateVar s ω)) := by rfl
/-- At `s = 0`, `stepDensityRatio M θ γ 0 ω = 1`. -/
@[simp, grind =] theorem stepDensityRatio_zero (θ γ : P) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    stepDensityRatio M θ γ 0 ω = 1 := by rw [stepDensityRatio_def]; simp
/-- At `s + 1`, `stepDensityRatio` evaluates the period-`s` joint density ratio. -/
@[simp, grind =] theorem stepDensityRatio_succ (θ γ : P) (s : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    stepDensityRatio M θ γ (s + 1) ω =
      (M.f θ (stateVar s ω) (controlVar s ω) (rewardVar s ω) *
          M.q θ (stateVar s ω) (controlVar s ω) (stateVar (s + 1) ω)) /
        (M.f γ (stateVar s ω) (controlVar s ω) (rewardVar s ω) *
          M.q γ (stateVar s ω) (controlVar s ω) (stateVar (s + 1) ω)) := by
  rw [stepDensityRatio_def]; simp
/-- `stepDensityRatio M θ γ s` is measurable with respect to `historyFiltration s`. -/
theorem measurable_stepDensityRatio_filtration (θ γ : P) (s : ℕ) :
    Measurable[historyFiltration s] (stepDensityRatio M θ γ s) := by
  cases s with
  | zero => rw [show stepDensityRatio M θ γ 0 = fun _ ↦ (1 : ℝ) from
      funext (stepDensityRatio_zero M θ γ)]; exact measurable_const
  | succ k =>
    rw [show stepDensityRatio M θ γ (k + 1) = fun ω ↦ jDens M θ (stateVar k ω) (controlVar k ω)
        (rewardVar k ω) (stateVar (k + 1) ω) / jDens M γ (stateVar k ω) (controlVar k ω)
        (rewardVar k ω) (stateVar (k + 1) ω) from funext (stepDensityRatio_succ M θ γ k)]
    exact (((M.f_measurable θ).comp (((measurable_stateVar_filtration (Nat.le_succ k)).prodMk
      (measurable_controlVar_filtration (Nat.lt_succ_self k))).prodMk
      (measurable_rewardVar_filtration (Nat.lt_succ_self k)))).mul ((M.q_measurable θ).comp
      (((measurable_stateVar_filtration (Nat.le_succ k)).prodMk (measurable_controlVar_filtration
        (Nat.lt_succ_self k))).prodMk (measurable_stateVar_filtration le_rfl)))).div
      (((M.f_measurable γ).comp (((measurable_stateVar_filtration (Nat.le_succ k)).prodMk
        (measurable_controlVar_filtration (Nat.lt_succ_self k))).prodMk
        (measurable_rewardVar_filtration (Nat.lt_succ_self k)))).mul ((M.q_measurable γ).comp
        (((measurable_stateVar_filtration (Nat.le_succ k)).prodMk (measurable_controlVar_filtration
          (Nat.lt_succ_self k))).prodMk (measurable_stateVar_filtration le_rfl))))
/-- Ambient measurability of `stepDensityRatio M θ γ s`. -/
@[fun_prop] theorem measurable_stepDensityRatio (θ γ : P) (s : ℕ) :
    Measurable (stepDensityRatio M θ γ s) :=
  (measurable_stepDensityRatio_filtration M θ γ s).mono (historyFiltration.le s) le_rfl

/-- Cumulative log-likelihood-ratio process `Z_t^γ = ∑_{s=0}^t log Λ_s^γ`. -/
noncomputable def llrSumProcess (θ γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ :=
  ∑ s ∈ Finset.range (t + 1), Real.log (stepDensityRatio M θ γ s ω)
/-- Definitional formula for `llrSumProcess`. -/
theorem llrSumProcess_def (θ γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    llrSumProcess M θ γ t ω = ∑ s ∈ Finset.range (t + 1), Real.log (stepDensityRatio M θ γ s ω) :=
  by rfl
/-- At `t = 0`, `llrSumProcess M θ γ 0 ω = 0`. -/
@[simp, grind =] theorem llrSumProcess_zero (θ γ : P) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    llrSumProcess M θ γ 0 ω = 0 := by rw [llrSumProcess_def]; simp
/-- One-step additive recursion for `llrSumProcess`. -/
theorem llrSumProcess_succ (θ γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    llrSumProcess M θ γ (t + 1) ω =
      llrSumProcess M θ γ t ω + Real.log (stepDensityRatio M θ γ (t + 1) ω) := by
  rw [llrSumProcess_def, Finset.sum_range_succ, ← llrSumProcess_def]
/-- `llrSumProcess` is adapted to `historyFiltration`. -/
theorem stronglyAdapted_llrSumProcess (θ γ : P) :
    StronglyAdapted historyFiltration (llrSumProcess M θ γ) := fun t ↦ by
  rw [show llrSumProcess M θ γ t = fun ω ↦ ∑ s ∈ Finset.range (t + 1),
      Real.log (stepDensityRatio M θ γ s ω) from rfl]
  exact Finset.stronglyMeasurable_fun_sum _ fun s hs ↦
    ((Real.measurable_log.comp (measurable_stepDensityRatio_filtration M θ γ s)).mono
      (historyFiltration.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
      le_rfl).stronglyMeasurable
/-- Under `IsUniformlyIdentifiable θ`, `Real.exp (-llrSumProcess M θ γ t ω)` equals
`likelihood M γ t (historyProj t ω) / likelihood M θ t (historyProj t ω)`. -/
theorem exp_neg_llrSumProcess {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (γ : P) (t : ℕ)
    (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    Real.exp (-llrSumProcess M θ γ t ω) =
      likelihood M γ t (historyProj t ω) / likelihood M θ t (historyProj t ω) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpθ := mul_pos (h_id.f_pos θ (stateVar t ω) (controlVar t ω) (rewardVar t ω))
      (h_id.q_pos θ (stateVar t ω) (controlVar t ω) (stateVar (t + 1) ω))
    have hpγ := mul_pos (h_id.f_pos γ (stateVar t ω) (controlVar t ω) (rewardVar t ω))
      (h_id.q_pos γ (stateVar t ω) (controlVar t ω) (stateVar (t + 1) ω))
    rw [llrSumProcess_succ, neg_add, Real.exp_add, ih, Real.exp_neg, stepDensityRatio_succ,
      Real.exp_log (div_pos hpθ hpγ), inv_div, likelihood_historyProj_succ,
      likelihood_historyProj_succ, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv,
      mul_inv]; ring

/-- Centered Doob-Meyer martingale part `M_t^γ` of `llrSumProcess`. -/
noncomputable def llrMartingale (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳)
    (γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ :=
  ∑ s ∈ Finset.range t, (Real.log (stepDensityRatio M θ γ (s + 1) ω) -
    (trajMeasure M π μ θ x₀)[fun ω' ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω') |
      historyFiltration s] ω)
/-- Definitional formula for `llrMartingale`. -/
theorem llrMartingale_def (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳)
    (γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    llrMartingale M π μ θ x₀ γ t ω = ∑ s ∈ Finset.range t,
      (Real.log (stepDensityRatio M θ γ (s + 1) ω) -
        (trajMeasure M π μ θ x₀)[fun ω' ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω') |
          historyFiltration s] ω) := by rfl
/-- At `t = 0`, `llrMartingale` vanishes. -/
@[simp, grind =] theorem llrMartingale_zero (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (x₀ : 𝒳) (γ : P) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    llrMartingale M π μ θ x₀ γ 0 ω = 0 := by rw [llrMartingale_def]; simp
private lemma llrMartingale_succ (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳)
    (γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    llrMartingale M π μ θ x₀ γ (t + 1) ω = llrMartingale M π μ θ x₀ γ t ω +
      (Real.log (stepDensityRatio M θ γ (t + 1) ω) -
        (trajMeasure M π μ θ x₀)[fun ω' ↦ Real.log (stepDensityRatio M θ γ (t + 1) ω') |
          historyFiltration t] ω) := by
  rw [llrMartingale_def, Finset.sum_range_succ, ← llrMartingale_def]
/-- Predictable compensator `A_t^γ` of `llrSumProcess`. -/
noncomputable def llrPredictableDrift (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (x₀ : 𝒳) (γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ :=
  ∑ s ∈ Finset.range t, (trajMeasure M π μ θ x₀)[fun ω' ↦
    Real.log (stepDensityRatio M θ γ (s + 1) ω') | historyFiltration s] ω
/-- Definitional formula for `llrPredictableDrift`. -/
theorem llrPredictableDrift_def (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳)
    (γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    llrPredictableDrift M π μ θ x₀ γ t ω = ∑ s ∈ Finset.range t, (trajMeasure M π μ θ x₀)[fun ω' ↦
      Real.log (stepDensityRatio M θ γ (s + 1) ω') | historyFiltration s] ω := by rfl
/-- Doob-Meyer additive decomposition `llrSumProcess = llrMartingale + llrPredictableDrift`. -/
theorem llrSumProcess_eq_martingale_add_drift (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (x₀ : 𝒳) (γ : P) (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    llrSumProcess M θ γ t ω =
      llrMartingale M π μ θ x₀ γ t ω + llrPredictableDrift M π μ θ x₀ γ t ω := by
  rw [llrSumProcess_def, Finset.sum_range_succ', stepDensityRatio_zero, Real.log_one, add_zero,
    llrMartingale_def, llrPredictableDrift_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ (sub_add_cancel _ _).symm
/-- Predictability of `llrPredictableDrift`: `A_{t+1}^γ` is `historyFiltration t`-measurable. -/
theorem stronglyMeasurable_llrPredictableDrift (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (x₀ : 𝒳) (γ : P) (t : ℕ) :
    StronglyMeasurable[historyFiltration t] (llrPredictableDrift M π μ θ x₀ γ (t + 1)) := by
  rw [show llrPredictableDrift M π μ θ x₀ γ (t + 1) = fun ω ↦ ∑ s ∈ Finset.range (t + 1),
      (trajMeasure M π μ θ x₀)[fun ω' ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω') |
        historyFiltration s] ω from rfl]
  exact Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ stronglyMeasurable_condExp.mono
    (historyFiltration.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))

private lemma exists_uniform_jDens_bounds {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hf_sup : ∀ δ, ∃ C, ∀ x u r, M.f δ x u r ≤ C)
    (hq_sup : ∀ δ, ∃ C, ∀ x u y, M.q δ x u y ≤ C) :
    ∃ c C, 0 < c ∧ c ≤ C ∧ ∀ (γ : P) (x : 𝒳) (u : 𝒰) (r : ↥M.Rset) (y : 𝒳),
      c ≤ jDens M γ x u r y ∧ jDens M γ x u r y ≤ C := by
  let cf (γ : P) := (h_id.exists_f_lower_bound γ).choose
  let cq (γ : P) := (h_id.exists_q_lower_bound γ).choose
  let Cf (γ : P) := (hf_sup γ).choose; let Cq (γ : P) := (hq_sup γ).choose
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun γ ↦ cf γ * cq γ
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun γ ↦ Cf γ * Cq γ
  have hcf_pos (γ : P) : 0 < cf γ := (h_id.exists_f_lower_bound γ).choose_spec.1
  have hcq_pos (γ : P) : 0 < cq γ := (h_id.exists_q_lower_bound γ).choose_spec.1
  have hle_j (γ : P) (x : 𝒳) (u : 𝒰) (r : ↥M.Rset) (y : 𝒳) :
      c ≤ jDens M γ x u r y ∧ jDens M γ x u r y ≤ C := by
    have h1 := (h_id.exists_f_lower_bound γ).choose_spec.2 x u r
    have h2 := (h_id.exists_q_lower_bound γ).choose_spec.2 x u y
    have h3 := (hf_sup γ).choose_spec x u r; have h4 := (hq_sup γ).choose_spec x u y
    exact ⟨(Finset.inf'_le (fun δ ↦ cf δ * cq δ) (Finset.mem_univ γ)).trans
        (mul_le_mul h1 h2 (hcq_pos γ).le (M.f_nonneg γ x u r)),
      (mul_le_mul h3 h4 (M.q_nonneg γ x u y) ((hcf_pos γ).le.trans (h1.trans h3))).trans
        (Finset.le_sup' (fun δ ↦ Cf δ * Cq δ) (Finset.mem_univ γ))⟩
  obtain ⟨u₀⟩ := M.nonempty_control
  exact ⟨c, C, (Finset.lt_inf'_iff _).mpr fun γ _ ↦ mul_pos (hcf_pos γ) (hcq_pos γ),
    (hle_j θ (Classical.arbitrary 𝒳) u₀ (Classical.arbitrary ↥M.Rset)
      (Classical.arbitrary 𝒳)).1.trans (hle_j θ (Classical.arbitrary 𝒳) u₀
        (Classical.arbitrary ↥M.Rset) (Classical.arbitrary 𝒳)).2, hle_j⟩

/-- Uniform positive bound on `|Real.log ((f θ * q θ) / (f γ * q γ))|` under
`IsUniformlyIdentifiable` and uniform upper bounds on `M.f` and `M.q`. -/
theorem exists_abs_log_joint_ratio_le {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hf_sup : ∀ δ, ∃ C, ∀ x u r, M.f δ x u r ≤ C)
    (hq_sup : ∀ δ, ∃ C, ∀ x u y, M.q δ x u y ≤ C) :
    ∃ d₀ > 0, ∀ (γ : P) (x : 𝒳) (u : 𝒰) (r : ↥M.Rset) (y : 𝒳),
      |Real.log ((M.f θ x u r * M.q θ x u y) / (M.f γ x u r * M.q γ x u y))| ≤ d₀ := by
  obtain ⟨c, C, hc, hcC, hbd⟩ := exists_uniform_jDens_bounds M h_id hf_sup hq_sup
  refine ⟨max 1 (Real.log (C / c)), lt_max_of_lt_left zero_lt_one, fun γ x u r y ↦ ?_⟩
  obtain ⟨hN_lo, hN_hi⟩ := hbd θ x u r y; obtain ⟨hD_lo, hD_hi⟩ := hbd γ x u r y
  have hlo : c / C ≤ jDens M θ x u r y / jDens M γ x u r y :=
    (div_le_div_of_nonneg_left hc.le (hc.trans_le hD_lo) hD_hi).trans
      (div_le_div_of_nonneg_right hN_lo (hc.trans_le hD_lo).le)
  have hhi : jDens M θ x u r y / jDens M γ x u r y ≤ C / c :=
    (div_le_div_of_nonneg_right hN_hi (hc.trans_le hD_lo).le).trans
      (div_le_div_of_nonneg_left (hc.trans_le hcC).le hc hD_lo)
  have hlog_lo : -Real.log (C / c) ≤ jLog M θ γ x u r y := by
    rw [← Real.log_inv, inv_div]; exact Real.log_le_log (div_pos hc (hc.trans_le hcC)) hlo
  exact abs_le.mpr ⟨by linarith [le_max_right (1 : ℝ) (Real.log (C / c))],
    (Real.log_le_log (div_pos (hc.trans_le hN_lo) (hc.trans_le hD_lo)) hhi).trans
      (le_max_right _ _)⟩

/-- Uniform bound on `|Real.log (stepDensityRatio M θ γ s ω)|` under `IsUniformlyIdentifiable θ`
and uniform upper bounds on `M.f` and `M.q`. -/
theorem exists_abs_log_stepDensityRatio_le {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hf_sup : ∀ δ, ∃ C, ∀ x u r, M.f δ x u r ≤ C)
    (hq_sup : ∀ δ, ∃ C, ∀ x u y, M.q δ x u y ≤ C) (γ : P) :
    ∃ d₀ > 0, ∀ (s : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset),
      |Real.log (stepDensityRatio M θ γ s ω)| ≤ d₀ := by
  obtain ⟨d₀, hd₀, hbd⟩ := exists_abs_log_joint_ratio_le M h_id hf_sup hq_sup
  exact ⟨d₀, hd₀, fun s ω ↦ by cases s with
    | zero => simp [hd₀.le] | succ _ => rw [stepDensityRatio_succ]; exact hbd γ _ _ _ _⟩

private lemma measurable_jLog_at (θ γ : P) (x : 𝒳) (u : 𝒰) :
    Measurable (fun z : ↥M.Rset × 𝒳 ↦ jLog M θ γ x u z.1 z.2) :=
  Real.measurable_log.comp ((measurable_jDens_at M θ x u).div (measurable_jDens_at M γ x u))
private lemma integrable_log_step (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ γ : P) (x₀ : 𝒳) (s : ℕ) {d₀ : ℝ}
    (hbd : ∀ ω, |Real.log (stepDensityRatio M θ γ (s + 1) ω)| ≤ d₀) :
    Integrable (fun ω ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω)) (trajMeasure M π μ θ x₀) :=
  integrable_bd (Real.measurable_log.comp (measurable_stepDensityRatio M θ γ (s + 1))) d₀ hbd

private lemma condExp_log_stepDensityRatio_ae_eq (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) {γ : P} {d₀ : ℝ}
    (hbd : ∀ (x : 𝒳) (u : 𝒰) (r : ↥M.Rset) (y : 𝒳), |jLog M θ γ x u r y| ≤ d₀)
    (x₀ : 𝒳) (s : ℕ) :
    (trajMeasure M π μ θ x₀)[fun ω ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω) |
        historyFiltration s]
      =ᵐ[trajMeasure M π μ θ x₀] fun ω ↦ ∫ δ, ∫ u, (M.jointKL θ γ (stateVar s ω) u).toReal
        ∂μ.kernel s (historyProj s ω, δ) ∂π.kernel s (historyProj s ω) := by
  let g (h : History 𝒳 𝒰 P M.Rset s) (z : P × 𝒰 × ↥M.Rset × 𝒳) : ℝ :=
    jLog M θ γ h.2 z.2.1 z.2.2.1 z.2.2.2
  have hg : Measurable (Function.uncurry g) := Real.measurable_log.comp
    (((measurable_jDens_step M θ).comp (measurable_fst.snd.prodMk measurable_snd.snd)).div
      ((measurable_jDens_step M γ).comp (measurable_fst.snd.prodMk measurable_snd.snd)))
  filter_upwards [condExp_historyFiltration_trajMeasure M π μ θ x₀ s
    (integrable_log_step M π μ θ γ x₀ s fun ω ↦ by rw [stepDensityRatio_succ]; exact hbd _ _ _ _)]
    with ω hω
  rw [hω]; let h := historyProj s ω
  have hstep : (∫ η, Real.log (stepDensityRatio M θ γ (s + 1) η) ∂trajFromHistory M π μ θ s h) =
      ∫ z, g h z ∂periodKernel M π μ θ s h := by
    rw [show (fun η ↦ Real.log (stepDensityRatio M θ γ (s + 1) η)) = fun η ↦ g (historyProj s η)
        (paramVar s η, controlVar s η, rewardVar s η, stateVar (s + 1) η) from funext fun η ↦ by
      rw [stepDensityRatio_succ]; simp only [g, jLog, jDens, historyProj_eq_snd,
        paramVar_apply, controlVar_apply, rewardVar_apply, stateVar_apply],
      integral_one_step_eq_integral_periodKernel_trajFromHistory M π μ θ le_rfl h
        hg.stronglyMeasurable ⟨d₀, fun _ _ ↦ by rw [Real.norm_eq_abs]; exact hbd _ _ _ _⟩]
    have hcongr :
        (fun η ↦ ∫ z, g (historyProj s η) z ∂periodKernel M π μ θ s (historyProj s η))
          =ᵐ[trajFromHistory M π μ θ s h]
          fun _ ↦ ∫ z, g h z ∂periodKernel M π μ θ s h := by
      filter_upwards [trajFromHistory_historyProj_ae M π μ θ s h] with η hη
      rw [hη]
    rw [integral_congr_ae hcongr, integral_const_prob]
  have hg_h : Measurable (g h) := hg.comp measurable_prodMk_left
  rw [hstep, integral_periodKernel_real M π μ θ s h hg_h ⟨d₀, fun z ↦ hbd _ _ _ _⟩]
  refine integral_congr_ae (ae_of_all _ fun δ ↦ integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  have hint_zu := integrable_bd (μ := (M.rewardKernel θ (h.2, u)).prod (M.transitionKernel θ
    (h.2, u))) (measurable_jLog_at M θ γ h.2 u) d₀ fun z ↦ hbd _ _ _ _
  dsimp only [g]
  rw [(MeasureTheory.integral_prod _ hint_zu).symm, ← M.jointKernel_apply_eq_prod θ (h.2, u),
    ← M.toReal_jointKL_eq_integral_log_ratio (h_id.f_pos θ h.2 u) (h_id.q_pos θ h.2 u)
      (h_id.f_pos γ h.2 u) (h_id.q_pos γ h.2 u),
    show h.2 = stateVar s ω from historyProj_eq_snd s ω]

/-- Under `IsUniformlyIdentifiable θ` and uniform upper density bounds, `llrSumProcess M θ γ` is
a `Submartingale` with respect to `historyFiltration` and `trajMeasure M π μ θ x₀`. -/
theorem submartingale_llrSumProcess (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hf_sup : ∀ δ, ∃ C, ∀ x u r, M.f δ x u r ≤ C)
    (hq_sup : ∀ δ, ∃ C, ∀ x u y, M.q δ x u y ≤ C) (γ : P) (x₀ : 𝒳) :
    Submartingale (llrSumProcess M θ γ) historyFiltration (trajMeasure M π μ θ x₀) := by
  obtain ⟨d₀, hd₀, hbd⟩ := exists_abs_log_joint_ratio_le M h_id hf_sup hq_sup
  refine submartingale_of_condExp_sub_nonneg_nat (stronglyAdapted_llrSumProcess M θ γ)
    (fun t ↦ integrable_finsetSum _ fun s _ ↦ integrable_bd
      (Real.measurable_log.comp (measurable_stepDensityRatio M θ γ s)) d₀ fun ω ↦ by
        cases s with
        | zero => simp [hd₀.le] | succ _ => rw [stepDensityRatio_succ]; exact hbd γ _ _ _ _)
    fun s ↦ ?_
  rw [show llrSumProcess M θ γ (s + 1) - llrSumProcess M θ γ s =
      fun ω ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω) from funext fun _ ↦ by
        simp [llrSumProcess_succ]]
  filter_upwards [condExp_log_stepDensityRatio_ae_eq M π μ h_id (hbd γ) x₀ s] with ω hω
  rw [Pi.zero_apply, hω]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- Under `IsUniformlyIdentifiable θ` and uniform upper density bounds, `llrMartingale` is a
`Martingale` with respect to `historyFiltration` and `trajMeasure M π μ θ x₀`. -/
theorem martingale_llrMartingale (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hf_sup : ∀ δ, ∃ C, ∀ x u r, M.f δ x u r ≤ C)
    (hq_sup : ∀ δ, ∃ C, ∀ x u y, M.q δ x u y ≤ C) (γ : P) (x₀ : 𝒳) :
    Martingale (llrMartingale M π μ θ x₀ γ) historyFiltration (trajMeasure M π μ θ x₀) := by
  let Q := trajMeasure M π μ θ x₀
  obtain ⟨d₀, _, hbd⟩ := exists_abs_log_stepDensityRatio_le M h_id hf_sup hq_sup γ
  have hint_I (s : ℕ) := integrable_log_step M π μ θ γ x₀ s (hbd (s + 1))
  have hadp : StronglyAdapted historyFiltration (llrMartingale M π μ θ x₀ γ) := fun t ↦ by
    rw [show llrMartingale M π μ θ x₀ γ t = fun ω ↦ ∑ s ∈ Finset.range t, (Real.log
        (stepDensityRatio M θ γ (s + 1) ω) - Q[fun ω' ↦
          Real.log (stepDensityRatio M θ γ (s + 1) ω') | historyFiltration s] ω) from rfl]
    refine Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_
    have hst : s < t := Finset.mem_range.mp hs
    exact (((Real.measurable_log.comp (measurable_stepDensityRatio_filtration M θ γ (s + 1))).mono
      (historyFiltration.mono (Nat.succ_le_of_lt hst)) le_rfl).stronglyMeasurable).sub
      (stronglyMeasurable_condExp.mono (historyFiltration.mono hst.le))
  refine martingale_of_condExp_sub_eq_zero_nat hadp
    (fun t ↦ integrable_finsetSum _ fun s _ ↦ (hint_I s).sub integrable_condExp) fun s ↦ ?_
  rw [show llrMartingale M π μ θ x₀ γ (s + 1) - llrMartingale M π μ θ x₀ γ s =
      (fun ω ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω)) -
        Q[fun ω' ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω') | historyFiltration s] from
      funext fun _ ↦ by rw [Pi.sub_apply, llrMartingale_succ, add_sub_cancel_left]; rfl]
  have hid := condExp_of_stronglyMeasurable (μ := Q) (historyFiltration.le s)
    (stronglyMeasurable_condExp (m := historyFiltration s)
      (f := fun ω' ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω')) (μ := Q)) integrable_condExp
  filter_upwards [condExp_sub (hint_I s) integrable_condExp (historyFiltration s)] with ω hω
  rw [hω, Pi.sub_apply, Pi.zero_apply, hid, sub_self]

/-- Almost-sure `2 * d₀` bound on centered log-likelihood-ratio martingale increments when
`|Real.log (stepDensityRatio M θ γ (s + 1) ω)| ≤ d₀`. -/
theorem ae_abs_llrMartingale_increment_le (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (x₀ : 𝒳) (γ : P) (s : ℕ) {d₀ : ℝ}
    (hbd : ∀ ω, |Real.log (stepDensityRatio M θ γ (s + 1) ω)| ≤ d₀) :
    ∀ᵐ ω ∂trajMeasure M π μ θ x₀,
      |Real.log (stepDensityRatio M θ γ (s + 1) ω) -
        (trajMeasure M π μ θ x₀)[fun ω' ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω') |
          historyFiltration s] ω| ≤ 2 * d₀ := by
  let Q := trajMeasure M π μ θ x₀
  have hint_I := integrable_log_step M π μ θ γ x₀ s hbd
  have hle_up := condExp_mono hint_I (integrable_const d₀)
    (ae_of_all _ fun ω ↦ (abs_le.mp (hbd ω)).2) (m := historyFiltration s)
  have hle_lo := condExp_mono (integrable_const (-d₀)) hint_I
    (ae_of_all _ fun ω ↦ (abs_le.mp (hbd ω)).1) (m := historyFiltration s)
  rw [condExp_const (historyFiltration.le s)] at hle_up hle_lo
  filter_upwards [hle_lo, hle_up] with ω hlo hup
  exact (abs_sub _ _).trans (by linarith [hbd ω, (abs_le.mpr ⟨hlo, hup⟩ :
    |Q[fun ω' ↦ Real.log (stepDensityRatio M θ γ (s + 1) ω') | historyFiltration s] ω| ≤ d₀)])

/-- Strict positive conditional drift of `Real.log (stepDensityRatio M θ γ (s + 1) ·)` when
`ENNReal.ofReal ε < ⨅ x u, M.jointKL θ γ x u` under upper density bounds. -/
theorem ae_condExp_log_stepDensityRatio_gt (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hf_sup : ∀ δ, ∃ C, ∀ x u r, M.f δ x u r ≤ C)
    (hq_sup : ∀ δ, ∃ C, ∀ x u y, M.q δ x u y ≤ C)
    {γ : P} {ε : ℝ} (hε : 0 < ε)
    (hkl : ENNReal.ofReal ε < ⨅ (x : 𝒳) (u : 𝒰), M.jointKL θ γ x u) (x₀ : 𝒳) (s : ℕ) :
    ∀ᵐ ω ∂trajMeasure M π μ θ x₀, ε < (trajMeasure M π μ θ x₀)[fun ω' ↦
      Real.log (stepDensityRatio M θ γ (s + 1) ω') | historyFiltration s] ω := by
  obtain ⟨d₀, _, hbd⟩ := exists_abs_log_joint_ratio_le M h_id hf_sup hq_sup
  obtain ⟨u₀⟩ := M.nonempty_control
  have hne_top (x : 𝒳) (u : 𝒰) : M.jointKL θ γ x u ≠ ⊤ := by
    rw [M.jointKL_def]
    exact klDiv_ne_top (h_id.jointKernel_ac_jointKernel γ x u)
      ((integrable_bd (measurable_jLog_at M θ γ x u) d₀ fun z ↦ hbd γ x u z.1 z.2).congr
        (M.llr_jointKernel_ae_eq_log_ratio (h_id.f_pos θ x u) (h_id.q_pos θ x u)
          (h_id.f_pos γ x u) (h_id.q_pos γ x u)).symm)
  set I_enn : ℝ≥0∞ := ⨅ (x : 𝒳) (u : 𝒰), M.jointKL θ γ x u
  have hε_lt_I : ε < I_enn.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hε.le
    (ne_top_of_le_ne_top (hne_top x₀ u₀) (iInf_le_of_le x₀ (iInf_le _ u₀)))).mp hkl
  have hkl_le_d₀ (x : 𝒳) (u : 𝒰) : (M.jointKL θ γ x u).toReal ≤ d₀ := by
    rw [M.toReal_jointKL_eq_integral_log_ratio (h_id.f_pos θ x u) (h_id.q_pos θ x u)
      (h_id.f_pos γ x u) (h_id.q_pos γ x u)]
    exact (integral_mono (integrable_bd (measurable_jLog_at M θ γ x u) d₀ fun z ↦ hbd γ x u z.1 z.2)
      (integrable_const d₀) fun z ↦ (abs_le.mp (hbd γ x u z.1 z.2)).2).trans_eq
      (integral_const_prob _ _)
  filter_upwards [condExp_log_stepDensityRatio_ae_eq M π μ h_id (hbd γ) x₀ s] with ω hω
  rw [hω]; refine lt_of_lt_of_le hε_lt_I ?_
  have hm_u : Measurable (fun u : 𝒰 ↦ (M.jointKL θ γ (stateVar s ω) u).toReal) := by
    rw [show (fun u : 𝒰 ↦ (M.jointKL θ γ (stateVar s ω) u).toReal) = fun u ↦
        ∫ z : ↥M.Rset × 𝒳, jLog M θ γ (stateVar s ω) u z.1 z.2
          ∂M.jointKernel θ (stateVar s ω, u) from funext fun u ↦
      M.toReal_jointKL_eq_integral_log_ratio (h_id.f_pos θ _ u) (h_id.q_pos θ _ u)
        (h_id.f_pos γ _ u) (h_id.q_pos γ _ u)]
    let κ : Kernel 𝒰 (↥M.Rset × 𝒳) :=
      (M.jointKernel θ).comap (Prod.mk (stateVar s ω)) measurable_prodMk_left
    have hunc : Measurable (Function.uncurry fun (u : 𝒰) (z : ↥M.Rset × 𝒳) ↦
        jLog M θ γ (stateVar s ω) u z.1 z.2) := Real.measurable_log.comp
      ((((M.f_measurable θ).comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd.fst)).mul ((M.q_measurable θ).comp ((measurable_const.prodMk
          measurable_fst).prodMk measurable_snd.snd))).div (((M.f_measurable γ).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd.fst)).mul
        ((M.q_measurable γ).comp ((measurable_const.prodMk measurable_fst).prodMk
          measurable_snd.snd))))
    change Measurable (fun u : 𝒰 ↦ ∫ z, _ ∂κ u)
    exact hunc.stronglyMeasurable.integral_kernel_prod_right.measurable
  rw [← integral_const_prob (π.kernel s (historyProj s ω)) I_enn.toReal]
  exact integral_mono (integrable_const _) Integrable.of_finite fun δ ↦ by
    have hint_u := integrable_bd (μ := μ.kernel s (historyProj s ω, δ)) hm_u d₀ fun u ↦
      by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hkl_le_d₀ (stateVar s ω) u
    rw [← integral_const_prob (μ.kernel s (historyProj s ω, δ)) I_enn.toReal]
    exact integral_mono (integrable_const _) hint_u fun u ↦
      ENNReal.toReal_mono (hne_top _ u) (iInf_le_of_le (stateVar s ω) (iInf_le _ u))

/-- Linear lower bound `ε * t ≤ llrPredictableDrift M π μ θ x₀ γ t ω` almost surely. -/
theorem ae_mul_le_llrPredictableDrift (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hf_sup : ∀ δ, ∃ C, ∀ x u r, M.f δ x u r ≤ C)
    (hq_sup : ∀ δ, ∃ C, ∀ x u y, M.q δ x u y ≤ C)
    {γ : P} {ε : ℝ} (hε : 0 < ε)
    (hkl : ENNReal.ofReal ε < ⨅ (x : 𝒳) (u : 𝒰), M.jointKL θ γ x u) (x₀ : 𝒳) (t : ℕ) :
    ∀ᵐ ω ∂trajMeasure M π μ θ x₀,
      ε * (t : ℝ) ≤ ∑ s ∈ Finset.range t, (trajMeasure M π μ θ x₀)[fun ω' ↦
        Real.log (stepDensityRatio M θ γ (s + 1) ω') | historyFiltration s] ω := by
  induction t with
  | zero => filter_upwards with ω; simp
  | succ t ih =>
    filter_upwards [ih, ae_condExp_log_stepDensityRatio_gt M π μ h_id hf_sup hq_sup hε hkl x₀ t]
      with ω h1 h2
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; linarith

/-- Explicit Azuma-Hoeffding lower-tail inequality for `llrSumProcess` under bounded densities. -/
theorem azuma_measureReal_llrSumProcess_le (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hf_sup : ∀ δ, ∃ C, ∀ x u r, M.f δ x u r ≤ C)
    (hq_sup : ∀ δ, ∃ C, ∀ x u y, M.q δ x u y ≤ C)
    {γ : P} {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hbd : ∀ (s : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset),
      |Real.log (stepDensityRatio M θ γ s ω)| ≤ d₀)
    {ε : ℝ} (hε : 0 < ε)
    (hkl : ENNReal.ofReal ε < ⨅ (x : 𝒳) (u : 𝒰), M.jointKL θ γ x u) (x₀ : 𝒳) (t : ℕ) :
    (trajMeasure M π μ θ x₀).real {ω | llrSumProcess M θ γ t ω ≤ (ε * (t : ℝ)) / 2} ≤
      Real.exp (-(ε ^ 2 / (32 * d₀ ^ 2)) * (t : ℝ)) := by
  let Q := trajMeasure M π μ θ x₀
  have hazuma := (martingale_llrMartingale M π μ h_id hf_sup hq_sup γ x₀).submartingale
    |>.measureReal_sub_le_neg_le_exp_const (p := 2 * d₀) (by positivity) t (fun k _ ↦ by
      simp_rw [show ∀ ω, llrMartingale M π μ θ x₀ γ (k + 1) ω - llrMartingale M π μ θ x₀ γ k ω =
        Real.log (stepDensityRatio M θ γ (k + 1) ω) - Q[fun ω' ↦
          Real.log (stepDensityRatio M θ γ (k + 1) ω') | historyFiltration k] ω from fun ω ↦ by
        rw [llrMartingale_succ, add_sub_cancel_left]]
      exact ae_abs_llrMartingale_increment_le M π μ θ x₀ γ k (hbd (k + 1)))
    (ε := (ε * (t : ℝ)) / 2) (by positivity)
  rw [show Real.exp (-((ε * (t : ℝ)) / 2) ^ 2 / (2 * (t : ℝ) * (2 * d₀) ^ 2)) =
      Real.exp (-(ε ^ 2 / (32 * d₀ ^ 2)) * (t : ℝ)) from by
    congr 1; by_cases ht : t = 0
    · subst ht; simp
    · field_simp [Nat.cast_ne_zero.mpr ht, hd₀.ne']; ring] at hazuma
  refine (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae ?_)).trans hazuma
  filter_upwards [ae_mul_le_llrPredictableDrift M π μ h_id hf_sup hq_sup hε hkl x₀ t]
    with ω hdr (hE : llrSumProcess M θ γ t ω ≤ (ε * (t : ℝ)) / 2)
  have hdecomp := llrSumProcess_eq_martingale_add_drift M π μ θ x₀ γ t ω
  rw [llrPredictableDrift_def] at hdecomp; rw [llrMartingale_zero, sub_zero]; linarith

/-- Explicit-constant Bayesian posterior error bound via Azuma-Hoeffding under upper density
bounds. -/
theorem kim_posterior_error_bound_of_bounded_densities (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    [DecidableEq P] (μ : RandomizedPolicy M) {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hf_sup : ∀ δ, ∃ C, ∀ x u r, M.f δ x u r ≤ C)
    (hq_sup : ∀ δ, ∃ C, ∀ x u y, M.q δ x u y ≤ C) (x₀ : 𝒳)
    (hπ₀ : 0 < (π₀ x₀).real {θ}) {d₀ ε : ℝ} (hd₀ : 0 < d₀)
    (hbd : ∀ (γ : P) (s : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset),
      |Real.log (stepDensityRatio M θ γ s ω)| ≤ d₀) (hε : 0 < ε)
    (hkl : ∀ γ, γ ≠ θ → ENNReal.ofReal ε < ⨅ (x : 𝒳) (u : 𝒰), M.jointKL θ γ x u) (t : ℕ) :
    (∫ ω, (1 - ((bayesPosterior M π₀).kernel t (historyProj t ω)).real {θ})
      ∂trajMeasure M (bayesPosterior M π₀) μ θ x₀) ≤
      (∑ γ ∈ Finset.univ.erase θ, (1 + (π₀ x₀).real {γ} / (π₀ x₀).real {θ})) *
        Real.exp (-min (ε ^ 2 / (32 * d₀ ^ 2)) (ε / 2) * (t : ℝ)) := by
  let π := bayesPosterior M π₀; let Q := trajMeasure M π μ θ x₀
  let b : ℝ := min (ε ^ 2 / (32 * d₀ ^ 2)) (ε / 2)
  have hsum_err (ω : SampleSpace 𝒳 𝒰 P M.Rset) : 1 - (π.kernel t (historyProj t ω)).real {θ} =
      ∑ γ ∈ Finset.univ.erase θ, (π.kernel t (historyProj t ω)).real {γ} := by
    have htot : ∑ γ : P, (π.kernel t (historyProj t ω)).real {γ} = 1 := by
      rw [← measureReal_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun γ _ ↦ measurableSet_singleton γ),
        show (⋃ γ ∈ (Finset.univ : Finset P), ({γ} : Set P)) = Set.univ by ext; simp, probReal_univ]
    linarith [Finset.add_sum_erase Finset.univ
      (fun γ ↦ (π.kernel t (historyProj t ω)).real {γ}) (Finset.mem_univ θ)]
  have hγ_le (γ : P) (hγ_mem : γ ∈ Finset.univ.erase θ) :
      (∫ ω, (π.kernel t (historyProj t ω)).real {γ} ∂Q) ≤
        (1 + (π₀ x₀).real {γ} / (π₀ x₀).real {θ}) * Real.exp (-b * (t : ℝ)) := by
    let E : Set (SampleSpace 𝒳 𝒰 P M.Rset) := {ω | llrSumProcess M θ γ t ω ≤ (ε * (t : ℝ)) / 2}
    have hE : MeasurableSet E := measurableSet_le
      ((stronglyAdapted_llrSumProcess M θ γ t).measurable.mono (historyFiltration.le t) le_rfl)
      measurable_const
    let cγ : ℝ := ((π₀ x₀).real {γ} / (π₀ x₀).real {θ}) * Real.exp (-(ε / 2) * (t : ℝ))
    have hae_pt : (fun ω ↦ (π.kernel t (historyProj t ω)).real {γ}) ≤ᵐ[Q]
        fun ω ↦ E.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ) ω + cγ := by
      filter_upwards [ae_stateVar_zero M π μ θ x₀] with ω hx₀
      have hcγ_nn : 0 ≤ cγ :=
        mul_nonneg (div_nonneg measureReal_nonneg hπ₀.le) (Real.exp_pos _).le
      by_cases hm : ω ∈ E
      · rw [Set.indicator_of_mem hm, Pi.one_apply]
        linarith [(measureReal_mono (Set.subset_univ _) : (π.kernel t (historyProj t ω)).real {γ} ≤
          (π.kernel t (historyProj t ω)).real Set.univ).trans_eq probReal_univ]
      · rw [Set.indicator_of_notMem hm, zero_add]
        have hgt : (ε * (t : ℝ)) / 2 < llrSumProcess M θ γ t ω := not_le.mp hm
        have hinit : historyInitState t (historyProj t ω) = x₀ := by
          rw [historyInitState_historyProj, hx₀]
        have hlθ := likelihood_pos_of_pos M θ t (historyProj t ω)
          (fun _ ↦ h_id.f_pos θ _ _ _) (fun _ ↦ h_id.q_pos θ _ _ _)
        have hle_div := bayesPosterior_real_singleton_le_div M π₀ hlθ
          (h := historyProj t ω) (by rwa [hinit]) γ
        rw [hinit, mul_comm (likelihood M γ t _), mul_comm (likelihood M θ t _),
          mul_div_mul_comm, ← exp_neg_llrSumProcess M h_id γ t ω] at hle_div
        exact hle_div.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (div_nonneg measureReal_nonneg hπ₀.le))
    have hint_le : (∫ ω, (π.kernel t (historyProj t ω)).real {γ} ∂Q) ≤ Q.real E + cγ := by
      have hint_ind : Integrable (E.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ)) Q :=
        (integrable_const (1 : ℝ)).indicator hE
      refine (integral_mono_ae (integrable_prob_singleton M π μ θ x₀ t γ)
        (hint_ind.add (integrable_const cγ)) hae_pt).trans_eq ?_
      change (∫ ω, E.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ) ω + cγ ∂Q) = Q.real E + cγ
      rw [integral_add hint_ind (integrable_const cγ), integral_indicator_one hE,
        integral_const_prob]
    have haz := azuma_measureReal_llrSumProcess_le M π μ h_id hf_sup hq_sup hd₀ (hbd γ) hε
      (hkl γ (Finset.ne_of_mem_erase hγ_mem)) x₀ t
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hexp1 : Real.exp (-(ε ^ 2 / (32 * d₀ ^ 2)) * (t : ℝ)) ≤ Real.exp (-b * (t : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left (ε ^ 2 / (32 * d₀ ^ 2)) (ε / 2)])
    have hexp2 : Real.exp (-(ε / 2) * (t : ℝ)) ≤ Real.exp (-b * (t : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right (ε ^ 2 / (32 * d₀ ^ 2)) (ε / 2)])
    calc (∫ ω, (π.kernel t (historyProj t ω)).real {γ} ∂Q) ≤ Q.real E + cγ := hint_le
      _ ≤ Real.exp (-b * (t : ℝ)) + ((π₀ x₀).real {γ} / (π₀ x₀).real {θ}) *
            Real.exp (-b * (t : ℝ)) :=
          add_le_add (haz.trans hexp1)
            (mul_le_mul_of_nonneg_left hexp2 (div_nonneg measureReal_nonneg hπ₀.le))
      _ = (1 + (π₀ x₀).real {γ} / (π₀ x₀).real {θ}) * Real.exp (-b * (t : ℝ)) := by ring
  calc (∫ ω, (1 - (π.kernel t (historyProj t ω)).real {θ}) ∂Q)
      = ∫ ω, ∑ γ ∈ Finset.univ.erase θ, (π.kernel t (historyProj t ω)).real {γ} ∂Q := by
        simp_rw [hsum_err]
    _ = ∑ γ ∈ Finset.univ.erase θ, ∫ ω, (π.kernel t (historyProj t ω)).real {γ} ∂Q :=
        integral_finsetSum _ fun γ _ ↦ integrable_prob_singleton M π μ θ x₀ t γ
    _ ≤ ∑ γ ∈ Finset.univ.erase θ,
          (1 + (π₀ x₀).real {γ} / (π₀ x₀).real {θ}) * Real.exp (-b * (t : ℝ)) :=
        Finset.sum_le_sum hγ_le
    _ = (∑ γ ∈ Finset.univ.erase θ, (1 + (π₀ x₀).real {γ} / (π₀ x₀).real {θ})) *
          Real.exp (-b * (t : ℝ)) := (Finset.sum_mul _ _ _).symm

end MainBody
end Papers.arxiv_2405_08253

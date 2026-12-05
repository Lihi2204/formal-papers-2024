module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot and Olivier Rioul,
   "What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages",
   arXiv:2401.17057 (v1), https://arxiv.org/abs/2401.17057. Original paper copyright (c) 2024
   Julien Béguinot and Olivier Rioul, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_17057.BinaryFunctions

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Binary Guessing Advantage vs. Rényi Entropy Bounds (Section III-C, Example 1)

Formalizes the conditional bounds, small-leakage asymptotics, and `α → 1` analysis from Section
III-C, Example 1 (`M = 2`, `main.tex`, lines 537–568) of Béguinot &
Rioul (`arXiv:2401.17057v1`) under standard Lean axioms:
- **Conditional Bounds (`BinaryConditionalBounds`)**: Equation (22) conditional upper and lower
  bounds (`binary_condGuessingEntropy_lower_bound`, `binary_condGuessingEntropy_upper_bound`,
  `binary_condGuessingEntropy_upper_bound_one`), inverse asymptotic
  `tendsto_one_half_sub_binaryRenyiEntropyInv_div_sqrt`, small-leakage upper bound Equation (23)
  (`binary_smallLeakage_guessingAdvantage_upper_bound`), and exact Bernoulli attainment.
- **First-Order Lower Bound and `α → 1` Limit (`BinaryLowerBoundAndErratum`)**: Equation (24)
  lower-bound curve and coefficient (`binaryLowerCurve`, `binaryLowerCoeff`,
  `binary_guessingAdvantage_lower_bound_of_ne_one`, `tendsto_binary_lower_curve_div_infoAdv`,
  `binary_smallLeakage_guessingAdvantage_lower_bound`), exact `α → 1` limit
  `tendsto_binaryLowerCoeff_one`, refutation `not_tendsto_binaryLowerCoeff_one_log_e` of line 566,
  sharp repaired `α = 1` bound `binary_shannon_guessingAdvantage_lower_bound`, binary erasure
  channel sharpness, and non-vacuity witness `nonvacuity_binaryBounds`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17057

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Section 3: Equation (22) Conditional Bounds and Small-Leakage Upper Asymptotic -/

section BinaryConditionalBounds

private lemma integrable_min_prob_fin_two {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) :
    Integrable (fun y : Y ↦ min (prob (p y) 0) (prob (p y) 1)) ν := by
  rw [isMeasurablePosterior_iff] at hp
  exact Integrable.of_mem_Icc 0 (1 / 2) ((hp 0).min (hp 1)).aemeasurable
    (Filter.Eventually.of_forall fun y ↦ min_prob_fin_two_mem_Icc (p y))

private lemma condGuessingEntropy_fin_two_eq {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    condGuessingEntropy ρ ν p =
      1 + (2 ^ ρ - 1) * ∫ y, min (prob (p y) 0) (prob (p y) 1) ∂ν := by
  rw [condGuessingEntropy_def, integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    guessingEntropy_pmf_fin_two hρ (p y)), integral_add (integrable_const (μ := ν) (1 : ℝ))
    ((integrable_min_prob_fin_two ν hp).const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul]

private lemma invFunOn_comp_integral_le {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] {f : ℝ → ℝ} {s : Set ℝ} (hs : IsCompact s)
    (hf_cont : ContinuousOn f s) (hf_inj : InjOn f s)
    (hconv : ConvexOn ℝ (f '' s) (Function.invFunOn f s)) {m : Y → ℝ}
    (hm_mem : ∀ y, m y ∈ s) (hm_int : Integrable m ν)
    (hfm_int : Integrable (fun y ↦ f (m y)) ν) :
    Function.invFunOn f s (∫ y, f (m y) ∂ν) ≤ ∫ y, m y ∂ν := by
  have hcongr : (fun y ↦ Function.invFunOn f s (f (m y))) = m :=
    funext fun y ↦ hf_inj.leftInvOn_invFunOn (hm_mem y)
  have hint_m : Integrable (Function.invFunOn f s ∘ fun y ↦ f (m y)) ν := by
    simpa [Function.comp_def, hcongr] using hm_int
  have hj := hconv.map_integral_le (continuousOn_invFunOn_compact hs hf_cont hf_inj)
    (hs.image_of_continuousOn hf_cont).isClosed
    (Filter.Eventually.of_forall fun y ↦ ⟨m y, hm_mem y, rfl⟩) hfm_int hint_m
  rwa [hcongr] at hj

private lemma binaryRenyiEntropyInv_condRenyiEntropy_le_integral {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) {α : ℝ} (hα : 0 < α) :
    binaryRenyiEntropyInv α (condRenyiEntropy α ν p) ≤
      ∫ y, min (prob (p y) 0) (prob (p y) 1) ∂ν := by
  let m : Y → ℝ := fun y ↦ min (prob (p y) 0) (prob (p y) 1)
  have hm_mem : ∀ y : Y, m y ∈ Set.Icc (0 : ℝ) (1 / 2) := fun y ↦ min_prob_fin_two_mem_Icc (p y)
  have hm_int : Integrable m ν := integrable_min_prob_fin_two ν hp
  by_cases h1 : α = 1
  · subst h1; rw [condRenyiEntropy_one, condShannonEntropy_def, binaryRenyiEntropyInv_def]
    have hcongr : (fun y ↦ shannonEntropy (p y)) = fun y ↦ binaryRenyiEntropy 1 (m y) :=
      funext fun y ↦ by rw [← renyiEntropy_one, renyiEntropy_pmf_fin_two zero_lt_one (p y)]
    rw [hcongr]; refine invFunOn_comp_integral_le ν isCompact_Icc
      (continuousOn_binaryRenyiEntropy zero_lt_one)
      (strictMonoOn_binaryRenyiEntropy zero_lt_one).injOn
      (by rw [image_binaryRenyiEntropy zero_lt_one, ← funext (binaryRenyiEntropyInv_def 1)]
          exact convexOn_binaryRenyiEntropyInv_one)
      hm_mem hm_int (hcongr ▸ hp.integrable_shannonEntropy)
  · have hH_mem : condRenyiEntropy α ν p ∈ Set.Icc 0 (Real.log 2) :=
      ⟨condRenyiEntropy_nonneg ν hp hα, by
        simpa using condRenyiEntropy_le_log_card (M := 2) ν hp hα⟩
    rw [binaryRenyiEntropyInv_eq_binaryRenyiNormInv hα h1 hH_mem,
      exp_one_sub_div_mul_condRenyiEntropy ν hp hα h1, condRenyiNorm_def, binaryRenyiNormInv_def]
    have hcongr : (fun y ↦ renyiNorm α (p y)) = fun y ↦ binaryRenyiNorm α (m y) :=
      funext fun y ↦ renyiNorm_pmf_fin_two α (p y)
    rw [hcongr]; rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact invFunOn_comp_integral_le ν isCompact_Icc (continuousOn_binaryRenyiNorm hα)
        (strictMonoOn_binaryRenyiNorm hα hlt).injOn
        (by rw [image_binaryRenyiNorm_of_lt_one hα hlt, ← funext (binaryRenyiNormInv_def α)]
            exact convexOn_binaryRenyiNormInv_of_lt_one hα hlt)
        hm_mem hm_int (hcongr ▸ hp.integrable_renyiNorm hα)
    · exact invFunOn_comp_integral_le ν isCompact_Icc (continuousOn_binaryRenyiNorm hα)
        (strictAntiOn_binaryRenyiNorm hgt).injOn
        (by rw [image_binaryRenyiNorm_of_one_lt hgt, ← funext (binaryRenyiNormInv_def α)]
            exact convexOn_binaryRenyiNormInv_of_one_lt hgt)
        hm_mem hm_int (hcongr ▸ hp.integrable_renyiNorm hα)

/-- **Example 1, Equation (22) lower bound**: for any measurable binary posterior `(ν, p)` and
`α > 0, ρ ≥ 0`, `1 + (2 ^ ρ - 1) * h_α⁻¹(H_α(X|Y)) ≤ G_ρ(X|Y)`. -/
theorem binary_condGuessingEntropy_lower_bound {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ) :
    1 + (2 ^ ρ - 1) * binaryRenyiEntropyInv α (condRenyiEntropy α ν p) ≤
      condGuessingEntropy ρ ν p := by
  rw [condGuessingEntropy_fin_two_eq ν hp hρ]
  linarith [mul_le_mul_of_nonneg_left (binaryRenyiEntropyInv_condRenyiEntropy_le_integral ν hp hα)
    (sub_nonneg.mpr (Real.one_le_rpow one_le_two hρ))]

private lemma chord_le_of_concaveOn_Icc {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) f)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (1 - 2 * m) * f 0 + (2 * m) * f (1 / 2) ≤ f m := by
  have h := hf.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    (by linarith [hm.2] : 0 ≤ 1 - 2 * m) (by linarith [hm.1] : 0 ≤ 2 * m) (by ring)
  simp only [smul_eq_mul] at h
  rwa [show (1 - 2 * m) * (0 : ℝ) + (2 * m) * (1 / 2 : ℝ) = m by ring] at h

private lemma pointwise_chord_le_of_ne_one {α m : ℝ} (hα : 0 < α) (h1 : α ≠ 1)
    (hm : m ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    m ≤ (1 / 2) * ((binaryRenyiNorm α m - 1) / ((2 : ℝ) ^ ((1 - α) / α) - 1)) := by
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hconc := chord_le_of_concaveOn_Icc (concaveOn_binaryRenyiNorm hα hlt) hm
    rw [binaryRenyiNorm_zero hα, binaryRenyiNorm_half α] at hconc
    have hden : 0 < (2 : ℝ) ^ ((1 - α) / α) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos (sub_pos.mpr hlt) hα))
    linarith [(le_div_iff₀ hden).mpr (by linarith :
      2 * m * ((2 : ℝ) ^ ((1 - α) / α) - 1) ≤ binaryRenyiNorm α m - 1)]
  · have hconv := chord_le_of_concaveOn_Icc (convexOn_binaryRenyiNorm hgt).neg hm
    simp only [Pi.neg_apply, binaryRenyiNorm_zero hα, binaryRenyiNorm_half α] at hconv
    have hden : 0 < 1 - (2 : ℝ) ^ ((1 - α) / α) := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos (sub_neg.mpr hgt) hα))
    have hdiv := (le_div_iff₀ hden).mpr (by linarith :
      2 * m * (1 - (2 : ℝ) ^ ((1 - α) / α)) ≤ 1 - binaryRenyiNorm α m)
    linarith [show (1 - binaryRenyiNorm α m) / (1 - (2 : ℝ) ^ ((1 - α) / α)) =
      (binaryRenyiNorm α m - 1) / ((2 : ℝ) ^ ((1 - α) / α) - 1) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring]

/-- **Example 1, Equation (22) upper bound (`α > 0, α ≠ 1`)**: for any measurable binary posterior
`(ν, p)`, `G_ρ(X|Y) ≤
1 + ((2 ^ ρ - 1) / 2) * (exp(((1 - α) / α) * H_α(X|Y)) - 1) / (2 ^ ((1 - α) / α) - 1)`. -/
theorem binary_condGuessingEntropy_upper_bound {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) {α ρ : ℝ} (hα : 0 < α) (h1 : α ≠ 1) (hρ : 0 ≤ ρ) :
    condGuessingEntropy ρ ν p ≤ 1 + ((2 ^ ρ - 1) / 2) *
      ((Real.exp (((1 - α) / α) * condRenyiEntropy α ν p) - 1) /
        ((2 : ℝ) ^ ((1 - α) / α) - 1)) := by
  let c : ℝ := (2 : ℝ) ^ ((1 - α) / α) - 1
  have hint : Integrable (fun y ↦ (1 / 2 : ℝ) * ((renyiNorm α (p y) - 1) / c)) ν := by
    simpa [Pi.sub_apply, Pi.div_apply, Pi.mul_apply] using
      (((hp.integrable_renyiNorm hα).sub
        (integrable_const (μ := ν) (1 : ℝ))).div_const c).const_mul (1 / 2 : ℝ)
  have hint_le := integral_mono (integrable_min_prob_fin_two ν hp) hint fun y ↦ by
    rw [renyiNorm_pmf_fin_two]
    exact pointwise_chord_le_of_ne_one hα h1 (min_prob_fin_two_mem_Icc _)
  rw [integral_const_mul, integral_div,
    integral_sub (hp.integrable_renyiNorm hα) (integrable_const (μ := ν) (1 : ℝ)),
    integral_const, probReal_univ, one_smul, ← condRenyiNorm_def,
    ← exp_one_sub_div_mul_condRenyiEntropy ν hp hα h1] at hint_le
  dsimp [c] at hint_le; rw [condGuessingEntropy_fin_two_eq ν hp hρ]
  linarith [mul_le_mul_of_nonneg_left hint_le (sub_nonneg.mpr (Real.one_le_rpow one_le_two hρ))]

/-- **Example 1, Equation (22) upper bound (`α = 1`)**: for any measurable binary posterior
`(ν, p)`, `G_ρ(X|Y) ≤ 1 + ((2 ^ ρ - 1) / 2) * (H(X|Y) / log 2)`. -/
theorem binary_condGuessingEntropy_upper_bound_one {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    condGuessingEntropy ρ ν p ≤ 1 + ((2 ^ ρ - 1) / 2) * (condShannonEntropy ν p / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint_le := integral_mono (integrable_min_prob_fin_two ν hp)
    ((hp.integrable_shannonEntropy.div_const (Real.log 2)).const_mul (1 / 2)) fun y ↦ by
      have hconc := chord_le_of_concaveOn_Icc concaveOn_binaryRenyiEntropy_one
        (min_prob_fin_two_mem_Icc (p y))
      rw [binaryRenyiEntropy_zero zero_lt_one, binaryRenyiEntropy_half zero_lt_one,
        ← renyiEntropy_pmf_fin_two zero_lt_one (p y), renyiEntropy_one] at hconc
      linarith [(le_div_iff₀ hlog2).mpr (by linarith :
        2 * min (prob (p y) 0) (prob (p y) 1) * Real.log 2 ≤ shannonEntropy (p y))]
  rw [integral_const_mul, integral_div, ← condShannonEntropy_def] at hint_le
  rw [condGuessingEntropy_fin_two_eq ν hp hρ]
  linarith [mul_le_mul_of_nonneg_left hint_le (sub_nonneg.mpr (Real.one_le_rpow one_le_two hρ))]

private lemma hasDerivAt_half_add_rpow {t : ℝ} (ht : 0 < 1 / 2 + t) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 + x) ^ r) (r * (1 / 2 + t) ^ (r - 1)) t :=
  ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).comp t
    ((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t))).congr_deriv (by ring)

private lemma hasDerivAt_half_sub_rpow {t : ℝ} (ht : 0 < 1 / 2 - t) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 - x) ^ r) (-r * (1 / 2 - t) ^ (r - 1)) t :=
  ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).comp t
    ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t))).congr_deriv (by ring)

private lemma tendsto_div_sq_nhdsGT {g g' : ℝ → ℝ} {L : ℝ}
    (hg : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t) (hg0 : ContinuousAt g 0)
    (hg_val : g 0 = 0) (hg'0 : g' 0 = 0) (hg' : HasDerivAt g' (2 * L) 0) :
    Tendsto (fun t : ℝ ↦ g t / t ^ 2) (𝓝[>] 0) (𝓝 L) := by
  have hsl2 : Tendsto (fun t : ℝ ↦ g' t / (2 * t)) (𝓝[>] 0) (𝓝 L) := by
    have h := (by simpa [div_eq_inv_mul, hg'0] using hg'.tendsto_slope_zero_right :
      Tendsto (fun t : ℝ ↦ g' t / t) (𝓝[>] 0) (𝓝 (2 * L))).div_const 2
    rw [show (2 * L) / 2 = L by ring] at h
    exact h.congr' (Eventually.of_forall fun t ↦ by dsimp; ring)
  exact HasDerivAt.lhopital_zero_nhdsGT
    (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht; exact hg t ht)
    (Eventually.of_forall fun t ↦ by simpa using hasDerivAt_pow 2 t)
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); linarith)
    (by simpa [hg_val] using hg0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) hsl2

private lemma tendsto_binaryEntropyGap_div_sq_one :
    Tendsto (fun t : ℝ ↦ (Real.log 2 - binaryRenyiEntropy 1 (1 / 2 - t)) / t ^ 2)
      (𝓝[>] 0) (𝓝 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.log 2 - binaryRenyiEntropy 1 (1 / 2 - t)
  let g' : ℝ → ℝ := fun t ↦ Real.log (1 / 2 + t) - Real.log (1 / 2 - t)
  have hg : ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt g (g' t) t := fun t ht ↦
    (((hasDerivAt_const t (Real.log 2)).sub ((((Real.hasDerivAt_mul_log
      (by linarith [ht.1] : (1 / 2 + t) ≠ 0)).comp t ((hasDerivAt_const t (1 / 2 : ℝ)).add
        (hasDerivAt_id t))).add ((Real.hasDerivAt_mul_log
      (by linarith [ht.2] : (1 / 2 - t) ≠ 0)).comp t ((hasDerivAt_const t (1 / 2 : ℝ)).sub
        (hasDerivAt_id t)))).neg)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp [g]; rw [binaryRenyiEntropy_one]; ring_nf)).congr_deriv
      (by dsimp [g']; ring)
  exact tendsto_div_sq_nhdsGT (fun t ht ↦ hg t ⟨by linarith [ht.1], ht.2⟩)
    (hg 0 (by norm_num)).continuousAt
    (by rw [sub_zero, binaryRenyiEntropy_half zero_lt_one, sub_self]) (by simp [g'])
    ((((Real.hasDerivAt_log (by norm_num)).comp 0 ((hasDerivAt_const 0 (1 / 2 : ℝ)).add
      (hasDerivAt_id 0))).sub ((Real.hasDerivAt_log (by norm_num)).comp 0
      ((hasDerivAt_const 0 (1 / 2 : ℝ)).sub (hasDerivAt_id 0)))).congr_deriv (by norm_num))

private lemma tendsto_binaryEntropyGap_div_sq_ne_one {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) :
    Tendsto (fun t : ℝ ↦ (Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (2 * α)) := by
  let g : ℝ → ℝ := fun t ↦ Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)
  let N : ℝ → ℝ := fun t ↦ (1 / 2 + t) ^ (α - 1) - (1 / 2 - t) ^ (α - 1)
  let S : ℝ → ℝ := fun t ↦ (1 / 2 + t) ^ α + (1 / 2 - t) ^ α
  let g' : ℝ → ℝ := fun t ↦ (α / (α - 1)) * (N t / S t)
  have hg : ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt g (g' t) t := fun t ht ↦ by
    have hp : 0 < 1 / 2 + t := by linarith [ht.1]
    have hm : 0 < 1 / 2 - t := by linarith [ht.2]
    have hS : 0 < S t := add_pos (Real.rpow_pos_of_pos hp α) (Real.rpow_pos_of_pos hm α)
    have heq : (fun x : ℝ ↦
        Real.log 2 - (1 - α)⁻¹ * Real.log ((1 / 2 + x) ^ α + (1 / 2 - x) ^ α)) =ᶠ[𝓝 t] g := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      dsimp [g]
      rw [binaryRenyiEntropy_eq_div_log hα h1 (by linarith [hx.2]) (by linarith [hx.1]),
        show (1 : ℝ) - (1 / 2 - x) = 1 / 2 + x by ring]
    refine (((hasDerivAt_const t (Real.log 2)).sub (((hasDerivAt_half_add_rpow hp α).add
      (hasDerivAt_half_sub_rpow hm α)).log hS.ne' |>.const_mul (1 - α)⁻¹)).congr_of_eventuallyEq
      heq.symm).congr_deriv ?_
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr h1.symm
    have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr h1
    dsimp [g', N, S]; field_simp; ring
  have hg' : HasDerivAt g' (2 * (2 * α)) 0 := by
    have hS0 : S 0 = 2 * (1 / 2 : ℝ) ^ α := by simp [S]; ring
    have hS0_ne : S 0 ≠ 0 := hS0 ▸ mul_ne_zero two_ne_zero (by positivity)
    have hN_d : HasDerivAt N (2 * (α - 1) * (1 / 2 : ℝ) ^ (α - 2)) 0 :=
      ((hasDerivAt_half_add_rpow (t := 0) (by norm_num) (α - 1)).sub
        (hasDerivAt_half_sub_rpow (t := 0) (by norm_num) (α - 1))).congr_deriv
        (by simp only [add_zero, sub_zero, sub_sub]; norm_num; ring)
    have hS_d : HasDerivAt S 0 0 :=
      ((hasDerivAt_half_add_rpow (t := 0) (by norm_num) α).add
        (hasDerivAt_half_sub_rpow (t := 0) (by norm_num) α)).congr_deriv
        (by simp only [add_zero, sub_zero]; ring)
    refine ((hN_d.div hS_d hS0_ne).const_mul (α / (α - 1))).congr_deriv ?_
    have hhalf : (1 / 2 : ℝ) ^ α = (1 / 2 : ℝ) ^ (α - 2) * (1 / 4) := by
      rw [show α = (α - 2) + 2 by ring, Real.rpow_add (by norm_num)]; norm_num
    set c : ℝ := (1 / 2 : ℝ) ^ (α - 2); have hc_ne : c ≠ 0 := by positivity
    have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [show N 0 = 0 by simp [N], hS0, zero_mul, sub_zero, hhalf]; field_simp; ring
  exact tendsto_div_sq_nhdsGT (fun t ht ↦ hg t ⟨by linarith [ht.1], ht.2⟩)
    (hg 0 (by norm_num)).continuousAt
    (by rw [sub_zero, binaryRenyiEntropy_half hα, sub_self]) (by simp [g', N]) hg'

private lemma tendsto_self_div_sqrt_binaryEntropyGap {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun t : ℝ ↦ t / Real.sqrt ((Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)) / (2 * α)))
      (𝓝[>] 0) (𝓝 1) := by
  have hlhop : Tendsto (fun t : ℝ ↦ (Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (2 * α)) := by
    by_cases h1 : α = 1; · subst h1; simpa using tendsto_binaryEntropyGap_div_sq_one
    · exact tendsto_binaryEntropyGap_div_sq_ne_one hα h1
  have hdiv' : Tendsto
      (fun t : ℝ ↦ (Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)) / (2 * α * t ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 := hlhop.div_const (2 * α)
    rw [div_self (by positivity)] at h0
    exact h0.congr' (Eventually.of_forall fun t ↦ by dsimp; ring)
  have hsqrt : Tendsto (fun t : ℝ ↦
      Real.sqrt ((Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)) / (2 * α * t ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hdiv'
  have hinv : Tendsto (fun t : ℝ ↦
      (Real.sqrt ((Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)) / (2 * α * t ^ 2)))⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [inv_one] using hsqrt.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  rw [show (Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)) / (2 * α * t ^ 2) =
      ((Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)) / (2 * α)) / t ^ 2 by ring,
    Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.1.le, inv_div]

/-- **First-order inverse asymptotic (`main.tex` line 555)**: for `α > 0`,
`(1 / 2 - h_α⁻¹(log 2 - δ)) / √(δ / (2 α log e)) → 1` as `δ → 0⁺`. -/
theorem tendsto_one_half_sub_binaryRenyiEntropyInv_div_sqrt {α : ℝ} (hα : 0 < α) :
    Tendsto (fun δ : ℝ ↦ (1 / 2 - binaryRenyiEntropyInv α (Real.log 2 - δ)) /
      Real.sqrt (δ / (2 * α * Real.log (Real.exp 1)))) (𝓝[>] 0) (𝓝 1) := by
  simp only [Real.log_exp, mul_one]
  let t : ℝ → ℝ := fun δ ↦ 1 / 2 - binaryRenyiEntropyInv α (Real.log 2 - δ)
  have hIoo := Ioo_mem_nhdsGT (Real.log_pos one_lt_two)
  have ht_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < t δ := by
    filter_upwards [hIoo] with δ hδ
    have hy : Real.log 2 - δ ∈ Set.Icc 0 (Real.log 2) := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have hlt : binaryRenyiEntropy α (binaryRenyiEntropyInv α (Real.log 2 - δ)) <
        binaryRenyiEntropy α (1 / 2) := by
      rw [binaryRenyiEntropy_binaryRenyiEntropyInv hα hy,
        binaryRenyiEntropy_half hα]; linarith [hδ.1]
    have hp_lt := (strictMonoOn_binaryRenyiEntropy hα).lt_iff_lt
      (binaryRenyiEntropyInv_mem_Icc hα hy) ⟨by norm_num, le_rfl⟩ |>.mp hlt
    dsimp [t]; linarith
  have ht_tendsto0 : Tendsto t (𝓝[>] 0) (𝓝 0) := by
    have hsub : Tendsto (fun δ : ℝ ↦ Real.log 2 - δ) (𝓝[>] 0) (𝓝 (Real.log 2 - 0)) :=
      ((tendsto_const_nhds (x := Real.log 2)).sub tendsto_id).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at hsub
    have hmap : Tendsto (fun δ : ℝ ↦ Real.log 2 - δ) (𝓝[>] 0)
        (𝓝[Set.Icc 0 (Real.log 2)] (Real.log 2)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub, by
        filter_upwards [hIoo] with δ hδ; exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩⟩
    have hcomp := ((continuousOn_binaryRenyiEntropyInv hα) (Real.log 2)
      ⟨(Real.log_pos one_lt_two).le, le_rfl⟩).tendsto.comp hmap
    rw [binaryRenyiEntropyInv_log_two hα] at hcomp
    simpa only [Function.comp_apply, sub_self] using (tendsto_const_nhds (x :=
      (1 / 2 : ℝ))).sub hcomp
  refine ((tendsto_self_div_sqrt_binaryEntropyGap hα).comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht_tendsto0, ht_pos⟩)).congr' ?_
  filter_upwards [hIoo] with δ hδ; dsimp only [Function.comp_apply, t]
  rw [sub_sub_cancel, binaryRenyiEntropy_binaryRenyiEntropyInv hα
    ⟨by linarith [hδ.2], by linarith [hδ.1]⟩, sub_sub_cancel]

/-- Non-asymptotic upper bound on binary guessing advantage in terms of `h_α⁻¹`:
`ΔG_ρ(X; Y) ≤ (2 ^ ρ - 1) * (1 / 2 - h_α⁻¹(log 2 - ΔH_α(X; Y)))`. -/
theorem guessingAdvantage_le_binaryRenyiEntropyInv {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ) :
    guessingAdvantage ρ ν p ≤
      (2 ^ ρ - 1) * (1 / 2 - binaryRenyiEntropyInv α (Real.log 2 - infoAdvantage α ν p)) := by
  have hlow := binary_condGuessingEntropy_lower_bound ν hp hα hρ
  rw [guessingAdvantage_def, uniformGuessingEntropy_two_eq, infoAdvantage_def,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, sub_sub_cancel]; linarith

/-- **Example 1, Equation (23) (lines 556–559)**: for any `α > 0`, `ρ ≥ 0`, and `ε > 0`,
there exists `η > 0` such that for every measurable binary posterior `(ν, p)` with
`ΔH_α(X; Y) < η`, `ΔG_ρ(X; Y) ≤ (1 + ε) * (2 ^ ρ - 1) * √(ΔH_α(X; Y) / (2 α log e))`. -/
theorem binary_smallLeakage_guessingAdvantage_upper_bound {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ) :
    ∀ ε > 0, ∃ η > 0, ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
      [IsProbabilityMeasure ν] (p : Y → PMF (Fin 2)),
      IsMeasurablePosterior p → infoAdvantage α ν p < η →
      guessingAdvantage ρ ν p ≤ (1 + ε) * (2 ^ ρ - 1) *
        Real.sqrt (infoAdvantage α ν p / (2 * α * Real.log (Real.exp 1))) := by
  intro ε hε; obtain ⟨η, hη, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_one_half_sub_binaryRenyiEntropyInv_div_sqrt hα) ε hε
  refine ⟨η, hη, fun {Y} _ ν _ p hp hinfo ↦ ?_⟩
  have hbase := guessingAdvantage_le_binaryRenyiEntropyInv ν hp hα hρ
  have h2ρ : 0 ≤ (2 : ℝ) ^ ρ - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hρ)
  rcases eq_or_lt_of_le (infoAdvantage_nonneg (M := 2) ν hp hα) with h0 | hpos
  · rw [← h0, sub_zero, binaryRenyiEntropyInv_log_two hα, sub_self, mul_zero] at hbase
    simpa [← h0] using hbase
  · have hdist := hbound hpos (by simpa [Real.dist_eq, abs_of_pos hpos] using hinfo)
    rw [Real.dist_eq, abs_lt] at hdist
    have hsqrt_pos : 0 < Real.sqrt (infoAdvantage α ν p / (2 * α * Real.log (Real.exp 1))) :=
      Real.sqrt_pos.mpr (by rw [Real.log_exp, mul_one]; positivity)
    have hle1 := (div_le_iff₀ hsqrt_pos).mp (by linarith [hdist.2] :
      (1 / 2 - binaryRenyiEntropyInv α (Real.log 2 - infoAdvantage α ν p)) /
        Real.sqrt (infoAdvantage α ν p / (2 * α * Real.log (Real.exp 1))) ≤ 1 + ε)
    exact hbase.trans ((mul_le_mul_of_nonneg_left hle1 h2ρ).trans_eq (by ring))

/-- Guessing advantage of the constant Bernoulli posterior `B(1 / 2 - t)` is `(2 ^ ρ - 1) * t`. -/
theorem guessingAdvantage_bernoulliPMF_half_sub {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) :
    guessingAdvantage ρ ν (fun _ ↦ bernoulliPMF (1 / 2 - t) (by linarith) (by linarith)) =
      (2 ^ ρ - 1) * t := by
  rw [guessingAdvantage_const, uniformGuessingEntropy_two_eq,
    guessingEntropy_bernoulliPMF hρ (by linarith) (by linarith) (by linarith)]; ring

/-- Information advantage of `B(1 / 2 - t)` is `log 2 - h_α(1 / 2 - t)`. -/
theorem infoAdvantage_bernoulliPMF_half_sub {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (α : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    infoAdvantage α ν (fun _ ↦ bernoulliPMF (1 / 2 - t) (by linarith) (by linarith)) =
      Real.log 2 - binaryRenyiEntropy α (1 / 2 - t) := by
  rw [infoAdvantage_const, renyiEntropy_bernoulliPMF]; norm_num

/-- **Exact attainment of the Equation (22) lower bound on `B(1 / 2 - t)`**. -/
theorem binary_lower_bound_attained_bernoulli {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {α ρ t : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    condGuessingEntropy ρ ν (fun _ ↦ bernoulliPMF (1 / 2 - t) (by linarith) (by linarith)) =
      1 + (2 ^ ρ - 1) * binaryRenyiEntropyInv α (condRenyiEntropy α ν
        (fun _ ↦ bernoulliPMF (1 / 2 - t) (by linarith) (by linarith))) := by
  have hp : 1 / 2 - t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  rw [condGuessingEntropy_const, condRenyiEntropy_const,
    guessingEntropy_bernoulliPMF hρ hp.1 (hp.2.trans (by norm_num)) hp.2,
    renyiEntropy_bernoulliPMF α hp.1 (hp.2.trans (by norm_num)),
    binaryRenyiEntropyInv_binaryRenyiEntropy hα hp]

/-- **Exact asymptotic attainment of Equation (23) on `B(1 / 2 - t)`**: as `t → 0⁺`,
`((2 ^ ρ - 1) * t) / ((2 ^ ρ - 1) * √((log 2 - h_α(1 / 2 - t)) / (2 α log e))) → 1`. -/
theorem tendsto_bernoulliPMF_guessingAdvantage_div_sqrt {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    Tendsto (fun t : ℝ ↦ ((2 ^ ρ - 1) * t) / ((2 ^ ρ - 1) *
      Real.sqrt ((Real.log 2 - binaryRenyiEntropy α (1 / 2 - t)) /
        (2 * α * Real.log (Real.exp 1))))) (𝓝[>] 0) (𝓝 1) := by
  have h2ρ_ne : (2 : ℝ) ^ ρ - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow one_lt_two hρ).ne'
  simp only [Real.log_exp, mul_one]
  refine (tendsto_self_div_sqrt_binaryEntropyGap hα).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _; rw [mul_div_mul_left _ _ h2ρ_ne]

end BinaryConditionalBounds

/-! ### Section 4: First-Order Lower Bound (Equation (24)) and Limiting Coefficient Discrepancy
at `α → 1` -/

section BinaryLowerBoundAndErratum

/-- First-order lower-bound coefficient in Equation (24) (`main.tex` line 563):
`((2 ^ ρ - 1) / 2) * (((1 - α) / α) * (2 ^ ((1 - α) / α) / (2 ^ ((1 - α) / α) - 1))) / log e`. -/
def binaryLowerCoeff (α ρ : ℝ) : ℝ :=
  ((2 ^ ρ - 1) / 2) * (((1 - α) / α) *
    ((2 : ℝ) ^ ((1 - α) / α) / ((2 : ℝ) ^ ((1 - α) / α) - 1))) / Real.log (Real.exp 1)

/-- Definitional unfolding of `binaryLowerCoeff`. -/
lemma binaryLowerCoeff_def (α ρ : ℝ) : binaryLowerCoeff α ρ = ((2 ^ ρ - 1) / 2) *
    (((1 - α) / α) * ((2 : ℝ) ^ ((1 - α) / α) / ((2 : ℝ) ^ ((1 - α) / α) - 1))) /
      Real.log (Real.exp 1) := by rw [binaryLowerCoeff]

/-- Exact non-asymptotic lower-bound curve for `ΔG_ρ(X; Y)` in terms of `δ = ΔH_α(X; Y)`. -/
def binaryLowerCurve (α ρ δ : ℝ) : ℝ :=
  ((2 ^ ρ - 1) / 2) * (((2 : ℝ) ^ ((1 - α) / α) / ((2 : ℝ) ^ ((1 - α) / α) - 1)) *
    (1 - Real.exp (-((1 - α) / α) * δ)))

/-- Definitional unfolding of `binaryLowerCurve`. -/
lemma binaryLowerCurve_def (α ρ δ : ℝ) : binaryLowerCurve α ρ δ = ((2 ^ ρ - 1) / 2) *
    (((2 : ℝ) ^ ((1 - α) / α) / ((2 : ℝ) ^ ((1 - α) / α) - 1)) *
      (1 - Real.exp (-((1 - α) / α) * δ))) := by rw [binaryLowerCurve]

/-- **Exact lower bound on binary guessing advantage (`α > 0, α ≠ 1`)**:
`binaryLowerCurve α ρ (ΔH_α(X; Y)) ≤ ΔG_ρ(X; Y)` for every measurable binary posterior `(ν, p)`. -/
theorem binary_guessingAdvantage_lower_bound_of_ne_one {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) {α ρ : ℝ} (hα : 0 < α) (h1 : α ≠ 1) (hρ : 0 ≤ ρ) :
    binaryLowerCurve α ρ (infoAdvantage α ν p) ≤ guessingAdvantage ρ ν p := by
  have hup := binary_condGuessingEntropy_upper_bound ν hp hα h1 hρ
  rw [guessingAdvantage_def, uniformGuessingEntropy_two_eq, binaryLowerCurve_def]
  set r : ℝ := (1 - α) / α; have hr_ne : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1.symm) hα.ne'
  have h2r_ne : (2 : ℝ) ^ r - 1 ≠ 0 := by
    rcases lt_or_gt_of_ne hr_ne with h | h
    exacts [(sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h)).ne,
      (sub_pos.mpr (Real.one_lt_rpow one_lt_two h)).ne']
  have hexp : Real.exp (r * condRenyiEntropy α ν p) =
      (2 : ℝ) ^ r * Real.exp (-r * infoAdvantage α ν p) := by
    rw [infoAdvantage_def, show ((2 : ℕ) : ℝ) = 2 by norm_num,
      show r * condRenyiEntropy α ν p =
        r * Real.log 2 + (-r * (Real.log 2 - condRenyiEntropy α ν p)) by ring,
      Real.exp_add, Real.rpow_def_of_pos zero_lt_two, mul_comm r (Real.log 2)]
  set b : ℝ := (2 : ℝ) ^ r; set e : ℝ := Real.exp (-r * infoAdvantage α ν p); rw [hexp] at hup
  have hsub : ((2 : ℝ) ^ ρ - 1) / 2 * (1 - (b * e - 1) / (b - 1)) ≤
      1 + ((2 : ℝ) ^ ρ - 1) / 2 - condGuessingEntropy ρ ν p := by linarith
  rwa [show 1 - (b * e - 1) / (b - 1) = (b / (b - 1)) * (1 - e) by field_simp; ring] at hsub

/-- **First-order limit of the binary lower-bound curve (Equation (24), line 563)**:
for `α ≠ 0, α ≠ 1`, `binaryLowerCurve α ρ δ / δ → binaryLowerCoeff α ρ` as `δ → 0⁺`. -/
theorem tendsto_binary_lower_curve_div_infoAdv {α : ℝ} (_hα : α ≠ 0) (_h1 : α ≠ 1) (ρ : ℝ) :
    Tendsto (fun δ : ℝ ↦ binaryLowerCurve α ρ δ / δ) (𝓝[>] 0)
      (𝓝 (binaryLowerCoeff α ρ)) := by
  let r : ℝ := (1 - α) / α
  have hderiv : HasDerivAt (fun δ : ℝ ↦ 1 - Real.exp (-r * δ)) r 0 :=
    ((hasDerivAt_const 0 (1 : ℝ)).sub ((Real.hasDerivAt_exp (-r * 0)).comp 0
      ((hasDerivAt_id 0).const_mul (-r)))).congr_deriv (by simp)
  have hslope : Tendsto (fun δ : ℝ ↦ (1 - Real.exp (-r * δ)) / δ) (𝓝[>] 0) (𝓝 r) := by
    simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hmul := hslope.const_mul (((2 ^ ρ - 1) / 2) * ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)))
  rw [show (((2 ^ ρ - 1) / 2) * ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1))) * r = binaryLowerCoeff α ρ by
    rw [binaryLowerCoeff_def, Real.log_exp, div_one]; dsimp [r]; ring] at hmul
  exact hmul.congr' (Eventually.of_forall fun δ ↦ by
    dsimp; rw [binaryLowerCurve_def]; dsimp [r]; ring)

/-- **Example 1, first-order lower bound (`main.tex` Equation (24), lines 560–564)**:
for `α > 0`, `α ≠ 1`, `ρ > 0`, and `ε > 0`, there exists `η > 0` such that for every measurable
binary posterior `(ν, p)` with `ΔH_α(X; Y) < η`,
`(1 - ε) * binaryLowerCoeff α ρ * ΔH_α(X; Y) ≤ ΔG_ρ(X; Y)`. -/
theorem binary_smallLeakage_guessingAdvantage_lower_bound {α ρ : ℝ} (hα : 0 < α) (h1 : α ≠ 1)
    (hρ : 0 < ρ) :
    ∀ ε > 0, ∃ η > 0, ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
      [IsProbabilityMeasure ν] (p : Y → PMF (Fin 2)),
      IsMeasurablePosterior p → infoAdvantage α ν p < η →
      (1 - ε) * binaryLowerCoeff α ρ * infoAdvantage α ν p ≤ guessingAdvantage ρ ν p := by
  intro ε hε
  have hc_pos : 0 < binaryLowerCoeff α ρ := by
    rw [binaryLowerCoeff_def, Real.log_exp, div_one]
    have h2ρ : 0 < (2 : ℝ) ^ ρ - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hρ)
    set r : ℝ := (1 - α) / α
    have hr_mul : 0 < r * ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) := by
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hr : 0 < r := div_pos (sub_pos.mpr hlt) hα
        have h2r : 0 < (2 : ℝ) ^ r - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hr)
        exact mul_pos hr (div_pos (Real.rpow_pos_of_pos zero_lt_two r) h2r)
      · have hr : r < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hgt) hα
        have h2r : (2 : ℝ) ^ r - 1 < 0 :=
          sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr)
        exact mul_pos_of_neg_of_neg hr
          (div_neg_of_pos_of_neg (Real.rpow_pos_of_pos zero_lt_two r) h2r)
    exact mul_pos (div_pos h2ρ zero_lt_two) hr_mul
  obtain ⟨η, hη, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_binary_lower_curve_div_infoAdv hα.ne' h1 ρ)
    (ε * binaryLowerCoeff α ρ) (mul_pos hε hc_pos)
  refine ⟨η, hη, fun {Y} _ ν _ p hp hinfo ↦ ?_⟩
  have hlow := binary_guessingAdvantage_lower_bound_of_ne_one ν hp hα h1 hρ.le
  rcases eq_or_lt_of_le (infoAdvantage_nonneg (M := 2) ν hp hα) with h0 | hpos
  · rw [← h0, binaryLowerCurve_def, mul_zero, Real.exp_zero, sub_self, mul_zero,
      mul_zero] at hlow
    simpa [← h0] using hlow
  · have hdist := hbound hpos (by simpa [Real.dist_eq, abs_of_pos hpos] using hinfo)
    rw [Real.dist_eq, abs_lt] at hdist
    have hdiv : (1 - ε) * binaryLowerCoeff α ρ ≤
        binaryLowerCurve α ρ (infoAdvantage α ν p) / infoAdvantage α ν p := by
      rw [sub_mul, one_mul]; linarith [hdist.1]
    exact ((le_div_iff₀ hpos).mp hdiv).trans hlow

/-- **Exact `α → 1` limit of `binaryLowerCoeff α ρ`**:
`Tendsto (fun α ↦ binaryLowerCoeff α ρ) (𝓝[≠] 1) (𝓝 ((2 ^ ρ - 1) / (2 * Real.log 2)))`. -/
theorem tendsto_binaryLowerCoeff_one (ρ : ℝ) :
    Tendsto (fun α ↦ binaryLowerCoeff α ρ) (𝓝[≠] 1)
      (𝓝 ((2 ^ ρ - 1) / (2 * Real.log 2))) := by
  let r : ℝ → ℝ := fun α ↦ (1 - α) / α
  have hr_cont : ContinuousAt (fun α : ℝ ↦ (1 - α) / α) 1 :=
    (continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero
  have hr_tendsto : Tendsto r (𝓝[≠] 1) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [r] using hr_cont.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))]
        with α hα1 (hα0 : 0 < α); exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hα1)) hα0.ne'⟩
  have hderiv2 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x) (Real.log 2) 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.log 2 * x)) (Real.log 2) 0 :=
      ((Real.hasDerivAt_exp (Real.log 2 * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log 2))).congr_deriv (by simp)
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x : ℝ ↦ by
      dsimp; rw [Real.rpow_def_of_pos zero_lt_two, mul_comm])
  have hslope : Tendsto (fun x : ℝ ↦ ((2 : ℝ) ^ x - 1) / x) (𝓝[≠] 0) (𝓝 (Real.log 2)) :=
    hderiv2.tendsto_slope.congr' (Eventually.of_forall fun x ↦ by
      simp [slope_def_field, div_eq_inv_mul])
  have hpow_cont : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) (𝓝[≠] 0) (𝓝 1) := by
    simpa using ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hratio : Tendsto (fun x : ℝ ↦ x * ((2 : ℝ) ^ x / ((2 : ℝ) ^ x - 1)))
      (𝓝[≠] 0) (𝓝 (Real.log 2)⁻¹) := by
    have hmul0 := hpow_cont.mul (hslope.inv₀ (Real.log_pos one_lt_two).ne')
    rw [one_mul] at hmul0
    refine hmul0.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x _
    rw [inv_div]; ring
  have hmul := (hratio.comp hr_tendsto).const_mul ((2 ^ ρ - 1) / 2)
  rw [show ((2 ^ ρ - 1) / 2) * (Real.log 2)⁻¹ = (2 ^ ρ - 1) / (2 * Real.log 2) by ring] at hmul
  exact hmul.congr' (Eventually.of_forall fun α ↦ by
    simp only [Function.comp_apply, binaryLowerCoeff_def, Real.log_exp, div_one, r])

/-- **Refutation of the claimed `α → 1` limit on line 566 (`main.tex`)**: for `0 < ρ`,
`binaryLowerCoeff α ρ` does NOT converge to `(2 ^ ρ - 1) / (2 * Real.log (Real.exp 1))`. -/
theorem not_tendsto_binaryLowerCoeff_one_log_e {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ Tendsto (fun α ↦ binaryLowerCoeff α ρ) (𝓝[≠] 1)
      (𝓝 ((2 ^ ρ - 1) / (2 * Real.log (Real.exp 1)))) := by
  intro hfalse; have heq := tendsto_nhds_unique (tendsto_binaryLowerCoeff_one ρ) hfalse
  have hu_ne : (2 : ℝ) ^ ρ - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow one_lt_two hρ).ne'
  rw [Real.log_exp, mul_one,
    div_eq_div_iff (mul_ne_zero two_ne_zero (Real.log_pos one_lt_two).ne') two_ne_zero] at heq
  have hlog_eq : Real.log 2 = 1 := by have h2 := mul_left_cancel₀ hu_ne heq; linarith
  have hlt : Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num); linarith

/-- **Sharp repaired `α = 1` lower bound on binary guessing advantage**: for any measurable binary
posterior `(ν, p)` and `ρ ≥ 0`,
`((2 ^ ρ - 1) / 2) * (infoAdvantage 1 ν p / Real.log 2) ≤ guessingAdvantage ρ ν p`. -/
theorem binary_shannon_guessingAdvantage_lower_bound {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((2 ^ ρ - 1) / 2) * (infoAdvantage 1 ν p / Real.log 2) ≤ guessingAdvantage ρ ν p := by
  have hup := binary_condGuessingEntropy_upper_bound_one ν hp hρ
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [guessingAdvantage_def, uniformGuessingEntropy_two_eq, infoAdvantage_def, condRenyiEntropy_one,
    show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show (Real.log 2 - condShannonEntropy ν p) / Real.log 2 =
      1 - condShannonEntropy ν p / Real.log 2 by field_simp]
  linarith

/-- **Looser `log e` lower bound on binary guessing advantage at `α = 1` (line 566)**. -/
theorem binary_shannon_guessingAdvantage_lower_bound_log_e {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : Y → PMF (Fin 2)}
    (hp : IsMeasurablePosterior p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((2 ^ ρ - 1) / 2) * (infoAdvantage 1 ν p / Real.log (Real.exp 1)) ≤
      guessingAdvantage ρ ν p := by
  have hinfo : 0 ≤ infoAdvantage 1 ν p := infoAdvantage_nonneg (M := 2) ν hp zero_lt_one
  have h2ρ : 0 ≤ (2 : ℝ) ^ ρ - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hρ)
  have hdiv_le : infoAdvantage 1 ν p / Real.log (Real.exp 1) ≤
      infoAdvantage 1 ν p / Real.log 2 := by
    rw [Real.log_exp, div_one]
    exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr (mul_le_of_le_one_right hinfo
      ((Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)))
  exact (mul_le_mul_of_nonneg_left hdiv_le (div_nonneg h2ρ zero_le_two)).trans
    (binary_shannon_guessingAdvantage_lower_bound ν hp hρ)

/-- Binary erasure posterior on `Bool`: `true` yields `B(0)` and `false` yields `B(1 / 2)`. -/
def binaryErasurePosterior (b : Bool) : PMF (Fin 2) :=
  if b then bernoulliPMF 0 le_rfl zero_le_one
  else bernoulliPMF (1 / 2) (by norm_num) (by norm_num)

/-- Definitional unfolding of `binaryErasurePosterior`. -/
lemma binaryErasurePosterior_def (b : Bool) :
    binaryErasurePosterior b = if b then bernoulliPMF 0 le_rfl zero_le_one
      else bernoulliPMF (1 / 2) (by norm_num) (by norm_num) := by rw [binaryErasurePosterior]

/-- `binaryErasurePosterior` is a measurable posterior family on `Bool`. -/
theorem isMeasurablePosterior_binaryErasurePosterior :
    IsMeasurablePosterior binaryErasurePosterior :=
  (isMeasurablePosterior_iff _).mpr fun _ ↦ Measurable.of_discrete

private lemma binaryErasureMeasure_sum_eq_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∑ b : Bool, (if b then ENNReal.ofReal ε else ENNReal.ofReal (1 - ε)) = 1 := by
  rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hε0 (sub_nonneg.mpr hε1), add_sub_cancel, ENNReal.ofReal_one]

/-- Marginal probability measure on `Bool` with unmasked probability `ε ∈ [0, 1]`. -/
def binaryErasureMeasure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Measure Bool :=
  (PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal ε else ENNReal.ofReal (1 - ε))
    (binaryErasureMeasure_sum_eq_one hε0 hε1)).toMeasure

/-- Definitional unfolding of `binaryErasureMeasure`. -/
lemma binaryErasureMeasure_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binaryErasureMeasure ε hε0 hε1 =
      (PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal ε else ENNReal.ofReal (1 - ε))
        (by rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
            rw [← ENNReal.ofReal_add hε0 (sub_nonneg.mpr hε1), add_sub_cancel,
              ENNReal.ofReal_one])).toMeasure := by rw [binaryErasureMeasure]

/-- `binaryErasureMeasure ε hε0 hε1` is a probability measure. -/
instance isProbabilityMeasure_binaryErasureMeasure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure (binaryErasureMeasure ε hε0 hε1) := by
  rw [binaryErasureMeasure_def]; infer_instance

private lemma integral_binaryErasureMeasure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂(binaryErasureMeasure ε hε0 hε1) = ε * f true + (1 - ε) * f false := by
  rw [binaryErasureMeasure_def, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, Measure.real, smul_eq_mul,
    PMF.toMeasure_apply_singleton _ true (MeasurableSet.singleton true),
    PMF.toMeasure_apply_singleton _ false (MeasurableSet.singleton false),
    PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_ofReal hε0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)]

/-- Information advantage of the binary erasure channel with parameter `ε ∈ [0, 1]` at `α = 1`. -/
theorem infoAdvantage_one_binaryErasure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    infoAdvantage 1 (binaryErasureMeasure ε hε0 hε1) binaryErasurePosterior = ε * Real.log 2 := by
  have ht : binaryErasurePosterior true = bernoulliPMF 0 le_rfl zero_le_one := rfl
  have hf : binaryErasurePosterior false =
      bernoulliPMF (1 / 2) (by norm_num) (by norm_num) := rfl
  rw [infoAdvantage_def, condRenyiEntropy_one, condShannonEntropy_def,
    integral_binaryErasureMeasure, ht, hf]
  simp_rw [← renyiEntropy_one]
  rw [renyiEntropy_bernoulliPMF, renyiEntropy_bernoulliPMF,
    binaryRenyiEntropy_zero zero_lt_one, binaryRenyiEntropy_half zero_lt_one]; ring

/-- Guessing advantage of the binary erasure channel with parameter `ε ∈ [0, 1]`. -/
theorem guessingAdvantage_binaryErasure {ρ : ℝ} (hρ : 0 ≤ ρ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    guessingAdvantage ρ (binaryErasureMeasure ε hε0 hε1) binaryErasurePosterior =
      ((2 ^ ρ - 1) / 2) * ε := by
  have ht : binaryErasurePosterior true = bernoulliPMF 0 le_rfl zero_le_one := rfl
  have hf : binaryErasurePosterior false =
      bernoulliPMF (1 / 2) (by norm_num) (by norm_num) := rfl
  rw [guessingAdvantage_def, uniformGuessingEntropy_two_eq, condGuessingEntropy_def,
    integral_binaryErasureMeasure, ht, hf,
    guessingEntropy_bernoulliPMF hρ le_rfl zero_le_one (by norm_num),
    guessingEntropy_bernoulliPMF hρ (by norm_num) (by norm_num) le_rfl]; ring

/-- **Sharpness of `binary_shannon_guessingAdvantage_lower_bound`**: for every `ρ ≥ 0` and
`η > 0`, a binary mixture posterior on `Bool` with `0 < ΔH_1 < η` attains exact equality. -/
theorem binary_erasure_attains_sharp_shannon_bound {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ η > 0, ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν) (p : Bool → PMF (Fin 2)),
      IsMeasurablePosterior p ∧ 0 < infoAdvantage 1 ν p ∧ infoAdvantage 1 ν p < η ∧
      guessingAdvantage ρ ν p = ((2 ^ ρ - 1) / 2) * (infoAdvantage 1 ν p / Real.log 2) := by
  intro η hη; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ε : ℝ := min (1 / 2) (η / (2 * Real.log 2))
  refine ⟨binaryErasureMeasure ε (le_min (by norm_num) (by positivity))
    ((min_le_left _ _).trans (by norm_num)), inferInstance,
    binaryErasurePosterior, isMeasurablePosterior_binaryErasurePosterior, ?_, ?_, ?_⟩
  · rw [infoAdvantage_one_binaryErasure]; exact mul_pos (lt_min (by norm_num) (by positivity)) hlog2
  · rw [infoAdvantage_one_binaryErasure]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog2.le).trans_lt
      (by rw [show η / (2 * Real.log 2) * Real.log 2 = η / 2 by field_simp]; exact half_lt_self hη)
  · rw [guessingAdvantage_binaryErasure hρ, infoAdvantage_one_binaryErasure]
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'; field_simp

/-- Standing-hypothesis non-vacuity witness for `BinaryBounds`: exhibits the binary erasure
posterior over `Bool` with parameter `1 / 2`, having strictly positive information and guessing
advantages and attaining exact equality in `binary_shannon_guessingAdvantage_lower_bound`. -/
theorem nonvacuity_binaryBounds :
    ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν) (p : Bool → PMF (Fin 2)),
      IsMeasurablePosterior p ∧ 0 < infoAdvantage 1 ν p ∧ 0 < guessingAdvantage 1 ν p ∧
        guessingAdvantage 1 ν p = (1 / 2 : ℝ) * (infoAdvantage 1 ν p / Real.log 2) := by
  refine ⟨binaryErasureMeasure (1 / 2) (by norm_num) (by norm_num), inferInstance,
    binaryErasurePosterior, isMeasurablePosterior_binaryErasurePosterior, ?_, ?_, ?_⟩
  · rw [infoAdvantage_one_binaryErasure]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  · rw [guessingAdvantage_binaryErasure zero_le_one]; simp only [Real.rpow_one]; norm_num
  · rw [guessingAdvantage_binaryErasure zero_le_one, infoAdvantage_one_binaryErasure]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp only [Real.rpow_one]; field_simp; ring

end BinaryLowerBoundAndErratum

end Papers.arxiv_2401_17057

end

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Homa Nikbakht, Michèle Wigger, Shlomo Shamai (Shitz), and H. Vincent Poor, "Integrated Sensing and
Communication in the Finite Blocklength Regime", arXiv:2401.15752 (v1),
https://arxiv.org/abs/2401.15752, published in 2024 IEEE International Symposium on Information
Theory (ISIT), https://doi.org/10.1109/ISIT57864.2024.10619685. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_15752.Examples

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples to Proposition 1, Theorem 1, and Theorem 2

Formalizes under standard Lean axioms a three-input noiseless ISAC channel with partial state
feedback (`threeInputNoiselessISACTransition`) and an $\epsilon$-fraction message-dropping block
code (`messageDroppingBlockCode`) refuting the operational finite-blocklength claims of
Proposition 1 (`\label{prop1}`, `\eqref{eq:R2}`) and Theorem 2 (`\label{th2}`, `\eqref{eq:Rl}`)
for $\epsilon = 1 / 3$ and $\mathsf{D} = 1 / 4$ in Homa Nikbakht, Michèle Wigger, Shlomo Shamai
(Shitz), and H. Vincent Poor, *"Integrated Sensing and Communication in the Finite Blocklength
Regime"* (`arXiv:2401.15752v1`), along with integer-$\mathsf{M}$ quantization counterexamples for
Theorem 1.

## Main definitions

- `Papers.arxiv_2401_15752.threeInputNoiselessStatePMF`,
  `Papers.arxiv_2401_15752.threeInputNoiselessISACTransition`,
  `Papers.arxiv_2401_15752.threeInputNoiselessOptPMF`,
  `Papers.arxiv_2401_15752.nonZeroFin3Seqs`, `Papers.arxiv_2401_15752.messageDroppingCard`,
  `Papers.arxiv_2401_15752.messageDroppingBlockCode`,
  `Papers.arxiv_2401_15752.maxAchievableISACFeedbackRate`,
  `Papers.arxiv_2401_15752.maxAchievableISACBlockRate`

## Main results

- `Papers.arxiv_2401_15752.isacMutualInfo_threeInputNoiseless_le`,
  `Papers.arxiv_2401_15752.exists_feasible_inputPMF_threeInputNoiseless`,
  `Papers.arxiv_2401_15752.isAchievableISACBlock_messageDropping`,
  `Papers.arxiv_2401_15752.isAchievableISACFeedback_messageDropping`,
  `Papers.arxiv_2401_15752.one_sub_card_div_le_isacFeedbackErrorProb`,
  `Papers.arxiv_2401_15752.bddAbove_isAchievableISACFeedback`,
  `Papers.arxiv_2401_15752.bddAbove_isAchievableISACBlock`,
  `Papers.arxiv_2401_15752.logb_two_three_le_maxAchievableISACBlockRate`,
  `Papers.arxiv_2401_15752.logb_two_three_le_maxAchievableISACFeedbackRate`,
  `Papers.arxiv_2401_15752.not_proposition1_operational_asymptotics_feedback`,
  `Papers.arxiv_2401_15752.not_proposition1_operational_asymptotics_block`,
  `Papers.arxiv_2401_15752.not_proposition1_uniform_secondOrder_upper`,
  `Papers.arxiv_2401_15752.not_exists_nat_rate_eq_two_fifths`,
  `Papers.arxiv_2401_15752.not_exists_nat_rate_two_three_fifths_three_quarters`,
  `Papers.arxiv_2401_15752.tendsto_logb_div_atTop`,
  `Papers.arxiv_2401_15752.not_theorem2_converse_messageDropping_empirical`,
  `Papers.arxiv_2401_15752.not_theorem2_converse_optPMF`,
  `Papers.arxiv_2401_15752.not_theorem2_converse_forall_nondegenerate_PMF`,
  `Papers.arxiv_2401_15752.not_theorem2_converse_optPMF_128`

## References

- H. Nikbakht, M. Wigger, S. Shamai (Shitz), and H. V. Poor, *"Integrated Sensing and
  Communication in the Finite Blocklength Regime"*, arXiv:2401.15752v1, 2024 IEEE ISIT,
  doi:10.1109/ISIT57864.2024.10619685.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Asymptotics Filter InformationTheory Real Set

namespace Papers.arxiv_2401_15752

/-! ### Three-input noiseless channel with partial state feedback -/

section ThreeInputNoiseless

/-- Uniform Bernoulli-$(1/2)$ binary state distribution $P_S$ on `Bool`. -/
def threeInputNoiselessStatePMF : PMF Bool := bernoulliBoolPMF (1 / 2) (by norm_num) (by norm_num)

/-- Three-input noiseless ISAC channel with partial state feedback: output $Y = X$
deterministically, while feedback reveals $Z = S$ when $X = 0$ and $Z = \mathrm{false}$ when
$X \in \{1, 2\}$. -/
def threeInputNoiselessISACTransition : ISACTransition (Fin 3) Bool (Fin 3) Bool :=
  fun x s ↦ PMF.pure (x, if x = 0 then s else false)

private abbrev pS0 : PMF Bool := threeInputNoiselessStatePMF
private abbrev w0 : ISACTransition (Fin 3) Bool (Fin 3) Bool := threeInputNoiselessISACTransition
private abbrev d0 : Bool → Bool → ℝ := hammingDistortion

private lemma hammingDistortion_nonneg (s s_hat : Bool) : 0 ≤ d0 s s_hat := by
  rw [d0]; cases s <;> cases s_hat <;> first
    | rw [hammingDistortion_self] | (rw [hammingDistortion_false_true]; norm_num)
    | (rw [hammingDistortion_true_false]; norm_num)

private lemma toReal_pS0 (s : Bool) : (pS0 s).toReal = 1 / 2 := by
  cases s
  · rw [pS0, threeInputNoiselessStatePMF, toReal_bernoulliBoolPMF_false]; norm_num
  · rw [pS0, threeInputNoiselessStatePMF, toReal_bernoulliBoolPMF_true]

private lemma isacFeedbackKernel_w0 (x : Fin 3) (s : Bool) :
    isacFeedbackKernel w0 x s = PMF.pure (if x = 0 then s else false) := by
  rw [isacFeedbackKernel_def, w0, threeInputNoiselessISACTransition, PMF.pure_map]

/-- The effective forward channel of `threeInputNoiselessISACTransition` is `PMF.pure`. -/
theorem isacForwardChannel_threeInputNoiseless (x : Fin 3) :
    isacForwardChannel threeInputNoiselessStatePMF threeInputNoiselessISACTransition x =
      PMF.pure x := by
  rw [isacForwardChannel_def]
  simp_rw [show ∀ s : Bool, isacStateOutputKernel w0 x s = PMF.pure x from fun _ ↦ by
    rw [isacStateOutputKernel_def, w0, threeInputNoiselessISACTransition, PMF.pure_map]]
  have hsum : pS0 true + pS0 false = 1 := by
    simp only [pS0, threeInputNoiselessStatePMF, bernoulliBoolPMF_apply_true,
      bernoulliBoolPMF_apply_false]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  ext y; rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, ← add_mul, hsum, one_mul]

/-- Output marginal of `threeInputNoiselessISACTransition` equals `P_X` pointwise. -/
theorem channelOutputPMF_threeInputNoiseless (P_X : PMF (Fin 3)) (y : Fin 3) :
    channelOutputPMF P_X
      (isacForwardChannel threeInputNoiselessStatePMF threeInputNoiselessISACTransition) y =
      P_X y := by
  rw [channelOutputPMF_def,
    show isacForwardChannel pS0 w0 = PMF.pure from funext isacForwardChannel_threeInputNoiseless,
    PMF.bind_pure]

/-- Pointwise information density of `threeInputNoiselessISACTransition` under `P_X`. -/
theorem isacInfoDensity_threeInputNoiseless (P_X : PMF (Fin 3)) (x y : Fin 3) :
    isacInfoDensity threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X x y =
      if x = y then -Real.logb 2 (P_X x).toReal else 0 := by
  rw [isacInfoDensity_def, channelInfoDensity_def, isacForwardChannel_threeInputNoiseless,
    channelOutputPMF_threeInputNoiseless]
  by_cases hxy : x = y
  · subst hxy; simp [PMF.pure_apply, one_div, Real.logb_inv]
  · simp [hxy, PMF.pure_apply, Ne.symm hxy]

private lemma sum_w0_diag (P_X : PMF (Fin 3)) (f : Fin 3 → Fin 3 → ℝ) :
    (∑ x : Fin 3, ∑ y : Fin 3,
      (P_X x).toReal * (isacForwardChannel pS0 w0 x y).toReal * f x y) =
      ∑ x : Fin 3, (P_X x).toReal * f x x := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [isacForwardChannel_threeInputNoiseless]
  rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [PMF.pure_apply, h])
    (fun h ↦ absurd (Finset.mem_univ x) h)]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one]

/-- Closed-form mutual information $I(X; Y) = \sum_{x} -P_X(x) \log_2 P_X(x)$. -/
theorem isacMutualInfo_threeInputNoiseless (P_X : PMF (Fin 3)) :
    isacMutualInfo threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X =
      ∑ x : Fin 3, -(P_X x).toReal * Real.logb 2 (P_X x).toReal := by
  rw [← sum_isacInfoDensity_eq_isacMutualInfo, sum_w0_diag]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [isacInfoDensity_threeInputNoiseless, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring

/-- At input `0`, feedback reveals `S` noiselessly, so the symbol distortion cost is `0`. -/
theorem symbolDistortionCost_threeInputNoiseless_zero :
    symbolDistortionCost threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      hammingDistortion 0 = 0 := by
  rw [symbolDistortionCost_eq_sum_symbolwiseJointRisk, Fintype.sum_bool]
  have hrisk : ∀ z : Bool, symbolwiseJointRisk pS0 w0 d0 0 z
      (optimalSymbolwiseEstimator pS0 w0 d0 0 z) = 0 := fun z ↦ by
    refine le_antisymm ?_ ?_
    · refine (symbolwiseJointRisk_optimalSymbolwiseEstimator_le pS0 w0 d0 0 z z).trans_eq ?_
      rw [symbolwiseJointRisk_def, Fintype.sum_bool, d0]
      simp_rw [isacFeedbackKernel_w0]; cases z <;> simp [PMF.pure_apply]
    · rw [symbolwiseJointRisk_def]
      exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) (hammingDistortion_nonneg s _)
  rw [hrisk true, hrisk false, add_zero]

private lemma symbolDistortionCost_w0_ne_zero {x : Fin 3} (hx : x ≠ 0) :
    symbolDistortionCost pS0 w0 d0 x = 1 / 2 := by
  rw [symbolDistortionCost_eq_sum_symbolwiseJointRisk, Fintype.sum_bool]
  have htrue : symbolwiseJointRisk pS0 w0 d0 x true
      (optimalSymbolwiseEstimator pS0 w0 d0 x true) = 0 := by
    rw [symbolwiseJointRisk_def, Fintype.sum_bool]; simp [isacFeedbackKernel_w0, hx, PMF.pure_apply]
  have hfalse : symbolwiseJointRisk pS0 w0 d0 x false
      (optimalSymbolwiseEstimator pS0 w0 d0 x false) = 1 / 2 := by
    rw [symbolwiseJointRisk_def, Fintype.sum_bool]
    simp_rw [toReal_pS0, isacFeedbackKernel_w0, ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
      PMF.pure_apply]
    rw [d0]; cases optimalSymbolwiseEstimator pS0 w0 d0 x false <;> simp
  rw [htrue, hfalse, zero_add]

/-- At input `1`, the symbol distortion cost is `1 / 2`. -/
theorem symbolDistortionCost_threeInputNoiseless_one :
    symbolDistortionCost threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      hammingDistortion 1 = 1 / 2 :=
  symbolDistortionCost_w0_ne_zero (by decide)

/-- At input `2`, the symbol distortion cost is `1 / 2`. -/
theorem symbolDistortionCost_threeInputNoiseless_two :
    symbolDistortionCost threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      hammingDistortion 2 = 1 / 2 :=
  symbolDistortionCost_w0_ne_zero (by decide)

/-- Single-letter expected distortion under `P_X` is `(1 - (P_X 0).toReal) / 2`. -/
theorem expectedSymbolwiseDistortion_threeInputNoiseless (P_X : PMF (Fin 3)) :
    expectedSymbolwiseDistortion threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      hammingDistortion P_X = (1 - (P_X 0).toReal) / 2 := by
  rw [expectedSymbolwiseDistortion_eq_sum_symbolDistortionCost, Fin.sum_univ_three,
    symbolDistortionCost_threeInputNoiseless_zero, symbolDistortionCost_threeInputNoiseless_one,
    symbolDistortionCost_threeInputNoiseless_two]
  have h := P_X.sum_toReal_eq_one; rw [Fin.sum_univ_three] at h; linarith

private lemma logb_two_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
  rw [one_div, Real.logb_inv, Real.logb, div_self (Real.log_pos one_lt_two).ne']

private lemma logb_two_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
  rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, Real.logb,
    Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- Any input distribution `P_X` with distortion `≤ 1 / 4` has mutual information `≤ 3 / 2`. -/
theorem isacMutualInfo_threeInputNoiseless_le {P_X : PMF (Fin 3)}
    (hD : expectedSymbolwiseDistortion threeInputNoiselessStatePMF
      threeInputNoiselessISACTransition hammingDistortion P_X ≤ 1 / 4) :
    isacMutualInfo threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X ≤ 3 / 2 := by
  rw [expectedSymbolwiseDistortion_threeInputNoiseless] at hD
  have hp0 : 1 / 2 ≤ (P_X 0).toReal := by linarith
  rw [isacMutualInfo_threeInputNoiseless]
  let Q : Fin 3 → ℝ := fun x ↦ if x = 0 then 1 / 2 else 1 / 4
  have hQ_pos : ∀ x : Fin 3, 0 < Q x := fun x ↦ by fin_cases x <;> dsimp [Q] <;> norm_num
  have hQ_sum : ∑ x : Fin 3, Q x = 1 := by rw [Fin.sum_univ_three]; dsimp [Q]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ x : Fin 3, -(P_X x).toReal * Real.logb 2 (P_X x).toReal ≤
      -(P_X x).toReal * Real.logb 2 (Q x) + (Q x - (P_X x).toReal) / Real.log 2 := fun x ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P_X x)) with hx0 | hxpos
    · rw [← hx0]; simp only [neg_zero, zero_mul, sub_zero, zero_add]
      exact div_nonneg (hQ_pos x).le hlog2.le
    · have hlog_le := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hQ_pos x) hxpos)) hxpos.le
      rw [show (P_X x).toReal * (Q x / (P_X x).toReal - 1) = Q x - (P_X x).toReal by
          field_simp [hxpos.ne'], Real.log_div (hQ_pos x).ne' hxpos.ne'] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog2.le
      have heq1 : -(P_X x).toReal * (Real.log (P_X x).toReal / Real.log 2) =
          -(P_X x).toReal * (Real.log (Q x) / Real.log 2) +
          (P_X x).toReal * (Real.log (Q x) - Real.log (P_X x).toReal) / Real.log 2 := by ring
      have heq2 : Q x / Real.log 2 - (P_X x).toReal / Real.log 2 =
          (Q x - (P_X x).toReal) / Real.log 2 := by ring
      simp only [Real.logb]; linarith
  have hsum_le : (∑ x : Fin 3, -(P_X x).toReal * Real.logb 2 (P_X x).toReal) ≤
      ∑ x : Fin 3, -(P_X x).toReal * Real.logb 2 (Q x) :=
    (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq <| by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, hQ_sum,
        P_X.sum_toReal_eq_one, sub_self, zero_div, add_zero]
  have hQ_eval : (∑ x : Fin 3, -(P_X x).toReal * Real.logb 2 (Q x)) = 2 - (P_X 0).toReal := by
    rw [Fin.sum_univ_three]; dsimp only [Q]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      logb_two_half, logb_two_quarter]
    have h := P_X.sum_toReal_eq_one; rw [Fin.sum_univ_three] at h; linarith
  linarith

/-- Capacity-achieving input PMF `(1/2, 1/4, 1/4)` under single-letter distortion `D = 1 / 4`. -/
def threeInputNoiselessOptPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun x : Fin 3 ↦
    if x = 0 then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (1 / 4)) <| by
    rw [Fin.sum_univ_three]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma toReal_optPMF (x : Fin 3) :
    (threeInputNoiselessOptPMF x).toReal = if x = 0 then 1 / 2 else 1 / 4 := by
  rw [threeInputNoiselessOptPMF, PMF.ofFintype_apply]; split_ifs <;> norm_num

/-- Non-vacuity witness for `threeInputNoiselessISACTransition`: `hammingDistortion ≥ 0` and
`threeInputNoiselessOptPMF` attains distortion `1 / 4`, mutual info `3 / 2`, and `V > 0`. -/
theorem exists_feasible_inputPMF_threeInputNoiseless :
    (∀ s s_hat : Bool, 0 ≤ hammingDistortion s s_hat) ∧
      ∃ P_X : PMF (Fin 3),
        expectedSymbolwiseDistortion threeInputNoiselessStatePMF
          threeInputNoiselessISACTransition hammingDistortion P_X = 1 / 4 ∧
        isacMutualInfo threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X = 3 / 2 ∧
        0 < isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X := by
  have hI : isacMutualInfo pS0 w0 threeInputNoiselessOptPMF = 3 / 2 := by
    rw [isacMutualInfo_threeInputNoiseless, Fin.sum_univ_three]; simp_rw [toReal_optPMF]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, logb_two_half, logb_two_quarter]; norm_num
  refine ⟨hammingDistortion_nonneg, threeInputNoiselessOptPMF,
    by rw [expectedSymbolwiseDistortion_threeInputNoiseless, toReal_optPMF]; norm_num, hI, ?_⟩
  rw [isacInfoVariance_eq_sum_sq_sub_sq, hI, sum_w0_diag]
  simp only [isacForwardChannel_threeInputNoiseless, channelOutputPMF_threeInputNoiseless,
    PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_div, Real.logb_inv, Fin.sum_univ_three,
    toReal_optPMF, Fin.isValue, Fin.reduceEq]
  rw [show Real.logb 2 (4 : ℝ) = 2 from by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb, Real.log_pow]
    push_cast; rw [mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']]
  norm_num

end ThreeInputNoiseless

/-! ### $\epsilon$-fraction message-dropping block code -/

section MessageDroppingCode

/-- Set of all nonzero ternary sequences in `Fin n → Fin 3`. -/
def nonZeroFin3Seqs (n : ℕ) : Finset (Fin n → Fin 3) := Finset.univ.erase 0

/-- Cardinality of `nonZeroFin3Seqs n` is `3 ^ n - 1`. -/
theorem card_nonZeroFin3Seqs (n : ℕ) : (nonZeroFin3Seqs n).card = 3 ^ n - 1 := by
  rw [nonZeroFin3Seqs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Message count $\mathsf{M}_n = \frac{3^n - 1}{2} + (3^n - 1)$ of the $\epsilon$-fraction
message-dropping code at blocklength `n`. -/
def messageDroppingCard (n : ℕ) : ℕ := (3 ^ n - 1) / 2 + (3 ^ n - 1)

private lemma three_pow_mod_two (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with | zero => norm_num | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Since $3^n$ is odd, $2 \cdot \lfloor (3^n - 1) / 2 \rfloor = 3^n - 1$. -/
theorem two_mul_half_three_pow_sub_one (n : ℕ) : 2 * ((3 ^ n - 1) / 2) = 3 ^ n - 1 := by
  have := three_pow_mod_two n; have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num); omega

/-- For `2 ≤ n`, `1 ≤ messageDroppingCard n`. -/
theorem messageDroppingCard_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ messageDroppingCard n := by
  have : 9 ≤ 3 ^ n := (by norm_num : 9 = 3 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) hn
  dsimp [messageDroppingCard]; omega

/-- For `2 ≤ n`, `messageDroppingCard n` strictly exceeds `3 ^ n`. -/
theorem three_pow_lt_messageDroppingCard {n : ℕ} (hn : 2 ≤ n) :
    3 ^ n < messageDroppingCard n := by
  have : 9 ≤ 3 ^ n := (by norm_num : 9 = 3 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) hn
  have := two_mul_half_three_pow_sub_one n; dsimp [messageDroppingCard]; omega

private def nonZeroFin3SeqEquiv (n : ℕ) : Fin (3 ^ n - 1) ≃ nonZeroFin3Seqs n :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_nonZeroFin3Seqs])).symm

/-- Explicit $(n, \mathsf{M}_n)$ non-adaptive ISAC block code (`2 ≤ n`) mapping `(3^n - 1) / 2`
messages to `0` and `3^n - 1` messages bijectively onto `nonZeroFin3Seqs n`. -/
def messageDroppingBlockCode {n : ℕ} (hn : 2 ≤ n) :
    ISACBlockCode (Fin 3) (Fin 3) Bool Bool n (messageDroppingCard n) where
  encoder m :=
    if hm : m.val < (3 ^ n - 1) / 2 then 0
    else (nonZeroFin3SeqEquiv n ⟨m.val - (3 ^ n - 1) / 2, by
      have hm_lt := m.isLt; dsimp [messageDroppingCard] at hm_lt; omega⟩).val
  decoder y :=
    if hy : y ∈ nonZeroFin3Seqs n then
      let j := (nonZeroFin3SeqEquiv n).symm ⟨y, hy⟩
      ⟨(3 ^ n - 1) / 2 + j.val, by have hj := j.isLt; dsimp [messageDroppingCard]; omega⟩
    else ⟨0, messageDroppingCard_pos hn⟩
  estimator := symbolwiseBlockEstimator pS0 w0 d0

private lemma dmcExtend_w0 {n : ℕ} (x : Fin n → Fin 3) :
    dmcExtend n (isacForwardChannel pS0 w0) x = PMF.pure x := by
  ext y; rw [dmcExtend_apply, PMF.pi_apply]
  simp_rw [isacForwardChannel_threeInputNoiseless, PMF.pure_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]; simp only [hyx, ↓reduceIte]

private lemma messageDropping_decode_encode {n : ℕ} (hn : 2 ≤ n)
    (m : Fin (messageDroppingCard n)) (hm : (3 ^ n - 1) / 2 ≤ m.val) :
    (messageDroppingBlockCode hn).decoder ((messageDroppingBlockCode hn).encoder m) = m := by
  have hnot : ¬ (m.val < (3 ^ n - 1) / 2) := by omega
  set j : Fin (3 ^ n - 1) := ⟨m.val - (3 ^ n - 1) / 2, by
    have hm_lt := m.isLt; dsimp [messageDroppingCard] at hm_lt; omega⟩
  have hy : (nonZeroFin3SeqEquiv n j).val ∈ nonZeroFin3Seqs n := (nonZeroFin3SeqEquiv n j).property
  dsimp only [messageDroppingBlockCode]; simp only [hnot, ↓reduceDIte]
  have heq : (nonZeroFin3SeqEquiv n).symm ⟨(nonZeroFin3SeqEquiv n j).val, hy⟩ = j := by simp
  ext; simp [heq, j]; omega

/-- `messageDroppingBlockCode hn` has decoding error probability at most `1 / 3`. -/
theorem isacFeedbackErrorProb_messageDroppingBlockCode_le {n : ℕ} (hn : 2 ≤ n) :
    isacFeedbackErrorProb threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      (messageDroppingBlockCode hn).toFeedbackCode ≤ 1 / 3 := by
  rw [isacFeedbackErrorProb_toFeedbackCode, avgBlockError_def,
    div_le_iff₀ (Nat.cast_pos.mpr (messageDroppingCard_pos hn))]
  have hcw : ∀ m : Fin (messageDroppingCard n),
      codeWordError (isacForwardChannel pS0 w0) (messageDroppingBlockCode hn).toChannelBlockCode m ≤
        if m.val < (3 ^ n - 1) / 2 then (1 : ℝ) else 0 := fun m ↦ by
    rw [codeWordError_def]
    change (∑ y : Fin n → Fin 3, if (messageDroppingBlockCode hn).decoder y ≠ m then
      (dmcExtend n (isacForwardChannel pS0 w0)
        ((messageDroppingBlockCode hn).encoder m) y).toReal else 0) ≤ _
    simp_rw [dmcExtend_w0, PMF.pure_apply]
    rw [Finset.sum_eq_single ((messageDroppingBlockCode hn).encoder m)
      (fun _ _ hy ↦ by simp only [hy, ↓reduceIte, ENNReal.toReal_zero, ite_self])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hm : m.val < (3 ^ n - 1) / 2
    · simp only [hm, ↓reduceIte, ENNReal.toReal_one]; split_ifs <;> norm_num
    · simp [hm, messageDropping_decode_encode hn m (by omega)]
  have hsum_le : (∑ m : Fin (messageDroppingCard n), codeWordError (isacForwardChannel pS0 w0)
      (messageDroppingBlockCode hn).toChannelBlockCode m) ≤ ((3 ^ n - 1) / 2 : ℕ) := by
    refine (Finset.sum_le_sum fun m _ ↦ hcw m).trans_eq ?_
    let f : Fin ((3 ^ n - 1) / 2) → Fin (messageDroppingCard n) :=
      fun j ↦ ⟨j.val, by dsimp [messageDroppingCard]; omega⟩
    rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin (messageDroppingCard n) ↦
        m.val < (3 ^ n - 1) / 2) = Finset.univ.image f from by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      exact ⟨fun hm ↦ ⟨⟨m.val, hm⟩, rfl⟩, fun ⟨j, hj⟩ ↦ by subst hj; exact j.isLt⟩,
      Finset.sum_const, Finset.card_image_of_injective Finset.univ (f := f)
        (fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (messageDroppingCard n) → ℕ) h)),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 := two_mul_half_three_pow_sub_one n
  have hcard_eq : messageDroppingCard n = 3 * ((3 ^ n - 1) / 2) := by
    dsimp [messageDroppingCard]; omega
  refine hsum_le.trans_eq ?_; rw [hcard_eq, Nat.cast_mul]; norm_num; ring

private lemma sum_fin_split {a b M : ℕ} (hM : M = a + b) (f : Fin M → ℝ) :
    (∑ m : Fin M, f m) =
      (∑ i : Fin a, f ⟨i.val, by omega⟩) + ∑ j : Fin b, f ⟨a + j.val, by omega⟩ := by
  subst hM; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; congr 1

private lemma sum_nonZeroFin3Seqs_coord {n : ℕ} (i : Fin n) (g : Fin 3 → ℝ) (hg0 : g 0 = 0) :
    (∑ x ∈ nonZeroFin3Seqs n, g (x i)) = (3 ^ (n - 1) : ℝ) * ∑ a : Fin 3, g a := by
  rw [nonZeroFin3Seqs, show (∑ x ∈ Finset.univ.erase (0 : Fin n → Fin 3), g (x i)) =
      ∑ x : Fin n → Fin 3, g (x i) from by
    rw [← Finset.sum_erase_add Finset.univ (fun x : Fin n → Fin 3 ↦ g (x i))
      (Finset.mem_univ 0), Pi.zero_apply, hg0, add_zero]]
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ Fin 3)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  simp_rw [show ∀ (a : Fin 3) (r : {j : Fin n // j ≠ i} → Fin 3), g (eqv (a, r) i) = g a from
      fun _ _ ↦ by simp [eqv],
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_unique, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow,
    Nat.cast_ofNat]

private lemma sum_messageDropping_encoder_coord {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (g : Fin 3 → ℝ)
    (hg0 : g 0 = 0) :
    (∑ m : Fin (messageDroppingCard n), g ((messageDroppingBlockCode hn).encoder m i)) =
      (3 ^ (n - 1) : ℝ) * ∑ a : Fin 3, g a := by
  rw [sum_fin_split (rfl : messageDroppingCard n = (3 ^ n - 1) / 2 + (3 ^ n - 1)),
    Finset.sum_eq_zero (fun j _ ↦ by
      simp only [messageDroppingBlockCode, j.isLt, ↓reduceDIte, Pi.zero_apply, hg0]),
    zero_add, show (∑ j : Fin (3 ^ n - 1), g ((messageDroppingBlockCode hn).encoder
      ⟨(3 ^ n - 1) / 2 + j.val, by dsimp [messageDroppingCard]; omega⟩ i)) =
      ∑ x ∈ nonZeroFin3Seqs n, g (x i) from by
    simp_rw [show ∀ j : Fin (3 ^ n - 1), (messageDroppingBlockCode hn).encoder
        ⟨(3 ^ n - 1) / 2 + j.val, by dsimp [messageDroppingCard]; omega⟩ =
        (nonZeroFin3SeqEquiv n j).val from fun j ↦ by
      have hnot : ¬ ((3 ^ n - 1) / 2 + j.val < (3 ^ n - 1) / 2) := by omega
      simp only [messageDroppingBlockCode, hnot, ↓reduceDIte]; congr 1; ext; simp]
    rw [← Finset.sum_coe_sort (nonZeroFin3Seqs n)]
    exact (nonZeroFin3SeqEquiv n).sum_comp (fun x : nonZeroFin3Seqs n ↦ g (x.val i)),
    sum_nonZeroFin3Seqs_coord i g hg0]

/-- `messageDroppingBlockCode hn` has expected per-block sensing distortion at most `1 / 4`. -/
theorem isacFeedbackDistortion_messageDroppingBlockCode_le {n : ℕ} (hn : 2 ≤ n) :
    isacFeedbackDistortion threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      hammingDistortion (messageDroppingBlockCode hn).toFeedbackCode ≤ 1 / 4 := by
  change isacFeedbackDistortion pS0 w0 d0
    ((messageDroppingBlockCode hn).toFeedbackCode.withSymbolwiseEstimator pS0 w0 d0) ≤ 1 / 4
  rw [isacFeedbackDistortion_toFeedbackCode_withSymbolwiseEstimator]
  have hi_eq : ∀ i : Fin n, (∑ m : Fin (messageDroppingCard n),
      symbolDistortionCost pS0 w0 d0 ((messageDroppingBlockCode hn).encoder m i)) =
      (3 ^ (n - 1) : ℝ) := fun i ↦ by
    rw [sum_messageDropping_encoder_coord hn i _ symbolDistortionCost_threeInputNoiseless_zero,
      Fin.sum_univ_three, symbolDistortionCost_threeInputNoiseless_zero,
      symbolDistortionCost_threeInputNoiseless_one, symbolDistortionCost_threeInputNoiseless_two]
    norm_num
  simp_rw [hi_eq]
  rw [← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_right_comm, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne',
    div_le_iff₀ (Nat.cast_pos.mpr (messageDroppingCard_pos hn))]
  have h3pow : 3 ≤ 3 ^ (n - 1) :=
    (by norm_num : 3 = 3 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := two_mul_half_three_pow_sub_one n
  have h3n : 3 ^ n = 3 * 3 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hcast : (4 : ℝ) * (3 ^ (n - 1) : ℝ) ≤ (messageDroppingCard n : ℝ) := by
    exact_mod_cast (by dsimp [messageDroppingCard]; omega : 4 * 3 ^ (n - 1) ≤ messageDroppingCard n)
  linarith

/-- Since $2^3 < 3^2$, we have $3 / 2 < \log_2 3$. -/
theorem three_halves_lt_logb_two_three : (3 / 2 : ℝ) < Real.logb 2 3 := by
  rw [Real.logb, lt_div_iff₀ (Real.log_pos one_lt_two)]
  have hlog := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- For `2 ≤ n`, the code rate $\frac{1}{n} \log_2 \mathsf{M}_n$ strictly exceeds $\log_2 3$. -/
theorem logb_two_three_lt_rate {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 3 < Real.logb 2 (messageDroppingCard n : ℝ) / (n : ℝ) := by
  have hlog2 := Real.log_pos one_lt_two
  have hlt : (3 : ℝ) ^ n < (messageDroppingCard n : ℝ) := by
    exact_mod_cast three_pow_lt_messageDroppingCard hn
  have hlog := Real.log_lt_log (pow_pos (by norm_num) n) hlt
  rw [Real.log_pow] at hlog
  rw [Real.logb, Real.logb, div_div, mul_comm (Real.log 2),
    div_lt_div_iff₀ hlog2 (mul_pos (Nat.cast_pos.mpr (by omega)) hlog2)]
  nlinarith

/-- For all `2 ≤ n`, `(Real.logb 2 3, 1 / 4, 1 / 3)` is achievable by a block code. -/
theorem isAchievableISACBlock_messageDropping {n : ℕ} (hn : 2 ≤ n) :
    IsAchievableISACBlock threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      hammingDistortion n (Real.logb 2 3) (1 / 4) (1 / 3) :=
  ⟨messageDroppingCard n, messageDroppingBlockCode hn, messageDroppingCard_pos hn,
    (logb_two_three_lt_rate hn).le, isacFeedbackErrorProb_messageDroppingBlockCode_le hn,
    isacFeedbackDistortion_messageDroppingBlockCode_le hn⟩

/-- For all `2 ≤ n`, `(Real.logb 2 3, 1 / 4, 1 / 3)` is achievable with causal feedback. -/
theorem isAchievableISACFeedback_messageDropping {n : ℕ} (hn : 2 ≤ n) :
    IsAchievableISACFeedback threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      hammingDistortion n (Real.logb 2 3) (1 / 4) (1 / 3) :=
  (isAchievableISACBlock_messageDropping hn).isAchievableISACFeedback

end MessageDroppingCode

/-! ### Case-2 refutation of Proposition 1 (`\label{prop1}`, `\eqref{eq:R2}`) -/

section Proposition1Counterexample

/-- For any distortion-feasible `P_X`, `secondOrderISACRate ... P_X n (1 / 3) ≤ 3 / 2`. -/
theorem secondOrderISACRate_threeInputNoiseless_le {n : ℕ} (P_X : PMF (Fin 3))
    (hD : expectedSymbolwiseDistortion threeInputNoiselessStatePMF
      threeInputNoiselessISACTransition hammingDistortion P_X ≤ 1 / 4) :
    secondOrderISACRate threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      P_X n (1 / 3) ≤ 3 / 2 := by
  have hI := isacMutualInfo_threeInputNoiseless_le hD
  have hQ_pos : 0 < gaussianQInv (1 / 3) := by
    have h := strictAntiOn_gaussianQInv (⟨by norm_num, by norm_num⟩ : (1 / 3 : ℝ) ∈ Ioo 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1) (by norm_num)
    rwa [gaussianQInv_half] at h
  have hmul_nn := mul_nonneg (Real.sqrt_nonneg (isacInfoVariance pS0 w0 P_X / (n : ℝ))) hQ_pos.le
  rw [secondOrderISACRate_def]; linarith

/-- The supremum of `secondOrderISACRate ... P_X n (1 / 3)` over feasible `P_X` is `≤ 3 / 2`. -/
theorem sSup_secondOrderISACRate_threeInputNoiseless_le {n : ℕ} :
    sSup { r : ℝ | ∃ P_X : PMF (Fin 3),
      expectedSymbolwiseDistortion threeInputNoiselessStatePMF
        threeInputNoiselessISACTransition hammingDistortion P_X ≤ 1 / 4 ∧
      r = secondOrderISACRate threeInputNoiselessStatePMF
        threeInputNoiselessISACTransition P_X n (1 / 3) } ≤ 3 / 2 :=
  Real.sSup_le (fun _ ⟨_, hD, h⟩ ↦ h ▸ secondOrderISACRate_threeInputNoiseless_le _ hD)
    (by norm_num)

private lemma nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => norm_num | succ m _ => have := Nat.one_le_pow m 2 (by norm_num); rw [pow_succ]; omega

private lemma nat_sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    have h2 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [h2, pow_succ (2 : ℕ)]; omega

private lemma logb_two_pow_div_two_pow_le {m : ℕ} (hm : 4 ≤ m) :
    Real.logb 2 ((2 ^ m : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne',
    div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (by omega)), one_mul]
  have : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_sq_le_two_pow hm
  nlinarith

private lemma exists_large_two_pow (N₀ : ℕ) (B : ℝ) :
    ∃ m : ℕ, 4 ≤ m ∧ N₀ ≤ 2 ^ m ∧ 2 ≤ 2 ^ m ∧ B < (m : ℝ) := by
  set m : ℕ := max 4 (max N₀ (Nat.ceil B + 1))
  refine ⟨m, le_max_left 4 _, (le_max_left N₀ _ |>.trans (le_max_right 4 _)).trans
    (nat_le_two_pow m), (show 2 ≤ m by omega).trans (nat_le_two_pow m), ?_⟩
  have : (Nat.ceil B : ℝ) + 1 ≤ m := by exact_mod_cast (le_max_right N₀ _).trans (le_max_right 4 _)
  linarith [Nat.le_ceil B]

private lemma not_exists_rateUpper_sub_sSup_isBigO (P : ℕ → ℝ → Prop)
    (hP : ∀ n : ℕ, 2 ≤ n → P n (Real.logb 2 3)) :
    ¬ ∃ R_max : ℕ → ℝ, (∀ᶠ n in Filter.atTop, ∀ R, P n R → R ≤ R_max n) ∧
      (fun n ↦ R_max n - sSup { r | ∃ P_X, expectedSymbolwiseDistortion pS0 w0 d0 P_X ≤ 1 / 4 ∧
        r = secondOrderISACRate pS0 w0 P_X n (1 / 3) }) =O[Filter.atTop]
        (fun n ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) := by
  rintro ⟨R_max, h_ub, h_bigO⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h_ub
  obtain ⟨C, hC⟩ := h_bigO.bound; obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hC
  have hδ : 0 < Real.logb 2 3 - 3 / 2 := sub_pos.mpr three_halves_lt_logb_two_three
  obtain ⟨m, hm4, hN_le, hn2, hm_gt⟩ :=
    exists_large_two_pow (max N₁ N₂) (max C 0 / (Real.logb 2 3 - 3 / 2))
  set n : ℕ := 2 ^ m; have hn1 : 1 ≤ n := by omega
  have hR_le := hN₁ n ((le_max_left N₁ N₂).trans hN_le) (Real.logb 2 3) (hP n hn2)
  have hsSup_le : sSup { r : ℝ | ∃ P_X : PMF (Fin 3),
      expectedSymbolwiseDistortion pS0 w0 d0 P_X ≤ 1 / 4 ∧
      r = secondOrderISACRate pS0 w0 P_X n (1 / 3) } ≤ 3 / 2 :=
    sSup_secondOrderISACRate_threeInputNoiseless_le
  have hnorm := hN₂ n ((le_max_right N₁ N₂).trans hN_le)
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) / (n : ℝ) := div_nonneg
    (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hn1)) (Nat.cast_pos.mpr hn1).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn] at hnorm
  have hC_mul := (mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_nn).trans
    (mul_le_mul_of_nonneg_left (logb_two_pow_div_two_pow_le hm4) (le_max_right C 0))
  have hgap : max C 0 * (1 / (m : ℝ)) < Real.logb 2 3 - 3 / 2 := by
    rw [mul_one_div, div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    linarith [(div_lt_iff₀ hδ).mp hm_gt]
  linarith [le_abs_self (R_max n - sSup { r : ℝ | ∃ P_X : PMF (Fin 3),
    expectedSymbolwiseDistortion pS0 w0 d0 P_X ≤ 1 / 4 ∧
    r = secondOrderISACRate pS0 w0 P_X n (1 / 3) })]

/-- Maximum achievable causal-feedback rate at `(n, D, ε)`. -/
def maxAchievableISACFeedbackRate {X S Y Z S_hat : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (n : ℕ) (D ε : ℝ) : ℝ :=
  sSup { R : ℝ | IsAchievableISACFeedback P_S W d n R D ε }

/-- Maximum achievable non-adaptive block-code rate at `(n, D, ε)`. -/
def maxAchievableISACBlockRate {X S Y Z S_hat : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (n : ℕ) (D ε : ℝ) : ℝ :=
  sSup { R : ℝ | IsAchievableISACBlock P_S W d n R D ε }

private lemma sum_ite_ne_add_diag {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (d : β → α) (p : α → β → ℝ) (hp_sum : ∀ m : α, (∑ y : β, p m y) = 1) :
    (∑ m : α, ∑ y : β, if d y ≠ m then p m y else 0) + (∑ y : β, p (d y) y) =
      (Fintype.card α : ℝ) := by
  have hdiag : (∑ y : β, p (d y) y) = ∑ m : α, ∑ y : β, if d y = m then p m y else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    symm
    refine (Finset.sum_eq_single (d y)
      (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [hdiag, ← Finset.sum_add_distrib]
  have hrow : ∀ m : α,
      (∑ y : β, ((if d y ≠ m then p m y else 0) + if d y = m then p m y else 0)) = 1 :=
    fun m ↦ by
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans (hp_sum m)
      by_cases h : d y = m <;> simp [h]
  simp_rw [← Finset.sum_add_distrib, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

private lemma one_sub_card_div_le_of_prob {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (d : β → α) (p : α → β → ℝ) (hp_nn : ∀ m y, 0 ≤ p m y)
    (hp_sum : ∀ m : α, (∑ y : β, p m y) = 1) (hM : 1 ≤ Fintype.card α) :
    1 - (Fintype.card β : ℝ) / (Fintype.card α : ℝ) ≤
      (∑ m : α, ∑ y : β, if d y ≠ m then p m y else 0) / (Fintype.card α : ℝ) := by
  have hsplit := sum_ite_ne_add_diag d p hp_sum
  have hcorr_le : (∑ y : β, p (d y) y) ≤ (Fintype.card β : ℝ) :=
    (Finset.sum_le_sum fun y _ ↦ (Finset.single_le_sum (fun y' _ ↦ hp_nn (d y) y')
      (Finset.mem_univ y)).trans_eq (hp_sum (d y))).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hM_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hM
  rw [le_div_iff₀ hM_pos, sub_mul, one_mul, div_mul_cancel₀ _ hM_pos.ne']
  linarith

/-- Finite-alphabet Fano/volume lower bound on causal feedback decoding error: for `1 ≤ n` and
`1 ≤ M`, $\epsilon^{(n)}(C) \ge 1 - |\mathcal{Y}|^n / \mathsf{M}$. -/
theorem one_sub_card_div_le_isacFeedbackErrorProb {X S Y Z S_hat : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (P_S : PMF S) (W : ISACTransition X S Y Z) (C : ISACFeedbackCode X Y Z S_hat n M) :
    1 - ((Fintype.card Y : ℝ) ^ n) / (M : ℝ) ≤ isacFeedbackErrorProb P_S W C := by
  let p (m : Fin M) (y : Fin n → Y) : ℝ := ∑ s : Fin n → S, ∑ z : Fin n → Z,
    (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
      (isacExtend n W (causalTransmitSeq C.encoder m z) s (y, z)).toReal
  have hp_nn : ∀ m y, 0 ≤ p m y := fun m y ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hp_sum : ∀ m : Fin M, (∑ y : Fin n → Y, p m y) = 1 := fun m ↦ by
    dsimp only [p]; rw [Finset.sum_comm]
    have h1 : ∀ s : Fin n → S,
        (∑ y : Fin n → Y, ∑ z : Fin n → Z,
          (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
            (isacExtend n W (causalTransmitSeq C.encoder m z) s (y, z)).toReal) =
        ∑ z : Fin n → Z, (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
          ∏ i : Fin n, (isacFeedbackKernel W
            (causalTransmitSeq C.encoder m z i) (s i) (z i)).toReal := fun s ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [← Finset.mul_sum, sum_fst_toReal_isacExtend_apply]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans
      (sum_prod_isacFeedbackMarginalPMF_causalTransmitSeq hn P_S W C.encoder m)
    simp_rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun (i : Fin n) (s_i : S) ↦ (P_S s_i).toReal *
      (isacFeedbackKernel W (causalTransmitSeq C.encoder m z i) s_i (z i)).toReal]
    simp_rw [← toReal_isacFeedbackMarginalPMF_apply]
  have herr_eq : isacFeedbackErrorProb P_S W C =
      (∑ m : Fin M, ∑ y : Fin n → Y, if C.decoder y ≠ m then p m y else 0) / (M : ℝ) := by
    rw [isacFeedbackErrorProb_def]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : C.decoder y = m
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
  have hcardY : (Fintype.card (Fin n → Y) : ℝ) = (Fintype.card Y : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hcardM : (Fintype.card (Fin M) : ℝ) = (M : ℝ) := by rw [Fintype.card_fin]
  have hbound := one_sub_card_div_le_of_prob C.decoder p hp_nn hp_sum
    (by rw [Fintype.card_fin]; exact hM)
  rw [hcardY, hcardM, ← herr_eq] at hbound
  exact hbound

/-- For `1 ≤ n` and `ε < 1`, the set of achievable rates with causal feedback is bounded above. -/
theorem bddAbove_isAchievableISACFeedback {X S Y Z S_hat : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) {n : ℕ} (hn : 1 ≤ n) (D : ℝ) {ε : ℝ} (hε : ε < 1) :
    BddAbove { R : ℝ | IsAchievableISACFeedback P_S W d n R D ε } := by
  refine ⟨Real.logb 2 ((Fintype.card Y : ℝ) ^ n / (1 - ε)) / (n : ℝ), ?_⟩
  rintro R ⟨M, C, hM, hR, herr, _⟩
  have hcon := one_sub_card_div_le_isacFeedbackErrorProb hn hM P_S W C
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_le : (M : ℝ) ≤ (Fintype.card Y : ℝ) ^ n / (1 - ε) := by
    rw [le_div_iff₀ (sub_pos.mpr hε), mul_comm]; exact (le_div_iff₀ hM_pos).mp (by linarith)
  exact hR.trans (div_le_div_of_nonneg_right
    (Real.logb_le_logb_of_le one_lt_two hM_pos hM_le) (Nat.cast_pos.mpr hn).le)

/-- For `1 ≤ n` and `ε < 1`, the set of achievable block-code rates is bounded above. -/
theorem bddAbove_isAchievableISACBlock {X S Y Z S_hat : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) {n : ℕ} (hn : 1 ≤ n) (D : ℝ) {ε : ℝ} (hε : ε < 1) :
    BddAbove { R : ℝ | IsAchievableISACBlock P_S W d n R D ε } :=
  BddAbove.mono (fun _ h ↦ h.isAchievableISACFeedback)
    (bddAbove_isAchievableISACFeedback P_S W d hn D hε)

/-- For `2 ≤ n`, `log₂ 3 ≤ maxAchievableISACBlockRate pS0 w0 d0 n (1 / 4) (1 / 3)`. -/
theorem logb_two_three_le_maxAchievableISACBlockRate {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 3 ≤ maxAchievableISACBlockRate threeInputNoiselessStatePMF
      threeInputNoiselessISACTransition hammingDistortion n (1 / 4) (1 / 3) :=
  le_csSup (bddAbove_isAchievableISACBlock pS0 w0 d0 (by omega) (1 / 4) (by norm_num))
    (isAchievableISACBlock_messageDropping hn)

/-- For `2 ≤ n`, `log₂ 3 ≤ maxAchievableISACFeedbackRate pS0 w0 d0 n (1 / 4) (1 / 3)`. -/
theorem logb_two_three_le_maxAchievableISACFeedbackRate {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 3 ≤ maxAchievableISACFeedbackRate threeInputNoiselessStatePMF
      threeInputNoiselessISACTransition hammingDistortion n (1 / 4) (1 / 3) :=
  le_csSup (bddAbove_isAchievableISACFeedback pS0 w0 d0 (by omega) (1 / 4) (by norm_num))
    (isAchievableISACFeedback_messageDropping hn)

/-- Case-2 refutation of Proposition 1 (`\label{prop1}`, `\eqref{eq:R2}`) for causal feedback. -/
theorem not_proposition1_operational_asymptotics_feedback :
    ¬ (fun n ↦ maxAchievableISACFeedbackRate threeInputNoiselessStatePMF
        threeInputNoiselessISACTransition hammingDistortion n (1 / 4) (1 / 3) -
        sSup { r : ℝ | ∃ P_X : PMF (Fin 3),
          expectedSymbolwiseDistortion threeInputNoiselessStatePMF
            threeInputNoiselessISACTransition hammingDistortion P_X ≤ 1 / 4 ∧
          r = secondOrderISACRate threeInputNoiselessStatePMF
            threeInputNoiselessISACTransition P_X n (1 / 3) }) =O[atTop]
      (fun n ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) := fun hO ↦
  not_exists_rateUpper_sub_sSup_isBigO
    (fun n R ↦ IsAchievableISACFeedback pS0 w0 d0 n R (1 / 4) (1 / 3))
    (fun _ hn ↦ isAchievableISACFeedback_messageDropping hn)
    ⟨fun n ↦ maxAchievableISACFeedbackRate pS0 w0 d0 n (1 / 4) (1 / 3),
      eventually_ge_atTop 1 |>.mono fun _ hn _ hR ↦
        le_csSup (bddAbove_isAchievableISACFeedback pS0 w0 d0 hn (1 / 4) (by norm_num)) hR, hO⟩

/-- **Case-2 refutation of Proposition 1 (`\label{prop1}`, `\eqref{eq:R2}`) for block codes**. -/
theorem not_proposition1_operational_asymptotics_block :
    ¬ (fun n ↦ maxAchievableISACBlockRate threeInputNoiselessStatePMF
        threeInputNoiselessISACTransition hammingDistortion n (1 / 4) (1 / 3) -
        sSup { r : ℝ | ∃ P_X : PMF (Fin 3),
          expectedSymbolwiseDistortion threeInputNoiselessStatePMF
            threeInputNoiselessISACTransition hammingDistortion P_X ≤ 1 / 4 ∧
          r = secondOrderISACRate threeInputNoiselessStatePMF
            threeInputNoiselessISACTransition P_X n (1 / 3) }) =O[atTop]
      (fun n ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) := fun hO ↦
  not_exists_rateUpper_sub_sSup_isBigO
    (fun n R ↦ IsAchievableISACBlock pS0 w0 d0 n R (1 / 4) (1 / 3))
    (fun _ hn ↦ isAchievableISACBlock_messageDropping hn)
    ⟨fun n ↦ maxAchievableISACBlockRate pS0 w0 d0 n (1 / 4) (1 / 3),
      eventually_ge_atTop 1 |>.mono fun _ hn _ hR ↦
        le_csSup (bddAbove_isAchievableISACBlock pS0 w0 d0 hn (1 / 4) (by norm_num)) hR, hO⟩

/-- **Uniform second-order upper bound refutation for Proposition 1**:
no $O((\log_2 n)/n)$ remainder uniformly upper-bounds all achievable causal-feedback rates at
$(\mathsf{D}, \epsilon) = (1 / 4, 1 / 3)$ above the supremum of `secondOrderISACRate`. -/
theorem not_proposition1_uniform_secondOrder_upper :
    ¬ ∃ err : ℕ → ℝ, err =O[atTop] (fun n ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) ∧
      ∀ᶠ n in atTop, ∀ R,
        IsAchievableISACFeedback threeInputNoiselessStatePMF
          threeInputNoiselessISACTransition hammingDistortion n R (1 / 4) (1 / 3) →
        R ≤ sSup { r | ∃ P_X : PMF (Fin 3),
          expectedSymbolwiseDistortion threeInputNoiselessStatePMF
            threeInputNoiselessISACTransition hammingDistortion P_X ≤ 1 / 4 ∧
          r = secondOrderISACRate threeInputNoiselessStatePMF
            threeInputNoiselessISACTransition P_X n (1 / 3) } + err n := by
  rintro ⟨err, herr_O, herr_ub⟩
  refine not_exists_rateUpper_sub_sSup_isBigO
    (fun n R ↦ IsAchievableISACFeedback pS0 w0 d0 n R (1 / 4) (1 / 3))
    (fun _ hn ↦ isAchievableISACFeedback_messageDropping hn)
    ⟨fun n ↦ sSup { r | ∃ P_X : PMF (Fin 3), expectedSymbolwiseDistortion pS0 w0 d0 P_X ≤ 1 / 4 ∧
      r = secondOrderISACRate pS0 w0 P_X n (1 / 3) } + err n, herr_ub, ?_⟩
  simpa only [add_sub_cancel_left] using herr_O

end Proposition1Counterexample

/-! ### Theorem 1 integer-$\mathsf{M}$ quantization counterexamples -/

section Theorem1Quantization

/-- At $n = 1$, no integer $\mathsf{M} \ge 1$ achieves $\frac{1}{1}\log_2 \mathsf{M} \in
[2/5, 1)$, witnessing the integer quantization gap in Theorem 1. -/
theorem not_exists_nat_rate_eq_two_fifths :
    ¬ ∃ M : ℕ, 1 ≤ M ∧ (2 / 5 : ℝ) ≤ Real.logb 2 (M : ℝ) / ((1 : ℕ) : ℝ) ∧
      Real.logb 2 (M : ℝ) / ((1 : ℕ) : ℝ) < 1 := by
  rintro ⟨M, hM1, hlow, hhigh⟩
  rw [Nat.cast_one, div_one, Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two)] at hhigh
  have hM2 : M < 2 := by
    exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr hM1) zero_lt_two).mp (by linarith)
  obtain rfl : M = 1 := by omega
  rw [Nat.cast_one, Real.logb_one, zero_div] at hlow; norm_num at hlow

/-- At $n = 2$, no integer $\mathsf{M} \ge 1$ achieves $\frac{1}{2}\log_2 \mathsf{M} \in
[3/5, 3/4]$ (since $2^{6/5} > 2$ and $2^{3/2} < 3$). -/
theorem not_exists_nat_rate_two_three_fifths_three_quarters :
    ¬ ∃ M : ℕ, 1 ≤ M ∧ (3 / 5 : ℝ) ≤ Real.logb 2 (M : ℝ) / ((2 : ℕ) : ℝ) ∧
      Real.logb 2 (M : ℝ) / ((2 : ℕ) : ℝ) ≤ 3 / 4 := by
  rintro ⟨M, hM1, hlow, hhigh⟩
  have hden := mul_pos (Real.log_pos one_lt_two) (by norm_num : (0 : ℝ) < 2)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  rw [Nat.cast_ofNat, Real.logb, div_div, le_div_iff₀ hden] at hlow
  rw [Nat.cast_ofNat, Real.logb, div_div, div_le_iff₀ hden] at hhigh
  have h6_real : ((64 : ℕ) : ℝ) ≤ ((M ^ 5 : ℕ) : ℝ) :=
    (Real.log_le_log_iff (by norm_num) (by positivity)).mp <| by
      rw [Nat.cast_ofNat, show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num,
        Nat.cast_pow, Real.log_pow, Real.log_pow]; push_cast; linarith
  have h6 : 64 ≤ M ^ 5 := by exact_mod_cast h6_real
  have h2_real : ((M ^ 2 : ℕ) : ℝ) ≤ ((8 : ℕ) : ℝ) :=
    (Real.log_le_log_iff (by positivity) (by norm_num)).mp <| by
      rw [Nat.cast_ofNat, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        Nat.cast_pow, Real.log_pow, Real.log_pow]; push_cast; linarith
  have h2 : M ^ 2 ≤ 8 := by exact_mod_cast h2_real
  have hM3 : 3 ≤ M := by
    by_contra hlt; have := Nat.pow_le_pow_left (show M ≤ 2 by omega) 5; omega
  have := Nat.pow_le_pow_left hM3 2; omega

end Theorem1Quantization

/-! ### Case-2 refutation of Theorem 2 (`\label{th2}`, `\eqref{eq:Rl}`) -/

section Theorem2Counterexample

private lemma isacInfoVariance_threeInputNoiseless (P_X : PMF (Fin 3)) :
    isacInfoVariance pS0 w0 P_X =
      ∑ x : Fin 3, (P_X x).toReal *
        (-Real.logb 2 (P_X x).toReal - isacMutualInfo pS0 w0 P_X) ^ 2 := by
  rw [isacInfoVariance_def, channelInfoVariance_def, Fintype.sum_prod_type]
  have hdiag : ∀ x y : Fin 3,
      (channelJointPMF P_X (isacForwardChannel pS0 w0) (x, y)).toReal *
        (channelInfoDensity P_X (isacForwardChannel pS0 w0) (x, y) -
          channelMutualInfo P_X (isacForwardChannel pS0 w0)) ^ 2 =
      (P_X x).toReal * (isacForwardChannel pS0 w0 x y).toReal *
        (isacInfoDensity pS0 w0 P_X x y - isacMutualInfo pS0 w0 P_X) ^ 2 := fun x y ↦ by
    rw [channelJointPMF_apply, ENNReal.toReal_mul, isacInfoDensity_def, isacMutualInfo_def]
  simp_rw [hdiag]
  rw [sum_w0_diag]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [isacInfoDensity_threeInputNoiseless, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma isacInfoThirdMoment_threeInputNoiseless (P_X : PMF (Fin 3)) :
    isacInfoThirdMoment pS0 w0 P_X =
      ∑ x : Fin 3, (P_X x).toReal *
        |-Real.logb 2 (P_X x).toReal - isacMutualInfo pS0 w0 P_X| ^ 3 := by
  rw [isacInfoThirdMoment_def, sum_w0_diag]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [isacInfoDensity_threeInputNoiseless, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma isacMutualInfo_optPMF :
    isacMutualInfo pS0 w0 threeInputNoiselessOptPMF = 3 / 2 := by
  rw [isacMutualInfo_threeInputNoiseless, Fin.sum_univ_three]
  simp_rw [toReal_optPMF]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, logb_two_half, logb_two_quarter]
  norm_num

private lemma isacInfoVariance_optPMF :
    isacInfoVariance pS0 w0 threeInputNoiselessOptPMF = 1 / 4 := by
  rw [isacInfoVariance_threeInputNoiseless, isacMutualInfo_optPMF, Fin.sum_univ_three]
  simp_rw [toReal_optPMF]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, logb_two_half, logb_two_quarter]
  norm_num

private lemma isacInfoThirdMoment_optPMF :
    isacInfoThirdMoment pS0 w0 threeInputNoiselessOptPMF = 1 / 8 := by
  rw [isacInfoThirdMoment_threeInputNoiseless, isacMutualInfo_optPMF, Fin.sum_univ_three]
  simp_rw [toReal_optPMF]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, logb_two_half, logb_two_quarter]
  norm_num

private lemma expectedSymbolwiseDistortion_optPMF :
    expectedSymbolwiseDistortion pS0 w0 d0 threeInputNoiselessOptPMF = 1 / 4 := by
  rw [expectedSymbolwiseDistortion_threeInputNoiseless, toReal_optPMF]
  norm_num

private lemma toReal_messageDropping_empirical_ne_zero {n : ℕ} (hn : 2 ≤ n) {a : Fin 3}
    (ha : a ≠ 0) :
    (isacBlockEmpiricalInputPMF (by omega : 1 ≤ n) (messageDroppingCard_pos hn)
      (messageDroppingBlockCode hn) a).toReal =
      (3 ^ (n - 1) : ℝ) / (messageDroppingCard n : ℝ) := by
  let wa : ISACTransition (Fin 3) Bool (Fin 3) Bool :=
    fun x s ↦ PMF.pure (x, if x = a then false else s)
  have hker : ∀ x s, isacFeedbackKernel wa x s = PMF.pure (if x = a then false else s) :=
    fun x s ↦ by rw [isacFeedbackKernel_def]; dsimp only [wa]; rw [PMF.pure_map]
  have hcost_eq : symbolDistortionCost pS0 wa d0 a = 1 / 2 := by
    rw [symbolDistortionCost_eq_sum_symbolwiseJointRisk, Fintype.sum_bool]
    have htrue : symbolwiseJointRisk pS0 wa d0 a true
        (optimalSymbolwiseEstimator pS0 wa d0 a true) = 0 := by
      rw [symbolwiseJointRisk_def, Fintype.sum_bool]; simp [hker, PMF.pure_apply]
    have hfalse : symbolwiseJointRisk pS0 wa d0 a false
        (optimalSymbolwiseEstimator pS0 wa d0 a false) = 1 / 2 := by
      rw [symbolwiseJointRisk_def, Fintype.sum_bool]
      simp only [toReal_pS0, hker, ↓reduceIte, PMF.pure_apply]
      rw [d0]; cases optimalSymbolwiseEstimator pS0 wa d0 a false <;> simp
    rw [htrue, hfalse, zero_add]
  have hcost_ne : ∀ {x : Fin 3}, x ≠ a → symbolDistortionCost pS0 wa d0 x = 0 := fun {x} hx ↦ by
    rw [symbolDistortionCost_eq_sum_symbolwiseJointRisk, Fintype.sum_bool]
    have hrisk : ∀ z : Bool, symbolwiseJointRisk pS0 wa d0 x z
        (optimalSymbolwiseEstimator pS0 wa d0 x z) = 0 := fun z ↦ by
      refine le_antisymm ?_ ?_
      · refine (symbolwiseJointRisk_optimalSymbolwiseEstimator_le pS0 wa d0 x z z).trans_eq ?_
        rw [symbolwiseJointRisk_def, Fintype.sum_bool, d0]
        simp_rw [hker, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
        cases z <;> simp [PMF.pure_apply]
      · rw [symbolwiseJointRisk_def]
        exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg) (hammingDistortion_nonneg s _)
    rw [hrisk true, hrisk false, add_zero]
  let C := messageDroppingBlockCode hn
  let P_X := isacBlockEmpiricalInputPMF (by omega : 1 ≤ n) (messageDroppingCard_pos hn) C
  have hL : expectedSymbolwiseDistortion pS0 wa d0 P_X = (P_X a).toReal * (1 / 2) := by
    rw [expectedSymbolwiseDistortion_eq_sum_symbolDistortionCost,
      Finset.sum_eq_single a (fun x _ hx ↦ by rw [hcost_ne hx, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), hcost_eq]
  have hR : expectedSymbolwiseDistortion pS0 wa d0 P_X =
      ((3 ^ (n - 1) : ℝ) / (messageDroppingCard n : ℝ)) * (1 / 2) := by
    rw [expectedSymbolwiseDistortion_isacBlockEmpiricalInputPMF_eq,
      isacFeedbackDistortion_toFeedbackCode_withSymbolwiseEstimator]
    have hcoord : ∀ i : Fin n,
        (∑ m : Fin (messageDroppingCard n), symbolDistortionCost pS0 wa d0 (C.encoder m i)) =
        (3 ^ (n - 1) : ℝ) * (1 / 2) := fun i ↦ by
      rw [sum_messageDropping_encoder_coord hn i _ (hcost_ne ha.symm),
        Finset.sum_eq_single a (fun x _ hx ↦ hcost_ne hx) (fun h ↦ absurd (Finset.mem_univ _) h),
        hcost_eq]
    simp_rw [hcoord, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hEq := hL.symm.trans hR
  linarith

private lemma messageDropping_empirical_bounds {n : ℕ} (hn : 2 ≤ n) :
    let P_X := isacBlockEmpiricalInputPMF (by omega : 1 ≤ n) (messageDroppingCard_pos hn)
      (messageDroppingBlockCode hn)
    (2 / 9 : ℝ) ≤ (P_X 1).toReal ∧ (P_X 1).toReal ≤ 1 / 4 ∧
    (2 / 9 : ℝ) ≤ (P_X 2).toReal ∧ (P_X 2).toReal ≤ 1 / 4 ∧
    (1 / 2 : ℝ) ≤ (P_X 0).toReal ∧ (P_X 0).toReal ≤ 5 / 9 := by
  intro P_X
  have h1 : (P_X 1).toReal = (3 ^ (n - 1) : ℝ) / (messageDroppingCard n : ℝ) :=
    toReal_messageDropping_empirical_ne_zero hn (by decide)
  have h2 : (P_X 2).toReal = (3 ^ (n - 1) : ℝ) / (messageDroppingCard n : ℝ) :=
    toReal_messageDropping_empirical_ne_zero hn (by decide)
  have hcard_pos : (0 : ℝ) < messageDroppingCard n :=
    Nat.cast_pos.mpr (messageDroppingCard_pos hn)
  have htwo := two_mul_half_three_pow_sub_one n
  have h3pow : 3 ≤ 3 ^ (n - 1) :=
    (by norm_num : 3 = 3 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3n : 3 ^ n = 3 * 3 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hle_nat : 4 * 3 ^ (n - 1) ≤ messageDroppingCard n := by
    dsimp [messageDroppingCard]; omega
  have hge_nat : 2 * messageDroppingCard n ≤ 9 * 3 ^ (n - 1) := by
    dsimp [messageDroppingCard]; omega
  have hle_real : (4 : ℝ) * (3 ^ (n - 1) : ℝ) ≤ (messageDroppingCard n : ℝ) := by
    exact_mod_cast hle_nat
  have hge_real : (2 : ℝ) * (messageDroppingCard n : ℝ) ≤ 9 * (3 ^ (n - 1) : ℝ) := by
    exact_mod_cast hge_nat
  have hlow : (2 / 9 : ℝ) ≤ (3 ^ (n - 1) : ℝ) / (messageDroppingCard n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hcard_pos]; linarith
  have hhigh : (3 ^ (n - 1) : ℝ) / (messageDroppingCard n : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hcard_pos (by norm_num)]; linarith
  have hsum := P_X.sum_toReal_eq_one
  rw [Fin.sum_univ_three] at hsum
  refine ⟨h1 ▸ hlow, h1 ▸ hhigh, h2 ▸ hlow, h2 ▸ hhigh, ?_, ?_⟩ <;> linarith

private lemma logb_two_one_eighth : Real.logb 2 (1 / 8 : ℝ) = -3 := by
  rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by norm_num, Real.logb,
    Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

private lemma isacInfoVariance_and_thirdMoment_bounds_of_pmf {P_X : PMF (Fin 3)}
    (h0_lo : (1 / 2 : ℝ) ≤ (P_X 0).toReal) (h0_hi : (P_X 0).toReal ≤ 5 / 9)
    (h1_lo : (2 / 9 : ℝ) ≤ (P_X 1).toReal) (h1_hi : (P_X 1).toReal ≤ 1 / 4)
    (h2_lo : (2 / 9 : ℝ) ≤ (P_X 2).toReal) (h2_hi : (P_X 2).toReal ≤ 1 / 4) :
    (1 / 32 : ℝ) ≤ isacInfoVariance pS0 w0 P_X ∧ isacInfoThirdMoment pS0 w0 P_X ≤ 27 := by
  let i : Fin 3 → ℝ := fun x ↦ -Real.logb 2 (P_X x).toReal
  have hi0_lo : 0 ≤ i 0 := by
    dsimp only [i]
    have hlog := Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith : (P_X 0).toReal ≤ 1)
    rw [Real.logb_one] at hlog; linarith
  have hi0_hi : i 0 ≤ 1 := by
    dsimp only [i]
    have hlog := Real.logb_le_logb_of_le one_lt_two (by norm_num : (0 : ℝ) < 1 / 2) h0_lo
    rw [logb_two_half] at hlog; linarith
  have hi1_lo : 2 ≤ i 1 := by
    dsimp only [i]
    have hlog := Real.logb_le_logb_of_le one_lt_two (by linarith : (0 : ℝ) < (P_X 1).toReal) h1_hi
    rw [logb_two_quarter] at hlog; linarith
  have hi1_hi : i 1 ≤ 3 := by
    dsimp only [i]
    have hlog := Real.logb_le_logb_of_le one_lt_two (by norm_num : (0 : ℝ) < 1 / 8)
      (by linarith : (1 / 8 : ℝ) ≤ (P_X 1).toReal)
    rw [logb_two_one_eighth] at hlog; linarith
  have hi2_lo : 2 ≤ i 2 := by
    dsimp only [i]
    have hlog := Real.logb_le_logb_of_le one_lt_two (by linarith : (0 : ℝ) < (P_X 2).toReal) h2_hi
    rw [logb_two_quarter] at hlog; linarith
  have hi2_hi : i 2 ≤ 3 := by
    dsimp only [i]
    have hlog := Real.logb_le_logb_of_le one_lt_two (by norm_num : (0 : ℝ) < 1 / 8)
      (by linarith : (1 / 8 : ℝ) ≤ (P_X 2).toReal)
    rw [logb_two_one_eighth] at hlog; linarith
  have hsum := P_X.sum_toReal_eq_one
  rw [Fin.sum_univ_three] at hsum
  have hI_eq : isacMutualInfo pS0 w0 P_X =
      (P_X 0).toReal * i 0 + (P_X 1).toReal * i 1 + (P_X 2).toReal * i 2 := by
    rw [isacMutualInfo_threeInputNoiseless, Fin.sum_univ_three]; dsimp only [i]; ring
  have hI_lo : 0 ≤ isacMutualInfo pS0 w0 P_X := by
    rw [hI_eq]
    have ha : 0 ≤ (P_X 0).toReal * i 0 := mul_nonneg (by linarith) hi0_lo
    have hb : 0 ≤ (P_X 1).toReal * i 1 := mul_nonneg (by linarith) (by linarith)
    have hc : 0 ≤ (P_X 2).toReal * i 2 := mul_nonneg (by linarith) (by linarith)
    linarith
  have hI_hi : isacMutualInfo pS0 w0 P_X ≤ 3 := by
    rw [hI_eq]
    have ha : (P_X 0).toReal * i 0 ≤ (P_X 0).toReal * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hb : (P_X 1).toReal * i 1 ≤ (P_X 1).toReal * 3 :=
      mul_le_mul_of_nonneg_left hi1_hi (by linarith)
    have hc : (P_X 2).toReal * i 2 ≤ (P_X 2).toReal * 3 :=
      mul_le_mul_of_nonneg_left hi2_hi (by linarith)
    linarith
  have hV_eq : isacInfoVariance pS0 w0 P_X =
      (P_X 0).toReal * (i 0 - isacMutualInfo pS0 w0 P_X) ^ 2 +
      (P_X 1).toReal * (i 1 - isacMutualInfo pS0 w0 P_X) ^ 2 +
      (P_X 2).toReal * (i 2 - isacMutualInfo pS0 w0 P_X) ^ 2 := by
    rw [isacInfoVariance_threeInputNoiseless, Fin.sum_univ_three]
  have hV_lo : (1 / 32 : ℝ) ≤ isacInfoVariance pS0 w0 P_X := by
    rw [hV_eq]
    have ht0 : 0 ≤ (P_X 0).toReal * (i 0 - isacMutualInfo pS0 w0 P_X) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have ht1 : 0 ≤ (P_X 1).toReal * (i 1 - isacMutualInfo pS0 w0 P_X) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have ht2 : 0 ≤ (P_X 2).toReal * (i 2 - isacMutualInfo pS0 w0 P_X) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    by_cases hI : isacMutualInfo pS0 w0 P_X ≤ 3 / 2
    · have hdiff : (1 / 2 : ℝ) ≤ i 1 - isacMutualInfo pS0 w0 P_X := by linarith
      have hsq : (1 / 4 : ℝ) ≤ (i 1 - isacMutualInfo pS0 w0 P_X) ^ 2 := by nlinarith
      have hprod : (2 / 9 : ℝ) * (1 / 4) ≤
          (P_X 1).toReal * (i 1 - isacMutualInfo pS0 w0 P_X) ^ 2 :=
        mul_le_mul h1_lo hsq (by norm_num) (by linarith)
      linarith
    · have hdiff : (1 / 2 : ℝ) ≤ isacMutualInfo pS0 w0 P_X - i 0 := by linarith
      have hsq : (1 / 4 : ℝ) ≤ (i 0 - isacMutualInfo pS0 w0 P_X) ^ 2 := by nlinarith
      have hprod : (1 / 2 : ℝ) * (1 / 4) ≤
          (P_X 0).toReal * (i 0 - isacMutualInfo pS0 w0 P_X) ^ 2 :=
        mul_le_mul h0_lo hsq (by norm_num) (by linarith)
      linarith
  have hT_eq : isacInfoThirdMoment pS0 w0 P_X =
      (P_X 0).toReal * |i 0 - isacMutualInfo pS0 w0 P_X| ^ 3 +
      (P_X 1).toReal * |i 1 - isacMutualInfo pS0 w0 P_X| ^ 3 +
      (P_X 2).toReal * |i 2 - isacMutualInfo pS0 w0 P_X| ^ 3 := by
    rw [isacInfoThirdMoment_threeInputNoiseless, Fin.sum_univ_three]
  have hcube : ∀ x : Fin 3, 0 ≤ i x → i x ≤ 3 →
      |i x - isacMutualInfo pS0 w0 P_X| ^ 3 ≤ 27 := fun x hlo hhi ↦ by
    have habs : |i x - isacMutualInfo pS0 w0 P_X| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |i x - isacMutualInfo pS0 w0 P_X| ^ 3 ≤ (3 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 3
      _ = 27 := by norm_num
  have hT_hi : isacInfoThirdMoment pS0 w0 P_X ≤ 27 := by
    rw [hT_eq]
    have h0 : (P_X 0).toReal * |i 0 - isacMutualInfo pS0 w0 P_X| ^ 3 ≤ (P_X 0).toReal * 27 :=
      mul_le_mul_of_nonneg_left (hcube 0 hi0_lo (by linarith)) (by linarith)
    have h1 : (P_X 1).toReal * |i 1 - isacMutualInfo pS0 w0 P_X| ^ 3 ≤ (P_X 1).toReal * 27 :=
      mul_le_mul_of_nonneg_left (hcube 1 (by linarith) hi1_hi) (by linarith)
    have h2 : (P_X 2).toReal * |i 2 - isacMutualInfo pS0 w0 P_X| ^ 3 ≤ (P_X 2).toReal * 27 :=
      mul_le_mul_of_nonneg_left (hcube 2 (by linarith) hi2_hi) (by linarith)
    linarith
  exact ⟨hV_lo, hT_hi⟩

/-- Asymptotic vanishing $\lim_{n \to \infty} \frac{\log_2 n}{n} = 0$. -/
theorem tendsto_logb_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hzero : Tendsto (fun n : ℕ ↦ (2 / Real.log 2) * (1 / √(n : ℝ))) atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 / Real.log 2)
    rw [mul_zero] at h
    exact h.congr fun n ↦ (congrArg ((2 / Real.log 2) * ·) (one_div √(n : ℝ))).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hn))
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_sqrt : Real.log √(n : ℝ) ≤ √(n : ℝ) :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    have hlog_n : Real.log (n : ℝ) ≤ 2 * √(n : ℝ) := by
      have hsq : √(n : ℝ) ^ (2 : ℕ) = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hlog_sq := congrArg Real.log hsq
      rw [Real.log_pow] at hlog_sq
      push_cast at hlog_sq
      linarith
    rw [Real.logb, div_div, div_mul_div_comm, mul_one,
      div_le_div_iff₀ (mul_pos hlog2 hn_pos) (mul_pos hlog2 hsqrt_pos)]
    have h1 : Real.log (n : ℝ) * (Real.log 2 * √(n : ℝ)) ≤
        (2 * √(n : ℝ)) * (Real.log 2 * √(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hlog_n (mul_nonneg hlog2.le hsqrt_pos.le)
    refine h1.trans_eq ?_
    calc (2 * √(n : ℝ)) * (Real.log 2 * √(n : ℝ))
        = 2 * Real.log 2 * (√(n : ℝ) * √(n : ℝ)) := by ring
      _ = 2 * (Real.log 2 * (n : ℝ)) := by rw [Real.mul_self_sqrt hn_pos.le]; ring

private lemma gaussianQInv_nonneg_of_le_half {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hu_half : u ≤ 1 / 2) : 0 ≤ gaussianQInv u := by
  rcases eq_or_lt_of_le hu_half with rfl | hlt
  · exact gaussianQInv_half.symm.le
  · have h := strictAntiOn_gaussianQInv hu ⟨by norm_num, by norm_num⟩ hlt
    rw [gaussianQInv_half] at h
    exact h.le

private lemma converseRateBound_le_of_gaussianQInv_nonneg {n : ℕ} {P_X : PMF (Fin 3)}
    (hD : expectedSymbolwiseDistortion pS0 w0 d0 P_X ≤ 1 / 4) {δ : ℝ}
    (hQ : 0 ≤ gaussianQInv (1 / 3 + betaLower n δ (isacInfoVariance pS0 w0 P_X)
      (isacInfoThirdMoment pS0 w0 P_X))) :
    converseRateBound pS0 w0 P_X n (1 / 3) δ ≤
      3 / 2 + Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ) := by
  have hI := isacMutualInfo_threeInputNoiseless_le hD
  have hmul : 0 ≤ √(isacInfoVariance pS0 w0 P_X / (n : ℝ)) *
      gaussianQInv (1 / 3 + betaLower n δ (isacInfoVariance pS0 w0 P_X)
        (isacInfoThirdMoment pS0 w0 P_X)) :=
    mul_nonneg (Real.sqrt_nonneg _) hQ
  rw [converseRateBound_def]
  linarith

private lemma converseRateBoundBerryEsseen_le_of_gaussianQInv_nonneg {n : ℕ} {P_X : PMF (Fin 3)}
    (hD : expectedSymbolwiseDistortion pS0 w0 d0 P_X ≤ 1 / 4) {δ : ℝ}
    (hQ : 0 ≤ gaussianQInv (1 / 3 + betaLowerBerryEsseen n δ (isacInfoVariance pS0 w0 P_X)
      (isacInfoThirdMoment pS0 w0 P_X))) :
    converseRateBoundBerryEsseen pS0 w0 P_X n (1 / 3) δ ≤
      3 / 2 + Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ) := by
  have hI := isacMutualInfo_threeInputNoiseless_le hD
  have hmul : 0 ≤ √(isacInfoVariance pS0 w0 P_X / (n : ℝ)) *
      gaussianQInv (1 / 3 + betaLowerBerryEsseen n δ (isacInfoVariance pS0 w0 P_X)
        (isacInfoThirdMoment pS0 w0 P_X)) :=
    mul_nonneg (Real.sqrt_nonneg _) hQ
  rw [converseRateBoundBerryEsseen_def]
  linarith

private lemma eventually_three_halves_add_logb_lt_logb_two_three (δ : ℝ) :
    ∀ᶠ (n : ℕ) in atTop,
      (3 / 2 : ℝ) + Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ) <
        Real.logb 2 3 := by
  have hlim1 : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (2 * (n : ℝ))) atTop (nhds 0) := by
    have h := tendsto_logb_div_atTop.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at h
    exact h.congr fun n ↦ by ring
  have hlim2 : Tendsto (fun n : ℕ ↦ Real.logb 2 δ / (n : ℝ)) atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.logb 2 δ)
    rw [mul_zero] at h
    exact h.congr fun n ↦ (div_eq_mul_inv (Real.logb 2 δ) (n : ℝ)).symm
  have hlim : Tendsto (fun n : ℕ ↦
      (3 / 2 : ℝ) + Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ))
      atTop (nhds (3 / 2)) := by
    have h := (tendsto_const_nhds (x := (3 / 2 : ℝ)).add hlim1).sub hlim2
    rw [add_zero, sub_zero] at h
    exact h
  exact hlim.eventually (Iio_mem_nhds three_halves_lt_logb_two_three)

private lemma eventually_const_div_sqrt_le (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ (n : ℕ) in atTop, C / √(n : ℝ) ≤ r := by
  have hlim : Tendsto (fun n : ℕ ↦ C / √(n : ℝ)) atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
    rw [mul_zero] at h
    exact h.congr fun n ↦ (div_eq_mul_inv C √(n : ℝ)).symm
  exact hlim.eventually (Iic_mem_nhds hr)

private lemma betaLower_bounds_of_V_T {n : ℕ} (hn : 1 ≤ n) {δ V V₀ T T₀ : ℝ} (hδ : 0 < δ)
    (hV₀ : 0 < V₀) (hV : V₀ ≤ V) (hT0 : 0 ≤ T) (hT : T ≤ T₀)
    (hbound : (27 * T₀ / √(V₀ ^ 3) + δ) / √(n : ℝ) ≤ 1 / 6) :
    (1 / 3 + betaLower n δ V T ∈ Ioo (0 : ℝ) 1) ∧
    (1 / 3 + betaLowerBerryEsseen n δ V T ∈ Ioo (0 : ℝ) 1) ∧
    1 / 3 + betaLower n δ V T ≤ 1 / 2 ∧
    1 / 3 + betaLowerBerryEsseen n δ V T ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_V₀ : 0 < √(V₀ ^ 3) := Real.sqrt_pos.mpr (pow_pos hV₀ 3)
  have hV_pow : V₀ ^ 3 ≤ V ^ 3 := pow_le_pow_left₀ hV₀.le hV 3
  have hsqrt_V : √(V₀ ^ 3) ≤ √(V ^ 3) := Real.sqrt_le_sqrt hV_pow
  have hsqrt_mul : √(n : ℝ) * √(V₀ ^ 3) ≤ √((n : ℝ) * V ^ 3) := by
    rw [Real.sqrt_mul hn_pos.le]
    exact mul_le_mul_of_nonneg_left hsqrt_V hsqrt_n.le
  have hbe_pos : 0 < betaLower n δ V T := by
    rw [betaLower_def]
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg (by norm_num) hT0) (Real.sqrt_nonneg _)) (div_pos hδ hsqrt_n)
  have hle_be : betaLower n δ V T ≤ betaLowerBerryEsseen n δ V T := by
    rw [betaLower_def, betaLowerBerryEsseen_def]
    have hnum : 0.7975 * T ≤ 27 * T := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg ((n : ℝ) * V ^ 3))
    linarith
  have hbe_le : betaLowerBerryEsseen n δ V T ≤ (27 * T₀ / √(V₀ ^ 3) + δ) / √(n : ℝ) := by
    rw [betaLowerBerryEsseen_def]
    have h1 : 27 * T / √((n : ℝ) * V ^ 3) ≤ 27 * T₀ / (√(n : ℝ) * √(V₀ ^ 3)) :=
      div_le_div₀ (by linarith [hT0]) (by linarith) (mul_pos hsqrt_n hsqrt_V₀) hsqrt_mul
    have h2 : 27 * T₀ / (√(n : ℝ) * √(V₀ ^ 3)) + δ / √(n : ℝ) =
        (27 * T₀ / √(V₀ ^ 3) + δ) / √(n : ℝ) := by
      rw [add_div, div_div, mul_comm √(V₀ ^ 3) √(n : ℝ)]
    linarith
  have h_upper : betaLowerBerryEsseen n δ V T ≤ 1 / 6 := hbe_le.trans hbound
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Case-2 refutation of Theorem 2 (`\label{th2}`, `\eqref{eq:Rl}`) via the empirical input PMF
of `messageDroppingBlockCode`**: for every $\delta > 0$, all sufficiently large blocklengths $n$
satisfy the block-code error constraint $\le 1/3$, block and single-letter distortion constraints
$\le 1/4$, positive dispersion $V > 0$, Berry–Esseen tail validity
$\epsilon + \beta_l, \epsilon + \beta_{l,27} \in (0, 1)$, yet both `converseRateBound` and
`converseRateBoundBerryEsseen` strictly under-estimate the actual block-code rate
$\frac{1}{n} \log_2 \mathsf{M}_n$. -/
theorem not_theorem2_converse_messageDropping_empirical :
    ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n in atTop, ∃ (hn : 2 ≤ n),
      let C := messageDroppingBlockCode hn
      let P_X := isacBlockEmpiricalInputPMF (by omega : 1 ≤ n) (messageDroppingCard_pos hn) C
      isacFeedbackErrorProb threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        C.toFeedbackCode ≤ 1 / 3 ∧
      isacFeedbackDistortion threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        hammingDistortion C.toFeedbackCode ≤ 1 / 4 ∧
      expectedSymbolwiseDistortion threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        hammingDistortion P_X ≤ 1 / 4 ∧
      0 < isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X ∧
      (1 / 3 + betaLower n δ
        (isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X)
        (isacInfoThirdMoment threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X) ∈
          Ioo (0 : ℝ) 1) ∧
      (1 / 3 + betaLowerBerryEsseen n δ
        (isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X)
        (isacInfoThirdMoment threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X) ∈
          Ioo (0 : ℝ) 1) ∧
      converseRateBound threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X
        n (1 / 3) δ < Real.logb 2 (messageDroppingCard n : ℝ) / (n : ℝ) ∧
      converseRateBoundBerryEsseen threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X
        n (1 / 3) δ < Real.logb 2 (messageDroppingCard n : ℝ) / (n : ℝ) := by
  intro δ hδ
  let C0 : ℝ := 27 * 27 / √((1 / 32 : ℝ) ^ 3) + δ
  filter_upwards [eventually_ge_atTop 2,
    eventually_const_div_sqrt_le C0 (by norm_num : (0 : ℝ) < 1 / 6),
    eventually_three_halves_add_logb_lt_logb_two_three δ] with n hn hsqrt_le hrate_lt
  refine ⟨hn, ?_⟩
  dsimp only
  let C := messageDroppingBlockCode hn
  let P_X := isacBlockEmpiricalInputPMF (by omega : 1 ≤ n) (messageDroppingCard_pos hn) C
  have herr := isacFeedbackErrorProb_messageDroppingBlockCode_le hn
  have hdist_code := isacFeedbackDistortion_messageDroppingBlockCode_le hn
  have hdist_px : expectedSymbolwiseDistortion pS0 w0 d0 P_X ≤ 1 / 4 :=
    (expectedSymbolwiseDistortion_isacBlockEmpiricalInputPMF_le (by omega)
      (messageDroppingCard_pos hn) pS0 w0 d0 C).trans hdist_code
  obtain ⟨h1_lo, h1_hi, h2_lo, h2_hi, h0_lo, h0_hi⟩ := messageDropping_empirical_bounds hn
  obtain ⟨hV_lo, hT_hi⟩ :=
    isacInfoVariance_and_thirdMoment_bounds_of_pmf h0_lo h0_hi h1_lo h1_hi h2_lo h2_hi
  have hV_pos : 0 < isacInfoVariance pS0 w0 P_X := by linarith
  have hT_nn : 0 ≤ isacInfoThirdMoment pS0 w0 P_X := isacInfoThirdMoment_nonneg pS0 w0 P_X
  obtain ⟨hmem1, hmem2, hhalf1, hhalf2⟩ := betaLower_bounds_of_V_T (by omega) hδ
    (by norm_num : (0 : ℝ) < 1 / 32) hV_lo hT_nn hT_hi hsqrt_le
  have hQ1 : 0 ≤ gaussianQInv (1 / 3 + betaLower n δ (isacInfoVariance pS0 w0 P_X)
      (isacInfoThirdMoment pS0 w0 P_X)) := gaussianQInv_nonneg_of_le_half hmem1 hhalf1
  have hQ2 : 0 ≤ gaussianQInv (1 / 3 + betaLowerBerryEsseen n δ (isacInfoVariance pS0 w0 P_X)
      (isacInfoThirdMoment pS0 w0 P_X)) := gaussianQInv_nonneg_of_le_half hmem2 hhalf2
  have hcb1 := (converseRateBound_le_of_gaussianQInv_nonneg hdist_px hQ1).trans_lt
    (hrate_lt.trans (logb_two_three_lt_rate hn))
  have hcb2 := (converseRateBoundBerryEsseen_le_of_gaussianQInv_nonneg hdist_px hQ2).trans_lt
    (hrate_lt.trans (logb_two_three_lt_rate hn))
  exact ⟨herr, hdist_code, hdist_px, hV_pos, hmem1, hmem2, hcb1, hcb2⟩

/-- **Case-2 refutation of Theorem 2 at the optimal input PMF
`threeInputNoiselessOptPMF`**: for every $\delta > 0$ and all sufficiently large $n$, rate
$\log_2 3$ is achievable at $(D, \epsilon) = (1/4, 1/3)$ while both `converseRateBound` and
`converseRateBoundBerryEsseen` evaluated at the capacity-achieving input PMF $(1/2, 1/4, 1/4)$
remain strictly below $\log_2 3$. -/
theorem not_theorem2_converse_optPMF :
    ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n in atTop,
      IsAchievableISACBlock threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        hammingDistortion n (Real.logb 2 3) (1 / 4) (1 / 3) ∧
      IsAchievableISACFeedback threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        hammingDistortion n (Real.logb 2 3) (1 / 4) (1 / 3) ∧
      (1 / 3 + betaLower n δ
        (isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition
          threeInputNoiselessOptPMF)
        (isacInfoThirdMoment threeInputNoiselessStatePMF threeInputNoiselessISACTransition
          threeInputNoiselessOptPMF) ∈ Ioo (0 : ℝ) 1) ∧
      (1 / 3 + betaLowerBerryEsseen n δ
        (isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition
          threeInputNoiselessOptPMF)
        (isacInfoThirdMoment threeInputNoiselessStatePMF threeInputNoiselessISACTransition
          threeInputNoiselessOptPMF) ∈ Ioo (0 : ℝ) 1) ∧
      converseRateBound threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        threeInputNoiselessOptPMF n (1 / 3) δ < Real.logb 2 3 ∧
      converseRateBoundBerryEsseen threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        threeInputNoiselessOptPMF n (1 / 3) δ < Real.logb 2 3 := by
  intro δ hδ
  let C0 : ℝ := 27 * (1 / 8) / √((1 / 4 : ℝ) ^ 3) + δ
  filter_upwards [eventually_ge_atTop 2,
    eventually_const_div_sqrt_le C0 (by norm_num : (0 : ℝ) < 1 / 6),
    eventually_three_halves_add_logb_lt_logb_two_three δ] with n hn hsqrt_le hrate_lt
  have hV_eq := isacInfoVariance_optPMF
  have hT_eq := isacInfoThirdMoment_optPMF
  have hdist_eq : expectedSymbolwiseDistortion pS0 w0 d0 threeInputNoiselessOptPMF ≤ 1 / 4 :=
    expectedSymbolwiseDistortion_optPMF.le
  obtain ⟨hmem1, hmem2, hhalf1, hhalf2⟩ := betaLower_bounds_of_V_T (by omega) hδ
    (by norm_num : (0 : ℝ) < 1 / 4) hV_eq.ge (by rw [hT_eq]; norm_num) hT_eq.le hsqrt_le
  have hQ1 := gaussianQInv_nonneg_of_le_half hmem1 hhalf1
  have hQ2 := gaussianQInv_nonneg_of_le_half hmem2 hhalf2
  exact ⟨isAchievableISACBlock_messageDropping hn, isAchievableISACFeedback_messageDropping hn,
    hmem1, hmem2, (converseRateBound_le_of_gaussianQInv_nonneg hdist_eq hQ1).trans_lt hrate_lt,
    (converseRateBoundBerryEsseen_le_of_gaussianQInv_nonneg hdist_eq hQ2).trans_lt hrate_lt⟩

/-- **Uniform refutation of Theorem 2 over all feasible single-letter input
distributions**: for every $\delta > 0$ and all sufficiently large $n$, rate $\log_2 3$ is
achievable at $(D, \epsilon) = (1/4, 1/3)$ while **every** feasible input distribution $P_X$
satisfying $\epsilon + \beta_l \le 1 / 2$ (respectively $\epsilon + \beta_{l,27} \le 1 / 2$)
has `converseRateBound` (respectively `converseRateBoundBerryEsseen`) strictly below $\log_2 3$. -/
theorem not_theorem2_converse_forall_nondegenerate_PMF :
    ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n in atTop,
      IsAchievableISACBlock threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        hammingDistortion n (Real.logb 2 3) (1 / 4) (1 / 3) ∧
      IsAchievableISACFeedback threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        hammingDistortion n (Real.logb 2 3) (1 / 4) (1 / 3) ∧
      (∀ P_X : PMF (Fin 3),
        expectedSymbolwiseDistortion threeInputNoiselessStatePMF
          threeInputNoiselessISACTransition hammingDistortion P_X ≤ 1 / 4 →
        1 / 3 + betaLower n δ
          (isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X)
          (isacInfoThirdMoment threeInputNoiselessStatePMF
            threeInputNoiselessISACTransition P_X) ≤ 1 / 2 →
        converseRateBound threeInputNoiselessStatePMF threeInputNoiselessISACTransition
          P_X n (1 / 3) δ < Real.logb 2 3) ∧
      (∀ P_X : PMF (Fin 3),
        expectedSymbolwiseDistortion threeInputNoiselessStatePMF
          threeInputNoiselessISACTransition hammingDistortion P_X ≤ 1 / 4 →
        1 / 3 + betaLowerBerryEsseen n δ
          (isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition P_X)
          (isacInfoThirdMoment threeInputNoiselessStatePMF
            threeInputNoiselessISACTransition P_X) ≤ 1 / 2 →
        converseRateBoundBerryEsseen threeInputNoiselessStatePMF threeInputNoiselessISACTransition
          P_X n (1 / 3) δ < Real.logb 2 3) := by
  intro δ hδ
  filter_upwards [eventually_ge_atTop 2,
    eventually_three_halves_add_logb_lt_logb_two_three δ] with n hn hrate_lt
  refine ⟨isAchievableISACBlock_messageDropping hn, isAchievableISACFeedback_messageDropping hn,
    ?_, ?_⟩
  · intro P_X hD hhalf
    have hβ_nn : 0 ≤ betaLower n δ (isacInfoVariance pS0 w0 P_X)
        (isacInfoThirdMoment pS0 w0 P_X) := by
      rw [betaLower_def]
      exact add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) (isacInfoThirdMoment_nonneg pS0 w0 P_X))
          (Real.sqrt_nonneg _))
        (div_nonneg hδ.le (Real.sqrt_nonneg _))
    have hmem : 1 / 3 + betaLower n δ (isacInfoVariance pS0 w0 P_X)
        (isacInfoThirdMoment pS0 w0 P_X) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact (converseRateBound_le_of_gaussianQInv_nonneg hD
      (gaussianQInv_nonneg_of_le_half hmem hhalf)).trans_lt hrate_lt
  · intro P_X hD hhalf
    have hβ_nn : 0 ≤ betaLowerBerryEsseen n δ (isacInfoVariance pS0 w0 P_X)
        (isacInfoThirdMoment pS0 w0 P_X) := by
      rw [betaLowerBerryEsseen_def]
      exact add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) (isacInfoThirdMoment_nonneg pS0 w0 P_X))
          (Real.sqrt_nonneg _))
        (div_nonneg hδ.le (Real.sqrt_nonneg _))
    have hmem : 1 / 3 + betaLowerBerryEsseen n δ (isacInfoVariance pS0 w0 P_X)
        (isacInfoThirdMoment pS0 w0 P_X) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact (converseRateBoundBerryEsseen_le_of_gaussianQInv_nonneg hD
      (gaussianQInv_nonneg_of_le_half hmem hhalf)).trans_lt hrate_lt

/-- **Concrete finite-blocklength counterexample to Theorem 2 (`\label{th2}`, `\eqref{eq:Rl}`)
at $n = 128$, $\delta = 1$**: rate $\log_2 3$ is achievable by `messageDroppingBlockCode` at
$n = 128$, while `threeInputNoiselessOptPMF` satisfies the distortion constraint $1 / 4$, has
positive dispersion $V = 1 / 4$, obeys $1 / 3 + \beta_l \in (0, 1)$, and yet yields
`converseRateBound ... 128 (1 / 3) 1 ≤ 391 / 256 < log₂ 3`. -/
theorem not_theorem2_converse_optPMF_128 :
    IsAchievableISACBlock threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      hammingDistortion 128 (Real.logb 2 3) (1 / 4) (1 / 3) ∧
    expectedSymbolwiseDistortion threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      hammingDistortion threeInputNoiselessOptPMF = 1 / 4 ∧
    0 < isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      threeInputNoiselessOptPMF ∧
    (1 / 3 + betaLower 128 1
      (isacInfoVariance threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        threeInputNoiselessOptPMF)
      (isacInfoThirdMoment threeInputNoiselessStatePMF threeInputNoiselessISACTransition
        threeInputNoiselessOptPMF) ∈ Ioo (0 : ℝ) 1) ∧
    converseRateBound threeInputNoiselessStatePMF threeInputNoiselessISACTransition
      threeInputNoiselessOptPMF 128 (1 / 3) 1 < Real.logb 2 3 := by
  have hach := isAchievableISACBlock_messageDropping (by norm_num : 2 ≤ 128)
  have hdist_eq := expectedSymbolwiseDistortion_optPMF
  have hV_eq := isacInfoVariance_optPMF
  have hT_eq := isacInfoThirdMoment_optPMF
  have hV_pos : 0 < isacInfoVariance pS0 w0 threeInputNoiselessOptPMF := by rw [hV_eq]; norm_num
  have hsqrt128 : √((128 : ℕ) : ℝ) = 8 * √2 := by
    rw [Nat.cast_ofNat, show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt_prod : √(((128 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 3) = √2 := by
    rw [Nat.cast_ofNat, show (128 : ℝ) * (1 / 4 : ℝ) ^ 3 = 2 by norm_num]
  have hβ_eq : betaLower 128 1 (isacInfoVariance pS0 w0 threeInputNoiselessOptPMF)
      (isacInfoThirdMoment pS0 w0 threeInputNoiselessOptPMF) = (1.7975 : ℝ) / (8 * √2) := by
    rw [hV_eq, hT_eq, betaLower_def, hsqrt128, hsqrt_prod]; ring
  have hβ_pos : 0 < betaLower 128 1 (isacInfoVariance pS0 w0 threeInputNoiselessOptPMF)
      (isacInfoThirdMoment pS0 w0 threeInputNoiselessOptPMF) := by
    rw [hβ_eq]; positivity
  have hβ_lt : betaLower 128 1 (isacInfoVariance pS0 w0 threeInputNoiselessOptPMF)
      (isacInfoThirdMoment pS0 w0 threeInputNoiselessOptPMF) < 1 / 6 := by
    rw [hβ_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsq : (6 * (1.7975 : ℝ)) ^ 2 < (8 * √2) ^ 2 := by
      simp_rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    linarith
  have hmem : 1 / 3 + betaLower 128 1 (isacInfoVariance pS0 w0 threeInputNoiselessOptPMF)
      (isacInfoThirdMoment pS0 w0 threeInputNoiselessOptPMF) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have hQ := gaussianQInv_nonneg_of_le_half hmem (by linarith)
  have hcb := converseRateBound_le_of_gaussianQInv_nonneg hdist_eq.le hQ
  have hlog128 : Real.logb 2 ((128 : ℕ) : ℝ) = 7 := by
    rw [Nat.cast_ofNat, show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb,
      Real.log_pow]
    push_cast; rw [mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  rw [hlog128, Real.logb_one, zero_div, sub_zero] at hcb
  have hstep1 : (2 : ℕ) ^ 11 < (3 : ℕ) ^ 7 := by norm_num
  have hstep2 : (2 : ℕ) ^ 6 < (3 : ℕ) ^ 11 := by norm_num
  have hpow1 : (2 : ℕ) ^ 385 < (3 : ℕ) ^ 245 := by
    calc (2 : ℕ) ^ 385 = ((2 : ℕ) ^ 11) ^ 35 := by rw [← pow_mul]
      _ < ((3 : ℕ) ^ 7) ^ 35 := Nat.pow_lt_pow_left hstep1 (by norm_num)
      _ = (3 : ℕ) ^ 245 := by rw [← pow_mul]
  have hpow : (2 : ℕ) ^ 391 < (3 : ℕ) ^ 256 := by
    calc (2 : ℕ) ^ 391 = (2 : ℕ) ^ 385 * (2 : ℕ) ^ 6 := by rw [← pow_add]
      _ < (3 : ℕ) ^ 245 * (2 : ℕ) ^ 6 := Nat.mul_lt_mul_of_pos_right hpow1 (by positivity)
      _ < (3 : ℕ) ^ 245 * (3 : ℕ) ^ 11 := Nat.mul_lt_mul_of_pos_left hstep2 (by positivity)
      _ = (3 : ℕ) ^ 256 := by rw [← pow_add]
  have hpow_real : (2 : ℝ) ^ (391 : ℕ) < (3 : ℝ) ^ (256 : ℕ) := by exact_mod_cast hpow
  have hlog_lt := Real.log_lt_log (by positivity) hpow_real
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  have h391 : (391 / 256 : ℝ) < Real.logb 2 3 := by
    rw [Real.logb, div_lt_div_iff₀ (by norm_num) (Real.log_pos one_lt_two)]
    linarith
  exact ⟨hach, hdist_eq, hV_pos, hmem, by linarith⟩

end Theorem2Counterexample

end Papers.arxiv_2401_15752

end

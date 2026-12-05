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

public import Papers.arxiv_2401_15752.Achievability

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Blocklength ISAC Converse and Second-Order Asymptotics (Theorem 2, Proposition 1, App. A)

Formalizes Section IV (Theorem 2 and Proposition 1) and Appendix A (Proof of Theorem 2) from Homa
Nikbakht, Michèle Wigger, Shlomo Shamai (Shitz), and H. Vincent Poor, *"Integrated Sensing and
Communication in the Finite Blocklength Regime"* (`arXiv:2401.15752v1`):

- **Appendix A and Theorem 2**: Optimal binary hypothesis-testing type-II error
  $\beta_\alpha(P, Q)$, Neyman–Pearson likelihood-ratio lower bound, Polyanskiy–Poor–Verdú
  meta-converse $\log_2 \mathsf{M} \le -\log_2 \beta_{1-\epsilon}$, i.i.d.\ Berry–Esseen upper-tail
  bound, derivation of `\eqref{eq:Rl}`, and quantifier analysis showing that the verbatim universal
  condition "for all $\delta > 0$" in Theorem 2 is unsatisfiable for every finite $\mathsf{R} \in
  \mathbb{R}$ (`not_forall_ge_converseRateBound`) whereas the existential-$\delta$ converse holds.
- **Section IV Proposition 1**: First-order Taylor expansion $\mathbb{Q}^{-1}(\epsilon - \beta_u) =
  \mathbb{Q}^{-1}(\epsilon) + O(1/\sqrt{n})$ and $\mathbb{Q}^{-1}(\epsilon + \beta_l) =
  \mathbb{Q}^{-1}(\epsilon) + O(1/\sqrt{n})$, and second-order coding rate expansion
  $I(X; Y) - \sqrt{\mathsf{V}/n}\, \mathbb{Q}^{-1}(\epsilon) + O(\frac{\log_2 n}{n})$.

## Main declarations

- `Papers.arxiv_2401_15752.IsRandomizedTest`, `Papers.arxiv_2401_15752.hypothesisTestBeta`,
  `Papers.arxiv_2401_15752.div_sub_tail_le_hypothesisTestBeta`,
  `Papers.arxiv_2401_15752.isacBlockEmpiricalInputPMF`,
  `Papers.arxiv_2401_15752.expectedSymbolwiseDistortion_isacBlockEmpiricalInputPMF_le`,
  `Papers.arxiv_2401_15752.isacFeedbackEmpiricalInputPMF`,
  `Papers.arxiv_2401_15752.expectedSymbolwiseDistortion_isacFeedbackEmpiricalInputPMF_le`,
  `Papers.arxiv_2401_15752.hypothesisTestBeta_code_le_inv_card`,
  `Papers.arxiv_2401_15752.logb_card_le_neg_logb_hypothesisTestBeta`,
  `Papers.arxiv_2401_15752.hypothesisTestBeta_randomCodebook_le_inv_card`,
  `Papers.arxiv_2401_15752.abs_isacBlockInfoDensity_ge_prob_sub_gaussianQ_le`,
  `Papers.arxiv_2401_15752.neg_logb_delta_div_gamma_sqrt_eq_converseRateBound`,
  `Papers.arxiv_2401_15752.betaLowerBerryEsseen`,
  `Papers.arxiv_2401_15752.converseRateBoundBerryEsseen`,
  `Papers.arxiv_2401_15752.rate_le_converseRateBoundBerryEsseen_of_hypothesisTestBeta`,
  `Papers.arxiv_2401_15752.rate_le_converseRateBoundBerryEsseen`,
  `Papers.arxiv_2401_15752.exists_blockCode_codeInputPMF_ne_pi_empiricalInputPMF`,
  `Papers.arxiv_2401_15752.not_forall_ge_converseRateBound`
- `Papers.arxiv_2401_15752.isBigO_betaUpper_one_div_sqrt`,
  `Papers.arxiv_2401_15752.isBigO_betaLower_one_div_sqrt`,
  `Papers.arxiv_2401_15752.isBigO_gaussianQInv_sub_betaUpper`,
  `Papers.arxiv_2401_15752.isBigO_gaussianQInv_add_betaLower`,
  `Papers.arxiv_2401_15752.secondOrderISACRate`,
  `Papers.arxiv_2401_15752.isBigO_achievabilityRateBound_sub_secondOrderISACRate`,
  `Papers.arxiv_2401_15752.isBigO_converseRateBound_sub_secondOrderISACRate`

## Source correspondence

- Section IV Theorem 2 and Appendix A:
  `IsRandomizedTest`, `hypothesisTestBeta`, `div_sub_tail_le_hypothesisTestBeta`,
  `isacBlockEmpiricalInputPMF`, `expectedSymbolwiseDistortion_isacBlockEmpiricalInputPMF_le`,
  `isacFeedbackEmpiricalInputPMF`, `expectedSymbolwiseDistortion_isacFeedbackEmpiricalInputPMF_le`,
  `hypothesisTestBeta_code_le_inv_card`, `logb_card_le_neg_logb_hypothesisTestBeta`,
  `hypothesisTestBeta_randomCodebook_le_inv_card`,
  `abs_isacBlockInfoDensity_ge_prob_sub_gaussianQ_le`,
  `neg_logb_delta_div_gamma_sqrt_eq_converseRateBound`,
  `rate_le_converseRateBoundBerryEsseen_of_hypothesisTestBeta`,
  `rate_le_converseRateBoundBerryEsseen`,
  `exists_blockCode_codeInputPMF_ne_pi_empiricalInputPMF`, `not_forall_ge_converseRateBound`
- Section IV Proposition 1:
  `isBigO_gaussianQInv_sub_betaUpper`, `isBigO_gaussianQInv_add_betaLower`, `secondOrderISACRate`,
  `isBigO_achievabilityRateBound_sub_secondOrderISACRate`,
  `isBigO_converseRateBound_sub_secondOrderISACRate`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2401_15752

/-! ### Appendix A & Theorem 2: Binary hypothesis testing, meta-converse, and converse bound -/

section Converse

variable {X S Y Z S_hat : Type*}

/-- A randomized binary hypothesis test $T : \mathcal{Y} \to [0, 1]$, where $T(y) =
P_{Z \mid Y}(1 \mid y)$ is the probability of selecting hypothesis $P$ upon observing $y$
(Appendix A, p. 4). -/
def IsRandomizedTest {α : Type*} (T : α → ℝ) : Prop :=
  ∀ y : α, 0 ≤ T y ∧ T y ≤ 1

/-- Definitional unfolding of `IsRandomizedTest`. -/
lemma isRandomizedTest_def {α : Type*} (T : α → ℝ) :
    IsRandomizedTest T = ∀ y : α, 0 ≤ T y ∧ T y ≤ 1 := by rfl

/-- Optimal binary hypothesis-testing type-II error
$\beta_\alpha(P, Q) = \inf_{T : \mathcal{Y} \to [0, 1],\, \sum_y P(y) T(y) \ge \alpha}
\sum_{y \in \mathcal{Y}} Q(y) T(y)$ between probability mass functions $P$ and $Q$ at detection
level $\alpha$ (Appendix A, p. 4; \cite[eq. (100)]{Yuri2012}). -/
def hypothesisTestBeta {α : Type*} [Fintype α] (α_level : ℝ) (P Q : PMF α) : ℝ :=
  sInf {b : ℝ | ∃ T : α → ℝ, IsRandomizedTest T ∧
    α_level ≤ ∑ y : α, (P y).toReal * T y ∧
    b = ∑ y : α, (Q y).toReal * T y}

/-- Definitional unfolding of `hypothesisTestBeta`. -/
lemma hypothesisTestBeta_def {α : Type*} [Fintype α] (α_level : ℝ) (P Q : PMF α) :
    hypothesisTestBeta α_level P Q =
      sInf {b : ℝ | ∃ T : α → ℝ, IsRandomizedTest T ∧
        α_level ≤ ∑ y : α, (P y).toReal * T y ∧
        b = ∑ y : α, (Q y).toReal * T y} := by rfl

/-- For $\alpha \le 1$, the set of achievable type-II errors in `hypothesisTestBeta α P Q` is
nonempty (witnessed by the constant test $T \equiv 1$). -/
theorem hypothesisTestBeta_set_nonempty {α : Type*} [Fintype α] {α_level : ℝ} (hα : α_level ≤ 1)
    (P Q : PMF α) :
    {b : ℝ | ∃ T : α → ℝ, IsRandomizedTest T ∧
      α_level ≤ ∑ y : α, (P y).toReal * T y ∧
      b = ∑ y : α, (Q y).toReal * T y}.Nonempty := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · simpa [P.sum_toReal_eq_one] using hα
  · simp [Q.sum_toReal_eq_one]

/-- Every achievable type-II error in `hypothesisTestBeta` is nonnegative, so the set is bounded
below by `0`. -/
theorem hypothesisTestBeta_bddBelow {α : Type*} [Fintype α] (α_level : ℝ) (P Q : PMF α) :
    BddBelow {b : ℝ | ∃ T : α → ℝ, IsRandomizedTest T ∧
      α_level ≤ ∑ y : α, (P y).toReal * T y ∧
      b = ∑ y : α, (Q y).toReal * T y} := by
  refine ⟨0, ?_⟩
  rintro b ⟨T, hT, _, rfl⟩
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hT y).1

/-- Nonnegativity of `hypothesisTestBeta`. -/
theorem hypothesisTestBeta_nonneg {α : Type*} [Fintype α] (α_level : ℝ) (P Q : PMF α) :
    0 ≤ hypothesisTestBeta α_level P Q := by
  rw [hypothesisTestBeta_def]
  refine Real.sInf_nonneg ?_
  rintro b ⟨T, hT, _, rfl⟩
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hT y).1

/-- Any valid randomized test `T` with detection probability at least `α_level` under `P` has
type-II error under `Q` at least `hypothesisTestBeta α_level P Q`. -/
theorem hypothesisTestBeta_le_of_test {α : Type*} [Fintype α] {α_level : ℝ} (P Q : PMF α)
    {T : α → ℝ} (hT : IsRandomizedTest T)
    (hdet : α_level ≤ ∑ y : α, (P y).toReal * T y) :
    hypothesisTestBeta α_level P Q ≤ ∑ y : α, (Q y).toReal * T y :=
  csInf_le (hypothesisTestBeta_bddBelow α_level P Q) ⟨T, hT, hdet, rfl⟩

/-- **Neyman–Pearson likelihood-ratio lower bound on $\beta_\alpha(P, Q)$ (Appendix A,
eqs. (44)–(45))**:
For any $\alpha \le 1$ and $\tilde{\gamma} > 0$,
$$\beta_\alpha(P, Q) \ge \frac{1}{\tilde{\gamma}} \left(\alpha -
\Pr_P\left[P(Y) \ge \tilde{\gamma}\, Q(Y)\right]\right).$$ -/
theorem div_sub_tail_le_hypothesisTestBeta {α : Type*} [Fintype α] {α_level : ℝ}
    (hα : α_level ≤ 1) (P Q : PMF α) {γ : ℝ} (hγ : 0 < γ) :
    (α_level - ∑ y : α, if γ * (Q y).toReal ≤ (P y).toReal then (P y).toReal else 0) / γ ≤
      hypothesisTestBeta α_level P Q := by
  rw [hypothesisTestBeta_def]
  refine le_csInf (hypothesisTestBeta_set_nonempty hα P Q) ?_
  rintro b ⟨T, hT, hdet, rfl⟩
  rw [div_le_iff₀ hγ, sub_le_iff_le_add, Finset.sum_mul]
  refine hdet.trans ((Finset.sum_le_sum fun y _ ↦ ?_).trans_eq Finset.sum_add_distrib)
  by_cases hlr : γ * (Q y).toReal ≤ (P y).toReal
  · simp only [hlr, ↓reduceIte]
    have h1 : (P y).toReal * T y ≤ (P y).toReal :=
      mul_le_of_le_one_right ENNReal.toReal_nonneg (hT y).2
    have h2 : 0 ≤ (Q y).toReal * T y * γ :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hT y).1) hγ.le
    linarith
  · simp only [hlr, ↓reduceIte, add_zero]; push Not at hlr
    calc (P y).toReal * T y ≤ (γ * (Q y).toReal) * T y :=
          mul_le_mul_of_nonneg_right hlr.le (hT y).1
      _ = (Q y).toReal * T y * γ := by ring

/-- Uniform probability mass function $P_M(m) = 1 / \mathsf{M}$ on `Fin M` (`1 ≤ M`). -/
def finUniformPMF {M : ℕ} (hM : 1 ≤ M) : PMF (Fin M) :=
  PMF.ofFintype (fun _ : Fin M ↦ (M : ℝ≥0∞)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top M)]

/-- Joint message-output PMF $P_{M Y^n}(m, y^n) = \frac{1}{\mathsf{M}} P_{Y^n \mid X^n}(y^n \mid
c(m))$ induced by a non-adaptive block code `C` over the ISAC forward channel. -/
def isacCodeJointPMF {n M : ℕ} (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (C : ISACBlockCode X Y Z S_hat n M) : PMF (Fin M × (Fin n → Y)) :=
  (finUniformPMF hM).bind fun m ↦
    (dmcExtend n (isacForwardChannel P_S W) (C.encoder m)).map fun y ↦ (m, y)

/-- Pointwise evaluation of `(isacCodeJointPMF hM P_S W C (m, y)).toReal`. -/
theorem toReal_isacCodeJointPMF_apply {n M : ℕ} (hM : 1 ≤ M) (P_S : PMF S)
    (W : ISACTransition X S Y Z) (C : ISACBlockCode X Y Z S_hat n M)
    (m : Fin M) (y : Fin n → Y) :
    (isacCodeJointPMF hM P_S W C (m, y)).toReal =
      (dmcExtend n (isacForwardChannel P_S W) (C.encoder m) y).toReal / (M : ℝ) := by
  classical
  have hval : isacCodeJointPMF hM P_S W C (m, y) =
      (M : ℝ≥0∞)⁻¹ * dmcExtend n (isacForwardChannel P_S W) (C.encoder m) y := by
    rw [isacCodeJointPMF, PMF.bind_apply, tsum_eq_single m]
    · rw [finUniformPMF, PMF.ofFintype_apply, PMF.map_apply, tsum_eq_single y]
      · simp
      · intro y' hy'; simp [hy'.symm]
    · intro m' hm'; refine mul_eq_zero_of_right _ ?_
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]; intro y'; simp [hm'.symm]
  rw [hval, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Auxiliary product message-output PMF $Q_{M Y^n}(m, y^n) = \frac{1}{\mathsf{M}} Q_{Y^n}(y^n)$
under uniform message $M \in \{1, \dots, \mathsf{M}\}$ and independent output distribution
$Q_{Y^n}$. -/
def isacAuxJointPMF {n M : ℕ} (hM : 1 ≤ M) (Q_Y : PMF (Fin n → Y)) :
    PMF (Fin M × (Fin n → Y)) :=
  (finUniformPMF hM).bind fun m ↦ Q_Y.map fun y ↦ (m, y)

/-- Pointwise evaluation of `(isacAuxJointPMF hM Q_Y (m, y)).toReal`. -/
theorem toReal_isacAuxJointPMF_apply {n M : ℕ} (hM : 1 ≤ M) (Q_Y : PMF (Fin n → Y))
    (m : Fin M) (y : Fin n → Y) :
    (isacAuxJointPMF hM Q_Y (m, y)).toReal = (Q_Y y).toReal / (M : ℝ) := by
  classical
  have hval : isacAuxJointPMF hM Q_Y (m, y) = (M : ℝ≥0∞)⁻¹ * Q_Y y := by
    rw [isacAuxJointPMF, PMF.bind_apply, tsum_eq_single m]
    · rw [finUniformPMF, PMF.ofFintype_apply, PMF.map_apply, tsum_eq_single y]
      · simp
      · intro y' hy'; simp [hy'.symm]
    · intro m' hm'; refine mul_eq_zero_of_right _ ?_
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]; intro y'; simp [hm'.symm]
  rw [hval, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Uniform probability mass function on `Fin n × Fin M` (`1 ≤ n`, `1 ≤ M`). -/
def finPairUniformPMF {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) : PMF (Fin n × Fin M) :=
  PMF.ofFintype (fun _ : Fin n × Fin M ↦ ((n : ℝ≥0∞) * (M : ℝ≥0∞))⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      ENNReal.mul_inv_cancel
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top M))]

private lemma sum_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α)
    (f : α → β) (g : β → ℝ) :
    (∑ b : β, ((μ.map f) b).toReal * g b) = ∑ a : α, (μ a).toReal * g (f a) := by
  classical
  have hmap : ∀ b : β, ((μ.map f) b).toReal = ∑ a : α, if b = f a then (μ a).toReal else 0 :=
    fun b ↦ by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [μ.apply_ne_top])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

/-- Empirical single-letter input distribution
$P_X(x) = \frac{1}{n \mathsf{M}} \sum_{i=1}^n \sum_{m=1}^{\mathsf{M}} \mathbf{1}\{c_i(m) = x\}$
induced by a non-adaptive ISAC block code `C` (`1 ≤ n`, `1 ≤ M`). -/
def isacBlockEmpiricalInputPMF {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (C : ISACBlockCode X Y Z S_hat n M) : PMF X :=
  (finPairUniformPMF hn hM).map fun p ↦ C.encoder p.2 p.1

/-- Block input distribution $P_{X^n}(x^n) = \frac{1}{\mathsf{M}} \sum_{m=1}^{\mathsf{M}}
\mathbf{1}\{c(m) = x^n\}$ induced by a non-adaptive ISAC block code `C` (`1 ≤ M`). -/
def isacBlockCodeInputPMF {n M : ℕ} (hM : 1 ≤ M)
    (C : ISACBlockCode X Y Z S_hat n M) : PMF (Fin n → X) :=
  (finUniformPMF hM).map C.encoder

/-- For any non-adaptive ISAC block code `C` (`1 ≤ n`, `1 ≤ M`), the single-letter expected
distortion `\eqref{eq:D}` under `isacBlockEmpiricalInputPMF hn hM C` equals the per-block distortion
of `C` equipped with `symbolwiseBlockEstimator`. -/
theorem expectedSymbolwiseDistortion_isacBlockEmpiricalInputPMF_eq [Fintype X] [Fintype S]
    [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (C : ISACBlockCode X Y Z S_hat n M) :
    expectedSymbolwiseDistortion P_S W d (isacBlockEmpiricalInputPMF hn hM C) =
      isacFeedbackDistortion P_S W d (C.toFeedbackCode.withSymbolwiseEstimator P_S W d) := by
  dsimp only [isacBlockEmpiricalInputPMF]
  rw [expectedSymbolwiseDistortion_eq_sum_symbolDistortionCost,
    sum_map_toReal_mul, Fintype.sum_prod_type,
    isacFeedbackDistortion_toFeedbackCode_withSymbolwiseEstimator, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [finPairUniformPMF]
  rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  ring

/-- **Code-distortion to single-letter `\eqref{eq:D}` bound for `ISACBlockCode` (Section III &
Theorem 2)**:
For any non-adaptive ISAC block code `C` (`1 ≤ n`, `1 ≤ M`), its induced empirical single-letter
input distribution `isacBlockEmpiricalInputPMF hn hM C` satisfies
`expectedSymbolwiseDistortion P_S W d (isacBlockEmpiricalInputPMF hn hM C) ≤
isacFeedbackDistortion P_S W d C.toFeedbackCode`. -/
theorem expectedSymbolwiseDistortion_isacBlockEmpiricalInputPMF_le [Fintype X] [Fintype S]
    [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (C : ISACBlockCode X Y Z S_hat n M) :
    expectedSymbolwiseDistortion P_S W d (isacBlockEmpiricalInputPMF hn hM C) ≤
      isacFeedbackDistortion P_S W d C.toFeedbackCode :=
  (expectedSymbolwiseDistortion_isacBlockEmpiricalInputPMF_eq hn hM P_S W d C).trans_le
    (isacFeedbackDistortion_withSymbolwiseEstimator_le P_S W d C.toFeedbackCode)

private def causalSuffixWeight {n M : ℕ} (P_S : PMF S)
    (W : ISACTransition X S Y Z) (enc : ISACCausalEncoder X Z n M) (m : Fin M) (ν : PMF Z)
    (k r : ℕ) (z : Fin n → Z) : ℝ :=
  ∏ j : Fin n,
    if k + r ≤ j.1 then (ν (z j)).toReal
    else if k ≤ j.1 then
      (isacFeedbackMarginalPMF P_S W (causalTransmitSeq enc m z j) (z j)).toReal
    else 1

private lemma sum_causalSuffixWeight_succ [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) (enc : ISACCausalEncoder X Z n M) (m : Fin M)
    (ν : PMF Z) (k : ℕ) {G : (Fin n → Z) → ℝ}
    (hG : ∀ z₁ z₂ : Fin n → Z, (∀ j : Fin n, j.1 < k → z₁ j = z₂ j) → G z₁ = G z₂) (r : ℕ) :
    (∑ z : Fin n → Z, G z * causalSuffixWeight P_S W enc m ν k (r + 1) z) =
      ∑ z : Fin n → Z, G z * causalSuffixWeight P_S W enc m ν k r z := by
  by_cases hr : n ≤ k + r
  · refine Finset.sum_congr rfl fun z _ ↦ congrArg (G z * ·) <|
      Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : ¬ (k + (r + 1) ≤ j.1) := by omega
    have h2 : ¬ (k + r ≤ j.1) := by omega
    simp only [h1, h2, ↓reduceIte]
  · have hm₀ : k + r < n := by omega
    let j₀ : Fin n := ⟨k + r, hm₀⟩
    let P_rest (z : Fin n → Z) : ℝ :=
      ∏ j ∈ Finset.univ.erase j₀,
        if k + r ≤ j.1 then (ν (z j)).toReal
        else if k ≤ j.1 then
          (isacFeedbackMarginalPMF P_S W (causalTransmitSeq enc m z j) (z j)).toReal
        else 1
    have hsplit_r1 : ∀ z : Fin n → Z,
        causalSuffixWeight P_S W enc m ν k (r + 1) z =
          (isacFeedbackMarginalPMF P_S W (causalTransmitSeq enc m z j₀) (z j₀)).toReal *
            P_rest z := fun z ↦ by
      dsimp only [causalSuffixWeight]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj₀_not : ¬ (k + (r + 1) ≤ j₀.1) := by dsimp [j₀]; omega
      have hj₀_le : k ≤ j₀.1 := by dsimp [j₀]; omega
      simp only [hj₀_not, hj₀_le, ↓reduceIte]; congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j.1 ≠ k + r := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
      have hiff : k + (r + 1) ≤ j.1 ↔ k + r ≤ j.1 := by omega
      simp only [hiff]
    have hsplit_r : ∀ z : Fin n → Z,
        causalSuffixWeight P_S W enc m ν k r z = (ν (z j₀)).toReal * P_rest z := fun z ↦ by
      dsimp only [causalSuffixWeight]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj₀_le : k + r ≤ j₀.1 := le_rfl
      simp only [hj₀_le, ↓reduceIte]; rfl
    have hP_rest_congr : ∀ {z₁ z₂ : Fin n → Z},
        (∀ j ≠ j₀, z₁ j = z₂ j) → P_rest z₁ = P_rest z₂ := fun {z₁ z₂} hagree ↦ by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rw [hagree j hj_ne]
      by_cases hkr : k + r ≤ j.1
      · simp only [hkr, ↓reduceIte]
      · simp only [hkr, ↓reduceIte]
        by_cases hk : k ≤ j.1
        · simp only [hk, ↓reduceIte]
          rw [causalTransmitSeq_congr_prefix enc m j fun l hl ↦
            hagree l (fun heq ↦ by rw [heq] at hl; dsimp [j₀] at hl; omega)]
        · simp only [hk, ↓reduceIte]
    simp_rw [hsplit_r1, hsplit_r]
    let eqv := (Equiv.piSplitAt j₀ (fun _ : Fin n ↦ Z)).symm
    let z₀ : Z := ν.support_nonempty.choose
    rw [← eqv.sum_comp, ← eqv.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rest _ ↦ ?_
    let z_base := eqv (z₀, rest)
    have hagree_base : ∀ (a : Z) (j : Fin n), j ≠ j₀ → eqv (a, rest) j = z_base j :=
      fun a j hj ↦ by simp [z_base, eqv, hj]
    have hterm_L : ∀ a : Z,
        G (eqv (a, rest)) *
          ((isacFeedbackMarginalPMF P_S W
            (causalTransmitSeq enc m (eqv (a, rest)) j₀) (eqv (a, rest) j₀)).toReal *
            P_rest (eqv (a, rest))) =
        (G z_base * P_rest z_base) *
          (isacFeedbackMarginalPMF P_S W (causalTransmitSeq enc m z_base j₀) a).toReal :=
      fun a ↦ by
        have hG_eq : G (eqv (a, rest)) = G z_base :=
          hG _ _ fun j hj ↦ hagree_base a j (fun heq ↦ by rw [heq] at hj; dsimp [j₀] at hj; omega)
        have htx_eq : causalTransmitSeq enc m (eqv (a, rest)) j₀ =
            causalTransmitSeq enc m z_base j₀ :=
          causalTransmitSeq_congr_prefix enc m j₀ fun j hj ↦
            hagree_base a j (fun heq ↦ by rw [heq] at hj; exact lt_irrefl _ hj)
        have hj₀_eq : eqv (a, rest) j₀ = a := by simp [eqv]
        rw [hG_eq, hP_rest_congr (hagree_base a), htx_eq, hj₀_eq]; ring
    have hterm_R : ∀ a : Z,
        G (eqv (a, rest)) * ((ν (eqv (a, rest) j₀)).toReal * P_rest (eqv (a, rest))) =
        (G z_base * P_rest z_base) * (ν a).toReal := fun a ↦ by
      have hG_eq : G (eqv (a, rest)) = G z_base :=
        hG _ _ fun j hj ↦ hagree_base a j (fun heq ↦ by rw [heq] at hj; dsimp [j₀] at hj; omega)
      have hj₀_eq : eqv (a, rest) j₀ = a := by simp [eqv]
      rw [hG_eq, hP_rest_congr (hagree_base a), hj₀_eq]; ring
    simp_rw [hterm_L, hterm_R, ← Finset.mul_sum,
      (isacFeedbackMarginalPMF P_S W (causalTransmitSeq enc m z_base j₀)).sum_toReal_eq_one,
      ν.sum_toReal_eq_one]

private lemma sum_causalSuffixWeight_eq_zero [Fintype Z] {n M : ℕ}
    (P_S : PMF S) (W : ISACTransition X S Y Z) (enc : ISACCausalEncoder X Z n M) (m : Fin M)
    (ν : PMF Z) (k : ℕ) {G : (Fin n → Z) → ℝ}
    (hG : ∀ z₁ z₂ : Fin n → Z, (∀ j : Fin n, j.1 < k → z₁ j = z₂ j) → G z₁ = G z₂) :
    ∀ r : ℕ,
      (∑ z : Fin n → Z, G z * causalSuffixWeight P_S W enc m ν k r z) =
        ∑ z : Fin n → Z, G z * causalSuffixWeight P_S W enc m ν k 0 z
  | 0 => rfl
  | r + 1 => (sum_causalSuffixWeight_succ P_S W enc m ν k hG r).trans
      (sum_causalSuffixWeight_eq_zero P_S W enc m ν k hG r)

/-- For any causal encoder `enc`, message `m`, and blocklength `1 ≤ n`, the causal feedback
trajectory probabilities $\prod_{j=1}^n P_{Z \mid X}(z_j \mid f_j^{(n)}(m, z^{j-1}))$ sum to `1`
over `z : Fin n → Z`. -/
theorem sum_prod_isacFeedbackMarginalPMF_causalTransmitSeq [Fintype Z]
    {n M : ℕ} (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (enc : ISACCausalEncoder X Z n M) (m : Fin M) :
    (∑ z : Fin n → Z,
      ∏ j : Fin n,
        (isacFeedbackMarginalPMF P_S W (causalTransmitSeq enc m z j) (z j)).toReal) = 1 := by
  let ν : PMF Z := isacFeedbackMarginalPMF P_S W (enc ⟨0, hn⟩ m Fin.elim0)
  have h1 := sum_causalSuffixWeight_eq_zero P_S W enc m ν 0
    (G := fun _ ↦ 1) (fun _ _ _ ↦ rfl) n
  have hL : (∑ z : Fin n → Z, 1 * causalSuffixWeight P_S W enc m ν 0 n z) =
      ∑ z : Fin n → Z,
        ∏ j : Fin n,
          (isacFeedbackMarginalPMF P_S W (causalTransmitSeq enc m z j) (z j)).toReal := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [causalSuffixWeight]; rw [one_mul]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj1 : ¬ (0 + n ≤ j.1) := by omega
    have hj2 : 0 ≤ j.1 := Nat.zero_le _
    simp only [hj1, hj2, ↓reduceIte]
  have hR : (∑ z : Fin n → Z, 1 * causalSuffixWeight P_S W enc m ν 0 0 z) = 1 := by
    refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans
      (PMF.pi (fun _ : Fin n ↦ ν)).sum_toReal_eq_one
    dsimp only [causalSuffixWeight]; rw [one_mul, PMF.pi_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj1 : 0 + 0 ≤ j.1 := Nat.zero_le _
    simp only [hj1, ↓reduceIte]
  exact hL.symm.trans (h1.trans hR)

/-- Joint `(time, message, feedback-trajectory)` probability mass function on
`Fin n × Fin M × (Fin n → Z)` (`1 ≤ n`, `1 ≤ M`) induced by a causal feedback ISAC code `C`. -/
def isacFeedbackTrajectoryJointPMF [Fintype Z] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (C : ISACFeedbackCode X Y Z S_hat n M) : PMF (Fin n × Fin M × (Fin n → Z)) :=
  PMF.ofFintype
    (fun q : Fin n × Fin M × (Fin n → Z) ↦
      ((n : ℝ≥0∞) * (M : ℝ≥0∞))⁻¹ *
        ∏ j : Fin n,
          isacFeedbackMarginalPMF P_S W (causalTransmitSeq C.encoder q.2.1 q.2.2 j)
            (q.2.2 j)) <| by
    have hprod_ne_top : ∀ (m : Fin M) (z : Fin n → Z),
        (∏ j : Fin n,
          isacFeedbackMarginalPMF P_S W (causalTransmitSeq C.encoder m z j) (z j)) ≠ ⊤ :=
      fun m z ↦ ENNReal.prod_ne_top fun j _ ↦ (isacFeedbackMarginalPMF P_S W _).apply_ne_top _
    have hsum_z : ∀ m : Fin M,
        (∑ z : Fin n → Z,
          ∏ j : Fin n,
            isacFeedbackMarginalPMF P_S W (causalTransmitSeq C.encoder m z j) (z j)) = 1 :=
      fun m ↦ by
        have hne_top : (∑ z : Fin n → Z,
            ∏ j : Fin n,
              isacFeedbackMarginalPMF P_S W (causalTransmitSeq C.encoder m z j) (z j)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun z _ ↦ hprod_ne_top m z
        rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_sum (fun z _ ↦ hprod_ne_top m z)]
        simp_rw [ENNReal.toReal_prod]
        exact sum_prod_isacFeedbackMarginalPMF_causalTransmitSeq hn P_S W C.encoder m
    have hsum_m : ∀ m : Fin M,
        (∑ z : Fin n → Z,
          ((n : ℝ≥0∞) * (M : ℝ≥0∞))⁻¹ *
            ∏ j : Fin n,
              isacFeedbackMarginalPMF P_S W (causalTransmitSeq C.encoder m z j) (z j)) =
        ((n : ℝ≥0∞) * (M : ℝ≥0∞))⁻¹ := fun m ↦ by
      rw [← Finset.mul_sum, hsum_z m, mul_one]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hsum_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc]
    exact ENNReal.mul_inv_cancel
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top M))

/-- Empirical single-letter input distribution $P_X(x) = \frac{1}{n} \sum_{i=1}^n \Pr[X_i = x]$
induced by a causal feedback ISAC code `C` (`1 ≤ n`, `1 ≤ M`) under uniform message selection and
the causal feedback channel law. -/
def isacFeedbackEmpiricalInputPMF [Fintype Z] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (C : ISACFeedbackCode X Y Z S_hat n M) : PMF X :=
  (isacFeedbackTrajectoryJointPMF hn hM P_S W C).map
    fun q ↦ causalTransmitSeq C.encoder q.2.1 q.2.2 q.1

/-- For any causal feedback ISAC code `C` (`1 ≤ n`, `1 ≤ M`), the single-letter expected distortion
`\eqref{eq:D}` under `isacFeedbackEmpiricalInputPMF hn hM P_S W C` equals the per-block distortion
`isacFeedbackDistortion P_S W d (C.withSymbolwiseEstimator P_S W d)`. -/
theorem expectedSymbolwiseDistortion_isacFeedbackEmpiricalInputPMF_eq [Fintype X] [Fintype S]
    [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (C : ISACFeedbackCode X Y Z S_hat n M) :
    expectedSymbolwiseDistortion P_S W d (isacFeedbackEmpiricalInputPMF hn hM P_S W C) =
      isacFeedbackDistortion P_S W d (C.withSymbolwiseEstimator P_S W d) := by
  let ν : PMF Z := isacFeedbackMarginalPMF P_S W (C.encoder ⟨0, hn⟩ ⟨0, hM⟩ Fin.elim0)
  let z₀ : Z := ν.support_nonempty.choose
  dsimp only [isacFeedbackEmpiricalInputPMF]
  rw [expectedSymbolwiseDistortion_eq_sum_symbolDistortionCost,
    sum_map_toReal_mul, Fintype.sum_prod_type, isacFeedbackDistortion_eq_avg_coord,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let pref (z : Fin n → Z) : ℝ :=
    ∏ j : Fin n,
      if j.1 < i.1 then
        (isacFeedbackMarginalPMF P_S W (causalTransmitSeq C.encoder m z j) (z j)).toReal
      else 1
  have hpref_congr : ∀ {z₁ z₂ : Fin n → Z},
      (∀ j : Fin n, j.1 < i.1 → z₁ j = z₂ j) → pref z₁ = pref z₂ := fun {z₁ z₂} hagree ↦ by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp only [hj, ↓reduceIte]
      rw [causalTransmitSeq_congr_prefix C.encoder m j fun l hl ↦ hagree l (lt_trans hl hj),
        hagree j hj]
    · simp only [hj, ↓reduceIte]
  have hLHS_sum :
      (∑ z, (isacFeedbackTrajectoryJointPMF hn hM P_S W C (i, m, z)).toReal *
        symbolDistortionCost P_S W d (causalTransmitSeq C.encoder m z i)) =
      (∑ z, (pref z * symbolDistortionCost P_S W d (causalTransmitSeq C.encoder m z i)) *
        causalSuffixWeight P_S W C.encoder m ν i.1 0 z) / ((n : ℝ) * (M : ℝ)) := by
    have hterm : ∀ z, (isacFeedbackTrajectoryJointPMF hn hM P_S W C (i, m, z)).toReal *
          symbolDistortionCost P_S W d (causalTransmitSeq C.encoder m z i) =
        ((pref z * symbolDistortionCost P_S W d (causalTransmitSeq C.encoder m z i)) *
          causalSuffixWeight P_S W C.encoder m ν i.1 n z) / ((n : ℝ) * (M : ℝ)) := fun z ↦ by
      dsimp only [isacFeedbackTrajectoryJointPMF]
      rw [PMF.ofFintype_apply, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.toReal_prod]
      have hprod_split : (∏ j : Fin n,
            (isacFeedbackMarginalPMF P_S W (causalTransmitSeq C.encoder m z j) (z j)).toReal) =
          pref z * causalSuffixWeight P_S W C.encoder m ν i.1 n z := by
        dsimp only [pref, causalSuffixWeight]
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hnot : ¬ (i.1 + n ≤ j.1) := by omega
        by_cases hj : j.1 < i.1
        · have hnot_le : ¬ (i.1 ≤ j.1) := by omega
          simp only [hj, hnot, hnot_le, ↓reduceIte, mul_one]
        · have hle : i.1 ≤ j.1 := by omega
          simp only [hj, hnot, hle, ↓reduceIte, one_mul]
      rw [hprod_split]; ring
    simp_rw [hterm, ← Finset.sum_div]; congr 1
    exact sum_causalSuffixWeight_eq_zero P_S W C.encoder m ν i.1
      (fun z₁ z₂ h ↦ by rw [hpref_congr h, causalTransmitSeq_congr_prefix C.encoder m i h]) n
  have hRHS_sum :
      (∑ z : Fin n → Z, ∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
        (∏ j : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z j) (s j)
          (z j)).toReal) *
        d (s i) ((C.withSymbolwiseEstimator P_S W d).estimator z
          (causalTransmitSeq C.encoder m z) i)) =
      ∑ z, (pref z * symbolDistortionCost P_S W d (causalTransmitSeq C.encoder m z i)) *
        causalSuffixWeight P_S W C.encoder m ν i.1 0 z := by
    have hstep1 : ∀ z, (∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
          (∏ j : Fin n, (isacFeedbackKernel W (causalTransmitSeq C.encoder m z j) (s j)
            (z j)).toReal) *
          d (s i) ((C.withSymbolwiseEstimator P_S W d).estimator z
            (causalTransmitSeq C.encoder m z) i)) =
        (pref z * symbolwiseJointRisk P_S W d (causalTransmitSeq C.encoder m z i) (z i)
          (optimalSymbolwiseEstimator P_S W d (causalTransmitSeq C.encoder m z i) (z i))) *
          causalSuffixWeight P_S W C.encoder m ν (i.1 + 1) n z := fun z ↦ by
      rw [ISACFeedbackCode.withSymbolwiseEstimator_def]
      simp_rw [symbolwiseBlockEstimator_apply]
      rw [sum_state_coord_distortion_eq]
      have herase : (∏ j ∈ Finset.univ.erase i,
            (isacFeedbackMarginalPMF P_S W (causalTransmitSeq C.encoder m z j) (z j)).toReal) =
          pref z * causalSuffixWeight P_S W C.encoder m ν (i.1 + 1) n z := by
        dsimp only [pref, causalSuffixWeight]; rw [← Finset.prod_mul_distrib,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hi_lt : ¬ (i.1 < i.1) := lt_irrefl _
        have hi_ge1 : ¬ (i.1 + 1 + n ≤ i.1) := by omega
        have hi_ge2 : ¬ (i.1 + 1 ≤ i.1) := by omega
        simp only [hi_lt, hi_ge1, hi_ge2, ↓reduceIte, mul_one, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ne : j.1 ≠ i.1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        have hnot : ¬ (i.1 + 1 + n ≤ j.1) := by omega
        by_cases hlt : j.1 < i.1
        · have hnot_le : ¬ (i.1 + 1 ≤ j.1) := by omega
          simp only [hlt, hnot, hnot_le, ↓reduceIte, mul_one]
        · have hle : i.1 + 1 ≤ j.1 := by omega
          simp only [hlt, hnot, hle, ↓reduceIte, one_mul]
      rw [herase]; ring
    simp_rw [hstep1]
    rw [sum_causalSuffixWeight_eq_zero P_S W C.encoder m ν (i.1 + 1) (fun z₁ z₂ h ↦ by
      have hlt : ∀ j : Fin n, j.1 < i.1 → z₁ j = z₂ j := fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
      rw [hpref_congr hlt, causalTransmitSeq_congr_prefix C.encoder m i hlt,
        h i (Nat.lt_succ_self i.1)]) n]
    let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ Z)).symm
    have hS_after_congr : ∀ {z₁ z₂ : Fin n → Z}, (∀ j ≠ i, z₁ j = z₂ j) →
        causalSuffixWeight P_S W C.encoder m ν (i.1 + 1) 0 z₁ =
          causalSuffixWeight P_S W C.encoder m ν (i.1 + 1) 0 z₂ :=
      fun {z₁ z₂} hagree ↦ Finset.prod_congr rfl fun j _ ↦ by
        by_cases hj : i.1 + 1 + 0 ≤ j.1
        · have hj_ne : j ≠ i := fun heq ↦ by rw [heq] at hj; omega
          simp only [hj, ↓reduceIte, hagree j hj_ne]
        · simp only [hj, ↓reduceIte]
    have hS_i : ∀ z, causalSuffixWeight P_S W C.encoder m ν i.1 0 z =
        (ν (z i)).toReal * causalSuffixWeight P_S W C.encoder m ν (i.1 + 1) 0 z := fun z ↦ by
      dsimp only [causalSuffixWeight]; simp only [Nat.add_zero]
      conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi1 : i.1 ≤ i.1 := le_rfl
      have hi2 : ¬ (i.1 + 1 ≤ i.1) := by omega
      simp only [hi1, hi2, ↓reduceIte, one_mul]; congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j.1 ≠ i.1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
      by_cases hle : i.1 ≤ j.1
      · have hle1 : i.1 + 1 ≤ j.1 := by omega
        simp only [hle, hle1, ↓reduceIte]
      · have hnot1 : ¬ (i.1 + 1 ≤ j.1) := by omega
        simp only [hle, hnot1, ↓reduceIte]
    simp_rw [hS_i]
    rw [← eqv.sum_comp, ← eqv.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rest _ ↦ ?_
    let z_base := eqv (z₀, rest)
    have hagree_base : ∀ (a : Z) (j : Fin n), j ≠ i → eqv (a, rest) j = z_base j :=
      fun a j hj ↦ by simp [z_base, eqv, hj]
    have hlt_base : ∀ (a : Z) (j : Fin n), j.1 < i.1 → eqv (a, rest) j = z_base j :=
      fun a j hj ↦ hagree_base a j (fun heq ↦ by rw [heq] at hj; exact lt_irrefl _ hj)
    have hterm_L : ∀ a : Z, (pref (eqv (a, rest)) *
          symbolwiseJointRisk P_S W d (causalTransmitSeq C.encoder m (eqv (a, rest)) i)
            (eqv (a, rest) i) (optimalSymbolwiseEstimator P_S W d
              (causalTransmitSeq C.encoder m (eqv (a, rest)) i) (eqv (a, rest) i))) *
          causalSuffixWeight P_S W C.encoder m ν (i.1 + 1) 0 (eqv (a, rest)) =
        (pref z_base * causalSuffixWeight P_S W C.encoder m ν (i.1 + 1) 0 z_base) *
          symbolwiseJointRisk P_S W d (causalTransmitSeq C.encoder m z_base i) a
            (optimalSymbolwiseEstimator P_S W d (causalTransmitSeq C.encoder m z_base i) a) :=
      fun a ↦ by
        have hi_eq : eqv (a, rest) i = a := by simp [eqv]
        rw [hpref_congr (hlt_base a), causalTransmitSeq_congr_prefix C.encoder m i (hlt_base a),
          hS_after_congr (hagree_base a), hi_eq]; ring
    have hterm_R : ∀ a : Z, (pref (eqv (a, rest)) *
          symbolDistortionCost P_S W d (causalTransmitSeq C.encoder m (eqv (a, rest)) i)) *
          ((ν (eqv (a, rest) i)).toReal *
            causalSuffixWeight P_S W C.encoder m ν (i.1 + 1) 0 (eqv (a, rest))) =
        (pref z_base * causalSuffixWeight P_S W C.encoder m ν (i.1 + 1) 0 z_base *
          symbolDistortionCost P_S W d (causalTransmitSeq C.encoder m z_base i)) * (ν a).toReal :=
      fun a ↦ by
        have hi_eq : eqv (a, rest) i = a := by simp [eqv]
        rw [hpref_congr (hlt_base a), causalTransmitSeq_congr_prefix C.encoder m i (hlt_base a),
          hS_after_congr (hagree_base a), hi_eq]; ring
    simp_rw [hterm_L, hterm_R, ← Finset.mul_sum,
      ← symbolDistortionCost_eq_sum_symbolwiseJointRisk, ν.sum_toReal_eq_one]
    ring
  have hRHS_eq : (∑ z : Fin n → Z, ∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ P_S) s).toReal *
      (∏ j : Fin n, (isacFeedbackKernel W
        (causalTransmitSeq (C.withSymbolwiseEstimator P_S W d).encoder m z j) (s j)
          (z j)).toReal) *
      d (s i) ((C.withSymbolwiseEstimator P_S W d).estimator z
        (causalTransmitSeq (C.withSymbolwiseEstimator P_S W d).encoder m z) i)) =
      ∑ z, (pref z * symbolDistortionCost P_S W d (causalTransmitSeq C.encoder m z i)) *
        causalSuffixWeight P_S W C.encoder m ν i.1 0 z := hRHS_sum
  rw [hLHS_sum, hRHS_eq]; ring

/-- **Code-distortion to single-letter `\eqref{eq:D}` bound for `ISACFeedbackCode` (Section III &
Theorem 2)**:
For any causal feedback ISAC code `C` (`1 ≤ n`, `1 ≤ M`), its induced empirical single-letter input
distribution `isacFeedbackEmpiricalInputPMF hn hM P_S W C` satisfies
`expectedSymbolwiseDistortion P_S W d (isacFeedbackEmpiricalInputPMF hn hM P_S W C) ≤
isacFeedbackDistortion P_S W d C`. -/
theorem expectedSymbolwiseDistortion_isacFeedbackEmpiricalInputPMF_le [Fintype X] [Fintype S]
    [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (C : ISACFeedbackCode X Y Z S_hat n M) :
    expectedSymbolwiseDistortion P_S W d (isacFeedbackEmpiricalInputPMF hn hM P_S W C) ≤
      isacFeedbackDistortion P_S W d C :=
  (expectedSymbolwiseDistortion_isacFeedbackEmpiricalInputPMF_eq hn hM P_S W d C).trans_le
    (isacFeedbackDistortion_withSymbolwiseEstimator_le P_S W d C)

/-- Any achievable rate-distortion-error triple `(R, D, ε)` in the causal feedback ISAC model of
Definition 1 (`1 ≤ n`) induces a single-letter input distribution `P_X : PMF X` satisfying
`\eqref{eq:D}` (`expectedSymbolwiseDistortion P_S W d P_X ≤ D`). -/
theorem exists_empiricalInputPMF_of_isAchievableISACFeedback [Fintype X] [Fintype S]
    [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n : ℕ} (hn : 1 ≤ n)
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) {R D ε : ℝ}
    (hach : IsAchievableISACFeedback P_S W d n R D ε) :
    ∃ P_X : PMF X, expectedSymbolwiseDistortion P_S W d P_X ≤ D := by
  obtain ⟨M, C, hM, _, _, hdist⟩ := hach
  exact ⟨isacFeedbackEmpiricalInputPMF hn hM P_S W C,
    (expectedSymbolwiseDistortion_isacFeedbackEmpiricalInputPMF_le hn hM P_S W d C).trans hdist⟩

/-- **Repetition-code counterexample distinguishing a deterministic block code's input distribution
from the i.i.d.\ product of its empirical single-letter input distribution**:
At blocklength $n = 2$ and message count $\mathsf{M} = 2$ on binary input alphabet `Bool`, the
deterministic repetition code $c(0) = (\mathrm{false}, \mathrm{false})$, $c(1) = (\mathrm{true},
\mathrm{true})$ has uniform Bernoulli-$(1/2)$ empirical single-letter input marginal
`isacBlockEmpiricalInputPMF`, whose 2-fold i.i.d.\ product assigns probability $1/4 > 0$ to the
non-constant word $(\mathrm{true}, \mathrm{false})$, whereas the code's actual block input
distribution `isacBlockCodeInputPMF` assigns probability $0$ to
$(\mathrm{true}, \mathrm{false})$. -/
theorem exists_blockCode_codeInputPMF_ne_pi_empiricalInputPMF :
    ∃ C : ISACBlockCode Bool Bool Bool Bool 2 2,
      isacBlockCodeInputPMF (by decide : 1 ≤ 2) C ≠
        PMF.pi (fun _ : Fin 2 ↦
          isacBlockEmpiricalInputPMF (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) C) := by
  let C : ISACBlockCode Bool Bool Bool Bool 2 2 :=
    { encoder := fun m _ ↦ m.1 == 1
      decoder := fun y ↦ if y 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      estimator := fun z _ ↦ z }
  refine ⟨C, fun heq ↦ ?_⟩
  let w : Fin 2 → Bool := fun i ↦ i.1 == 0
  have hcode_zero : isacBlockCodeInputPMF (by decide : 1 ≤ 2) C w = 0 := by
    dsimp only [isacBlockCodeInputPMF]
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr]; intro m
    have hne : w ≠ C.encoder m := fun h ↦ by
      have h0 := congrFun h ⟨0, by decide⟩; have h1 := congrFun h ⟨1, by decide⟩
      dsimp [w, C] at h0 h1; revert h0 h1; fin_cases m <;> decide
    simp [hne]
  have hemp_pos : ∀ b : Bool,
      isacBlockEmpiricalInputPMF (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) C b ≠ 0 := fun b ↦ by
    dsimp only [isacBlockEmpiricalInputPMF]
    rw [PMF.map_apply, tsum_fintype]
    let m_b : Fin 2 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    refine ne_of_gt (lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (⟨0, by decide⟩, m_b))))
    have hmatch : b = C.encoder m_b ⟨0, by decide⟩ := by cases b <;> rfl
    dsimp only [finPairUniformPMF]
    simp only [hmatch, ↓reduceIte, PMF.ofFintype_apply]
    exact ENNReal.inv_pos.mpr
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 2) (ENNReal.natCast_ne_top 2))
  have hpi_pos : PMF.pi (fun _ : Fin 2 ↦
      isacBlockEmpiricalInputPMF (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) C) w ≠ 0 := by
    rw [PMF.pi_apply]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hemp_pos (w i)
  exact hpi_pos (heq ▸ hcode_zero)

/-- **Polyanskiy–Poor–Verdú Meta-Converse (Appendix A, eq. (50); \cite[Theorem 27]{Yuri2012})**:
For any $(n, \mathsf{M})$ ISAC block code `C` (`1 ≤ M`) with decoding error probability
`isacFeedbackErrorProb P_S W C.toFeedbackCode ≤ ε` and any auxiliary output distribution `Q_Y`,
$$\beta_{1-\epsilon}(P_{M Y^n}, Q_{M Y^n}) \le \frac{1}{\mathsf{M}}.$$ -/
theorem hypothesisTestBeta_code_le_inv_card [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (C : ISACBlockCode X Y Z S_hat n M) (Q_Y : PMF (Fin n → Y)) {ε : ℝ}
    (herr : isacFeedbackErrorProb P_S W C.toFeedbackCode ≤ ε) :
    hypothesisTestBeta (1 - ε) (isacCodeJointPMF hM P_S W C) (isacAuxJointPMF hM Q_Y) ≤
      1 / (M : ℝ) := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let T : Fin M × (Fin n → Y) → ℝ := fun z ↦ if C.decoder z.2 = z.1 then 1 else 0
  have hT_test : IsRandomizedTest T := fun z ↦ by
    dsimp [T]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hT_Q : (∑ z, (isacAuxJointPMF hM Q_Y z).toReal * T z) = 1 / (M : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hy : ∀ y, (∑ m, (isacAuxJointPMF hM Q_Y (m, y)).toReal * T (m, y)) =
        (Q_Y y).toReal / (M : ℝ) := fun y ↦ by
      simp_rw [toReal_isacAuxJointPMF_apply, T, mul_ite, mul_one, mul_zero]; simp
    simp_rw [hy, ← Finset.sum_div, Q_Y.sum_toReal_eq_one]
  have hT_P : 1 - ε ≤ ∑ z, (isacCodeJointPMF hM P_S W C z).toReal * T z := by
    have herr' : avgBlockError (isacForwardChannel P_S W) C.toChannelBlockCode ≤ ε := by
      rwa [← isacFeedbackErrorProb_toFeedbackCode]
    have hsum_P : (∑ z, (isacCodeJointPMF hM P_S W C z).toReal * T z) =
        1 - avgBlockError (isacForwardChannel P_S W) C.toChannelBlockCode := by
      rw [Fintype.sum_prod_type, avgBlockError_def]
      let p (m : Fin M) := dmcExtend n (isacForwardChannel P_S W) (C.encoder m)
      have hm : ∀ m, (∑ y, (isacCodeJointPMF hM P_S W C (m, y)).toReal * T (m, y)) =
          (1 - codeWordError (isacForwardChannel P_S W) C.toChannelBlockCode m) / (M : ℝ) :=
        fun m ↦ by
          simp_rw [toReal_isacCodeJointPMF_apply, T, div_mul_eq_mul_div]
          rw [← Finset.sum_div]; congr 1
          rw [codeWordError_def, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
          refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans (p m).sum_toReal_eq_one
          change (p m y).toReal * (if C.decoder y = m then 1 else 0) +
            (if C.decoder y ≠ m then (p m y).toReal else 0) = (p m y).toReal
          by_cases hdec : C.decoder y = m <;> simp [hdec]
      simp_rw [hm]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self hM_pos.ne']
    linarith
  exact (hypothesisTestBeta_le_of_test _ _ hT_test hT_P).trans_eq hT_Q

/-- **Logarithmic form of the Polyanskiy–Poor–Verdú meta-converse (Appendix A, eq. (50))**:
Whenever $0 < \beta_{1-\epsilon}(P_{M Y^n}, Q_{M Y^n})$,
$$\log_2 \mathsf{M} \le -\log_2 \beta_{1-\epsilon}(P_{M Y^n}, Q_{M Y^n}).$$ -/
theorem logb_card_le_neg_logb_hypothesisTestBeta [Fintype S] [Fintype Y] [Fintype Z] {n M : ℕ}
    (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (C : ISACBlockCode X Y Z S_hat n M) (Q_Y : PMF (Fin n → Y)) {ε : ℝ}
    (herr : isacFeedbackErrorProb P_S W C.toFeedbackCode ≤ ε)
    (hβ_pos : 0 < hypothesisTestBeta (1 - ε) (isacCodeJointPMF hM P_S W C)
      (isacAuxJointPMF hM Q_Y)) :
    Real.logb 2 (M : ℝ) ≤ -Real.logb 2 (hypothesisTestBeta (1 - ε)
      (isacCodeJointPMF hM P_S W C) (isacAuxJointPMF hM Q_Y)) := by
  have hlog := Real.logb_le_logb_of_le one_lt_two hβ_pos
    (hypothesisTestBeta_code_le_inv_card hM P_S W C Q_Y herr)
  rw [one_div, Real.logb_inv] at hlog; linarith

/-- **Random-codebook meta-converse on $(P_{XY}^{\otimes n}, P_X^{\otimes n} \times
P_Y^{\otimes n})$ (Appendix A, eqs. (47)–(50))**:
For any i.i.d.\ random-codebook ensemble $\mathcal{C} \sim (P_X^{\otimes n})^{\otimes \mathsf{M}}$
(`1 ≤ M`) equipped with a family of block codes `C c` (`(C c).encoder = c`) whose ensemble-average
decoding error probability is at most `ε`, the randomized hypothesis test averaging the decoding
indicator over the remaining $\mathsf{M} - 1$ codewords achieves detection probability at least
$1 - \epsilon$ under $P_{XY}^{\otimes n}$ and type-II error $1 / \mathsf{M}$ under any auxiliary
product law $P_X^{\otimes n} \times Q_{Y^n}$, so
$$\beta_{1-\epsilon}(P_{XY}^{\otimes n}, P_X^{\otimes n} \times Q_{Y^n}) \le
\frac{1}{\mathsf{M}}.$$ -/
theorem hypothesisTestBeta_randomCodebook_le_inv_card [Fintype X] [Fintype S] [Fintype Y]
    [Fintype Z] {n M : ℕ} (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) (Q_Y : PMF (Fin n → Y))
    (C : (Fin M → (Fin n → X)) → ISACBlockCode X Y Z S_hat n M)
    (henc : ∀ c, (C c).encoder = c) {ε : ℝ}
    (herr :
      (∑ c : Fin M → (Fin n → X),
        ((PMF.pi fun _ : Fin M ↦ PMF.pi fun _ : Fin n ↦ P_X) c).toReal *
          isacFeedbackErrorProb P_S W (C c).toFeedbackCode) ≤ ε) :
    hypothesisTestBeta (1 - ε)
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X) (dmcExtend n (isacForwardChannel P_S W)))
      ((PMF.pi fun _ : Fin n ↦ P_X).bind fun x ↦ Q_Y.map fun y ↦ (x, y)) ≤
      1 / (M : ℝ) := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let Wf := isacForwardChannel P_S W
  let pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ P_X
  let codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ pₙ
  let restPMF (m : Fin M) : PMF ({j : Fin M // j ≠ m} → (Fin n → X)) :=
    PMF.pi fun _ : {j : Fin M // j ≠ m} ↦ pₙ
  let eqv (m : Fin M) := (Equiv.piSplitAt m (fun _ : Fin M ↦ (Fin n → X))).symm
  let ind (c : Fin M → (Fin n → X)) (m : Fin M) (y : Fin n → Y) : ℝ :=
    if (C c).decoder y = m then 1 else 0
  let T : (Fin n → X) × (Fin n → Y) → ℝ := fun z ↦
    (∑ m : Fin M,
      ∑ rest : {j : Fin M // j ≠ m} → (Fin n → X),
        (restPMF m rest).toReal * ind (eqv m (z.1, rest)) m z.2) / (M : ℝ)
  have hT_test : IsRandomizedTest T := fun z ↦ by
    refine ⟨div_nonneg (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun rest _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by dsimp [ind]; split_ifs <;> norm_num)) hM_pos.le, ?_⟩
    rw [div_le_one hM_pos]
    have hm_le : ∀ m : Fin M,
        (∑ rest, (restPMF m rest).toReal * ind (eqv m (z.1, rest)) m z.2) ≤ 1 := fun m ↦
      (Finset.sum_le_sum fun rest _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by dsimp [ind]; split_ifs <;> norm_num)).trans_eq (restPMF m).sum_toReal_eq_one
    refine (Finset.sum_le_sum fun m _ ↦ hm_le m).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  let P_XY : PMF ((Fin n → X) × (Fin n → Y)) := channelJointPMF pₙ (dmcExtend n Wf)
  let Q_XY : PMF ((Fin n → X) × (Fin n → Y)) := pₙ.bind fun x ↦ Q_Y.map fun y ↦ (x, y)
  have hQ_apply : ∀ (x : Fin n → X) (y : Fin n → Y),
      (Q_XY (x, y)).toReal = (pₙ x).toReal * (Q_Y y).toReal := fun x y ↦ by
    have hval : Q_XY (x, y) = pₙ x * Q_Y y := by
      rw [show Q_XY = _ from rfl, PMF.bind_apply, tsum_eq_single x]
      · rw [PMF.map_apply, tsum_eq_single y]; · simp
        intro y' hy'; simp [hy'.symm]
      · intro x' hx'; refine mul_eq_zero_of_right _ ?_
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr]; intro y'; simp [hx'.symm]
    rw [hval, ENNReal.toReal_mul]
  have hreidx : ∀ (m : Fin M) (G : (Fin M → (Fin n → X)) → ℝ),
      (∑ x : Fin n → X, ∑ rest : {j : Fin M // j ≠ m} → (Fin n → X),
        (pₙ x).toReal * (restPMF m rest).toReal * G (eqv m (x, rest))) =
      ∑ c : Fin M → (Fin n → X), (codePMF c).toReal * G c := fun m G ↦ by
    rw [← (eqv m).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun rest _ ↦ ?_
    rw [show codePMF (eqv m (x, rest)) = _ from rfl, piSplit_toReal pₙ m x rest]
  have hT_Q : (∑ z : (Fin n → X) × (Fin n → Y), (Q_XY z).toReal * T z) = 1 / (M : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hy : ∀ y : Fin n → Y,
        (∑ x : Fin n → X, (Q_XY (x, y)).toReal * T (x, y)) = (Q_Y y).toReal / (M : ℝ) := fun y ↦ by
      simp_rw [hQ_apply, T, mul_div_assoc', ← Finset.sum_div]; congr 1
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hm : ∀ m : Fin M,
          (∑ x : Fin n → X, ∑ rest : {j : Fin M // j ≠ m} → (Fin n → X),
            (pₙ x).toReal * (Q_Y y).toReal *
              ((restPMF m rest).toReal * ind (eqv m (x, rest)) m y)) =
          (Q_Y y).toReal * ∑ c : Fin M → (Fin n → X), (codePMF c).toReal * ind c m y := fun m ↦ by
        rw [← hreidx m (fun c ↦ ind c m y), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun rest _ ↦ by ring
      simp_rw [hm, ← Finset.mul_sum]; rw [Finset.sum_comm]
      have hc : ∀ c : Fin M → (Fin n → X),
          (∑ m : Fin M, (codePMF c).toReal * ind c m y) = (codePMF c).toReal := fun c ↦ by
        rw [← Finset.mul_sum]; simp [ind]
      simp_rw [hc, codePMF.sum_toReal_eq_one, mul_one]
    simp_rw [hy, ← Finset.sum_div, Q_Y.sum_toReal_eq_one]
  have hT_P : 1 - ε ≤ ∑ z : (Fin n → X) × (Fin n → Y), (P_XY z).toReal * T z := by
    have hsum_P : (∑ z : (Fin n → X) × (Fin n → Y), (P_XY z).toReal * T z) =
        1 - ∑ c : Fin M → (Fin n → X),
          (codePMF c).toReal * isacFeedbackErrorProb P_S W (C c).toFeedbackCode := by
      rw [Fintype.sum_prod_type]
      simp_rw [show ∀ x y, (P_XY (x, y)).toReal =
          (pₙ x).toReal * (dmcExtend n Wf x y).toReal from fun x y ↦ by
        change (channelJointPMF pₙ (dmcExtend n Wf) (x, y)).toReal = _
        rw [channelJointPMF_apply, ENNReal.toReal_mul]]
      simp_rw [T, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      have hswap : ∀ x : Fin n → X,
          (∑ y : Fin n → Y, ∑ m : Fin M, ∑ rest : {j : Fin M // j ≠ m} → (Fin n → X),
            (pₙ x).toReal * (dmcExtend n Wf x y).toReal *
              ((restPMF m rest).toReal * ind (eqv m (x, rest)) m y)) =
          ∑ m : Fin M, ∑ x_y : {j : Fin M // j ≠ m} → (Fin n → X),
            (pₙ x).toReal * (restPMF m x_y).toReal *
              ∑ y : Fin n → Y, (dmcExtend n Wf x y).toReal * ind (eqv m (x, x_y)) m y := fun x ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rest _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [hswap]; rw [Finset.sum_comm]
      have hm : ∀ m : Fin M,
          (∑ x : Fin n → X, ∑ rest : {j : Fin M // j ≠ m} → (Fin n → X),
            (pₙ x).toReal * (restPMF m rest).toReal *
              ∑ y : Fin n → Y, (dmcExtend n Wf x y).toReal * ind (eqv m (x, rest)) m y) =
          ∑ c : Fin M → (Fin n → X),
            (codePMF c).toReal * (1 - codeWordError Wf (C c).toChannelBlockCode m) := fun m ↦ by
        refine (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun rest _ ↦ ?_).trans <|
          (hreidx m (fun c ↦ ∑ y, (dmcExtend n Wf (c m) y).toReal * ind c m y)).trans <|
          Finset.sum_congr rfl fun c _ ↦ congrArg ((codePMF c).toReal * ·) ?_
        · have hxm : eqv m (x, rest) m = x := by simp [eqv]
          rw [show dmcExtend n Wf x = dmcExtend n Wf (eqv m (x, rest) m) by rw [hxm]]
        · rw [codeWordError_def, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
          have henc_c : (C c).toChannelBlockCode.encoder m = c m := by
            change (C c).encoder m = c m; rw [henc c]
          rw [henc_c]
          refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans (dmcExtend n Wf (c m)).sum_toReal_eq_one
          dsimp [ind]
          change (dmcExtend n Wf (c m) y).toReal * (if (C c).decoder y = m then 1 else 0) +
            (if (C c).decoder y ≠ m then (dmcExtend n Wf (c m) y).toReal else 0) = _
          by_cases hdec : (C c).decoder y = m <;> simp [hdec]
      simp_rw [hm]; rw [Finset.sum_comm, Finset.sum_div]
      have hc : ∀ c : Fin M → (Fin n → X),
          (∑ m : Fin M, (codePMF c).toReal * (1 - codeWordError Wf (C c).toChannelBlockCode m)) /
            (M : ℝ) =
          (codePMF c).toReal -
            (codePMF c).toReal * isacFeedbackErrorProb P_S W (C c).toFeedbackCode := fun c ↦ by
        rw [isacFeedbackErrorProb_toFeedbackCode, avgBlockError_def, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, mul_sub, sub_div, mul_div_cancel_right₀ _ hM_pos.ne',
          mul_div_assoc]
      simp_rw [hc, Finset.sum_sub_distrib, codePMF.sum_toReal_eq_one]
    linarith
  exact (hypothesisTestBeta_le_of_test _ _ hT_test hT_P).trans_eq hT_Q

/-- **Quantitative i.i.d.\ Berry–Esseen upper-tail inequality for `isacBlockInfoDensity`
(Appendix A, eq. (47))**:
For `1 ≤ n`, positive channel dispersion `0 < isacInfoVariance P_S W P_X`, and any threshold
`γ : ℝ`,
$$\left|\Pr_{P_{XY}^{\otimes n}}[i(X^n; Y^n) \ge \gamma] -
\mathbb{Q}\left(\frac{\gamma - n I(X; Y)}{\sqrt{n \mathsf{V}}}\right)\right| \le
\frac{27\, \mathsf{T}}{\sqrt{n \mathsf{V}^3}}.$$ -/
theorem abs_isacBlockInfoDensity_ge_prob_sub_gaussianQ_le [Fintype X] [Fintype Y] {n : ℕ}
    (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    (hV : 0 < isacInfoVariance P_S W P_X) (γ : ℝ) :
    let I := isacMutualInfo P_S W P_X
    let V := isacInfoVariance P_S W P_X
    let T := isacInfoThirdMoment P_S W P_X
    |(∑ z : (Fin n → X) × (Fin n → Y),
        if γ ≤ isacBlockInfoDensity n P_S W P_X z.1 z.2 then
          (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
            (dmcExtend n (isacForwardChannel P_S W)) z).toReal
        else 0) -
      gaussianQ ((γ - (n : ℝ) * I) / √((n : ℝ) * V))| ≤
      27 * T / √((n : ℝ) * V ^ 3) := by
  intro I V T
  let J : PMF (X × Y) := channelJointPMF P_X (isacForwardChannel P_S W)
  let g : X × Y → ℝ := fun z ↦ I - isacInfoDensity P_S W P_X z.1 z.2
  have hg_mean : ∑ z : X × Y, (J z).toReal * g z = 0 := by
    dsimp [g, J, I]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      isacInfoDensity_def, sum_channelJointPMF_mul_channelInfoDensity,
      (channelJointPMF P_X (isacForwardChannel P_S W)).sum_toReal_eq_one, one_mul,
      isacMutualInfo_def, sub_self]
  have hg_var : (∑ z : X × Y, (J z).toReal * (g z) ^ 2) = V := by
    dsimp [g, J, V, I]
    rw [isacInfoVariance_def, channelInfoVariance_def]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [isacInfoDensity_def, isacMutualInfo_def]; ring
  have hg_third : (∑ z : X × Y, (J z).toReal * |g z| ^ 3) = T := by
    dsimp [g, J, T, I]
    rw [isacInfoThirdMoment_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [channelJointPMF_apply, ENNReal.toReal_mul, abs_sub_comm]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √((n : ℝ) * V) := Real.sqrt_pos.mpr (mul_pos hn_pos hV)
  set x : ℝ := -((γ - (n : ℝ) * I) / √((n : ℝ) * V))
  have hbe := abs_sum_pi_le_sub_cdf_gaussianReal_le hn J hg_mean hg_var hg_third hV x
  have hQ : cdf (gaussianReal 0 1) x = gaussianQ ((γ - (n : ℝ) * I) / √((n : ℝ) * V)) := by
    dsimp [x]; rw [← gaussianQ_eq_cdf_neg]
  let eqv : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
    { toFun := fun z i ↦ (z.1 i, z.2 i)
      invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_eq :
      (∑ z : (Fin n → X) × (Fin n → Y),
        if γ ≤ isacBlockInfoDensity n P_S W P_X z.1 z.2 then
          (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
            (dmcExtend n (isacForwardChannel P_S W)) z).toReal
        else 0) =
      ∑ w : Fin n → X × Y,
        if (√((n : ℝ) * V))⁻¹ * (∑ i : Fin n, g (w i)) ≤ x then
          (PMF.pi (fun _ : Fin n ↦ J) w).toReal
        else 0 := by
    rw [← eqv.symm.sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hJ_eq :
        (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
          (dmcExtend n (isacForwardChannel P_S W)) (eqv.symm w)).toReal =
        (PMF.pi (fun _ : Fin n ↦ J) w).toReal := by
      rw [channelJointPMF_pi_dmcExtend_apply]; rfl
    have hsum_g : (∑ i : Fin n, g (w i)) =
        (n : ℝ) * I - isacBlockInfoDensity n P_S W P_X (eqv.symm w).1 (eqv.symm w).2 := by
      dsimp [g, eqv]
      rw [isacBlockInfoDensity_eq_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul_x : √((n : ℝ) * V) * x = -(γ - (n : ℝ) * I) := by
      dsimp [x]; rw [mul_neg, mul_div_cancel₀ _ hsqrt_pos.ne']
    have hcond : (γ ≤ isacBlockInfoDensity n P_S W P_X (eqv.symm w).1 (eqv.symm w).2) ↔
        ((√((n : ℝ) * V))⁻¹ * (∑ i : Fin n, g (w i)) ≤ x) := by
      rw [hsum_g, inv_mul_le_iff₀ hsqrt_pos, hmul_x]
      constructor <;> intro h <;> linarith
    rw [hJ_eq]; simp only [hcond]
  rw [hsum_eq, ← hQ]
  exact hbe

private lemma neg_logb_delta_div_rpow_sqrt_eq {n : ℕ} (hn : 1 ≤ n) {I V : ℝ} (hV : 0 ≤ V)
    (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (β : ℝ) :
    let γ_n := (2 : ℝ) ^ ((n : ℝ) * I + √((n : ℝ) * V) * gaussianQInv (1 - (ε + β)))
    (-Real.logb 2 (δ / (γ_n * √(n : ℝ)))) / (n : ℝ) =
      I - √(V / (n : ℝ)) * gaussianQInv (ε + β) +
        Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ) := by
  intro γ_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hγ_pos : 0 < γ_n := Real.rpow_pos_of_pos zero_lt_two _
  rw [Real.logb_div hδ.ne' (mul_pos hγ_pos hsqrt_n_pos).ne',
    Real.logb_mul hγ_pos.ne' hsqrt_n_pos.ne']
  have hlog_γ : Real.logb 2 γ_n =
      (n : ℝ) * I + √((n : ℝ) * V) * gaussianQInv (1 - (ε + β)) := by
    dsimp [γ_n]
    rw [Real.logb, Real.log_rpow zero_lt_two,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hlog_sqrtn : Real.logb 2 (√(n : ℝ)) = Real.logb 2 (n : ℝ) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.logb, Real.logb, Real.log_rpow hn_pos]; ring
  rw [hlog_γ, hlog_sqrtn, gaussianQInv_one_sub (ε + β)]
  calc -(Real.logb 2 δ - (((n : ℝ) * I + √((n : ℝ) * V) *
        -gaussianQInv (ε + β)) + Real.logb 2 (n : ℝ) / 2)) / (n : ℝ)
      = ((n : ℝ) * I) / (n : ℝ) - (√((n : ℝ) * V) / (n : ℝ)) * gaussianQInv (ε + β) +
          Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ) := by ring
    _ = I - √(V / (n : ℝ)) * gaussianQInv (ε + β) +
          Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ) := by
        rw [mul_div_cancel_left₀ I hn_pos.ne', sqrt_mul_div_self_eq_sqrt_div hV hn_pos]

/-- **Algebraic derivation of the converse rate bound (Appendix A, eqs. (46), (49)–(51))**:
For $\gamma_n = 2^{n I(X; Y) + \sqrt{n \mathsf{V}}\, \mathbb{Q}^{-1}(1 - \epsilon - \beta_l)}$ with
`1 ≤ n` and `0 < δ`,
$$\frac{-\log_2\left(\frac{\delta}{\gamma_n \sqrt{n}}\right)}{n} =
\mathrm{converseRateBound}\ P_S\ W\ P_X\ n\ \epsilon\ \delta.$$ -/
theorem neg_logb_delta_div_gamma_sqrt_eq_converseRateBound [Fintype X] [Fintype Y] {n : ℕ}
    (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X) (ε : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hV : 0 ≤ isacInfoVariance P_S W P_X) :
    let I := isacMutualInfo P_S W P_X
    let V := isacInfoVariance P_S W P_X
    let T := isacInfoThirdMoment P_S W P_X
    let α_n := 1 - (ε + betaLower n δ V T)
    let γ_n := (2 : ℝ) ^ ((n : ℝ) * I + √((n : ℝ) * V) * gaussianQInv α_n)
    (-Real.logb 2 (δ / (γ_n * √(n : ℝ)))) / (n : ℝ) =
      converseRateBound P_S W P_X n ε δ := by
  rw [converseRateBound_def]
  exact neg_logb_delta_div_rpow_sqrt_eq hn hV ε hδ _

/-- Lower Berry–Esseen remainder $\beta_{l, 27} := \frac{27\, \mathsf{T}}{\sqrt{n \mathsf{V}^3}} +
\frac{\delta}{\sqrt{n}}$ with the proved Berry–Esseen constant `27` from
`PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate`. -/
def betaLowerBerryEsseen (n : ℕ) (δ V T : ℝ) : ℝ :=
  27 * T / √((n : ℝ) * V ^ 3) + δ / √(n : ℝ)

/-- Definitional unfolding of `betaLowerBerryEsseen`. -/
lemma betaLowerBerryEsseen_def (n : ℕ) (δ V T : ℝ) :
    betaLowerBerryEsseen n δ V T = 27 * T / √((n : ℝ) * V ^ 3) + δ / √(n : ℝ) := by rfl

/-- Finite-blocklength converse rate bound
$I(X; Y) - \sqrt{\frac{\mathsf{V}}{n}}\, \mathbb{Q}^{-1}(\epsilon + \beta_{l, 27}) +
\frac{\log_2 n}{2n} - \frac{\log_2 \delta}{n}$ with the proved Berry–Esseen remainder
`betaLowerBerryEsseen`. -/
def converseRateBoundBerryEsseen [Fintype X] [Fintype Y] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) (n : ℕ) (ε δ : ℝ) : ℝ :=
  let I := isacMutualInfo P_S W P_X
  let V := isacInfoVariance P_S W P_X
  let T := isacInfoThirdMoment P_S W P_X
  I - √(V / (n : ℝ)) * gaussianQInv (ε + betaLowerBerryEsseen n δ V T) +
    Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ)

/-- Definitional unfolding of `converseRateBoundBerryEsseen`. -/
lemma converseRateBoundBerryEsseen_def [Fintype X] [Fintype Y] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) (n : ℕ) (ε δ : ℝ) :
    converseRateBoundBerryEsseen P_S W P_X n ε δ =
      isacMutualInfo P_S W P_X -
        √(isacInfoVariance P_S W P_X / (n : ℝ)) *
          gaussianQInv (ε + betaLowerBerryEsseen n δ (isacInfoVariance P_S W P_X)
            (isacInfoThirdMoment P_S W P_X)) +
        Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ) := by rfl

/-- **Hypothesis-testing converse step for Theorem 2 (`\label{th2}`, Appendix A, eqs. (45)–(51))**:
For `1 ≤ n`, any input distribution `P_X` with positive channel dispersion
`0 < isacInfoVariance P_S W P_X`, any error level `0 ≤ ε`, and any `0 < δ` such that
`ε + betaLowerBerryEsseen n δ V T ∈ (0, 1)`, the binary hypothesis-testing error between the
i.i.d.\ joint law $P_{XY}^{\otimes n}$ and the product law $P_X^{\otimes n} \times P_Y^{\otimes n}$
satisfies $\beta_{1-\epsilon}(P_{XY}^{\otimes n}, P_X^{\otimes n} \times P_Y^{\otimes n}) \ge
\frac{\delta}{\gamma_n \sqrt{n}}$, and consequently every message size `M` with
$\beta_{1-\epsilon} \le 1 / \mathsf{M}$ satisfies
$$\frac{\log_2 \mathsf{M}}{n} \le \mathrm{converseRateBoundBerryEsseen}\ P_S\ W\ P_X\ n\ \epsilon\
\delta.$$ -/
theorem rate_le_converseRateBoundBerryEsseen_of_hypothesisTestBeta [Fintype X] [Fintype Y]
    {n M : ℕ} (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    (hV : 0 < isacInfoVariance P_S W P_X) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hδ : 0 < δ)
    (hβl : ε + betaLowerBerryEsseen n δ (isacInfoVariance P_S W P_X)
      (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1)
    (hmeta : hypothesisTestBeta (1 - ε)
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X) (dmcExtend n (isacForwardChannel P_S W)))
      ((PMF.pi fun _ : Fin n ↦ P_X).bind fun x ↦
        (PMF.pi fun _ : Fin n ↦ channelOutputPMF P_X (isacForwardChannel P_S W)).map
          fun y ↦ (x, y)) ≤ 1 / (M : ℝ)) :
    Real.logb 2 (M : ℝ) / (n : ℝ) ≤ converseRateBoundBerryEsseen P_S W P_X n ε δ := by
  let I := isacMutualInfo P_S W P_X; let V := isacInfoVariance P_S W P_X
  let T := isacInfoThirdMoment P_S W P_X; let Wf := isacForwardChannel P_S W
  let P_XY : PMF ((Fin n → X) × (Fin n → Y)) :=
    channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X) (dmcExtend n Wf)
  let Q_XY : PMF ((Fin n → X) × (Fin n → Y)) :=
    (PMF.pi fun _ : Fin n ↦ P_X).bind fun x ↦
      (PMF.pi fun _ : Fin n ↦ channelOutputPMF P_X Wf).map fun y ↦ (x, y)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_nV_pos : (0 : ℝ) < √((n : ℝ) * V) := Real.sqrt_pos.mpr (mul_pos hn_pos hV)
  let α_n : ℝ := 1 - (ε + betaLowerBerryEsseen n δ V T)
  have hα_n_mem : α_n ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hβl.2], by linarith [hβl.1]⟩
  let log_γ : ℝ := (n : ℝ) * I + √((n : ℝ) * V) * gaussianQInv α_n
  let γ_n : ℝ := (2 : ℝ) ^ log_γ
  have hγ_pos : 0 < γ_n := Real.rpow_pos_of_pos zero_lt_two _
  have hnp := div_sub_tail_le_hypothesisTestBeta (by linarith : 1 - ε ≤ 1) P_XY Q_XY hγ_pos
  have hQ_apply : ∀ z : (Fin n → X) × (Fin n → Y),
      (Q_XY z).toReal = (PMF.pi (fun _ : Fin n ↦ P_X) z.1).toReal *
        (PMF.pi (fun _ : Fin n ↦ channelOutputPMF P_X Wf) z.2).toReal := fun ⟨x, y⟩ ↦ by
    classical
    have hval : Q_XY (x, y) = PMF.pi (fun _ : Fin n ↦ P_X) x *
        PMF.pi (fun _ : Fin n ↦ channelOutputPMF P_X Wf) y := by
      rw [show Q_XY = _ from rfl, PMF.bind_apply, tsum_eq_single x]
      · rw [PMF.map_apply, tsum_eq_single y]; · simp
        intro y' hy'; simp [hy'.symm]
      · intro x' hx'; refine mul_eq_zero_of_right _ ?_
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr]; intro y'; simp [hx'.symm]
    rw [hval, ENNReal.toReal_mul]
  have hlr_le_info :
      (∑ z : (Fin n → X) × (Fin n → Y),
        if γ_n * (Q_XY z).toReal ≤ (P_XY z).toReal then (P_XY z).toReal else 0) ≤
      ∑ z : (Fin n → X) × (Fin n → Y),
        if log_γ ≤ isacBlockInfoDensity n P_S W P_X z.1 z.2 then (P_XY z).toReal else 0 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
    by_cases hlr : γ_n * (Q_XY (x, y)).toReal ≤ (P_XY (x, y)).toReal
    · simp only [hlr, ↓reduceIte]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P_XY (x, y))) with hP0 | hP_pos
      · rw [← hP0]; split_ifs <;> exact le_rfl
      · obtain ⟨hpx_pos, _, hqn_pos, hbid_eq⟩ :=
          isacBlockInfoDensity_eq_logb_ratio n P_S W P_X x y hP_pos
        have hP_eq : (P_XY (x, y)).toReal =
            (PMF.pi (fun _ : Fin n ↦ P_X) x).toReal * (dmcExtend n Wf x y).toReal := by
          change (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X) (dmcExtend n Wf) (x, y)).toReal = _
          rw [channelJointPMF_apply, ENNReal.toReal_mul]
        rw [hQ_apply, hP_eq] at hlr
        have hlr' : γ_n * (PMF.pi (fun _ : Fin n ↦ channelOutputPMF P_X Wf) y).toReal ≤
            (dmcExtend n Wf x y).toReal := le_of_mul_le_mul_left (by linarith) hpx_pos
        have hratio_ge : γ_n ≤ (dmcExtend n Wf x y).toReal /
            (PMF.pi (fun _ : Fin n ↦ channelOutputPMF P_X Wf) y).toReal :=
          (le_div_iff₀ hqn_pos).mpr hlr'
        have hbid_ge : log_γ ≤ isacBlockInfoDensity n P_S W P_X x y := by
          rw [hbid_eq, Real.logb, le_div_iff₀ hlog2]
          have hlog := Real.log_le_log hγ_pos hratio_ge
          have hlog_γ_eq : Real.log γ_n = log_γ * Real.log 2 := Real.log_rpow zero_lt_two log_γ
          linarith
        simp only [hbid_ge, ↓reduceIte]; exact le_rfl
    · simp only [hlr, ↓reduceIte]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hbe := (abs_le.mp
    (abs_isacBlockInfoDensity_ge_prob_sub_gaussianQ_le hn P_S W P_X hV log_γ)).2
  have harg : (log_γ - (n : ℝ) * I) / √((n : ℝ) * V) = gaussianQInv α_n := by
    dsimp [log_γ]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hsqrt_nV_pos.ne']
  rw [harg, gaussianQ_gaussianQInv hα_n_mem] at hbe
  have htail_le :
      (∑ z : (Fin n → X) × (Fin n → Y),
        if γ_n * (Q_XY z).toReal ≤ (P_XY z).toReal then (P_XY z).toReal else 0) ≤
      (1 - ε) - δ / √(n : ℝ) := by
    have hbe' :
        (∑ z : (Fin n → X) × (Fin n → Y),
          if log_γ ≤ isacBlockInfoDensity n P_S W P_X z.1 z.2 then (P_XY z).toReal else 0) ≤
        27 * T / √((n : ℝ) * V ^ 3) + α_n := sub_le_iff_le_add.mp hbe
    refine hlr_le_info.trans (hbe'.trans_eq ?_)
    dsimp [α_n]; rw [betaLowerBerryEsseen_def]; ring
  have hβ_ge : δ / (γ_n * √(n : ℝ)) ≤ hypothesisTestBeta (1 - ε) P_XY Q_XY := by
    refine (?_ : δ / (γ_n * √(n : ℝ)) ≤
      ((1 - ε) - ∑ z : (Fin n → X) × (Fin n → Y),
        if γ_n * (Q_XY z).toReal ≤ (P_XY z).toReal then (P_XY z).toReal else 0) / γ_n).trans hnp
    rw [mul_comm γ_n, ← div_div]; exact div_le_div_of_nonneg_right (by linarith) hγ_pos.le
  have hlow_pos : 0 < δ / (γ_n * √(n : ℝ)) := div_pos hδ (mul_pos hγ_pos hsqrt_n_pos)
  have hlog := Real.logb_le_logb_of_le one_lt_two hlow_pos (hβ_ge.trans hmeta)
  rw [one_div, Real.logb_inv] at hlog
  have hlogM : Real.logb 2 (M : ℝ) / (n : ℝ) ≤ -Real.logb 2 (δ / (γ_n * √(n : ℝ))) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn_pos.le
  exact hlogM.trans_eq (neg_logb_delta_div_rpow_sqrt_eq hn hV.le ε hδ _)

/-- **Theorem 2 Finite-Blocklength ISAC Converse (`\label{th2}`, Appendix A)**:
For any blocklength `1 ≤ n`, message count `1 ≤ M`, single-letter input distribution `P_X` with
positive dispersion `0 < isacInfoVariance P_S W P_X`, distortion level `D`, error level `0 ≤ ε`,
and `0 < δ` with `ε + betaLowerBerryEsseen n δ V T ∈ (0, 1)`, if a family of ISAC block codes
`C c` on the i.i.d.\ random-codebook ensemble $\mathcal{C} \sim (P_X^{\otimes n})^{\otimes
\mathsf{M}}$ (`(C c).encoder = c`) achieves ensemble-average decoding error probability at most `ε`
and ensemble-average state estimation distortion at most `D`, then `P_X` satisfies the single-letter
distortion constraint `\eqref{eq:D}` (`expectedSymbolwiseDistortion P_S W d P_X ≤ D`) and the rate
satisfies the converse bound `\eqref{eq:Rl}`:
$$\frac{\log_2 \mathsf{M}}{n} \le \mathrm{converseRateBoundBerryEsseen}\ P_S\ W\ P_X\ n\ \epsilon\
\delta.$$ -/
theorem rate_le_converseRateBoundBerryEsseen [Fintype X] [Fintype S] [Fintype Y] [Fintype Z]
    [Fintype S_hat] [Nonempty S_hat] {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (P_X : PMF X)
    (hV : 0 < isacInfoVariance P_S W P_X)
    (C : (Fin M → (Fin n → X)) → ISACBlockCode X Y Z S_hat n M)
    (henc : ∀ c, (C c).encoder = c) {D ε δ : ℝ} (hε0 : 0 ≤ ε) (hδ : 0 < δ)
    (hβl : ε + betaLowerBerryEsseen n δ (isacInfoVariance P_S W P_X)
      (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1)
    (herr :
      (∑ c : Fin M → (Fin n → X),
        ((PMF.pi fun _ : Fin M ↦ PMF.pi fun _ : Fin n ↦ P_X) c).toReal *
          isacFeedbackErrorProb P_S W (C c).toFeedbackCode) ≤ ε)
    (hdist :
      (∑ c : Fin M → (Fin n → X),
        ((PMF.pi fun _ : Fin M ↦ PMF.pi fun _ : Fin n ↦ P_X) c).toReal *
          isacFeedbackDistortion P_S W d (C c).toFeedbackCode) ≤ D) :
    expectedSymbolwiseDistortion P_S W d P_X ≤ D ∧
      Real.logb 2 (M : ℝ) / (n : ℝ) ≤ converseRateBoundBerryEsseen P_S W P_X n ε δ := by
  refine ⟨?_, rate_le_converseRateBoundBerryEsseen_of_hypothesisTestBeta hn P_S W P_X hV hε0 hδ hβl
    (hypothesisTestBeta_randomCodebook_le_inv_card hM P_S W P_X
      (PMF.pi fun _ : Fin n ↦ channelOutputPMF P_X (isacForwardChannel P_S W)) C henc herr)⟩
  rw [← sum_randomCodebook_isacFeedbackDistortion_eq hn hM P_S W d P_X (fun c ↦ (C c).decoder)]
  refine (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans
    hdist
  have hsym :
      ({ encoder := c
         decoder := (C c).decoder
         estimator := symbolwiseBlockEstimator P_S W d } :
        ISACBlockCode X Y Z S_hat n M).toFeedbackCode =
      (C c).toFeedbackCode.withSymbolwiseEstimator P_S W d := by
    rw [ISACFeedbackCode.withSymbolwiseEstimator_def, ISACBlockCode.toFeedbackCode_def,
      ISACBlockCode.toFeedbackCode_def, henc c]
  rw [hsym]
  exact isacFeedbackDistortion_withSymbolwiseEstimator_le P_S W d (C c).toFeedbackCode

/-- **Counterexample to the verbatim universal `∀ δ > 0` quantifier in Theorem 2
and `\eqref{eq:R_conv}`**:
For any blocklength `1 ≤ n`, error level `0 < ε`, and any channel with
`ε + 0.7975 * T / √(n * V ^ 3) < 1`, there is **no** finite real number `R : ℝ` satisfying
`converseRateBound P_S W P_X n ε δ ≤ R` for all `δ > 0` (even restricting to `δ > 0` for which
`ε + betaLower n δ V T ∈ (0, 1)`), because `-log_2 δ / n → +∞` as `δ → 0+` while
`gaussianQInv (ε + betaLower n δ V T)` stays bounded above by `gaussianQInv ε`. -/
theorem not_forall_ge_converseRateBound [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε + 0.7975 * isacInfoThirdMoment P_S W P_X /
      √((n : ℝ) * isacInfoVariance P_S W P_X ^ 3) < 1) (R : ℝ) :
    ¬ (∀ δ > 0,
      ε + betaLower n δ (isacInfoVariance P_S W P_X) (isacInfoThirdMoment P_S W P_X) ∈
        Ioo (0 : ℝ) 1 → converseRateBound P_S W P_X n ε δ ≤ R) := by
  intro hall
  set I := isacMutualInfo P_S W P_X
  set V := isacInfoVariance P_S W P_X
  set T := isacInfoThirdMoment P_S W P_X
  set c0 := 0.7975 * T / √((n : ℝ) * V ^ 3)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc0_nn : 0 ≤ c0 :=
    div_nonneg (mul_nonneg (by norm_num) (isacInfoThirdMoment_nonneg P_S W P_X))
      (Real.sqrt_nonneg _)
  set δ1 : ℝ := (1 - (ε + c0)) * √(n : ℝ) / 2
  have hδ1_pos : 0 < δ1 := half_pos (mul_pos (by linarith) hsqrt_n_pos)
  set B : ℝ := I - √(V / (n : ℝ)) * gaussianQInv ε + Real.logb 2 (n : ℝ) / (2 * (n : ℝ))
  set K : ℝ := max 1 ((R - B + 1) * (n : ℝ))
  set δ : ℝ := min δ1 ((2 : ℝ) ^ (-K))
  have hδ_pos : 0 < δ := lt_min hδ1_pos (Real.rpow_pos_of_pos zero_lt_two _)
  have hδ_le1 : δ ≤ δ1 := min_le_left _ _
  have hδ_le2 : δ ≤ (2 : ℝ) ^ (-K) := min_le_right _ _
  have hβ_eq : betaLower n δ V T = c0 + δ / √(n : ℝ) := betaLower_def n δ V T
  have hβ_pos : 0 < betaLower n δ V T := by
    rw [hβ_eq]; exact add_pos_of_nonneg_of_pos hc0_nn (div_pos hδ_pos hsqrt_n_pos)
  have hβ_lt : ε + betaLower n δ V T < 1 := by
    rw [hβ_eq]
    have hdiv_le : δ / √(n : ℝ) ≤ (1 - (ε + c0)) / 2 := by
      refine (div_le_div_of_nonneg_right hδ_le1 hsqrt_n_pos.le).trans_eq ?_
      dsimp [δ1]; rw [mul_div_right_comm, mul_div_cancel_right₀ _ hsqrt_n_pos.ne']
    linarith
  have hmem : ε + betaLower n δ V T ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hβ_lt⟩
  have hε_mem : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  have hQ_le : gaussianQInv (ε + betaLower n δ V T) ≤ gaussianQInv ε :=
    (strictAntiOn_gaussianQInv hε_mem hmem (by linarith)).le
  have hlog_δ : Real.logb 2 δ ≤ -K := by
    refine (Real.logb_le_logb_of_le one_lt_two hδ_pos hδ_le2).trans_eq ?_
    rw [Real.logb, Real.log_rpow zero_lt_two,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hlog_div_le : Real.logb 2 δ / (n : ℝ) ≤ -(R - B + 1) := by
    have h1 : Real.logb 2 δ ≤ -((R - B + 1) * (n : ℝ)) :=
      hlog_δ.trans (neg_le_neg (le_max_right 1 _))
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  have hmul_le : √(V / (n : ℝ)) * gaussianQInv (ε + betaLower n δ V T) ≤
      √(V / (n : ℝ)) * gaussianQInv ε :=
    mul_le_mul_of_nonneg_left hQ_le (Real.sqrt_nonneg _)
  have hconv_eq : converseRateBound P_S W P_X n ε δ =
      I - √(V / (n : ℝ)) * gaussianQInv (ε + betaLower n δ V T) +
        Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) - Real.logb 2 δ / (n : ℝ) :=
    converseRateBound_def P_S W P_X n ε δ
  have hB_def : B = I - √(V / (n : ℝ)) * gaussianQInv ε +
      Real.logb 2 (n : ℝ) / (2 * (n : ℝ)) := rfl
  have hle_R := hall δ hδ_pos hmem
  linarith

end Converse

/-! ### Section IV Proposition 1: Second-order Taylor expansion of the coding rate -/

section SecondOrderExpansion

variable {X S Y Z : Type*}

/-- For $\mathsf{K} \ge 1 / 2$, the upper Berry–Esseen remainder $\beta_u(n)$ satisfies
$\beta_u(n) = O(1 / \sqrt{n})$ as $n \to \infty$ (Proposition 1, p. 2). -/
theorem isBigO_betaUpper_one_div_sqrt {K : ℝ} (hK : 1 / 2 ≤ K) (V T : ℝ) :
    (fun n : ℕ ↦ betaUpper n K V T) =O[atTop] (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
  have h1 : (fun n : ℕ ↦ 1 / (n : ℝ) ^ K) =O[atTop] (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hn_pos.le K)),
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), one_mul, Real.sqrt_eq_rpow]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
      (Real.rpow_le_rpow_of_exponent_le hn1 hK)
  have h2 : (fun n : ℕ ↦ 0.7975 * T / √((n : ℝ) * V ^ 3)) =O[atTop]
      (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
    refine IsBigO.of_bound |0.7975 * T / √(V ^ 3)| ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.sqrt_mul hn_pos.le, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hn_pos)),
      show 0.7975 * T / (√(n : ℝ) * √(V ^ 3)) =
        (0.7975 * T / √(V ^ 3)) * (1 / √(n : ℝ)) by ring,
      abs_mul, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hn_pos))]
  simpa [betaUpper_def] using h1.add h2

/-- The lower Berry–Esseen remainder $\beta_l(n)$ satisfies $\beta_l(n) = O(1 / \sqrt{n})$ as
$n \to \infty$ (Proposition 1, p. 2). -/
theorem isBigO_betaLower_one_div_sqrt (δ V T : ℝ) :
    (fun n : ℕ ↦ betaLower n δ V T) =O[atTop] (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
  refine IsBigO.of_bound |0.7975 * T / √(V ^ 3) + δ| ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [betaLower_def, Real.sqrt_mul hn_pos.le,
    show 0.7975 * T / (√(n : ℝ) * √(V ^ 3)) + δ / √(n : ℝ) =
      (0.7975 * T / √(V ^ 3) + δ) * (1 / √(n : ℝ)) by ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hn_pos))]

private lemma isBigO_one_div_sqrt_tendsto_zero {f : ℕ → ℝ}
    (hf : f =O[atTop] (fun n : ℕ ↦ 1 / √(n : ℝ))) : Tendsto f atTop (nhds 0) :=
  hf.trans_tendsto <|
    (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr fun _ ↦ (one_div _).symm

private lemma isBigO_gaussianQInv_add_of_isBigO {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {β : ℕ → ℝ} (hβ : β =O[atTop] (fun n : ℕ ↦ 1 / √(n : ℝ))) :
    (fun n : ℕ ↦ gaussianQInv (ε + β n) - gaussianQInv ε) =O[atTop]
      (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
  have hbig := (hasStrictDerivAt_gaussianQInv hε).hasDerivAt.isBigO_sub
  have htend : Tendsto (fun n : ℕ ↦ ε + β n) atTop (nhds ε) := by
    simpa using tendsto_const_nhds.add (isBigO_one_div_sqrt_tendsto_zero hβ)
  exact ((hbig.comp_tendsto htend).congr' (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ add_sub_cancel_left _ _)).trans hβ

/-- **First-order Taylor expansion of $\mathbb{Q}^{-1}(\epsilon - \beta_u)$ (Proposition 1,
eq. (20))**:
For $\epsilon \in (0, 1)$ and $\mathsf{K} \ge 1 / 2$,
$$\mathbb{Q}^{-1}(\epsilon - \beta_u(n)) - \mathbb{Q}^{-1}(\epsilon) =
O\left(\frac{1}{\sqrt{n}}\right) \quad (n \to \infty).$$ -/
theorem isBigO_gaussianQInv_sub_betaUpper {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {K : ℝ} (hK : 1 / 2 ≤ K) (V T : ℝ) :
    (fun n : ℕ ↦ gaussianQInv (ε - betaUpper n K V T) - gaussianQInv ε) =O[atTop]
      (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
  simpa [sub_eq_add_neg] using
    isBigO_gaussianQInv_add_of_isBigO hε (isBigO_betaUpper_one_div_sqrt hK V T).neg_left

/-- **First-order Taylor expansion of $\mathbb{Q}^{-1}(\epsilon + \beta_l)$ (Proposition 1,
eq. (21))**:
For $\epsilon \in (0, 1)$,
$$\mathbb{Q}^{-1}(\epsilon + \beta_l(n)) - \mathbb{Q}^{-1}(\epsilon) =
O\left(\frac{1}{\sqrt{n}}\right) \quad (n \to \infty).$$ -/
theorem isBigO_gaussianQInv_add_betaLower {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (δ V T : ℝ) :
    (fun n : ℕ ↦ gaussianQInv (ε + betaLower n δ V T) - gaussianQInv ε) =O[atTop]
      (fun n : ℕ ↦ 1 / √(n : ℝ)) :=
  isBigO_gaussianQInv_add_of_isBigO hε (isBigO_betaLower_one_div_sqrt δ V T)

/-- Second-order finite-blocklength ISAC coding rate approximation
$I(X; Y) - \sqrt{\frac{\mathsf{V}}{n}}\, \mathbb{Q}^{-1}(\epsilon)$
under input distribution `P_X` (Section IV, Proposition 1, eq. (19)). -/
def secondOrderISACRate [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) (n : ℕ) (ε : ℝ) : ℝ :=
  isacMutualInfo P_S W P_X - √(isacInfoVariance P_S W P_X / (n : ℝ)) * gaussianQInv ε

/-- Definitional unfolding of `secondOrderISACRate`. -/
lemma secondOrderISACRate_def [Fintype X] [Fintype Y] (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) (n : ℕ) (ε : ℝ) :
    secondOrderISACRate P_S W P_X n ε =
      isacMutualInfo P_S W P_X - √(isacInfoVariance P_S W P_X / (n : ℝ)) * gaussianQInv ε := by rfl

private lemma isBigO_one_div_nat_logb_div_nat :
    (fun n : ℕ ↦ 1 / (n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := by
    rw [Real.logb, div_self (Real.log_pos one_lt_two).ne']
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    hlog2 ▸ Real.logb_le_logb_of_le one_lt_two zero_lt_two hn2
  rw [Real.norm_of_nonneg (div_nonneg zero_le_one hn_pos.le),
    Real.norm_of_nonneg (div_nonneg (zero_le_one.trans hlog_ge1) hn_pos.le), one_mul]
  exact div_le_div_of_nonneg_right hlog_ge1 hn_pos.le

private lemma isBigO_sqrt_div_mul_one_div_sqrt (V : ℝ) (hV : 0 ≤ V) :
    (fun n : ℕ ↦ √(V / (n : ℝ)) * (1 / √(n : ℝ))) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  refine IsBigO.of_bound (√V) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_div hV, show √V / √(n : ℝ) * (1 / √(n : ℝ)) = √V * (1 / (√(n : ℝ) * √(n : ℝ)))
    by ring, Real.mul_self_sqrt hn_pos.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg V)]

/-- **Proposition 1 Achievability Second-Order Expansion**:
For $\epsilon \in (0, 1)$ and $\mathsf{K} \ge 1 / 2$,
$\mathrm{achievabilityRateBound}\ P_S\ W\ P_X\ n\ \epsilon\ \mathsf{K} -
(I(X; Y) - \sqrt{\mathsf{V}/n}\, \mathbb{Q}^{-1}(\epsilon)) = O(\frac{\log_2 n}{n})$. -/
theorem isBigO_achievabilityRateBound_sub_secondOrderISACRate [Fintype X] [Fintype Y]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {K : ℝ} (hK : 1 / 2 ≤ K) :
    (fun n : ℕ ↦ achievabilityRateBound P_S W P_X n ε K - secondOrderISACRate P_S W P_X n ε)
      =O[atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) := by
  let V := isacInfoVariance P_S W P_X; let T := isacInfoThirdMoment P_S W P_X
  have h1 : (fun n : ℕ ↦ -(√(V / (n : ℝ)) *
      (gaussianQInv (ε - betaUpper n K V T) - gaussianQInv ε))) =O[atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) :=
    ((((isBigO_refl (fun n : ℕ ↦ √(V / (n : ℝ))) atTop).mul
      (isBigO_gaussianQInv_sub_betaUpper hε hK V T)).neg_left).trans
      (isBigO_sqrt_div_mul_one_div_sqrt V (isacInfoVariance_nonneg P_S W P_X))).trans
      isBigO_one_div_nat_logb_div_nat
  have h2 := (isBigO_refl (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop).const_mul_left K
  refine (h1.sub h2).congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [achievabilityRateBound_def, secondOrderISACRate_def]; dsimp only [V, T]; ring

/-- **Proposition 1 Converse Second-Order Expansion**:
For $\epsilon \in (0, 1)$ and $\delta > 0$,
$\mathrm{converseRateBound}\ P_S\ W\ P_X\ n\ \epsilon\ \delta -
(I(X; Y) - \sqrt{\mathsf{V}/n}\, \mathbb{Q}^{-1}(\epsilon)) = O(\frac{\log_2 n}{n})$. -/
theorem isBigO_converseRateBound_sub_secondOrderISACRate [Fintype X] [Fintype Y]
    (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (δ : ℝ) :
    (fun n : ℕ ↦ converseRateBound P_S W P_X n ε δ - secondOrderISACRate P_S W P_X n ε)
      =O[atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) := by
  let V := isacInfoVariance P_S W P_X; let T := isacInfoThirdMoment P_S W P_X
  have h1 : (fun n : ℕ ↦ -(√(V / (n : ℝ)) *
      (gaussianQInv (ε + betaLower n δ V T) - gaussianQInv ε))) =O[atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) :=
    ((((isBigO_refl (fun n : ℕ ↦ √(V / (n : ℝ))) atTop).mul
      (isBigO_gaussianQInv_add_betaLower hε δ V T)).neg_left).trans
      (isBigO_sqrt_div_mul_one_div_sqrt V (isacInfoVariance_nonneg P_S W P_X))).trans
      isBigO_one_div_nat_logb_div_nat
  have h2 :=
    (isBigO_refl (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop).const_mul_left (1 / 2 : ℝ)
  have h3 := isBigO_one_div_nat_logb_div_nat.const_mul_left (Real.logb 2 δ)
  refine ((h1.add h2).sub h3).congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [converseRateBound_def, secondOrderISACRate_def]; dsimp only [V, T]; ring

end SecondOrderExpansion

end Papers.arxiv_2401_15752

end

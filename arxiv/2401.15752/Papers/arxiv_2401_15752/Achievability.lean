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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2401_15752.Setup

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Blocklength ISAC Random-Coding Achievability (Theorem 1 and Section VI)

Formalizes Section IV Theorem 1 and Section VI from Homa
Nikbakht, Michèle Wigger, Shlomo Shamai (Shitz), and H. Vincent Poor, *"Integrated Sensing and
Communication in the Finite Blocklength Regime"* (`arXiv:2401.15752v1`):

- **Section VI and Theorem 1**: Block information density
  $i(X^n; Y^n)$ with mean $n I(X; Y)$ and variance $n \mathsf{V}$, threshold $\gamma = \log_2
  \mathsf{M} + \mathsf{K} \log_2 n$, change-of-measure false-alarm bound $\Pr[i(\bar{X}^n; Y^n) >
  \gamma] \le 2^{-\gamma}$ and $\mathsf{M} \cdot 2^{-\gamma} = n^{-\mathsf{K}}$, random-codebook
  threshold ISAC code `isacThresholdBlockCode`, ensemble-average error bound
  `sum_randomCodebook_isacThresholdBlockCode_errorProb_le`, ensemble-average distortion identity
  $\mathbb{E}_{\mathcal{C}}[\Delta^{(n)}(\mathcal{C})] = \mathbb{E}_{P_X}[c(X)]$
  (`sum_randomCodebook_isacFeedbackDistortion_eq`), i.i.d.\ Berry–Esseen concentration of
  $i(X^n; Y^n)$, Gaussian tail inversion equivalence `\eqref{eq:Ru}`, simultaneous ensemble
  achievability (`exists_isacBlockCode_of_achievabilityRateBoundBerryEsseen`), and deterministic
  joint code extraction under single-letter expected distortion `\eqref{eq:D}` via Markov
  expurgation (`isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen`,
  `isAchievableISACFeedback_of_achievabilityRateBoundBerryEsseen`, together with the
  quantization-free $-1/n$ corollaries
  `isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div` and
  `isAchievableISACFeedback_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`, the
  unconditional non-degenerate joint witness `exists_joint_witness_theorem1`, and the
  2-codebook counterexample `exists_pmf_expectation_le_not_exists_joint_le`).

## Main declarations

- `Papers.arxiv_2401_15752.isacBlockInfoDensity`,
  `Papers.arxiv_2401_15752.sum_isacBlockInfoDensity_eq`,
  `Papers.arxiv_2401_15752.sum_isacBlockInfoDensity_sub_sq_eq`,
  `Papers.arxiv_2401_15752.isacThresholdGamma`,
  `Papers.arxiv_2401_15752.mul_two_rpow_neg_isacThresholdGamma`,
  `Papers.arxiv_2401_15752.isacFalseAlarmProb_le`,
  `Papers.arxiv_2401_15752.mul_isacFalseAlarmProb_le_inv_rpow`,
  `Papers.arxiv_2401_15752.sum_randomCodebook_isacFeedbackDistortion_eq`,
  `Papers.arxiv_2401_15752.isacThresholdBlockCode`,
  `Papers.arxiv_2401_15752.sum_randomCodebook_isacThresholdBlockCode_errorProb_le`,
  `Papers.arxiv_2401_15752.exists_isacBlockCode_errorProb_le_threshold`
- `Papers.arxiv_2401_15752.abs_isacBlockInfoDensity_le_prob_sub_gaussianQ_le`,
  `Papers.arxiv_2401_15752.isacBlockInfoDensity_le_prob_le_gaussianQ_add`,
  `Papers.arxiv_2401_15752.gaussianQ_achievability_add_betaUpper_le_iff`,
  `Papers.arxiv_2401_15752.betaUpperBerryEsseen`,
  `Papers.arxiv_2401_15752.achievabilityRateBoundBerryEsseen`,
  `Papers.arxiv_2401_15752.exists_isacBlockCode_of_achievabilityRateBoundBerryEsseen`,
  `Papers.arxiv_2401_15752.isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen`,
  `Papers.arxiv_2401_15752.isAchievableISACFeedback_of_achievabilityRateBoundBerryEsseen`,
  `isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`
  (`Papers.arxiv_2401_15752`),
  `isAchievableISACFeedback_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`
  (`Papers.arxiv_2401_15752`),
  `Papers.arxiv_2401_15752.exists_joint_witness_theorem1`,
  `Papers.arxiv_2401_15752.exists_pmf_expectation_le_not_exists_joint_le`

## Source correspondence

- Section IV Theorem 1 and
  Section VI: `isacBlockInfoDensity`, `isacThresholdGamma`,
  `mul_two_rpow_neg_isacThresholdGamma`, `isacFalseAlarmProb_le`,
  `mul_isacFalseAlarmProb_le_inv_rpow`, `sum_randomCodebook_isacFeedbackDistortion_eq`,
  `isacThresholdBlockCode`, `sum_randomCodebook_isacThresholdBlockCode_errorProb_le`,
  `abs_isacBlockInfoDensity_le_prob_sub_gaussianQ_le`,
  `gaussianQ_achievability_add_betaUpper_le_iff`,
  `exists_isacBlockCode_of_achievabilityRateBoundBerryEsseen`,
  `isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen`,
  `isAchievableISACFeedback_of_achievabilityRateBoundBerryEsseen`,
  `isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`,
  `isAchievableISACFeedback_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`,
  `exists_joint_witness_theorem1`, `exists_pmf_expectation_le_not_exists_joint_le`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2401_15752

/-! ### Section VI & Theorem 1: Block information density, random coding, and Berry–Esseen -/

section Achievability

variable {X S Y Z S_hat : Type*}

/-- $n$-letter block information density
$i(x^n; y^n) = \sum_{i=1}^n \log_2 \frac{P_{Y \mid X}(y_i \mid x_i)}{P_Y(y_i)}$
of the ISAC forward channel under input distribution `P_X` (Section VI-D–E). -/
def isacBlockInfoDensity (n : ℕ) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  blockInfoDensity n P_X (isacForwardChannel P_S W) x y

/-- Definitional unfolding of `isacBlockInfoDensity`. -/
lemma isacBlockInfoDensity_def (n : ℕ) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    (x : Fin n → X) (y : Fin n → Y) :
    isacBlockInfoDensity n P_S W P_X x y =
      blockInfoDensity n P_X (isacForwardChannel P_S W) x y := by rfl

/-- Coordinate sum decomposition of `isacBlockInfoDensity`. -/
theorem isacBlockInfoDensity_eq_sum (n : ℕ) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (P_X : PMF X) (x : Fin n → X) (y : Fin n → Y) :
    isacBlockInfoDensity n P_S W P_X x y =
      ∑ i : Fin n, isacInfoDensity P_S W P_X (x i) (y i) := by
  rw [isacBlockInfoDensity_def, blockInfoDensity_def]
  rfl

/-- Under the $n$-fold i.i.d.\ joint input-output law $P_{XY}^{\otimes n}$, the expectation of
`isacBlockInfoDensity` equals $n I(X; Y)$ (Section VI-E,
`ISAC-FBL-Homa-V15-long-arXiv.tex:769`). -/
theorem sum_isacBlockInfoDensity_eq [Fintype X] [Fintype Y] (n : ℕ) (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
        (dmcExtend n (isacForwardChannel P_S W)) z).toReal *
        isacBlockInfoDensity n P_S W P_X z.1 z.2) =
      (n : ℝ) * isacMutualInfo P_S W P_X :=
  sum_channelJointPMF_pi_mul_blockInfoDensity n P_X (isacForwardChannel P_S W)

/-- Under the $n$-fold i.i.d.\ joint input-output law $P_{XY}^{\otimes n}$, the variance of
`isacBlockInfoDensity` equals $n \mathsf{V}$ (Section IV & Section VI-E,
`ISAC-FBL-Homa-V15-long-arXiv.tex:516-517,769`). -/
theorem sum_isacBlockInfoDensity_sub_sq_eq [Fintype X] [Fintype Y] (n : ℕ) (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
        (dmcExtend n (isacForwardChannel P_S W)) z).toReal *
        (isacBlockInfoDensity n P_S W P_X z.1 z.2 -
          (n : ℝ) * isacMutualInfo P_S W P_X) ^ 2) =
      (n : ℝ) * isacInfoVariance P_S W P_X :=
  sum_channelJointPMF_pi_mul_blockInfoDensity_sub_sq n P_X (isacForwardChannel P_S W)

/-- Decoding threshold $\gamma := \log_2 \mathsf{M} + \mathsf{K} \log_2 n$ in the proof of Theorem 1
(Section VI-E, `ISAC-FBL-Homa-V15-long-arXiv.tex:763`). -/
def isacThresholdGamma (M n : ℕ) (K : ℝ) : ℝ :=
  Real.logb 2 (M : ℝ) + K * Real.logb 2 (n : ℝ)

/-- Definitional unfolding of `isacThresholdGamma`. -/
lemma isacThresholdGamma_def (M n : ℕ) (K : ℝ) :
    isacThresholdGamma M n K = Real.logb 2 (M : ℝ) + K * Real.logb 2 (n : ℝ) := by rfl

/-- For $\gamma = \log_2 \mathsf{M} + \mathsf{K} \log_2 n$ (`1 ≤ M`, `1 ≤ n`),
$\mathsf{M} \cdot 2^{-\gamma} = 2^{-\gamma + \log_2 \mathsf{M}} = 1 / n^{\mathsf{K}}$
(Section VI-E, `ISAC-FBL-Homa-V15-long-arXiv.tex:795-797`). -/
theorem mul_two_rpow_neg_isacThresholdGamma {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (K : ℝ) :
    (M : ℝ) * (2 : ℝ) ^ (-isacThresholdGamma M n K) = 1 / (n : ℝ) ^ K := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2_pos : (0 : ℝ) < 2 := zero_lt_two
  have h2_ne : (2 : ℝ) ≠ 1 := by norm_num
  rw [isacThresholdGamma_def, neg_add, Real.rpow_add h2_pos, Real.rpow_neg zero_le_two,
    Real.rpow_logb h2_pos h2_ne hM_pos, mul_inv_cancel_left₀ hM_pos.ne']
  rw [show -(K * Real.logb 2 (n : ℝ)) = Real.logb 2 (n : ℝ) * (-K) by ring,
    Real.rpow_mul zero_le_two, Real.rpow_logb h2_pos h2_ne hn_pos,
    Real.rpow_neg hn_pos.le, one_div]

/-- **Change-of-measure false-alarm bound (Section VI-E,
`ISAC-FBL-Homa-V15-long-arXiv.tex:783-789`)**:
Under the independent product distribution $\bar{X}^n \sim P_X^{\otimes n}$ and
$Y^n \sim P_Y^{\otimes n}$, the likelihood-ratio threshold event
$P_{Y^n \mid X^n}(Y^n \mid \bar{X}^n) > 2^\gamma P_{Y^n}(Y^n)$ has probability at most
$2^{-\gamma}$. -/
theorem isacFalseAlarmProb_le [Fintype X] [Fintype Y] (n : ℕ) (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) (γ : ℝ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n P_X (isacForwardChannel P_S W) γ).indicator
        (fun z ↦ (PMF.pi (fun _ : Fin n ↦ P_X) z.1).toReal *
          (PMF.pi (fun _ : Fin n ↦ channelOutputPMF P_X (isacForwardChannel P_S W)) z.2).toReal)
        z) ≤ (2 : ℝ) ^ (-γ) :=
  channelThresholdSet_prod_prob_le n P_X (isacForwardChannel P_S W) γ

/-- **Multi-message false-alarm bound (Section VI-E,
`ISAC-FBL-Homa-V15-long-arXiv.tex:795-797`)**:
For $\gamma = \log_2 \mathsf{M} + \mathsf{K} \log_2 n$ (`1 ≤ M`, `1 ≤ n`),
$\mathsf{M} \cdot \Pr[P_{Y^n \mid X^n}(Y^n \mid \bar{X}^n) > 2^\gamma P_{Y^n}(Y^n)] \le
1 / n^{\mathsf{K}}$. -/
theorem mul_isacFalseAlarmProb_le_inv_rpow [Fintype X] [Fintype Y] {M n : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X) (K : ℝ) :
    (M : ℝ) *
      (∑ z : (Fin n → X) × (Fin n → Y),
        (channelThresholdSet n P_X (isacForwardChannel P_S W)
          (isacThresholdGamma M n K)).indicator
          (fun z ↦ (PMF.pi (fun _ : Fin n ↦ P_X) z.1).toReal *
            (PMF.pi (fun _ : Fin n ↦ channelOutputPMF P_X (isacForwardChannel P_S W))
              z.2).toReal) z) ≤
      1 / (n : ℝ) ^ K :=
  (mul_le_mul_of_nonneg_left
    (isacFalseAlarmProb_le n P_S W P_X (isacThresholdGamma M n K))
    (Nat.cast_nonneg M)).trans_eq (mul_two_rpow_neg_isacThresholdGamma hM hn K)

/-- Factorization of `(PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i _).symm (a, rest))).toReal`
into `(μ a).toReal * (PMF.pi (fun _ ↦ μ) rest).toReal`. -/
lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι) (a : α)
    (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul_local {α : Type*} [Fintype α] {k : ℕ} (μ : PMF α) (g : α → ℝ)
    (i : Fin k) :
    (∑ w : Fin k → α, (PMF.pi (fun _ : Fin k ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin k ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {j : Fin k // j ≠ i} → α),
      (PMF.pi (fun _ : Fin k ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {j : Fin k // j ≠ i} ↦ μ) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun _ : {j : Fin k // j ≠ i} ↦ μ)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul_local {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α) {m m' : Fin M}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin M // j ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin M // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin M // j ≠ m} → α,
      (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) (eqv2 (b, rest2))).toReal *
            G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) * (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal μ j₀ b rest2]; ring
    simp_rw [hs2, ← Finset.mul_sum,
      (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ)).sum_toReal_eq_one, mul_one]
  rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Random-codebook expected distortion identity (Section VI-F,
`ISAC-FBL-Homa-V15-long-arXiv.tex:816-820`)**:
When a random codebook $\mathcal{C} = \{X^n(m)\}_{m=1}^{\mathsf{M}}$ is drawn with i.i.d.\ entries
according to `P_X` (`1 ≤ n`, `1 ≤ M`) and paired with any decoder `dec` and the optimal symbolwise
state estimator `symbolwiseBlockEstimator`, the expectation over the codebook ensemble of the
per-block state estimation distortion $\Delta^{(n)}(\mathcal{C})$ equals the single-letter expected
distortion `expectedSymbolwiseDistortion P_S W d P_X`. -/
theorem sum_randomCodebook_isacFeedbackDistortion_eq [Fintype X] [Fintype S] [Fintype Y]
    [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (P_X : PMF X)
    (dec : (Fin M → (Fin n → X)) → (Fin n → Y) → Fin M) :
    let pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ P_X
    let codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ pₙ
    (∑ c : Fin M → (Fin n → X),
      (codePMF c).toReal *
        isacFeedbackDistortion P_S W d
          ({ encoder := c
             decoder := dec c
             estimator := symbolwiseBlockEstimator P_S W d } :
            ISACBlockCode X Y Z S_hat n M).toFeedbackCode) =
      expectedSymbolwiseDistortion P_S W d P_X := by
  intro pₙ codePMF
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcode : ∀ c : Fin M → (Fin n → X),
      (codePMF c).toReal *
        isacFeedbackDistortion P_S W d
          ({ encoder := c
             decoder := dec c
             estimator := symbolwiseBlockEstimator P_S W d } :
            ISACBlockCode X Y Z S_hat n M).toFeedbackCode =
      (∑ i : Fin n,
        (∑ m : Fin M, (codePMF c).toReal * symbolDistortionCost P_S W d (c m i)) / (M : ℝ)) /
        (n : ℝ) := fun c ↦ by
    change (codePMF c).toReal *
      isacFeedbackDistortion P_S W d
        (({ encoder := c, decoder := dec c, estimator := symbolwiseBlockEstimator P_S W d } :
          ISACBlockCode X Y Z S_hat n M).toFeedbackCode.withSymbolwiseEstimator P_S W d) = _
    rw [isacFeedbackDistortion_toFeedbackCode_withSymbolwiseEstimator,
      mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_assoc', Finset.mul_sum]
  simp_rw [hcode]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hi_eq : ∀ i : Fin n,
      (∑ c : Fin M → (Fin n → X),
        (∑ m : Fin M, (codePMF c).toReal * symbolDistortionCost P_S W d (c m i)) / (M : ℝ)) =
      expectedSymbolwiseDistortion P_S W d P_X := fun i ↦ by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hm_eq : ∀ m : Fin M,
        (∑ c : Fin M → (Fin n → X),
          (codePMF c).toReal * symbolDistortionCost P_S W d (c m i)) =
        expectedSymbolwiseDistortion P_S W d P_X := fun m ↦ by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pₙ) from rfl,
        sum_pi_eval_mul_local pₙ (fun x : Fin n → X ↦ symbolDistortionCost P_S W d (x i)) m,
        show pₙ = PMF.pi (fun _ : Fin n ↦ P_X) from rfl,
        sum_pi_eval_mul_local P_X (symbolDistortionCost P_S W d) i,
        expectedSymbolwiseDistortion_eq_sum_symbolDistortionCost]
    simp_rw [hm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hM_pos.ne']
  simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn_pos.ne']

/-- Non-adaptive ISAC block code induced by a codebook `c : Fin M → (Fin n → X)`, the threshold
decoder for `channelThresholdSet n P_X (isacForwardChannel P_S W) γ`, and the optimal symbolwise
state estimator `symbolwiseBlockEstimator P_S W d` (Section VI-A–D). -/
def isacThresholdBlockCode [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    {n M : ℕ} (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (P_X : PMF X) (γ : ℝ)
    (c : Fin M → (Fin n → X)) : ISACBlockCode X Y Z S_hat n M where
  encoder := c
  decoder y := by
    classical
    exact if h : ∃ m : Fin M,
        (c m, y) ∈ channelThresholdSet n P_X (isacForwardChannel P_S W) γ ∧
        ∀ m' : Fin M,
          (c m', y) ∈ channelThresholdSet n P_X (isacForwardChannel P_S W) γ → m' = m
      then h.choose else ⟨0, hM⟩
  estimator := symbolwiseBlockEstimator P_S W d

/-- The state estimator of `isacThresholdBlockCode` is `symbolwiseBlockEstimator P_S W d`. -/
@[simp, grind =]
lemma isacThresholdBlockCode_estimator [Fintype S] [Fintype S_hat] [Nonempty S_hat]
    {n M : ℕ} (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    (d : S → S_hat → ℝ) (P_X : PMF X) (γ : ℝ)
    (c : Fin M → (Fin n → X)) :
    (isacThresholdBlockCode hM P_S W d P_X γ c).estimator =
      symbolwiseBlockEstimator P_S W d := by rfl

/-- **Ensemble-average threshold random-coding error bound (Section VI-E,
`ISAC-FBL-Homa-V15-long-arXiv.tex:756-758`)**:
Over the i.i.d.\ random codebook ensemble $\mathcal{C} \sim (P_X^{\otimes n})^{\otimes
\mathsf{M}}$, the expected decoding error probability of `isacThresholdBlockCode` satisfies
$$\mathbb{E}_{\mathcal{C}}[\epsilon^{(n)}(\mathcal{C})] \le
\Pr_{P_{XY}^{\otimes n}}[(X^n, Y^n) \notin A_\gamma] + \mathsf{M} \cdot 2^{-\gamma}.$$ -/
theorem sum_randomCodebook_isacThresholdBlockCode_errorProb_le [Fintype X] [Fintype S]
    [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat] (n : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (P_X : PMF X) (γ : ℝ) :
    let pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ P_X
    let codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ pₙ
    (∑ c : Fin M → (Fin n → X),
      (codePMF c).toReal *
        isacFeedbackErrorProb P_S W
          (isacThresholdBlockCode hM P_S W d P_X γ c).toFeedbackCode) ≤
      (∑ z : (Fin n → X) × (Fin n → Y),
        (channelThresholdSet n P_X (isacForwardChannel P_S W) γ)ᶜ.indicator
          (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
            (dmcExtend n (isacForwardChannel P_S W)) z).toReal) z) +
        (M : ℝ) * (2 : ℝ) ^ (-γ) := by
  classical
  intro pₙ codePMF
  have hM_pos : 0 < M := hM
  let Wf := isacForwardChannel P_S W
  set qₙ : PMF (Fin n → Y) := PMF.pi fun _ : Fin n ↦ channelOutputPMF P_X Wf
  set A := channelThresholdSet n P_X Wf γ
  let oneFn : ((Fin n → X) × (Fin n → Y)) → ℝ := fun _ ↦ 1
  set Pmiss : ℝ := ∑ z : (Fin n → X) × (Fin n → Y),
    Aᶜ.indicator (fun z ↦ (channelJointPMF pₙ (dmcExtend n Wf) z).toReal) z
  set C_c := fun c : Fin M → (Fin n → X) ↦
    (isacThresholdBlockCode hM P_S W d P_X γ c).toChannelBlockCode
  have hdec_union : ∀ c m y, (if (C_c c).decoder y ≠ m then (1 : ℝ) else 0) ≤
      Aᶜ.indicator oneFn (c m, y) + ∑ m' ∈ Finset.univ.erase m, A.indicator oneFn (c m', y) :=
    fun c m y ↦ by
      split_ifs with herr
      · by_cases hcmy : (c m, y) ∈ A
        · have hex_other : ∃ m' ∈ Finset.univ.erase m, (c m', y) ∈ A := by
            by_contra hno; push Not at hno
            have huniq : ∃ k : Fin M, (c k, y) ∈ A ∧ ∀ m' : Fin M, (c m', y) ∈ A → m' = k :=
              ⟨m, hcmy, fun m' hm' ↦ by
                by_contra hne
                exact hno m' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m'⟩) hm'⟩
            have hdec : (C_c c).decoder y = huniq.choose := dite_eq_left huniq
            exact herr (hdec.trans (huniq.choose_spec.2 m hcmy).symm)
          obtain ⟨m₁, hm₁_mem, hm₁_A⟩ := hex_other
          have h1 : (1 : ℝ) ≤ ∑ m' ∈ Finset.univ.erase m, A.indicator oneFn (c m', y) :=
            (show (1 : ℝ) = A.indicator oneFn (c m₁, y) by simp [oneFn, hm₁_A]).trans_le <|
              Finset.single_le_sum (f := fun m' : Fin M ↦ A.indicator oneFn (c m', y))
                (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hm₁_mem
          linarith [Set.indicator_nonneg (s := Aᶜ) (f := oneFn) (fun _ _ ↦ zero_le_one) (c m, y)]
        · have h1 : Aᶜ.indicator oneFn (c m, y) = 1 := Set.indicator_of_mem hcmy oneFn
          linarith [Finset.sum_nonneg (s := Finset.univ.erase m) fun m' _ ↦
            Set.indicator_nonneg (s := A) (f := oneFn) (fun _ _ ↦ zero_le_one) (c m', y)]
      · exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hcode_exp : ∀ m, (∑ c, (codePMF c).toReal * codeWordError Wf (C_c c) m) ≤
      Pmiss + (M : ℝ) * (2 : ℝ) ^ (-γ) := fun m ↦ by
    have hpt : ∀ c, codeWordError Wf (C_c c) m ≤
        (∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n Wf (c m) z.2).toReal) (c m, y)) +
          ∑ m' ∈ Finset.univ.erase m, ∑ y,
            A.indicator (fun _ ↦ (dmcExtend n Wf (c m) y).toReal) (c m', y) := fun c ↦ by
      rw [codeWordError_def, show (C_c c).encoder m = c m from rfl]
      calc (∑ y, if (C_c c).decoder y ≠ m then (dmcExtend n Wf (c m) y).toReal else 0)
          ≤ ∑ y, (dmcExtend n Wf (c m) y).toReal * (Aᶜ.indicator oneFn (c m, y) +
              ∑ m' ∈ Finset.univ.erase m, A.indicator oneFn (c m', y)) :=
            Finset.sum_le_sum fun y _ ↦ by
              have hmul := mul_le_mul_of_nonneg_left (hdec_union c m y)
                (ENNReal.toReal_nonneg (a := dmcExtend n Wf (c m) y))
              split_ifs at hmul ⊢ <;> linarith
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
            · exact Finset.sum_congr rfl fun y _ ↦ by
                by_cases h : (c m, y) ∈ Aᶜ <;> simp [oneFn, h]
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m' _ ↦
                Finset.sum_congr rfl fun y _ ↦ by
                  by_cases h : (c m', y) ∈ A <;> simp [oneFn, h]
    have hexp_le : (∑ c, (codePMF c).toReal * codeWordError Wf (C_c c) m) ≤
        (∑ c, (codePMF c).toReal *
          ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n Wf (c m) z.2).toReal) (c m, y)) +
        ∑ m' ∈ Finset.univ.erase m, ∑ c, (codePMF c).toReal *
          ∑ y, A.indicator (fun _ ↦ (dmcExtend n Wf (c m) y).toReal) (c m', y) :=
      (Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hpt c) ENNReal.toReal_nonneg).trans_eq
        (by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; rw [Finset.sum_comm])
    have hterm1 : (∑ c, (codePMF c).toReal *
        ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n Wf (c m) z.2).toReal) (c m, y)) = Pmiss := by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pₙ) from rfl, sum_pi_eval_mul_local pₙ
        (fun x ↦ ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n Wf x z.2).toReal) (x, y)) m]
      dsimp [Pmiss]; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h : (x, y) ∈ Aᶜ <;> simp [h, channelJointPMF_apply, ENNReal.toReal_mul]
    have hterm2 : ∀ m' ∈ Finset.univ.erase m, (∑ c, (codePMF c).toReal *
        ∑ y, A.indicator (fun _ ↦ (dmcExtend n Wf (c m) y).toReal) (c m', y)) ≤
        (2 : ℝ) ^ (-γ) := fun m' hm' ↦ by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pₙ) from rfl,
        sum_pi_pair_mul_local pₙ (Finset.mem_erase.mp hm').1 (fun xm xm' ↦
          ∑ y, A.indicator (fun _ ↦ (dmcExtend n Wf xm y).toReal) (xm', y)), Finset.sum_comm]
      have hpair_eq : (∑ xm', ∑ xm, (pₙ xm).toReal * (pₙ xm').toReal *
            ∑ y, A.indicator (fun _ ↦ (dmcExtend n Wf xm y).toReal) (xm', y)) =
          ∑ z, A.indicator (fun z ↦ (pₙ z.1).toReal * (qₙ z.2).toReal) z := by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun xm' _ ↦ ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hA : (xm', y) ∈ A
        · simp only [hA, Set.indicator_of_mem]
          have hq_y : ∑ xm, (pₙ xm).toReal * (dmcExtend n Wf xm y).toReal = (qₙ y).toReal := by
            rw [← toReal_channelOutputPMF_apply, channelOutputPMF_pi_dmcExtend]
          rw [← hq_y, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp [hA]
      rw [hpair_eq]; exact channelThresholdSet_prod_prob_le n P_X Wf γ
    have hsum2 : (∑ m' ∈ Finset.univ.erase m, ∑ c, (codePMF c).toReal *
        ∑ y, A.indicator (fun _ ↦ (dmcExtend n Wf (c m) y).toReal) (c m', y)) ≤
        (M : ℝ) * (2 : ℝ) ^ (-γ) :=
      (Finset.sum_le_sum fun m' hm' ↦ hterm2 m' hm').trans <|
        (by simp : _ ≤ ((Finset.univ.erase m).card : ℝ) * (2 : ℝ) ^ (-γ)).trans <|
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast
              (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin M))
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-γ))
    linarith
  have hc : ∀ c : Fin M → (Fin n → X),
      (codePMF c).toReal *
        isacFeedbackErrorProb P_S W
          (isacThresholdBlockCode hM P_S W d P_X γ c).toFeedbackCode =
      (∑ m, (codePMF c).toReal * codeWordError Wf (C_c c) m) / (M : ℝ) := fun c ↦ by
    rw [isacFeedbackErrorProb_toFeedbackCode, avgBlockError_def, ← mul_div_assoc, Finset.mul_sum]
  simp_rw [hc, ← Finset.sum_div]; rw [Finset.sum_comm, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
  refine (Finset.sum_le_sum fun m _ ↦ hcode_exp m).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

/-- **Threshold random-coding error bound for ISAC block codes (Section VI-E,
`ISAC-FBL-Homa-V15-long-arXiv.tex:756-758`)**:
For any blocklength `n`, message count `1 ≤ M`, input distribution `P_X`, and threshold `γ`, there
exists a non-adaptive ISAC block code `C` (equipped with `symbolwiseBlockEstimator`) whose decoding
error probability satisfies
$\epsilon^{(n)}(C) \le \Pr_{P_{XY}^{\otimes n}}[(X^n, Y^n) \notin A_\gamma] + \mathsf{M} \cdot
2^{-\gamma}$. -/
theorem exists_isacBlockCode_errorProb_le_threshold [Fintype X] [Fintype S] [Fintype Y]
    [Fintype Z] [Fintype S_hat] [Nonempty S_hat] (n : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ) (P_X : PMF X) (γ : ℝ) :
    ∃ C : ISACBlockCode X Y Z S_hat n M,
      C.estimator = symbolwiseBlockEstimator P_S W d ∧
        isacFeedbackErrorProb P_S W C.toFeedbackCode ≤
          (∑ z : (Fin n → X) × (Fin n → Y),
            (channelThresholdSet n P_X (isacForwardChannel P_S W) γ)ᶜ.indicator
              (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
                (dmcExtend n (isacForwardChannel P_S W)) z).toReal) z) +
            (M : ℝ) * (2 : ℝ) ^ (-γ) := by
  obtain ⟨c₀, hc₀⟩ := exists_le_of_pmf_expectation_le
    (PMF.pi fun _ : Fin M ↦ PMF.pi fun _ : Fin n ↦ P_X)
    (sum_randomCodebook_isacThresholdBlockCode_errorProb_le n hM P_S W d P_X γ)
  exact ⟨isacThresholdBlockCode hM P_S W d P_X γ c₀, rfl, hc₀⟩

/-- Quantitative Berry–Esseen inequality for an i.i.d.\ product of a finite PMF `J : PMF α` with a
centered real function `g : α → ℝ`. -/
lemma abs_sum_pi_le_sub_cdf_gaussianReal_le {α : Type*} [Fintype α] {n : ℕ} (hn : 1 ≤ n)
    (J : PMF α) {g : α → ℝ} {V T : ℝ}
    (hmean : ∑ a : α, (J a).toReal * g a = 0)
    (hV_eq : (∑ a : α, (J a).toReal * (g a) ^ 2) = V)
    (hT_eq : (∑ a : α, (J a).toReal * |g a| ^ 3) = T)
    (hvar : 0 < V) (x : ℝ) :
    |(∑ w : Fin n → α,
        if (√((n : ℝ) * V))⁻¹ * (∑ i : Fin n, g (w i)) ≤ x then
          (PMF.pi (fun _ : Fin n ↦ J) w).toReal
        else 0) - cdf (gaussianReal 0 1) x| ≤
      27 * T / √((n : ℝ) * V ^ 3) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let μ0 : Measure α := J.toMeasure
  let P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : 0 < (n : ℝ) * V := mul_pos hn_pos hvar
  let ξ : ℕ → (Fin n → α) → ℝ := fun j w ↦ if hj : j < n then g (w ⟨j, hj⟩) else 0
  have hξ_meas : ∀ j < n, AEMeasurable (ξ j) P := fun _ _ ↦ (measurable_of_finite _).aemeasurable
  have hmp (i : Fin n) : MeasurePreserving (fun w : Fin n → α ↦ w i) P μ0 :=
    measurePreserving_eval (fun _ : Fin n ↦ μ0) i
  have hint_μ0 (f : α → ℝ) : ∫ a : α, f a ∂μ0 = ∑ a : α, (J a).toReal * f a := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp [μ0, Measure.real, PMF.toMeasure_apply_singleton J a trivial, smul_eq_mul]
  have heval (i : Fin n) (f : α → ℝ) :
      ∫ w : Fin n → α, f (w i) ∂P = ∑ a : α, (J a).toReal * f a := by
    have h1 := integral_map (μ := P)
      (measurable_of_finite (fun w : Fin n → α ↦ w i)).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable
    rw [(hmp i).map_eq] at h1
    exact h1.symm.trans (hint_μ0 f)
  have hξ_indep : iIndepFun ((Finset.range n).restrict ξ) P := by
    have hbase : iIndepFun (fun (i : Fin n) (w : Fin n → α) ↦ g (w i)) P :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ μ0)
        (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp
        (fun _ a ↦ g a) (fun _ ↦ measurable_of_finite _)
    let f : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
    have hreidx := hbase.precomp hf_inj
    have heq : (Finset.range n).restrict ξ =
        fun (j : Finset.range n) (w : Fin n → α) ↦ g (w (f j)) := by
      ext j w; simp [Finset.restrict, ξ, f, Finset.mem_range.mp j.2]
    rwa [heq]
  have hξ_int3 : ∀ j < n, Integrable (fun w ↦ |ξ j w| ^ 3) P := fun _ _ ↦ Integrable.of_finite
  have hξ_mean : ∀ j < n, ∫ w, ξ j w ∂P = 0 := fun j hj ↦ by
    have h1 : (fun w : Fin n → α ↦ ξ j w) = fun w ↦ g (w ⟨j, hj⟩) := by ext w; simp [ξ, hj]
    rw [h1, heval ⟨j, hj⟩ g, hmean]
  have hξ_sq : ∑ j ∈ Finset.range n, ∫ w, ξ j w ^ 2 ∂P = (n : ℝ) * V := by
    have hterm : ∀ j ∈ Finset.range n, ∫ w, ξ j w ^ 2 ∂P = V := fun j hj ↦ by
      have hj' : j < n := Finset.mem_range.mp hj
      have h1 : (fun w : Fin n → α ↦ ξ j w ^ 2) = fun w ↦ (g (w ⟨j, hj'⟩)) ^ 2 := by
        ext w; simp [ξ, hj']
      rw [h1, heval ⟨j, hj'⟩ (fun a ↦ (g a) ^ 2), hV_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hξ_abs3 : ∑ j ∈ Finset.range n, ∫ w, |ξ j w| ^ 3 ∂P = (n : ℝ) * T := by
    have hterm : ∀ j ∈ Finset.range n, ∫ w, |ξ j w| ^ 3 ∂P = T := fun j hj ↦ by
      have hj' : j < n := Finset.mem_range.mp hj
      have h1 : (fun w : Fin n → α ↦ |ξ j w| ^ 3) = fun w ↦ |g (w ⟨j, hj'⟩)| ^ 3 := by
        ext w; simp [ξ, hj']
      rw [h1, heval ⟨j, hj'⟩ (fun a ↦ |g a| ^ 3), hT_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbe := ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hξ_meas hξ_indep hξ_int3 hξ_mean (hξ_sq.symm ▸ hB_pos) x
  have hP_sing : ∀ w : Fin n → α, P.real {w} = (PMF.pi (fun _ : Fin n ↦ J) w).toReal := fun w ↦ by
    have hset : ({w} : Set (Fin n → α)) = Set.pi Set.univ (fun i : Fin n ↦ ({w i} : Set α)) := by
      ext w'; simp [funext_iff]
    rw [measureReal_def, hset, Measure.pi_pi, PMF.pi_apply]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ PMF.toMeasure_apply_singleton J (w i) trivial
  have hprob_eq : P.real {w | (√(∑ j ∈ Finset.range n, ∫ w', ξ j w' ^ 2 ∂P))⁻¹ *
      ∑ j ∈ Finset.range n, ξ j w ≤ x} =
      ∑ w : Fin n → α,
        if (√((n : ℝ) * V))⁻¹ * (∑ i : Fin n, g (w i)) ≤ x then
          (PMF.pi (fun _ : Fin n ↦ J) w).toReal
        else 0 := by
    rw [hξ_sq, ← integral_indicator_one (MeasurableSet.of_discrete),
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hsum_eq : ∑ j ∈ Finset.range n, ξ j w = ∑ i : Fin n, g (w i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ξ j w)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ξ, i.isLt]
    rw [hP_sing, smul_eq_mul]
    by_cases hw : (√((n : ℝ) * V))⁻¹ * (∑ i : Fin n, g (w i)) ≤ x
    · have hmem : w ∈ {w' : Fin n → α |
          (√((n : ℝ) * V))⁻¹ * ∑ j ∈ Finset.range n, ξ j w' ≤ x} := by
        change (√((n : ℝ) * V))⁻¹ * ∑ j ∈ Finset.range n, ξ j w ≤ x
        rwa [hsum_eq]
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      simp only [hw, ↓reduceIte]
    · have hnmem : w ∉ {w' : Fin n → α |
          (√((n : ℝ) * V))⁻¹ * ∑ j ∈ Finset.range n, ξ j w' ≤ x} := by
        change ¬ ((√((n : ℝ) * V))⁻¹ * ∑ j ∈ Finset.range n, ξ j w ≤ x)
        rwa [hsum_eq]
      rw [Set.indicator_of_notMem hnmem, mul_zero]
      simp only [hw, ↓reduceIte]
  rw [hprob_eq, hξ_sq, hξ_abs3] at hbe
  refine hbe.trans_eq ?_
  have hrpow : ((n : ℝ) * V) ^ (-(3 / 2 : ℝ)) = 1 / ((n : ℝ) * √((n : ℝ) * V ^ 3)) := by
    rw [Real.rpow_neg hB_pos.le, ← one_div]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hB_pos, Real.rpow_one,
       ← Real.sqrt_eq_rpow, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le,
       show V ^ 3 = V ^ 2 * V by ring, Real.sqrt_mul (sq_nonneg V), Real.sqrt_sq hvar.le]
    ring
  rw [hrpow]
  field_simp [hn_pos.ne']

/-- **Quantitative i.i.d.\ Berry–Esseen lower-tail inequality for `isacBlockInfoDensity`
(Section VI-E)**:
For `1 ≤ n`, positive channel dispersion `0 < isacInfoVariance P_S W P_X`, and any threshold
`γ : ℝ`,
$$\left|\Pr_{P_{XY}^{\otimes n}}[i(X^n; Y^n) \le \gamma] -
\mathbb{Q}\left(\frac{n I(X; Y) - \gamma}{\sqrt{n \mathsf{V}}}\right)\right| \le
\frac{27\, \mathsf{T}}{\sqrt{n \mathsf{V}^3}}.$$ -/
theorem abs_isacBlockInfoDensity_le_prob_sub_gaussianQ_le [Fintype X] [Fintype Y] {n : ℕ}
    (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    (hV : 0 < isacInfoVariance P_S W P_X) (γ : ℝ) :
    let I := isacMutualInfo P_S W P_X
    let V := isacInfoVariance P_S W P_X
    let T := isacInfoThirdMoment P_S W P_X
    |(∑ z : (Fin n → X) × (Fin n → Y),
        if isacBlockInfoDensity n P_S W P_X z.1 z.2 ≤ γ then
          (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
            (dmcExtend n (isacForwardChannel P_S W)) z).toReal
        else 0) -
      gaussianQ (((n : ℝ) * I - γ) / √((n : ℝ) * V))| ≤
      27 * T / √((n : ℝ) * V ^ 3) := by
  intro I V T
  let J : PMF (X × Y) := channelJointPMF P_X (isacForwardChannel P_S W)
  let g : X × Y → ℝ := fun z ↦ isacInfoDensity P_S W P_X z.1 z.2 - I
  have hg_mean : ∑ z : X × Y, (J z).toReal * g z = 0 := by
    dsimp [g, J, I]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      isacInfoDensity_def, sum_channelJointPMF_mul_channelInfoDensity,
      (channelJointPMF P_X (isacForwardChannel P_S W)).sum_toReal_eq_one, one_mul,
      isacMutualInfo_def, sub_self]
  have hg_var : (∑ z : X × Y, (J z).toReal * (g z) ^ 2) = V := by
    dsimp [g, J, V, I]; rw [isacInfoVariance_def, channelInfoVariance_def]; rfl
  have hg_third : (∑ z : X × Y, (J z).toReal * |g z| ^ 3) = T := by
    dsimp [g, J, T, I]
    rw [isacInfoThirdMoment_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [channelJointPMF_apply, ENNReal.toReal_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √((n : ℝ) * V) := Real.sqrt_pos.mpr (mul_pos hn_pos hV)
  set x : ℝ := -(((n : ℝ) * I - γ) / √((n : ℝ) * V))
  have hbe := abs_sum_pi_le_sub_cdf_gaussianReal_le hn J hg_mean hg_var hg_third hV x
  have hQ : cdf (gaussianReal 0 1) x = gaussianQ (((n : ℝ) * I - γ) / √((n : ℝ) * V)) := by
    dsimp [x]; rw [← gaussianQ_eq_cdf_neg]
  let eqv : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
    { toFun := fun z i ↦ (z.1 i, z.2 i)
      invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_eq :
      (∑ z : (Fin n → X) × (Fin n → Y),
        if isacBlockInfoDensity n P_S W P_X z.1 z.2 ≤ γ then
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
        isacBlockInfoDensity n P_S W P_X (eqv.symm w).1 (eqv.symm w).2 - (n : ℝ) * I := by
      dsimp [g, eqv]
      rw [isacBlockInfoDensity_eq_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul_x : √((n : ℝ) * V) * x = -((n : ℝ) * I - γ) := by
      dsimp [x]; rw [mul_neg, mul_div_cancel₀ _ hsqrt_pos.ne']
    have hcond : (isacBlockInfoDensity n P_S W P_X (eqv.symm w).1 (eqv.symm w).2 ≤ γ) ↔
        ((√((n : ℝ) * V))⁻¹ * (∑ i : Fin n, g (w i)) ≤ x) := by
      rw [hsum_g, inv_mul_le_iff₀ hsqrt_pos, hmul_x]
      constructor <;> intro h <;> linarith
    rw [hJ_eq]; simp only [hcond]
  rw [hsum_eq, ← hQ]
  exact hbe

/-- **Upper bound on $\Pr[i(X^n; Y^n) \le \gamma]$ at $\gamma = \log_2 \mathsf{M} + \mathsf{K}
\log_2 n$ (Section VI-E, `ISAC-FBL-Homa-V15-long-arXiv.tex:770-773`)**:
$$\Pr_{P_{XY}^{\otimes n}}[i(X^n; Y^n) \le \log_2 \mathsf{M} + \mathsf{K} \log_2 n] \le
\mathbb{Q}\left(\frac{-\log_2 \mathsf{M} + n I(X; Y) -
\mathsf{K} \log_2 n}{\sqrt{n \mathsf{V}}}\right) +
\frac{27\, \mathsf{T}}{\sqrt{n \mathsf{V}^3}}.$$ -/
theorem isacBlockInfoDensity_le_prob_le_gaussianQ_add [Fintype X] [Fintype Y] {n : ℕ}
    (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    (hV : 0 < isacInfoVariance P_S W P_X) (M : ℕ) (K : ℝ) :
    let I := isacMutualInfo P_S W P_X
    let V := isacInfoVariance P_S W P_X
    let T := isacInfoThirdMoment P_S W P_X
    (∑ z : (Fin n → X) × (Fin n → Y),
      if isacBlockInfoDensity n P_S W P_X z.1 z.2 ≤ isacThresholdGamma M n K then
        (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
          (dmcExtend n (isacForwardChannel P_S W)) z).toReal
      else 0) ≤
      gaussianQ ((-Real.logb 2 (M : ℝ) + (n : ℝ) * I - K * Real.logb 2 (n : ℝ)) /
        √((n : ℝ) * V)) +
        27 * T / √((n : ℝ) * V ^ 3) := by
  intro I V T
  have hbe := (abs_le.mp (abs_isacBlockInfoDensity_le_prob_sub_gaussianQ_le hn P_S W P_X hV
    (isacThresholdGamma M n K))).2
  have harg : ((n : ℝ) * I - isacThresholdGamma M n K) / √((n : ℝ) * V) =
      (-Real.logb 2 (M : ℝ) + (n : ℝ) * I - K * Real.logb 2 (n : ℝ)) / √((n : ℝ) * V) := by
    rw [isacThresholdGamma_def]; ring
  rw [harg] at hbe
  linarith

private lemma sqrt_div_mul_self_eq_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    √(a / b) * b = √(b * a) := by
  calc √(a / b) * b
      = √(a / b) * (√b * √b) := by rw [Real.mul_self_sqrt hb.le]
    _ = (√(a / b) * √b) * √b := by ring
    _ = √(a / b * b) * √b := by rw [← Real.sqrt_mul (div_nonneg ha hb.le)]
    _ = √a * √b := by rw [div_mul_cancel₀ _ hb.ne']
    _ = √(b * a) := by rw [mul_comm, ← Real.sqrt_mul hb.le]

/-- Algebraic rescaling identity $\sqrt{b \cdot a} / b = \sqrt{a / b}$ for $a \ge 0$ and
$b > 0$. -/
lemma sqrt_mul_div_self_eq_sqrt_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    √(b * a) / b = √(a / b) := by
  rw [div_eq_iff hb.ne', eq_comm]
  exact sqrt_div_mul_self_eq_sqrt_mul ha hb

private lemma gaussianQ_achievability_add_le_iff_of_beta {n : ℕ} (hn : 1 ≤ n)
    {I V : ℝ} (hV : 0 < V) (M : ℕ) (ε K β : ℝ) (hε : ε - β ∈ Ioo (0 : ℝ) 1) :
    gaussianQ ((-Real.logb 2 (M : ℝ) + (n : ℝ) * I - K * Real.logb 2 (n : ℝ)) /
      √((n : ℝ) * V)) + β ≤ ε ↔
      Real.logb 2 (M : ℝ) / (n : ℝ) ≤
        I - √(V / (n : ℝ)) * gaussianQInv (ε - β) - K * (Real.logb 2 (n : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_nV_pos : (0 : ℝ) < √((n : ℝ) * V) := Real.sqrt_pos.mpr (mul_pos hn_pos hV)
  rw [← le_sub_iff_add_le, gaussianQ_le_iff_le_gaussianQInv hε, le_div_iff₀ hsqrt_nV_pos,
    div_le_iff₀ hn_pos]
  have hscale :
      (I - √(V / (n : ℝ)) * gaussianQInv (ε - β) -
        K * (Real.logb 2 (n : ℝ) / (n : ℝ))) * (n : ℝ) =
      (n : ℝ) * I - gaussianQInv (ε - β) * √((n : ℝ) * V) - K * Real.logb 2 (n : ℝ) := by
    calc (I - √(V / (n : ℝ)) * gaussianQInv (ε - β) -
          K * (Real.logb 2 (n : ℝ) / (n : ℝ))) * (n : ℝ)
        = (n : ℝ) * I - gaussianQInv (ε - β) * (√(V / (n : ℝ)) * (n : ℝ)) -
            K * (Real.logb 2 (n : ℝ) / (n : ℝ) * (n : ℝ)) := by ring
      _ = (n : ℝ) * I - gaussianQInv (ε - β) * √((n : ℝ) * V) - K * Real.logb 2 (n : ℝ) := by
          rw [sqrt_div_mul_self_eq_sqrt_mul hV.le hn_pos, div_mul_cancel₀ _ hn_pos.ne']
  rw [hscale]
  constructor <;> intro h <;> linarith

/-- **Gaussian tail inversion equivalence (Section VI-E,
`ISAC-FBL-Homa-V15-long-arXiv.tex:527,805-812`)**:
For `1 ≤ n`, `0 < V`, and `ε - β_u ∈ (0, 1)`,
$$\mathbb{Q}\left(\frac{-\log_2 \mathsf{M} + n I(X; Y) -
\mathsf{K} \log_2 n}{\sqrt{n \mathsf{V}}}\right) +
\beta_u \le \epsilon \iff \frac{\log_2 \mathsf{M}}{n} \le
\mathrm{achievabilityRateBound}\ P_S\ W\ P_X\ n\ \epsilon\ \mathsf{K}.$$ -/
theorem gaussianQ_achievability_add_betaUpper_le_iff [Fintype X] [Fintype Y] {n : ℕ}
    (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X)
    (hV : 0 < isacInfoVariance P_S W P_X) (M : ℕ) (ε K : ℝ)
    (hε : ε - betaUpper n K (isacInfoVariance P_S W P_X)
      (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1) :
    let I := isacMutualInfo P_S W P_X
    let V := isacInfoVariance P_S W P_X
    let T := isacInfoThirdMoment P_S W P_X
    gaussianQ ((-Real.logb 2 (M : ℝ) + (n : ℝ) * I - K * Real.logb 2 (n : ℝ)) /
      √((n : ℝ) * V)) + betaUpper n K V T ≤ ε ↔
      Real.logb 2 (M : ℝ) / (n : ℝ) ≤ achievabilityRateBound P_S W P_X n ε K :=
  gaussianQ_achievability_add_le_iff_of_beta hn hV M ε K _ hε

/-- Upper Berry–Esseen remainder $\beta_{u, 27} := \frac{1}{n^{\mathsf{K}}} +
\frac{27\, \mathsf{T}}{\sqrt{n \mathsf{V}^3}}$ with the proved Berry–Esseen constant `27` from
`PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate`. -/
def betaUpperBerryEsseen (n : ℕ) (K V T : ℝ) : ℝ :=
  1 / (n : ℝ) ^ K + 27 * T / √((n : ℝ) * V ^ 3)

/-- Definitional unfolding of `betaUpperBerryEsseen`. -/
lemma betaUpperBerryEsseen_def (n : ℕ) (K V T : ℝ) :
    betaUpperBerryEsseen n K V T = 1 / (n : ℝ) ^ K + 27 * T / √((n : ℝ) * V ^ 3) := by rfl

/-- Finite-blocklength achievability rate bound
$I(X; Y) - \sqrt{\frac{\mathsf{V}}{n}}\, \mathbb{Q}^{-1}(\epsilon - \beta_{u, 27}) -
\mathsf{K} \frac{\log_2 n}{n}$ with the proved Berry–Esseen remainder `betaUpperBerryEsseen`. -/
def achievabilityRateBoundBerryEsseen [Fintype X] [Fintype Y] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) (n : ℕ) (ε K : ℝ) : ℝ :=
  let I := isacMutualInfo P_S W P_X
  let V := isacInfoVariance P_S W P_X
  let T := isacInfoThirdMoment P_S W P_X
  I - √(V / (n : ℝ)) * gaussianQInv (ε - betaUpperBerryEsseen n K V T) -
    K * (Real.logb 2 (n : ℝ) / (n : ℝ))

/-- Definitional unfolding of `achievabilityRateBoundBerryEsseen`. -/
lemma achievabilityRateBoundBerryEsseen_def [Fintype X] [Fintype Y] (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) (n : ℕ) (ε K : ℝ) :
    achievabilityRateBoundBerryEsseen P_S W P_X n ε K =
      isacMutualInfo P_S W P_X -
        √(isacInfoVariance P_S W P_X / (n : ℝ)) *
          gaussianQInv (ε - betaUpperBerryEsseen n K (isacInfoVariance P_S W P_X)
            (isacInfoThirdMoment P_S W P_X)) -
        K * (Real.logb 2 (n : ℝ) / (n : ℝ)) := by rfl

private lemma pos_of_prod_pos_fin_local {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

/-- When an input-output sequence pair `(x, y)` has positive $n$-fold joint probability under
$P_{XY}^{\otimes n}$, `isacBlockInfoDensity` equals the base-2 log likelihood ratio
$\log_2 \frac{P_{Y^n \mid X^n}(y^n \mid x^n)}{P_{Y^n}(y^n)}$. -/
lemma isacBlockInfoDensity_eq_logb_ratio [Finite X] (n : ℕ) (P_S : PMF S)
    (W : ISACTransition X S Y Z) (P_X : PMF X) (x : Fin n → X) (y : Fin n → Y)
    (hJ_pos : 0 < (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
      (dmcExtend n (isacForwardChannel P_S W)) (x, y)).toReal) :
    0 < (PMF.pi (fun _ : Fin n ↦ P_X) x).toReal ∧
      0 < (dmcExtend n (isacForwardChannel P_S W) x y).toReal ∧
      0 < (PMF.pi (fun _ : Fin n ↦ channelOutputPMF P_X (isacForwardChannel P_S W)) y).toReal ∧
      isacBlockInfoDensity n P_S W P_X x y =
        Real.logb 2 ((dmcExtend n (isacForwardChannel P_S W) x y).toReal /
          (PMF.pi (fun _ : Fin n ↦ channelOutputPMF P_X (isacForwardChannel P_S W)) y).toReal) := by
  cases nonempty_fintype X
  let Wf := isacForwardChannel P_S W
  have hprod : 0 < (∏ j : Fin n, (P_X (x j)).toReal) *
      (∏ j : Fin n, (Wf (x j) (y j)).toReal) := by
    simpa [channelJointPMF_apply, PMF.pi_apply, dmcExtend_apply,
      ENNReal.toReal_mul, ENNReal.toReal_prod] using hJ_pos
  have hp_pos := pos_of_prod_pos_fin_local (fun _ ↦ ENNReal.toReal_nonneg)
    (pos_of_mul_pos_left hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
  have hw_pos := pos_of_prod_pos_fin_local (fun _ ↦ ENNReal.toReal_nonneg)
    (pos_of_mul_pos_right hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
  have hq_pos : ∀ i : Fin n, 0 < (channelOutputPMF P_X Wf (y i)).toReal := fun i ↦ by
    rw [toReal_channelOutputPMF_apply]
    exact lt_of_lt_of_le (mul_pos (hp_pos i) (hw_pos i))
      (Finset.single_le_sum (f := fun x' : X ↦ (P_X x').toReal * (Wf x' (y i)).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Finset.mem_univ (x i)))
  refine ⟨by rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hp_pos i,
    by rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
       exact Finset.prod_pos fun i _ ↦ hw_pos i,
    by rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hq_pos i, ?_⟩
  rw [isacBlockInfoDensity_def, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
    Real.log_prod fun i _ ↦ (div_pos (hw_pos i) (hq_pos i)).ne', Finset.sum_div,
    blockInfoDensity_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [channelInfoDensity_def, Real.logb]

/-- Missed-detection probability `(channelThresholdSet n P_X W γ)ᶜ` is bounded by the block
information density lower-tail probability $\Pr_{P_{XY}^{\otimes n}}[i(X^n; Y^n) \le \gamma]$. -/
theorem channelThresholdSet_compl_prob_le_isacBlockInfoDensity_le [Fintype X] [Fintype Y]
    (n : ℕ) (P_S : PMF S) (W : ISACTransition X S Y Z) (P_X : PMF X) (γ : ℝ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n P_X (isacForwardChannel P_S W) γ)ᶜ.indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
          (dmcExtend n (isacForwardChannel P_S W)) z).toReal) z) ≤
      ∑ z : (Fin n → X) × (Fin n → Y),
        if isacBlockInfoDensity n P_S W P_X z.1 z.2 ≤ γ then
          (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
            (dmcExtend n (isacForwardChannel P_S W)) z).toReal
        else 0 := by
  let Wf := isacForwardChannel P_S W
  let J := channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X) (dmcExtend n Wf)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
  by_cases hmem : (x, y) ∈ (channelThresholdSet n P_X Wf γ)ᶜ
  · rw [Set.indicator_of_mem hmem]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := J (x, y))) with hJ0 | hJ_pos
    · dsimp [J] at hJ0; rw [← hJ0]; split_ifs <;> exact le_rfl
    · obtain ⟨_, hwn_pos, hqn_pos, hbid_eq⟩ :=
        isacBlockInfoDensity_eq_logb_ratio n P_S W P_X x y hJ_pos
      have hratio_le : (dmcExtend n Wf x y).toReal /
          (PMF.pi (fun _ : Fin n ↦ channelOutputPMF P_X Wf) y).toReal ≤ (2 : ℝ) ^ γ :=
        (div_le_iff₀ hqn_pos).mpr (by simpa [mem_channelThresholdSet_iff] using hmem)
      have hbid_le : isacBlockInfoDensity n P_S W P_X x y ≤ γ := by
        rw [hbid_eq, Real.logb]
        have hlog := Real.log_le_log (div_pos hwn_pos hqn_pos) hratio_le
        rw [Real.log_rpow zero_lt_two] at hlog
        exact (div_le_iff₀ hlog2).mpr (by linarith)
      simp only [hbid_le, ↓reduceIte]; exact le_rfl
  · rw [Set.indicator_of_notMem hmem]
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- **Theorem 1 Finite-Blocklength Random-Coding Achievability (`\label{th1}`, Section IV &
Section VI, `ISAC-FBL-Homa-V15-long-arXiv.tex:524-535,738-822`)**:
For any blocklength `1 ≤ n`, message count `1 ≤ M`, constant `K : ℝ`, input distribution `P_X`
with positive channel dispersion `0 < isacInfoVariance P_S W P_X` and `ε - β_{u, 27} ∈ (0, 1)`
satisfying
$\frac{1}{n} \log_2 \mathsf{M} \le \mathrm{achievabilityRateBoundBerryEsseen}\ P_S\ W\ P_X\ n\
\epsilon\ \mathsf{K}$ (`\eqref{eq:Ru}`) and `expectedSymbolwiseDistortion P_S W d P_X ≤ D`
(`\eqref{eq:D}`):
1. Over the i.i.d.\ random codebook ensemble $\mathcal{C} \sim (P_X^{\otimes n})^{\otimes
   \mathsf{M}}$, the explicit threshold-decoding ISAC code family
   `isacThresholdBlockCode hM P_S W d P_X (isacThresholdGamma M n K)` simultaneously achieves
   ensemble-expected decoding error probability
   $\mathbb{E}_{\mathcal{C}}[\epsilon^{(n)}(\mathcal{C})] \le \epsilon$ and ensemble-expected state
   estimation distortion $\mathbb{E}_{\mathcal{C}}[\Delta^{(n)}(\mathcal{C})] \le \mathsf{D}$; and
2. There exists a deterministic $(n, \mathsf{M})$ ISAC block code `C` in the ensemble (equipped with
   `symbolwiseBlockEstimator`) achieving decoding error probability
   `isacFeedbackErrorProb P_S W C.toFeedbackCode ≤ ε`. -/
theorem exists_isacBlockCode_of_achievabilityRateBoundBerryEsseen [Fintype X] [Fintype S]
    [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z) (d : S → S_hat → ℝ)
    (P_X : PMF X) (hV : 0 < isacInfoVariance P_S W P_X) {D ε K : ℝ}
    (hε : ε - betaUpperBerryEsseen n K (isacInfoVariance P_S W P_X)
      (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1)
    (hR : Real.logb 2 (M : ℝ) / (n : ℝ) ≤ achievabilityRateBoundBerryEsseen P_S W P_X n ε K)
    (hD : expectedSymbolwiseDistortion P_S W d P_X ≤ D) :
    let codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ PMF.pi fun _ : Fin n ↦ P_X
    let γ := isacThresholdGamma M n K
    (∑ c : Fin M → (Fin n → X),
      (codePMF c).toReal *
        isacFeedbackErrorProb P_S W
          (isacThresholdBlockCode hM P_S W d P_X γ c).toFeedbackCode ≤ ε) ∧
    (∀ dec : (Fin M → (Fin n → X)) → (Fin n → Y) → Fin M,
      (∑ c : Fin M → (Fin n → X),
        (codePMF c).toReal *
          isacFeedbackDistortion P_S W d
            ({ encoder := c
               decoder := dec c
               estimator := symbolwiseBlockEstimator P_S W d } :
              ISACBlockCode X Y Z S_hat n M).toFeedbackCode) ≤ D) ∧
      ∃ C : ISACBlockCode X Y Z S_hat n M,
        C.estimator = symbolwiseBlockEstimator P_S W d ∧
          isacFeedbackErrorProb P_S W C.toFeedbackCode ≤ ε := by
  intro codePMF γ
  let I := isacMutualInfo P_S W P_X
  let V := isacInfoVariance P_S W P_X
  let T := isacInfoThirdMoment P_S W P_X
  have h1 := channelThresholdSet_compl_prob_le_isacBlockInfoDensity_le n P_S W P_X γ
  have h2 := isacBlockInfoDensity_le_prob_le_gaussianQ_add hn P_S W P_X hV M K
  have h3 := mul_two_rpow_neg_isacThresholdGamma hM hn K
  have hsum_le :
      (∑ z : (Fin n → X) × (Fin n → Y),
        (channelThresholdSet n P_X (isacForwardChannel P_S W) γ)ᶜ.indicator
          (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
            (dmcExtend n (isacForwardChannel P_S W)) z).toReal) z) +
        (M : ℝ) * (2 : ℝ) ^ (-γ) ≤
      gaussianQ ((-Real.logb 2 (M : ℝ) + (n : ℝ) * I - K * Real.logb 2 (n : ℝ)) /
        √((n : ℝ) * V)) + betaUpperBerryEsseen n K V T := by
    rw [betaUpperBerryEsseen_def]; linarith
  have herr_bound :
      (∑ z : (Fin n → X) × (Fin n → Y),
        (channelThresholdSet n P_X (isacForwardChannel P_S W) γ)ᶜ.indicator
          (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_X)
            (dmcExtend n (isacForwardChannel P_S W)) z).toReal) z) +
        (M : ℝ) * (2 : ℝ) ^ (-γ) ≤ ε :=
    hsum_le.trans ((gaussianQ_achievability_add_le_iff_of_beta hn hV M ε K _ hε).mpr hR)
  have hens_err :
      (∑ c : Fin M → (Fin n → X),
        (codePMF c).toReal *
          isacFeedbackErrorProb P_S W
            (isacThresholdBlockCode hM P_S W d P_X γ c).toFeedbackCode) ≤ ε :=
    (sum_randomCodebook_isacThresholdBlockCode_errorProb_le n hM P_S W d P_X γ).trans herr_bound
  obtain ⟨c₀, hc₀⟩ := exists_le_of_pmf_expectation_le codePMF hens_err
  exact ⟨hens_err,
    fun dec ↦ (sum_randomCodebook_isacFeedbackDistortion_eq hn hM P_S W d P_X dec).trans_le hD,
    isacThresholdBlockCode hM P_S W d P_X γ c₀, rfl, hc₀⟩

/-- **Deterministic `IsAchievableISACBlock` consequence of Theorem 1 under single-letter expected
distortion `\eqref{eq:D}`**:
For any nonnegative per-symbol distortion `hd : ∀ s s_hat, 0 ≤ d s s_hat`, target distortion
`0 < D`, target decoding error `0 < ε`, and Markov expurgation weight `η ∈ (0, 1)` such that the
random-codebook rate satisfies
`R ≤ log_2 M / n ≤ achievabilityRateBoundBerryEsseen P_S W P_X n ((1 - η) * ε) K` and the
single-letter expected distortion satisfies `expectedSymbolwiseDistortion P_S W d P_X ≤ η * D`, the
normalized joint objective $\epsilon^{(n)}(\mathcal{C}) / \epsilon + \Delta^{(n)}(\mathcal{C}) /
\mathsf{D}$ has ensemble expectation at most $(1 - \eta) + \eta = 1$, so there exists a single
deterministic non-adaptive ISAC block code `C` simultaneously satisfying
`isacFeedbackErrorProb P_S W C.toFeedbackCode ≤ ε` and
`isacFeedbackDistortion P_S W d C.toFeedbackCode ≤ D` (`IsAchievableISACBlock P_S W d n R D ε`). -/
theorem isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen [Fintype X] [Fintype S]
    [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    {d : S → S_hat → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat)
    (P_X : PMF X) (hV : 0 < isacInfoVariance P_S W P_X) {R D ε K η : ℝ}
    (hD_pos : 0 < D) (hε_pos : 0 < ε)
    (hε : (1 - η) * ε - betaUpperBerryEsseen n K (isacInfoVariance P_S W P_X)
      (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1)
    (hR_low : R ≤ Real.logb 2 (M : ℝ) / (n : ℝ))
    (hR : Real.logb 2 (M : ℝ) / (n : ℝ) ≤
      achievabilityRateBoundBerryEsseen P_S W P_X n ((1 - η) * ε) K)
    (hD : expectedSymbolwiseDistortion P_S W d P_X ≤ η * D) :
    IsAchievableISACBlock P_S W d n R D ε := by
  let codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ PMF.pi fun _ : Fin n ↦ P_X
  let γ := isacThresholdGamma M n K
  let C_c (c : Fin M → (Fin n → X)) := isacThresholdBlockCode hM P_S W d P_X γ c
  obtain ⟨hens_err, hens_dist_all, _⟩ :=
    exists_isacBlockCode_of_achievabilityRateBoundBerryEsseen hn hM P_S W d P_X hV hε hR hD
  have hens_dist :
      (∑ c : Fin M → (Fin n → X),
        (codePMF c).toReal * isacFeedbackDistortion P_S W d (C_c c).toFeedbackCode) ≤ η * D :=
    hens_dist_all (fun c ↦ (C_c c).decoder)
  have hjoint_exp :
      (∑ c : Fin M → (Fin n → X),
        (codePMF c).toReal *
          (isacFeedbackErrorProb P_S W (C_c c).toFeedbackCode / ε +
            isacFeedbackDistortion P_S W d (C_c c).toFeedbackCode / D)) ≤ 1 := by
    have hsplit :
        (∑ c : Fin M → (Fin n → X),
          (codePMF c).toReal *
            (isacFeedbackErrorProb P_S W (C_c c).toFeedbackCode / ε +
              isacFeedbackDistortion P_S W d (C_c c).toFeedbackCode / D)) =
        (∑ c : Fin M → (Fin n → X),
          (codePMF c).toReal * isacFeedbackErrorProb P_S W (C_c c).toFeedbackCode) / ε +
        (∑ c : Fin M → (Fin n → X),
          (codePMF c).toReal * isacFeedbackDistortion P_S W d (C_c c).toFeedbackCode) / D := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsplit]
    have h1 : (∑ c : Fin M → (Fin n → X),
        (codePMF c).toReal * isacFeedbackErrorProb P_S W (C_c c).toFeedbackCode) / ε ≤ 1 - η :=
      (div_le_iff₀ hε_pos).mpr hens_err
    have h2 : (∑ c : Fin M → (Fin n → X),
        (codePMF c).toReal * isacFeedbackDistortion P_S W d (C_c c).toFeedbackCode) / D ≤ η :=
      (div_le_iff₀ hD_pos).mpr hens_dist
    linarith
  obtain ⟨c₀, hc₀⟩ := exists_le_of_pmf_expectation_le codePMF hjoint_exp
  have herr_nn : 0 ≤ isacFeedbackErrorProb P_S W (C_c c₀).toFeedbackCode / ε :=
    div_nonneg (isacFeedbackErrorProb_nonneg P_S W (C_c c₀).toFeedbackCode) hε_pos.le
  have hdist_nn : 0 ≤ isacFeedbackDistortion P_S W d (C_c c₀).toFeedbackCode / D :=
    div_nonneg (isacFeedbackDistortion_nonneg P_S W hd (C_c c₀).toFeedbackCode) hD_pos.le
  refine ⟨M, C_c c₀, hM, hR_low, ?_, ?_⟩
  · exact (div_le_one hε_pos).mp (by linarith)
  · exact (div_le_one hD_pos).mp (by linarith)

/-- **Deterministic `IsAchievableISACFeedback` consequence of Theorem 1 under single-letter expected
distortion `\eqref{eq:D}`**:
Under the hypotheses of `isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen`, the triple
`(R, D, ε)` is achievable at blocklength `n` in the Definition 1 causal-feedback model
(`IsAchievableISACFeedback P_S W d n R D ε`). -/
theorem isAchievableISACFeedback_of_achievabilityRateBoundBerryEsseen [Fintype X] [Fintype S]
    [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P_S : PMF S) (W : ISACTransition X S Y Z)
    {d : S → S_hat → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat)
    (P_X : PMF X) (hV : 0 < isacInfoVariance P_S W P_X) {R D ε K η : ℝ}
    (hD_pos : 0 < D) (hε_pos : 0 < ε)
    (hε : (1 - η) * ε - betaUpperBerryEsseen n K (isacInfoVariance P_S W P_X)
      (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1)
    (hR_low : R ≤ Real.logb 2 (M : ℝ) / (n : ℝ))
    (hR : Real.logb 2 (M : ℝ) / (n : ℝ) ≤
      achievabilityRateBoundBerryEsseen P_S W P_X n ((1 - η) * ε) K)
    (hD : expectedSymbolwiseDistortion P_S W d P_X ≤ η * D) :
    IsAchievableISACFeedback P_S W d n R D ε :=
  (isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen
    hn hM P_S W hd P_X hV hD_pos hε_pos hε hR_low hR hD).isAchievableISACFeedback

private lemma exists_nat_rate_between_sub_one_div {n : ℕ} (hn : 1 ≤ n)
    {R_u : ℝ} (hRu : 0 ≤ R_u) :
    ∃ M : ℕ, 1 ≤ M ∧ R_u - 1 / (n : ℝ) ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
      Real.logb 2 (M : ℝ) / (n : ℝ) ≤ R_u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hlt : (n : ℝ) * R_u < 1
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [Nat.cast_one, Real.logb_one, zero_div]
      have hRu_lt : R_u < 1 / (n : ℝ) := (lt_div_iff₀' hn_pos).mpr hlt
      linarith
    · rw [Nat.cast_one, Real.logb_one, zero_div]
      exact hRu
  · have hge : 1 ≤ (n : ℝ) * R_u := not_lt.mp hlt
    let y : ℝ := (2 : ℝ) ^ ((n : ℝ) * R_u)
    have hy_ge2 : (2 : ℝ) ≤ y :=
      (Real.rpow_one (2 : ℝ)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le (one_lt_two : (1 : ℝ) < 2).le hge)
    let M : ℕ := Nat.floor y
    have hM_one : 1 ≤ M :=
      (Nat.one_le_floor_iff y).mpr ((one_lt_two : (1 : ℝ) < 2).le.trans hy_ge2)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_one
    have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R_u) :=
      Nat.floor_le (Real.rpow_pos_of_pos zero_lt_two ((n : ℝ) * R_u)).le
    have hy_sub_le : (2 : ℝ) ^ ((n : ℝ) * R_u - 1) ≤ (M : ℝ) := by
      have hpow : (2 : ℝ) ^ ((n : ℝ) * R_u - 1) = y / 2 :=
        Real.rpow_sub_one zero_lt_two.ne' ((n : ℝ) * R_u)
      have hlt_M1 : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
      linarith
    refine ⟨M, hM_one, ?_, ?_⟩
    · rw [le_div_iff₀ hn_pos, sub_mul, one_div_mul_cancel hn_pos.ne', mul_comm R_u (n : ℝ)]
      exact (Real.le_logb_iff_rpow_le (one_lt_two : (1 : ℝ) < 2) hM_pos).mpr hy_sub_le
    · rw [div_le_iff₀ hn_pos, mul_comm R_u (n : ℝ)]
      exact (Real.logb_le_iff_le_rpow (one_lt_two : (1 : ℝ) < 2) hM_pos).mpr hM_le

/-- **Quantization-free `IsAchievableISACBlock` corollary of Theorem 1**:
Omits the integer message-count parameter `M` from
`isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen` by choosing `M = 1` when
$n R_u < 1$ and $M = \lfloor 2^{n R_u} \rfloor$ when $1 \le n R_u$, incurring at most a
$1 / n$ rate rounding loss when
$R_u = \mathrm{achievabilityRateBoundBerryEsseen}\ P_S\ W\ P_X\ n\ ((1 - \eta) \epsilon)\
\mathsf{K} \ge 0$. -/
theorem isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div
    [Fintype X] [Fintype S] [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat]
    {n : ℕ} (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z)
    {d : S → S_hat → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat)
    (P_X : PMF X) (hV : 0 < isacInfoVariance P_S W P_X) {R D ε K η : ℝ}
    (hD_pos : 0 < D) (hε_pos : 0 < ε)
    (hε : (1 - η) * ε - betaUpperBerryEsseen n K (isacInfoVariance P_S W P_X)
      (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1)
    (hRu_nn : 0 ≤ achievabilityRateBoundBerryEsseen P_S W P_X n ((1 - η) * ε) K)
    (hR : R ≤ achievabilityRateBoundBerryEsseen P_S W P_X n ((1 - η) * ε) K - 1 / (n : ℝ))
    (hD : expectedSymbolwiseDistortion P_S W d P_X ≤ η * D) :
    IsAchievableISACBlock P_S W d n R D ε := by
  obtain ⟨M, hM, hM_low, hM_hi⟩ := exists_nat_rate_between_sub_one_div hn hRu_nn
  exact isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen hn hM P_S W hd P_X hV
    hD_pos hε_pos hε (hR.trans hM_low) hM_hi hD

/-- **Quantization-free `IsAchievableISACFeedback` corollary of Theorem 1**:
Causal-feedback consequence of
`isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`, yielding
`IsAchievableISACFeedback P_S W d n R D ε` without an integer-`M` quantization hypothesis. -/
theorem isAchievableISACFeedback_of_le_achievabilityRateBoundBerryEsseen_sub_one_div
    [Fintype X] [Fintype S] [Fintype Y] [Fintype Z] [Fintype S_hat] [Nonempty S_hat]
    {n : ℕ} (hn : 1 ≤ n) (P_S : PMF S) (W : ISACTransition X S Y Z)
    {d : S → S_hat → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat)
    (P_X : PMF X) (hV : 0 < isacInfoVariance P_S W P_X) {R D ε K η : ℝ}
    (hD_pos : 0 < D) (hε_pos : 0 < ε)
    (hε : (1 - η) * ε - betaUpperBerryEsseen n K (isacInfoVariance P_S W P_X)
      (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1)
    (hRu_nn : 0 ≤ achievabilityRateBoundBerryEsseen P_S W P_X n ((1 - η) * ε) K)
    (hR : R ≤ achievabilityRateBoundBerryEsseen P_S W P_X n ((1 - η) * ε) K - 1 / (n : ℝ))
    (hD : expectedSymbolwiseDistortion P_S W d P_X ≤ η * D) :
    IsAchievableISACFeedback P_S W d n R D ε :=
  (isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div
    hn P_S W hd P_X hV hD_pos hε_pos hε hRu_nn hR hD).isAchievableISACFeedback

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 1**:
Constructs uniform binary state law `P_S : PMF Bool`, the three-input noiseless ISAC channel
`W` with partial state feedback ($Y = X$, and $Z = S$ if $X = 0$ else $\mathrm{false}$), Hamming
distortion `d`, and input distribution `P_X : PMF (Fin 3)` with weights $(1/2, 1/4, 1/4)$ at
`n = 1048576` ($2^{20}$), `M = 2`, `K = 1`, `η = 1 / 4`, `ε = 3 / 4`, `D = 1`, and
`R = 1 / 1048576` (with `isacInfoVariance P_S W P_X = 1 / 4` and
`isacInfoThirdMoment P_S W P_X = 1 / 8`), jointly witnessing all hypotheses and conclusions of
Theorem 1 (`isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen`,
`isAchievableISACFeedback_of_achievabilityRateBoundBerryEsseen`, and their quantization-free
`-1/n` corollaries). -/
theorem exists_joint_witness_theorem1 :
    ∃ (P_S : PMF Bool) (W : ISACTransition (Fin 3) Bool (Fin 3) Bool)
      (d : Bool → Bool → ℝ) (P_X : PMF (Fin 3)),
      (∀ s s_hat : Bool, 0 ≤ d s s_hat) ∧
      0 < isacInfoVariance P_S W P_X ∧
      (1 - (1 / 4 : ℝ)) * (3 / 4) - betaUpperBerryEsseen 1048576 1
        (isacInfoVariance P_S W P_X) (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1 ∧
      (1 / 1048576 : ℝ) ≤ Real.logb 2 ((2 : ℕ) : ℝ) / (1048576 : ℝ) ∧
      Real.logb 2 ((2 : ℕ) : ℝ) / (1048576 : ℝ) ≤
        achievabilityRateBoundBerryEsseen P_S W P_X 1048576 ((1 - (1 / 4 : ℝ)) * (3 / 4)) 1 ∧
      (1 / 1048576 : ℝ) ≤
        achievabilityRateBoundBerryEsseen P_S W P_X 1048576 ((1 - (1 / 4 : ℝ)) * (3 / 4)) 1 -
          1 / (1048576 : ℝ) ∧
      expectedSymbolwiseDistortion P_S W d P_X ≤ (1 / 4 : ℝ) * 1 ∧
      IsAchievableISACBlock P_S W d 1048576 (1 / 1048576) 1 (3 / 4) ∧
      IsAchievableISACFeedback P_S W d 1048576 (1 / 1048576) 1 (3 / 4) := by
  let P_S : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])
  let W : ISACTransition (Fin 3) Bool (Fin 3) Bool :=
    fun x s ↦ PMF.pure (x, if x = 0 then s else false)
  let d : Bool → Bool → ℝ := fun s s_hat ↦ if s = s_hat then 0 else 1
  let P_X : PMF (Fin 3) :=
    PMF.ofFintype (fun x : Fin 3 ↦
      if x = 0 then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (1 / 4)) <| by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hd_nn : ∀ s s_hat : Bool, 0 ≤ d s s_hat := fun s s_hat ↦ by
    dsimp [d]; split_ifs <;> norm_num
  have hPS : ∀ s : Bool, (P_S s).toReal = 1 / 2 := fun s ↦ by
    change ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hPX : ∀ x : Fin 3, (P_X x).toReal = if x = 0 then 1 / 2 else 1 / 4 := fun x ↦ by
    change (if x = 0 then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (1 / 4)).toReal = _
    split_ifs <;> norm_num
  have hWf : ∀ x : Fin 3, isacForwardChannel P_S W x = PMF.pure x := fun x ↦ by
    rw [isacForwardChannel_def]
    simp_rw [show ∀ s : Bool, isacStateOutputKernel W x s = PMF.pure x from fun _ ↦ by
      rw [isacStateOutputKernel_def]; dsimp [W]; rw [PMF.pure_map]]
    have hsum : P_S true + P_S false = 1 := by
      dsimp [P_S]; exact ENNReal.inv_two_add_inv_two
    ext y
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, ← add_mul, hsum, one_mul]
  have hq : ∀ y : Fin 3, channelOutputPMF P_X (isacForwardChannel P_S W) y = P_X y := fun y ↦ by
    rw [channelOutputPMF_def, show isacForwardChannel P_S W = PMF.pure from funext hWf,
      PMF.bind_pure]
  have hinfo : ∀ x y : Fin 3,
      isacInfoDensity P_S W P_X x y = if x = y then -Real.logb 2 (P_X x).toReal else 0 := by
    intro x y
    rw [isacInfoDensity_def, channelInfoDensity_def, hWf x, hq y]
    by_cases hxy : x = y
    · subst hxy; simp [PMF.pure_apply, one_div, Real.logb_inv]
    · simp [hxy, PMF.pure_apply, Ne.symm hxy]
  have hdiag : ∀ f : Fin 3 → Fin 3 → ℝ,
      (∑ x : Fin 3, ∑ y : Fin 3,
        (P_X x).toReal * (isacForwardChannel P_S W x y).toReal * f x y) =
      ∑ x : Fin 3, (P_X x).toReal * f x x := fun f ↦ by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [hWf]
    rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [PMF.pure_apply, h])
      (fun h ↦ absurd (Finset.mem_univ x) h)]
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one]
  have hlog2_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb, div_self (Real.log_pos one_lt_two).ne']
  have hlog2_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, Real.logb,
      Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hI : isacMutualInfo P_S W P_X = 3 / 2 := by
    rw [← sum_isacInfoDensity_eq_isacMutualInfo, hdiag]
    simp only [hinfo, ↓reduceIte, Fin.sum_univ_three, hPX, Fin.isValue, Fin.reduceEq,
      hlog2_half, hlog2_quarter]
    norm_num
  have hV_eq : isacInfoVariance P_S W P_X = 1 / 4 := by
    rw [isacInfoVariance_eq_sum_sq_sub_sq, hI, hdiag]
    simp only [hWf, hq, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_div, Real.logb_inv,
      Fin.sum_univ_three, hPX, Fin.isValue, Fin.reduceEq]
    rw [show Real.logb 2 (2 : ℝ) = 1 from by
        rw [Real.logb, div_self (Real.log_pos one_lt_two).ne'],
      show Real.logb 2 (4 : ℝ) = 2 from by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb, Real.log_pow]
        push_cast; rw [mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']]
    norm_num
  have hV_pos : 0 < isacInfoVariance P_S W P_X := by rw [hV_eq]; norm_num
  have hT_eq : isacInfoThirdMoment P_S W P_X = 1 / 8 := by
    rw [isacInfoThirdMoment_def, hdiag]
    simp only [hinfo, ↓reduceIte, hI, Fin.sum_univ_three, hPX, Fin.isValue, Fin.reduceEq,
      hlog2_half, hlog2_quarter]
    norm_num
  have hbeta_eq :
      betaUpperBerryEsseen 1048576 1 (isacInfoVariance P_S W P_X)
        (isacInfoThirdMoment P_S W P_X) =
      1 / 1048576 + 27 / 1024 := by
    rw [hV_eq, hT_eq, betaUpperBerryEsseen_def, Nat.cast_ofNat, Real.rpow_one,
      show (1048576 : ℝ) * (1 / 4 : ℝ) ^ 3 = (128 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hu_ge :
      (1 / 2 : ℝ) ≤ (1 - (1 / 4 : ℝ)) * (3 / 4) -
        betaUpperBerryEsseen 1048576 1 (isacInfoVariance P_S W P_X)
          (isacInfoThirdMoment P_S W P_X) := by
    rw [hbeta_eq]; norm_num
  have hε_mem :
      (1 - (1 / 4 : ℝ)) * (3 / 4) -
        betaUpperBerryEsseen 1048576 1 (isacInfoVariance P_S W P_X)
          (isacInfoThirdMoment P_S W P_X) ∈ Ioo (0 : ℝ) 1 := by
    rw [hbeta_eq]; norm_num
  have hQ_nonpos :
      gaussianQInv ((1 - (1 / 4 : ℝ)) * (3 / 4) -
        betaUpperBerryEsseen 1048576 1 (isacInfoVariance P_S W P_X)
          (isacInfoThirdMoment P_S W P_X)) ≤ 0 := by
    rw [← gaussianQInv_half]
    rcases eq_or_lt_of_le hu_ge with heq | hlt
    · rw [heq]
    · exact (strictAntiOn_gaussianQInv (by norm_num) hε_mem hlt).le
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat, Real.logb, div_self (Real.log_pos one_lt_two).ne']
  have hlogn : Real.logb 2 ((1048576 : ℕ) : ℝ) = 20 := by
    rw [show ((1048576 : ℕ) : ℝ) = (2 : ℝ) ^ (20 : ℕ) by norm_num, Real.logb, Real.log_pow]
    push_cast; rw [mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hRu_ge :
      3 / 2 - 20 / 1048576 ≤
        achievabilityRateBoundBerryEsseen P_S W P_X 1048576 ((1 - (1 / 4 : ℝ)) * (3 / 4)) 1 := by
    rw [achievabilityRateBoundBerryEsseen_def, hI, hlogn, Nat.cast_ofNat]
    have hmul_nonpos :
        √(isacInfoVariance P_S W P_X / 1048576) *
          gaussianQInv ((1 - (1 / 4 : ℝ)) * (3 / 4) -
            betaUpperBerryEsseen 1048576 1 (isacInfoVariance P_S W P_X)
              (isacInfoThirdMoment P_S W P_X)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hQ_nonpos
    linarith
  have hR_low : (1 / 1048576 : ℝ) ≤ Real.logb 2 ((2 : ℕ) : ℝ) / (1048576 : ℝ) := by
    rw [hlog2]
  have hR_mid :
      Real.logb 2 ((2 : ℕ) : ℝ) / (1048576 : ℝ) ≤
        achievabilityRateBoundBerryEsseen P_S W P_X 1048576 ((1 - (1 / 4 : ℝ)) * (3 / 4)) 1 := by
    rw [hlog2]; linarith
  have hR_sub :
      (1 / 1048576 : ℝ) ≤
        achievabilityRateBoundBerryEsseen P_S W P_X 1048576 ((1 - (1 / 4 : ℝ)) * (3 / 4)) 1 -
          1 / (1048576 : ℝ) := by
    linarith
  have hfk : ∀ (x : Fin 3) (s : Bool),
      isacFeedbackKernel W x s = PMF.pure (if x = 0 then s else false) := fun x s ↦ by
    rw [isacFeedbackKernel_def]; dsimp [W]; rw [PMF.pure_map]
  have hcost0 : symbolDistortionCost P_S W d 0 = 0 := by
    rw [symbolDistortionCost_eq_sum_symbolwiseJointRisk, Fintype.sum_bool]
    have hrisk : ∀ z : Bool, symbolwiseJointRisk P_S W d 0 z
        (optimalSymbolwiseEstimator P_S W d 0 z) = 0 := fun z ↦ by
      refine le_antisymm ?_ ?_
      · refine (symbolwiseJointRisk_optimalSymbolwiseEstimator_le P_S W d 0 z z).trans_eq ?_
        rw [symbolwiseJointRisk_def, Fintype.sum_bool]
        simp_rw [hfk]
        cases z <;> simp [d, PMF.pure_apply]
      · rw [symbolwiseJointRisk_def]
        exact Finset.sum_nonneg fun s _ ↦
          mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd_nn s _)
    rw [hrisk true, hrisk false, add_zero]
  have hcost_nz : ∀ {x : Fin 3}, x ≠ 0 → symbolDistortionCost P_S W d x = 1 / 2 := fun {x} hx ↦ by
    rw [symbolDistortionCost_eq_sum_symbolwiseJointRisk, Fintype.sum_bool]
    have htrue : symbolwiseJointRisk P_S W d x true
        (optimalSymbolwiseEstimator P_S W d x true) = 0 := by
      rw [symbolwiseJointRisk_def, Fintype.sum_bool]
      simp [hfk, hx, PMF.pure_apply]
    have hfalse : symbolwiseJointRisk P_S W d x false
        (optimalSymbolwiseEstimator P_S W d x false) = 1 / 2 := by
      rw [symbolwiseJointRisk_def, Fintype.sum_bool]
      simp_rw [hPS, hfk, ite_eq_right_iff.mpr (fun h ↦ absurd h hx), PMF.pure_apply]
      cases optimalSymbolwiseEstimator P_S W d x false <;> simp [d]
    rw [htrue, hfalse, zero_add]
  have hD_le : expectedSymbolwiseDistortion P_S W d P_X ≤ (1 / 4 : ℝ) * 1 := by
    rw [expectedSymbolwiseDistortion_eq_sum_symbolDistortionCost, Fin.sum_univ_three, hcost0,
      hcost_nz (by decide : (1 : Fin 3) ≠ 0), hcost_nz (by decide : (2 : Fin 3) ≠ 0),
      hPX, hPX, hPX]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hblock : IsAchievableISACBlock P_S W d 1048576 (1 / 1048576) 1 (3 / 4) :=
    isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen (by decide : 1 ≤ 1048576)
      (by decide : 1 ≤ 2) P_S W hd_nn P_X hV_pos (by norm_num) (by norm_num) hε_mem
      hR_low hR_mid hD_le
  have hfb : IsAchievableISACFeedback P_S W d 1048576 (1 / 1048576) 1 (3 / 4) :=
    hblock.isAchievableISACFeedback
  exact ⟨P_S, W, d, P_X, hd_nn, hV_pos, hε_mem, hR_low, hR_mid, hR_sub, hD_le, hblock, hfb⟩

/-- **Two-codebook counterexample to simultaneous deterministic extraction without Markov
expurgation slack**:
For any positive thresholds `0 < ε` and `0 < D`, there exist a 2-element probability distribution
`μ : PMF Bool` and nonnegative functions `err dist : Bool → ℝ` satisfying the separate expectation
bounds $\mathbb{E}_\mu[\mathrm{err}] \le \epsilon$ and $\mathbb{E}_\mu[\mathrm{dist}] \le
\mathsf{D}$, yet no single realization $b \in \mathrm{Bool}$ simultaneously satisfies
$\mathrm{err}(b) \le \epsilon$ and $\mathrm{dist}(b) \le \mathsf{D}$. -/
theorem exists_pmf_expectation_le_not_exists_joint_le {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ (μ : PMF Bool) (err dist : Bool → ℝ),
      (∀ b, 0 ≤ err b) ∧ (∀ b, 0 ≤ dist b) ∧
        (∑ b : Bool, (μ b).toReal * err b ≤ ε) ∧
        (∑ b : Bool, (μ b).toReal * dist b ≤ D) ∧
        ¬ ∃ b : Bool, err b ≤ ε ∧ dist b ≤ D := by
  let μ : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])
  let err : Bool → ℝ := fun b ↦ if b then 0 else 2 * ε
  let dist : Bool → ℝ := fun b ↦ if b then 2 * D else 0
  have hμ : ∀ b : Bool, (μ b).toReal = 1 / 2 := fun b ↦ by
    dsimp [μ]; rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  refine ⟨μ, err, dist, fun b ↦ by cases b <;> dsimp [err] <;> linarith,
    fun b ↦ by cases b <;> dsimp [dist] <;> linarith, ?_, ?_, ?_⟩
  · rw [Fintype.sum_bool, hμ, hμ]; dsimp [err]; linarith
  · rw [Fintype.sum_bool, hμ, hμ]; dsimp [dist]; linarith
  · rintro ⟨b, herr, hdist⟩
    cases b <;> dsimp [err, dist] at herr hdist <;> linarith

end Achievability

end Papers.arxiv_2401_15752

end

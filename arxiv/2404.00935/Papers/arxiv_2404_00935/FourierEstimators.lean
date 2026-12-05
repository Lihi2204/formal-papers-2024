module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Yosef Rinott, Tomer Shoham,
   "Random Circuit Sampling: Fourier Expansion and Statistics", arXiv:2404.00935 (v1),
   https://arxiv.org/abs/2404.00935. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00935.NoiseModels
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Moments
public import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Statistical Estimators via Fourier–Walsh Expansion for Random Circuit Sampling

Formalizes Section 2.2 and Section 4 of Kalai,
Rinott, and Shoham (`arXiv:2404.00935v1`): homogeneous degree-$k$ Walsh–Fourier projections $P_k$,
the level-attenuated noise model $\sum_{k=0}^n \alpha_k P_k$, level-$k$ energy norms $\gamma_k$,
empirical sample counts $A(x)$, $\mathcal{F}_{\mathrm{XEB}}$ and its degree-$k$ refinement $U_k$,
Walsh–Fourier formulas for $U_k$ and $\Lambda_k$ (including the top-degree $k = n$ parity ratio),
the three-component mixture model, fast Walsh–Fourier readout correlations, and unbiasedness of
the normalized level-$k$ estimator under multinomial sampling.

## Main declarations

- `Papers.arxiv_2404_00935.fourierCoeff_fourierLevelProj_fin`,
  `Papers.arxiv_2404_00935.cubeInner_fourierLevelProj_walshChar_of_card_ne`,
  `Papers.arxiv_2404_00935.sum_fourierLevelProj_eq`,
  `Papers.arxiv_2404_00935.fourierLevelProj_zero_prob`,
  `Papers.arxiv_2404_00935.fourierLevelModel`,
  `Papers.arxiv_2404_00935.googleNoiseDist_eq_fourierLevelModel`,
  `Papers.arxiv_2404_00935.twoParamNoiseDist_eq_fourierLevelModel`: degree-$k$ projections $P_k$
  and level-attenuated Walsh–Fourier noise models.
- `Papers.arxiv_2404_00935.gammaLevel`, `Papers.arxiv_2404_00935.sampleCounts`,
  `Papers.arxiv_2404_00935.fxebSample`, `Papers.arxiv_2404_00935.fxebCounts`,
  `Papers.arxiv_2404_00935.levelStatU`, `Papers.arxiv_2404_00935.levelStatUCounts`,
  `Papers.arxiv_2404_00935.sum_levelStatU_Icc`,
  `Papers.arxiv_2404_00935.fxebSample_eq_sum_levelStatU`: $\gamma_k$, empirical counts, $U_k$,
  and $\mathcal{F}_{\mathrm{XEB}} = \frac{2^n}{N} \sum_{k=1}^n U_k$.
- `Papers.arxiv_2404_00935.levelStatU_eq_sum_fourierCoeff`,
  `Papers.arxiv_2404_00935.paperLambdaEstimator`,
  `Papers.arxiv_2404_00935.normLambdaEstimator`,
  `Papers.arxiv_2404_00935.normLambdaEstimator_top`,
  `Papers.arxiv_2404_00935.evenWeightSampleCount`,
  `Papers.arxiv_2404_00935.oddWeightSampleCount`,
  `Papers.arxiv_2404_00935.fourierCoeff_sampleCountsReal_univ`: spectral evaluation of $U_k$ and
  $\Lambda_k$, top-degree ratio, and Hamming-parity count formula for $\widehat{A}([n])$.
- `Papers.arxiv_2404_00935.generalNoiseMixture`,
  `Papers.arxiv_2404_00935.sampleMean_unnormReadoutSignal_eq_sum_fourierCoeff`,
  `Papers.arxiv_2404_00935.map_sampleCounts_pi_categoricalMeasure`,
  `Papers.arxiv_2404_00935.integral_levelStatUCounts_multinomialMeasure`,
  `Papers.arxiv_2404_00935.integral_normLambdaEstimator_eq`,
  `Papers.arxiv_2404_00935.integral_normLambdaEstimator_googleNoise`,
  `Papers.arxiv_2404_00935.integral_normLambdaEstimator_twoParamNoise`: schematic noise mixture,
  readout-signal Fourier correlation, and multinomial unbiasedness of `normLambdaEstimator`.

## Source correspondence

- `main.tex` (`arXiv:2404.00935v1`):
  - Section 2.2 `\label{e:fxeb}` (lines 405–415): `fxebSample`, `fxebCounts`,
    `fxebSample_eq_fxebCounts`.
  - Section 4.1 `\label{s:stat-fourier}`, `\label{e:noisy-fourier}` (lines 762–784):
    `fourierCoeff_fourierLevelProj_fin`, `sum_fourierLevelProj_eq`, `fourierLevelProj_zero_prob`,
    `fourierLevelModel`, `fourierCoeff_fourierLevelModel`, `sum_fourierLevelModel`,
    `googleNoiseDist_eq_fourierLevelModel`, `twoParamNoiseDist_eq_fourierLevelModel`.
  - Section 4.2 `\label{e:Lambda}` (lines 788–828): `gammaLevel`, `gammaLevel_eq_fourierWeight`,
    `gammaLevel_eq_cubeInner_self`, `gammaLevel_eq_cubeLpNorm_sq`, `sampleCounts`,
    `sampleCountsReal`, `levelStatU`, `levelStatUCounts`, `sum_levelStatU_Icc`,
    `fxebSample_eq_sum_levelStatU`, `paperLambdaEstimator`, `normLambdaEstimator`.
  - Section 4.3 (lines 865–906): `cubeInner_fourierLevelProj_walshChar_of_card_ne`,
    `levelStatU_eq_sum_fourierCoeff`, `normLambdaEstimator_eq_sum_fourierCoeff`,
    `normLambdaEstimator_top`, `paperLambdaEstimator_top`, `evenWeightSampleCount`,
    `oddWeightSampleCount`, `fourierCoeff_sampleCountsReal_univ`.
  - Section 4.4 `\label{s:fourier-readout}`, `\label{e:V-phiro}` (lines 922–973) and Section 3
    `\label{eq:reference_readout}` (line 599): `generalNoiseMixture`,
    `generalNoiseMixture_uniform_eq_twoParamNoiseDist`,
    `sampleMean_unnormReadoutSignal_eq_cubeInner`,
    `sampleMean_unnormReadoutSignal_eq_sum_fourierCoeff`,
    `map_sampleCounts_pi_categoricalMeasure`, `integral_levelStatUCounts_multinomialMeasure`,
    `integral_normLambdaEstimator_eq`, `integral_normLambdaEstimator_googleNoise`,
    `integral_normLambdaEstimator_twoParamNoise`.

## Formalization Notes

In Section 4.2 (`arXiv:2404.00935v1`, `main.tex:808`), subtracting $U_0 = N / 2^n$ from
$\sum_{k=0}^n U_k = \sum_{i=1}^N P(z_i)$ gives $\sum_{k=1}^n U_k = \sum_{i=1}^N P(z_i) - N / 2^n$
(`sum_levelStatU_Icc`), making $\mathcal{F}_{\mathrm{XEB}} = \frac{2^n}{N} \sum_{k=1}^n U_k$
(`main.tex:810`, `fxebSample_eq_sum_levelStatU`) hold with exact equality. In Sections 4.2–4.4
(`main.tex:825, 881, 892, 894, 963–966`), the literal ratio $U_k / \gamma_k$
(`paperLambdaEstimator`) differs by $2^n N$ from the unbiased estimator $U_k / (2^n N \gamma_k)$
(`normLambdaEstimator`), which satisfies $\Lambda_n = \frac{1}{N} \frac{\widehat{A}([n])}{
\widehat{P}([n])}$ (`main.tex:892`, `normLambdaEstimator_top`) under
$\widehat{f}(S) = 2^{-n} \sum_x f(x)\,W_S(x)$; see `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2404_00935

open scoped BigOperators NNReal
open BooleanFunction Convexity MeasureTheory

/-! ### Section 4.1: Homogeneous Fourier–Walsh Projections and Level-Attenuated Noise Models -/

section Section4LevelModel

private lemma univ_boolCube_eq (n : ℕ) :
    (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (Fin n → Bool) Pi.instFintype) := by
  ext x; simp [@Finset.mem_univ _ Pi.instFintype]

private lemma cubeExpect_fin_eq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    cubeExpect f = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x := by
  rw [cubeExpect_def, Fintype.card_fin, univ_boolCube_eq, div_eq_inv_mul]

private lemma cubeInner_fin_eq {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    cubeInner f g = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x * g x := by
  rw [cubeInner_def, cubeExpect_fin_eq]

/-- Walsh–Fourier coefficients of the homogeneous degree-$k$ projection $P_k$:
$\widehat{P_k}(S) = \widehat{P}(S)$ if $|S| = k$ and $0$ otherwise. -/
theorem fourierCoeff_fourierLevelProj_fin {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fourierLevelProj k P) S = if S.card = k then fourierCoeff P S else 0 := by
  change fourierCoeff (fun x ↦ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    fourierCoeff P T * walshChar T x) S = _
  rw [fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  split_ifs with hS
  · rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
      (fun hm ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) hm)]; simp
  · refine Finset.sum_eq_zero fun T hT ↦ ?_
    simp [show T ≠ S from fun h ↦ hS (h ▸ (Finset.mem_powersetCard.mp hT).2)]

/-- Orthogonality $\langle P_k, W_S \rangle = 0$ against Walsh characters of degree $|S| \ne k$. -/
theorem cubeInner_fourierLevelProj_walshChar_of_card_ne {n : ℕ} (k : ℕ)
    (P : (Fin n → Bool) → ℝ) {S : Finset (Fin n)} (hS : S.card ≠ k) :
    cubeInner (fourierLevelProj k P) (walshChar S) = 0 := by
  rw [← fourierCoeff_def, fourierCoeff_fourierLevelProj_fin]; simp [hS]

/-- Homogeneous Walsh–Fourier level decomposition $P(x) = \sum_{k=0}^n P_k(x)$ on $\Omega_n$. -/
theorem sum_fourierLevelProj_eq {n : ℕ} (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (∑ k ∈ Finset.range (n + 1), fourierLevelProj k P x) = P x := by
  simpa [noiseOp_one, Fintype.card_fin] using (noiseOp_eq_sum_fourierLevelProj 1 P x).symm

/-- For any probability distribution $P$ on $\Omega_n$, the degree-$0$ projection $P_0$ is the
uniform distribution $P_0(x) = 2^{-n}$. -/
theorem fourierLevelProj_zero_prob {n : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) (x : Fin n → Bool) :
    fourierLevelProj 0 P x = ((2 : ℝ) ^ n)⁻¹ := by
  rw [fourierLevelProj_def, Finset.powersetCard_zero, Finset.sum_singleton, walshChar_empty,
    mul_one, fourierCoeff_prob_empty hP]

/-- Level-attenuated Walsh–Fourier model $\sum_{k=0}^n \alpha_k\,P_k(x)$ multiplying each degree-$k$
Walsh–Fourier component $P_k$ of $P$ by a level multiplier $\alpha_k \in \mathbb{R}$. -/
def fourierLevelModel {n : ℕ} (α : ℕ → ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), α k * fourierLevelProj k P x

lemma fourierLevelModel_def {n : ℕ} (α : ℕ → ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    fourierLevelModel α P x = ∑ k ∈ Finset.range (n + 1), α k * fourierLevelProj k P x := by rfl

@[simp, grind =]
lemma fourierLevelModel_apply {n : ℕ} (α : ℕ → ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    fourierLevelModel α P x = ∑ k ∈ Finset.range (n + 1), α k * fourierLevelProj k P x := by rfl

/-- Walsh–Fourier coefficients
$\widehat{\sum_{k=0}^n \alpha_k P_k}(S) = \alpha_{|S|}\,\widehat{P}(S)$ of `fourierLevelModel`. -/
theorem fourierCoeff_fourierLevelModel {n : ℕ} (α : ℕ → ℝ) (P : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fourierLevelModel α P) S = α S.card * fourierCoeff P S := by
  change fourierCoeff (fun x ↦ ∑ k ∈ Finset.range (n + 1), α k * fourierLevelProj k P x) S = _
  rw [fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_fourierLevelProj_fin]
  have hmem : S.card ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (S.card_le_univ.trans_eq (Fintype.card_fin n)))
  rw [Finset.sum_eq_single S.card (fun k _ hk ↦ by simp [hk.symm]) (fun hm ↦ absurd hmem hm)]; simp

/-- Homogeneous degree-$k$ projection $(\sum_{m=0}^n \alpha_m P_m)_k = \alpha_k\,P_k$. -/
theorem fourierLevelProj_fourierLevelModel {n : ℕ} (k : ℕ) (α : ℕ → ℝ)
    (P : (Fin n → Bool) → ℝ) :
    fourierLevelProj k (fourierLevelModel α P) = fun x ↦ α k * fourierLevelProj k P x := by
  ext x; rw [fourierLevelProj_def, fourierLevelProj_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS ↦ by
    rw [fourierCoeff_fourierLevelModel, (Finset.mem_powersetCard.mp hS).2, mul_assoc]

/-- Total mass $\sum_{x \in \Omega_n} \sum_{k=0}^n \alpha_k\,P_k(x) = \alpha_0$ when
$\sum_x P(x) = 1$. -/
theorem sum_fourierLevelModel {n : ℕ} (α : ℕ → ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    ∑ x : Fin n → Bool, fourierLevelModel α P x = α 0 := by
  have h0 := fourierCoeff_fourierLevelModel α P ∅
  rw [Finset.card_empty, fourierCoeff_prob_empty hP, fourierCoeff_empty, cubeExpect_fin_eq] at h0
  have h2 : ((2 : ℝ) ^ n)⁻¹ ≠ 0 := by positivity
  simpa [mul_comm] using (mul_left_inj' h2).mp (by simpa [mul_comm] using h0)

private lemma eq_of_fourierCoeff_eq {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (h : ∀ S : Finset (Fin n), fourierCoeff f S = fourierCoeff g S) (x : Fin n → Bool) :
    f x = g x := by
  rw [fourier_inversion f x, fourier_inversion g x]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [h S]

/-- Google's basic noise model $\phi P + (1 - \phi) 2^{-n}$ on a probability distribution $P$ is
`fourierLevelModel` with $\alpha_0 = 1$ and $\alpha_k = \phi$ for $k \ge 1$. -/
theorem googleNoiseDist_eq_fourierLevelModel {n : ℕ} (φ : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) (x : Fin n → Bool) :
    googleNoiseDist φ P x = fourierLevelModel (fun k ↦ if k = 0 then 1 else φ) P x := by
  refine eq_of_fourierCoeff_eq (fun S ↦ ?_) x
  rw [fourierCoeff_fourierLevelModel]
  by_cases hS : S.Nonempty
  · simp [fourierCoeff_googleNoiseDist_of_nonempty φ P hS, Finset.card_ne_zero.mpr hS]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, (fourierCoeff_googleNoiseDist_empty φ hP).1,
      (fourierCoeff_googleNoiseDist_empty φ hP).2]; simp

/-- The two-parameter noise model $s\,T_{1-2q}(P) + (1 - s) 2^{-n}$ on a probability distribution
$P$ is `fourierLevelModel` with $\alpha_0 = 1$ and $\alpha_k = s\,(1 - 2q)^k$ for $k \ge 1$. -/
theorem twoParamNoiseDist_eq_fourierLevelModel {n : ℕ} (s q : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) (x : Fin n → Bool) :
    twoParamNoiseDist s q P x =
      fourierLevelModel (fun k ↦ if k = 0 then 1 else s * (1 - 2 * q) ^ k) P x := by
  refine eq_of_fourierCoeff_eq (fun S ↦ ?_) x
  rw [fourierCoeff_fourierLevelModel]
  by_cases hS : S.Nonempty
  · simp [fourierCoeff_twoParamNoiseDist_of_nonempty s q P hS, Finset.card_ne_zero.mpr hS]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, fourierCoeff_twoParamNoiseDist_empty s q hP,
      fourierCoeff_prob_empty hP]; simp

end Section4LevelModel

/-! ### Section 4.2 & Section 2.2: $\gamma_k$, Sample Counts, $U_k$, and $\mathcal{F}_{XEB}$ -/

section Section4LevelStatistics

private lemma cubeInner_fourierLevelProj_right {n : ℕ} (k : ℕ) (f g : (Fin n → Bool) → ℝ) :
    cubeInner f (fourierLevelProj k g) = cubeInner (fourierLevelProj k f) g := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_fourierLevelProj_fin, fourierCoeff_fourierLevelProj_fin]; split_ifs <;> ring

/-- Level-$k$ Walsh–Fourier energy parameter $\gamma_k(P) := \langle P, P_k \rangle$. -/
def gammaLevel {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) : ℝ :=
  cubeInner P (fourierLevelProj k P)

lemma gammaLevel_def {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) :
    gammaLevel k P = cubeInner P (fourierLevelProj k P) := by rfl

@[simp, grind =]
lemma gammaLevel_apply {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) :
    gammaLevel k P = cubeInner P (fourierLevelProj k P) := by rfl

/-- Spectral identity $\gamma_k(P) = \sum_{|S| = k} \widehat{P}(S)^2$ equating `gammaLevel` with
`BooleanFunction.fourierWeight`. -/
theorem gammaLevel_eq_fourierWeight {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) :
    gammaLevel k P = fourierWeight k P := by
  rw [gammaLevel_def, plancherel, fourierWeight_def, ← Finset.univ_filter_card_eq,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeff_fourierLevelProj_fin]; split_ifs <;> ring

/-- Orthogonality identity $\gamma_k(P) = \langle P_k, P_k \rangle$ for the degree-$k$
projection. -/
theorem gammaLevel_eq_cubeInner_self {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) :
    gammaLevel k P = cubeInner (fourierLevelProj k P) (fourierLevelProj k P) := by
  rw [gammaLevel_eq_fourierWeight, plancherel, fourierWeight_def, ← Finset.univ_filter_card_eq,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeff_fourierLevelProj_fin]; split_ifs <;> ring

/-- Squared $L^2$ norm identity $\gamma_k(P) = \|P_k\|_2^2$ on $\Omega_n$. -/
theorem gammaLevel_eq_cubeLpNorm_sq {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) :
    gammaLevel k P = cubeLpNorm 2 (fourierLevelProj k P) ^ 2 := by
  rw [cubeLpNorm_two_sq, gammaLevel_eq_cubeInner_self, cubeInner_def]; simp only [sq]

/-- Nonnegativity $0 \le \gamma_k(P)$ of the level-$k$ energy parameter. -/
theorem gammaLevel_nonneg {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) :
    0 ≤ gammaLevel k P :=
  (gammaLevel_eq_fourierWeight k P).symm ▸ fourierWeight_nonneg k P

/-- Degree-$0$ energy $\gamma_0(P) = 2^{-2n}$ of any probability distribution $P$ on $\Omega_n$. -/
theorem gammaLevel_zero_prob {n : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    gammaLevel 0 P = ((2 : ℝ) ^ n)⁻¹ ^ 2 := by
  rw [gammaLevel_eq_fourierWeight, fourierWeight_zero_eq, ← fourierCoeff_empty,
    fourierCoeff_prob_empty hP]

/-- Positive-degree energy sum $\sum_{k=1}^n \gamma_k(P) = 2^{-n} \sum_x P(x)^2 - 2^{-2n}$ for a
probability distribution $P$ on $\Omega_n$. -/
theorem sum_gammaLevel_Icc_eq {n : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    ∑ k ∈ Finset.Icc 1 n, gammaLevel k P =
      ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → Bool, P x ^ 2) - ((2 : ℝ) ^ n)⁻¹ ^ 2 := by
  simp_rw [gammaLevel_eq_fourierWeight]
  have hvar := cubeVar_eq_sum_fourierWeight P
  rw [Fintype.card_fin] at hvar
  rw [← hvar, cubeVar_eq_sub, cubeExpect_fin_eq, ← fourierCoeff_empty, fourierCoeff_prob_empty hP]

/-- Empirical bitstring count $A(x) = |\{j \in \{0, \dots, N - 1\} : z_j = x\}|$ of a sample
$z : \mathrm{Fin}\,N \to \Omega_n$. -/
def sampleCounts {n N : ℕ} (z : Fin N → (Fin n → Bool)) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun j ↦ z j = x)).card

lemma sampleCounts_def {n N : ℕ} (z : Fin N → (Fin n → Bool)) (x : Fin n → Bool) :
    sampleCounts z x = (Finset.univ.filter (fun j ↦ z j = x)).card := by rfl

@[simp, grind =]
lemma sampleCounts_apply {n N : ℕ} (z : Fin N → (Fin n → Bool)) (x : Fin n → Bool) :
    sampleCounts z x = (Finset.univ.filter (fun j ↦ z j = x)).card := by rfl

/-- Real-valued empirical bitstring count $A(x) \in \mathbb{R}$ of $z : \mathrm{Fin}\,N \to
\Omega_n$. -/
def sampleCountsReal {n N : ℕ} (z : Fin N → (Fin n → Bool)) (x : Fin n → Bool) : ℝ :=
  (sampleCounts z x : ℝ)

lemma sampleCountsReal_def {n N : ℕ} (z : Fin N → (Fin n → Bool)) (x : Fin n → Bool) :
    sampleCountsReal z x = (sampleCounts z x : ℝ) := by rfl

@[simp, grind =]
lemma sampleCountsReal_apply {n N : ℕ} (z : Fin N → (Fin n → Bool)) (x : Fin n → Bool) :
    sampleCountsReal z x = ((Finset.univ.filter (fun j ↦ z j = x)).card : ℝ) := by rfl

/-- The empirical counts $\sum_{x \in \Omega_n} A(x)$ sum to the sample size $N$. -/
theorem sum_sampleCounts {n N : ℕ} (z : Fin N → (Fin n → Bool)) :
    ∑ x : Fin n → Bool, sampleCounts z x = N := by
  simp_rw [sampleCounts_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Fiberwise empirical sum identity $\sum_{j=1}^N g(z_j) = \sum_{x \in \Omega_n} A(x)\,g(x)$. -/
theorem sum_sample_eq_sum_sampleCounts {n N : ℕ} (g : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) :
    ∑ j : Fin N, g (z j) = ∑ x : Fin n → Bool, sampleCountsReal z x * g x := by
  simp_rw [sampleCountsReal_apply, Finset.card_filter, Nat.cast_sum, Finset.sum_mul,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Inner-product representation $\sum_{j=1}^N g(z_j) = 2^n \langle A, g \rangle$. -/
theorem sum_sample_eq_two_pow_mul_cubeInner {n N : ℕ} (g : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) :
    ∑ j : Fin N, g (z j) = (2 : ℝ) ^ n * cubeInner (sampleCountsReal z) g := by
  rw [sum_sample_eq_sum_sampleCounts, cubeInner_fin_eq, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- Linear cross-entropy fidelity estimator
$\mathcal{F}_{\mathrm{XEB}}(z) = \frac{1}{N} \sum_{j=1}^N 2^n P(z_j) - 1$ on an ordered sample. -/
def fxebSample {n N : ℕ} (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) : ℝ :=
  (N : ℝ)⁻¹ * (∑ j : Fin N, (2 : ℝ) ^ n * P (z j)) - 1

lemma fxebSample_def {n N : ℕ} (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) :
    fxebSample P z = (N : ℝ)⁻¹ * (∑ j : Fin N, (2 : ℝ) ^ n * P (z j)) - 1 := by rfl

@[simp, grind =]
lemma fxebSample_apply {n N : ℕ} (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) :
    fxebSample P z = (N : ℝ)⁻¹ * (∑ j : Fin N, (2 : ℝ) ^ n * P (z j)) - 1 := by rfl

/-- Count-vector formulation $\mathcal{F}_{\mathrm{XEB}}(A) = \frac{2^n}{N} \sum_{x \in \Omega_n}
A(x)\,P(x) - 1$ of the linear cross-entropy estimator. -/
def fxebCounts {n : ℕ} (P : (Fin n → Bool) → ℝ) (N : ℕ) (counts : (Fin n → Bool) → ℕ) : ℝ :=
  (2 : ℝ) ^ n * (N : ℝ)⁻¹ * (∑ x : Fin n → Bool, (counts x : ℝ) * P x) - 1

lemma fxebCounts_def {n : ℕ} (P : (Fin n → Bool) → ℝ) (N : ℕ) (counts : (Fin n → Bool) → ℕ) :
    fxebCounts P N counts =
      (2 : ℝ) ^ n * (N : ℝ)⁻¹ * (∑ x : Fin n → Bool, (counts x : ℝ) * P x) - 1 := by rfl

@[simp, grind =]
lemma fxebCounts_apply {n : ℕ} (P : (Fin n → Bool) → ℝ) (N : ℕ) (counts : (Fin n → Bool) → ℕ) :
    fxebCounts P N counts =
      (2 : ℝ) ^ n * (N : ℝ)⁻¹ * (∑ x : Fin n → Bool, (counts x : ℝ) * P x) - 1 := by rfl

/-- Agreement of the sample-sequence and count-vector formulations of
$\mathcal{F}_{\mathrm{XEB}}$. -/
theorem fxebSample_eq_fxebCounts {n N : ℕ} (P : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) :
    fxebSample P z = fxebCounts P N (sampleCounts z) := by
  rw [fxebSample_def, fxebCounts_def, ← Finset.mul_sum, sum_sample_eq_sum_sampleCounts]
  simp_rw [sampleCountsReal_def]; ring

/-- Unnormalized degree-$k$ sample statistic $U_k(z) = \sum_{j=1}^N P_k(z_j)$. -/
def levelStatU {n N : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) : ℝ :=
  ∑ j : Fin N, fourierLevelProj k P (z j)

lemma levelStatU_def {n N : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) :
    levelStatU k P z = ∑ j : Fin N, fourierLevelProj k P (z j) := by rfl

@[simp, grind =]
lemma levelStatU_apply {n N : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) :
    levelStatU k P z = ∑ j : Fin N, fourierLevelProj k P (z j) := by rfl

/-- Count-vector formulation $U_k(A) = \sum_{x \in \Omega_n} A(x)\,P_k(x)$ of $U_k$. -/
def levelStatUCounts {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) (counts : (Fin n → Bool) → ℕ) : ℝ :=
  ∑ x : Fin n → Bool, (counts x : ℝ) * fourierLevelProj k P x

lemma levelStatUCounts_def {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    (counts : (Fin n → Bool) → ℕ) :
    levelStatUCounts k P counts = ∑ x : Fin n → Bool, (counts x : ℝ) * fourierLevelProj k P x := by
  rfl

@[simp, grind =]
lemma levelStatUCounts_apply {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    (counts : (Fin n → Bool) → ℕ) :
    levelStatUCounts k P counts = ∑ x : Fin n → Bool, (counts x : ℝ) * fourierLevelProj k P x := by
  rfl

/-- Agreement of the sample-sequence and count-vector formulations of $U_k$. -/
theorem levelStatU_eq_levelStatUCounts {n N : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) :
    levelStatU k P z = levelStatUCounts k P (sampleCounts z) := by
  rw [levelStatU_def, sum_sample_eq_sum_sampleCounts, levelStatUCounts_def]; rfl

/-- Degree-$0$ statistic $U_0(z) = N / 2^n$ for any probability distribution $P$ on $\Omega_n$. -/
theorem levelStatU_zero_prob {n N : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) (z : Fin N → (Fin n → Bool)) :
    levelStatU 0 P z = (N : ℝ) / (2 : ℝ) ^ n := by
  simp [levelStatU_apply, fourierLevelProj_zero_prob hP, div_eq_mul_inv]

/-- Count-vector degree-$0$ statistic $U_0(A) = N / 2^n$ when $\sum_x P(x) = 1$ and
$\sum_x A(x) = N$. -/
theorem levelStatUCounts_zero_prob {n N : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) {counts : (Fin n → Bool) → ℕ}
    (hc : ∑ x : Fin n → Bool, counts x = N) :
    levelStatUCounts 0 P counts = (N : ℝ) / (2 : ℝ) ^ n := by
  simp_rw [levelStatUCounts_def, fourierLevelProj_zero_prob hP, ← Finset.sum_mul,
    ← Nat.cast_sum, hc, div_eq_mul_inv]

/-- Full-degree sum $\sum_{k=0}^n U_k(z) = \sum_{j=1}^N P(z_j)$ across all Walsh–Fourier levels. -/
theorem sum_levelStatU_range {n N : ℕ} (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) :
    ∑ k ∈ Finset.range (n + 1), levelStatU k P z = ∑ j : Fin N, P (z j) := by
  simp_rw [levelStatU_def]; rw [Finset.sum_comm]; simp_rw [sum_fourierLevelProj_eq]

/-- Positive-degree sum $\sum_{k=1}^n U_k(z) = \sum_{j=1}^N P(z_j) - N / 2^n$ for a probability
distribution $P$ on $\Omega_n$, accounting for the degree-$0$ baseline $U_0 = N / 2^n$. -/
theorem sum_levelStatU_Icc {n N : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) (z : Fin N → (Fin n → Bool)) :
    ∑ k ∈ Finset.Icc 1 n, levelStatU k P z = (∑ j : Fin N, P (z j)) - (N : ℝ) / (2 : ℝ) ^ n := by
  have htot := sum_levelStatU_range P z
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), levelStatU_zero_prob hP] at htot; linarith

/-- Positive-degree count sum $\sum_{k=1}^n U_k(A) = \sum_{x \in \Omega_n} A(x)\,P(x) - N / 2^n$
when $\sum_x P(x) = 1$ and $\sum_x A(x) = N$. -/
theorem sum_levelStatUCounts_Icc {n N : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) {counts : (Fin n → Bool) → ℕ}
    (hc : ∑ x : Fin n → Bool, counts x = N) :
    ∑ k ∈ Finset.Icc 1 n, levelStatUCounts k P counts =
      (∑ x : Fin n → Bool, (counts x : ℝ) * P x) - (N : ℝ) / (2 : ℝ) ^ n := by
  have htot : ∑ k ∈ Finset.range (n + 1), levelStatUCounts k P counts =
      ∑ x : Fin n → Bool, (counts x : ℝ) * P x := by
    simp_rw [levelStatUCounts_def]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, sum_fourierLevelProj_eq]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), levelStatUCounts_zero_prob hP hc] at htot; linarith

/-- Exact Walsh–Fourier degree refinement of the linear cross-entropy estimator: for $N \ne 0$ and
$\sum_x P(x) = 1$, $\mathcal{F}_{\mathrm{XEB}}(z) = \frac{2^n}{N} \sum_{k=1}^n U_k(z)$. -/
theorem fxebSample_eq_sum_levelStatU {n N : ℕ} (hN : N ≠ 0) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) (z : Fin N → (Fin n → Bool)) :
    fxebSample P z = ((2 : ℝ) ^ n / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 n, levelStatU k P z := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [sum_levelStatU_Icc hP, fxebSample_def, ← Finset.mul_sum]; field_simp [hNr, h2]

/-- Count-vector Walsh–Fourier degree refinement of $\mathcal{F}_{\mathrm{XEB}}$: for $N \ne 0$,
$\sum_x P(x) = 1$, and $\sum_x A(x) = N$,
$\mathcal{F}_{\mathrm{XEB}}(A) = \frac{2^n}{N} \sum_{k=1}^n U_k(A)$. -/
theorem fxebCounts_eq_sum_levelStatUCounts {n N : ℕ} (hN : N ≠ 0) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) {counts : (Fin n → Bool) → ℕ}
    (hc : ∑ x : Fin n → Bool, counts x = N) :
    fxebCounts P N counts =
      ((2 : ℝ) ^ n / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 n, levelStatUCounts k P counts := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [sum_levelStatUCounts_Icc hP hc, fxebCounts_def]; field_simp [hNr, h2]

end Section4LevelStatistics

/-! ### Section 4.3: Walsh–Fourier Description of $U_k$, $\Lambda_k$, and Top-Degree Parity -/

section Section4FourierLambda

/-- Walsh–Fourier spectral formula $U_k(A) = 2^n \sum_{|S| = k} \widehat{A}(S)\,\widehat{P}(S)$
without materializing $P_k$. -/
theorem levelStatUCounts_eq_sum_fourierCoeff {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    (counts : (Fin n → Bool) → ℕ) :
    levelStatUCounts k P counts =
      (2 : ℝ) ^ n * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        fourierCoeff (fun x ↦ (counts x : ℝ)) S * fourierCoeff P S := by
  have hinner : levelStatUCounts k P counts =
      (2 : ℝ) ^ n * cubeInner (fun x ↦ (counts x : ℝ)) (fourierLevelProj k P) := by
    rw [levelStatUCounts_def, cubeInner_fin_eq, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [hinner, plancherel, ← Finset.univ_filter_card_eq, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeff_fourierLevelProj_fin]; split_ifs <;> ring

/-- Walsh–Fourier spectral formula $U_k(z) = 2^n \sum_{|S| = k} \widehat{A}(S)\,\widehat{P}(S)$,
where $A = \mathrm{sampleCountsReal}\,z$. -/
theorem levelStatU_eq_sum_fourierCoeff {n N : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) :
    levelStatU k P z =
      (2 : ℝ) ^ n * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        fourierCoeff (sampleCountsReal z) S * fourierCoeff P S := by
  rw [levelStatU_eq_levelStatUCounts, levelStatUCounts_eq_sum_fourierCoeff]; rfl

/-- Unnormalized literal ratio $\Lambda_k^{\mathrm{raw}}(A) := U_k(A) / \gamma_k(P)$. -/
def paperLambdaEstimator {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    (counts : (Fin n → Bool) → ℕ) : ℝ :=
  levelStatUCounts k P counts / gammaLevel k P

lemma paperLambdaEstimator_def {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    (counts : (Fin n → Bool) → ℕ) :
    paperLambdaEstimator k P counts = levelStatUCounts k P counts / gammaLevel k P := by rfl

@[simp, grind =]
lemma paperLambdaEstimator_apply {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    (counts : (Fin n → Bool) → ℕ) :
    paperLambdaEstimator k P counts =
      (∑ x : Fin n → Bool, (counts x : ℝ) * fourierLevelProj k P x) /
        cubeInner P (fourierLevelProj k P) := by rfl

/-- Normalized unbiased degree-$k$ attenuation estimator
$\Lambda_k(A) := \frac{U_k(A)}{2^n N\,\gamma_k(P)}$ under sample size $N$. -/
def normLambdaEstimator {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) : ℝ :=
  levelStatUCounts k P counts / ((2 : ℝ) ^ n * (N : ℝ) * gammaLevel k P)

lemma normLambdaEstimator_def {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) :
    normLambdaEstimator k P N counts =
      levelStatUCounts k P counts / ((2 : ℝ) ^ n * (N : ℝ) * gammaLevel k P) := by rfl

@[simp, grind =]
lemma normLambdaEstimator_apply {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) :
    normLambdaEstimator k P N counts =
      (∑ x : Fin n → Bool, (counts x : ℝ) * fourierLevelProj k P x) /
        ((2 : ℝ) ^ n * (N : ℝ) * cubeInner P (fourierLevelProj k P)) := by rfl

/-- Walsh–Fourier spectral representation of `normLambdaEstimator`: for $N \ne 0$ and
$\gamma_k(P) \ne 0$,
$\Lambda_k(A) = \frac{1}{N\,\gamma_k(P)} \sum_{|S| = k} \widehat{A}(S)\,\widehat{P}(S)$. -/
theorem normLambdaEstimator_eq_sum_fourierCoeff {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    {N : ℕ} (hN : N ≠ 0) (counts : (Fin n → Bool) → ℕ) (hγ : gammaLevel k P ≠ 0) :
    normLambdaEstimator k P N counts =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        fourierCoeff (fun x ↦ (counts x : ℝ)) S * fourierCoeff P S) /
        ((N : ℝ) * gammaLevel k P) := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hden2 : (N : ℝ) * gammaLevel k P ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hN) hγ
  have hden1 : (2 : ℝ) ^ n * (N : ℝ) * gammaLevel k P ≠ 0 := by
    simpa [mul_assoc] using mul_ne_zero h2 hden2
  rw [normLambdaEstimator_def, levelStatUCounts_eq_sum_fourierCoeff, div_eq_div_iff hden1 hden2]
  ring

private lemma powersetCard_univ_fin (n : ℕ) :
    (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
  simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))

/-- Top-degree ($k = n$) ratio formula for `normLambdaEstimator`: when $N \ne 0$ and
$\widehat{P}([n]) \ne 0$, $\Lambda_n(A) = \frac{1}{N} \frac{\widehat{A}([n])}{\widehat{P}([n])}$. -/
theorem normLambdaEstimator_top {n : ℕ} (P : (Fin n → Bool) → ℝ) {N : ℕ} (hN : N ≠ 0)
    (counts : (Fin n → Bool) → ℕ) (hPn : fourierCoeff P Finset.univ ≠ 0) :
    normLambdaEstimator n P N counts =
      (N : ℝ)⁻¹ *
        (fourierCoeff (fun x ↦ (counts x : ℝ)) Finset.univ / fourierCoeff P Finset.univ) := by
  have hγ_eq : gammaLevel n P = fourierCoeff P Finset.univ ^ 2 := by
    rw [gammaLevel_eq_fourierWeight, fourierWeight_def, powersetCard_univ_fin, Finset.sum_singleton]
  have hγ : gammaLevel n P ≠ 0 := hγ_eq ▸ pow_ne_zero 2 hPn
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [normLambdaEstimator_eq_sum_fourierCoeff n P hN counts hγ, powersetCard_univ_fin,
    Finset.sum_singleton, hγ_eq]
  field_simp [hNr, hPn]

/-- Top-degree ($k = n$) ratio formula $U_n(A) / \gamma_n(P) = 2^n \frac{\widehat{A}([n])}{
\widehat{P}([n])}$ for `paperLambdaEstimator` when $\widehat{P}([n]) \ne 0$. -/
theorem paperLambdaEstimator_top {n : ℕ} (P : (Fin n → Bool) → ℝ)
    (counts : (Fin n → Bool) → ℕ) (hPn : fourierCoeff P Finset.univ ≠ 0) :
    paperLambdaEstimator n P counts =
      (2 : ℝ) ^ n *
        (fourierCoeff (fun x ↦ (counts x : ℝ)) Finset.univ / fourierCoeff P Finset.univ) := by
  have hγ_eq : gammaLevel n P = fourierCoeff P Finset.univ ^ 2 := by
    rw [gammaLevel_eq_fourierWeight, fourierWeight_def, powersetCard_univ_fin, Finset.sum_singleton]
  rw [paperLambdaEstimator_def, levelStatUCounts_eq_sum_fourierCoeff, powersetCard_univ_fin,
    Finset.sum_singleton, hγ_eq]
  field_simp [hPn]

/-- Number of sampled bitstrings in $z_1, \dots, z_N$ having an even number of ones. -/
def evenWeightSampleCount {n N : ℕ} (z : Fin N → (Fin n → Bool)) : ℕ :=
  (Finset.univ.filter (fun j ↦ Even (∑ i : Fin n, (z j i).toNat))).card

lemma evenWeightSampleCount_def {n N : ℕ} (z : Fin N → (Fin n → Bool)) :
    evenWeightSampleCount z =
      (Finset.univ.filter (fun j ↦ Even (∑ i : Fin n, (z j i).toNat))).card := by rfl

@[simp, grind =]
lemma evenWeightSampleCount_apply {n N : ℕ} (z : Fin N → (Fin n → Bool)) :
    evenWeightSampleCount z =
      (Finset.univ.filter (fun j ↦ Even (∑ i : Fin n, (z j i).toNat))).card := by rfl

/-- Number of sampled bitstrings in $z_1, \dots, z_N$ having an odd number of ones. -/
def oddWeightSampleCount {n N : ℕ} (z : Fin N → (Fin n → Bool)) : ℕ :=
  (Finset.univ.filter (fun j ↦ Odd (∑ i : Fin n, (z j i).toNat))).card

lemma oddWeightSampleCount_def {n N : ℕ} (z : Fin N → (Fin n → Bool)) :
    oddWeightSampleCount z =
      (Finset.univ.filter (fun j ↦ Odd (∑ i : Fin n, (z j i).toNat))).card := by rfl

@[simp, grind =]
lemma oddWeightSampleCount_apply {n N : ℕ} (z : Fin N → (Fin n → Bool)) :
    oddWeightSampleCount z =
      (Finset.univ.filter (fun j ↦ Odd (∑ i : Fin n, (z j i).toNat))).card := by rfl

/-- The even-weight and odd-weight sample counts partition the $N$ sampled bitstrings. -/
theorem evenWeightSampleCount_add_oddWeightSampleCount {n N : ℕ} (z : Fin N → (Fin n → Bool)) :
    evenWeightSampleCount z + oddWeightSampleCount z = N := by
  classical
  rw [evenWeightSampleCount_def, oddWeightSampleCount_def]
  have hcompl : Finset.univ.filter (fun j : Fin N ↦ Odd (∑ i : Fin n, (z j i).toNat)) =
      Finset.univ.filter (fun j : Fin N ↦ ¬ Even (∑ i : Fin n, (z j i).toNat)) := by
    ext j; simp [Nat.not_even_iff_odd]
  rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_fin]

/-- Top Walsh–Fourier coefficient $\widehat{A}([n])$ of the empirical count vector equals $2^{-n}$
times the number of even-Hamming-weight samples minus the number of odd-Hamming-weight samples. -/
theorem fourierCoeff_sampleCountsReal_univ {n N : ℕ} (z : Fin N → (Fin n → Bool)) :
    fourierCoeff (sampleCountsReal z) Finset.univ =
      ((2 : ℝ) ^ n)⁻¹ * ((evenWeightSampleCount z : ℝ) - (oddWeightSampleCount z : ℝ)) := by
  classical
  have hsum := sum_sample_eq_two_pow_mul_cubeInner (walshChar (Finset.univ : Finset (Fin n))) z
  rw [← fourierCoeff_def] at hsum
  have hinv : fourierCoeff (sampleCountsReal z) Finset.univ =
      ((2 : ℝ) ^ n)⁻¹ * ∑ j : Fin N, walshChar Finset.univ (z j) := by
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hinv]; congr 1
  have hterm : ∀ j : Fin N, walshChar (Finset.univ : Finset (Fin n)) (z j) =
      (if Even (∑ i : Fin n, (z j i).toNat) then (1 : ℝ) else 0) -
        (if Odd (∑ i : Fin n, (z j i).toNat) then (1 : ℝ) else 0) := fun j ↦ by
    rw [walshChar_eq_neg_one_pow_sum]
    rcases Nat.even_or_odd (∑ i : Fin n, (z j i).toNat) with he | ho
    · simp [he, Nat.not_odd_iff_even.mpr he, Even.neg_one_pow he]
    · simp [ho, Nat.not_even_iff_odd.mpr ho, Odd.neg_one_pow ho]
  simp_rw [hterm, Finset.sum_sub_distrib, evenWeightSampleCount_def, oddWeightSampleCount_def,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end Section4FourierLambda

/-! ### Section 4.4: General Mixture, Readout Correlation, and Multinomial Unbiasedness -/

section Section4ReadoutAndSampling

/-- General three-component schematic noise mixture
$\phi\,P(x) + (\phi_g - \phi)\,N_{\mathrm{ro}}(x) + (1 - \phi_g)\,N_g(x)$. -/
def generalNoiseMixture {n : ℕ} (φ φg : ℝ) (P Nro Ng : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  φ * P x + (φg - φ) * Nro x + (1 - φg) * Ng x

lemma generalNoiseMixture_def {n : ℕ} (φ φg : ℝ) (P Nro Ng : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    generalNoiseMixture φ φg P Nro Ng x = φ * P x + (φg - φ) * Nro x + (1 - φg) * Ng x := by rfl

@[simp, grind =]
lemma generalNoiseMixture_apply {n : ℕ} (φ φg : ℝ) (P Nro Ng : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    generalNoiseMixture φ φg P Nro Ng x = φ * P x + (φg - φ) * Nro x + (1 - φg) * Ng x := by rfl

/-- Total mass conservation $\sum_{x \in \Omega_n} (\phi P + (\phi_g - \phi) N_{\mathrm{ro}} +
(1 - \phi_g) N_g)(x) = 1$ when $P$, $N_{\mathrm{ro}}$, and $N_g$ each sum to $1$. -/
theorem sum_generalNoiseMixture {n : ℕ} (φ φg : ℝ) {P Nro Ng : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) (hNro : ∑ x : Fin n → Bool, Nro x = 1)
    (hNg : ∑ x : Fin n → Bool, Ng x = 1) :
    ∑ x : Fin n → Bool, generalNoiseMixture φ φg P Nro Ng x = 1 := by
  simp only [generalNoiseMixture_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hNro, hNg]
  ring

/-- When $N_g(x) = 2^{-n}$, $N_{\mathrm{ro}} = \mathrm{condReadoutDist}\,q\,P$, and
$\phi = \phi_g (1 - q)^n$ with $n \ge 1$ and $q \in (0, 1]$, `generalNoiseMixture` equals
`twoParamNoiseDist φg q P`. -/
theorem generalNoiseMixture_uniform_eq_twoParamNoiseDist {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (φg : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    generalNoiseMixture (φg * (1 - q) ^ n) φg P (condReadoutDist q P)
      (fun _ ↦ ((2 : ℝ) ^ n)⁻¹) x = twoParamNoiseDist φg q P x := by
  rw [generalNoiseMixture_def]; exact symmReadout_primary_secondary_decomp hn hq0 hq1 φg P x

/-- Inner-product representation of the empirical sample mean of `unnormReadoutSignal`:
$\frac{1}{N} \sum_{j=1}^N (T_{1-2q} P(z_j) - (1 - q)^n P(z_j)) =
\frac{2^n}{N} \langle A, T_{1-2q} P - (1 - q)^n P \rangle$. -/
theorem sampleMean_unnormReadoutSignal_eq_cubeInner {n N : ℕ} (q : ℝ)
    (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) :
    (N : ℝ)⁻¹ * (∑ j : Fin N, unnormReadoutSignal q P (z j)) =
      ((2 : ℝ) ^ n / (N : ℝ)) * cubeInner (sampleCountsReal z) (unnormReadoutSignal q P) := by
  rw [sum_sample_eq_two_pow_mul_cubeInner, div_eq_mul_inv]; ring

/-- Fast Walsh–Fourier formula for the empirical sample mean of `unnormReadoutSignal`:
$\frac{1}{N} \sum_{j=1}^N (T_{1-2q} P(z_j) - (1 - q)^n P(z_j)) =
\frac{2^n}{N} \sum_{S \subseteq [n]} ((1 - 2q)^{|S|} - (1 - q)^n)\,\widehat{A}(S)\,\widehat{P}(S)$.
-/
theorem sampleMean_unnormReadoutSignal_eq_sum_fourierCoeff {n N : ℕ} (q : ℝ)
    (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) :
    (N : ℝ)⁻¹ * (∑ j : Fin N, unnormReadoutSignal q P (z j)) =
      ((2 : ℝ) ^ n / (N : ℝ)) * ∑ S : Finset (Fin n),
        ((1 - 2 * q) ^ S.card - (1 - q) ^ n) *
          fourierCoeff (sampleCountsReal z) S * fourierCoeff P S := by
  rw [sampleMean_unnormReadoutSignal_eq_cubeInner, plancherel]; congr 1
  exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeff_unnormReadoutSignal]; ring

/-- Fast Walsh–Fourier formula for the empirical sample mean of `condReadoutDist q P` for
$n \ge 1$ and $q \in (0, 1]$. -/
theorem sampleMean_condReadoutDist_eq_sum_fourierCoeff {n N : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (P : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool)) :
    (N : ℝ)⁻¹ * (∑ j : Fin N, condReadoutDist q P (z j)) =
      ((2 : ℝ) ^ n / ((N : ℝ) * (1 - (1 - q) ^ n))) * ∑ S : Finset (Fin n),
        ((1 - 2 * q) ^ S.card - (1 - q) ^ n) *
          fourierCoeff (sampleCountsReal z) S * fourierCoeff P S := by
  have hpow : (1 - q) ^ n < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hq1) (by linarith) (Nat.ne_of_gt hn)
  have hden : 1 - (1 - q) ^ n ≠ 0 := (sub_pos.mpr hpow).ne'
  simp_rw [condReadoutDist_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← mul_assoc, sampleMean_unnormReadoutSignal_eq_sum_fourierCoeff]
  field_simp [hden]

/-- Mapping $N$ independent and identically distributed categorical bitstring draws from $Q$ under
`sampleCounts` yields `TauCeti.Probability.multinomialMeasure N Q`. -/
theorem map_sampleCounts_pi_categoricalMeasure {n N : ℕ} (Q : StdSimplex ℝ≥0 (Fin n → Bool)) :
    (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.categoricalMeasure Q).map sampleCounts =
      TauCeti.Probability.multinomialMeasure N Q := by
  have hsc : (sampleCounts : (Fin N → (Fin n → Bool)) → (Fin n → Bool) → ℕ) =
      fun z x ↦ (Finset.univ.filter fun j ↦ z j = x).card := by
    ext z x; exact sampleCounts_def z x
  rw [hsc, TauCeti.Probability.map_card_filter_pi_categoricalMeasure, Fintype.card_fin]

private lemma integral_finset_sum_multinomial {n : ℕ} {α : Type*} (s : Finset α)
    (g : α → ((Fin n → Bool) → ℕ) → ℝ) (N : ℕ) (Q : StdSimplex ℝ≥0 (Fin n → Bool)) :
    (∫ counts, (∑ a ∈ s, g a counts) ∂TauCeti.Probability.multinomialMeasure N Q) =
      ∑ a ∈ s, ∫ counts, g a counts ∂TauCeti.Probability.multinomialMeasure N Q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (TauCeti.Probability.integrable_multinomialMeasure (g a) N Q)
      (TauCeti.Probability.integrable_multinomialMeasure (fun c ↦ ∑ b ∈ t, g b c) N Q), ih]

/-- Multinomial expectation $\mathbb{E}_{A \sim \mathrm{Multinomial}(N, Q)}[U_k(A)] =
2^n N \langle Q, P_k \rangle$ of the degree-$k$ count statistic. -/
theorem integral_levelStatUCounts_multinomialMeasure {n : ℕ} (k : ℕ)
    (P : (Fin n → Bool) → ℝ) (N : ℕ) (Q : StdSimplex ℝ≥0 (Fin n → Bool)) :
    ∫ counts, levelStatUCounts k P counts ∂TauCeti.Probability.multinomialMeasure N Q =
      (2 : ℝ) ^ n * (N : ℝ) * cubeInner (fun x ↦ (Q.weights x : ℝ)) (fourierLevelProj k P) := by
  simp_rw [levelStatUCounts_def]
  rw [integral_finset_sum_multinomial]
  have hterm : ∀ x : Fin n → Bool,
      (∫ counts : (Fin n → Bool) → ℕ, (counts x : ℝ) * fourierLevelProj k P x
        ∂TauCeti.Probability.multinomialMeasure N Q) =
        (N : ℝ) * ((Q.weights x : ℝ) * fourierLevelProj k P x) := fun x ↦ by
    rw [integral_mul_const, TauCeti.Probability.integral_cast_apply_multinomialMeasure, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]; rw [cubeInner_fin_eq]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

/-- Sample-space expectation $\mathbb{E}_{z \sim Q^{\otimes N}}[U_k(z)] =
2^n N \langle Q, P_k \rangle$ under $N$ independent categorical draws from $Q$. -/
theorem integral_levelStatU_pi_categoricalMeasure {n N : ℕ} (k : ℕ)
    (P : (Fin n → Bool) → ℝ) (Q : StdSimplex ℝ≥0 (Fin n → Bool)) :
    ∫ z, levelStatU k P z ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.categoricalMeasure Q) =
      (2 : ℝ) ^ n * (N : ℝ) * cubeInner (fun x ↦ (Q.weights x : ℝ)) (fourierLevelProj k P) := by
  have hmeas_sc : Measurable (sampleCounts : (Fin N → (Fin n → Bool)) → (Fin n → Bool) → ℕ) :=
    Measurable.of_discrete
  have hmeas_u : Measurable (levelStatUCounts k P : ((Fin n → Bool) → ℕ) → ℝ) := by
    have hfn : levelStatUCounts k P =
        fun counts ↦ ∑ x : Fin n → Bool, (counts x : ℝ) * fourierLevelProj k P x :=
      funext (levelStatUCounts_def k P)
    rw [hfn]; fun_prop
  simp_rw [levelStatU_eq_levelStatUCounts]
  rw [← integral_map hmeas_sc.aemeasurable hmeas_u.aestronglyMeasurable,
    map_sampleCounts_pi_categoricalMeasure, integral_levelStatUCounts_multinomialMeasure]

/-- **Unbiasedness of `normLambdaEstimator`**: for any sampling distribution $Q$ on $\Omega_n$
satisfying $Q_k = \alpha_k\,P_k$ with $N \ne 0$ and $\gamma_k(P) \ne 0$, the expected value of
$\Lambda_k(A)$ under `multinomialMeasure N Q` equals $\alpha_k$. -/
theorem integral_normLambdaEstimator_eq {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ℝ)
    {N : ℕ} (hN : N ≠ 0) (Q : StdSimplex ℝ≥0 (Fin n → Bool)) (αk : ℝ)
    (hQ : fourierLevelProj k (fun x ↦ (Q.weights x : ℝ)) = fun x ↦ αk * fourierLevelProj k P x)
    (hγ : gammaLevel k P ≠ 0) :
    ∫ counts, normLambdaEstimator k P N counts ∂TauCeti.Probability.multinomialMeasure N Q =
      αk := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hinner : cubeInner (fun x ↦ (Q.weights x : ℝ)) (fourierLevelProj k P) =
      αk * gammaLevel k P := by
    rw [cubeInner_fourierLevelProj_right, hQ, cubeInner_smul_left, cubeInner_comm, ← gammaLevel_def]
  simp_rw [normLambdaEstimator_def]
  rw [integral_div, integral_levelStatUCounts_multinomialMeasure, hinner]
  field_simp [h2, hNr, hγ]

/-- Under Google's basic noise model `googleNoiseSimplex φ hφ0 hφ1 w`, for every degree $k \ge 1$
with $\gamma_k(w) \ne 0$ and $N \ne 0$, `normLambdaEstimator` is an unbiased estimator of $\phi$. -/
theorem integral_normLambdaEstimator_googleNoise {n k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : N ≠ 0)
    (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool))
    (hγ : gammaLevel k (fun x ↦ (w.weights x : ℝ)) ≠ 0) :
    ∫ counts, normLambdaEstimator k (fun x ↦ (w.weights x : ℝ)) N counts
        ∂TauCeti.Probability.multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 w) = φ := by
  refine integral_normLambdaEstimator_eq k (fun x ↦ (w.weights x : ℝ)) hN
    (googleNoiseSimplex φ hφ0 hφ1 w) φ ?_ hγ
  have hmodel : (fun x : Fin n → Bool ↦ ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ)) =
      fourierLevelModel (fun m ↦ if m = 0 then 1 else φ) (fun x ↦ (w.weights x : ℝ)) := by
    ext x; rw [googleNoiseSimplex_weights_coe]
    exact (googleNoiseDist_def φ _ x).symm.trans
      (googleNoiseDist_eq_fourierLevelModel φ w.sum_coe_weights x)
  rw [hmodel, fourierLevelProj_fourierLevelModel]; simp [Nat.ne_of_gt hk]

/-- Under `twoParamNoiseSimplex s q hs0 hs1 hq0 hq1 w`, for every degree $k \ge 1$ with
$\gamma_k(w) \ne 0$ and $N \ne 0$, the expectation of `normLambdaEstimator` equals
$s\,(1 - 2q)^k$. -/
theorem integral_normLambdaEstimator_twoParamNoise {n k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : N ≠ 0)
    (s q : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool))
    (hγ : gammaLevel k (fun x ↦ (w.weights x : ℝ)) ≠ 0) :
    ∫ counts, normLambdaEstimator k (fun x ↦ (w.weights x : ℝ)) N counts
        ∂TauCeti.Probability.multinomialMeasure N (twoParamNoiseSimplex s q hs0 hs1 hq0 hq1 w) =
      s * (1 - 2 * q) ^ k := by
  refine integral_normLambdaEstimator_eq k (fun x ↦ (w.weights x : ℝ)) hN
    (twoParamNoiseSimplex s q hs0 hs1 hq0 hq1 w) (s * (1 - 2 * q) ^ k) ?_ hγ
  have hmodel :
      (fun x : Fin n → Bool ↦ ((twoParamNoiseSimplex s q hs0 hs1 hq0 hq1 w).weights x : ℝ)) =
        fourierLevelModel (fun m ↦ if m = 0 then 1 else s * (1 - 2 * q) ^ m)
          (fun x ↦ (w.weights x : ℝ)) := by
    ext x; rw [twoParamNoiseSimplex_weights_coe]
    exact (twoParamNoiseDist_def s q _ x).symm.trans
      (twoParamNoiseDist_eq_fourierLevelModel s q w.sum_coe_weights x)
  rw [hmodel, fourierLevelProj_fourierLevelModel]; simp [Nat.ne_of_gt hk]

end Section4ReadoutAndSampling

end Papers.arxiv_2404_00935

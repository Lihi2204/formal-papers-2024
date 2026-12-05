module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin
Schmidt, "Mixed-Integer Linear Optimization for Cardinality-Constrained Random
Forests", arXiv:2405.09832 (2024-05-16), https://arxiv.org/abs/2405.09832.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2405_09832/README.md. -/

public import Papers.arxiv_2405_09832.Formulation
public import PaperLib.Statistics.Classification.ConfusionMatrix
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feature Scaling, Runtime Profiles, and Classification Evaluation

Formalization of the preprocessing feature-scaling transformations (Section 5.1) and the
empirical runtime and classification evaluation metrics (Section 5.3 and Appendix B) for
cardinality-constrained random forests (`C^2RF` / `p-C^2RF`) versus majority-vote random forests
(`RF`):

1. **Feature centering and range rescaling** (`featureMidrange`, `centerFeature`,
   `rescaleFeature`, `rescaleFeatureUpperShift`): coordinate midrange `m_j = (1 / 2) * (l_j + u_j)`,
   symmetric centering `\bar{x}_j^i = x_j^i - m_j` onto `[-(u_j - l_j) / 2, (u_j - l_j) / 2]`,
   standard affine interval rescaling onto `[vLo, vHi]`, and the upper-shifted display rescaling
   mapping `[lTilde, uTilde]` onto `[vHi, 2 * vHi - vLo] ⊆ [vLo, 2 * vHi - vLo]` (`[100, 300]`
   for `vLo = -100, vHi = 100`).
2. **Runtime ECDF performance profiles** (`runtimeProfile`): solver performance profile
   `\gamma_s(\sigma) = |P|⁻¹ |{p ∈ P : t_{p, s} ≤ \sigma}|`, exact identification with
   `ProbabilityTheory.empiricalCdfOfFintype`, `[0, 1]` range bounds, monotonicity in `\sigma`,
   vanishing for `\sigma < 0` on nonnegative runtimes, saturation at `1`, and antitonicity under
   pointwise runtime domination.
3. **Accuracy, Matthews correlation coefficient, and improvement differences** (`deltaAccuracy`,
   `deltaMCC`, `binaryVecPred`): bridged directly to `ProbabilityTheory.accuracy` and
   `ProbabilityTheory.matthewsCorr` (`[-1, 1]` and `[-2, 2]` bounds, strict-improvement
   characterizations, symmetry and label-negation properties, and MILP binary solution decoding).
4. **Biased-sample separation witness** (`exists_biased_sample_strict_improvement`): concrete
   four-point, three-tree biased-sample classification instance (`m = 4, t = 3, \lambda = 1`)
   where majority-vote `RF` overpredicts positives (`AC = 1 / 2`, `MCC = 1 / 3`), whereas `C^2RF`
   with `\lambda = 1, \ell = 1 / 2, u = 2` achieves zero cardinality deviation (`\eta = 0`) and
   recovers the ground-truth labels identically (`AC = 1`, `MCC = 1`, `\overline{AC} = 1 / 2`,
   `\overline{MCC} = 2 / 3`).

## Main declarations

- **Section 5.1 feature scaling**: `featureMidrange`, `centerFeature`, `rescaleFeature`,
  `rescaleFeatureUpperShift`, `centerFeature_symmetric_bounds`, `centerFeature_mem_Icc`,
  `rescaleFeature_mem_Icc`, `rescaleFeatureUpperShift_mem_Icc_sharp`,
  `rescaleFeatureUpperShift_mem_Icc`, `rescaleFeatureUpperShift_mem_Icc_hundred`.
- **Section 5.3 runtime profiles**: `runtimeProfile`, `runtimeProfile_eq_empiricalCdfOfFintype`,
  `runtimeProfile_nonneg`, `runtimeProfile_le_one`, `runtimeProfile_mem_Icc`,
  `runtimeProfile_mono`, `runtimeProfile_eq_zero_of_lt_zero`,
  `runtimeProfile_eq_one_of_forall_le`, `runtimeProfile_le_of_pointwise_le`.
- **Section 5.3 classification comparison and witness**: `deltaAccuracy`, `deltaMCC`,
  `binaryVecPred`, `deltaAccuracy_mem_Icc`, `deltaMCC_mem_Icc`, `deltaAccuracy_pos_iff`,
  `deltaMCC_pos_iff`, `exists_biased_sample_strict_improvement`.

## Source correspondence

Corresponds to `numerical-results.tex` (Section 5.1, lines 36–54;
Section 5.3) and
`simple-sample-numerical-results.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_09832

open Optimization ProbabilityTheory

/-! ### Feature centering and range rescaling (Section 5.1) -/

section FeatureScaling

/-- Coordinate midrange `m_j = (1 / 2) * (l + u)` for lower and upper feature bounds `l, u`. -/
def featureMidrange (l u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (l + u)

lemma featureMidrange_def (l u : ℝ) :
    featureMidrange l u = (1 / 2 : ℝ) * (l + u) := by
  unfold featureMidrange
  rfl

@[simp, grind =]
lemma featureMidrange_apply (l u : ℝ) :
    featureMidrange l u = (1 / 2 : ℝ) * (l + u) := by
  unfold featureMidrange
  rfl

/-- Centered coordinate `\bar{x} = x - featureMidrange l u`. -/
def centerFeature (l u x : ℝ) : ℝ :=
  x - featureMidrange l u

lemma centerFeature_def (l u x : ℝ) :
    centerFeature l u x = x - featureMidrange l u := by
  unfold centerFeature
  rfl

@[simp, grind =]
lemma centerFeature_apply (l u x : ℝ) :
    centerFeature l u x = x - featureMidrange l u := by
  unfold centerFeature
  rfl

/-- Standard affine feature rescaling mapping `[lTilde, uTilde]` onto `[vLo, vHi]`. -/
def rescaleFeature (lTilde uTilde vLo vHi xBar : ℝ) : ℝ :=
  (vHi - vLo) * ((xBar - lTilde) / (uTilde - lTilde)) + vLo

lemma rescaleFeature_def (lTilde uTilde vLo vHi xBar : ℝ) :
    rescaleFeature lTilde uTilde vLo vHi xBar =
      (vHi - vLo) * ((xBar - lTilde) / (uTilde - lTilde)) + vLo := by
  unfold rescaleFeature
  rfl

@[simp, grind =]
lemma rescaleFeature_apply (lTilde uTilde vLo vHi xBar : ℝ) :
    rescaleFeature lTilde uTilde vLo vHi xBar =
      (vHi - vLo) * ((xBar - lTilde) / (uTilde - lTilde)) + vLo := by
  unfold rescaleFeature
  rfl

/-- Upper-shifted feature rescaling from the Section 5.1 display formula
`(vHi - vLo) * ((xBar - lTilde) / (uTilde - lTilde)) + vHi`. -/
def rescaleFeatureUpperShift (lTilde uTilde vLo vHi xBar : ℝ) : ℝ :=
  (vHi - vLo) * ((xBar - lTilde) / (uTilde - lTilde)) + vHi

lemma rescaleFeatureUpperShift_def (lTilde uTilde vLo vHi xBar : ℝ) :
    rescaleFeatureUpperShift lTilde uTilde vLo vHi xBar =
      (vHi - vLo) * ((xBar - lTilde) / (uTilde - lTilde)) + vHi := by
  unfold rescaleFeatureUpperShift
  rfl

@[simp, grind =]
lemma rescaleFeatureUpperShift_apply (lTilde uTilde vLo vHi xBar : ℝ) :
    rescaleFeatureUpperShift lTilde uTilde vLo vHi xBar =
      (vHi - vLo) * ((xBar - lTilde) / (uTilde - lTilde)) + vHi := by
  unfold rescaleFeatureUpperShift
  rfl

/-- Centering the lower and upper bounds `l, u` around their midrange produces symmetric endpoints
`-(u - l) / 2` and `(u - l) / 2`. -/
theorem centerFeature_symmetric_bounds (l u : ℝ) :
    centerFeature l u l = -(u - l) / 2 ∧ centerFeature l u u = (u - l) / 2 := by
  simp only [centerFeature_apply, featureMidrange_apply]
  constructor <;> ring

/-- Any coordinate `x ∈ [l, u]` centers into the symmetric interval
`[-(u - l) / 2, (u - l) / 2]`. -/
theorem centerFeature_mem_Icc {l u x : ℝ} (hx : x ∈ Set.Icc l u) :
    centerFeature l u x ∈ Set.Icc (-(u - l) / 2) ((u - l) / 2) := by
  simp only [Set.mem_Icc, centerFeature_apply, featureMidrange_apply] at hx ⊢
  constructor <;> linarith

/-- Endpoint values of `rescaleFeature` at `lTilde` and `uTilde` when `lTilde ≠ uTilde`. -/
theorem rescaleFeature_endpoints {lTilde uTilde : ℝ} (hne : lTilde ≠ uTilde) (vLo vHi : ℝ) :
    rescaleFeature lTilde uTilde vLo vHi lTilde = vLo ∧
      rescaleFeature lTilde uTilde vLo vHi uTilde = vHi := by
  have hdiff : uTilde - lTilde ≠ 0 := sub_ne_zero.mpr hne.symm
  simp only [rescaleFeature_apply, sub_self, zero_div, mul_zero, zero_add, div_self hdiff, mul_one]
  exact ⟨trivial, sub_add_cancel vHi vLo⟩

/-- Standard affine rescaling maps `[lTilde, uTilde]` into `[vLo, vHi]` whenever `lTilde < uTilde`
and `vLo ≤ vHi`. -/
theorem rescaleFeature_mem_Icc {lTilde uTilde vLo vHi xBar : ℝ}
    (hlt : lTilde < uTilde) (hv : vLo ≤ vHi) (hx : xBar ∈ Set.Icc lTilde uTilde) :
    rescaleFeature lTilde uTilde vLo vHi xBar ∈ Set.Icc vLo vHi := by
  simp only [Set.mem_Icc, rescaleFeature_apply] at hx ⊢
  have hden : 0 < uTilde - lTilde := sub_pos.mpr hlt
  have ht0 : 0 ≤ (xBar - lTilde) / (uTilde - lTilde) :=
    div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have ht1 : (xBar - lTilde) / (uTilde - lTilde) ≤ 1 :=
    (div_le_one hden).mpr (sub_le_sub_right hx.2 lTilde)
  have hvdiff : 0 ≤ vHi - vLo := sub_nonneg.mpr hv
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg hvdiff ht0]
  · nlinarith

/-- Relationship between `rescaleFeatureUpperShift` and `rescaleFeature`: they differ by the
interval width `vHi - vLo`. -/
theorem rescaleFeatureUpperShift_eq_rescaleFeature_add (lTilde uTilde vLo vHi xBar : ℝ) :
    rescaleFeatureUpperShift lTilde uTilde vLo vHi xBar =
      rescaleFeature lTilde uTilde vLo vHi xBar + (vHi - vLo) := by
  simp only [rescaleFeatureUpperShift_apply, rescaleFeature_apply]
  ring

/-- Sharp range bound for `rescaleFeatureUpperShift`: when `lTilde < uTilde` and `vLo ≤ vHi`,
values on `[lTilde, uTilde]` lie in `[vHi, 2 * vHi - vLo]`. -/
theorem rescaleFeatureUpperShift_mem_Icc_sharp {lTilde uTilde vLo vHi xBar : ℝ}
    (hlt : lTilde < uTilde) (hv : vLo ≤ vHi) (hx : xBar ∈ Set.Icc lTilde uTilde) :
    rescaleFeatureUpperShift lTilde uTilde vLo vHi xBar ∈ Set.Icc vHi (2 * vHi - vLo) := by
  have hmem := rescaleFeature_mem_Icc hlt hv hx
  simp only [Set.mem_Icc, rescaleFeatureUpperShift_eq_rescaleFeature_add] at hmem ⊢
  exact ⟨by linarith, by linarith⟩

/-- Containing range bound for `rescaleFeatureUpperShift`: when `lTilde < uTilde` and `vLo ≤ vHi`,
values on `[lTilde, uTilde]` lie in `[vLo, 2 * vHi - vLo]`. -/
theorem rescaleFeatureUpperShift_mem_Icc {lTilde uTilde vLo vHi xBar : ℝ}
    (hlt : lTilde < uTilde) (hv : vLo ≤ vHi) (hx : xBar ∈ Set.Icc lTilde uTilde) :
    rescaleFeatureUpperShift lTilde uTilde vLo vHi xBar ∈ Set.Icc vLo (2 * vHi - vLo) := by
  have hsharp := rescaleFeatureUpperShift_mem_Icc_sharp hlt hv hx
  simp only [Set.mem_Icc] at hsharp ⊢
  exact ⟨hv.trans hsharp.1, hsharp.2⟩

/-- Specialization of `rescaleFeatureUpperShift_mem_Icc_sharp` to `vLo = -100` and `vHi = 100`,
mapping `[lTilde, uTilde]` into `[100, 300]`. -/
theorem rescaleFeatureUpperShift_mem_Icc_hundred {lTilde uTilde xBar : ℝ}
    (hlt : lTilde < uTilde) (hx : xBar ∈ Set.Icc lTilde uTilde) :
    rescaleFeatureUpperShift lTilde uTilde (-100) 100 xBar ∈ Set.Icc (100 : ℝ) 300 := by
  have h := rescaleFeatureUpperShift_mem_Icc_sharp hlt (by norm_num : (-100 : ℝ) ≤ 100) hx
  simp only [Set.mem_Icc] at h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end FeatureScaling

/-! ### Runtime ECDF performance profiles (Section 5.3) -/

section RuntimeProfile

/-- Runtime empirical cumulative distribution function (performance profile)
`\gamma_s(\sigma) = |P|⁻¹ |{p ∈ P : t_{p, s} ≤ \sigma}|` of solver runtimes `t : P → ℝ` at
threshold `\sigma : ℝ`. -/
def runtimeProfile {P : Type*} [Fintype P] (t : P → ℝ) (σ : ℝ) : ℝ :=
  ((Finset.univ.filter fun p ↦ t p ≤ σ).card : ℝ) / (Fintype.card P : ℝ)

lemma runtimeProfile_def {P : Type*} [Fintype P] (t : P → ℝ) (σ : ℝ) :
    runtimeProfile t σ =
      ((Finset.univ.filter fun p ↦ t p ≤ σ).card : ℝ) / (Fintype.card P : ℝ) := by
  unfold runtimeProfile
  rfl

@[simp, grind =]
lemma runtimeProfile_apply {P : Type*} [Fintype P] (t : P → ℝ) (σ : ℝ) :
    runtimeProfile t σ =
      ((Finset.univ.filter fun p ↦ t p ≤ σ).card : ℝ) / (Fintype.card P : ℝ) := by
  unfold runtimeProfile
  rfl

/-- Exact bridge between the solver runtime performance profile `runtimeProfile t σ` and the
general finite-population empirical CDF `ProbabilityTheory.empiricalCdfOfFintype t σ`. -/
theorem runtimeProfile_eq_empiricalCdfOfFintype {P : Type*} [Fintype P] [Nonempty P]
    (t : P → ℝ) (σ : ℝ) :
    runtimeProfile t σ = empiricalCdfOfFintype t σ := by
  rw [runtimeProfile_apply, empiricalCdfOfFintype_apply, inv_mul_eq_div]
  congr 1
  have hsum : (∑ p : P, (Set.Iic σ).indicator (1 : ℝ → ℝ) (t p)) =
      ∑ p : P, if t p ≤ σ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : t p ≤ σ <;> simp [hp]
  rw [hsum, Finset.sum_boole]

/-- `runtimeProfile t σ` is nonnegative for every threshold `σ`. -/
theorem runtimeProfile_nonneg {P : Type*} [Fintype P] (t : P → ℝ) (σ : ℝ) :
    0 ≤ runtimeProfile t σ := by
  rw [runtimeProfile_apply]
  positivity

/-- `runtimeProfile t σ` is bounded above by `1` for every threshold `σ`. -/
theorem runtimeProfile_le_one {P : Type*} [Fintype P] (t : P → ℝ) (σ : ℝ) :
    runtimeProfile t σ ≤ 1 := by
  rw [runtimeProfile_apply]
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (Fintype.card P)) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le Finset.univ (fun p ↦ t p ≤ σ)

/-- `runtimeProfile t σ` takes values in `[0, 1]`. -/
theorem runtimeProfile_mem_Icc {P : Type*} [Fintype P] (t : P → ℝ) (σ : ℝ) :
    runtimeProfile t σ ∈ Set.Icc 0 1 :=
  ⟨runtimeProfile_nonneg t σ, runtimeProfile_le_one t σ⟩

/-- The runtime performance profile `σ ↦ runtimeProfile t σ` is monotone nondecreasing in `σ`. -/
theorem runtimeProfile_mono {P : Type*} [Fintype P] (t : P → ℝ) :
    Monotone (runtimeProfile t) := by
  intro σ₁ σ₂ hσ
  rw [runtimeProfile_apply, runtimeProfile_apply]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card
    (Finset.monotone_filter_right Finset.univ fun _ _ hp ↦ le_trans hp hσ)

/-- For nonnegative runtimes `0 ≤ t p`, the performance profile vanishes for all `σ < 0`. -/
theorem runtimeProfile_eq_zero_of_lt_zero {P : Type*} [Fintype P] {t : P → ℝ}
    (ht : ∀ p, 0 ≤ t p) {σ : ℝ} (hσ : σ < 0) :
    runtimeProfile t σ = 0 := by
  have hemp : (Finset.univ.filter fun p ↦ t p ≤ σ) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
    exact lt_of_lt_of_le hσ (ht p)
  rw [runtimeProfile_apply, hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- On a nonempty problem set `P`, once `σ` dominates every runtime `t p`, the performance profile
reaches `1`. -/
theorem runtimeProfile_eq_one_of_forall_le {P : Type*} [Fintype P] [Nonempty P] {t : P → ℝ}
    {σ : ℝ} (h : ∀ p, t p ≤ σ) :
    runtimeProfile t σ = 1 := by
  have hall : (Finset.univ.filter fun p ↦ t p ≤ σ) = Finset.univ := by
    ext p
    simp [h p]
  have hpos : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [runtimeProfile_apply, hall, Finset.card_univ, div_self hpos]

/-- Faster runtimes yield higher performance profile curves: if `t₁ p ≤ t₂ p` for all `p ∈ P`,
then `runtimeProfile t₂ σ ≤ runtimeProfile t₁ σ` at every threshold `σ`. -/
theorem runtimeProfile_le_of_pointwise_le {P : Type*} [Fintype P] {t₁ t₂ : P → ℝ}
    (hle : ∀ p, t₁ p ≤ t₂ p) (σ : ℝ) :
    runtimeProfile t₂ σ ≤ runtimeProfile t₁ σ := by
  rw [runtimeProfile_apply, runtimeProfile_apply]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card
    (Finset.monotone_filter_right Finset.univ fun p _ hp ↦ (hle p).trans hp)

end RuntimeProfile

/-! ### Classification accuracy, MCC differences, and binary decoding (Section 5.3) -/

section ClassificationComparison

/-- Accuracy improvement `\overline{AC} = AC_{p-C^2RF} - AC_{RF}` comparing a
cardinality-constrained classifier `predPC2RF` against the baseline random forest `predRF` on
ground-truth labels `obs`. -/
def deltaAccuracy {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) : ℝ :=
  accuracy obs predPC2RF - accuracy obs predRF

lemma deltaAccuracy_def {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) :
    deltaAccuracy obs predRF predPC2RF = accuracy obs predPC2RF - accuracy obs predRF := by
  unfold deltaAccuracy
  rfl

@[simp, grind =]
lemma deltaAccuracy_apply {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) :
    deltaAccuracy obs predRF predPC2RF = accuracy obs predPC2RF - accuracy obs predRF := by
  unfold deltaAccuracy
  rfl

/-- Matthews correlation improvement `\overline{MCC} = MCC_{p-C^2RF} - MCC_{RF}` comparing
`predPC2RF` against `predRF` on ground-truth labels `obs`. -/
def deltaMCC {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) : ℝ :=
  matthewsCorr obs predPC2RF - matthewsCorr obs predRF

lemma deltaMCC_def {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) :
    deltaMCC obs predRF predPC2RF = matthewsCorr obs predPC2RF - matthewsCorr obs predRF := by
  unfold deltaMCC
  rfl

@[simp, grind =]
lemma deltaMCC_apply {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) :
    deltaMCC obs predRF predPC2RF = matthewsCorr obs predPC2RF - matthewsCorr obs predRF := by
  unfold deltaMCC
  rfl

/-- Decode a binary MILP indicator vector `z : Fin m → ℝ` into `Bool` class predictions via
`decide (1 / 2 ≤ z i)`. -/
def binaryVecPred {m : ℕ} (z : Fin m → ℝ) (i : Fin m) : Bool :=
  decide (1 / 2 ≤ z i)

lemma binaryVecPred_def {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    binaryVecPred z i = decide (1 / 2 ≤ z i) := by
  unfold binaryVecPred
  rfl

@[simp, grind =]
lemma binaryVecPred_apply {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    binaryVecPred z i = decide (1 / 2 ≤ z i) := by
  unfold binaryVecPred
  rfl

lemma binaryVecPred_eq_true_iff {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    binaryVecPred z i = true ↔ 1 / 2 ≤ z i := by
  rw [binaryVecPred_apply, decide_eq_true_eq]

lemma binaryVecPred_eq_false_iff {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    binaryVecPred z i = false ↔ z i < 1 / 2 := by
  rw [binaryVecPred_apply, decide_eq_false_iff_not, not_le]

/-- On a binary vector `z`, `binaryVecPred z i = true` holds if and only if `z i = 1`. -/
theorem binaryVecPred_eq_true_iff_eq_one {m : ℕ} {z : Fin m → ℝ} (hz : IsBinaryVec z)
    (i : Fin m) :
    binaryVecPred z i = true ↔ z i = 1 := by
  rw [binaryVecPred_eq_true_iff]
  rcases hz i with h0 | h1
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-- On a binary vector `z`, `binaryVecPred z i = false` holds if and only if `z i = 0`. -/
theorem binaryVecPred_eq_false_iff_eq_zero {m : ℕ} {z : Fin m → ℝ} (hz : IsBinaryVec z)
    (i : Fin m) :
    binaryVecPred z i = false ↔ z i = 0 := by
  rw [binaryVecPred_eq_false_iff]
  rcases hz i with h0 | h1
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-- For any feasible `C^2RF` solution `(α, η, z)`, the decoded prediction `binaryVecPred z i` is
positive if and only if the weighted tree vote satisfies `1 ≤ α ⬝ᵥ treeCol R i`. -/
theorem binaryVecPred_eq_true_iff_one_le_of_isFeasibleC2RF {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ} {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}
    (h : IsFeasibleC2RF R lam ℓ u M α η z) (i : Fin m) :
    binaryVecPred z i = true ↔ 1 ≤ dotProduct α (treeCol R i) :=
  (binaryVecPred_eq_true_iff_eq_one h.isBinaryVec i).trans (h.eq_one_iff_one_le i)

/-- For any feasible `C^2RF` solution `(α, η, z)`, the decoded prediction `binaryVecPred z i` is
negative if and only if the weighted tree vote satisfies `α ⬝ᵥ treeCol R i ≤ -1`. -/
theorem binaryVecPred_eq_false_iff_le_neg_one_of_isFeasibleC2RF {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ} {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}
    (h : IsFeasibleC2RF R lam ℓ u M α η z) (i : Fin m) :
    binaryVecPred z i = false ↔ dotProduct α (treeCol R i) ≤ -1 :=
  (binaryVecPred_eq_false_iff_eq_zero h.isBinaryVec i).trans (h.eq_zero_iff_le_neg_one i)

/-- The accuracy improvement difference `\overline{AC}` always lies in `[-1, 1]`. -/
theorem deltaAccuracy_mem_Icc {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) :
    deltaAccuracy obs predRF predPC2RF ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 := accuracy_mem_Icc obs predPC2RF
  have h2 := accuracy_mem_Icc obs predRF
  simp only [Set.mem_Icc, deltaAccuracy_apply] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- The Matthews correlation improvement difference `\overline{MCC}` always lies in `[-2, 2]`. -/
theorem deltaMCC_mem_Icc {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) :
    deltaMCC obs predRF predPC2RF ∈ Set.Icc (-2 : ℝ) 2 := by
  have h1 := matthewsCorr_mem_Icc obs predPC2RF
  have h2 := matthewsCorr_mem_Icc obs predRF
  simp only [Set.mem_Icc, deltaMCC_apply] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- `0 < deltaAccuracy obs predRF predPC2RF` holds if and only if `predPC2RF` achieves strictly
higher accuracy than `predRF`. -/
theorem deltaAccuracy_pos_iff {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) :
    0 < deltaAccuracy obs predRF predPC2RF ↔ accuracy obs predRF < accuracy obs predPC2RF := by
  rw [deltaAccuracy_apply, sub_pos]

/-- `0 < deltaMCC obs predRF predPC2RF` holds if and only if `predPC2RF` achieves strictly higher
Matthews correlation coefficient than `predRF`. -/
theorem deltaMCC_pos_iff {ι : Type*} [Fintype ι] (obs predRF predPC2RF : ι → Bool) :
    0 < deltaMCC obs predRF predPC2RF ↔
      matthewsCorr obs predRF < matthewsCorr obs predPC2RF := by
  rw [deltaMCC_apply, sub_pos]

/-- Comparing identical classifiers gives `deltaAccuracy = 0`. -/
theorem deltaAccuracy_self {ι : Type*} [Fintype ι] (obs pred : ι → Bool) :
    deltaAccuracy obs pred pred = 0 :=
  sub_self _

/-- Comparing identical classifiers gives `deltaMCC = 0`. -/
theorem deltaMCC_self {ι : Type*} [Fintype ι] (obs pred : ι → Bool) :
    deltaMCC obs pred pred = 0 :=
  sub_self _

end ClassificationComparison

/-! ### Biased-sample separation witness (Section 5.1 & Section 5.3) -/

section BiasedSampleWitness

private lemma fin3All {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j : Fin 3, P j
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma fin4All {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private def biasedWitnessR : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![1, 1, 1, -1], ![1, 1, 1, -1], ![1, -1, -1, -1]]

private def biasedWitnessObs : Fin 4 → Bool :=
  ![true, false, false, false]

private def biasedWitnessAlpha : Fin 3 → ℝ :=
  ![1 / 2, 1 / 2, 2]

private def biasedWitnessZ : Fin 4 → ℝ :=
  ![1, 0, 0, 0]

private lemma biasedWitnessR_isSignMatrix : IsSignMatrix biasedWitnessR := by
  intro j i
  fin_cases j <;> fin_cases i <;> simp [biasedWitnessR]

private lemma biasedWitnessObs_pos_card :
    (Finset.univ.filter fun i : Fin 4 ↦ biasedWitnessObs i = true).card = 1 := by
  decide

private lemma biasedWitness_majorityVotePred :
    majorityVotePred biasedWitnessR = ![true, true, true, false] := by
  ext i
  revert i
  refine fin4All ?_ ?_ ?_ ?_
  · change majorityVotePred biasedWitnessR 0 = true
    rw [majorityVotePred_eq_true_iff, majorityVoteScore_apply, Fin.sum_univ_three]
    change (1 : ℝ) + 1 + 1 > 0
    norm_num
  · change majorityVotePred biasedWitnessR 1 = true
    rw [majorityVotePred_eq_true_iff, majorityVoteScore_apply, Fin.sum_univ_three]
    change (1 : ℝ) + 1 + (-1) > 0
    norm_num
  · change majorityVotePred biasedWitnessR 2 = true
    rw [majorityVotePred_eq_true_iff, majorityVoteScore_apply, Fin.sum_univ_three]
    change (1 : ℝ) + 1 + (-1) > 0
    norm_num
  · change majorityVotePred biasedWitnessR 3 = false
    rw [majorityVotePred_eq_false_iff, majorityVoteScore_apply, Fin.sum_univ_three]
    change (-1 : ℝ) + (-1) + (-1) ≤ 0
    norm_num

private lemma biasedWitness_accuracy_rf :
    accuracy biasedWitnessObs (majorityVotePred biasedWitnessR) = 1 / 2 := by
  rw [biasedWitness_majorityVotePred]
  have htp : truePosCount biasedWitnessObs ![true, true, true, false] = 1 := by decide
  have htn : trueNegCount biasedWitnessObs ![true, true, true, false] = 1 := by decide
  have hfp : falsePosCount biasedWitnessObs ![true, true, true, false] = 2 := by decide
  have hfn : falseNegCount biasedWitnessObs ![true, true, true, false] = 0 := by decide
  rw [accuracy_def, htp, htn, hfp, hfn, accuracyCounts_apply]
  norm_num

private lemma biasedWitness_matthewsCorr_rf :
    matthewsCorr biasedWitnessObs (majorityVotePred biasedWitnessR) = 1 / 3 := by
  rw [biasedWitness_majorityVotePred]
  have htp : truePosCount biasedWitnessObs ![true, true, true, false] = 1 := by decide
  have htn : trueNegCount biasedWitnessObs ![true, true, true, false] = 1 := by decide
  have hfp : falsePosCount biasedWitnessObs ![true, true, true, false] = 2 := by decide
  have hfn : falseNegCount biasedWitnessObs ![true, true, true, false] = 0 := by decide
  rw [matthewsCorr_def, htp, htn, hfp, hfn, matthewsCorrCounts_apply, matthewsDenomSq_apply]
  have hsqrt : Real.sqrt (((↑(1 : ℕ) : ℝ) + ↑(2 : ℕ)) * (↑(1 : ℕ) + ↑(0 : ℕ)) *
      (↑(1 : ℕ) + ↑(2 : ℕ)) * (↑(1 : ℕ) + ↑(0 : ℕ))) = 3 := by
    have hmul : ((↑(1 : ℕ) : ℝ) + ↑(2 : ℕ)) * (↑(1 : ℕ) + ↑(0 : ℕ)) *
        (↑(1 : ℕ) + ↑(2 : ℕ)) * (↑(1 : ℕ) + ↑(0 : ℕ)) = 3 ^ 2 := by norm_num
    rw [hmul, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

private lemma biasedWitness_dotProduct_0 :
    dotProduct biasedWitnessAlpha (treeCol biasedWitnessR 0) = 3 := by
  rw [dotProduct, Fin.sum_univ_three]
  change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 + 2 * 1 = 3
  norm_num

private lemma biasedWitness_dotProduct_1 :
    dotProduct biasedWitnessAlpha (treeCol biasedWitnessR 1) = -1 := by
  rw [dotProduct, Fin.sum_univ_three]
  change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 + 2 * (-1) = -1
  norm_num

private lemma biasedWitness_dotProduct_2 :
    dotProduct biasedWitnessAlpha (treeCol biasedWitnessR 2) = -1 := by
  rw [dotProduct, Fin.sum_univ_three]
  change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 + 2 * (-1) = -1
  norm_num

private lemma biasedWitness_dotProduct_3 :
    dotProduct biasedWitnessAlpha (treeCol biasedWitnessR 3) = -3 := by
  rw [dotProduct, Fin.sum_univ_three]
  change (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * (-1) + 2 * (-1) = -3
  norm_num

private lemma biasedWitness_isOptimalC2RF :
    IsOptimalC2RF biasedWitnessR 1 (1 / 2) 2 (validBigM 3 2)
      biasedWitnessAlpha 0 biasedWitnessZ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ hFeas' ↦ hFeas'.eta_bounds.1⟩
  · refine fin4All ?_ ?_ ?_ ?_
    · rw [biasedWitness_dotProduct_0, validBigM_apply]
      change (3 : ℝ) ≤ -1 + 1 * (2 * 3 + 1)
      norm_num
    · rw [biasedWitness_dotProduct_1, validBigM_apply]
      change (-1 : ℝ) ≤ -1 + 0 * (2 * 3 + 1)
      norm_num
    · rw [biasedWitness_dotProduct_2, validBigM_apply]
      change (-1 : ℝ) ≤ -1 + 0 * (2 * 3 + 1)
      norm_num
    · rw [biasedWitness_dotProduct_3, validBigM_apply]
      change (-3 : ℝ) ≤ -1 + 0 * (2 * 3 + 1)
      norm_num
  · refine fin4All ?_ ?_ ?_ ?_
    · rw [biasedWitness_dotProduct_0, validBigM_apply]
      change 1 - (1 - (1 : ℝ)) * (2 * 3 + 1) ≤ 3
      norm_num
    · rw [biasedWitness_dotProduct_1, validBigM_apply]
      change 1 - (1 - (0 : ℝ)) * (2 * 3 + 1) ≤ -1
      norm_num
    · rw [biasedWitness_dotProduct_2, validBigM_apply]
      change 1 - (1 - (0 : ℝ)) * (2 * 3 + 1) ≤ -1
      norm_num
    · rw [biasedWitness_dotProduct_3, validBigM_apply]
      change 1 - (1 - (0 : ℝ)) * (2 * 3 + 1) ≤ -3
      norm_num
  · rw [Fin.sum_univ_four]
    have hz0 : biasedWitnessZ 0 = 1 := by simp [biasedWitnessZ]
    have hz1 : biasedWitnessZ 1 = 0 := by simp [biasedWitnessZ]
    have hz2 : biasedWitnessZ 2 = 0 := by simp [biasedWitnessZ]
    have hz3 : biasedWitnessZ 3 = 0 := by simp [biasedWitnessZ]
    rw [hz0, hz1, hz2, hz3]
    constructor <;> norm_num
  · refine fin3All ?_ ?_ ?_
    · change (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2
      constructor <;> norm_num
    · change (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2
      constructor <;> norm_num
    · change (1 / 2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2
      constructor <;> norm_num
  · simp only [etaUpperBound_apply, Nat.cast_ofNat, Nat.cast_one]
    exact ⟨le_rfl, le_max_of_le_left zero_le_one⟩
  · refine fin4All ?_ ?_ ?_ ?_
    · exact isBinary_one
    · exact isBinary_zero
    · exact isBinary_zero
    · exact isBinary_zero

private lemma biasedWitness_binaryVecPred :
    binaryVecPred biasedWitnessZ = biasedWitnessObs := by
  ext i
  revert i
  refine fin4All ?_ ?_ ?_ ?_
  · change binaryVecPred biasedWitnessZ 0 = true
    rw [binaryVecPred_eq_true_iff]
    change (1 / 2 : ℝ) ≤ 1
    norm_num
  · change binaryVecPred biasedWitnessZ 1 = false
    rw [binaryVecPred_eq_false_iff]
    change (0 : ℝ) < 1 / 2
    norm_num
  · change binaryVecPred biasedWitnessZ 2 = false
    rw [binaryVecPred_eq_false_iff]
    change (0 : ℝ) < 1 / 2
    norm_num
  · change binaryVecPred biasedWitnessZ 3 = false
    rw [binaryVecPred_eq_false_iff]
    change (0 : ℝ) < 1 / 2
    norm_num

/-- **Biased-sample strict improvement witness**: on a four-point sample (`m = 4`) with a single
positive observation (`\lambda = 1`) and `t = 3` trees where two biased trees overpredict the
positive class, majority-vote `RF` predicts positive on three of the four points (`AC = 1 / 2`,
`MCC = 1 / 3`), whereas `C^2RF` with `\lambda = 1, \ell = 1 / 2, u = 2` achieves optimal
cardinality deviation `\eta = 0` and recovers the true labels identically (`AC = 1`, `MCC = 1`),
giving strict improvements `\overline{AC} = 1 / 2 > 0` and `\overline{MCC} = 2 / 3 > 0`. -/
theorem exists_biased_sample_strict_improvement :
    ∃ (R : Matrix (Fin 3) (Fin 4) ℝ) (obs : Fin 4 → Bool) (α : Fin 3 → ℝ) (z : Fin 4 → ℝ),
      IsSignMatrix R ∧
        (Finset.univ.filter fun i ↦ obs i = true).card = 1 ∧
        IsOptimalC2RF R 1 (1 / 2) 2 (validBigM 3 2) α 0 z ∧
        binaryVecPred z = obs ∧
        accuracy obs (majorityVotePred R) = 1 / 2 ∧
        matthewsCorr obs (majorityVotePred R) = 1 / 3 ∧
        accuracy obs (binaryVecPred z) = 1 ∧
        matthewsCorr obs (binaryVecPred z) = 1 ∧
        deltaAccuracy obs (majorityVotePred R) (binaryVecPred z) = 1 / 2 ∧
        deltaMCC obs (majorityVotePred R) (binaryVecPred z) = 2 / 3 ∧
        0 < deltaAccuracy obs (majorityVotePred R) (binaryVecPred z) ∧
        0 < deltaMCC obs (majorityVotePred R) (binaryVecPred z) := by
  have hmcc_self : matthewsCorr biasedWitnessObs biasedWitnessObs = 1 :=
    (matthewsCorr_eq_one_iff _ _ ⟨0, by decide⟩ ⟨1, by decide⟩
      ⟨0, by decide⟩ ⟨1, by decide⟩).mpr rfl
  refine ⟨biasedWitnessR, biasedWitnessObs, biasedWitnessAlpha, biasedWitnessZ,
    biasedWitnessR_isSignMatrix, biasedWitnessObs_pos_card, biasedWitness_isOptimalC2RF,
    biasedWitness_binaryVecPred, biasedWitness_accuracy_rf, biasedWitness_matthewsCorr_rf,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [biasedWitness_binaryVecPred]
    exact accuracy_self _
  · rw [biasedWitness_binaryVecPred]
    exact hmcc_self
  · rw [deltaAccuracy_apply, biasedWitness_binaryVecPred, accuracy_self,
      biasedWitness_accuracy_rf]
    norm_num
  · rw [deltaMCC_apply, biasedWitness_binaryVecPred, hmcc_self, biasedWitness_matthewsCorr_rf]
    norm_num
  · rw [deltaAccuracy_apply, biasedWitness_binaryVecPred, accuracy_self,
      biasedWitness_accuracy_rf]
    norm_num
  · rw [deltaMCC_apply, biasedWitness_binaryVecPred, hmcc_self, biasedWitness_matthewsCorr_rf]
    norm_num

end BiasedSampleWitness

end Papers.arxiv_2405_09832

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Problem Setup: Joint Statistical Learning and Remote Source Coding

This module formalizes Section II (and Figure 1) of `arXiv:2406.08193v1`, establishing the
canonical measure-theoretic and metric carriers for joint local statistical learning and remote
codebook-based source coding with precision refinement:

* **Data & learning distributions**: i.i.d. sample distribution `sampleMeasure μ n`
  ($\mu^{\otimes n}$), stochastic learning algorithm kernel $P_{W|S}$, joint sample-hypothesis law
  `jointSampleModelMeasure μ n P_W_S` ($P_{S,W}$), and marginal hypothesis law
  `marginalModelMeasure μ n P_W_S` ($P_W$).
* **Loss function & risks**: unit-interval bounded loss predicate `IsUnitBoundedLoss`,
  hypothesis-space $\mathfrak{L}$-Lipschitz predicate `IsHypothesisLipschitzLoss`, population risk
  `populationRisk` ($\mathcal{L}(w)$), empirical risk `empiricalRisk` ($\hat{\mathcal{L}}(s, w)$),
  and generalization error `genError`
  ($\mathrm{gen}(s, w) = \mathcal{L}(w) - \hat{\mathcal{L}}(s, w)$), together with their range
  bounds, sample-expectation unbiasedness, and Lipschitz continuity.
* **Source codebook, precision refinement & decoding**: i.i.d. prior codebook law
  `codebookMeasure Q N` ($Q^{\otimes N}$), precision refinement predicate `IsValidPrecision`
  ($\|W_\epsilon\| \le \|W - \tilde{W}_{\mathbf{U}}[K]\|$) with `noPrecision` ($W_\epsilon = 0$) and
  `fullPrecision` ($W_\epsilon = W - \tilde{W}_{\mathbf{U}}[K]$) specializations, linear decoder
  `decodeModel` ($\mathcal{D}(K, W_\epsilon) = \tilde{W}_{\mathbf{U}}[K] + W_\epsilon$), distance
  reduction `precisionGain` ($\Delta_{\mathbf{U}}(W, K) = \|W - \tilde{W}_{\mathbf{U}}[K]\| -
  \|W - \mathcal{D}(K, W_\epsilon)\|$), and the pointwise Lipschitz risk/generalization bridges used
  in the proofs of Theorems 1 and 2.

## Main declarations

* `Papers.arxiv_2406_08193.sampleMeasure`
* `Papers.arxiv_2406_08193.jointSampleModelMeasure`
* `Papers.arxiv_2406_08193.marginalModelMeasure`
* `Papers.arxiv_2406_08193.codebookMeasure`
* `Papers.arxiv_2406_08193.IsUnitBoundedLoss`
* `Papers.arxiv_2406_08193.IsHypothesisLipschitzLoss`
* `Papers.arxiv_2406_08193.clippedDistLoss`
* `Papers.arxiv_2406_08193.populationRisk`
* `Papers.arxiv_2406_08193.empiricalRisk`
* `Papers.arxiv_2406_08193.genError`
* `Papers.arxiv_2406_08193.decodeModel`
* `Papers.arxiv_2406_08193.noPrecision`
* `Papers.arxiv_2406_08193.fullPrecision`
* `Papers.arxiv_2406_08193.IsValidPrecision`
* `Papers.arxiv_2406_08193.precisionGain`
* `Papers.arxiv_2406_08193.empiricalRisk_decodeModel_le`
* `Papers.arxiv_2406_08193.abs_genError_decodeModel_sub_le`
* `Papers.arxiv_2406_08193.sq_genError_decodeModel_sub_sq_le`
* `Papers.arxiv_2406_08193.twoPointMeasure`
* `Papers.arxiv_2406_08193.sampleMeanKernel`

## Source correspondence

* `main.tex`, Section II (lines 66–121) and `\label{fig:fig1}`:
  * Data distribution $P_S = \mu^{\otimes n}$ (line 69): `sampleMeasure`.
  * Learning algorithm kernel $P_{W|S}$, joint law $P_{S,W}$, marginal $P_W$ (line 71):
    `jointSampleModelMeasure`, `marginalModelMeasure`.
  * Loss function $\ell$, population risk $\mathcal{L}(w)$, empirical risk $\hat{\mathcal{L}}(s,w)$,
    and generalization error $\mathrm{gen}(s,w)$ (line 73): `IsUnitBoundedLoss`,
    `IsHypothesisLipschitzLoss`, `populationRisk`, `empiricalRisk`, `genError`.
  * Common source codebook $\mathcal{H}_{\mathbf{U}, N} \sim Q^{\otimes N}$ (lines 82–88, Eq. (1)):
    `codebookMeasure`.
  * Joint encoding, further precision $W_\epsilon$, decoder $\mathcal{D}(K, W_\epsilon)$, and
    distance reduction $\Delta_{\mathbf{U}}(W, K)$ (lines 90–112, Eqs. (2)–(4)):
    `decodeModel`, `noPrecision`, `fullPrecision`, `IsValidPrecision`, `precisionGain`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Data, Learning Algorithm, and Codebook Measures -/

section Measures

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- The $n$-sample product distribution $P_S \coloneqq \mu^{\otimes n}$ on $\mathrm{Fin}\, n \to Z$
(`main.tex`, Section II, line 69). -/
def sampleMeasure (μ : Measure Z) (n : ℕ) : Measure (Fin n → Z) :=
  Measure.pi fun _ : Fin n ↦ μ

/-- Definitional unfolding of `sampleMeasure`. -/
theorem sampleMeasure_def (μ : Measure Z) (n : ℕ) :
    sampleMeasure μ n = Measure.pi fun _ : Fin n ↦ μ := rfl

scoped instance isProbabilityMeasure_sampleMeasure (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ)
  :
    IsProbabilityMeasure (sampleMeasure μ n) := by
  rw [sampleMeasure_def]
  infer_instance

/-- The joint distribution $P_{S,W} \coloneqq P_S \otimes_m P_{W|S}$ of the training sample $S$
and learned hypothesis $W$ induced by a stochastic learning algorithm $P_{W|S}$
(`main.tex`, Section II, line 71). -/
def jointSampleModelMeasure (μ : Measure Z) (n : ℕ)
    (P_W_S : Kernel (Fin n → Z) W) : Measure ((Fin n → Z) × W) :=
  sampleMeasure μ n ⊗ₘ P_W_S

/-- Definitional unfolding of `jointSampleModelMeasure`. -/
theorem jointSampleModelMeasure_def (μ : Measure Z) (n : ℕ)
    (P_W_S : Kernel (Fin n → Z) W) :
    jointSampleModelMeasure μ n P_W_S = sampleMeasure μ n ⊗ₘ P_W_S := rfl

scoped instance isProbabilityMeasure_jointSampleModelMeasure (μ : Measure Z)
  [IsProbabilityMeasure μ]
    (n : ℕ) (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] :
    IsProbabilityMeasure (jointSampleModelMeasure μ n P_W_S) := by
  rw [jointSampleModelMeasure_def]
  infer_instance

/-- The marginal distribution $P_W \coloneqq P_{W|S} \circ_m P_S$ of the learned hypothesis $W$
under $P_{S,W}$ (`main.tex`, Section II, line 71). -/
def marginalModelMeasure (μ : Measure Z) (n : ℕ)
    (P_W_S : Kernel (Fin n → Z) W) : Measure W :=
  P_W_S ∘ₘ sampleMeasure μ n

/-- Definitional unfolding of `marginalModelMeasure`. -/
theorem marginalModelMeasure_def (μ : Measure Z) (n : ℕ)
    (P_W_S : Kernel (Fin n → Z) W) :
    marginalModelMeasure μ n P_W_S = P_W_S ∘ₘ sampleMeasure μ n := rfl

scoped instance isProbabilityMeasure_marginalModelMeasure (μ : Measure Z) [IsProbabilityMeasure μ]
    (n : ℕ) (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] :
    IsProbabilityMeasure (marginalModelMeasure μ n P_W_S) := by
  rw [marginalModelMeasure_def]
  infer_instance

/-- The second marginal of `jointSampleModelMeasure` equals `marginalModelMeasure`. -/
@[simp, grind =]
theorem snd_jointSampleModelMeasure (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ)
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] :
    (jointSampleModelMeasure μ n P_W_S).snd = marginalModelMeasure μ n P_W_S :=
  Measure.snd_compProd (sampleMeasure μ n) P_W_S

/-- The $N$-codeword product distribution $Q^{\otimes N}$ on $\mathrm{Fin}\, N \to W$ governing the
shared random source codebook $\mathcal{H}_{\mathbf{U}, N} = (\tilde{W}_{\mathbf{U}}[1], \dots,
\tilde{W}_{\mathbf{U}}[N])$ drawn i.i.d. from the prior $Q$ (`main.tex`, Section II, Eq. (1)). -/
def codebookMeasure (Q : Measure W) (N : ℕ) : Measure (Fin N → W) :=
  Measure.pi fun _ : Fin N ↦ Q

/-- Definitional unfolding of `codebookMeasure`. -/
theorem codebookMeasure_def (Q : Measure W) (N : ℕ) :
    codebookMeasure Q N = Measure.pi fun _ : Fin N ↦ Q := rfl

scoped instance isProbabilityMeasure_codebookMeasure (Q : Measure W) [IsProbabilityMeasure Q]
  (N : ℕ) :
    IsProbabilityMeasure (codebookMeasure Q N) := by
  rw [codebookMeasure_def]
  infer_instance

end Measures

/-! ### 2. Loss Function, Population Risk, Empirical Risk, and Generalization Error -/

section Risks

variable {Z W : Type*}

/-- Standing boundedness assumption on the loss function: $\ell(z, w) \in [0, 1]$ for all
$z \in \mathcal{Z}$ and $w \in \mathcal{W}$ (`main.tex`, Section II, line 73). -/
def IsUnitBoundedLoss (ℓ : Z → W → ℝ) : Prop :=
  ∀ z w, 0 ≤ ℓ z w ∧ ℓ z w ≤ 1

/-- Unfolding equivalence for `IsUnitBoundedLoss`. -/
@[simp, grind =]
theorem isUnitBoundedLoss_iff {ℓ : Z → W → ℝ} :
    IsUnitBoundedLoss ℓ ↔ ∀ z w, 0 ≤ ℓ z w ∧ ℓ z w ≤ 1 := Iff.rfl

/-- Hypothesis-space Lipschitz assumption on the loss function:
$|\ell(z, w) - \ell(z, w')| \le \mathfrak{L} \|w - w'\|$ for all $z \in \mathcal{Z}$ and
$w, w' \in \mathcal{W}$ (`main.tex`, Theorem 1, line 127). -/
def IsHypothesisLipschitzLoss [NormedAddCommGroup W] (ℓ : Z → W → ℝ) (L : ℝ) : Prop :=
  ∀ z w w', |ℓ z w - ℓ z w'| ≤ L * ‖w - w'‖

/-- Unfolding equivalence for `IsHypothesisLipschitzLoss`. -/
@[simp, grind =]
theorem isHypothesisLipschitzLoss_iff [NormedAddCommGroup W] {ℓ : Z → W → ℝ} {L : ℝ} :
    IsHypothesisLipschitzLoss ℓ L ↔ ∀ z w w', |ℓ z w - ℓ z w'| ≤ L * ‖w - w'‖ := Iff.rfl

/-- The population risk $\mathcal{L}(w) \coloneqq \mathbb{E}_{Z \sim \mu}[\ell(Z, w)]$ of a
hypothesis $w \in \mathcal{W}$ with respect to the data distribution $\mu$ (`main.tex`, line 73). -/
def populationRisk [MeasurableSpace Z] (μ : Measure Z) (ℓ : Z → W → ℝ) (w : W) : ℝ :=
  ∫ z, ℓ z w ∂μ

/-- Definitional unfolding of `populationRisk`. -/
theorem populationRisk_def [MeasurableSpace Z] (μ : Measure Z) (ℓ : Z → W → ℝ) (w : W) :
    populationRisk μ ℓ w = ∫ z, ℓ z w ∂μ := rfl

/-- The empirical risk $\hat{\mathcal{L}}(s, w) \coloneqq \frac{1}{n} \sum_{i \in [n]} \ell(s_i, w)$
of a hypothesis $w \in \mathcal{W}$ on an $n$-sample $s : \mathrm{Fin}\, n \to \mathcal{Z}$
(`main.tex`, line 73). -/
def empiricalRisk {n : ℕ} (ℓ : Z → W → ℝ) (s : Fin n → Z) (w : W) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (s i) w

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def {n : ℕ} (ℓ : Z → W → ℝ) (s : Fin n → Z) (w : W) :
    empiricalRisk ℓ s w = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (s i) w := rfl

/-- The generalization error $\mathrm{gen}(s, w) \coloneqq \mathcal{L}(w) - \hat{\mathcal{L}}(s, w)$
of a hypothesis $w \in \mathcal{W}$ on a sample $s$ (`main.tex`, line 73). -/
def genError [MeasurableSpace Z] {n : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ)
    (s : Fin n → Z) (w : W) : ℝ :=
  populationRisk μ ℓ w - empiricalRisk ℓ s w

/-- Definitional unfolding of `genError`. -/
theorem genError_def [MeasurableSpace Z] {n : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ)
    (s : Fin n → Z) (w : W) :
    genError μ ℓ s w = populationRisk μ ℓ w - empiricalRisk ℓ s w := rfl

/-- Under `IsUnitBoundedLoss`, `ℓ · w` is integrable under any finite measure `μ`. -/
theorem IsUnitBoundedLoss.integrable [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {ℓ : Z → W → ℝ} (hℓ : IsUnitBoundedLoss ℓ) {w : W}
    (hm : AEStronglyMeasurable (fun z ↦ ℓ z w) μ) :
    Integrable (fun z ↦ ℓ z w) μ :=
  Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all μ fun z ↦ hℓ z w)

/-- Under `IsUnitBoundedLoss` and a probability measure `μ`, the population risk lies in
`[0, 1]`. -/
theorem IsUnitBoundedLoss.populationRisk_mem_Icc [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ} (hℓ : IsUnitBoundedLoss ℓ) (w : W) :
    populationRisk μ ℓ w ∈ Icc (0 : ℝ) 1 := by
  rw [populationRisk_def, mem_Icc]
  refine ⟨integral_nonneg fun z ↦ (hℓ z w).1, ?_⟩
  by_cases hi : Integrable (fun z ↦ ℓ z w) μ
  · calc ∫ z, ℓ z w ∂μ
        ≤ ∫ _z, (1 : ℝ) ∂μ := integral_mono hi (integrable_const 1) fun z ↦ (hℓ z w).2
      _ = 1 := by simp
  · rw [integral_undef hi]; exact zero_le_one

/-- Under `IsUnitBoundedLoss`, the empirical risk lies in `[0, 1]`. -/
theorem IsUnitBoundedLoss.empiricalRisk_mem_Icc {n : ℕ} {ℓ : Z → W → ℝ}
    (hℓ : IsUnitBoundedLoss ℓ) (s : Fin n → Z) (w : W) :
    empiricalRisk ℓ s w ∈ Icc (0 : ℝ) 1 := by
  rw [empiricalRisk_def, mem_Icc]
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ (hℓ (s i) w).1), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (s i) w
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
          gcongr with i
          exact (hℓ (s i) w).2
      _ = 1 := by simp [hn_pos.ne']

/-- Under `IsUnitBoundedLoss` and a probability measure `μ`, the generalization error satisfies
`genError μ ℓ s w ∈ [-1, 1]`. -/
theorem IsUnitBoundedLoss.genError_mem_Icc [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {n : ℕ} {ℓ : Z → W → ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (s : Fin n → Z) (w : W) :
    genError μ ℓ s w ∈ Icc (-1 : ℝ) 1 := by
  have hp := hℓ.populationRisk_mem_Icc (μ := μ) w
  have he := hℓ.empiricalRisk_mem_Icc s w
  rw [genError_def, mem_Icc]
  exact ⟨by linarith [hp.1, he.2], by linarith [hp.2, he.1]⟩

/-- Under `IsUnitBoundedLoss` and a probability measure `μ`, `|genError μ ℓ s w| ≤ 1`. -/
theorem IsUnitBoundedLoss.abs_genError_le_one [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {n : ℕ} {ℓ : Z → W → ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (s : Fin n → Z) (w : W) :
    |genError μ ℓ s w| ≤ 1 :=
  abs_le.mpr (hℓ.genError_mem_Icc s w)

/-- For $n \ge 1$, the generalization error decomposes as the sample average of the centered
coordinate losses $\mathcal{L}(w) - \ell(s_i, w)$. -/
theorem genError_eq_inv_mul_sum [MeasurableSpace Z] {n : ℕ} (hn : 1 ≤ n) (μ : Measure Z)
    (ℓ : Z → W → ℝ) (s : Fin n → Z) (w : W) :
    genError μ ℓ s w = (n : ℝ)⁻¹ * ∑ i : Fin n, (populationRisk μ ℓ w - ℓ (s i) w) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [genError_def, empiricalRisk_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hn_ne, one_mul]

/-- The expected empirical risk over $S \sim \mu^{\otimes n}$ ($n \ge 1$) equals the population
risk $\mathcal{L}(w)$. -/
theorem integral_empiricalRisk_sampleMeasure [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {ℓ : Z → W → ℝ} {w : W}
    (hint : Integrable (fun z ↦ ℓ z w) μ) :
    ∫ s, empiricalRisk ℓ s w ∂sampleMeasure μ n = populationRisk μ ℓ w := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sampleMeasure_def]
  have hcoord : ∀ i : Fin n, Integrable (fun s : Fin n → Z ↦ ℓ (s i) w)
      (Measure.pi fun _ : Fin n ↦ μ) := fun i ↦ by
    have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
    exact hpres.integrable_comp_of_integrable hint
  have hval : ∀ i : Fin n, ∫ s : Fin n → Z, ℓ (s i) w ∂Measure.pi (fun _ : Fin n ↦ μ) =
      populationRisk μ ℓ w := fun i ↦ by
    have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
    have hmap := integral_map (μ := Measure.pi (fun _ : Fin n ↦ μ)) (φ := Function.eval i)
      (Measurable.aemeasurable (measurable_pi_apply i))
      (f := fun z ↦ ℓ z w) (by rw [hpres.map_eq]; exact hint.aestronglyMeasurable)
    rw [hpres.map_eq] at hmap
    exact hmap.symm
  simp only [empiricalRisk_def, integral_const_mul]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hcoord i)]
  simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

/-- For $n \ge 1$, the expected generalization error over $S \sim \mu^{\otimes n}$ vanishes. -/
theorem integral_genError_sampleMeasure [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {ℓ : Z → W → ℝ} {w : W}
    (hint : Integrable (fun z ↦ ℓ z w) μ) :
    ∫ s, genError μ ℓ s w ∂sampleMeasure μ n = 0 := by
  have hemp : Integrable (fun s : Fin n → Z ↦ empiricalRisk ℓ s w) (sampleMeasure μ n) := by
    rw [sampleMeasure_def]
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ ?_) _
    have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
    exact hpres.integrable_comp_of_integrable hint
  simp only [genError_def]
  rw [integral_sub (integrable_const _) hemp, integral_const, probReal_univ, one_smul,
    integral_empiricalRisk_sampleMeasure μ hn hint, sub_self]

variable [NormedAddCommGroup W]

/-- Under `IsHypothesisLipschitzLoss ℓ L`, the empirical risk is $L$-Lipschitz in the hypothesis
argument $w$. -/
theorem IsHypothesisLipschitzLoss.abs_empiricalRisk_sub_le {n : ℕ} {ℓ : Z → W → ℝ} {L : ℝ}
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (s : Fin n → Z) (w w' : W) :
    |empiricalRisk ℓ s w - empiricalRisk ℓ s w'| ≤ L * ‖w - w'‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [empiricalRisk_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_self,
      abs_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [empiricalRisk_def, empiricalRisk_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hn_pos)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, (ℓ (s i) w - ℓ (s i) w')|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |ℓ (s i) w - ℓ (s i) w'| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (L * ‖w - w'‖) := by
          gcongr with i
          exact hL (s i) w w'
      _ = L * ‖w - w'‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Under `IsHypothesisLipschitzLoss ℓ L`, the population risk is $L$-Lipschitz in the hypothesis
argument $w$. -/
theorem IsHypothesisLipschitzLoss.abs_populationRisk_sub_le [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ} {L : ℝ} (hL : IsHypothesisLipschitzLoss ℓ L)
    {w w' : W} (hw : Integrable (fun z ↦ ℓ z w) μ) (hw' : Integrable (fun z ↦ ℓ z w') μ) :
    |populationRisk μ ℓ w - populationRisk μ ℓ w'| ≤ L * ‖w - w'‖ := by
  rw [populationRisk_def, populationRisk_def, ← integral_sub hw hw']
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (hL z w w'))

/-- Under `IsHypothesisLipschitzLoss ℓ L`, the generalization error is $2L$-Lipschitz in the
hypothesis argument $w$. -/
theorem IsHypothesisLipschitzLoss.abs_genError_sub_le [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {n : ℕ} {ℓ : Z → W → ℝ} {L : ℝ}
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (s : Fin n → Z) {w w' : W}
    (hw : Integrable (fun z ↦ ℓ z w) μ) (hw' : Integrable (fun z ↦ ℓ z w') μ) :
    |genError μ ℓ s w - genError μ ℓ s w'| ≤ 2 * L * ‖w - w'‖ := by
  have h1 := hL.abs_populationRisk_sub_le hw hw'
  have h2 := hL.abs_empiricalRisk_sub_le hL_nn s w w'
  calc |genError μ ℓ s w - genError μ ℓ s w'|
      = |(populationRisk μ ℓ w - populationRisk μ ℓ w') -
          (empiricalRisk ℓ s w - empiricalRisk ℓ s w')| := by
        simp only [genError_def]; ring_nf
    _ ≤ |populationRisk μ ℓ w - populationRisk μ ℓ w'| +
        |empiricalRisk ℓ s w - empiricalRisk ℓ s w'| := abs_sub _ _
    _ ≤ L * ‖w - w'‖ + L * ‖w - w'‖ := add_le_add h1 h2
    _ = 2 * L * ‖w - w'‖ := by ring

end Risks

/-! ### 3. Decoder, Precision Refinement, and Distance Reduction $\Delta_{\mathbf{U}}(W, K)$ -/

section PrecisionAndDecoder

variable {Z W : Type*} [NormedAddCommGroup W]

/-- The decoder $\mathcal{D}(K, W_\epsilon) \coloneqq \tilde{W}_{\mathbf{U}}[K] + W_\epsilon$
at the server (`main.tex`, Section II, Eq. (4), line 105). -/
def decodeModel {N : ℕ} (c : Fin N → W) (k : Fin N) (w_eps : W) : W :=
  c k + w_eps

/-- Definitional unfolding of `decodeModel`. -/
@[simp, grind =]
theorem decodeModel_def {N : ℕ} (c : Fin N → W) (k : Fin N) (w_eps : W) :
    decodeModel c k w_eps = c k + w_eps := rfl

/-- The difference $\mathcal{D}(K, W_\epsilon) - \tilde{W}_{\mathbf{U}}[K]$ equals $W_\epsilon$. -/
@[grind =]
theorem decodeModel_sub_codeword {N : ℕ} (c : Fin N → W) (k : Fin N) (w_eps : W) :
    decodeModel c k w_eps - c k = w_eps := add_sub_cancel_left (c k) w_eps

/-- The "no precision" refinement $W_\epsilon = 0$ (`main.tex`, Section II, line 101). -/
def noPrecision {N : ℕ} (_w : W) (_c : Fin N → W) (_k : Fin N) : W := 0

/-- Evaluation of `noPrecision`. -/
@[simp, grind =]
theorem noPrecision_apply {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) :
    noPrecision w c k = 0 := rfl

/-- The "full precision" refinement $W_\epsilon = W - \tilde{W}_{\mathbf{U}}[K]$
(`main.tex`, Section II, line 101). -/
def fullPrecision {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) : W :=
  w - c k

/-- Evaluation of `fullPrecision`. -/
@[simp, grind =]
theorem fullPrecision_apply {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) :
    fullPrecision w c k = w - c k := rfl

/-- Decoding with `noPrecision` returns the selected codeword $\tilde{W}_{\mathbf{U}}[K]$. -/
@[grind =]
theorem decodeModel_noPrecision {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) :
    decodeModel c k (noPrecision w c k) = c k := by simp

/-- Decoding with `fullPrecision` recovers the exact local model $W$. -/
@[grind =]
theorem decodeModel_fullPrecision {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) :
    decodeModel c k (fullPrecision w c k) = w := by simp

/-- The distance reduction $\Delta_{\mathbf{U}}(W, K) \coloneqq \|W - \tilde{W}_{\mathbf{U}}[K]\| -
\|W - \mathcal{D}(K, W_\epsilon)\|$ achieved by sending the precision refinement $W_\epsilon$
(`main.tex`, Section II, line 109). -/
def precisionGain {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) (w_eps : W) : ℝ :=
  ‖w - c k‖ - ‖w - decodeModel c k w_eps‖

/-- Definitional unfolding of `precisionGain`. -/
theorem precisionGain_def {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) (w_eps : W) :
    precisionGain w c k w_eps = ‖w - c k‖ - ‖w - decodeModel c k w_eps‖ := rfl

/-- At zero precision refinement $w_\epsilon = 0$, the distance reduction vanishes. -/
@[simp, grind =]
theorem precisionGain_zero {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) :
    precisionGain w c k 0 = 0 := by simp [precisionGain_def]

/-- Under `noPrecision`, the distance reduction $\Delta_{\mathbf{U}}(W, K)$ is zero. -/
@[grind =]
theorem precisionGain_noPrecision {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) :
    precisionGain w c k (noPrecision w c k) = 0 := by simp

/-- Under `fullPrecision`, the distance reduction $\Delta_{\mathbf{U}}(W, K)$ equals
$\|W - \tilde{W}_{\mathbf{U}}[K]\|$. -/
@[grind =]
theorem precisionGain_fullPrecision {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) :
    precisionGain w c k (fullPrecision w c k) = ‖w - c k‖ := by simp [precisionGain_def]

/-- Exact identity relating $\|W - \mathcal{D}(K, W_\epsilon)\|$,
$\|W - \tilde{W}_{\mathbf{U}}[K]\|$, and $\Delta_{\mathbf{U}}(W, K)$. -/
theorem norm_sub_decodeModel_eq {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) (w_eps : W) :
    ‖w - decodeModel c k w_eps‖ = ‖w - c k‖ - precisionGain w c k w_eps := by
  simp [precisionGain_def]

/-- By the reverse triangle inequality, $\Delta_{\mathbf{U}}(W, K) \le \|W_\epsilon\|$. -/
theorem precisionGain_le_norm {N : ℕ} (w : W) (c : Fin N → W) (k : Fin N) (w_eps : W) :
    precisionGain w c k w_eps ≤ ‖w_eps‖ := by
  rw [precisionGain_def, decodeModel_def]
  have h := norm_sub_norm_le (w - c k) w_eps
  rw [sub_sub] at h
  linarith

/-- Standing validity condition on a deterministic precision refinement map
$W_\epsilon : \mathcal{W} \times (\mathrm{Fin}\, N \to \mathcal{W}) \times \mathrm{Fin}\, N \to
\mathcal{W}$ (`main.tex`, Section II, lines 101 and 107–111):
$\|W_\epsilon\| \le \|W - \tilde{W}_{\mathbf{U}}[K]\|$ and $\Delta_{\mathbf{U}}(W, K) \ge 0$. -/
def IsValidPrecision {N : ℕ} (W_eps : W → (Fin N → W) → Fin N → W) : Prop :=
  ∀ w c k, ‖W_eps w c k‖ ≤ ‖w - c k‖ ∧ 0 ≤ precisionGain w c k (W_eps w c k)

/-- Unfolding equivalence for `IsValidPrecision`. -/
@[simp, grind =]
theorem isValidPrecision_iff {N : ℕ} {W_eps : W → (Fin N → W) → Fin N → W} :
    IsValidPrecision W_eps ↔
      ∀ w c k, ‖W_eps w c k‖ ≤ ‖w - c k‖ ∧ 0 ≤ precisionGain w c k (W_eps w c k) := Iff.rfl

/-- `noPrecision` satisfies `IsValidPrecision`. -/
theorem isValidPrecision_noPrecision {N : ℕ} : IsValidPrecision (noPrecision (W := W) (N := N)) :=
  fun w c k ↦ ⟨by simp, by rw [precisionGain_noPrecision]⟩

/-- `fullPrecision` satisfies `IsValidPrecision`. -/
theorem isValidPrecision_fullPrecision {N : ℕ} :
    IsValidPrecision (fullPrecision (W := W) (N := N)) :=
  fun w c k ↦ ⟨by simp, by rw [precisionGain_fullPrecision]; exact norm_nonneg _⟩

/-- Pointwise empirical risk bound for the decoded model $\mathcal{D}(K, W_\epsilon)$ in terms of
$\hat{\mathcal{L}}(s, w)$, $\|w - \tilde{W}_{\mathbf{U}}[k]\|$, and $\Delta_{\mathbf{U}}(w, k)$
(`main.tex`, Proof of Theorem 1 Part i, line 250, and Proof of Theorem 2 Part i, line 333). -/
theorem empiricalRisk_decodeModel_le {n N : ℕ} {ℓ : Z → W → ℝ} {L : ℝ}
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (s : Fin n → Z) (w : W) (c : Fin N → W) (k : Fin N) (w_eps : W) :
    empiricalRisk ℓ s (decodeModel c k w_eps) ≤
      empiricalRisk ℓ s w + L * (‖w - c k‖ - precisionGain w c k w_eps) := by
  have h := hL.abs_empiricalRisk_sub_le hL_nn s (decodeModel c k w_eps) w
  rw [norm_sub_rev, norm_sub_decodeModel_eq] at h
  linarith [(abs_le.mp h).2]

/-- Pointwise generalization error difference bound between $\mathcal{D}(K, W_\epsilon)$ and
$\tilde{W}_{\mathbf{U}}[K]$ (`main.tex`, Proof of Theorem 1 Part ii, line 308, and Proof of
Theorem 2 Part ii, line 356):
$|\mathrm{gen}(s, \mathcal{D}(k, w_\epsilon)) - \mathrm{gen}(s, \tilde{W}_{\mathbf{U}}[k])| \le
2 \mathfrak{L} \|w_\epsilon\|$. -/
theorem abs_genError_decodeModel_sub_le [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {n N : ℕ} {ℓ : Z → W → ℝ} {L : ℝ}
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (s : Fin n → Z) (c : Fin N → W) (k : Fin N) (w_eps : W)
    (hint₁ : Integrable (fun z ↦ ℓ z (decodeModel c k w_eps)) μ)
    (hint₂ : Integrable (fun z ↦ ℓ z (c k)) μ) :
    |genError μ ℓ s (decodeModel c k w_eps) - genError μ ℓ s (c k)| ≤ 2 * L * ‖w_eps‖ := by
  simpa only [decodeModel_sub_codeword] using
    hL.abs_genError_sub_le hL_nn s hint₁ hint₂

/-- Pointwise squared generalization error difference bound used in step `(a)` and `(b)` of
Theorem 1 Part ii (`main.tex`, lines 305–308): under `IsUnitBoundedLoss` and
`IsHypothesisLipschitzLoss`,
$\mathrm{gen}(s, \mathcal{D}(k, w_\epsilon))^2 - \mathrm{gen}(s, \tilde{W}_{\mathbf{U}}[k])^2 \le
4 \mathfrak{L} \|w_\epsilon\|$. -/
theorem sq_genError_decodeModel_sub_sq_le [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {n N : ℕ} {ℓ : Z → W → ℝ} {L : ℝ}
    (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (s : Fin n → Z) (c : Fin N → W) (k : Fin N) (w_eps : W)
    (hint₁ : Integrable (fun z ↦ ℓ z (decodeModel c k w_eps)) μ)
    (hint₂ : Integrable (fun z ↦ ℓ z (c k)) μ) :
    genError μ ℓ s (decodeModel c k w_eps) ^ 2 - genError μ ℓ s (c k) ^ 2 ≤
      4 * L * ‖w_eps‖ := by
  have hb₁ := hℓ.abs_genError_le_one (μ := μ) s (decodeModel c k w_eps)
  have hb₂ := hℓ.abs_genError_le_one (μ := μ) s (c k)
  have hdiff := abs_genError_decodeModel_sub_le hL hL_nn s c k w_eps hint₁ hint₂
  have hsum : |genError μ ℓ s (decodeModel c k w_eps) + genError μ ℓ s (c k)| ≤ 2 := by
    calc |genError μ ℓ s (decodeModel c k w_eps) + genError μ ℓ s (c k)|
        ≤ |genError μ ℓ s (decodeModel c k w_eps)| + |genError μ ℓ s (c k)| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add hb₁ hb₂
      _ = 2 := by norm_num
  calc genError μ ℓ s (decodeModel c k w_eps) ^ 2 - genError μ ℓ s (c k) ^ 2
      ≤ |genError μ ℓ s (decodeModel c k w_eps) ^ 2 - genError μ ℓ s (c k) ^ 2| := le_abs_self _
    _ = |genError μ ℓ s (decodeModel c k w_eps) + genError μ ℓ s (c k)| *
        |genError μ ℓ s (decodeModel c k w_eps) - genError μ ℓ s (c k)| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ 2 * (2 * L * ‖w_eps‖) :=
        mul_le_mul hsum hdiff (abs_nonneg _) zero_le_two
    _ = 4 * L * ‖w_eps‖ := by ring

/-- Pointwise uniform upper bound $\mathrm{gen}(s, \mathcal{D}(k, w_\epsilon))^2 -
\mathrm{gen}(s, \tilde{W}_{\mathbf{U}}[k])^2 \le 1$ under `IsUnitBoundedLoss` (`main.tex`, step
`(a)` of Theorem 1 Part ii, line 306). -/
theorem sq_genError_decodeModel_sub_sq_le_one [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {n N : ℕ} {ℓ : Z → W → ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (s : Fin n → Z) (c : Fin N → W) (k : Fin N) (w_eps : W) :
    genError μ ℓ s (decodeModel c k w_eps) ^ 2 - genError μ ℓ s (c k) ^ 2 ≤ 1 := by
  have hb₁ : |genError μ ℓ s (decodeModel c k w_eps)| ≤ 1 :=
    hℓ.abs_genError_le_one (μ := μ) s (decodeModel c k w_eps)
  have hsq₁ : genError μ ℓ s (decodeModel c k w_eps) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb₁ 2
  have hsq₂ : 0 ≤ genError μ ℓ s (c k) ^ 2 := sq_nonneg _
  linarith

/-- Non-constant unit-bounded $1$-Lipschitz loss $\ell(z, w) \coloneqq \min(1, \|w - z\|)$
instantiating the standing loss assumptions (`main.tex`, Section II, line 73 and Section III,
line 127). -/
def clippedDistLoss (z w : W) : ℝ := min 1 ‖w - z‖

/-- Definitional unfolding of `clippedDistLoss`. -/
theorem clippedDistLoss_def (z w : W) : clippedDistLoss z w = min 1 ‖w - z‖ := rfl

/-- At $w = z$, `clippedDistLoss z z = 0`. -/
@[simp, grind =]
theorem clippedDistLoss_self (z : W) : clippedDistLoss z z = 0 := by
  simp [clippedDistLoss]

/-- `clippedDistLoss` takes values in $[0, 1]$. -/
theorem isUnitBoundedLoss_clippedDistLoss : IsUnitBoundedLoss (clippedDistLoss : W → W → ℝ) :=
  fun z w ↦ ⟨le_min zero_le_one (norm_nonneg (w - z)), min_le_left 1 ‖w - z‖⟩

/-- `clippedDistLoss` is $1$-Lipschitz in the hypothesis argument. -/
theorem isHypothesisLipschitzLoss_clippedDistLoss :
    IsHypothesisLipschitzLoss (clippedDistLoss : W → W → ℝ) 1 := by
  intro z w w'
  dsimp [clippedDistLoss]
  have hnorm : |‖w - z‖ - ‖w' - z‖| ≤ 1 * ‖w - w'‖ := by
    rw [one_mul, ← sub_sub_sub_cancel_right w w' z]
    exact abs_norm_sub_norm_le (w - z) (w' - z)
  have h1 := le_abs_self (‖w - z‖ - ‖w' - z‖)
  have h2 := neg_le_abs (‖w - z‖ - ‖w' - z‖)
  rcases min_cases 1 ‖w - z‖ with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases min_cases 1 ‖w' - z‖ with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
    rw [ha1, hb1] <;>
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hnorm

/-- `clippedDistLoss` on $\mathbb{R} \times \mathbb{R}$ is jointly measurable. -/
theorem measurable_uncurry_clippedDistLoss_real :
    Measurable (Function.uncurry (clippedDistLoss : ℝ → ℝ → ℝ)) :=
  measurable_const.min (measurable_snd.sub measurable_fst).norm

/-- `clippedDistLoss` on $\mathbb{R}$ is non-constant ($\ell(0, 0) = 0 \ne 1 = \ell(0, 1)$). -/
theorem clippedDistLoss_zero_zero_ne_zero_one :
    clippedDistLoss (0 : ℝ) (0 : ℝ) ≠ clippedDistLoss (0 : ℝ) (1 : ℝ) := by
  norm_num [clippedDistLoss]

end PrecisionAndDecoder

/-! ### 4. Concrete Non-Degenerate Intended-Domain Benchmark Carriers -/

section BenchmarkCarriers

/-- Balanced two-point probability measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on
$\mathbb{R}$, providing a non-Dirac data and prior distribution for intended-domain witnesses. -/
def twoPointMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `twoPointMeasure`. -/
theorem twoPointMeasure_def :
    twoPointMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) := rfl

/-- `twoPointMeasure` is a probability measure on $\mathbb{R}$. -/
scoped instance isProbabilityMeasure_twoPointMeasure :
    IsProbabilityMeasure twoPointMeasure where
  measure_univ := by
    rw [twoPointMeasure_def]
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- `twoPointMeasure` is genuinely non-Dirac: it is distinct from every point mass $\delta_a$. -/
theorem twoPointMeasure_ne_dirac (a : ℝ) : twoPointMeasure ≠ Measure.dirac a := by
  intro h
  have h0 : twoPointMeasure.real {(0 : ℝ)} = 1 / 2 := by
    rw [measureReal_def, twoPointMeasure_def]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.mem_singleton_iff, one_ne_zero, not_false_eq_true, Set.indicator_of_notMem,
      Set.indicator_of_mem, smul_eq_mul, mul_zero, add_zero]
    norm_num
  rw [h, Measure.dirac_real_apply] at h0
  by_cases ha : a ∈ ({(0 : ℝ)} : Set ℝ)
  · rw [Set.indicator_of_mem ha] at h0; norm_num at h0
  · rw [Set.indicator_of_notMem ha] at h0; norm_num at h0

/-- Data-dependent two-sample empirical-mean learning algorithm
$\mathcal{A}(s) = \frac{s_0 + s_1}{2}$ represented as a deterministic Markov kernel on $\mathbb{R}$
(`main.tex`, Section II, line 71). -/
def sampleMeanKernel : Kernel (Fin 2 → ℝ) ℝ :=
  Kernel.deterministic (fun s : Fin 2 → ℝ ↦ (s 0 + s 1) / 2)
    (((measurable_pi_apply 0).add (measurable_pi_apply 1)).div_const 2)

/-- `sampleMeanKernel` is a Markov kernel. -/
scoped instance isMarkovKernel_sampleMeanKernel : IsMarkovKernel sampleMeanKernel := by
  rw [sampleMeanKernel]
  infer_instance

/-- Evaluation of `sampleMeanKernel` on a training sample $s : \mathrm{Fin}\, 2 \to \mathbb{R}$. -/
@[simp, grind =]
theorem sampleMeanKernel_apply (s : Fin 2 → ℝ) :
    sampleMeanKernel s = Measure.dirac ((s 0 + s 1) / 2) :=
  Kernel.deterministic_apply _ s

/-- `sampleMeanKernel` genuinely depends on the training dataset $S$. -/
theorem sampleMeanKernel_zero_ne_one :
    sampleMeanKernel (fun _ ↦ 0) ≠ sampleMeanKernel (fun _ ↦ 1) := by
  intro h
  have h0 : (sampleMeanKernel (fun _ ↦ 0)).real {(0 : ℝ)} =
      (sampleMeanKernel (fun _ ↦ 1)).real {(0 : ℝ)} :=
    congrArg (fun m : Measure ℝ ↦ m.real {(0 : ℝ)}) h
  simp only [sampleMeanKernel_apply, Measure.dirac_real_apply] at h0
  norm_num at h0

end BenchmarkCarriers

end Papers.arxiv_2406_08193

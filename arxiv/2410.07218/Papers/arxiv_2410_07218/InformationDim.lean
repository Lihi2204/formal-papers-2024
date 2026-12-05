module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Ponte Bejarano, Juan Carlos Ponte
   Bejarano, Alexis Rodriguez Carranza, Eddy Cristiam Mirando Ramos, "Estimaci\'on de la
   dimensi\'on de Hausdorff por dimensi\'on de conteo por cajas y dimensi\'on de informaci\'on",
   arXiv:2410.07218 (v1), https://arxiv.org/abs/2410.07218. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07218.BoxDim
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Information Dimension and Comparison with Box-Counting and Hausdorff Dimensions

Formalization of base-2 Shannon entropy, empirical box-partition measures, scale-dependent
information content $S(r)$, information dimension $\dim_{\mathrm{I}}$, the upper bound
$\dim_{\mathrm{I}}(A) \le \dim_{\mathrm{B}}(A)$, and the Hausdorff lower bound
$\dim_{\mathrm{H}}(A) \le \dim_{\mathrm{I}}(A)$ under the uniform-entropy covering hypothesis,
together with sharp counterexamples showing why both the scale-$r$ cover bound and the
uniform-entropy condition are essential, under standard Lean axioms (`arXiv:2410.07218v1`).

## Main declarations

* `Papers.arxiv_2410_07218.shannonEntropyBase2`,
  `Papers.arxiv_2410_07218.shannonEntropyBase2_eq_sum_logb`,
  `Papers.arxiv_2410_07218.shannonEntropyBase2_nonneg`,
  `Papers.arxiv_2410_07218.shannonEntropyBase2_le_logb_card`,
  `Papers.arxiv_2410_07218.shannonEntropyBase2_eq_logb_card_iff`,
  `Papers.arxiv_2410_07218.uniformMeasure`,
  `Papers.arxiv_2410_07218.klDiv_uniform_nonneg`,
  `Papers.arxiv_2410_07218.shannonEntropyBase2_uniform`:
  base-2 Shannon entropy, uniform probability measure, Gibbs' inequality via
  `InformationTheory.klDiv` against the uniform measure, and the $\log_2 |\alpha|$ maximum-entropy
  bound.
* `Papers.arxiv_2410_07218.infoContent`,
  `Papers.arxiv_2410_07218.empiricalCellMeasure`,
  `Papers.arxiv_2410_07218.infoScaleRatio`,
  `Papers.arxiv_2410_07218.eUpperInfoDim`,
  `Papers.arxiv_2410_07218.eLowerInfoDim`,
  `Papers.arxiv_2410_07218.HasInfoDim`:
  scale-dependent information content $S(r)$, empirical cell probability measures on finite
  box partitions of a finite point set $A \subset \mathbb{R}^n$, logarithmic scale ratios, and
  upper/lower/exact information dimensions.
* `Papers.arxiv_2410_07218.infoScaleRatio_le_boxDimScaleRatio`,
  `Papers.arxiv_2410_07218.eUpperInfoDim_le_eUpperBoxDim`,
  `Papers.arxiv_2410_07218.eLowerInfoDim_le_lowerBoxDim`,
  `Papers.arxiv_2410_07218.infoDim_le_boxDim`,
  `Papers.arxiv_2410_07218.rel2_unbounded_card_counterexample`:
  the upper bound $\dim_{\mathrm{I}}(A) \le \dim_{\mathrm{B}}(A)$ when cell counts are bounded by
  covering numbers, and a counterexample on $\{0\} \subset \mathbb{R}$ when event counts are not
  linked to scale-$r$ covers.
* `Papers.arxiv_2410_07218.dimH_le_eLowerInfoDim`,
  `Papers.arxiv_2410_07218.dimH_le_eUpperInfoDim`,
  `Papers.arxiv_2410_07218.dimH_le_of_hasInfoDim`,
  `Papers.arxiv_2410_07218.rel3_nonuniform_counterexample`:
  the Hausdorff lower bound $\dim_{\mathrm{H}}(A) \le \dim_{\mathrm{I}}(A)$ under the
  uniform-entropy hypothesis $S(r) = \log_2 N_r(A)$, and a Dirac point-mass counterexample on
  $[0, 1] \subset \mathbb{R}$ showing necessity of the uniformity assumption.
-/

@[expose] public section

namespace Papers.arxiv_2410_07218

open Bornology Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

/-! ### Base-2 Shannon Entropy and Gibbs' Inequality -/

section ShannonBase2

/-- Base-2 discrete Shannon entropy
$H_2(\mu) = -\sum_{x \in \alpha} \mu(\{x\}) \log_2 \mu(\{x\})$ of a measure $\mu$ on a finite
measurable space $\alpha$. -/
noncomputable def shannonEntropyBase2 {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ : Measure α) : ℝ :=
  InformationTheory.shannonEntropyReal μ / Real.log 2

/-- Definitional unfolding of `shannonEntropyBase2`. -/
theorem shannonEntropyBase2_def {α : Type*} [Fintype α] [MeasurableSpace α] (μ : Measure α) :
    shannonEntropyBase2 μ = InformationTheory.shannonEntropyReal μ / Real.log 2 := rfl

/-- Base-2 Shannon entropy equals $-\sum_{x \in \alpha} \mu(\{x\}) \log_2 \mu(\{x\})$. -/
theorem shannonEntropyBase2_eq_sum_logb {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ : Measure α) :
    shannonEntropyBase2 μ = - ∑ x : α, μ.real {x} * Real.logb 2 (μ.real {x}) := by
  rw [shannonEntropyBase2_def, InformationTheory.shannonEntropyReal_def, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.negMulLog, Real.logb]; ring

/-- Base-2 Shannon entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem shannonEntropyBase2_zero {α : Type*} [Fintype α] [MeasurableSpace α] :
    shannonEntropyBase2 (0 : Measure α) = 0 := by simp [shannonEntropyBase2_def]

/-- Base-2 Shannon entropy of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem shannonEntropyBase2_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    shannonEntropyBase2 (Measure.dirac a) = 0 := by simp [shannonEntropyBase2_def]

/-- Base-2 Shannon entropy of any probability measure on a finite space is nonnegative. -/
theorem shannonEntropyBase2_nonneg {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : 0 ≤ shannonEntropyBase2 μ :=
  div_nonneg (InformationTheory.shannonEntropyReal_nonneg μ) (Real.log_pos one_lt_two).le

/-- Base-2 Shannon entropy of a probability measure on a finite measurable singleton space is at
most $\log_2 |\alpha|$. -/
theorem shannonEntropyBase2_le_logb_card {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    shannonEntropyBase2 μ ≤ Real.logb 2 (Fintype.card α) := by
  rw [shannonEntropyBase2_def, Real.logb]
  exact div_le_div_of_nonneg_right (InformationTheory.shannonEntropyReal_le_log_card μ)
    (Real.log_pos one_lt_two).le

/-- Base-2 Shannon entropy attains $\log_2 |\alpha|$ if and only if $\mu$ is uniform on $\alpha$. -/
theorem shannonEntropyBase2_eq_logb_card_iff {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    shannonEntropyBase2 μ = Real.logb 2 (Fintype.card α) ↔
      ∀ x : α, μ {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [shannonEntropyBase2_def, Real.logb, div_left_inj₀ (Real.log_pos one_lt_two).ne',
    InformationTheory.shannonEntropyReal_eq_log_card_iff]

/-- The uniform probability measure on a nonempty finite measurable space $\alpha$. -/
noncomputable def uniformMeasure (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    Measure α := (PMF.uniformFintype α).toMeasure

/-- Definitional unfolding of `uniformMeasure`. -/
theorem uniformMeasure_def (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    uniformMeasure α = (PMF.uniformFintype α).toMeasure := rfl

instance instIsProbabilityMeasureUniformMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : IsProbabilityMeasure (uniformMeasure α) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Every singleton has mass $|\alpha|^{-1}$ under `uniformMeasure α`. -/
@[simp, grind =]
theorem uniformMeasure_singleton {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : α) :
    uniformMeasure α {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformMeasure_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    PMF.uniformFintype_apply]

/-- Every singleton has real mass $|\alpha|^{-1}$ under `uniformMeasure α`. -/
@[simp]
theorem uniformMeasure_real_singleton {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : α) :
    (uniformMeasure α).real {x} = (Fintype.card α : ℝ)⁻¹ := by
  rw [Measure.real, uniformMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The base-2 Shannon entropy of `uniformMeasure α` equals $\log_2 |\alpha|$. -/
theorem shannonEntropyBase2_uniform (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    shannonEntropyBase2 (uniformMeasure α) = Real.logb 2 (Fintype.card α) :=
  (shannonEntropyBase2_eq_logb_card_iff (uniformMeasure α)).mpr fun x ↦ uniformMeasure_singleton x

private lemma ac_uniformMeasure {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) : μ ≪ uniformMeasure α := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have h0 : uniformMeasure α {x} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans_eq hs) zero_le
    rw [uniformMeasure_singleton, ENNReal.inv_eq_zero] at h0
    exact (ENNReal.natCast_ne_top (Fintype.card α)) h0
  simp [hs_empty]

private lemma rnDeriv_uniformMeasure_toReal {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) (x : α) :
    (μ.rnDeriv (uniformMeasure α) x).toReal = μ.real {x} / (uniformMeasure α).real {x} := by
  have hu_ne_zero : uniformMeasure α {x} ≠ 0 := by
    rw [uniformMeasure_singleton, ne_eq, ENNReal.inv_eq_zero]; exact ENNReal.natCast_ne_top _
  have hmul : μ.rnDeriv (uniformMeasure α) x * uniformMeasure α {x} = μ {x} := by
    simpa [lintegral_singleton, mul_comm] using
      Measure.setLIntegral_rnDeriv (ac_uniformMeasure μ) {x}
  have hdiv : μ.rnDeriv (uniformMeasure α) x = μ {x} / uniformMeasure α {x} := by
    rw [← hmul, ENNReal.mul_div_cancel_right hu_ne_zero (measure_ne_top _ _)]
  rw [hdiv, ENNReal.toReal_div, Measure.real, Measure.real]

/-- Base-2 Kullback--Leibler divergence against the uniform measure equals
$\sum_{x \in \alpha} \mu(\{x\}) \log_2(\mu(\{x\}) / u(\{x\}))$. -/
theorem klDiv_uniform_eq_sum_logb {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    (InformationTheory.klDiv μ (uniformMeasure α)).toReal / Real.log 2 =
      ∑ x : α, μ.real {x} * Real.logb 2 (μ.real {x} / (uniformMeasure α).real {x}) := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq (ac_uniformMeasure μ) (by simp),
    MeasureTheory.integral_fintype (f := MeasureTheory.llr μ (uniformMeasure α)) (μ := μ)
      Integrable.of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul, MeasureTheory.llr_def, rnDeriv_uniformMeasure_toReal, Real.logb]; ring

/-- The base-2 KL divergence against the uniform measure decomposes as
$\log_2 |\alpha| - H_2(\mu)$. -/
theorem klDiv_uniform_eq_logb_card_sub {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} * Real.logb 2 (μ.real {x} / (uniformMeasure α).real {x}) =
      Real.logb 2 (Fintype.card α) - shannonEntropyBase2 μ := by
  rw [shannonEntropyBase2_eq_sum_logb, sub_neg_eq_add]
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm :
      ∑ x : α, μ.real {x} * Real.logb 2 (μ.real {x} / (uniformMeasure α).real {x}) =
        ∑ x : α, (μ.real {x} * Real.logb 2 (μ.real {x}) +
          μ.real {x} * Real.logb 2 (Fintype.card α)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [uniformMeasure_real_singleton, div_inv_eq_mul]
    by_cases hx : μ.real {x} = 0
    · simp [hx]
    · rw [Real.logb_mul hx hcard_pos.ne']; ring
  have hsum_one : ∑ x : α, μ.real {x} = 1 := by
    simpa [Measure.real] using MeasureTheory.sum_measureReal_singleton (μ := μ) Finset.univ
  rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_one, one_mul, add_comm]

/-- **Gibbs' inequality** relative to the uniform measure:
$\sum_{x \in \alpha} \mu(\{x\}) \log_2(\mu(\{x\}) / u(\{x\})) \ge 0$. -/
theorem klDiv_uniform_nonneg {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    0 ≤ ∑ x : α, μ.real {x} * Real.logb 2 (μ.real {x} / (uniformMeasure α).real {x}) := by
  rw [← klDiv_uniform_eq_sum_logb]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- Derivation of $H_2(\mu) \le \log_2 |\alpha|$ directly from Gibbs' inequality for
`InformationTheory.klDiv` against `uniformMeasure α`. -/
theorem shannonEntropyBase2_le_logb_card_of_klDiv {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    shannonEntropyBase2 μ ≤ Real.logb 2 (Fintype.card α) := by
  have hnn := klDiv_uniform_nonneg μ
  rw [klDiv_uniform_eq_logb_card_sub] at hnn
  linarith

end ShannonBase2

/-! ### Scale-Dependent Information Content, Empirical Cell Measures, and Information Dimension -/

section InfoDimension

/-- Scale-dependent information content $S(r) = H_2(\mu_r)$ in bits for a scale-indexed family
of finite measures $\mu_r$ on $\iota(r)$. -/
noncomputable def infoContent {ι : ℝ → Type*} [∀ r, Fintype (ι r)]
    [∀ r, MeasurableSpace (ι r)] (μ : (r : ℝ) → Measure (ι r)) (r : ℝ) : ℝ :=
  shannonEntropyBase2 (μ r)

/-- Definitional unfolding of `infoContent`. -/
theorem infoContent_def {ι : ℝ → Type*} [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)]
    (μ : (r : ℝ) → Measure (ι r)) (r : ℝ) : infoContent μ r = shannonEntropyBase2 (μ r) := rfl

/-- Pointwise evaluation of `infoContent`. -/
@[simp, grind =]
theorem infoContent_apply {ι : ℝ → Type*} [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)]
    (μ : (r : ℝ) → Measure (ι r)) (r : ℝ) : infoContent μ r = shannonEntropyBase2 (μ r) := rfl

/-- Expansion of `infoContent μ r` as a base-2 Shannon entropy sum. -/
theorem infoContent_eq_sum_logb {ι : ℝ → Type*} [∀ r, Fintype (ι r)]
    [∀ r, MeasurableSpace (ι r)] (μ : (r : ℝ) → Measure (ι r)) (r : ℝ) :
    infoContent μ r = - ∑ i : ι r, (μ r).real {i} * Real.logb 2 ((μ r).real {i}) :=
  shannonEntropyBase2_eq_sum_logb (μ r)

/-- Nonnegativity of `infoContent μ r` for probability measures. -/
theorem infoContent_nonneg {ι : ℝ → Type*} [∀ r, Fintype (ι r)]
    [∀ r, MeasurableSpace (ι r)] (μ : (r : ℝ) → Measure (ι r)) [∀ r, IsProbabilityMeasure (μ r)]
    (r : ℝ) : 0 ≤ infoContent μ r :=
  shannonEntropyBase2_nonneg (μ r)

/-- Upper bound `infoContent μ r ≤ Real.logb 2 (Fintype.card (ι r))` at every scale `r`. -/
theorem infoContent_le_logb_card {ι : ℝ → Type*} [∀ r, Fintype (ι r)]
    [∀ r, MeasurableSpace (ι r)] [∀ r, MeasurableSingletonClass (ι r)]
    (μ : (r : ℝ) → Measure (ι r)) [∀ r, IsProbabilityMeasure (μ r)] (r : ℝ) :
    infoContent μ r ≤ Real.logb 2 (Fintype.card (ι r)) :=
  shannonEntropyBase2_le_logb_card (μ r)

/-- Empirical probability measure on a cell index type $\iota$ induced by counting points of a
finite set $A \subset \mathbb{R}^n$ falling in each cell $B_i$:
$p_i = |B_i \cap A| / |A|$. -/
noncomputable def empiricalCellMeasure {n : ℕ} {ι : Type*} [MeasurableSpace ι]
    (A : Finset (EuclideanSpace ℝ (Fin n))) (B : ι → Set (EuclideanSpace ℝ (Fin n))) :
    Measure ι :=
  Measure.sum fun i : ι ↦
    (((B i ∩ (A : Set (EuclideanSpace ℝ (Fin n)))).ncard : ℝ≥0∞) / (A.card : ℝ≥0∞)) •
      Measure.dirac i

/-- Definitional unfolding of `empiricalCellMeasure`. -/
theorem empiricalCellMeasure_def {n : ℕ} {ι : Type*} [MeasurableSpace ι]
    (A : Finset (EuclideanSpace ℝ (Fin n))) (B : ι → Set (EuclideanSpace ℝ (Fin n))) :
    empiricalCellMeasure A B =
      Measure.sum fun i : ι ↦
        (((B i ∩ (A : Set (EuclideanSpace ℝ (Fin n)))).ncard : ℝ≥0∞) / (A.card : ℝ≥0∞)) •
          Measure.dirac i := rfl

/-- Cell mass of `{i}` under `empiricalCellMeasure A B`. -/
@[simp]
theorem empiricalCellMeasure_singleton {n : ℕ} {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (A : Finset (EuclideanSpace ℝ (Fin n)))
    (B : ι → Set (EuclideanSpace ℝ (Fin n))) (i : ι) :
    empiricalCellMeasure A B {i} =
      ((B i ∩ (A : Set (EuclideanSpace ℝ (Fin n)))).ncard : ℝ≥0∞) / (A.card : ℝ≥0∞) := by
  classical
  cases nonempty_fintype ι
  rw [empiricalCellMeasure_def, Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Real-valued cell probability $p_i = |B_i \cap A| / |A|$ under `empiricalCellMeasure A B`. -/
@[simp]
theorem empiricalCellMeasure_real_singleton {n : ℕ} {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (A : Finset (EuclideanSpace ℝ (Fin n)))
    (B : ι → Set (EuclideanSpace ℝ (Fin n))) (i : ι) :
    (empiricalCellMeasure A B).real {i} =
      ((B i ∩ (A : Set (EuclideanSpace ℝ (Fin n)))).ncard : ℝ) / (A.card : ℝ) := by
  rw [Measure.real, empiricalCellMeasure_singleton, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- When $A$ is nonempty and the family $\{B_i\}_{i \in \iota}$ partitions $A$,
`empiricalCellMeasure A B` is a probability measure. -/
theorem isProbabilityMeasure_empiricalCellMeasure {n : ℕ} {ι : Type*} [Finite ι]
    [MeasurableSpace ι]
    {A : Finset (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty)
    {B : ι → Set (EuclideanSpace ℝ (Fin n))} (hpart : ∀ a ∈ A, ∃! i : ι, a ∈ B i) :
    IsProbabilityMeasure (empiricalCellMeasure A B) := by
  classical
  cases nonempty_fintype ι
  have hA_card : 0 < A.card := Finset.card_pos.mpr hA
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨i₀, _, _⟩ := hpart a₀ ha₀
  have hι_ne : Nonempty ι := ⟨i₀⟩
  let g : EuclideanSpace ℝ (Fin n) → ι :=
    fun a ↦ if h : ∃ i : ι, a ∈ B i then Classical.choose h else Classical.arbitrary ι
  have hg_mem : ∀ a ∈ A, a ∈ B (g a) := fun a ha ↦ by
    have hex : ∃ i : ι, a ∈ B i := let ⟨i, hi, _⟩ := hpart a ha; ⟨i, hi⟩
    simpa [g, hex] using Classical.choose_spec hex
  have hg_eq : ∀ a ∈ A, ∀ i : ι, a ∈ B i ↔ g a = i := fun a ha i ↦
    ⟨fun hai ↦ let ⟨_, _, hu⟩ := hpart a ha; (hu _ (hg_mem a ha)).trans (hu i hai).symm,
      fun hgi ↦ hgi ▸ hg_mem a ha⟩
  have hncard : ∀ i : ι,
      (B i ∩ (A : Set (EuclideanSpace ℝ (Fin n)))).ncard =
        (A.filter fun a ↦ g a = i).card := fun i ↦ by
    have hset : B i ∩ (A : Set (EuclideanSpace ℝ (Fin n))) =
        ((A.filter fun a ↦ g a = i : Finset (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) := by
      ext a; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun ⟨hB, ha⟩ ↦ ⟨ha, (hg_eq a ha i).mp hB⟩,
        fun ⟨ha, hgi⟩ ↦ ⟨(hg_eq a ha i).mpr hgi, ha⟩⟩
    rw [hset, Set.ncard_coe_finset]
  have hsum_card : ∑ i : ι, (B i ∩ (A : Set (EuclideanSpace ℝ (Fin n)))).ncard = A.card := by
    simp_rw [hncard]
    exact (Finset.card_eq_sum_card_fiberwise (f := g) (s := A) (t := Finset.univ)
      fun a _ ↦ Finset.mem_univ (g a)).symm
  refine ⟨?_⟩
  rw [empiricalCellMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, div_eq_mul_inv, ← Finset.sum_mul]
  norm_cast
  rw [hsum_card]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hA_card.ne') (ENNReal.natCast_ne_top _)

/-- Base-2 Shannon entropy of `empiricalCellMeasure A B` matches $-\sum_i p_i \log_2 p_i$ with
$p_i = |B_i \cap A| / |A|$. -/
theorem shannonEntropyBase2_empiricalCellMeasure {n : ℕ} {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (A : Finset (EuclideanSpace ℝ (Fin n))) (B : ι → Set (EuclideanSpace ℝ (Fin n))) :
    shannonEntropyBase2 (empiricalCellMeasure A B) =
      - ∑ i : ι, (((B i ∩ (A : Set (EuclideanSpace ℝ (Fin n)))).ncard : ℝ) / (A.card : ℝ)) *
        Real.logb 2 (((B i ∩ (A : Set (EuclideanSpace ℝ (Fin n)))).ncard : ℝ) / (A.card : ℝ)) := by
  rw [shannonEntropyBase2_eq_sum_logb]
  simp_rw [empiricalCellMeasure_real_singleton]

/-- Information-scaling ratio $S(r) / (-\log_2 r)$ in $\overline{\mathbb{R}}$. -/
noncomputable def infoScaleRatio (S : ℝ → ℝ) (r : ℝ) : EReal :=
  ((S r / (-Real.logb 2 r) : ℝ) : EReal)

/-- Function-level definitional unfolding of `infoScaleRatio`. -/
theorem infoScaleRatio_def (S : ℝ → ℝ) :
    infoScaleRatio S = fun r ↦ ((S r / (-Real.logb 2 r) : ℝ) : EReal) := rfl

/-- Pointwise evaluation of `infoScaleRatio`. -/
@[simp, grind =]
theorem infoScaleRatio_apply (S : ℝ → ℝ) (r : ℝ) :
    infoScaleRatio S r = ((S r / (-Real.logb 2 r) : ℝ) : EReal) := rfl

/-- Equivalence between `S r / (-Real.logb 2 r)` and `(-S r) / Real.logb 2 r`. -/
theorem infoScaleRatio_eq_neg_div (S : ℝ → ℝ) (r : ℝ) :
    infoScaleRatio S r = ((-S r / Real.logb 2 r : ℝ) : EReal) := by
  rw [infoScaleRatio_apply, div_neg, neg_div]

/-- Extended upper information dimension $\overline{\dim}_{\mathrm{I}}(S)$ as the upper limit
of `infoScaleRatio S r` as $r \to 0^+$. -/
noncomputable def eUpperInfoDim (S : ℝ → ℝ) : EReal :=
  Filter.limsup (infoScaleRatio S) (𝓝[>] 0)

/-- Definitional unfolding of `eUpperInfoDim`. -/
theorem eUpperInfoDim_def (S : ℝ → ℝ) :
    eUpperInfoDim S = Filter.limsup (infoScaleRatio S) (𝓝[>] 0) := rfl

/-- Extended lower information dimension $\underline{\dim}_{\mathrm{I}}(S)$ as the lower limit
of `infoScaleRatio S r` as $r \to 0^+$. -/
noncomputable def eLowerInfoDim (S : ℝ → ℝ) : EReal :=
  Filter.liminf (infoScaleRatio S) (𝓝[>] 0)

/-- Definitional unfolding of `eLowerInfoDim`. -/
theorem eLowerInfoDim_def (S : ℝ → ℝ) :
    eLowerInfoDim S = Filter.liminf (infoScaleRatio S) (𝓝[>] 0) := rfl

/-- The extended lower information dimension is at most the extended upper information
dimension. -/
theorem eLowerInfoDim_le_eUpperInfoDim (S : ℝ → ℝ) : eLowerInfoDim S ≤ eUpperInfoDim S :=
  Filter.liminf_le_limsup

/-- Predicate stating that the scale-dependent information function $S$ has information dimension
$d \in \mathbb{R}$, i.e., $-S(r) / \log_2 r \to d$ as $r \to 0^+$. -/
def HasInfoDim (S : ℝ → ℝ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun r ↦ -S r / Real.logb 2 r) (𝓝[>] 0) (𝓝 d)

/-- Definitional unfolding of `HasInfoDim`. -/
theorem hasInfoDim_def (S : ℝ → ℝ) (d : ℝ) :
    HasInfoDim S d = Filter.Tendsto (fun r ↦ -S r / Real.logb 2 r) (𝓝[>] 0) (𝓝 d) := rfl

/-- Logical characterization of `HasInfoDim`. -/
@[simp, grind =]
theorem hasInfoDim_iff {S : ℝ → ℝ} {d : ℝ} :
    HasInfoDim S d ↔ Filter.Tendsto (fun r ↦ -S r / Real.logb 2 r) (𝓝[>] 0) (𝓝 d) := Iff.rfl

/-- Convergence of `HasInfoDim S d` lifts to `infoScaleRatio S` in $\overline{\mathbb{R}}$. -/
theorem HasInfoDim.tendsto_infoScaleRatio {S : ℝ → ℝ} {d : ℝ} (hS : HasInfoDim S d) :
    Filter.Tendsto (infoScaleRatio S) (𝓝[>] 0) (𝓝 (d : EReal)) := by
  have hcongr : infoScaleRatio S = fun r ↦ ((-S r / Real.logb 2 r : ℝ) : EReal) := by
    ext r; exact infoScaleRatio_eq_neg_div S r
  rw [hcongr]
  exact (continuous_coe_real_ereal.tendsto d).comp (hasInfoDim_iff.mp hS)

/-- If `HasInfoDim S d`, then `eUpperInfoDim S = d`. -/
theorem HasInfoDim.eUpperInfoDim_eq {S : ℝ → ℝ} {d : ℝ} (hS : HasInfoDim S d) :
    eUpperInfoDim S = (d : EReal) := hS.tendsto_infoScaleRatio.limsup_eq

/-- If `HasInfoDim S d`, then `eLowerInfoDim S = d`. -/
theorem HasInfoDim.eLowerInfoDim_eq {S : ℝ → ℝ} {d : ℝ} (hS : HasInfoDim S d) :
    eLowerInfoDim S = (d : EReal) := hS.tendsto_infoScaleRatio.liminf_eq

/-- Equivalence between `HasInfoDim S d` and equality of the lower and upper extended information
dimensions at `(d : EReal)`. -/
theorem hasInfoDim_iff_eLowerInfoDim_eq_eUpperInfoDim {S : ℝ → ℝ} {d : ℝ} :
    HasInfoDim S d ↔ eLowerInfoDim S = (d : EReal) ∧ eUpperInfoDim S = (d : EReal) := by
  refine ⟨fun h ↦ ⟨h.eLowerInfoDim_eq, h.eUpperInfoDim_eq⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  exact hasInfoDim_iff.mpr (EReal.tendsto_coe.mp
    ((tendsto_of_liminf_eq_limsup hlo hhi).congr fun r ↦ infoScaleRatio_eq_neg_div S r))

end InfoDimension

/-! ### Comparison Between Information Dimension and Box-Counting Dimension -/

section InfoLeBox

private lemma totallyBounded_of_isBounded_euclidean' {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) : TotallyBounded A := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hA
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).totallyBounded.subset hr

private lemma coveringNumber_ne_top_euclidean' {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber ε.toNNReal A ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
      (Real.toNNReal_pos.mpr hε) (totallyBounded_of_isBounded_euclidean' hA))

private lemma neg_logb_two_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < -Real.logb 2 r :=
  neg_pos.mpr (Real.logb_neg one_lt_two hr0 hr1)

private lemma logb_two_div_neg_logb_two (N : ℕ) {r : ℝ} :
    Real.logb 2 (N : ℝ) / (-Real.logb 2 r) = Real.log (N : ℝ) / (-Real.log r) := by
  rw [Real.logb, Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']

private lemma lowerBoxDim_eq_liminf_coveringNumber' {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) :
    (Metric.lowerBoxDim A : EReal) =
      Filter.liminf
        (Metric.boxDimScaleRatio (fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat))
        (𝓝[>] 0) := by
  have h1 := Metric.lowerBoxDim_eq_liminf_log_div_neg_log hA_bdd zero_lt_one zero_lt_one zero_lt_one
    (N := fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat)
    (fun ρ hρ ↦ by
      rw [one_mul, ENat.natCast_toNat (coveringNumber_ne_top_euclidean' hA_bdd hρ.1)])
    (fun ρ hρ ↦ by
      rw [one_mul, ENat.natCast_toNat (coveringNumber_ne_top_euclidean' hA_bdd hρ.1)]
      exact Metric.coveringNumber_le_packingNumber ρ.toNNReal A)
  rw [h1, EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt _
    continuous_coe_ennreal_ereal.continuousAt]
  refine liminf_congr ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hpos : 0 < Metric.coveringNumber r.toNNReal A := Metric.coveringNumber_pos_iff.mpr hA_ne
  have hN1 : (1 : ℝ) ≤ (Metric.coveringNumber r.toNNReal A).toNat := Nat.one_le_cast.mpr <| by
    simpa using ENat.toNat_le_toNat (Order.one_le_iff_pos.mpr hpos)
      (coveringNumber_ne_top_euclidean' hA_bdd hr.1)
  have hnn : 0 ≤ Real.log ((Metric.coveringNumber r.toNNReal A).toNat : ℝ) / (-Real.log r) :=
    div_nonneg (Real.log_nonneg hN1) (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le))
  simp only [Function.comp_apply, Metric.boxDimScaleRatio_apply, EReal.coe_ennreal_ofReal,
    max_eq_left hnn]

/-- Scalewise comparison between the information ratio and the covering-number box-counting ratio
for $0 < r < 1$ when the partition cardinality is at most the $r$-covering number of $A$. -/
theorem infoScaleRatio_le_boxDimScaleRatio {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {ι : ℝ → Type*} [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)]
    [∀ r, MeasurableSingletonClass (ι r)] (μ : (r : ℝ) → Measure (ι r))
    [∀ r, IsProbabilityMeasure (μ r)] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcard : Fintype.card (ι r) ≤ (Metric.coveringNumber r.toNNReal A).toNat) :
    infoScaleRatio (infoContent μ) r ≤
      Metric.boxDimScaleRatio (fun s ↦ (Metric.coveringNumber s.toNNReal A).toNat) r := by
  have hι_ne : Nonempty (ι r) := nonempty_of_isProbabilityMeasure (μ r)
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι r) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlogb_le :
      infoContent μ r ≤ Real.logb 2 ((Metric.coveringNumber r.toNNReal A).toNat : ℝ) :=
    (infoContent_le_logb_card μ r).trans
      (Real.logb_le_logb_of_le one_lt_two hcard_pos (Nat.cast_le.mpr hcard))
  rw [infoScaleRatio_apply, Metric.boxDimScaleRatio_apply, EReal.coe_le_coe_iff,
    ← logb_two_div_neg_logb_two]
  exact div_le_div_of_nonneg_right hlogb_le (neg_logb_two_pos hr0 hr1).le

/-- Upper information dimension is bounded above by extended upper box-counting dimension for
bounded subsets of $\mathbb{R}^n$ whenever cell counts are eventually bounded by covering numbers
as $r \to 0^+$. -/
theorem eUpperInfoDim_le_eUpperBoxDim {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_bdd : Bornology.IsBounded A) {ι : ℝ → Type*}
    [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)] [∀ r, MeasurableSingletonClass (ι r)]
    (μ : (r : ℝ) → Measure (ι r)) [∀ r, IsProbabilityMeasure (μ r)]
    (hcard : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Fintype.card (ι r) ≤ (Metric.coveringNumber r.toNNReal A).toNat) :
    eUpperInfoDim (infoContent μ) ≤ Metric.eUpperBoxDim A := by
  rw [eUpperInfoDim_def,
    Metric.eUpperBoxDim_eq_limsup_coveringNumber (totallyBounded_of_isBounded_euclidean' hA_bdd)]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hcard] with r hr hcr
  exact infoScaleRatio_le_boxDimScaleRatio μ hr.1 hr.2 hcr

/-- Lower information dimension is bounded above by lower box-counting dimension for nonempty
bounded subsets of $\mathbb{R}^n$ whenever cell counts are eventually bounded by covering numbers
as $r \to 0^+$. -/
theorem eLowerInfoDim_le_lowerBoxDim {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) {ι : ℝ → Type*}
    [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)] [∀ r, MeasurableSingletonClass (ι r)]
    (μ : (r : ℝ) → Measure (ι r)) [∀ r, IsProbabilityMeasure (μ r)]
    (hcard : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Fintype.card (ι r) ≤ (Metric.coveringNumber r.toNNReal A).toNat) :
    eLowerInfoDim (infoContent μ) ≤ (Metric.lowerBoxDim A : EReal) := by
  rw [eLowerInfoDim_def, lowerBoxDim_eq_liminf_coveringNumber' hA_ne hA_bdd]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hcard] with r hr hcr
  exact infoScaleRatio_le_boxDimScaleRatio μ hr.1 hr.2 hcr

/-- If both the information dimension $d_{\mathrm{I}}$ and the box-counting dimension
$d_{\mathrm{B}}$ exist and cell counts are eventually bounded by covering numbers as $r \to 0^+$,
then $d_{\mathrm{I}} \le d_{\mathrm{B}}$. -/
theorem infoDim_le_boxDim {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} {ι : ℝ → Type*}
    [∀ r, Fintype (ι r)] [∀ r, MeasurableSpace (ι r)] [∀ r, MeasurableSingletonClass (ι r)]
    (μ : (r : ℝ) → Measure (ι r)) [∀ r, IsProbabilityMeasure (μ r)]
    (hcard : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Fintype.card (ι r) ≤ (Metric.coveringNumber r.toNNReal A).toNat)
    {dI dB : ℝ} (hI : HasInfoDim (infoContent μ) dI) (hB : HasBoxDim A dB) :
    dI ≤ dB := by
  have hle : (fun r ↦ -infoContent μ r / Real.logb 2 r) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun r ↦ Real.log ((Metric.coveringNumber r.toNNReal A).toNat : ℝ) / (-Real.log r)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hcard] with r hr hcr
    have hpt := infoScaleRatio_le_boxDimScaleRatio μ hr.1 hr.2 hcr
    rw [infoScaleRatio_eq_neg_div, Metric.boxDimScaleRatio_apply, EReal.coe_le_coe_iff] at hpt
    exact hpt
  exact le_of_tendsto_of_tendsto (hasInfoDim_iff.mp hI) (hasBoxDim_iff.mp hB) hle

/-- Counterexample showing that without linking the event count $|\iota(r)|$ to the scale-$r$
covering number $N_r(A)$, a scale-indexed family of discrete probability distributions can satisfy
$\dim_{\mathrm{I}} = 1 > 0 = \dim_{\mathrm{B}}(A)$ on a singleton $A = \{0\} \subset \mathbb{R}$. -/
theorem rel2_unbounded_card_counterexample :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (ι : ℝ → Type)
      (_ : ∀ r, Fintype (ι r)) (_ : ∀ r, MeasurableSpace (ι r))
      (_ : ∀ r, MeasurableSingletonClass (ι r)) (μ : (r : ℝ) → Measure (ι r)),
      A.Nonempty ∧ Bornology.IsBounded A ∧ (∀ r, IsProbabilityMeasure (μ r)) ∧
        HasBoxDim A 0 ∧ Metric.eUpperBoxDim A = 0 ∧ HasInfoDim (infoContent μ) 1 ∧
        eLowerInfoDim (infoContent μ) = 1 ∧
        Metric.eUpperBoxDim A < eLowerInfoDim (infoContent μ) := by
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {(0 : EuclideanSpace ℝ (Fin 1))}
  let ι : ℝ → Type := fun r ↦ Fin (Nat.floor (1 / r) + 1)
  let μ : (r : ℝ) → Measure (ι r) := fun r ↦ uniformMeasure (ι r)
  have hbox0 : HasBoxDim A 0 := by
    rw [hasBoxDim_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with r
    simp [A]
  have hlog_inv : Filter.Tendsto (fun r : ℝ ↦ 1 / (-Real.logb 2 r)) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : (fun r : ℝ ↦ -Real.logb 2 r) = fun r : ℝ ↦ (-Real.log r) / Real.log 2 := by
      ext r; rw [Real.logb, neg_div]
    refine tendsto_const_nhds.div_atTop ?_
    rw [hdiv]
    exact (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const
      (Real.log_pos one_lt_two)
  have hinfo1 : HasInfoDim (infoContent μ) 1 := by
    rw [hasInfoDim_iff]
    have hlo : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ -infoContent μ r / Real.logb 2 r := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hnlog : 0 < -Real.logb 2 r := neg_logb_two_pos hr.1 hr.2
      rw [neg_div, ← div_neg]
      change 1 ≤ infoContent μ r / (-Real.logb 2 r)
      rw [infoContent_apply, show μ r = uniformMeasure (ι r) from rfl,
        shannonEntropyBase2_uniform, Fintype.card_fin, one_le_div hnlog, ← Real.logb_inv]
      refine Real.logb_le_logb_of_le one_lt_two (inv_pos.mpr hr.1) ?_
      have hlt : 1 / r < ((Nat.floor (1 / r) + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (1 / r)
      simpa [one_div] using hlt.le
    have hhi : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        -infoContent μ r / Real.logb 2 r ≤ 1 + 1 / (-Real.logb 2 r) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hnlog : 0 < -Real.logb 2 r := neg_logb_two_pos hr.1 hr.2
      rw [neg_div, ← div_neg]
      change infoContent μ r / (-Real.logb 2 r) ≤ 1 + 1 / (-Real.logb 2 r)
      rw [infoContent_apply, show μ r = uniformMeasure (ι r) from rfl,
        shannonEntropyBase2_uniform, Fintype.card_fin]
      have hfloor_le : ((Nat.floor (1 / r) + 1 : ℕ) : ℝ) ≤ 2 * (1 / r) := by
        push_cast
        have h1_le : 1 ≤ 1 / r := (one_le_div hr.1).mpr hr.2.le
        linarith [Nat.floor_le (one_div_pos.mpr hr.1).le]
      have hlogb_le : Real.logb 2 ((Nat.floor (1 / r) + 1 : ℕ) : ℝ) ≤ 1 + (-Real.logb 2 r) := by
        calc
          Real.logb 2 ((Nat.floor (1 / r) + 1 : ℕ) : ℝ)
            ≤ Real.logb 2 (2 * (1 / r)) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) hfloor_le
          _ = Real.logb 2 2 + Real.logb 2 (1 / r) :=
              Real.logb_mul two_ne_zero (one_div_pos.mpr hr.1).ne'
          _ = 1 + (-Real.logb 2 r) := by
              rw [Real.logb_self_eq_one one_lt_two, one_div, Real.logb_inv]
      calc
        Real.logb 2 ((Nat.floor (1 / r) + 1 : ℕ) : ℝ) / (-Real.logb 2 r)
          ≤ (1 + (-Real.logb 2 r)) / (-Real.logb 2 r) :=
            div_le_div_of_nonneg_right hlogb_le hnlog.le
        _ = 1 + 1 / (-Real.logb 2 r) := by rw [add_div, div_self hnlog.ne', add_comm]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hlog_inv) hlo hhi
  have helo1 : eLowerInfoDim (infoContent μ) = 1 := by simpa using hinfo1.eLowerInfoDim_eq
  refine ⟨A, ι, inferInstance, inferInstance, inferInstance, μ,
    Set.singleton_nonempty 0, Bornology.isBounded_singleton, fun _ ↦ inferInstance,
    hbox0, Metric.eUpperBoxDim_singleton 0, hinfo1, helo1, ?_⟩
  rw [Metric.eUpperBoxDim_singleton 0, helo1]
  exact zero_lt_one

end InfoLeBox

/-! ### Hausdorff Dimension Lower Bound Under Uniform Entropy -/

section HausdorffLeInfo

private lemma eLowerInfoDim_eq_lowerBoxDim_of_logb_covering {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A)
    {S : ℝ → ℝ}
    (hS : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      S r = Real.logb 2 ((Metric.coveringNumber r.toNNReal A).toNat : ℝ)) :
    eLowerInfoDim S = (Metric.lowerBoxDim A : EReal) := by
  rw [eLowerInfoDim_def, lowerBoxDim_eq_liminf_coveringNumber' hA_ne hA_bdd]
  refine liminf_congr ?_
  filter_upwards [hS] with r hr
  rw [infoScaleRatio_apply, hr, logb_two_div_neg_logb_two, Metric.boxDimScaleRatio_apply]

/-- Under the uniform-entropy optimal-cover condition
$S(r) = \log_2 N_r(A)$ eventually as $r \to 0^+$, Hausdorff dimension is bounded above by the
extended lower information dimension:
$\dim_{\mathrm{H}}(A) \le \underline{\dim}_{\mathrm{I}}(S)$. -/
theorem dimH_le_eLowerInfoDim {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) {S : ℝ → ℝ}
    (hS : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      S r = Real.logb 2 ((Metric.coveringNumber r.toNNReal A).toNat : ℝ)) :
    (dimH A : EReal) ≤ eLowerInfoDim S := by
  rw [eLowerInfoDim_eq_lowerBoxDim_of_logb_covering hA_ne hA_bdd hS]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (dimH_le_lowerBoxDim_euclidean A)

/-- Under $S(r) = \log_2 N_r(A)$ eventually as $r \to 0^+$, Hausdorff dimension is bounded above by
the extended upper information dimension:
$\dim_{\mathrm{H}}(A) \le \overline{\dim}_{\mathrm{I}}(S)$. -/
theorem dimH_le_eUpperInfoDim {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) {S : ℝ → ℝ}
    (hS : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      S r = Real.logb 2 ((Metric.coveringNumber r.toNNReal A).toNat : ℝ)) :
    (dimH A : EReal) ≤ eUpperInfoDim S :=
  (dimH_le_eLowerInfoDim hA_ne hA_bdd hS).trans (eLowerInfoDim_le_eUpperInfoDim S)

/-- Under $S(r) = \log_2 N_r(A)$ eventually as $r \to 0^+$, if `HasInfoDim S dI`, then
$\dim_{\mathrm{H}}(A) \le d_{\mathrm{I}}$. -/
theorem dimH_le_of_hasInfoDim {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) {S : ℝ → ℝ}
    (hS : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      S r = Real.logb 2 ((Metric.coveringNumber r.toNNReal A).toNat : ℝ))
    {dI : ℝ} (hdI : HasInfoDim S dI) :
    dimH A ≤ ENNReal.ofReal dI := by
  have hle : (dimH A : EReal) ≤ (dI : EReal) :=
    (dimH_le_eLowerInfoDim hA_ne hA_bdd hS).trans_eq hdI.eLowerInfoDim_eq
  have hdI_nonneg : 0 ≤ dI := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hle)
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hdI_nonneg]
  exact hle

private noncomputable def minimalCoverIndex {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact if 0 < r then (Metric.finite_minimalCover (ε := r.toNNReal) (A := A)).toFinset else {0}

private lemma nonempty_minimalCoverIndex {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) (r : ℝ) :
    Nonempty ↥(minimalCoverIndex A r) := by
  classical
  have hne : (minimalCoverIndex A r).Nonempty := by
    dsimp [minimalCoverIndex]
    split_ifs with hr
    · rw [Set.Finite.toFinset_nonempty, ← Set.encard_pos,
        Metric.encard_minimalCover (coveringNumber_ne_top_euclidean' hA_bdd hr)]
      exact Metric.coveringNumber_pos_iff.mpr hA_ne
    · exact Finset.singleton_nonempty 0
  exact ⟨⟨hne.choose, hne.choose_spec⟩⟩

private lemma card_minimalCoverIndex {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_bdd : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r) :
    Fintype.card ↥(minimalCoverIndex A r) = (Metric.coveringNumber r.toNNReal A).toNat := by
  classical
  rw [Fintype.card_coe]
  dsimp [minimalCoverIndex]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
  have hfin := Metric.finite_minimalCover (ε := r.toNNReal) (A := A)
  have henc : (hfin.toFinset.card : ℕ∞) = (Metric.minimalCover r.toNNReal A).encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
  rw [Metric.encard_minimalCover (coveringNumber_ne_top_euclidean' hA_bdd hr)] at henc
  simpa only [ENat.toNat_natCast] using congrArg ENat.toNat henc

/-- Minimal $r$-cover uniform saturation: on any nonempty bounded set $A \subset \mathbb{R}^n$,
taking `uniformMeasure` over the cells of a minimal $r$-cover yields $S(r) = \log_2 N_r(A)$ for
every $r > 0$, and hence $\dim_{\mathrm{H}}(A) \le \underline{\dim}_{\mathrm{I}}(S)$. -/
theorem exists_uniform_minimalCover_dimH_le_eLowerInfoDim {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) :
    ∃ (ι : ℝ → Type) (_ : ∀ r, Fintype (ι r)) (_ : ∀ r, MeasurableSpace (ι r))
      (_ : ∀ r, MeasurableSingletonClass (ι r)) (μ : (r : ℝ) → Measure (ι r)),
      (∀ r, IsProbabilityMeasure (μ r)) ∧
      (∀ r > 0, Fintype.card (ι r) = (Metric.coveringNumber r.toNNReal A).toNat) ∧
      (∀ r > 0,
        infoContent μ r = Real.logb 2 ((Metric.coveringNumber r.toNNReal A).toNat : ℝ)) ∧
      (dimH A : EReal) ≤ eLowerInfoDim (infoContent μ) := by
  let ι : ℝ → Type := fun r ↦ ↥(minimalCoverIndex A r)
  have hne : ∀ r, Nonempty (ι r) := nonempty_minimalCoverIndex hA_ne hA_bdd
  let μ : (r : ℝ) → Measure (ι r) := fun r ↦ uniformMeasure (ι r)
  have hinfo : ∀ r > 0,
      infoContent μ r = Real.logb 2 ((Metric.coveringNumber r.toNNReal A).toNat : ℝ) :=
    fun r hr ↦ by
      rw [infoContent_apply]; dsimp only [μ]
      rw [shannonEntropyBase2_uniform, card_minimalCoverIndex hA_bdd hr]
  refine ⟨ι, inferInstance, inferInstance, inferInstance, μ,
    fun _ ↦ instIsProbabilityMeasureUniformMeasure _, fun _ ↦ card_minimalCoverIndex hA_bdd,
    hinfo, dimH_le_eLowerInfoDim hA_ne hA_bdd (Eventually.mono self_mem_nhdsWithin hinfo)⟩

/-- Counterexample showing that without the uniform-entropy hypothesis $S(r) = \log_2 n(r)$,
$\dim_{\mathrm{H}}(A) \le \dim_{\mathrm{I}}(A)$ can fail even when the cover cardinality equals the
exact covering number at every scale: on $A = [0, 1] \subset \mathbb{R}$, placing a Dirac point
mass on a single cell of each minimal $r$-cover gives $\dim_{\mathrm{I}} = 0 < 1 =
\dim_{\mathrm{H}}(A)$. -/
theorem rel3_nonuniform_counterexample :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (ι : ℝ → Type)
      (_ : ∀ r, Fintype (ι r)) (_ : ∀ r, MeasurableSpace (ι r))
      (_ : ∀ r, MeasurableSingletonClass (ι r)) (μ : (r : ℝ) → Measure (ι r)),
      A.Nonempty ∧ Bornology.IsBounded A ∧ (∀ r, IsProbabilityMeasure (μ r)) ∧
        (∀ r > 0, Fintype.card (ι r) = (Metric.coveringNumber r.toNNReal A).toNat) ∧
        HasInfoDim (infoContent μ) 0 ∧ eUpperInfoDim (infoContent μ) = 0 ∧
        dimH A = 1 ∧ eUpperInfoDim (infoContent μ) < (dimH A : EReal) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let A : Set (EuclideanSpace ℝ (Fin 1)) := segment ℝ (0 : EuclideanSpace ℝ (Fin 1)) e₀
  have he₀_ne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ e₀ := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [e₀] at h0
  have hA_ne : A.Nonempty := ⟨0, left_mem_segment ℝ 0 e₀⟩
  have hA_bdd : Bornology.IsBounded A :=
    Metric.isBounded_closedBall.subset (segment_subset_closedBall_left 0 e₀)
  have hdimH : dimH A = 1 := Real.dimH_segment he₀_ne
  let ι : ℝ → Type := fun r ↦ ↥(minimalCoverIndex A r)
  have hne : ∀ r, Nonempty (ι r) := nonempty_minimalCoverIndex hA_ne hA_bdd
  let μ : (r : ℝ) → Measure (ι r) := fun r ↦ Measure.dirac (hne r).some
  have hinfo0 : HasInfoDim (infoContent μ) 0 := by
    rw [hasInfoDim_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with r
    have hz : infoContent μ r = 0 := shannonEntropyBase2_dirac (hne r).some
    simp only [hz, neg_zero, zero_div]
  have hehi0 : eUpperInfoDim (infoContent μ) = 0 := by simpa using hinfo0.eUpperInfoDim_eq
  refine ⟨A, ι, inferInstance, inferInstance, inferInstance, μ, hA_ne, hA_bdd,
    fun _ ↦ Measure.dirac.isProbabilityMeasure, fun _ ↦ card_minimalCoverIndex hA_bdd,
    hinfo0, hehi0, hdimH, ?_⟩
  rw [hehi0, hdimH]; exact zero_lt_one

end HausdorffLeInfo

end Papers.arxiv_2410_07218

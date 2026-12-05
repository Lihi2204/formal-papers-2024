module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Sosa-Cabrera, "Representatividad
   Muestral en la Incertidumbre Sim\'etrica Multivariada para la Selecci\'on de Atributos",
   arXiv:2403.18685 (v1), https://arxiv.org/abs/2403.18685v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2403_18685.InformationMeasures
public import Papers.arxiv_2403_18685.SampleRepresentativeness
public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Capacity
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Attribute Evaluation Bias, Synthetic Experiments, and Sample-Size Association
Chapters 2--5 (`arXiv:2403.18685v1`): cardinalities, empirical $MSU$ bias, eight-instance
datasets, Kononenko's method, noisy $n$-bit XOR, and sample size vs $\chi^2$.
## Source correspondence (`arXiv:2403.18685`, `arXiv:2403.18685v1`)
- `Capitulo02.tex:285--332` (`card_uni`, `card_multi`, `def_sesgo`): `univariateCardinality*`,
  `multivariateCardinality*` (`*_fin2_fin4_eq_fin4_bool`), `attrEvalBias*`.
- `Capitulo03.tex:25,29--49,108--253` (`tabla:MSU`, `tab:a`--`tab:c`), `Capitulo04.tex:65--160`:
  `kononenko*` (general `V ≥ 2`), `entropyBits_kononenkoAttrPMF_eq`,
  `infoGainBits_kononenkoAttrPMF_eq`, `infoGainBits_kononenkoHalfPMF_pos`, `table31*`,
  `symUncertainty_kononenko*`, `xorAll*`, `noisyXor*`, `empiricalMSU*`,
  `multivariateSymUncertainty_uniformBool_pi_eq_zero`, `attrEvalBias_empiricalMSU_*`
  (reusing `InformationTheory.binEntropyBase2` from
  `PaperLib.InformationTheory.DeletionChannel.Capacity`).
- `Capitulo03.tex:264--268,348`, `Capitulo04.tex:22--25`, `Capitulo05.tex:16--19`:
  `proposedSampleSize*`, `pearsonChiSquared_uniform_ge_nat_of_isExtremeSample`, `chi2_*`
  (including `chi2_benchmarks_mem_chiSquaredRejectSet` via `chiSquaredCriticalValue`).
## Formalization Notes: None.
-/
public section
noncomputable section
namespace Papers.arxiv_2403_18685
open Filter MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open PaperLib.InformationTheory (binEntropyBase2 binEntropyBase2_def)
open scoped BigOperators ENNReal NNReal Topology
-- ## Cardinalities
/-- Univariate cardinality of a finite attribute or class alphabet `α`. -/
def univariateCardinality (α : Type*) [Fintype α] : ℕ := Fintype.card α
/-- Definitional unfolding of `univariateCardinality`. -/
lemma univariateCardinality_def (α : Type*) [Fintype α] :
    univariateCardinality α = Fintype.card α := by rfl
/-- Univariate cardinality of a nonempty finite alphabet is strictly positive. -/
theorem univariateCardinality_pos (α : Type*) [Fintype α] [Nonempty α] :
    0 < univariateCardinality α := Fintype.card_pos
/-- Multivariate cardinality `|γ| * ∏ i, |α i|` of an attribute family `α` and class `γ`. -/
def multivariateCardinality {ι : Type*} [Fintype ι] (α : ι → Type*) [∀ i, Fintype (α i)]
    (γ : Type*) [Fintype γ] : ℕ := Fintype.card γ * ∏ i : ι, Fintype.card (α i)
/-- Definitional unfolding of `multivariateCardinality`. -/
lemma multivariateCardinality_def {ι : Type*} [Fintype ι] (α : ι → Type*) [∀ i, Fintype (α i)]
    (γ : Type*) [Fintype γ] :
    multivariateCardinality α γ = Fintype.card γ * ∏ i : ι, Fintype.card (α i) := by rfl
/-- Multivariate cardinality of nonempty alphabets is strictly positive. -/
theorem multivariateCardinality_pos {ι : Type*} [Fintype ι] (α : ι → Type*)
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] (γ : Type*) [Fintype γ] [Nonempty γ] :
    0 < multivariateCardinality α γ :=
  mul_pos Fintype.card_pos (Finset.prod_pos fun _ _ ↦ Fintype.card_pos)
/-- Multivariate cardinality equals the cardinality of the joint space `γ × (∀ i, α i)`. -/
theorem multivariateCardinality_eq_card_prod {ι : Type*} [DecidableEq ι] [Fintype ι]
    (α : ι → Type*) [∀ i, Fintype (α i)] (γ : Type*) [Fintype γ] :
    multivariateCardinality α γ = Fintype.card (γ × ∀ i : ι, α i) := by
  rw [multivariateCardinality_def, Fintype.card_prod, Fintype.card_pi]
/-- Equal class and attribute-product cardinalities yield equal multivariate cardinalities. -/
theorem multivariateCardinality_eq_of_prod_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (α₁ : ι₁ → Type*) [∀ i, Fintype (α₁ i)] (α₂ : ι₂ → Type*) [∀ j, Fintype (α₂ j)]
    (γ₁ γ₂ : Type*) [Fintype γ₁] [Fintype γ₂]
    (hγ : univariateCardinality γ₁ = univariateCardinality γ₂)
    (hα : ∏ i : ι₁, univariateCardinality (α₁ i) = ∏ j : ι₂, univariateCardinality (α₂ j)) :
    multivariateCardinality α₁ γ₁ = multivariateCardinality α₂ γ₂ := by
  simp only [multivariateCardinality_def, univariateCardinality_def] at hγ hα ⊢; rw [hγ, hα]
/-- Two four-valued and four binary attributes (binary class) both have cardinality `32`. -/
theorem multivariateCardinality_fin2_fin4_eq_fin4_bool : multivariateCardinality (fun _ : Fin 2 ↦
    Fin 4) Bool = multivariateCardinality (fun _ : Fin 4 ↦ Bool) Bool ∧
    multivariateCardinality (fun _ : Fin 2 ↦ Fin 4) Bool = 32 := by
  simp [multivariateCardinality_def]
-- ## EvaluationBias
private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
private lemma logb_two_inv_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k)⁻¹ = -(k : ℝ) := by
  rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; simp
private lemma entropyBits_congr_map {Ω₁ Ω₂ β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype β] [MeasurableSpace β] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {f₁ : Ω₁ → β}
    {f₂ : Ω₂ → β} (h : P₁.map f₁ = P₂.map f₂) : entropyBits f₁ P₁ = entropyBits f₂ P₂ := by
  simp only [entropyBits_def, shannonEntropyRVReal_def, h]
private lemma entropyBits_uniformBool_id :
    entropyBits (id : Bool → Bool) uniformBoolMeasure = 1 := by
  rw [entropyBits_eq_neg_sum, Measure.map_id, Fintype.sum_bool]
  simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Real.logb_inv, Real.logb_self_eq_one one_lt_two]; norm_num
private lemma entropyBits_uniformBool_pi_eval {k : ℕ} (i : Fin k) :
    entropyBits (Function.eval i) (Measure.pi fun _ : Fin k ↦ uniformBoolMeasure) = 1 :=
  (entropyBits_congr_map ((measurePreserving_eval (fun _ : Fin k ↦ uniformBoolMeasure)
    i).map_eq.trans Measure.map_id.symm)).trans entropyBits_uniformBool_id
/-- Attribute evaluation bias `E[M] - θ` of a sample statistic `M` estimating `θ` under `μ`. -/
def attrEvalBias {Ω : Type*} [MeasurableSpace Ω] (M : Ω → ℝ) (θ : ℝ) (μ : Measure Ω) : ℝ :=
  ProbabilityTheory.estimatorBias M θ μ
/-- Definitional unfolding of `attrEvalBias`. -/
lemma attrEvalBias_def {Ω : Type*} [MeasurableSpace Ω] (M : Ω → ℝ) (θ : ℝ) (μ : Measure Ω) :
    attrEvalBias M θ μ = ProbabilityTheory.estimatorBias M θ μ := by rfl
/-- Evaluation formula `attrEvalBias M θ μ = (∫ ω, M ω ∂μ) - θ`. -/
@[simp] theorem attrEvalBias_apply {Ω : Type*} [MeasurableSpace Ω] (M : Ω → ℝ) (θ : ℝ)
    (μ : Measure Ω) : attrEvalBias M θ μ = (∫ ω, M ω ∂μ) - θ := by rfl
/-- Attribute evaluation bias vanishes iff the expected statistic equals `θ`. -/
theorem attrEvalBias_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] (M : Ω → ℝ) (θ : ℝ)
    (μ : Measure Ω) : attrEvalBias M θ μ = 0 ↔ ∫ ω, M ω ∂μ = θ := by
  rw [attrEvalBias_apply, sub_eq_zero]
/-- Empirical $MSU$ of a sample `s : Fin m → ∀ i, α i` via `empiricalMeasureOfFintype`. -/
def empiricalMSU {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] {m : ℕ} [NeZero m] (s : Fin m → ∀ i : ι, α i) : ℝ :=
  multivariateSymUncertainty (fun i x ↦ x i) (empiricalMeasureOfFintype s : Measure (∀ i, α i))
/-- Definitional unfolding of `empiricalMSU`. -/
lemma empiricalMSU_def {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] {m : ℕ} [NeZero m] (s : Fin m → ∀ i : ι, α i) :
    empiricalMSU s = multivariateSymUncertainty (fun i x ↦ x i)
      (empiricalMeasureOfFintype s : Measure (∀ i, α i)) := by rfl
/-- Empirical $MSU$ is nonnegative whenever at least two coordinates are evaluated. -/
theorem empiricalMSU_nonneg {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (hcard : 2 ≤ Fintype.card ι) {m : ℕ} [NeZero m] (s : Fin m → ∀ i : ι, α i) :
    0 ≤ empiricalMSU s :=
  multivariateSymUncertainty_nonneg hcard fun i ↦ (measurable_pi_apply i).aemeasurable
/-- On `n ≥ 2` independent uniform binary variables, the true population $MSU$ is `0`. -/
theorem multivariateSymUncertainty_uniformBool_pi_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    multivariateSymUncertainty (fun i (x : Fin n → Bool) ↦ x i)
      (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) = 0 :=
  (multivariateSymUncertainty_eq_zero_iff_iIndepFun (by simpa using hn)
    (fun i ↦ (measurable_pi_apply i).aemeasurable) (by
      simp only [entropyBits_uniformBool_pi_eval, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast (by omega : 0 < n))).2
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
/-- For `n ≥ 2, m ≥ 2`, placing `false` at `0` and `true` at `j ≠ 0` gives empirical $MSU = 1$. -/
theorem empiricalMSU_witness_eq_one {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) [NeZero m] :
    empiricalMSU (fun j : Fin m ↦ fun _ : Fin n ↦ decide (j ≠ 0)) = 1 := by
  let q : Fin m → Bool := fun j ↦ decide (j ≠ 0); let diag : Bool → Fin n → Bool := fun b _ ↦ b
  let Q := (empiricalMeasureOfFintype q : Measure Bool)
  let P := (empiricalMeasureOfFintype (fun j ↦ diag (q j)) : Measure (Fin n → Bool))
  have hP : P = Q.map diag := by
    rw [← ProbabilityMeasure.toMeasure_map, map_empiricalMeasureOfFintype .of_discrete]; rfl
  have h_id : entropyBits id P = entropyBits id Q := by
    simp only [entropyBits_def, shannonEntropyRVReal_def, Measure.map_id, hP]
    rw [← Q.toPMF_toMeasure, PMF.toMeasure_map diag Q.toPMF .of_discrete,
      shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_map_of_injective (f := diag) _ fun _ _ h ↦ congrFun h ⟨0, by omega⟩]
  have h_eval (i : Fin n) : entropyBits (fun x ↦ x i) P = entropyBits id P := h_id.symm ▸
    entropyBits_congr_map (by rw [hP, Measure.map_map (measurable_pi_apply i) .of_discrete]; rfl)
  have hQ_pos : 0 < entropyBits id Q := by
    rw [entropyBits_def, shannonEntropyRVReal_def, Measure.map_id]
    refine div_pos (lt_of_le_of_ne (shannonEntropyReal_nonneg Q) fun h0 ↦ ?_) log_two_pos
    obtain ⟨a, ha⟩ := (shannonEntropyReal_eq_zero_iff Q).1 h0.symm
    obtain ⟨j, hj⟩ : ∃ j : Fin m, q j ≠ a := a.casesOn ⟨⟨1, hm⟩, by simp [q]⟩ ⟨0, by simp [q]⟩
    have hz : Q {q j} = 0 := by simp [ha, hj.symm]
    rw [empiricalMeasureOfFintype_apply (.singleton _), Fintype.card_fin] at hz
    simpa using Finset.sum_eq_zero_iff.1 ((mul_eq_zero.1 hz).resolve_left (by simp)) j (by simp)
  exact (multivariateSymUncertainty_eq_one_iff (P := P) (by simpa using hn)
    (fun i ↦ (measurable_pi_apply i).aemeasurable) (by
      simp only [h_eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_pos (Nat.cast_pos.2 (by omega)) (h_id ▸ hQ_pos))).2 h_eval
/-- For `n ≥ 2` fair coins and `m ≥ 2`, `attrEvalBias` of empirical $MSU$ vs `0` is positive. -/
theorem attrEvalBias_empiricalMSU_uniformBool_pos {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) [NeZero m] :
    let P₀ : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
    0 < attrEvalBias (empiricalMSU (ι := Fin n) (α := fun _ ↦ Bool) (m := m)) 0
      (Measure.pi fun _ : Fin m ↦ P₀) := by
  intro P₀; rw [attrEvalBias_apply, sub_zero, integral_fintype Integrable.of_finite]
  refine Finset.sum_pos' (fun s _ ↦ mul_nonneg measureReal_nonneg
    (empiricalMSU_nonneg (by simpa using hn) s)) ⟨fun j _ ↦ decide (j ≠ 0), Finset.mem_univ _, ?_⟩
  rw [smul_eq_mul, empiricalMSU_witness_eq_one hn hm, mul_one]
  exact ENNReal.toReal_pos (by simp [P₀, Measure.pi_singleton, uniformBoolMeasure_singleton])
    (measure_ne_top _ _)
-- ## Table31
/-- First eight-instance dataset with three balanced binary variables and zero $MSU$. -/
def table31a : Fin 8 → Fin 3 → Bool := ![ ![true, false, false], ![true, false, true],
  ![true, true, false], ![true, true, true], ![false, false, false], ![false, false, true],
  ![false, true, false], ![false, true, true] ]
/-- Definitional unfolding of `table31a`. -/
lemma table31a_def : table31a = ![ ![true, false, false], ![true, false, true],
  ![true, true, false], ![true, true, true], ![false, false, false], ![false, false, true],
  ![false, true, false], ![false, true, true] ] := by rfl
/-- Second eight-instance dataset flipping row `0`, column `0` from `true` to `false`. -/
def table31b : Fin 8 → Fin 3 → Bool := ![ ![false, false, false], ![true, false, true],
  ![true, true, false], ![true, true, true], ![false, false, false], ![false, false, true],
  ![false, true, false], ![false, true, true] ]
/-- Definitional unfolding of `table31b`. -/
lemma table31b_def : table31b = ![ ![false, false, false], ![true, false, true],
  ![true, true, false], ![true, true, true], ![false, false, false], ![false, false, true],
  ![false, true, false], ![false, true, true] ] := by rfl
/-- Dependent coordinate alphabet for the third eight-instance dataset. -/
abbrev table31cCoord : Fin 3 → Type | ⟨0, _⟩ => Fin 3 | ⟨1, _⟩ => Bool | ⟨2, _⟩ => Bool
/-- Finite type instance for each coordinate of `table31cCoord`. -/
local instance instFintypeTable31cCoord (i : Fin 3) : Fintype (table31cCoord i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance | ⟨2, _⟩ => inferInstance
/-- Measurable space instance for each coordinate of `table31cCoord`. -/
local instance instMeasurableSpaceTable31cCoord (i : Fin 3) : MeasurableSpace (table31cCoord i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance | ⟨2, _⟩ => inferInstance
/-- Measurable singleton instance for each coordinate of `table31cCoord`. -/
local instance instMeasurableSingletonClassTable31cCoord (i : Fin 3) :
    MeasurableSingletonClass (table31cCoord i) := by fin_cases i <;> infer_instance
/-- Third eight-instance dataset introducing a third category `2 : Fin 3` in row `0`, col `0`. -/
def table31c (k : Fin 8) : ∀ i : Fin 3, table31cCoord i
  | ⟨0, _⟩ => (![(2 : Fin 3), 1, 1, 1, 0, 0, 0, 0]) k
  | ⟨1, _⟩ => (![false, false, true, true, false, false, true, true]) k
  | ⟨2, _⟩ => (![false, true, false, true, false, true, false, true]) k
/-- Column-`0` evaluation formula for `table31c`. -/
lemma table31c_zero (k : Fin 8) : table31c k 0 = (![(2 : Fin 3), 1, 1, 1, 0, 0, 0, 0]) k := by rfl
/-- Column-`1` evaluation formula for `table31c`. -/
lemma table31c_one (k : Fin 8) :
    table31c k 1 = (![false, false, true, true, false, false, true, true]) k := by rfl
/-- Column-`2` evaluation formula for `table31c`. -/
lemma table31c_two (k : Fin 8) :
    table31c k 2 = (![false, true, false, true, false, true, false, true]) k := by rfl
private lemma entropyBits_empirical_map {β γ : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [DecidableEq γ] {m : ℕ} [NeZero m] (s : Fin m → β) (f : β → γ) :
    entropyBits f (empiricalMeasureOfFintype s : Measure β) = -∑ x : γ,
      (((Finset.univ.filter fun j : Fin m ↦ f (s j) = x).card : ℝ) / m) * Real.logb 2
        (((Finset.univ.filter fun j : Fin m ↦ f (s j) = x).card : ℝ) / m) := by
  rw [entropyBits_eq_neg_sum, show (empiricalMeasureOfFintype s : Measure β).map f =
    (empiricalMeasureOfFintype (fun j ↦ f (s j)) : Measure γ) by
      rw [← ProbabilityMeasure.toMeasure_map, map_empiricalMeasureOfFintype .of_discrete]; rfl]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Measure.real, empiricalMeasureOfFintype_apply (.singleton x), Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, show ∑ j : Fin m, ({x} : Set
      γ).indicator (1 : γ → ℝ≥0∞) (f (s j)) = ((Finset.univ.filter fun j : Fin m ↦ f (s j) =
      x).card : ℝ≥0∞) by simp [Set.indicator_apply, Finset.sum_boole],
    ENNReal.toReal_natCast, inv_mul_eq_div]
private lemma entropyBits_empirical_fin8_inj {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {s : Fin 8 → β} (hs : Function.Injective s) :
    entropyBits id (empiricalMeasureOfFintype s : Measure β) = 3 := by
  classical
  rw [entropyBits_empirical_map, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image s))
    (fun x _ hx ↦ by simp [Finset.filter_eq_empty_iff.2 fun j _ hj ↦ hx (Finset.mem_image.2
      ⟨j, Finset.mem_univ _, hj⟩)]), Finset.sum_image fun _ _ _ _ h ↦ hs h]
  simp only [id_eq, show ∀ j : Fin 8, (Finset.univ.filter fun k ↦ s k = s j).card = 1 from
    fun j ↦ by simp [Finset.filter_eq', hs.eq_iff], Nat.cast_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    show (1 : ℝ) / 8 = ((2 : ℝ) ^ 3)⁻¹ by norm_num, logb_two_inv_pow]; norm_num
private lemma logb_two_div_eight {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (x / 8) = Real.log x / Real.log 2 - 3 := by
  rw [Real.logb, Real.log_div hx.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    Real.log_pow, Nat.cast_ofNat]; field_simp [log_two_pos.ne']
private lemma entropyBits_empirical_bool_balanced {β : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (s : Fin 8 → β) (f : β → Bool)
    (hf : (Finset.univ.filter fun j : Fin 8 ↦ f (s j) = false).card = 4)
    (ht : (Finset.univ.filter fun j : Fin 8 ↦ f (s j) = true).card = 4) :
    entropyBits f (empiricalMeasureOfFintype s : Measure β) = 1 := by
  rw [entropyBits_empirical_map, Fintype.sum_bool, hf, ht]; push_cast
  rw [show (4 : ℝ) / 8 = ((2 : ℝ) ^ 1)⁻¹ by norm_num, logb_two_inv_pow]; norm_num
private lemma empiricalMSU_fin3_of_eval {α : Fin 3 → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] (s : Fin 8 → ∀ i : Fin 3, α i) {h0 hj : ℝ}
    (hm0 : entropyBits (Function.eval 0) (empiricalMeasureOfFintype s : Measure (∀ i, α i)) = h0)
    (hm1 : entropyBits (Function.eval 1) (empiricalMeasureOfFintype s : Measure (∀ i, α i)) = 1)
    (hm2 : entropyBits (Function.eval 2) (empiricalMeasureOfFintype s : Measure (∀ i, α i)) = 1)
    (hjoint : entropyBits id (empiricalMeasureOfFintype s : Measure (∀ i, α i)) = hj) :
    empiricalMSU s = (3 : ℝ) / 2 * ((h0 + 2 - hj) / (h0 + 2)) := by
  rw [empiricalMSU_def, multivariateSymUncertainty_def, totalCorrelationBits_def,
    Fintype.card_fin]
  change (3 : ℝ) / (3 - 1) * ((∑ i : Fin 3, entropyBits (Function.eval i) _ - entropyBits id _) /
    ∑ i : Fin 3, entropyBits (Function.eval i) _) = _
  rw [Fin.sum_univ_three, hm0, hm1, hm2, hjoint]; norm_num; ring
/-- The completely balanced dataset `table31a` has empirical $MSU$ equal to `0`. -/
theorem empiricalMSU_table31a_eq_zero : empiricalMSU table31a = 0 := by
  rw [empiricalMSU_fin3_of_eval table31a
    (entropyBits_empirical_bool_balanced table31a (Function.eval 0) (by decide) (by decide))
    (entropyBits_empirical_bool_balanced table31a (Function.eval 1) (by decide) (by decide))
    (entropyBits_empirical_bool_balanced table31a (Function.eval 2) (by decide) (by decide))
    (entropyBits_empirical_fin8_inj (by decide : Function.Injective table31a))]; norm_num
/-- Duplicate-row `table31b` has empirical $MSU \in (0.103, 0.105)$ ($\approx 0.103793$). -/
theorem empiricalMSU_table31b_mem_Ioo :
    empiricalMSU table31b ∈ Set.Ioo ((103 : ℝ) / 1000) (105 / 1000) := by
  let P := (empiricalMeasureOfFintype table31b : Measure (Fin 3 → Bool))
  have hm0 : entropyBits (Function.eval 0) P =
      3 - (5 * Real.log 5 + 3 * Real.log 3) / (8 * Real.log 2) := by
    rw [entropyBits_empirical_map, Fintype.sum_bool,
      (by decide : (Finset.univ.filter fun j : Fin 8 ↦ table31b j 0 = false).card = 5),
      (by decide : (Finset.univ.filter fun j : Fin 8 ↦ table31b j 0 = true).card = 3)]
    push_cast; rw [logb_two_div_eight (by norm_num), logb_two_div_eight (by norm_num)]
    field_simp [log_two_pos.ne']; ring
  have hjoint : entropyBits id P = 11 / 4 := by
    let e : (Fin 3 → Bool) ≃ᵐ Bool × Bool × Bool := ⟨⟨fun f ↦ (f 0, f 1, f 2), fun ⟨a, b, c⟩ ↦
      ![a, b, c], fun f ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩,
      measurable_of_countable _, measurable_of_countable _⟩
    have hc : ∀ b₀ b₁ b₂ : Bool, (Finset.univ.filter fun j : Fin 8 ↦ (table31b j 0,
        table31b j 1, table31b j 2) = (b₀, b₁, b₂)).card = match b₀, b₁, b₂ with
        | false, false, false => 2 | true, false, false => 0 | _, _, _ => 1 := by decide
    rw [← entropyBits_comp_equiv e measurable_id.aemeasurable, entropyBits_empirical_map]
    simp only [Function.comp_id, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      Fintype.sum_prod_type, Fintype.sum_bool, hc, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_div, zero_mul, show (2 : ℝ) / 8 = ((2 : ℝ) ^ 2)⁻¹ by norm_num,
      show (1 : ℝ) / 8 = ((2 : ℝ) ^ 3)⁻¹ by norm_num, logb_two_inv_pow]; norm_num
  have h5 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 24) (by norm_num)
  have h6 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 24 / 25) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, show (24 : ℝ) =
    2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    at h5 h6; norm_num at h5 h6
  have heq : empiricalMSU table31b = (27 * Real.log 2 - (15 / 2) * Real.log 5 - (9 / 2) *
      Real.log 3) / (40 * Real.log 2 - 5 * Real.log 5 - 3 * Real.log 3) := by
    rw [empiricalMSU_fin3_of_eval table31b hm0 (entropyBits_empirical_bool_balanced table31b
      (Function.eval 1) (by decide) (by decide)) (entropyBits_empirical_bool_balanced table31b
      (Function.eval 2) (by decide) (by decide)) hjoint]; field_simp [log_two_pos.ne']; ring
  have hden : 0 < 40 * Real.log 2 - 5 * Real.log 5 - 3 * Real.log 3 := by
    linarith [h5, Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [heq]; refine ⟨(lt_div_iff₀ hden).2 ?_, (div_lt_iff₀ hden).2 ?_⟩ <;> linarith [h5, h6,
    Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]
/-- Enlarged-alphabet `table31c` has empirical $MSU \in (0.178, 0.180)$ ($\approx 0.178662$). -/
theorem empiricalMSU_table31c_mem_Ioo :
    empiricalMSU table31c ∈ Set.Ioo ((178 : ℝ) / 1000) (180 / 1000) := by
  let P := (empiricalMeasureOfFintype table31c : Measure (∀ i : Fin 3, table31cCoord i))
  have hm0 : entropyBits (Function.eval 0) P = 2 - 3 * Real.log 3 / (8 * Real.log 2) := by
    rw [entropyBits_empirical_map]; change -∑ x : Fin 3, _ = _
    simp only [Fin.sum_univ_three, show ∀ x : Fin 3, (Finset.univ.filter fun j : Fin 8 ↦
      table31c j 0 = x).card = ![4, 3, 1] x by decide, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; push_cast; rw [show (4 : ℝ) / 8 = ((2 : ℝ) ^ 1)⁻¹ by
      norm_num, show (1 : ℝ) / 8 = ((2 : ℝ) ^ 3)⁻¹ by norm_num, logb_two_inv_pow,
      logb_two_inv_pow, logb_two_div_eight (by norm_num)]; field_simp [log_two_pos.ne']; ring
  have hinj : Function.Injective table31c := fun j₁ j₂ h ↦ by_contra fun hne ↦ by
    rcases (by decide : ∀ a b : Fin 8, a ≠ b → table31c a 0 ≠ table31c b 0 ∨
      table31c a 1 ≠ table31c b 1 ∨ table31c a 2 ≠ table31c b 2) j₁ j₂ hne with c | c | c <;>
      exact c (congrFun h _)
  have heq : empiricalMSU table31c =
      (12 * Real.log 2 - (9 / 2) * Real.log 3) / (32 * Real.log 2 - 3 * Real.log 3) := by
    rw [empiricalMSU_fin3_of_eval table31c hm0 (entropyBits_empirical_bool_balanced table31c
      (fun x ↦ (x 1 : Bool)) (by decide) (by decide)) (entropyBits_empirical_bool_balanced
      table31c (fun x ↦ (x 2 : Bool)) (by decide) (by decide))
      (entropyBits_empirical_fin8_inj hinj)]; field_simp [log_two_pos.ne']; ring
  have hden : 0 < 32 * Real.log 2 - 3 * Real.log 3 := by
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [heq]; refine ⟨(lt_div_iff₀ hden).2 ?_, (div_lt_iff₀ hden).2 ?_⟩ <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]
/-- Strict ordering `empiricalMSU table31a < empiricalMSU table31b < empiricalMSU table31c`. -/
theorem empiricalMSU_table31_strictOrder : empiricalMSU table31a < empiricalMSU table31b ∧
    empiricalMSU table31b < empiricalMSU table31c :=
  ⟨by linarith [empiricalMSU_table31a_eq_zero, empiricalMSU_table31b_mem_Ioo.1],
   by linarith [empiricalMSU_table31b_mem_Ioo.2, empiricalMSU_table31c_mem_Ioo.1]⟩
-- ## KononenkoMethod
/-- Conditional first-half probability for Kononenko's attribute given 1-based class `i`. -/
def kononenkoSplitProb (C k i : ℕ) : ℝ := if i % 2 = 0 then
  1 / ((i : ℝ) + (k : ℝ) * (C : ℝ)) else 1 - 1 / ((i : ℝ) + (k : ℝ) * (C : ℝ))
/-- Definitional unfolding of `kononenkoSplitProb`. -/
lemma kononenkoSplitProb_def (C k i : ℕ) : kononenkoSplitProb C k i = if i % 2 = 0 then
    1 / ((i : ℝ) + (k : ℝ) * (C : ℝ)) else 1 - 1 / ((i : ℝ) + (k : ℝ) * (C : ℝ)) := by rfl
/-- For `2 ≤ C`, `1 ≤ k`, and `1 ≤ i`, `kononenkoSplitProb C k i` lies strictly in `(0, 1)`. -/
theorem kononenkoSplitProb_mem_Ioo {C k i : ℕ} (hC : 2 ≤ C) (hk : 1 ≤ k) (hi : 1 ≤ i) :
    kononenkoSplitProb C k i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : (3 : ℝ) ≤ (i : ℝ) + (k : ℝ) * (C : ℝ) := mod_cast (by nlinarith : 3 ≤ i + k * C)
  have h1 : 1 / ((i : ℝ) + (k : ℝ) * (C : ℝ)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h0 : 0 < 1 / ((i : ℝ) + (k : ℝ) * (C : ℝ)) := by positivity
  rw [kononenkoSplitProb_def]; split_ifs <;> exact ⟨by linarith, by linarith⟩
/-- Two-group Kononenko joint distribution on `Fin C × Bool` with uniform class `c : Fin C`. -/
def kononenkoHalfPMF (C k : ℕ) (hC : 2 ≤ C) (hk : 1 ≤ k) : PMF (Fin C × Bool) :=
  PMF.ofFintype (fun z : Fin C × Bool ↦ ENNReal.ofReal ((C : ℝ)⁻¹ * (if z.2 then
    kononenkoSplitProb C k (z.1.1 + 1) else 1 - kononenkoSplitProb C k (z.1.1 + 1)))) (by
    have hp (c : Fin C) : ENNReal.ofReal ((C : ℝ)⁻¹ * kononenkoSplitProb C k (c.1 + 1)) +
        ENNReal.ofReal ((C : ℝ)⁻¹ * (1 - kononenkoSplitProb C k (c.1 + 1))) =
        ENNReal.ofReal (C : ℝ)⁻¹ := by
      have hm := kononenkoSplitProb_mem_Ioo hC hk (Nat.succ_pos c.1)
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hm.1.le)
        (mul_nonneg (by positivity) (by linarith [hm.2]))]; congr 1; ring
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, hp,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg C),
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)), ENNReal.ofReal_one])
/-- Pointwise mass evaluation of `kononenkoHalfPMF`. -/
@[simp] theorem kononenkoHalfPMF_apply (C k : ℕ) (hC : 2 ≤ C) (hk : 1 ≤ k) (z : Fin C × Bool) :
    kononenkoHalfPMF C k hC hk z = ENNReal.ofReal ((C : ℝ)⁻¹ * (if z.2 then
      kononenkoSplitProb C k (z.1.1 + 1) else 1 - kononenkoSplitProb C k (z.1.1 + 1))) :=
  PMF.ofFintype_apply _ z
private lemma filter_lt_card_fin (V : ℕ) :
    (Finset.univ.filter fun j : Fin V ↦ j.1 < V / 2).card = V / 2 ∧
      (Finset.univ.filter fun j : Fin V ↦ ¬ j.1 < V / 2).card = V - V / 2 := by
  have h1 : (Finset.univ.filter fun j : Fin V ↦ j.1 < V / 2).card = V / 2 := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    have hmap : (Finset.univ.filter fun j : Fin V ↦ j.1 < V / 2).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range (V / 2) := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ hj, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    rw [hmap, Finset.card_range]
  have h2 : (Finset.univ.filter fun j : Fin V ↦ ¬ j.1 < V / 2).card = V - V / 2 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin V)))
      (p := fun j : Fin V ↦ j.1 < V / 2)
    rw [Finset.card_univ, Fintype.card_fin, h1] at htot; omega
  exact ⟨h1, h2⟩
private lemma sum_fin_split_real (V : ℕ) (f : Bool → ℝ) :
    ∑ j : Fin V, f (decide (j.1 < V / 2)) =
      (V / 2 : ℕ) * f true + (V - V / 2 : ℕ) * f false := by
  have ⟨hc1, hc2⟩ := filter_lt_card_fin V
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin V ↦ j.1 < V / 2)]
  have s1 : ∑ j ∈ Finset.univ.filter (fun j : Fin V ↦ j.1 < V / 2),
      f (decide (j.1 < V / 2)) = (V / 2 : ℕ) * f true := by
    have hc : ∑ _j ∈ Finset.univ.filter (fun j : Fin V ↦ j.1 < V / 2), f true =
        (V / 2 : ℕ) * f true := by rw [Finset.sum_const, hc1, nsmul_eq_mul]
    exact (Finset.sum_congr rfl fun j hj ↦
      by rw [decide_eq_true (Finset.mem_filter.1 hj).2]).trans hc
  have s2 : ∑ j ∈ Finset.univ.filter (fun j : Fin V ↦ ¬ j.1 < V / 2),
      f (decide (j.1 < V / 2)) = (V - V / 2 : ℕ) * f false := by
    have hc : ∑ _j ∈ Finset.univ.filter (fun j : Fin V ↦ ¬ j.1 < V / 2), f false =
        (V - V / 2 : ℕ) * f false := by rw [Finset.sum_const, hc2, nsmul_eq_mul]
    exact (Finset.sum_congr rfl fun j hj ↦
      by rw [decide_eq_false (Finset.mem_filter.1 hj).2]).trans hc
  rw [s1, s2]
private lemma mul_neg_mul_logb_div {g r : ℝ} (hg : 0 ≤ g) (hr : 0 < r) :
    r * (-(g / r * Real.logb 2 (g / r))) = -(g * Real.logb 2 g) + g * Real.logb 2 r := by
  rcases eq_or_lt_of_le hg with rfl | hgp
  · simp
  · rw [Real.logb_div hgp.ne' hr.ne']; field_simp [hr.ne']; ring
private lemma sum_kononenkoAttrPMF_row {C k V : ℕ} (hC : 2 ≤ C) (hk : 1 ≤ k) (hV : 2 ≤ V)
    (c : Fin C) :
    ∑ j : Fin V, kononenkoHalfPMF C k hC hk (c, decide (j.1 < V / 2)) *
        (((if j.1 < V / 2 then V / 2 else V - V / 2 : ℕ) : ℝ≥0∞)⁻¹) =
      kononenkoHalfPMF C k hC hk (c, true) + kononenkoHalfPMF C k hC hk (c, false) := by
  have ⟨hc1, hc2⟩ := filter_lt_card_fin V
  have hv1 : V / 2 ≠ 0 := (Nat.div_pos hV two_pos).ne'
  have hv2 : V - V / 2 ≠ 0 := (Nat.sub_pos_of_lt (Nat.div_lt_self (by omega) one_lt_two)).ne'
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin V ↦ j.1 < V / 2)]
  have s1 : ∑ j ∈ Finset.univ.filter (fun j : Fin V ↦ j.1 < V / 2),
      kononenkoHalfPMF C k hC hk (c, decide (j.1 < V / 2)) *
        (((if j.1 < V / 2 then V / 2 else V - V / 2 : ℕ) : ℝ≥0∞)⁻¹) =
      kononenkoHalfPMF C k hC hk (c, true) := by
    have hc : ∑ _j ∈ Finset.univ.filter (fun j : Fin V ↦ j.1 < V / 2),
        kononenkoHalfPMF C k hC hk (c, true) * (((V / 2 : ℕ) : ℝ≥0∞)⁻¹) =
        kononenkoHalfPMF C k hC hk (c, true) := by
      rw [Finset.sum_const, hc1, nsmul_eq_mul, mul_left_comm,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hv1) (ENNReal.natCast_ne_top _), mul_one]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hc
    have hlt : j.1 < V / 2 := (Finset.mem_filter.1 hj).2
    simp [hlt]
  have s2 : ∑ j ∈ Finset.univ.filter (fun j : Fin V ↦ ¬ j.1 < V / 2),
      kononenkoHalfPMF C k hC hk (c, decide (j.1 < V / 2)) *
        (((if j.1 < V / 2 then V / 2 else V - V / 2 : ℕ) : ℝ≥0∞)⁻¹) =
      kononenkoHalfPMF C k hC hk (c, false) := by
    have hc : ∑ _j ∈ Finset.univ.filter (fun j : Fin V ↦ ¬ j.1 < V / 2),
        kononenkoHalfPMF C k hC hk (c, false) * (((V - V / 2 : ℕ) : ℝ≥0∞)⁻¹) =
        kononenkoHalfPMF C k hC hk (c, false) := by
      rw [Finset.sum_const, hc2, nsmul_eq_mul, mul_left_comm,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hv2) (ENNReal.natCast_ne_top _), mul_one]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hc
    have hge : ¬ j.1 < V / 2 := (Finset.mem_filter.1 hj).2
    simp [hge]
  rw [s1, s2]
/-- Full Kononenko joint distribution on `Fin C × Fin V` with `⌊V/2⌋` and `V - ⌊V/2⌋` halves. -/
def kononenkoAttrPMF (C k V : ℕ) (hC : 2 ≤ C) (hk : 1 ≤ k) (hV : 2 ≤ V) :
    PMF (Fin C × Fin V) :=
  PMF.ofFintype (fun z ↦ kononenkoHalfPMF C k hC hk (z.1, decide (z.2.1 < V / 2)) *
    (((if z.2.1 < V / 2 then V / 2 else V - V / 2 : ℕ) : ℝ≥0∞)⁻¹)) (by
    calc ∑ z : Fin C × Fin V,
        kononenkoHalfPMF C k hC hk (z.1, decide (z.2.1 < V / 2)) *
          (((if z.2.1 < V / 2 then V / 2 else V - V / 2 : ℕ) : ℝ≥0∞)⁻¹)
        = ∑ c : Fin C, (kononenkoHalfPMF C k hC hk (c, true) +
            kononenkoHalfPMF C k hC hk (c, false)) := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun c _ ↦ sum_kononenkoAttrPMF_row hC hk hV c
      _ = ∑ c : Fin C, ∑ b : Bool, kononenkoHalfPMF C k hC hk (c, b) := by
          simp_rw [Fintype.sum_bool]
      _ = ∑ z : Fin C × Bool, kononenkoHalfPMF C k hC hk z := (Fintype.sum_prod_type _).symm
      _ = 1 := (tsum_fintype _).symm.trans (kononenkoHalfPMF C k hC hk).tsum_coe)
/-- Pointwise mass evaluation of `kononenkoAttrPMF`. -/
@[simp] theorem kononenkoAttrPMF_apply (C k V : ℕ) (hC : 2 ≤ C) (hk : 1 ≤ k) (hV : 2 ≤ V)
    (z : Fin C × Fin V) : kononenkoAttrPMF C k V hC hk hV z =
      kononenkoHalfPMF C k hC hk (z.1, decide (z.2.1 < V / 2)) *
        (((if z.2.1 < V / 2 then V / 2 else V - V / 2 : ℕ) : ℝ≥0∞)⁻¹) :=
  PMF.ofFintype_apply _ z
private lemma measure_map_fst_singleton {β γ : Type*} [Fintype γ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure (β × γ)) (b : β) :
    μ.map Prod.fst {b} = ∑ c : γ, μ {(b, c)} := by
  classical
  rw [Measure.map_apply measurable_fst (.singleton _),
    show (Prod.fst ⁻¹' {b} : Set (β × γ)) =
      ((Finset.univ.image fun c : γ ↦ (b, c) : Finset (β × γ)) : Set (β × γ)) by
      ext ⟨x, y⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
private lemma measure_map_snd_singleton {β γ : Type*} [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure (β × γ)) (c : γ) :
    μ.map Prod.snd {c} = ∑ b : β, μ {(b, c)} := by
  classical
  rw [Measure.map_apply measurable_snd (.singleton _),
    show (Prod.snd ⁻¹' {c} : Set (β × γ)) =
      ((Finset.univ.image fun b : β ↦ (b, c) : Finset (β × γ)) : Set (β × γ)) by
      ext ⟨x, y⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
private lemma kononenko_half_snd_mem_Ioo {C k : ℕ} (hC : 2 ≤ C) (hk : 1 ≤ k) :
    ((kononenkoHalfPMF C k hC hk).toMeasure.map Prod.snd).real {true} ∈ Set.Ioo (0 : ℝ) 1 := by
  let P_h := (kononenkoHalfPMF C k hC hk).toMeasure
  have h1 : (P_h.map Prod.snd).real {true} =
      ∑ c : Fin C, (C : ℝ)⁻¹ * kononenkoSplitProb C k (c.1 + 1) := by
    rw [Measure.real, measure_map_snd_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P_h _]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hm := kononenkoSplitProb_mem_Ioo hC hk (by omega : 1 ≤ c.1 + 1)
    rw [show P_h {(c, true)} = ENNReal.ofReal ((C : ℝ)⁻¹ * kononenkoSplitProb C k (c.1 + 1)) by
      simp [P_h]]
    exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg C)) hm.1.le)
  have hsum_inv : ∑ _ : Fin C, (C : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega))
  rw [h1]
  refine ⟨Finset.sum_pos (fun c _ ↦ mul_pos (inv_pos.2 (Nat.cast_pos.2 (by omega)))
      (kononenkoSplitProb_mem_Ioo hC hk (by omega : 1 ≤ c.1 + 1)).1)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩, ?_⟩
  calc ∑ c : Fin C, (C : ℝ)⁻¹ * kononenkoSplitProb C k (c.1 + 1)
      < ∑ _ : Fin C, (C : ℝ)⁻¹ * 1 :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          fun c _ ↦ mul_lt_mul_of_pos_left
            (kononenkoSplitProb_mem_Ioo hC hk (by omega : 1 ≤ c.1 + 1)).2
            (inv_pos.2 (Nat.cast_pos.2 (by omega)))
    _ = 1 := by simpa only [mul_one] using hsum_inv
private lemma kononenko_attr_measures {C k V : ℕ} (hC : 2 ≤ C) (hk : 1 ≤ k) (hV : 2 ≤ V) :
    let P_h := (kononenkoHalfPMF C k hC hk).toMeasure
    let P_a := (kononenkoAttrPMF C k V hC hk hV).toMeasure
    let q : ℝ := (P_h.map Prod.snd).real {true}
    P_a.map Prod.fst = P_h.map Prod.fst ∧
      entropyBits Prod.snd P_a = entropyBits Prod.snd P_h +
        q * Real.logb 2 (V / 2 : ℕ) + (1 - q) * Real.logb 2 (V - V / 2 : ℕ) ∧
      entropyBits id P_a = entropyBits id P_h +
        q * Real.logb 2 (V / 2 : ℕ) + (1 - q) * Real.logb 2 (V - V / 2 : ℕ) := by
  intro P_h P_a q
  have hv1_pos : (0 : ℝ) < ((V / 2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.div_pos hV two_pos)
  have hv2_pos : (0 : ℝ) < ((V - V / 2 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.div_lt_self (by omega) one_lt_two))
  have hPa_real (c : Fin C) (j : Fin V) : P_a.real {(c, j)} =
      P_h.real {(c, decide (j.1 < V / 2))} /
        ((if j.1 < V / 2 then V / 2 else V - V / 2 : ℕ) : ℝ) := by
    simp only [P_a, P_h, Measure.real, PMF.toMeasure_apply_singleton _ _ (.singleton _),
      kononenkoAttrPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]
  have hfst_pt (c : Fin C) : P_a.map Prod.fst {c} = P_h.map Prod.fst {c} := by
    rw [measure_map_fst_singleton, measure_map_fst_singleton, Fintype.sum_bool]
    simp only [P_a, P_h, PMF.toMeasure_apply_singleton _ _ (.singleton _), kononenkoAttrPMF_apply]
    exact sum_kononenkoAttrPMF_row hC hk hV c
  have hsnd_h (b : Bool) : (P_h.map Prod.snd).real {b} = ∑ c : Fin C, P_h.real {(c, b)} := by
    rw [Measure.real, measure_map_snd_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P_h _]
    rfl
  have hq_false : (P_h.map Prod.snd).real {false} = 1 - q := by
    have hsum_b : ∑ b : Bool, (P_h.map Prod.snd).real {b} = 1 := by
      simp only [Measure.real]
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top (P_h.map Prod.snd) _,
        sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]
    rw [Fintype.sum_bool] at hsum_b
    linarith
  have hsnd_a (j : Fin V) : (P_a.map Prod.snd).real {j} =
      (P_h.map Prod.snd).real {decide (j.1 < V / 2)} /
        ((if j.1 < V / 2 then V / 2 else V - V / 2 : ℕ) : ℝ) := by
    rw [Measure.real, measure_map_snd_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P_a _]
    change ∑ c : Fin C, P_a.real {(c, j)} = _
    simp_rw [hPa_real, ← Finset.sum_div, hsnd_h]
  refine ⟨Measure.ext_of_singleton hfst_pt, ?_, ?_⟩
  · rw [entropyBits_eq_neg_sum, entropyBits_eq_neg_sum]
    let F : Bool → ℝ := fun b ↦
      -(((P_h.map Prod.snd).real {b} / ((if b then V / 2 else V - V / 2 : ℕ) : ℝ)) *
        Real.logb 2 ((P_h.map Prod.snd).real {b} /
          ((if b then V / 2 else V - V / 2 : ℕ) : ℝ)))
    have hcongr : (-∑ j : Fin V, (P_a.map Prod.snd).real {j} *
        Real.logb 2 ((P_a.map Prod.snd).real {j})) =
        ∑ j : Fin V, F (decide (j.1 < V / 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsnd_a]; by_cases hj : j.1 < V / 2 <;> simp [F, hj]
    rw [hcongr, sum_fin_split_real V F]
    simp only [F, ↓reduceIte, Bool.false_eq_true]
    rw [mul_neg_mul_logb_div measureReal_nonneg hv1_pos,
      mul_neg_mul_logb_div measureReal_nonneg hv2_pos,
      Fintype.sum_bool, neg_add, hq_false]
    simp [q]; ring
  · rw [entropyBits_eq_neg_sum, Measure.map_id, entropyBits_eq_neg_sum, Measure.map_id,
      Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib]
    have hrow (c : Fin C) : (-∑ j : Fin V, P_a.real {(c, j)} * Real.logb 2 (P_a.real {(c, j)})) =
        (-∑ b : Bool, P_h.real {(c, b)} * Real.logb 2 (P_h.real {(c, b)})) +
          P_h.real {(c, true)} * Real.logb 2 (V / 2 : ℕ) +
          P_h.real {(c, false)} * Real.logb 2 (V - V / 2 : ℕ) := by
      let G : Bool → ℝ := fun b ↦
        -((P_h.real {(c, b)} / ((if b then V / 2 else V - V / 2 : ℕ) : ℝ)) *
          Real.logb 2 (P_h.real {(c, b)} / ((if b then V / 2 else V - V / 2 : ℕ) : ℝ)))
      have hcongr : (-∑ j : Fin V, P_a.real {(c, j)} * Real.logb 2 (P_a.real {(c, j)})) =
          ∑ j : Fin V, G (decide (j.1 < V / 2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hPa_real]; by_cases hj : j.1 < V / 2 <;> simp [G, hj]
      rw [hcongr, sum_fin_split_real V G]
      simp only [G, ↓reduceIte, Bool.false_eq_true]
      rw [mul_neg_mul_logb_div measureReal_nonneg hv1_pos,
        mul_neg_mul_logb_div measureReal_nonneg hv2_pos,
        Fintype.sum_bool, neg_add]; ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, ← hsnd_h, hq_false]; simp [q]
/-- Marginal entropy of `kononenkoAttrPMF` adds the half-weighted `logb 2` terms to `P_h`. -/
theorem entropyBits_kononenkoAttrPMF_eq {C k V : ℕ} (hC : 2 ≤ C) (hk : 1 ≤ k) (hV : 2 ≤ V) :
    let P_h := (kononenkoHalfPMF C k hC hk).toMeasure
    let q : ℝ := (P_h.map Prod.snd).real {true}
    entropyBits Prod.snd (kononenkoAttrPMF C k V hC hk hV).toMeasure =
      entropyBits Prod.snd P_h +
        q * Real.logb 2 (V / 2 : ℕ) + (1 - q) * Real.logb 2 (V - V / 2 : ℕ) :=
  (kononenko_attr_measures hC hk hV).2.1
/-- Information gain of the Kononenko attribute with the class is independent of `V`. -/
theorem infoGainBits_kononenkoAttrPMF_eq {C k V : ℕ} (hC : 2 ≤ C) (hk : 1 ≤ k) (hV : 2 ≤ V) :
    infoGainBits Prod.snd Prod.fst (kononenkoAttrPMF C k V hC hk hV).toMeasure =
      infoGainBits Prod.snd Prod.fst (kononenkoHalfPMF C k hC hk).toMeasure := by
  obtain ⟨hfst, hsnd, h_joint⟩ := kononenko_attr_measures hC hk hV
  simp only [infoGainBits_comm measurable_snd.aemeasurable measurable_fst.aemeasurable,
    infoGainBits_eq_add_sub_jointEntropyBits measurable_fst.aemeasurable
    measurable_snd.aemeasurable, jointEntropyBits_def, entropyBits_congr_map hfst, hsnd]
  change _ + _ - entropyBits id _ = _ + _ - entropyBits id _; rw [h_joint]; ring
/-- For all `C ≥ 2` classes and `k ≥ 1`, `kononenkoHalfPMF C k` has strictly positive
information gain. -/
theorem infoGainBits_kononenkoHalfPMF_pos {C k : ℕ} (hC : 2 ≤ C) (hk : 1 ≤ k) :
    0 < infoGainBits Prod.snd Prod.fst (kononenkoHalfPMF C k hC hk).toMeasure := by
  let P := (kononenkoHalfPMF C k hC hk).toMeasure
  refine lt_of_le_of_ne (infoGainBits_nonneg (P := P) measurable_snd.aemeasurable
    measurable_fst.aemeasurable) fun h0 ↦ ?_
  have hind := (infoGainBits_eq_zero_iff_indepFun measurable_snd.aemeasurable
    measurable_fst.aemeasurable).1 h0.symm
  have hpair (c : Fin C) : P (Prod.snd ⁻¹' {true} ∩ Prod.fst ⁻¹' {c}) =
      P (Prod.snd ⁻¹' {true}) * P (Prod.fst ⁻¹' {c}) :=
    indepFun_iff_measure_inter_preimage_eq_mul.1 hind {true} {c}
      (measurableSet_singleton _) (measurableSet_singleton _)
  have hsing (c : Fin C) : P (Prod.snd ⁻¹' {true} ∩ Prod.fst ⁻¹' {c}) =
      kononenkoHalfPMF C k hC hk (c, true) := by
    rw [show (Prod.snd ⁻¹' {true} ∩ Prod.fst ⁻¹' {c} : Set (Fin C × Bool)) = {(c, true)} by
      ext ⟨a, b⟩; simp [eq_comm, and_comm],
      PMF.toMeasure_apply_singleton _ _ (.singleton _)]
  have hmarg (c : Fin C) : P (Prod.fst ⁻¹' {c}) = ENNReal.ofReal (C : ℝ)⁻¹ := by
    have hm_map := measure_map_fst_singleton P c
    rw [Measure.map_apply measurable_fst (.singleton _)] at hm_map
    rw [hm_map, Fintype.sum_bool]
    simp only [P, PMF.toMeasure_apply_singleton _ _ (.singleton _), kononenkoHalfPMF_apply,
      Bool.false_eq_true, ↓reduceIte]
    have hm := kononenkoSplitProb_mem_Ioo hC hk (by omega : 1 ≤ c.1 + 1)
    rw [← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg C)) hm.1.le)
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg C)) (by linarith [hm.2]))]; congr 1; ring
  have heq_enn : kononenkoHalfPMF C k hC hk (⟨0, by omega⟩, true) =
      kononenkoHalfPMF C k hC hk (⟨1, by omega⟩, true) := by
    rw [← hsing ⟨0, by omega⟩, ← hsing ⟨1, by omega⟩, hpair, hpair, hmarg, hmarg]
  simp only [kononenkoHalfPMF_apply, ↓reduceIte] at heq_enn
  have h0m := kononenkoSplitProb_mem_Ioo hC hk (by decide : 1 ≤ 0 + 1)
  have h1m := kononenkoSplitProb_mem_Ioo hC hk (by decide : 1 ≤ 1 + 1)
  have heq_r := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg C)) h0m.1.le)
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg C)) h1m.1.le)).1 heq_enn
  have hsplit : kononenkoSplitProb C k 1 = kononenkoSplitProb C k 2 :=
    mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 (by omega))) heq_r
  simp only [kononenkoSplitProb_def, show (1 : ℕ) % 2 = 1 from rfl,
    show (2 : ℕ) % 2 = 0 from rfl, Nat.cast_one, Nat.cast_ofNat, ite_false, ite_true,
    one_ne_zero] at hsplit
  have hden1 : (3 : ℝ) ≤ 1 + (k : ℝ) * (C : ℝ) := mod_cast (by nlinarith : 3 ≤ 1 + k * C)
  have hden2 : (4 : ℝ) ≤ 2 + (k : ℝ) * (C : ℝ) := mod_cast (by nlinarith : 4 ≤ 2 + k * C)
  have hle1 : 1 / (1 + (k : ℝ) * (C : ℝ)) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hden1
  have hle2 : 1 / (2 + (k : ℝ) * (C : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hden2
  linarith
/-- Symmetrical uncertainty of `kononenkoAttrPMF` strictly decreases as cardinality `V` grows. -/
theorem symUncertainty_kononenkoAttrPMF_strictAnti {C k : ℕ} (hC : 2 ≤ C) (hk : 1 ≤ k)
    {V₁ V₂ : ℕ} (hV₁ : 2 ≤ V₁) (hlt : V₁ < V₂) :
    symUncertainty Prod.snd Prod.fst (kononenkoAttrPMF C k V₂ hC hk (by omega)).toMeasure <
      symUncertainty Prod.snd Prod.fst (kononenkoAttrPMF C k V₁ hC hk hV₁).toMeasure := by
  let Ph := (kononenkoHalfPMF C k hC hk).toMeasure
  have hIG := infoGainBits_kononenkoHalfPMF_pos hC hk
  have hq := kononenko_half_snd_mem_Ioo hC hk
  have ha_le : ((V₁ / 2 : ℕ) : ℝ) ≤ ((V₂ / 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_div_right hlt.le
  have hb_le : ((V₁ - V₁ / 2 : ℕ) : ℝ) ≤ ((V₂ - V₂ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : V₁ - V₁ / 2 ≤ V₂ - V₂ / 2)
  have ha1 : (1 : ℝ) ≤ ((V₁ / 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos hV₁ two_pos
  have hb1 : (1 : ℝ) ≤ ((V₁ - V₁ / 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.div_lt_self (by omega) one_lt_two)
  have hlog_a : Real.logb 2 (V₁ / 2 : ℕ) ≤ Real.logb 2 (V₂ / 2 : ℕ) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) ha_le
  have hlog_b : Real.logb 2 (V₁ - V₁ / 2 : ℕ) ≤ Real.logb 2 (V₂ - V₂ / 2 : ℕ) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) hb_le
  have hstrict :
      ((Ph.map Prod.snd).real {true} * Real.logb 2 (V₁ / 2 : ℕ) +
          (1 - (Ph.map Prod.snd).real {true}) * Real.logb 2 (V₁ - V₁ / 2 : ℕ)) <
        ((Ph.map Prod.snd).real {true} * Real.logb 2 (V₂ / 2 : ℕ) +
          (1 - (Ph.map Prod.snd).real {true}) * Real.logb 2 (V₂ - V₂ / 2 : ℕ)) := by
    rcases (by omega : V₁ / 2 < V₂ / 2 ∨ V₁ - V₁ / 2 < V₂ - V₂ / 2) with h | h
    · have ha_lt := Real.logb_lt_logb one_lt_two (by linarith)
        (by exact_mod_cast h : ((V₁ / 2 : ℕ) : ℝ) < ((V₂ / 2 : ℕ) : ℝ))
      nlinarith [hq.1, hq.2]
    · have hb_lt := Real.logb_lt_logb one_lt_two (by linarith)
        (by exact_mod_cast h : ((V₁ - V₁ / 2 : ℕ) : ℝ) < ((V₂ - V₂ / 2 : ℕ) : ℝ))
      nlinarith [hq.1, hq.2]
  have hnn1 : 0 ≤ Real.logb 2 (V₁ / 2 : ℕ) := Real.logb_nonneg one_lt_two ha1
  have hnn2 : 0 ≤ Real.logb 2 (V₁ - V₁ / 2 : ℕ) := Real.logb_nonneg one_lt_two hb1
  simp only [symUncertainty_def, infoGainBits_kononenkoAttrPMF_eq,
    entropyBits_kononenkoAttrPMF_eq, entropyBits_congr_map (kononenko_attr_measures hC hk hV₁).1,
    entropyBits_congr_map (kononenko_attr_measures hC hk (by omega : 2 ≤ V₂)).1]
  refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hIG ?_ ?_) zero_lt_two
  · have hsum_pos : 0 < entropyBits Prod.snd Ph + entropyBits Prod.fst Ph := by
      linarith [condEntropyBits_nonneg Prod.snd Prod.fst Ph, infoGainBits_def Prod.snd Prod.fst Ph,
        entropyBits_nonneg Prod.fst Ph]
    nlinarith [hq.1, hq.2]
  · linarith
-- ## NoisyXor
private lemma entropyBits_prod_measure {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    entropyBits id (μ.prod ν) = entropyBits id μ + entropyBits id ν := by
  simp only [entropyBits_def, shannonEntropyRVReal_def, Measure.map_id, add_div, add_comm,
    shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_prod, condEntropyReal_prod]
private lemma binEntropyBase2_lt_one_iff {p : ℝ} : binEntropyBase2 p < 1 ↔ p ≠ (2 : ℝ)⁻¹ := by
  rw [binEntropyBase2_def, div_lt_one log_two_pos, Real.binEntropy_lt_log_two]
/-- $n$-ary Boolean exclusive disjunction (parity of `true` coordinates). -/
def xorAll {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i : Fin n ↦ x i = true).card)
/-- Definitional unfolding of `xorAll`. -/
lemma xorAll_def {n : ℕ} (x : Fin n → Bool) :
    xorAll x = decide (Odd (Finset.univ.filter fun i : Fin n ↦ x i = true).card) := by rfl
/-- On two Boolean inputs, `xorAll` agrees with `Bool.xor`. -/
theorem xorAll_fin_two (x : Fin 2 → Bool) : xorAll x = Bool.xor (x 0) (x 1) := by
  rw [show x = ![x 0, x 1] by ext i; fin_cases i <;> rfl]
  exact (by decide : ∀ b₀ b₁ : Bool, xorAll ![b₀, b₁] = Bool.xor b₀ b₁) (x 0) (x 1)
/-- Flipping any single coordinate negates `xorAll`. -/
theorem xorAll_update_not {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    xorAll (Function.update x j (!x j)) = !(xorAll x) := by
  let S := Finset.univ.filter fun i : Fin n ↦ x i = true
  let T := Finset.univ.filter fun i : Fin n ↦ Function.update x j (!x j) i = true
  have hp : Odd T.card ↔ ¬ Odd S.card := by
    cases hx : x j <;>
      [rw [show T = insert j S by ext i; by_cases hi : i = j <;> simp [T, S, hi, hx],
        Finset.card_insert_of_notMem (by simp [S, hx])];
       rw [show S = insert j T by ext i; by_cases hi : i = j <;> simp [T, S, hi, hx],
        Finset.card_insert_of_notMem (by simp [T, hx])]] <;> simp [Nat.odd_add]
  change decide (Odd T.card) = !decide (Odd S.card); by_cases hS : Odd S.card <;> simp [hS, hp]
/-- Noisy $n$-bit XOR joint distribution on `(Fin n → Bool) × Bool`. -/
def noisyXorPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF ((Fin n → Bool) × Bool) :=
  PMF.ofFintype (fun z ↦ ((Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹) *
    (if z.2 = xorAll z.1 then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞))) (by
    have hx : ∀ x : Fin n → Bool, (if true = xorAll x then ((1 - p : ℝ≥0) : ℝ≥0∞) else p) +
        (if false = xorAll x then ((1 - p : ℝ≥0) : ℝ≥0∞) else p) = 1 := fun x ↦ by
      cases xorAll x <;> simp [tsub_add_cancel_of_le (mod_cast hp : (p : ℝ≥0∞) ≤ 1),
        add_tsub_cancel_of_le (mod_cast hp : (p : ℝ≥0∞) ≤ 1)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← mul_add, hx, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (by simp))
/-- Pointwise mass evaluation of `noisyXorPMF`. -/
@[simp] theorem noisyXorPMF_apply (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (z : (Fin n → Bool) × Bool) :
    noisyXorPMF n p hp z = ((Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹) *
      (if z.2 = xorAll z.1 then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞)) := PMF.ofFintype_apply _ z
/-- Combined vector of `n` noisy XOR attributes followed by the class coordinate. -/
def noisyXorCoords {n : ℕ} (i : Fin (n + 1)) (z : (Fin n → Bool) × Bool) : Bool :=
  @Fin.snoc n (fun _ ↦ Bool) z.1 z.2 i
/-- Definitional unfolding of `noisyXorCoords`. -/
lemma noisyXorCoords_def {n : ℕ} (i : Fin (n + 1)) (z : (Fin n → Bool) × Bool) :
    noisyXorCoords i z = @Fin.snoc n (fun _ ↦ Bool) z.1 z.2 i := by rfl
private def flipCoordEquiv {n : ℕ} (j : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨fun x ↦ Function.update x j (!x j), fun x ↦ Function.update x j (!x j),
   fun x ↦ by ext k; by_cases hk : k = j <;> simp [hk],
   fun x ↦ by ext k; by_cases hk : k = j <;> simp [hk]⟩
private lemma map_coord_snd_noisyXorPMF {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1) (i : Fin n) :
    (noisyXorPMF n p hp).toMeasure.map (fun z ↦ (z.1 i, z.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun ⟨b, c⟩ ↦ ?_
  obtain ⟨j, hj⟩ := @exists_ne (Fin n) ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ i
  let h (x : Fin n → Bool) : ℝ≥0∞ :=
    if x i = b then (if c = xorAll x then ((1 - p : ℝ≥0) : ℝ≥0∞) else p) else 0
  have h1 : 2 * ∑ x, h x = ∑ x : Fin n → Bool, if x i = b then (1 : ℝ≥0∞) else 0 := by
    rw [two_mul]; nth_rw 2 [← (flipCoordEquiv j).sum_comp h]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxi : x i = b <;> cases hx : xorAll x <;> cases c <;> simp [h, hxi, hx,
      flipCoordEquiv, Function.update_of_ne hj.symm, xorAll_update_not, tsub_add_cancel_of_le
      (mod_cast hp : (p : ℝ≥0∞) ≤ 1), add_tsub_cancel_of_le (mod_cast hp : (p : ℝ≥0∞) ≤ 1)]
  have h2 : 2 * ∑ x : Fin n → Bool, (if x i = b then (1 : ℝ≥0∞) else 0) =
      (Fintype.card (Fin n → Bool) : ℝ≥0∞) := by
    rw [two_mul]; nth_rw 2 [← (flipCoordEquiv i).sum_comp _]; rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun x _ ↦ by
      cases b <;> cases hx : x i <;> simp [flipCoordEquiv, hx]]; simp
  rw [Measure.map_apply (measurable_of_countable _) (.singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, show ((fun z : (Fin n → Bool) × Bool ↦ (z.1 i, z.2)) ⁻¹'
      ({b} ×ˢ {c})) = ((Finset.univ.filter fun x : Fin n → Bool ↦ x i = b).image
      (fun x ↦ (x, c)) : Set _) by ext ⟨_, _⟩; simp [Prod.ext_iff, eq_comm],
    ← sum_measure_singleton, Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (.singleton _), noisyXorPMF_apply]
  rw [← Finset.mul_sum, Finset.sum_filter]
  refine (ENNReal.mul_left_inj (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).1 ?_
  rw [show ((Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ * ∑ x, h x) * 4 =
    (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ * (2 * (2 * ∑ x, h x)) by ring, h1, h2,
    ENNReal.inv_mul_cancel (by simp) (by simp), show (2⁻¹ * 2⁻¹ : ℝ≥0∞) * 4 =
    (2 * 2⁻¹) * (2 * 2⁻¹) by ring, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]; simp
private lemma noisyXor_snd {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1) :
    (noisyXorPMF n p hp).toMeasure.map Prod.snd = uniformBoolMeasure :=
  ((Measure.map_map measurable_snd (measurable_of_countable _)).symm.trans
    (congrArg _ (map_coord_snd_noisyXorPMF hn p hp ⟨0, by omega⟩))).trans Measure.snd_prod
private lemma noisyXor_eval {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1) (i : Fin n) :
    (noisyXorPMF n p hp).toMeasure.map (fun z ↦ z.1 i) = uniformBoolMeasure :=
  ((Measure.map_map measurable_fst (measurable_of_countable _)).symm.trans
    (congrArg _ (map_coord_snd_noisyXorPMF hn p hp i))).trans Measure.fst_prod
/-- For `n ≥ 2`, every individual attribute `z ↦ z.1 i` is independent of the noisy XOR class. -/
theorem indepFun_coord_snd_noisyXorPMF {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1) (i : Fin n) :
    (fun z : (Fin n → Bool) × Bool ↦ z.1 i) ⟂ᵢ[(noisyXorPMF n p hp).toMeasure] Prod.snd := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_of_countable _).aemeasurable
    measurable_snd.aemeasurable, noisyXor_snd hn p hp, noisyXor_eval hn p hp i]
  exact map_coord_snd_noisyXorPMF hn p hp i
/-- For `n ≥ 2`, every input coordinate has zero information gain with noisy XOR class. -/
theorem infoGainBits_coord_snd_noisyXorPMF {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1)
    (i : Fin n) : infoGainBits (fun z : (Fin n → Bool) × Bool ↦ z.1 i) Prod.snd
      (noisyXorPMF n p hp).toMeasure = 0 :=
  infoGainBits_eq_zero_of_indepFun (measurable_of_countable _).aemeasurable
    measurable_snd.aemeasurable (indepFun_coord_snd_noisyXorPMF hn p hp i)
/-- For `n ≥ 2`, every input coordinate has zero $SU$ with the noisy XOR class. -/
theorem symUncertainty_coord_snd_noisyXorPMF {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1)
    (i : Fin n) : symUncertainty (fun z : (Fin n → Bool) × Bool ↦ z.1 i) Prod.snd
      (noisyXorPMF n p hp).toMeasure = 0 :=
  symUncertainty_eq_zero_of_indepFun (measurable_of_countable _).aemeasurable
    measurable_snd.aemeasurable (indepFun_coord_snd_noisyXorPMF hn p hp i)
private lemma entropyBits_id_noisyXorPMF {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1) :
    entropyBits id (noisyXorPMF n p hp).toMeasure = (n : ℝ) + binEntropyBase2 p := by
  let a : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hmul (b : ℝ) (hb : 0 ≤ b) :
      -(a * b * Real.logb 2 (a * b)) = a * ((n : ℝ) * b - b * Real.logb 2 b) := by
    rcases eq_or_lt_of_le hb with rfl | hbp; · simp
    rw [Real.logb_mul (by positivity : (0 : ℝ) < a).ne' hbp.ne', logb_two_inv_pow]; ring
  have hprob (x : Fin n → Bool) (c : Bool) : ((noisyXorPMF n p hp).toMeasure).real {(x, c)} =
      a * (if c = xorAll x then 1 - (p : ℝ) else (p : ℝ)) := by
    simp [Measure.real, a, apply_ite ENNReal.toReal,
      ENNReal.toReal_sub_of_le (by exact_mod_cast hp : (p : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top]
  have hx (x : Fin n → Bool) : -(∑ c : Bool, ((noisyXorPMF n p hp).toMeasure).real {(x, c)} *
      Real.logb 2 (((noisyXorPMF n p hp).toMeasure).real {(x, c)})) =
      a * ((n : ℝ) + binEntropyBase2 p) := by
    rw [Fintype.sum_bool, neg_add, hprob, hprob]; cases xorAll x <;> simp only
      [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> rw [hmul _ (NNReal.coe_nonneg p),
      hmul _ (sub_nonneg.2 (mod_cast hp))] <;> (simp only [binEntropyBase2_def, Real.logb,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring)
  rw [entropyBits_eq_neg_sum, Measure.map_id, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  simp_rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [a]
private def snocBoolMeasurableEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ᵐ ((Fin n → Bool) × Bool) :=
  ⟨⟨fun f ↦ (fun j ↦ f j.castSucc, f (Fin.last n)), fun z ↦ @Fin.snoc n (fun _ ↦ Bool) z.1 z.2,
    fun f ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp,
    fun ⟨_, _⟩ ↦ by ext <;> simp⟩, measurable_of_countable _, measurable_of_countable _⟩
private lemma entropyBits_noisyXorCoords_coord {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1)
    (i : Fin (n + 1)) : entropyBits (noisyXorCoords i) (noisyXorPMF n p hp).toMeasure = 1 := by
  have hmap : (noisyXorPMF n p hp).toMeasure.map (noisyXorCoords i) = uniformBoolMeasure :=
    i.lastCases (by rw [show noisyXorCoords (Fin.last n) = Prod.snd from funext fun z ↦ by
        simp [noisyXorCoords_def], noisyXor_snd hn p hp])
      (fun j ↦ by rw [show noisyXorCoords j.castSucc = (fun z ↦ z.1 j) from funext fun z ↦ by
        simp [noisyXorCoords_def], noisyXor_eval hn p hp j])
  exact (entropyBits_congr_map (hmap.trans Measure.map_id.symm)).trans entropyBits_uniformBool_id
/-- For `n ≥ 2`, total correlation of `noisyXorCoords` is `1 - binEntropyBase2 p`. -/
theorem totalCorrelationBits_noisyXorPMF {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1) :
    totalCorrelationBits noisyXorCoords (noisyXorPMF n p hp).toMeasure =
      1 - binEntropyBase2 p := by
  rw [totalCorrelationBits_def, show entropyBits (fun z i ↦ noisyXorCoords i z)
    (noisyXorPMF n p hp).toMeasure = (n : ℝ) + binEntropyBase2 p by
      rw [← entropyBits_comp_equiv (snocBoolMeasurableEquiv n)
          Measurable.of_discrete.aemeasurable,
        show snocBoolMeasurableEquiv n ∘ (fun z i ↦ noisyXorCoords i z) = id by ext ⟨_, _⟩ <;>
          simp [snocBoolMeasurableEquiv, noisyXorCoords], entropyBits_id_noisyXorPMF p hp]]
  simp [entropyBits_noisyXorCoords_coord hn p hp]
/-- For `n ≥ 2`, $MSU$ of `noisyXorCoords` under `noisyXorPMF` is `(1 - binEntropyBase2 p) / n`.
-/
theorem multivariateSymUncertainty_noisyXorPMF {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1) :
    multivariateSymUncertainty noisyXorCoords (noisyXorPMF n p hp).toMeasure =
      (1 - binEntropyBase2 p) / (n : ℝ) := by
  have : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
  simp [multivariateSymUncertainty_def, totalCorrelationBits_noisyXorPMF hn p hp,
    entropyBits_noisyXorCoords_coord hn p hp]; field_simp
/-- Whenever `p ≠ 1 / 2` and `n ≥ 2`, the noisy XOR family has strictly positive $MSU$. -/
theorem multivariateSymUncertainty_noisyXorPMF_pos {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0) (hp : p ≤ 1)
    (hp_ne : (p : ℝ) ≠ 2⁻¹) :
    0 < multivariateSymUncertainty noisyXorCoords (noisyXorPMF n p hp).toMeasure :=
  (multivariateSymUncertainty_noisyXorPMF hn p hp).symm ▸ div_pos (sub_pos.2
    (binEntropyBase2_lt_one_iff.2 hp_ne)) (mod_cast (by omega : 0 < n))
/-- At `5%` noise (`p = 1 / 20`) and `n ≥ 2`, noisy XOR has strictly positive $MSU$. -/
theorem multivariateSymUncertainty_noisyXorPMF_five_percent {n : ℕ} (hn : 2 ≤ n) :
    0 < multivariateSymUncertainty noisyXorCoords
      (noisyXorPMF n (1 / 20 : ℝ≥0) (NNReal.coe_le_coe.1 (by norm_num))).toMeasure :=
  multivariateSymUncertainty_noisyXorPMF_pos hn _ _ (by norm_num)
/-- As `n → ∞`, `multivariateSymUncertainty noisyXorCoords (noisyXorPMF n p hp).toMeasure → 0`. -/
theorem tendsto_multivariateSymUncertainty_noisyXorPMF (p : ℝ≥0) (hp : p ≤ 1) :
    Tendsto (fun n : ℕ ↦ multivariateSymUncertainty noisyXorCoords (noisyXorPMF n p hp).toMeasure)
      atTop (𝓝 0) :=
  ((tendsto_const_nhds (x := 1 - binEntropyBase2 p)).div_atTop
    tendsto_natCast_atTop_atTop).congr' (Filter.Eventually.mono (eventually_ge_atTop 2)
    fun _ hn ↦ (multivariateSymUncertainty_noisyXorPMF hn p hp).symm)
/-- Coordinate family augmenting `noisyXorCoords` with `k` independent uniform attributes. -/
def noisyXorWithNoiseCoords {n k : ℕ} (i : Fin (n + 1) ⊕ Fin k)
    (w : ((Fin n → Bool) × Bool) × (Fin k → Bool)) : Bool :=
  Sum.elim (fun j z ↦ noisyXorCoords j z.1) (fun j z ↦ z.2 j) i w
/-- Adding `k` independent uniform binary attributes scales noisy XOR $MSU$ by `n / (n + k)`. -/
theorem multivariateSymUncertainty_noisyXorWithNoise {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (p : ℝ≥0)
    (hp : p ≤ 1) :
    let Q := (noisyXorPMF n p hp).toMeasure.prod (Measure.pi fun _ : Fin k ↦ uniformBoolMeasure)
    multivariateSymUncertainty (noisyXorWithNoiseCoords (n := n) (k := k)) Q =
        (1 - binEntropyBase2 p) / ((n : ℝ) + k) ∧
      multivariateSymUncertainty (noisyXorWithNoiseCoords (n := n) (k := k)) Q =
        ((n : ℝ) / ((n : ℝ) + k)) *
          multivariateSymUncertainty noisyXorCoords (noisyXorPMF n p hp).toMeasure := by
  intro Q; let U := Measure.pi fun _ : Fin k ↦ uniformBoolMeasure
  have hn0 : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
  have hU : entropyBits id U = (k : ℝ) := by
    simpa only [U, show (fun (ω : Fin k → Bool) i ↦ Function.eval i ω) = id from rfl,
      entropyBits_uniformBool_pi_eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using (entropyBits_pi_eq_sum_iff_iIndepFun (P := U)
      (X := fun i : Fin k ↦ Function.eval i) fun i ↦ (measurable_pi_apply i).aemeasurable).2
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
  let e : (Fin (n + 1) ⊕ Fin k → Bool) ≃ᵐ (((Fin n → Bool) × Bool) × (Fin k → Bool)) :=
    ⟨(Equiv.sumArrowEquivProdArrow _ _ Bool).trans ((snocBoolMeasurableEquiv n).toEquiv.prodCongr
      (.refl _)), measurable_of_countable _, measurable_of_countable _⟩
  have hjoint : entropyBits (fun w i ↦ noisyXorWithNoiseCoords i w) Q =
      (n : ℝ) + binEntropyBase2 p + k := by
    rw [← entropyBits_comp_equiv e Measurable.of_discrete.aemeasurable, show e ∘ (fun w i ↦
        noisyXorWithNoiseCoords i w) = id by ext ⟨⟨_, _⟩, _⟩ <;> simp [e,
        snocBoolMeasurableEquiv, noisyXorWithNoiseCoords, noisyXorCoords],
      entropyBits_prod_measure, entropyBits_id_noisyXorPMF p hp, hU]
  have hmarg : ∀ i, entropyBits (noisyXorWithNoiseCoords i) Q = 1 :=
    Sum.rec (fun i ↦ (entropyBits_congr_map (by rw [show noisyXorWithNoiseCoords (.inl i) =
      noisyXorCoords i ∘ Prod.fst from rfl, ← Measure.map_map (measurable_of_countable _)
      measurable_fst, ← Measure.fst, Measure.fst_prod])).trans
      (entropyBits_noisyXorCoords_coord hn p hp i)) fun j ↦ (entropyBits_congr_map (by rw
      [show noisyXorWithNoiseCoords (.inr j) = Function.eval j ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, ← Measure.snd,
      Measure.snd_prod])).trans (entropyBits_uniformBool_pi_eval j)
  suffices heq : multivariateSymUncertainty (noisyXorWithNoiseCoords (n := n) (k := k)) Q =
      (1 - binEntropyBase2 p) / ((n : ℝ) + k) from ⟨heq, by
    rw [heq, multivariateSymUncertainty_noisyXorPMF hn p hp]; field_simp⟩
  simp only [multivariateSymUncertainty_def, totalCorrelationBits_def, hmarg, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, hjoint, Fintype.card_sum, Fintype.card_fin]
  push_cast; rw [show (n : ℝ) + 1 + (k : ℝ) - 1 = (n : ℝ) + k by ring]
  field_simp [(by positivity : (n : ℝ) + k ≠ 0)]; ring
/-- Adding `k → ∞` independent uniform binary attributes drives noisy XOR $MSU$ to `0`. -/
theorem tendsto_multivariateSymUncertainty_noisyXorWithNoise {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0)
    (hp : p ≤ 1) : Tendsto (fun k : ℕ ↦ multivariateSymUncertainty
      (noisyXorWithNoiseCoords (n := n) (k := k)) ((noisyXorPMF n p hp).toMeasure.prod
      (Measure.pi fun _ : Fin k ↦ uniformBoolMeasure))) atTop (𝓝 0) := by
  simp_rw [fun k ↦ (multivariateSymUncertainty_noisyXorWithNoise hn k p hp).1]
  exact (tendsto_const_nhds (x := 1 - binEntropyBase2 p)).div_atTop
    (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
-- ## ProposedSampleSize
/-- Proposed minimum sample size `10 * multivariateCardinality α γ` to control $MSU$ bias. -/
def proposedSampleSize {ι : Type*} [Fintype ι] (α : ι → Type*) [∀ i, Fintype (α i)]
    (γ : Type*) [Fintype γ] : ℕ := 10 * multivariateCardinality α γ
/-- Definitional unfolding of `proposedSampleSize`. -/
lemma proposedSampleSize_def {ι : Type*} [Fintype ι] (α : ι → Type*) [∀ i, Fintype (α i)]
    (γ : Type*) [Fintype γ] : proposedSampleSize α γ = 10 * multivariateCardinality α γ := by rfl
/-- `proposedSampleSize` is monotone in every attribute cardinality and class cardinality. -/
theorem proposedSampleSize_mono_card {ι : Type*} [Fintype ι] (α₁ α₂ : ι → Type*)
    [∀ i, Fintype (α₁ i)] [∀ i, Fintype (α₂ i)] (γ₁ γ₂ : Type*) [Fintype γ₁] [Fintype γ₂]
    (hγ : Fintype.card γ₁ ≤ Fintype.card γ₂)
    (hα : ∀ i : ι, Fintype.card (α₁ i) ≤ Fintype.card (α₂ i)) :
    proposedSampleSize α₁ γ₁ ≤ proposedSampleSize α₂ γ₂ :=
  Nat.mul_le_mul_left 10 (Nat.mul_le_mul hγ (Finset.prod_le_prod fun i _ ↦ hα i))
/-- Adjoining or embedding into a richer attribute family cannot decrease `proposedSampleSize`. -/
theorem proposedSampleSize_mono_attr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ↪ ι₂)
    (α₁ : ι₁ → Type*) (α₂ : ι₂ → Type*) [∀ i, Fintype (α₁ i)] [∀ j, Fintype (α₂ j)]
    [∀ j, Nonempty (α₂ j)] (γ : Type*) [Fintype γ]
    (h : ∀ i : ι₁, Fintype.card (α₁ i) ≤ Fintype.card (α₂ (e i))) :
    proposedSampleSize α₁ γ ≤ proposedSampleSize α₂ γ :=
  Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ ((Finset.prod_le_prod fun i _ ↦ h i).trans
    ((Finset.prod_map Finset.univ e fun j ↦ Fintype.card (α₂ j)).symm ▸
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
        fun _ _ _ ↦ Fintype.card_pos)))
/-- At cardinalities `8, 12, 15, 18`, `proposedSampleSize` lies below `100, 216, 330, 468`. -/
theorem proposedSampleSize_lt_chi2_benchmarks {ι : Type*} [Fintype ι] (α : ι → Type*)
    [∀ i, Fintype (α i)] (γ : Type*) [Fintype γ] :
    (multivariateCardinality α γ = 8 → proposedSampleSize α γ < 100) ∧
      (multivariateCardinality α γ = 12 → proposedSampleSize α γ < 216) ∧
      (multivariateCardinality α γ = 15 → proposedSampleSize α γ < 330) ∧
      (multivariateCardinality α γ = 18 → proposedSampleSize α γ < 468) := by
  simp only [proposedSampleSize_def]; omega
/-- Sharp integer $\chi^2$ lower bound for an extreme sample under `uniformStdSimplex ι`. -/
theorem pearsonChiSquared_uniform_ge_nat_of_isExtremeSample {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) {m : ℕ} (hm_pos : 0 < m) {O : ι → ℕ}
    (hsum : ∑ i : ι, O i = m) (hExt : IsExtremeSample O) :
    let k : ℕ := Fintype.card ι; let q : ℕ := m / (k - 1)
    ((k : ℝ) / (m : ℝ)) * ((2 * (q : ℝ) + 1) * (m : ℝ) -
        ((k : ℝ) - 1) * (q : ℝ) * ((q : ℝ) + 1)) - (m : ℝ) ≤
      pearsonChiSquared m (uniformStdSimplex ι) O := by
  classical
  intro k q; obtain ⟨j, hj⟩ := (isExtremeSample_iff).1 hExt
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hexpand : pearsonChiSquared m (uniformStdSimplex ι) O =
      ((k : ℝ) / m) * (∑ i : ι, (O i : ℝ) ^ 2) - m := by
    rw [pearsonChiSquared_def, Finset.sum_congr rfl (g := fun i ↦ ((k : ℝ) / m) *
      (O i : ℝ) ^ 2 - 2 * O i + m / k) fun i _ ↦ by
        rw [uniformStdSimplex_weights]; push_cast
        field_simp [(Nat.cast_ne_zero.2 hm_pos.ne' : (m : ℝ) ≠ 0), hk_ne]; ring]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, (mod_cast hsum : ∑ i : ι, (O i : ℝ) = m)]
    change _ - 2 * (m : ℝ) + k * ((m : ℝ) / k) = _; field_simp [hk_ne]; ring
  have hsq_pt (x : ℕ) : (2 * (q : ℝ) + 1) * x - q * (q + 1) ≤ (x : ℝ) ^ 2 := by
    rcases le_or_gt x q with h | h <;>
      [have : (x : ℝ) ≤ q := mod_cast h; have : (q : ℝ) + 1 ≤ x := mod_cast h] <;> nlinarith
  have hO : ∑ i ∈ Finset.univ.erase j, (O i : ℝ) = m := by simpa [hj] using
    (Finset.add_sum_erase _ (fun i ↦ (O i : ℝ)) (Finset.mem_univ j)).trans (mod_cast hsum)
  have h_er := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase j) ↦ hsq_pt (O i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ j), Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one, hO] at h_er
  dsimp [k] at *; rw [hexpand]; linarith [mul_le_mul_of_nonneg_left (h_er.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
      fun i _ _ ↦ sq_nonneg (O i : ℝ))) (by positivity : 0 ≤ (k : ℝ) / m)]
/-- Extreme-sample $\chi^2$ bounds at `(8, 100)`, `(12, 216)`, `(15, 330)`, and `(18, 468)`. -/
theorem chi2_benchmarks_uniform_extremeSample_lower_bounds :
    (∀ O : Fin 8 → ℕ, ∑ i : Fin 8, O i = 100 → IsExtremeSample O →
      (100 : ℝ) / 7 ≤ pearsonChiSquared 100 (uniformStdSimplex (Fin 8)) O ∧
      (72 : ℝ) / 5 ≤ pearsonChiSquared 100 (uniformStdSimplex (Fin 8)) O ∧
      (1406714 : ℝ) / 100000 < pearsonChiSquared 100 (uniformStdSimplex (Fin 8)) O) ∧
    (∀ O : Fin 12 → ℕ, ∑ i : Fin 12, O i = 216 → IsExtremeSample O →
      (216 : ℝ) / 11 ≤ pearsonChiSquared 216 (uniformStdSimplex (Fin 12)) O ∧
      (178 : ℝ) / 9 ≤ pearsonChiSquared 216 (uniformStdSimplex (Fin 12)) O ∧
      (19675 : ℝ) / 1000 < pearsonChiSquared 216 (uniformStdSimplex (Fin 12)) O) ∧
    (∀ O : Fin 15 → ℕ, ∑ i : Fin 15, O i = 330 → IsExtremeSample O →
      (330 : ℝ) / 14 ≤ pearsonChiSquared 330 (uniformStdSimplex (Fin 15)) O ∧
      (261 : ℝ) / 11 ≤ pearsonChiSquared 330 (uniformStdSimplex (Fin 15)) O ∧
      (23685 : ℝ) / 1000 < pearsonChiSquared 330 (uniformStdSimplex (Fin 15)) O) ∧
    (∀ O : Fin 18 → ℕ, ∑ i : Fin 18, O i = 468 → IsExtremeSample O →
      (468 : ℝ) / 17 ≤ pearsonChiSquared 468 (uniformStdSimplex (Fin 18)) O ∧
      (360 : ℝ) / 13 ≤ pearsonChiSquared 468 (uniformStdSimplex (Fin 18)) O ∧
      (27587 : ℝ) / 1000 < pearsonChiSquared 468 (uniformStdSimplex (Fin 18)) O) := by
  refine ⟨fun O hs he ↦ ?_, fun O hs he ↦ ?_, fun O hs he ↦ ?_, fun O hs he ↦ ?_⟩ <;>
  · have hr := pearsonChiSquared_uniform_ge_div_card_sub_one (by decide) hs he
    have hn := pearsonChiSquared_uniform_ge_nat_of_isExtremeSample (by decide) (by norm_num) hs he
    simp only [Fintype.card_fin] at hr hn; norm_num at hr hn ⊢; exact ⟨hr, hn, by linarith⟩
private lemma chiSquaredCriticalValue_lt_of_cdf_gt {df : ℕ} (hdf : 0 < df) {α c : ℝ}
    (hα : α ∈ Ioo 0 1) (hc : 1 - α < cdf (chiSquaredMeasure (df : ℝ)) c) :
    chiSquaredCriticalValue df α < c := by
  by_contra hle; push Not at hle
  have hmono := (cdf (chiSquaredMeasure (df : ℝ))).mono hle
  rw [cdf_chiSquaredMeasure_chiSquaredCriticalValue hdf hα] at hmono
  linarith
private lemma erfc_le_exp_neg_sq_div {y : ℝ} (hy : 0 < y) :
    TauCeti.Real.erfc y ≤ Real.exp (-y ^ 2) / (y * √Real.pi) := by
  let g : ℝ → ℝ := fun t ↦ TauCeti.Real.erfc t - Real.exp (-t ^ 2) / (t * √Real.pi)
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g (Real.exp (-t ^ 2) / (t ^ 2 * √Real.pi)) t := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have h1 := TauCeti.Real.hasDerivAt_erfc t
    have h0 : HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-(2 * t)) t := by
      convert (hasDerivAt_pow 2 t).neg using 1; norm_num
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2) * u⁻¹)
        (Real.exp (-t ^ 2) * (-(2 * t)) * t⁻¹ + Real.exp (-t ^ 2) * (-(t ^ 2)⁻¹)) t :=
      h0.exp.mul (hasDerivAt_inv ht_pos.ne')
    have h3 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2) / (u * √Real.pi))
        ((Real.exp (-t ^ 2) * (-(2 * t)) * t⁻¹ + Real.exp (-t ^ 2) * (-(t ^ 2)⁻¹)) /
          √Real.pi) t :=
      (h2.div_const √Real.pi).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)
    convert h1.sub h3 using 1
    field_simp [ht_pos.ne', hpi.ne']; ring
  have hg_mono : MonotoneOn g (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [interior_Ioi] at ht; rw [(hg_deriv t ht).deriv]; positivity)
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))
    have h_inv : Tendsto (fun t : ℝ ↦ (t * √Real.pi)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hpi)
    simpa [g, div_eq_mul_inv] using TauCeti.Real.tendsto_erfc_atTop.sub (h_exp.mul h_inv)
  have hle : g y ≤ 0 := ge_of_tendsto hg_tend ((eventually_ge_atTop y).mono
    fun t ht ↦ hg_mono hy (lt_of_lt_of_le hy ht) ht)
  dsimp [g] at hle; linarith
private def halfPochQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => ((k : ℚ) + 3 / 2) * halfPochQ k
private lemma halfPochQ_pos : ∀ k : ℕ, 0 < halfPochQ k
  | 0 => by norm_num [halfPochQ]
  | k + 1 => mul_pos (by positivity) (halfPochQ_pos k)
private lemma gamma_nat_add_three_halves : ∀ k : ℕ,
    Real.Gamma ((k : ℝ) + 3 / 2) = (halfPochQ k : ℝ) * √Real.pi
  | 0 => by
      rw [Nat.cast_zero, zero_add, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      norm_num [halfPochQ]
  | k + 1 => by
      rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ) (3 / 2), ← add_assoc,
        Real.Gamma_add_one (by positivity), gamma_nat_add_three_halves k]
      simp [halfPochQ]; ring
private lemma one_sub_regularizedGamma_nat_add_half {x : ℝ} (hx : 0 < x) : ∀ n : ℕ,
    1 - TauCeti.regularizedGamma ((n : ℝ) + 1 / 2) x =
      TauCeti.Real.erfc (√x) + Real.exp (-x) * √x / √Real.pi *
        ∑ k ∈ Finset.range n, x ^ k / (halfPochQ k : ℝ)
  | 0 => by
      rw [Nat.cast_zero, zero_add, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
        TauCeti.Real.erfc_def, TauCeti.Real.erf_eq_regularizedGamma_half_sq (Real.sqrt_nonneg x),
        Real.sq_sqrt hx.le]
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ) (1 / 2), ← add_assoc,
        TauCeti.regularizedGamma_add_one (by positivity) hx.le,
        show ((n : ℝ) + 1 / 2) + 1 = (n : ℝ) + 3 / 2 by ring,
        gamma_nat_add_three_halves n, Real.rpow_add hx, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow, Finset.sum_range_succ, mul_add]
      rw [show 1 - (TauCeti.regularizedGamma ((n : ℝ) + 1 / 2) x -
          x ^ n * √x * Real.exp (-x) / ((halfPochQ n : ℝ) * √Real.pi)) =
          (1 - TauCeti.regularizedGamma ((n : ℝ) + 1 / 2) x) +
            x ^ n * √x * Real.exp (-x) / ((halfPochQ n : ℝ) * √Real.pi) by ring,
        one_sub_regularizedGamma_nat_add_half hx n]
      ring
private lemma chiSquaredCriticalValue_lt_of_half_bound {n N : ℕ} {cQ xQ rLo rHi : ℚ}
    (hcQ : cQ = 2 * xQ) (hxQ : 0 < xQ) (hrLo : 0 < rLo) (hrHi : 0 ≤ rHi)
    (hsq_lo : rLo ^ 2 ≤ xQ) (hsq_hi : xQ ≤ rHi ^ 2)
    (hsum : (1 / rLo + rHi * ∑ k ∈ Finset.range n, xQ ^ k / halfPochQ k) * 20 <
      (17724 / 10000 : ℚ) * ∑ j ∈ Finset.range N, xQ ^ j / (j.factorial : ℚ)) :
    chiSquaredCriticalValue (2 * n + 1) (1 / 20) < (cQ : ℝ) := by
  refine chiSquaredCriticalValue_lt_of_cdf_gt (by omega) (by norm_num) ?_
  have hdf : (0 : ℝ) < (2 * n + 1 : ℕ) := by positivity
  rw [cdf_chiSquaredMeasure_eq hdf,
    show ((2 * n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) + 1 / 2 by push_cast; ring,
    show (cQ : ℝ) / 2 = (xQ : ℝ) by rw [hcQ]; push_cast; ring]
  have hx : (0 : ℝ) < (xQ : ℝ) := by exact_mod_cast hxQ
  have hrlo_r : (rLo : ℝ) ≤ √(xQ : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hsq_lo)
  have hrhi_r : √(xQ : ℝ) ≤ (rHi : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by exact_mod_cast hrHi, by exact_mod_cast hsq_hi⟩
  have hpi_r : (17724 / 10000 : ℝ) ≤ √Real.pi :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d4])
  have hsum_r : ((rLo : ℝ)⁻¹ + (rHi : ℝ) * ∑ k ∈ Finset.range n,
      (xQ : ℝ) ^ k / (halfPochQ k : ℝ)) * 20 <
      (17724 / 10000 : ℝ) * ∑ j ∈ Finset.range N, (xQ : ℝ) ^ j / (j.factorial : ℝ) := by
    have hq_r : (((1 / rLo + rHi * ∑ k ∈ Finset.range n, xQ ^ k / halfPochQ k) * 20 : ℚ) : ℝ) <
        (((17724 / 10000 : ℚ) *
          ∑ j ∈ Finset.range N, xQ ^ j / (j.factorial : ℚ) : ℚ) : ℝ) :=
      (Rat.cast_lt (K := ℝ)).2 hsum
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_sum,
      Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, one_div] using hq_r
  have htail : 1 - TauCeti.regularizedGamma ((n : ℝ) + 1 / 2) (xQ : ℝ) < 1 / 20 := by
    rw [one_sub_regularizedGamma_nat_add_half hx n]
    have herfc := erfc_le_exp_neg_sq_div (Real.sqrt_pos.2 hx)
    rw [Real.sq_sqrt hx.le] at herfc
    have hs_nn : 0 ≤ ∑ k ∈ Finset.range n, (xQ : ℝ) ^ k / (halfPochQ k : ℝ) :=
      Finset.sum_nonneg fun k _ ↦
        div_nonneg (pow_nonneg hx.le k) (by exact_mod_cast (halfPochQ_pos k).le)
    have hinv_le : (√(xQ : ℝ))⁻¹ ≤ (rLo : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hrLo) hrlo_r
    have hmul_le : √(xQ : ℝ) * ∑ k ∈ Finset.range n, (xQ : ℝ) ^ k / (halfPochQ k : ℝ) ≤
        (rHi : ℝ) * ∑ k ∈ Finset.range n, (xQ : ℝ) ^ k / (halfPochQ k : ℝ) :=
      mul_le_mul_of_nonneg_right hrhi_r hs_nn
    have hexp_ge : ∑ j ∈ Finset.range N, (xQ : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (xQ : ℝ) :=
      Real.sum_le_exp_of_nonneg hx.le N
    have hcomb : TauCeti.Real.erfc (√(xQ : ℝ)) +
        Real.exp (-(xQ : ℝ)) * √(xQ : ℝ) / √Real.pi *
          ∑ k ∈ Finset.range n, (xQ : ℝ) ^ k / (halfPochQ k : ℝ) ≤
        Real.exp (-(xQ : ℝ)) / √Real.pi *
          ((rLo : ℝ)⁻¹ + (rHi : ℝ) * ∑ k ∈ Finset.range n,
            (xQ : ℝ) ^ k / (halfPochQ k : ℝ)) := by
      have heq : Real.exp (-(xQ : ℝ)) / √Real.pi *
          ((√(xQ : ℝ))⁻¹ + √(xQ : ℝ) * ∑ k ∈ Finset.range n,
            (xQ : ℝ) ^ k / (halfPochQ k : ℝ)) =
          Real.exp (-(xQ : ℝ)) / (√(xQ : ℝ) * √Real.pi) +
            Real.exp (-(xQ : ℝ)) * √(xQ : ℝ) / √Real.pi *
              ∑ k ∈ Finset.range n, (xQ : ℝ) ^ k / (halfPochQ k : ℝ) := by
        field_simp [(Real.sqrt_pos.2 hx).ne', (Real.sqrt_pos.2 Real.pi_pos).ne']
      refine (add_le_add herfc le_rfl).trans (heq ▸ mul_le_mul_of_nonneg_left
        (add_le_add hinv_le hmul_le) (div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)))
    have hnum_lt : ((rLo : ℝ)⁻¹ + (rHi : ℝ) * ∑ k ∈ Finset.range n,
        (xQ : ℝ) ^ k / (halfPochQ k : ℝ)) * 20 < √Real.pi * Real.exp (xQ : ℝ) := by
      have hpi_exp : (17724 / 10000 : ℝ) * ∑ j ∈ Finset.range N, (xQ : ℝ) ^ j /
          (j.factorial : ℝ) ≤ √Real.pi * Real.exp (xQ : ℝ) :=
        mul_le_mul hpi_r hexp_ge (by positivity) (Real.sqrt_nonneg _)
      linarith
    have hden_pos : 0 < √Real.pi * Real.exp (xQ : ℝ) :=
      mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.exp_pos _)
    have hdiv_lt : Real.exp (-(xQ : ℝ)) / √Real.pi *
        ((rLo : ℝ)⁻¹ + (rHi : ℝ) * ∑ k ∈ Finset.range n,
          (xQ : ℝ) ^ k / (halfPochQ k : ℝ)) < 1 / 20 := by
      rw [Real.exp_neg, div_eq_mul_inv,
        show (Real.exp (xQ : ℝ))⁻¹ * (√Real.pi)⁻¹ * _ =
          ((rLo : ℝ)⁻¹ + (rHi : ℝ) * ∑ k ∈ Finset.range n,
            (xQ : ℝ) ^ k / (halfPochQ k : ℝ)) / (√Real.pi * Real.exp (xQ : ℝ)) by ring,
        div_lt_iff₀ hden_pos]
      linarith
    exact lt_of_le_of_lt hcomb hdiv_lt
  linarith
/-- Exact 5% critical-value bounds and rejection-set membership for `df ∈ {7, 11, 14, 17}`. -/
theorem chi2_benchmarks_mem_chiSquaredRejectSet :
    (chiSquaredCriticalValue 7 (1 / 20) < (72 : ℝ) / 5 ∧
      ∀ O : Fin 8 → ℕ, ∑ i : Fin 8, O i = 100 → IsExtremeSample O →
        O ∈ chiSquaredRejectSet 7 (1 / 20) (pearsonChiSquared 100 (uniformStdSimplex (Fin 8)))) ∧
    (chiSquaredCriticalValue 11 (1 / 20) < (178 : ℝ) / 9 ∧
      ∀ O : Fin 12 → ℕ, ∑ i : Fin 12, O i = 216 → IsExtremeSample O →
        O ∈ chiSquaredRejectSet 11 (1 / 20) (pearsonChiSquared 216 (uniformStdSimplex (Fin 12)))) ∧
    (chiSquaredCriticalValue 14 (1 / 20) < (261 : ℝ) / 11 ∧
      ∀ O : Fin 15 → ℕ, ∑ i : Fin 15, O i = 330 → IsExtremeSample O →
        O ∈ chiSquaredRejectSet 14 (1 / 20) (pearsonChiSquared 330 (uniformStdSimplex (Fin 15)))) ∧
    (chiSquaredCriticalValue 17 (1 / 20) < (360 : ℝ) / 13 ∧
      ∀ O : Fin 18 → ℕ, ∑ i : Fin 18, O i = 468 → IsExtremeSample O →
        O ∈ chiSquaredRejectSet 17 (1 / 20)
          (pearsonChiSquared 468 (uniformStdSimplex (Fin 18)))) := by
  have h7 : chiSquaredCriticalValue 7 (1 / 20) < (72 : ℝ) / 5 := by
    have h := chiSquaredCriticalValue_lt_of_half_bound (n := 3) (N := 15) (cQ := 72 / 5)
      (xQ := 36 / 5) (rLo := 268 / 100) (rHi := 27 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, halfPochQ, Nat.factorial])
    norm_num at h; exact h
  have h11 : chiSquaredCriticalValue 11 (1 / 20) < (178 : ℝ) / 9 := by
    have h := chiSquaredCriticalValue_lt_of_half_bound (n := 5) (N := 17) (cQ := 178 / 9)
      (xQ := 89 / 9) (rLo := 314 / 100) (rHi := 315 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, halfPochQ, Nat.factorial])
    norm_num at h; exact h
  have h14 : chiSquaredCriticalValue 14 (1 / 20) < (261 : ℝ) / 11 := by
    refine chiSquaredCriticalValue_lt_of_cdf_gt (by decide) (by norm_num) ?_
    rw [cdf_chiSquaredMeasure_eq (by norm_num),
      show ((14 : ℕ) : ℝ) / 2 = (7 : ℕ) by norm_num,
      show ((261 : ℝ) / 11) / 2 = ((261 / 22 : ℚ) : ℝ) by norm_num,
      TauCeti.regularizedGamma_natCast (by norm_num : (7 : ℕ) ≠ 0) (by norm_num)]
    have hq : 20 * ∑ j ∈ Finset.range 7, ((261 / 22 : ℚ) ^ j / (j.factorial : ℚ)) <
        ∑ j ∈ Finset.range 25, ((261 / 22 : ℚ) ^ j / (j.factorial : ℚ)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hr : 20 * ∑ j ∈ Finset.range 7, (((261 / 22 : ℚ) : ℝ) ^ j / (j.factorial : ℝ)) <
        ∑ j ∈ Finset.range 25, (((261 / 22 : ℚ) : ℝ) ^ j / (j.factorial : ℝ)) := by
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
        Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).2 hq
    have hexp := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ ((261 / 22 : ℚ) : ℝ)) 25
    suffices hs : Real.exp (-((261 / 22 : ℚ) : ℝ)) *
        ∑ j ∈ Finset.range 7, (((261 / 22 : ℚ) : ℝ) ^ j / (j.factorial : ℝ)) < 1 / 20 by
      linarith
    rw [Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]
    have := lt_of_lt_of_le hr hexp
    linarith
  have h17 : chiSquaredCriticalValue 17 (1 / 20) < (360 : ℝ) / 13 := by
    have h := chiSquaredCriticalValue_lt_of_half_bound (n := 8) (N := 23) (cQ := 360 / 13)
      (xQ := 180 / 13) (rLo := 372 / 100) (rHi := 373 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, halfPochQ, Nat.factorial])
    norm_num at h; exact h
  obtain ⟨b7, b11, b14, b17⟩ := chi2_benchmarks_uniform_extremeSample_lower_bounds
  exact ⟨⟨h7, fun O hs he ↦ mem_chiSquaredRejectSet_pearsonChiSquared_iff.2
      (lt_of_lt_of_le h7 (b7 O hs he).2.1)⟩,
    ⟨h11, fun O hs he ↦ mem_chiSquaredRejectSet_pearsonChiSquared_iff.2
      (lt_of_lt_of_le h11 (b11 O hs he).2.1)⟩,
    ⟨h14, fun O hs he ↦ mem_chiSquaredRejectSet_pearsonChiSquared_iff.2
      (lt_of_lt_of_le h14 (b14 O hs he).2.1)⟩,
    ⟨h17, fun O hs he ↦ mem_chiSquaredRejectSet_pearsonChiSquared_iff.2
      (lt_of_lt_of_le h17 (b17 O hs he).2.1)⟩⟩
end Papers.arxiv_2403_18685
end

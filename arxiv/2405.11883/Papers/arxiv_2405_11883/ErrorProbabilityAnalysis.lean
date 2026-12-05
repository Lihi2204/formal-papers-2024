module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11883.ChiSquaredBounds
public import Papers.arxiv_2405_11883.FalseAlarmAnalysis
public import Papers.arxiv_2405_11883.TreeDecodingAnalysis
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Missed-Detection Error Probability Analysis and Joint Section 5.2 Witness

Formalization of the Section 5.2 missed-detection analysis (`main.tex:491`, `equ-54`, `l. 493`) and
joint Section 5.2 non-vacuity witness for Tianya Li et al., "Asynchronous MIMO-OFDM Massive
Unsourced Random Access with Codeword Collisions" (`arXiv:2405.11883v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). (Tree-decoder path/complexity bounds
`equ-52` and `l. 503` reside in `TreeDecodingAnalysis.lean`; false-alarm bounds and the `l. 486`
erratum reside in `FalseAlarmAnalysis.lean`.)

## Main results

* **Case-1 erratum at `main.tex:491` & sharp repair (`equ-54`, `l. 493`)**:
  `erratum_l491_gaussian_disproof` (explicit `T_p = 4, S = 1, M = 1, δ = 1/1000, σ₁Sq = 10^7,
  σSq = 2` proper complex Gaussian counterexample) and `erratum_l491_independent_pair_disproof`,
  paired with `validPath_falseRejection_union_le`, `validPath_falseRejection_union_lt_of_prop1`,
  `equ54_expected_missedDetection_union_repair`, and the independent-pair Binomial repair
  (`equ54_missedDetectionProb_union_repair`, `equ54_missedDetectionProb_eq_binomial_tail`),
  plus `sec5_2_joint_nonvacuity`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Frobenius unitInterval NNReal ENNReal

namespace Papers.arxiv_2405_11883

private theorem card_strictPairsSubtype_eq_choose (Tp : ℕ) :
    Fintype.card {ij : Fin Tp × Fin Tp // ij.1 < ij.2} = Tp.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  have hrow (j : Fin Tp) : (∑ i : Fin Tp, if i < j then 1 else 0) = (j : ℕ) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hbij : (Finset.univ.filter fun i : Fin Tp ↦ i < j) =
        (Finset.range (j : ℕ)).attach.map
          ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) j.isLt⟩,
            fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext i; rw [Finset.mem_filter, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨(i : ℕ), Finset.mem_range.mpr hi.2⟩, Finset.mem_attach _ _, Fin.ext rfl⟩,
        fun ⟨⟨_, ha⟩, _, hae⟩ ↦ ⟨Finset.mem_univ i, hae ▸ Finset.mem_range.mp ha⟩⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j) Tp, Finset.sum_range_id, Nat.choose_two_right]

private theorem measurable_frobenius_norm_sq {Ω S M : Type*} [MeasurableSpace Ω]
    [Fintype S] [Fintype M] {F : Ω → Matrix S M ℂ}
    (hF : ∀ i j, Measurable fun ω ↦ F ω i j) :
    Measurable fun ω ↦ ‖F ω‖ ^ 2 := by
  have heq : (fun ω ↦ ‖F ω‖ ^ 2) = fun ω ↦ ∑ i : S, ∑ j : M, ‖F ω i j‖ ^ 2 := by
    ext ω; rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.normSq_eq_norm_sq]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((hF i j).norm.pow_const 2)

private theorem measurable_matrix_entry {Ω S M : Type*} [MeasurableSpace Ω]
    {F : Ω → Matrix S M ℂ} (hF : Measurable F) (a : S) (b : M) :
    Measurable fun ω ↦ F ω a b :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hF)

/-! ### Section 1: Case-1 Erratum at `main.tex:491` & Sharp Repair (`equ-54`, `l. 493`) -/

/-! #### 1A. Explicit Proper Complex Gaussian Counterexample (`T_p = 4, S = 1, M = 1`) -/

/-- Sample space `Fin 5 ⊕ Fin 5 → ℝ` carrying 10 independent standard real Gaussian
coordinates for the `T_p = 4, S = 1, M = 1` proper complex Gaussian counterexample. -/
abbrev GaussianMdSpace : Type := Fin 5 ⊕ Fin 5 → ℝ

/-- Standard product Gaussian measure `N(0, 1)^{⊗ 10}` on `GaussianMdSpace`. -/
def gaussianMdMeasure : Measure GaussianMdSpace :=
  Measure.pi fun _ : Fin 5 ⊕ Fin 5 ↦ gaussianReal 0 1

theorem gaussianMdMeasure_def :
    gaussianMdMeasure = Measure.pi fun _ : Fin 5 ⊕ Fin 5 ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureGaussianMdMeasure : IsProbabilityMeasure gaussianMdMeasure := by
  rw [gaussianMdMeasure_def]; infer_instance

/-- Canonical standard proper complex Gaussian vector `Z ~ CN(0, I_5)` constructed from
`GaussianMdSpace` via `complexToRealEuclidean`. -/
def gaussianMdBaseVec (ω : GaussianMdSpace) : Fin 5 → ℂ :=
  (complexToRealEuclidean (Fin 5)).symm (√(1 / 2 : ℝ) • WithLp.toLp 2 ω)

theorem gaussianMdBaseVec_def (ω : GaussianMdSpace) :
    gaussianMdBaseVec ω =
      (complexToRealEuclidean (Fin 5)).symm (√(1 / 2 : ℝ) • WithLp.toLp 2 ω) := by rfl

@[simp, grind =]
theorem gaussianMdBaseVec_apply (ω : GaussianMdSpace) (k : Fin 5) :
    gaussianMdBaseVec ω k =
      ((√(1 / 2 : ℝ) * ω (Sum.inl k) : ℝ) : ℂ) +
        ((√(1 / 2 : ℝ) * ω (Sum.inr k) : ℝ) : ℂ) * Complex.I := by
  rw [gaussianMdBaseVec_def, complexToRealEuclidean_symm_apply]; rfl

private theorem gaussianMdBaseVec_re_im (ω : GaussianMdSpace) (k : Fin 5) :
    (gaussianMdBaseVec ω k).re = √(1 / 2 : ℝ) * ω (Sum.inl k) ∧
      (gaussianMdBaseVec ω k).im = √(1 / 2 : ℝ) * ω (Sum.inr k) :=
  ⟨by rw [gaussianMdBaseVec_def, complexToRealEuclidean_symm_apply_re]; rfl,
   by rw [gaussianMdBaseVec_def, complexToRealEuclidean_symm_apply_im]; rfl⟩

private theorem hasLaw_gaussianMdBaseVec :
    HasLaw gaussianMdBaseVec
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 5) (Fin 5) ℂ)) gaussianMdMeasure := by
  have h1 : HasLaw (WithLp.toLp 2 : GaussianMdSpace → EuclideanSpace ℝ (Fin 5 ⊕ Fin 5))
      (stdGaussian (EuclideanSpace ℝ (Fin 5 ⊕ Fin 5))) gaussianMdMeasure := by
    refine ⟨(PiLp.continuous_toLp 2 _).measurable.aemeasurable, ?_⟩
    rw [gaussianMdMeasure_def, map_pi_eq_stdGaussian]
  have h2 : HasLaw (fun x : EuclideanSpace ℝ (Fin 5 ⊕ Fin 5) ↦ √(1 / 2 : ℝ) • x)
      (multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ)))
      (stdGaussian (EuclideanSpace ℝ (Fin 5 ⊕ Fin 5))) := by
    refine ⟨by fun_prop, ?_⟩
    have hm := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5 ⊕ Fin 5))
      (Matrix.PosSemidef.one (n := Fin 5 ⊕ Fin 5) (R := ℝ)) 0 √(1 / 2 : ℝ)
    simp only [zero_add, smul_zero, multivariateGaussian_zero_one,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm
    exact hm
  have hcov : complexGaussianRealCovariance (1 : Matrix (Fin 5) (Fin 5) ℂ) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> by_cases hij : i = j <;> simp [hij]
  have h3 : HasLaw (complexToRealEuclidean (Fin 5)).symm
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 5) (Fin 5) ℂ))
      (multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ))) := by
    refine ⟨(complexToRealEuclidean (Fin 5)).symm.continuous.measurable.aemeasurable, ?_⟩
    rw [properComplexGaussianMeasure_def, map_zero, hcov]
  exact h3.fun_comp (h2.fun_comp h1)

/-- Correlated `1 × 1` complex Gaussian channel estimates `H_t = √(10^7 - 1) U + N_t` across
`T_p = 4` preamble stages (`σ₁Sq = 10^7`, pairwise difference variance `σSq = 2`). -/
def gaussianMdChannel (t : Fin 4) (ω : GaussianMdSpace) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦
    (√((10 : ℝ) ^ 7 - 1) : ℂ) * gaussianMdBaseVec ω 4 + gaussianMdBaseVec ω t.castSucc

theorem gaussianMdChannel_def (t : Fin 4) (ω : GaussianMdSpace) :
    gaussianMdChannel t ω = Matrix.of fun _ _ ↦
      (√((10 : ℝ) ^ 7 - 1) : ℂ) * gaussianMdBaseVec ω 4 + gaussianMdBaseVec ω t.castSucc := by rfl

@[simp, grind =]
theorem gaussianMdChannel_apply (t : Fin 4) (ω : GaussianMdSpace) (a b : Fin 1) :
    gaussianMdChannel t ω a b =
      (√((10 : ℝ) ^ 7 - 1) : ℂ) * gaussianMdBaseVec ω 4 + gaussianMdBaseVec ω t.castSucc := by rfl

private theorem gaussianMdChannel_measurable (t : Fin 4) :
    Measurable (gaussianMdChannel t) := by
  refine measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Continuous.measurable ?_
  have htoLp : Continuous (WithLp.toLp 2 : GaussianMdSpace → EuclideanSpace ℝ (Fin 5 ⊕ Fin 5)) :=
    PiLp.continuous_toLp 2 (fun _ ↦ ℝ)
  have hbase : Continuous gaussianMdBaseVec :=
    (complexToRealEuclidean (Fin 5)).symm.continuous.comp (htoLp.const_smul √(1 / 2 : ℝ))
  exact (continuous_const.mul ((continuous_apply (4 : Fin 5)).comp hbase)).add
    ((continuous_apply t.castSucc).comp hbase)

private def gaussianMdFailSet : Set GaussianMdSpace :=
  {ω | ∃ i j : Fin 4, i ≠ j ∧
    max (‖gaussianMdChannel i ω‖ ^ 2) (‖gaussianMdChannel j ω‖ ^ 2) ≤
      ‖gaussianMdChannel i ω - gaussianMdChannel j ω‖ ^ 2}

private theorem gaussianMd_exists_pair_measurableSet (r : ℝ → ℝ → Prop)
    (hr : ∀ {f g : GaussianMdSpace → ℝ}, Measurable f → Measurable g →
      MeasurableSet {ω | r (f ω) (g ω)}) :
    MeasurableSet {ω | ∃ i j : Fin 4, i ≠ j ∧
      r (max (‖gaussianMdChannel i ω‖ ^ 2) (‖gaussianMdChannel j ω‖ ^ 2))
        (‖gaussianMdChannel i ω - gaussianMdChannel j ω‖ ^ 2)} := by
  have heq : {ω | ∃ i j : Fin 4, i ≠ j ∧
        r (max (‖gaussianMdChannel i ω‖ ^ 2) (‖gaussianMdChannel j ω‖ ^ 2))
          (‖gaussianMdChannel i ω - gaussianMdChannel j ω‖ ^ 2)} =
      ⋃ (i : Fin 4) (j : Fin 4), if i = j then ∅ else
        {ω | r (max (‖gaussianMdChannel i ω‖ ^ 2) (‖gaussianMdChannel j ω‖ ^ 2))
          (‖gaussianMdChannel i ω - gaussianMdChannel j ω‖ ^ 2)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, by
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hij]; exact h⟩, fun ⟨i, j, h⟩ ↦ ?_⟩
    by_cases hij : i = j
    · simp [hij] at h
    · exact ⟨i, j, hij, by simpa [hij] using h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
  split_ifs
  · exact MeasurableSet.empty
  · exact hr ((measurable_frobenius_norm_sq fun a b ↦
        measurable_matrix_entry (gaussianMdChannel_measurable i) a b).max
      (measurable_frobenius_norm_sq fun a b ↦
        measurable_matrix_entry (gaussianMdChannel_measurable j) a b))
      (measurable_frobenius_norm_sq fun a b ↦
        (measurable_matrix_entry (gaussianMdChannel_measurable i) a b).sub
          (measurable_matrix_entry (gaussianMdChannel_measurable j) a b))

private theorem gaussianMdFailSet_measurable : MeasurableSet gaussianMdFailSet :=
  gaussianMd_exists_pair_measurableSet (· ≤ ·) fun hf hg ↦ measurableSet_le hf hg

/-- Exact missed-detection indicator `L~_md ∈ {0, 1}` from `equ-34` on the `T_p = 4` path
`gaussianMdChannel` (`0` if all pairs satisfy `equ-34`, `1` if at least one pair fails). -/
def gaussianMdCount (ω : GaussianMdSpace) : ℕ :=
  gaussianMdFailSet.indicator (fun _ ↦ (1 : ℕ)) ω

theorem gaussianMdCount_def (ω : GaussianMdSpace) :
    gaussianMdCount ω =
      ({ω' : GaussianMdSpace | ∃ i j : Fin 4, i ≠ j ∧
          max (‖gaussianMdChannel i ω'‖ ^ 2) (‖gaussianMdChannel j ω'‖ ^ 2) ≤
            ‖gaussianMdChannel i ω' - gaussianMdChannel j ω'‖ ^ 2}).indicator
        (fun _ ↦ (1 : ℕ)) ω := by rfl

private theorem gaussianMdCount_cast_eq_indicator :
    (fun ω ↦ (gaussianMdCount ω : ℝ)) = gaussianMdFailSet.indicator (1 : GaussianMdSpace → ℝ) := by
  ext ω; by_cases h : ω ∈ gaussianMdFailSet <;>
    simp [gaussianMdCount, Set.indicator_of_mem, Set.indicator_of_notMem, h]

private theorem gaussianMdCount_integrable :
    Integrable (fun ω ↦ (gaussianMdCount ω : ℝ)) gaussianMdMeasure := by
  rw [gaussianMdCount_cast_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator gaussianMdFailSet_measurable

theorem gaussianMdCount_eq_zero_iff (ω : GaussianMdSpace) :
    gaussianMdCount ω = 0 ↔
      ∀ i j : Fin 4, i ≠ j →
        ‖gaussianMdChannel i ω - gaussianMdChannel j ω‖ ^ 2 <
          max (‖gaussianMdChannel i ω‖ ^ 2) (‖gaussianMdChannel j ω‖ ^ 2) := by
  change gaussianMdFailSet.indicator (fun _ ↦ (1 : ℕ)) ω = 0 ↔ _
  by_cases h : ω ∈ gaussianMdFailSet
  · rw [Set.indicator_of_mem h]
    exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun hv ↦ by
      rcases h with ⟨i, j, hij, hf⟩; exact absurd (hv i j hij) (not_lt_of_ge hf)⟩
  · rw [Set.indicator_of_notMem h]
    simp only [gaussianMdFailSet, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

theorem gaussianMdCount_eq_one_iff (ω : GaussianMdSpace) :
    gaussianMdCount ω = 1 ↔
      ∃ i j : Fin 4, i ≠ j ∧
        max (‖gaussianMdChannel i ω‖ ^ 2) (‖gaussianMdChannel j ω‖ ^ 2) ≤
          ‖gaussianMdChannel i ω - gaussianMdChannel j ω‖ ^ 2 := by
  change gaussianMdFailSet.indicator (fun _ ↦ (1 : ℕ)) ω = 1 ↔ _
  by_cases h : ω ∈ gaussianMdFailSet
  · rw [Set.indicator_of_mem h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [Set.indicator_of_notMem h]; exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun h' ↦ absurd h' h⟩

private theorem gaussianMdChannel_laws :
    (∀ t : Fin 4, HasLaw (fun ω ↦ (gaussianMdChannel t ω).vec)
      (properComplexGaussianMeasure 0 ((((10 : ℝ) ^ 7 : ℝ) : ℂ) • 1)) gaussianMdMeasure) ∧
    (∀ i j : Fin 4, i ≠ j → HasLaw (fun ω ↦ (gaussianMdChannel i ω - gaussianMdChannel j ω).vec)
      (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) gaussianMdMeasure) := by
  let L : Fin 4 → Matrix (Fin 1 × Fin 1) (Fin 5) ℂ := fun t ↦
    Matrix.of fun _ k ↦
      if k = 4 then (√((10 : ℝ) ^ 7 - 1) : ℂ) else if k = t.castSucc then 1 else 0
  have hC : (1 : Matrix (Fin 5) (Fin 5) ℂ).PosSemidef := Matrix.PosSemidef.one
  have hvec : ∀ t ω, (gaussianMdChannel t ω).vec = L t *ᵥ gaussianMdBaseVec ω + 0 := by
    intro t ω; ext ⟨_, _⟩
    simp only [Matrix.vec, Matrix.mulVec, dotProduct, L, Fin.sum_univ_five, Fin.isValue, add_zero]
    fin_cases t <;> simp [Fin.castSucc] <;> ring
  have hcov : ∀ t : Fin 4, L t * (L t)ᴴ = ((((10 : ℝ) ^ 7 : ℝ) : ℂ) • 1) := by
    intro t; ext a b
    obtain rfl : a = (0, 0) := Subsingleton.elim _ _
    obtain rfl : b = (0, 0) := Subsingleton.elim _ _
    have hsq : (1 : ℂ) + (√((10 : ℝ) ^ 7 - 1) : ℂ) * (√((10 : ℝ) ^ 7 - 1) : ℂ) =
        (((10 : ℝ) ^ 7 : ℝ) : ℂ) := by
      norm_cast; rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Fin.sum_univ_five, Fin.isValue,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Complex.star_def]
    fin_cases t <;> simp [Fin.castSucc, hsq]
  have hcovDiff : ∀ i j : Fin 4, i ≠ j → (L i - L j) * (L i - L j)ᴴ = (2 : ℂ) • 1 := by
    intro i j hij; ext a b
    obtain rfl : a = (0, 0) := Subsingleton.elim _ _
    obtain rfl : b = (0, 0) := Subsingleton.elim _ _
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, L,
      Fin.sum_univ_five, Fin.isValue, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, sub_self, star_zero, zero_mul]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.castSucc] <;> norm_num
  refine ⟨fun t ↦ ?_, fun i j hij ↦ ?_⟩
  · have hlaw := hasLaw_gaussianMdBaseVec.affine_properComplexGaussianMeasure hC (L t) 0
    rw [Matrix.mul_one, hcov t, Matrix.mulVec_zero, add_zero] at hlaw
    exact hlaw.congr (Filter.Eventually.of_forall fun ω ↦ hvec t ω)
  · have hlaw := hasLaw_gaussianMdBaseVec.affine_properComplexGaussianMeasure hC (L i - L j) 0
    rw [Matrix.mul_one, hcovDiff i j hij, Matrix.mulVec_zero, add_zero] at hlaw
    refine hlaw.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    ext ⟨a, b⟩
    have h1 := congrFun (hvec i ω) (a, b)
    have h2 := congrFun (hvec j ω) (a, b)
    simp only [Matrix.vec, add_zero] at h1 h2 ⊢
    rw [Matrix.sub_apply, Matrix.sub_mulVec, Pi.sub_apply, h1, h2]

private theorem gaussianMd_equ36_ratio :
    (2 : ℝ) / max ((10 : ℝ) ^ 7) ((10 : ℝ) ^ 7) <
      (chiSquaredMeasure (2 * (1 : ℕ) * (1 : ℕ))).quantile ((1 / 1000 : ℝ) / 2) /
        (chiSquaredMeasure (2 * (1 : ℕ) * (1 : ℕ))).quantile (1 - (1 / 1000 : ℝ) / 2) := by
  rw [show (2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 2 by norm_num,
    show (1 / 1000 : ℝ) / 2 = 1 / 2000 by norm_num,
    show (1 : ℝ) - 1 / 2000 = 1999 / 2000 by norm_num,
    quantile_chiSquaredMeasure (by norm_num) ⟨by norm_num, by norm_num⟩,
    quantile_chiSquaredMeasure (by norm_num) ⟨by norm_num, by norm_num⟩,
    show (2 : ℝ) / 2 = 1 by norm_num,
    inverseRegularizedGamma_one ⟨by norm_num, by norm_num⟩,
    inverseRegularizedGamma_one ⟨by norm_num, by norm_num⟩]
  have hlog_lo : (1 / 2000 : ℝ) < -Real.log (1 - (1 / 2000 : ℝ)) := by
    have h := Real.log_lt_log (by norm_num)
      (by linarith [Real.add_one_lt_exp (show (-(1 / 2000 : ℝ)) ≠ 0 by norm_num)] :
        (1 - (1 / 2000 : ℝ)) < Real.exp (-(1 / 2000 : ℝ)))
    rw [Real.log_exp] at h; linarith
  have hlog_hi : -Real.log (1 - (1999 / 2000 : ℝ)) < 8 := by
    rw [show (1 - (1999 / 2000 : ℝ)) = (2000 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
      ← Real.log_exp 8]
    have he8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : 8 ≠ 0)
    exact Real.log_lt_log (by norm_num)
      (by rw [he8]; linarith [show (2000 : ℝ) < 2.7182818283 ^ 8 by norm_num])
  have hpos_den : 0 < -Real.log (1 - (1999 / 2000 : ℝ)) := by
    rw [show (1 - (1999 / 2000 : ℝ)) = (2000 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    exact Real.log_pos (by norm_num)
  have hcancel :
      (2 * -Real.log (1 - (1 / 2000 : ℝ))) / (2 * -Real.log (1 - (1999 / 2000 : ℝ))) =
        (-Real.log (1 - (1 / 2000 : ℝ))) / (-Real.log (1 - (1999 / 2000 : ℝ))) := by field_simp
  rw [hcancel, max_self, div_lt_div_iff₀ (by norm_num) hpos_den]; nlinarith

private theorem measureReal_gaussianReal_Icc_ge {a b c : ℝ} (hab : a ≤ b)
    (hle : ∀ x ∈ Icc a b, c ≤ gaussianPDFReal 0 1 x) :
    c * (b - a) ≤ (gaussianReal 0 1).real (Icc a b) := by
  have hmono := setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hle
  have hconst : ∫ _ in Icc a b, c ∂MeasureTheory.volume = c * (b - a) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]
  rw [Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Icc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]
  linarith

private theorem inv_sqrt_two_pi_ge : (1 / 3 : ℝ) ≤ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
  have hlt : 2 * Real.pi * ((1 : ℝ≥0) : ℝ) < 9 := by
    have := Real.pi_lt_four; norm_num at this ⊢; linarith
  have hsq : √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) < 3 := by
    simpa [show (9 : ℝ) = 3 ^ 2 by norm_num] using Real.sqrt_lt_sqrt (by positivity) hlt
  rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; exact hsq.le

private theorem measureReal_gaussianReal_Icc_quarter {a b : ℝ}
    (h : a ≤ b ∧ -1 / 2 ≤ a ∧ b ≤ 1 / 2) :
    (1 / 4 : ℝ) * (b - a) ≤ (gaussianReal 0 1).real (Icc a b) := by
  refine measureReal_gaussianReal_Icc_ge h.1 fun x hx ↦ ?_
  rw [gaussianPDFReal_def]
  have hexp : (7 / 8 : ℝ) ≤ Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
    have h1 := Real.add_one_le_exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
    simp only [sub_zero, NNReal.coe_one, mul_one] at h1 ⊢
    nlinarith [hx.1, hx.2, h.2.1, h.2.2]
  linarith [mul_le_mul inv_sqrt_two_pi_ge hexp (by norm_num) (by positivity)]

private theorem measureReal_gaussianReal_Icc_box {a b : ℝ}
    (h : a ≤ b ∧ -5 / 2 ≤ a ∧ b ≤ 5 / 2) :
    (1 / 165 : ℝ) * (b - a) ≤ (gaussianReal 0 1).real (Icc a b) := by
  refine measureReal_gaussianReal_Icc_ge h.1 fun x hx ↦ ?_
  rw [gaussianPDFReal_def]
  have hexp4 : Real.exp 4 < (55 : ℝ) := by
    have hpow := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
    linarith [show (2.7182818286 : ℝ) ^ 4 < 55 by norm_num]
  have hle : (x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) ≤ 4 := by
    simp only [sub_zero, NNReal.coe_one, mul_one]; nlinarith [hx.1, hx.2, h.2.1, h.2.2]
  have hexp : (1 / 55 : ℝ) ≤ Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
    rw [show -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -((x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
      by ring, Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
    exact ((Real.exp_le_exp.mpr hle).trans_lt hexp4).le
  linarith [mul_le_mul inv_sqrt_two_pi_ge hexp (by norm_num) (by positivity)]

private theorem norm_sq_fin_one_mat (A : Matrix (Fin 1) (Fin 1) ℂ) :
    ‖A‖ ^ 2 = (A 0 0).re ^ 2 + (A 0 0).im ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp [Complex.normSq_apply, sq]

private def gaussianMdSide : Fin 5 ⊕ Fin 5 → Set ℝ :=
  Sum.elim
    ![Icc (2 : ℝ) (5 / 2), Icc (-5 / 2 : ℝ) (-2), Set.univ, Set.univ,
      Icc (-1 / 10000 : ℝ) (1 / 10000)]
    ![Icc (-1 / 2 : ℝ) (1 / 2), Icc (-1 / 2 : ℝ) (1 / 2), Set.univ, Set.univ,
      Icc (-1 / 10000 : ℝ) (1 / 10000)]

private theorem gaussianMdChannel_norm_sq_le {ω : GaussianMdSpace} {t : Fin 4}
    (h4 : ω (Sum.inl 4) ^ 2 + ω (Sum.inr 4) ^ 2 ≤ 2 / 10 ^ 8)
    (ht : ω (Sum.inl t.castSucc) ^ 2 + ω (Sum.inr t.castSucc) ^ 2 ≤ 13 / 2) :
    ‖gaussianMdChannel t ω‖ ^ 2 ≤ 67 / 10 := by
  have hhalf : (√(1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hc10 : (√((10 : ℝ) ^ 7 - 1)) ^ 2 = (10 : ℝ) ^ 7 - 1 := Real.sq_sqrt (by norm_num)
  have hcoord (x4 xt : ℝ) :
      (√((10 : ℝ) ^ 7 - 1) * (√(1 / 2 : ℝ) * x4) + √(1 / 2 : ℝ) * xt) ^ 2 ≤
        ((10 : ℝ) ^ 7 - 1) * x4 ^ 2 + xt ^ 2 := by
    have h2 : (√((10 : ℝ) ^ 7 - 1) * (√(1 / 2 : ℝ) * x4) + √(1 / 2 : ℝ) * xt) ^ 2 ≤
        2 * (√((10 : ℝ) ^ 7 - 1) * (√(1 / 2 : ℝ) * x4)) ^ 2 + 2 * (√(1 / 2 : ℝ) * xt) ^ 2 := by
      nlinarith [sq_nonneg (√((10 : ℝ) ^ 7 - 1) * (√(1 / 2 : ℝ) * x4) - √(1 / 2 : ℝ) * xt)]
    rw [mul_pow, mul_pow, mul_pow, hc10, hhalf] at h2; linarith
  rw [norm_sq_fin_one_mat, gaussianMdChannel_apply]
  have hre : ((√((10 : ℝ) ^ 7 - 1) : ℂ) * gaussianMdBaseVec ω 4 +
      gaussianMdBaseVec ω t.castSucc).re = √((10 : ℝ) ^ 7 - 1) * (√(1 / 2 : ℝ) * ω (Sum.inl 4)) +
        √(1 / 2 : ℝ) * ω (Sum.inl t.castSucc) := by
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      (gaussianMdBaseVec_re_im ω 4).1, (gaussianMdBaseVec_re_im ω t.castSucc).1]
  have him : ((√((10 : ℝ) ^ 7 - 1) : ℂ) * gaussianMdBaseVec ω 4 +
      gaussianMdBaseVec ω t.castSucc).im = √((10 : ℝ) ^ 7 - 1) * (√(1 / 2 : ℝ) * ω (Sum.inr 4)) +
        √(1 / 2 : ℝ) * ω (Sum.inr t.castSucc) := by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      (gaussianMdBaseVec_re_im ω 4).2, (gaussianMdBaseVec_re_im ω t.castSucc).2]
  rw [hre, him]
  nlinarith [hcoord (ω (Sum.inl 4)) (ω (Sum.inl t.castSucc)),
    hcoord (ω (Sum.inr 4)) (ω (Sum.inr t.castSucc))]

/-- **Case-1 Disproof of `main.tex:491` on a genuine proper complex Gaussian witness.**
For `T_p = 4`, `S = 1`, `M = 1`, `δ = 1 / 1000`, `σ₁Sq = 10^7`, and `σSq = 2`, the four
correlated channel estimates `gaussianMdChannel t` (`t : Fin 4`) satisfy every hypothesis of
Proposition 1 (`prop1_valid_path_false_rejection_lt`, including `equ-35` and `equ-36`), yet
`δ^{C(4, 2)} * 1 < E[gaussianMdCount]` and `gaussianMdCount` does NOT follow `Bin(1, δ^{C(4, 2)})`.
-/
theorem erratum_l491_gaussian_disproof :
    let δ : ℝ := 1 / 1000
    let pδ6 : I := ⟨δ ^ (Nat.choose 4 2), pow_nonneg (by norm_num) _,
      pow_le_one₀ (by norm_num) (by norm_num)⟩
    (∀ t : Fin 4, HasLaw (fun ω ↦ (gaussianMdChannel t ω).vec)
      (properComplexGaussianMeasure 0 ((((10 : ℝ) ^ 7 : ℝ) : ℂ) • 1)) gaussianMdMeasure) ∧
    (∀ i j : Fin 4, i ≠ j → HasLaw (fun ω ↦ (gaussianMdChannel i ω - gaussianMdChannel j ω).vec)
      (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) gaussianMdMeasure) ∧
    (∀ i j : Fin 4, i ≠ j →
      gaussianMdMeasure.real {ω | max (‖gaussianMdChannel i ω‖ ^ 2) (‖gaussianMdChannel j ω‖ ^ 2) <
        ‖gaussianMdChannel i ω - gaussianMdChannel j ω‖ ^ 2} < δ) ∧
    δ ^ (Nat.choose 4 2) * (1 : ℕ) < ∫ ω, (gaussianMdCount ω : ℝ) ∂gaussianMdMeasure ∧
    ¬ HasLaw gaussianMdCount (binomial 1 pδ6) gaussianMdMeasure := by
  dsimp only
  have hlaws := gaussianMdChannel_laws
  have hpair : ∀ i j : Fin 4, i ≠ j →
      gaussianMdMeasure.real {ω | max (‖gaussianMdChannel i ω‖ ^ 2) (‖gaussianMdChannel j ω‖ ^ 2) <
        ‖gaussianMdChannel i ω - gaussianMdChannel j ω‖ ^ 2} < 1 / 1000 :=
    fun i j hij ↦ prop1_valid_path_false_rejection_lt zero_lt_one zero_lt_one
      (by positivity) (by positivity) (by norm_num) ⟨by norm_num, by norm_num⟩
      (hlaws.1 i) (hlaws.1 j) (hlaws.2 i j hij) gaussianMd_equ36_ratio
  let box : Set GaussianMdSpace := Set.pi Set.univ gaussianMdSide
  have hbox_sub : box ⊆ gaussianMdFailSet := by
    intro ω hω
    refine ⟨0, 1, by decide, ?_⟩
    have h0r : ω (Sum.inl 0) ∈ Icc (2 : ℝ) (5 / 2) := hω (Sum.inl 0) (Set.mem_univ _)
    have h1r : ω (Sum.inl 1) ∈ Icc (-5 / 2 : ℝ) (-2) := hω (Sum.inl 1) (Set.mem_univ _)
    have h0i : ω (Sum.inr 0) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := hω (Sum.inr 0) (Set.mem_univ _)
    have h1i : ω (Sum.inr 1) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := hω (Sum.inr 1) (Set.mem_univ _)
    have h4r : ω (Sum.inl 4) ∈ Icc (-1 / 10000 : ℝ) (1 / 10000) := hω (Sum.inl 4) (Set.mem_univ _)
    have h4i : ω (Sum.inr 4) ∈ Icc (-1 / 10000 : ℝ) (1 / 10000) := hω (Sum.inr 4) (Set.mem_univ _)
    have h4sq : ω (Sum.inl 4) ^ 2 + ω (Sum.inr 4) ^ 2 ≤ 2 / 10 ^ 8 := by
      nlinarith [h4r.1, h4r.2, h4i.1, h4i.2]
    have h0sq : ω (Sum.inl (0 : Fin 4).castSucc) ^ 2 + ω (Sum.inr (0 : Fin 4).castSucc) ^ 2 ≤
        13 / 2 := by
      change ω (Sum.inl 0) ^ 2 + ω (Sum.inr 0) ^ 2 ≤ 13 / 2; nlinarith [h0r.1, h0r.2, h0i.1, h0i.2]
    have h1sq : ω (Sum.inl (1 : Fin 4).castSucc) ^ 2 + ω (Sum.inr (1 : Fin 4).castSucc) ^ 2 ≤
        13 / 2 := by
      change ω (Sum.inl 1) ^ 2 + ω (Sum.inr 1) ^ 2 ≤ 13 / 2; nlinarith [h1r.1, h1r.2, h1i.1, h1i.2]
    have hDiff01 : (8 : ℝ) ≤ ‖gaussianMdChannel 0 ω - gaussianMdChannel 1 ω‖ ^ 2 := by
      rw [norm_sq_fin_one_mat, Matrix.sub_apply, gaussianMdChannel_apply, gaussianMdChannel_apply]
      have hre : (((√((10 : ℝ) ^ 7 - 1) : ℂ) * gaussianMdBaseVec ω 4 +
            gaussianMdBaseVec ω (0 : Fin 4).castSucc) -
          ((√((10 : ℝ) ^ 7 - 1) : ℂ) * gaussianMdBaseVec ω 4 +
            gaussianMdBaseVec ω (1 : Fin 4).castSucc)).re =
          √(1 / 2 : ℝ) * (ω (Sum.inl 0) - ω (Sum.inl 1)) := by
        rw [Complex.sub_re, Complex.add_re, Complex.add_re,
          (gaussianMdBaseVec_re_im ω (0 : Fin 4).castSucc).1,
          (gaussianMdBaseVec_re_im ω (1 : Fin 4).castSucc).1]
        change _ + √(1 / 2 : ℝ) * ω (Sum.inl 0) - (_ + √(1 / 2 : ℝ) * ω (Sum.inl 1)) = _; ring
      have hre_sq : (8 : ℝ) ≤ (√(1 / 2 : ℝ) * (ω (Sum.inl 0) - ω (Sum.inl 1))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [h0r.1, h1r.2]
      rw [hre]; exact hre_sq.trans (le_add_of_nonneg_right (sq_nonneg _))
    exact (max_le (gaussianMdChannel_norm_sq_le h4sq h0sq)
      (gaussianMdChannel_norm_sq_le h4sq h1sq)).trans (by linarith [hDiff01])
  have hb0r : (1 / 330 : ℝ) ≤ (gaussianReal 0 1).real (Icc (2 : ℝ) (5 / 2)) := by
    linarith [measureReal_gaussianReal_Icc_box (a := 2) (b := 5 / 2) (by norm_num)]
  have hb1r : (1 / 330 : ℝ) ≤ (gaussianReal 0 1).real (Icc (-5 / 2 : ℝ) (-2)) := by
    linarith [measureReal_gaussianReal_Icc_box (a := -5 / 2) (b := -2) (by norm_num)]
  have hb0i : (1 / 4 : ℝ) ≤ (gaussianReal 0 1).real (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    linarith [measureReal_gaussianReal_Icc_quarter (a := -1 / 2) (b := 1 / 2) (by norm_num)]
  have hb4 : (1 / 20000 : ℝ) ≤ (gaussianReal 0 1).real (Icc (-1 / 10000 : ℝ) (1 / 10000)) := by
    linarith [measureReal_gaussianReal_Icc_quarter (a := -1 / 10000) (b := 1 / 10000) (by norm_num)]
  have hbox_prob : (1 / 1000 : ℝ) ^ (Nat.choose 4 2) < gaussianMdMeasure.real box := by
    rw [Measure.real_def, gaussianMdMeasure_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [← Measure.real_def]
    simp only [Fintype.prod_sum_type, Fin.prod_univ_five, Fin.isValue, gaussianMdSide,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      probReal_univ, mul_one]
    exact lt_of_lt_of_le (by norm_num [Nat.choose]) (mul_le_mul
      (mul_le_mul (mul_le_mul hb0r hb1r (by norm_num) measureReal_nonneg)
        hb4 (by norm_num) (by positivity))
      (mul_le_mul (mul_le_mul hb0i hb0i (by norm_num) measureReal_nonneg)
        hb4 (by norm_num) (by positivity))
      (by norm_num) (by positivity))
  have hexp_lt : (1 / 1000 : ℝ) ^ (Nat.choose 4 2) * (1 : ℕ) <
      ∫ ω, (gaussianMdCount ω : ℝ) ∂gaussianMdMeasure := by
    rw [gaussianMdCount_cast_eq_indicator, integral_indicator_one gaussianMdFailSet_measurable,
      Nat.cast_one, mul_one]
    exact hbox_prob.trans_le (measureReal_mono hbox_sub)
  refine ⟨hlaws.1, hlaws.2, hpair, hexp_lt, fun hbin ↦ ?_⟩
  have heq := integral_of_hasLaw_binomial
    ((HasLaw.mk measurable_from_top.aemeasurable rfl).fun_comp hbin :
      HasLaw (fun ω ↦ (gaussianMdCount ω : ℝ))
        ((binomial 1 ⟨(1 / 1000 : ℝ) ^ (Nat.choose 4 2), pow_nonneg (by norm_num) _,
          pow_le_one₀ (by norm_num) (by norm_num)⟩).map (Nat.cast : ℕ → ℝ))
        gaussianMdMeasure)
  dsimp only at heq; linarith

/-- Elementary finite-space counterexample to `main.tex:491`: if `m ≥ 2` independent pairs on
each of `K ≥ 1` valid paths each fail with probability `p ∈ (δ^m, δ)` (`0 < δ < 1`), then
the per-user missed-detection probability `1 - (1 - p)^m` strictly exceeds `δ^m`, so
`E[L~_md] = (1 - (1 - p)^m) * K > δ^m * K` and `L~_md` is not `Bin(K, δ^m)`. -/
theorem erratum_l491_independent_pair_disproof {K m : ℕ} (hK : 1 ≤ K) (hm : 2 ≤ m)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp_lo : δ ^ m < p) (hp_hi : p < δ) :
    let q : I := ⟨1 - (1 - p) ^ m,
      sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith [hp_lo, pow_pos hδ0 m])),
      by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) m]⟩
    let q0 : I := ⟨δ ^ m, (pow_pos hδ0 m).le, (pow_lt_one₀ hδ0.le hδ1 (by omega)).le⟩
    δ ^ m * K < ∫ x, (x : ℝ) ∂(binomial K q) ∧ ¬ HasLaw id (binomial K q0) (binomial K q) := by
  dsimp only
  let q : I := ⟨1 - (1 - p) ^ m,
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith [hp_lo, pow_pos hδ0 m])),
    by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) m]⟩
  let q0 : I := ⟨δ ^ m, (pow_pos hδ0 m).le, (pow_lt_one₀ hδ0.le hδ1 (by omega)).le⟩
  have hp0 : 0 < p := (pow_pos hδ0 m).trans hp_lo
  have hpow : (1 - p) ^ m ≤ (1 - p) ^ 1 :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hq_gt : δ ^ m < 1 - (1 - p) ^ m := by linarith [pow_one (1 - p)]
  have hint : ∫ x : ℕ, (x : ℝ) ∂(binomial K q) = (1 - (1 - p) ^ m) * K :=
    integral_of_hasLaw_binomial (⟨measurable_from_top.aemeasurable, rfl⟩ :
      HasLaw (fun x : ℕ ↦ (x : ℝ)) ((binomial K q).map (Nat.cast : ℕ → ℝ)) (binomial K q))
  refine ⟨by rw [hint]; exact mul_lt_mul_of_pos_right hq_gt (by exact_mod_cast hK), fun hfalse ↦ ?_⟩
  have hlaw0 : HasLaw (fun x : ℕ ↦ (x : ℝ)) ((binomial K q0).map (Nat.cast : ℕ → ℝ))
      (binomial K q) := (HasLaw.mk measurable_from_top.aemeasurable rfl).fun_comp hfalse
  have hint0 := integral_of_hasLaw_binomial hlaw0
  rw [hint] at hint0
  change (1 - (1 - p) ^ m) * (K : ℝ) = δ ^ m * (K : ℝ) at hint0
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  nlinarith

/-! #### 1B. Sharp Union-Bound Repair & Independent-Pair Binomial Repair (`equ-54`, `l. 493`) -/

/-- General finite union bound on `.real` probabilities. -/
theorem pairwise_union_bound {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (A : ι → Set Ω) (δ : ℝ) (hA : ∀ i ∈ s, P.real (A i) ≤ δ) :
    P.real (⋃ i ∈ s, A i) ≤ (s.card : ℝ) * δ :=
  (measureReal_biUnion_finset_le s A).trans
    (by simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hA)

/-- Strict union bound on `.real` probabilities when the index `Finset` is nonempty. -/
theorem pairwise_union_bound_lt {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) (A : ι → Set Ω) (δ : ℝ)
    (hA : ∀ i ∈ s, P.real (A i) < δ) :
    P.real (⋃ i ∈ s, A i) < (s.card : ℝ) * δ :=
  (measureReal_biUnion_finset_le s A).trans_lt
    (by simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty hs hA)

private theorem exists_ne_pair_eq_biUnion {Ω : Type*} {Tp : ℕ}
    (fail : Fin Tp → Fin Tp → Set Ω) (hsym : ∀ i j, fail j i = fail i j) :
    {ω | ∃ i j : Fin Tp, i ≠ j ∧ ω ∈ fail i j} =
      ⋃ ij ∈ (Finset.univ : Finset {ij : Fin Tp × Fin Tp // ij.1 < ij.2}),
        fail ij.1.1 ij.1.2 := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  refine ⟨?_, fun ⟨⟨⟨i, j⟩, hij⟩, h⟩ ↦ ⟨i, j, hij.ne, h⟩⟩
  rintro ⟨i, j, hij, h⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨⟨(i, j), hlt⟩, h⟩
  · exact ⟨⟨(j, i), hgt⟩, by rwa [hsym]⟩

/-- **Sharp Union-Bound Repair for Single-Path Missed Detection (`equ-54`):**
if a valid `Tp`-stage path fails on symmetric pairwise events `fail i j = fail j i` with each
unordered pair `(i, j)` (`i < j`) failing with probability `≤ δ`, then the path missed-detection
probability is at most `Tp.choose 2 * δ`. -/
theorem validPath_falseRejection_union_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Tp : ℕ} (fail : Fin Tp → Fin Tp → Set Ω)
    (hsym : ∀ i j, fail j i = fail i j) (δ : ℝ)
    (hpair : ∀ i j : Fin Tp, i < j → P.real (fail i j) ≤ δ) :
    P.real {ω | ∃ i j : Fin Tp, i ≠ j ∧ ω ∈ fail i j} ≤ (Tp.choose 2 : ℝ) * δ := by
  rw [exists_ne_pair_eq_biUnion fail hsym]
  simpa [Finset.card_univ, card_strictPairsSubtype_eq_choose] using
    pairwise_union_bound (Finset.univ : Finset {ij : Fin Tp × Fin Tp // ij.1 < ij.2})
      (fun ij ↦ fail ij.1.1 ij.1.2) δ fun ij _ ↦ hpair ij.1.1 ij.1.2 ij.2

/-- **Sharp Union-Bound Repair via Proposition 1 (`prop1_valid_path_false_rejection_lt`):**
when every distinct pair `(H i, H j)` along a valid `Tp`-stage path (`2 ≤ Tp`) satisfies Eq. (36)
with `δ ∈ (0, 2)`, the probability that at least one pair fails Eq. (34) is strictly less than
`Tp.choose 2 * δ`. -/
theorem validPath_falseRejection_union_lt_of_prop1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Tp S M : ℕ} (hTp : 2 ≤ Tp) (hS : 0 < S) (hM : 0 < M)
    (H : Fin Tp → Ω → Matrix (Fin S) (Fin M) ℂ)
    (σ₁Sq : Fin Tp → ℝ) (hσ₁ : ∀ t, 0 < σ₁Sq t)
    (σSq : Fin Tp → Fin Tp → ℝ) (hσ : ∀ i j, i < j → 0 < σSq i j)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 2)
    (hH : ∀ t, HasLaw (fun ω ↦ (H t ω).vec)
      (properComplexGaussianMeasure 0 ((σ₁Sq t : ℂ) • 1)) P)
    (hDiff : ∀ i j, i < j → HasLaw (fun ω ↦ (H i ω - H j ω).vec)
      (properComplexGaussianMeasure 0 ((σSq i j : ℂ) • 1)) P)
    (hRatio : ∀ i j, i < j →
      σSq i j / max (σ₁Sq i) (σ₁Sq j) <
        (chiSquaredMeasure (2 * S * M)).quantile (δ / 2) /
          (chiSquaredMeasure (2 * S * M)).quantile (1 - δ / 2)) :
    P.real {ω | ∃ i j : Fin Tp, i ≠ j ∧
      max (‖H i ω‖ ^ 2) (‖H j ω‖ ^ 2) < ‖H i ω - H j ω‖ ^ 2} < (Tp.choose 2 : ℝ) * δ := by
  let fail (i j : Fin Tp) : Set Ω :=
    {ω | max (‖H i ω‖ ^ 2) (‖H j ω‖ ^ 2) < ‖H i ω - H j ω‖ ^ 2}
  have hsym : ∀ i j, fail j i = fail i j := fun i j ↦ by
    ext ω; simp only [fail, Set.mem_ofPred_eq, max_comm, norm_sub_rev]
  have hne : (Finset.univ : Finset {ij : Fin Tp × Fin Tp // ij.1 < ij.2}).Nonempty :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩, Finset.mem_univ _⟩
  change P.real {ω | ∃ i j : Fin Tp, i ≠ j ∧ ω ∈ fail i j} < (Tp.choose 2 : ℝ) * δ
  rw [exists_ne_pair_eq_biUnion fail hsym]
  simpa [Finset.card_univ, card_strictPairsSubtype_eq_choose] using
    pairwise_union_bound_lt hne (fun ij ↦ fail ij.1.1 ij.1.2) δ fun ij _ ↦
      prop1_valid_path_false_rejection_lt hS hM (hσ₁ ij.1.1) (hσ₁ ij.1.2)
        (hσ ij.1.1 ij.1.2 ij.2) hδ (hH ij.1.1) (hH ij.1.2)
        (hDiff ij.1.1 ij.1.2 ij.2) (hRatio ij.1.1 ij.1.2 ij.2)

/-- **Multi-User Missed-Detection Expectation Repair (`equ-54`):**
for `Ka` valid users indexed by `ι` (`Fintype.card ι = Ka`), if each user suffers missed detection
with probability `≤ Tp.choose 2 * δ`, then `E[L~_md] ≤ Ka * Tp.choose 2 * δ`. -/
theorem equ54_expected_missedDetection_union_repair
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {Ka Tp : ℕ} (hCard : Fintype.card ι = Ka) (mdEvent : ι → Set Ω)
    (hMeas : ∀ γ, MeasurableSet (mdEvent γ)) (δ : ℝ)
    (hUser : ∀ γ, P.real (mdEvent γ) ≤ (Tp.choose 2 : ℝ) * δ)
    {LtildeMd : Ω → ℕ}
    (hLmd : ∀ ω, (LtildeMd ω : ℝ) ≤ ∑ γ : ι, (mdEvent γ).indicator (fun _ ↦ (1 : ℝ)) ω)
    (hInt : Integrable (fun ω ↦ (LtildeMd ω : ℝ)) P) :
    ∫ ω, (LtildeMd ω : ℝ) ∂P ≤ (Ka : ℝ) * (Tp.choose 2 : ℝ) * δ := by
  calc ∫ ω, (LtildeMd ω : ℝ) ∂P
      ≤ ∫ ω, ∑ γ : ι, (mdEvent γ).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
        integral_mono hInt
          (integrable_finsetSum _ fun γ _ ↦ (integrable_const (1 : ℝ)).indicator (hMeas γ)) hLmd
    _ = ∑ γ : ι, P.real (mdEvent γ) := by
        rw [integral_finsetSum _ fun γ _ ↦ (integrable_const (1 : ℝ)).indicator (hMeas γ)]
        exact Finset.sum_congr rfl fun γ _ ↦ integral_indicator_one (hMeas γ)
    _ ≤ ∑ _γ : ι, (Tp.choose 2 : ℝ) * δ := Finset.sum_le_sum fun γ _ ↦ hUser γ
    _ = (Ka : ℝ) * (Tp.choose 2 : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, mul_assoc]

/-- Elementary Bernoulli inequality `1 - (1 - p)^m ≤ m * p` for `0 ≤ p ≤ 1`. -/
theorem one_sub_one_sub_pow_le {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - (1 - p) ^ m ≤ (m : ℝ) * p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := mul_le_mul_of_nonneg_right (by linarith : 1 - m * p ≤ (1 - p) ^ m)
      (sub_nonneg.mpr hp1)
    rw [pow_succ]; push_cast; nlinarith [sq_nonneg p, show 0 ≤ (m : ℝ) * p ^ 2 by positivity]

/-- Independent-pair Binomial repair expectation: if `L~_md ~ Bin(Ka, p_user)`, then
`E[L~_md] = p_user * Ka`, and if `p_user ≤ Tp.choose 2 * δ` (for instance `1 - (1 - p)^C(Tp, 2)`),
then `E[L~_md] ≤ Ka * Tp.choose 2 * δ`. -/
theorem equ54_expected_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ka Tp : ℕ} {p_user : I} {δ : ℝ} {LtildeMd : Ω → ℕ}
    (hLaw : HasLaw LtildeMd (binomial Ka p_user) P)
    (hp : (p_user : ℝ) ≤ (Tp.choose 2 : ℝ) * δ) :
    ∫ ω, (LtildeMd ω : ℝ) ∂P = (p_user : ℝ) * Ka ∧
      ∫ ω, (LtildeMd ω : ℝ) ∂P ≤ (Ka : ℝ) * (Tp.choose 2 : ℝ) * δ := by
  have hexp := integral_of_hasLaw_binomial
    ((HasLaw.mk measurable_from_top.aemeasurable rfl).fun_comp hLaw)
  exact ⟨hexp, by
    rw [hexp]
    exact (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg Ka)).trans_eq (by ring)⟩

/-- Markov upper bound for missed-detection probability (`equ-54`, `main.tex:493`):
`P(L~_md ≥ 1) ≤ E[L~_md]`. -/
theorem equ54_missedDetectionProb_le_expected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {LtildeMd : Ω → ℕ} (hInt : Integrable (fun ω ↦ (LtildeMd ω : ℝ)) P) :
    P.real {ω | 1 ≤ LtildeMd ω} ≤ ∫ ω, (LtildeMd ω : ℝ) ∂P :=
  equ55_falseAlarmProb_le_expected hInt

/-- Repaired Markov upper bound for `equ-54`: `P(L~_md ≥ 1) ≤ Ka * C(Tp, 2) * δ` whenever
`L~_md ~ Bin(Ka, p_user)` with `p_user ≤ C(Tp, 2) * δ`. -/
theorem equ54_missedDetectionProb_union_repair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ka Tp : ℕ} {p_user : I} {δ : ℝ} {LtildeMd : Ω → ℕ}
    (hLaw : HasLaw LtildeMd (binomial Ka p_user) P)
    (hp : (p_user : ℝ) ≤ (Tp.choose 2 : ℝ) * δ) :
    P.real {ω | 1 ≤ LtildeMd ω} ≤ (Ka : ℝ) * (Tp.choose 2 : ℝ) * δ := by
  have hLawR : HasLaw (fun ω ↦ (LtildeMd ω : ℝ))
      ((binomial Ka p_user).map (Nat.cast : ℕ → ℝ)) P :=
    (HasLaw.mk measurable_from_top.aemeasurable rfl).fun_comp hLaw
  exact (equ54_missedDetectionProb_le_expected
    (hLawR.integrable_comp (f := (id : ℝ → ℝ)) (integrable_map_cast_binomial id))).trans
    (equ54_expected_of_hasLaw_binomial hLaw hp).2

/-- Exact Binomial tail identity for missed-detection probability: when `L~_md ~ Bin(Ka, p_user)`,
`P(L~_md ≥ 1) = 1 - (1 - p_user)^{Ka}` (`binomial_real_zero`). -/
theorem equ54_missedDetectionProb_eq_binomial_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ka : ℕ} {p_user : I} {LtildeMd : Ω → ℕ}
    (hLaw : HasLaw LtildeMd (binomial Ka p_user) P) :
    P.real {ω | 1 ≤ LtildeMd ω} = 1 - (1 - (p_user : ℝ)) ^ Ka := by
  rw [hLaw.measureReal_eq (p := (1 ≤ ·)) measurableSet_Ici,
    show {x : ℕ | 1 ≤ x} = ({0} : Set ℕ)ᶜ by ext x; simp; omega,
    measureReal_compl (measurableSet_singleton 0), probReal_univ, binomial_real_zero]

/-! #### 1C. Joint Non-Vacuity Witness for Section 5.2 -/

/-- **Joint Non-Vacuity of Section 5.2:**
Constructs a single explicit probability space `(Ω, P)` simultaneously realizing:
1. Scheme 1 (`table1TreeParams`, `K = 10, Tp = 4`) `equ-52` and `l. 503` expected complexity;
2. The `T_p = 4, S = 1, M = 1, δ = 1/1000` proper complex Gaussian path satisfying Proposition 1
   (`equ-35`/`equ-36`), its sharp union-bound repair `P(MD) < 6/1000`, AND the `l. 491`
   counterexample `δ^6 < E[L~_md]` and `¬ Bin(1, δ^6)`;
3. Independent-pair `Bin(10, p_user)` repair (`p_user = 1 - (1 - 1/2000)^6 ≤ 6/1000`) with exact
   expectation `10 * p_user`, repaired `equ-54` Markov bound `P(MD) ≤ 60/1000`, exact tail
   `1 - (1 - p_user)^10`, and `equ-55` Markov bound. -/
theorem sec5_2_joint_nonvacuity :
    let p₁ := treeCodeParityLen table1TreeParams
    let p_pair : ℝ := 1 / 2000
    let p_user : I := ⟨1 - (1 - p_pair) ^ 6,
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
      by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 - p_pair) 6]⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (L : ℕ → Ω → ℕ) (H : Fin 4 → Ω → Matrix (Fin 1) (Fin 1) ℂ)
      (LmdGauss LmdBinom : Ω → ℕ),
      (∀ j, 1 ≤ j → j ≤ 4 → ∫ ω, (L j ω : ℝ) ∂P = expectedTreeErrPaths 10 p₁ j) ∧
      (∫ ω, (treeComplexityOf 10 4 (fun j ↦ L j ω) : ℝ) ∂P = 8175 / 64) ∧
      (∀ i j : Fin 4, i ≠ j →
        P.real {ω | max (‖H i ω‖ ^ 2) (‖H j ω‖ ^ 2) < ‖H i ω - H j ω‖ ^ 2} < 1 / 1000) ∧
      (P.real {ω | ∃ i j : Fin 4, i ≠ j ∧
        max (‖H i ω‖ ^ 2) (‖H j ω‖ ^ 2) < ‖H i ω - H j ω‖ ^ 2} <
          (4 : ℕ).choose 2 * (1 / 1000 : ℝ)) ∧
      ((1 / 1000 : ℝ) ^ (Nat.choose 4 2) * (1 : ℕ) < ∫ ω, (LmdGauss ω : ℝ) ∂P) ∧
      HasLaw LmdBinom (binomial 10 p_user) P ∧
      P.real {ω | 1 ≤ LmdBinom ω} ≤ (10 : ℝ) * (4 : ℕ).choose 2 * (1 / 1000 : ℝ) ∧
      P.real {ω | 1 ≤ LmdBinom ω} = 1 - (1 - (p_user : ℝ)) ^ 10 := by
  dsimp only
  let p₁ := treeCodeParityLen table1TreeParams
  let p_pair : ℝ := 1 / 2000
  let p_user : I := ⟨1 - (1 - p_pair) ^ 6,
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
    by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 - p_pair) 6]⟩
  let Ω := TreeDecodeSpace 10 4 p₁ × (GaussianMdSpace × ℕ)
  let P : Measure Ω :=
    (treeDecodeMeasure 10 4 p₁).prod (gaussianMdMeasure.prod (binomial 10 p_user))
  have hmp₁ : MeasurePreserving (Prod.fst : Ω → TreeDecodeSpace 10 4 p₁) P
      (treeDecodeMeasure 10 4 p₁) := measurePreserving_fst
  have hmp₂ : MeasurePreserving (fun ω : Ω ↦ ω.2.1) P gaussianMdMeasure :=
    measurePreserving_fst.comp measurePreserving_snd
  have hLawB : HasLaw (fun ω : Ω ↦ ω.2.2) (binomial 10 p_user) P :=
    (measurePreserving_snd.comp measurePreserving_snd).hasLaw
  have hG := erratum_l491_gaussian_disproof
  refine ⟨Ω, inferInstance, P, inferInstance,
    (fun j ω ↦ treeDecodeErrPaths (by decide : 0 < 10) j ω.1),
    (fun t ω ↦ gaussianMdChannel t ω.2.1), (fun ω ↦ gaussianMdCount ω.2.1), (fun ω ↦ ω.2.2),
    ?_, ?_, ?_, ?_, ?_, hLawB, ?_, equ54_missedDetectionProb_eq_binomial_tail hLawB⟩
  · intro j hj1 hj4
    have heq := hmp₁.hasLaw.integral_comp
      (f := fun ω₁ ↦ (treeDecodeErrPaths (by decide : 0 < 10) j ω₁ : ℝ))
      (Integrable.of_finite (μ := treeDecodeMeasure 10 4 p₁)).aestronglyMeasurable
    dsimp only [Function.comp_def] at heq
    rw [heq]; exact treeDecodeMeasure_expected_errPaths (by decide : 0 < 10) p₁ j hj1 hj4
  · have heq := hmp₁.hasLaw.integral_comp
      (f := fun ω₁ ↦
        (treeComplexityOf 10 4 (fun j ↦ treeDecodeErrPaths (by decide : 0 < 10) j ω₁) : ℝ))
      (Integrable.of_finite (μ := treeDecodeMeasure 10 4 p₁)).aestronglyMeasurable
    dsimp only [Function.comp_def] at heq
    rw [heq, l503_expected_treeComplexity_eq (by decide : 0 < 10) (by decide : 2 ≤ 4) p₁]
    exact expectedTreeErrPaths_scheme1.2.2.2.2
  · intro i j hij
    exact prop1_valid_path_false_rejection_lt zero_lt_one zero_lt_one (by positivity)
      (by positivity) (by norm_num) ⟨by norm_num, by norm_num⟩
      ((hG.1 i).comp hmp₂.hasLaw) ((hG.1 j).comp hmp₂.hasLaw)
      ((hG.2.1 i j hij).comp hmp₂.hasLaw) gaussianMd_equ36_ratio
  · have hU := validPath_falseRejection_union_lt_of_prop1 (by decide : 2 ≤ 4) zero_lt_one
      zero_lt_one gaussianMdChannel (fun _ ↦ (10 : ℝ) ^ 7) (fun _ ↦ by positivity)
      (fun _ _ ↦ (2 : ℝ)) (fun _ _ _ ↦ by norm_num) ⟨by norm_num, by norm_num⟩ hG.1
      (fun a b hab ↦ hG.2.1 a b hab.ne) (fun _ _ _ ↦ gaussianMd_equ36_ratio)
    have hm : NullMeasurableSet {ω | ∃ i j : Fin 4, i ≠ j ∧
        max (‖gaussianMdChannel i ω‖ ^ 2) (‖gaussianMdChannel j ω‖ ^ 2) <
          ‖gaussianMdChannel i ω - gaussianMdChannel j ω‖ ^ 2} gaussianMdMeasure :=
      (gaussianMd_exists_pair_measurableSet (· < ·)
        fun hf hg ↦ measurableSet_lt hf hg).nullMeasurableSet
    dsimp only
    change P.real ((fun ω : Ω ↦ ω.2.1) ⁻¹' {ω₂ | ∃ i j : Fin 4, i ≠ j ∧
      max (‖gaussianMdChannel i ω₂‖ ^ 2) (‖gaussianMdChannel j ω₂‖ ^ 2) <
        ‖gaussianMdChannel i ω₂ - gaussianMdChannel j ω₂‖ ^ 2}) < _
    rwa [hmp₂.measureReal_preimage hm]
  · have heq := hmp₂.hasLaw.integral_comp (f := fun ω₂ ↦ (gaussianMdCount ω₂ : ℝ))
      gaussianMdCount_integrable.aestronglyMeasurable
    dsimp only [Function.comp_def] at heq
    rw [heq]; exact hG.2.2.2.1
  · have hle := one_sub_one_sub_pow_le (p := p_pair) (by norm_num) (by norm_num) 6
    have hc : ((4 : ℕ).choose 2 : ℝ) = 6 := by norm_num [Nat.choose]
    exact equ54_missedDetectionProb_union_repair hLawB (by
      rw [hc]; change 1 - (1 - p_pair) ^ 6 ≤ 6 * (1 / 1000 : ℝ); linarith)

end Papers.arxiv_2405_11883

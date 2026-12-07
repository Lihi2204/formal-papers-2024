module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Wan, Wenyi Zhang, "Approaching Maximum
   Likelihood Decoding Performance via Reshuffling ORBGRAND", arXiv:2401.15946 (v3),
   https://arxiv.org/abs/2401.15946v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2401_15946.ReshuffledQuerying

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

This module establishes intended-domain non-vacuity and strict-improvement witnesses on a
non-degenerate 2-bit BPSK-AWGN channel (`n = 2`, `σ = 1`, uniform codeword prior), together with
compiling counterexamples documenting the index-ordering discrepancies in `arXiv:2401.15946v3`
Section III.C (`\label{3.2}`, `.tex:363`) and Equation (8) (`\label{eq:m_ij}`, `.tex:448-455`).

## Main declarations

* `Papers.arxiv_2401_15946.nonvacuous_n2_bpsk_awgn_witness`: Intended-domain witness verifying
  measurability, ORB-type closure, expected-posterior monotonicity, expected-query reduction,
  lower-triangular matrix dominance, and non-negative excess queries on `n = 2`, `σ = 1`.
* `Papers.arxiv_2401_15946.strict_reshuffling_witness_n2_bpsk_awgn`: Non-degenerate 2-bit
  BPSK-AWGN witness where RS-ORBGRAND strictly reduces expected queries `Q(π_RS) < Q(π_base)` and
  strictly flips `ℛ_{2, 3}(π_base) < ℛ_{3, 2}(π_base)` to `ℛ_{3, 2}(π_rs) < ℛ_{2, 3}(π_rs)`.
* `Papers.arxiv_2401_15946.literalExcessMatrix`,
  `Papers.arxiv_2401_15946.literalExcessMatrix_symmetric`, and
  `Papers.arxiv_2401_15946.literalExcessMatrix_symmetric_counterexample`: Formalization and
  counterexample for the literal `i > j` branch of Equation (8).
* `Papers.arxiv_2401_15946.leftComposition_not_antitone_counterexample`: Counterexample showing
  that literal left-composition `π = π̃ ∘ π_base` (`.tex:363`) fails `Antitone (expectedPosterior)`
  on `n = 2`, `σ = 1`, whereas right-composition `rsOrbgrandPolicy` succeeds.

## Source correspondence

* Section III.C, Proposition 2, and Equation (8) of Li Wan and Wenyi Zhang, *Approaching Maximum
  Likelihood Decoding Performance via Reshuffling ORBGRAND*, `arXiv:2401.15946v3`.

## Formalization Notes

* Documents and proves genuine-carrier counterexamples for Erratum 1 (`\label{eq:m_ij}` `i > j`
  index swap) and Erratum 3 (`\label{3.2}` left-vs-right composition); see
  `README.md#formalization-notes` (Erratum 2 is proved in
  `Papers.arxiv_2401_15946.literalEq2_not_antitone_counterexample`).
-/

public section

namespace Papers.arxiv_2401_15946

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Non-vacuity witness on a genuine non-degenerate 2-bit BPSK-AWGN channel (`n = 2`, `σ = 1`,
uniform codeword prior): ORBGRAND, RS-ORBGRAND, and SGRAND are measurable, RS-ORBGRAND is of
ORB-type with monotonically non-increasing `𝔼_Y[S_t]`, `Q(RS-ORBGRAND) ≤ Q(ORBGRAND)`,
`ℛ_{j,i} ≤ ℛ_{i,j}` for `i < j`, and `0 ≤ Q(RS-ORBGRAND) - Q(SGRAND)`. -/
theorem nonvacuous_n2_bpsk_awgn_witness :
    let prior := PMF.uniformFintype (Fin 2 → ZMod 2)
    let e := defaultPatternTable 2
    let π_orb := orbgrandPolicy 1 e
    let π_rs := rsOrbgrandPolicy prior 1 e π_orb
    let π_sg := sgrandPolicy 1 e
    IsMeasurablePolicy π_rs ∧
    IsORBType 1 π_rs ∧
    Antitone (expectedPosterior prior 1 e π_rs) ∧
    expectedQueries prior 1 e π_rs ≤ expectedQueries prior 1 e π_orb ∧
    (∀ i j : Fin (2 ^ 2), i < j →
      excessMatrix prior 1 e π_rs j i ≤ excessMatrix prior 1 e π_rs i j) ∧
    0 ≤ expectedQueries prior 1 e π_rs - expectedQueries prior 1 e π_sg := by
  intro prior e π_orb π_rs π_sg
  have horb_meas : IsMeasurablePolicy π_orb := isMeasurablePolicy_orbgrandPolicy 1 e
  have hrs_meas : IsMeasurablePolicy π_rs :=
    isMeasurablePolicy_rsOrbgrandPolicy prior 1 e horb_meas
  have hsg_meas : IsMeasurablePolicy π_sg := isMeasurablePolicy_sgrandPolicy 1 e
  refine ⟨hrs_meas,
    (isORBType_orbgrandPolicy 1 e).rsOrbgrand prior 1 e,
    antitone_expectedPosterior_rsOrbgrand prior 1 e π_orb,
    expectedQueries_rsOrbgrand_le prior zero_lt_one e horb_meas,
    fun i j hij ↦ excessMatrix_rsOrbgrand_lower_le_upper prior zero_lt_one e horb_meas hij,
    excessQueries_nonneg zero_lt_one e hrs_meas hsg_meas (isSGRANDOrdered_sgrandPolicy 1 e)⟩

/-- Literal Equation (8) (`\label{eq:m_ij}`, `.tex:448-453`) before repairing the `i > j`
index swap (see `README.md#formalization-notes`): `ℛ^{lit}_{j, i}` uses
`𝔼_Y[(S_j - S_i) 1(S_i < S_j)]` for `i < j`,
`0` on the diagonal, and `𝔼_Y[(S_i - S_j) 1(S_j < S_i)]` for `i > j`. -/
noncomputable def literalExcessMatrix {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.of fun j i : Fin (2 ^ n) ↦
    if i < j then
      ∫ y, (if posteriorQueryProb prior σ e π y i < posteriorQueryProb prior σ e π y j then
        posteriorQueryProb prior σ e π y j - posteriorQueryProb prior σ e π y i else 0)
        ∂outputMeasure prior σ
    else if j < i then
      ∫ y, (if posteriorQueryProb prior σ e π y j < posteriorQueryProb prior σ e π y i then
        posteriorQueryProb prior σ e π y i - posteriorQueryProb prior σ e π y j else 0)
        ∂outputMeasure prior σ
    else 0

/-- Literal Equation (8) is unconditionally symmetric:
`ℛ^{lit}_{j, i} = ℛ^{lit}_{i, j}` for all `i, j`. -/
theorem literalExcessMatrix_symmetric {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) (i j : Fin (2 ^ n)) :
    literalExcessMatrix prior σ e π j i = literalExcessMatrix prior σ e π i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [literalExcessMatrix, hij, not_lt.mpr (le_of_lt hij)]
  · rfl
  · simp [literalExcessMatrix, hji, not_lt.mpr (le_of_lt hji)]

private theorem integral_pos_of_nonneg_of_pos_on_asym_box2
    {g : (Fin 2 → ℝ) → ℝ}
    (hg_int : Integrable g (outputMeasure (PMF.uniformFintype (Fin 2 → ZMod 2)) 1))
    (hg_nonneg : ∀ y, 0 ≤ g y)
    (hg_pos : ∀ y ∈ Set.pi Set.univ
      (fun i : Fin 2 ↦ if i = 0 then Set.Ioo (1 : ℝ) 2 else Set.Ioo (3 : ℝ) 4), 0 < g y) :
    0 < ∫ y, g y ∂outputMeasure (PMF.uniformFintype (Fin 2 → ZMod 2)) 1 := by
  let prior := PMF.uniformFintype (Fin 2 → ZMod 2)
  let I : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Ioo (1 : ℝ) 2 else Set.Ioo (3 : ℝ) 4
  let U : Set (Fin 2 → ℝ) := Set.pi Set.univ I
  have hU_meas : MeasurableSet U :=
    MeasurableSet.univ_pi fun i ↦ by dsimp [I]; split_ifs <;> exact measurableSet_Ioo
  have h_vol : ∀ i : Fin 2, volume (I i) ≠ 0 := by
    intro i
    fin_cases i <;> simp [I, Real.volume_Ioo]; norm_num
  have h_gauss : ∀ i : Fin 2, gaussianReal (bpsk 0) (awgnVariance 1) (I i) ≠ 0 := fun i ↦
    mt (fun h0 ↦ gaussianReal_absolutelyContinuous' (bpsk 0)
      (awgnVariance_ne_zero zero_lt_one) h0) (h_vol i)
  have h_awgn : awgnVecMeasure 1 0 U ≠ 0 := by
    rw [awgnVecMeasure_def, Measure.pi_pi, Finset.prod_ne_zero_iff]
    intro i _
    exact h_gauss i
  have h_prior0 : 0 < (prior 0).toReal := by
    rw [PMF.uniformFintype_apply]
    norm_num
  have h_out_pos : 0 < outputMeasure prior 1 U := by
    have hsum :
        outputMeasure prior 1 U =
          ∑ w : Fin 2 → ZMod 2, ENNReal.ofReal (prior w).toReal * awgnVecMeasure 1 w U := by
      rw [outputMeasure_def, Measure.sum_apply _ hU_meas, tsum_fintype]
      rfl
    have hle :
        ENNReal.ofReal (prior 0).toReal * awgnVecMeasure 1 0 U ≤ outputMeasure prior 1 U := by
      rw [hsum]
      exact Finset.single_le_sum
        (f := fun w ↦ ENNReal.ofReal (prior w).toReal * awgnVecMeasure 1 w U)
        (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin 2 → ZMod 2))
    refine lt_of_lt_of_le ?_ hle
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h_prior0).ne' h_awgn
  by_contra hnot
  push Not at hnot
  have heq0 : ∫ y, g y ∂outputMeasure prior 1 = 0 :=
    le_antisymm hnot (integral_nonneg hg_nonneg)
  have hae : g =ᵐ[outputMeasure prior 1] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp heq0
  have hsupp0 : outputMeasure prior 1 {y | g y ≠ 0} = 0 := ae_iff.mp hae
  have hU0 : outputMeasure prior 1 U = 0 :=
    le_antisymm ((measure_mono fun y hy ↦ (hg_pos y hy).ne').trans hsupp0.le) zero_le
  exact h_out_pos.ne' hU0

private def revPatternTable2 : PatternTable 2 where
  toFun t := if t = 0 then ![1, 1] else if t = 1 then ![1, 0]
    else if t = 2 then ![0, 1] else ![0, 0]
  invFun v := if v 0 = 0 then (if v 1 = 0 then 3 else 2)
    else (if v 1 = 0 then 1 else 0)
  left_inv := by decide
  right_inv := by decide

private def permRev03 : Equiv.Perm (Fin 4) where
  toFun t := if t = 0 then 3 else if t = 3 then 0 else t
  invFun t := if t = 0 then 3 else if t = 3 then 0 else t
  left_inv := by decide
  right_inv := by decide

private def permRevAll : Equiv.Perm (Fin 4) where
  toFun t := if t = 0 then 3 else if t = 1 then 2 else if t = 2 then 1 else 0
  invFun t := if t = 0 then 3 else if t = 1 then 2 else if t = 2 then 1 else 0
  left_inv := by decide
  right_inv := by decide

private theorem orbgrandPolicy_revPatternTable2_cases (y : Fin 2 → ℝ) :
    orbgrandPolicy 1 revPatternTable2 y = permRev03 ∨
      orbgrandPolicy 1 revPatternTable2 y = permRevAll := by
  have hdef : orbgrandPolicy 1 revPatternTable2 y =
      Tuple.sort (fun k : Fin 4 ↦
        patternReliability (fun i : Fin 2 ↦ (llrRankVec 1 y i : ℝ) + 1)
          (revPatternTable2 k)) := by
    rw [orbgrandPolicy_def, reliabilityPolicy_apply]
    congr 1; ext k; congr 1; ext i
    exact orbgrandReliability_apply 1 y i
  rw [hdef]
  have hr_ne : llrRankVec 1 y 0 ≠ llrRankVec 1 y 1 := by
    rw [llrRankVec_def, llrRankVec_def]
    exact (Tuple.sort (fun j : Fin 2 ↦ |llr 1 (y j)|)).symm.injective.ne (by decide)
  have h0_cases : llrRankVec 1 y 0 = 0 ∨ llrRankVec 1 y 0 = 1 := by
    rcases llrRankVec 1 y 0 with ⟨v, hv⟩
    omega
  have h1_cases : llrRankVec 1 y 1 = 0 ∨ llrRankVec 1 y 1 = 1 := by
    rcases llrRankVec 1 y 1 with ⟨v, hv⟩
    omega
  rcases h0_cases with hr0 | hr0 <;> rcases h1_cases with hr1 | hr1
  · exact absurd (hr0.trans hr1.symm) hr_ne
  · left
    rw [eq_comm, Tuple.eq_sort_iff, Tuple.isStable_iff]
    have hw : ∀ k : Fin 4,
        patternReliability (fun i : Fin 2 ↦ (llrRankVec 1 y i : ℝ) + 1) (revPatternTable2 k) =
          if k = 0 then 3 else if k = 1 then 1 else if k = 2 then 2 else 0 := by
      intro k
      fin_cases k <;>
        simp [patternReliability_def, revPatternTable2, Fin.sum_univ_two, hr0, hr1] <;>
        norm_num
    refine ⟨fun a b hab ↦ ?_, fun a b heq ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;>
        simp [hw, permRev03] at hab ⊢; linarith
    · fin_cases a <;> fin_cases b <;>
        simp [hw, permRev03] at heq ⊢
  · right
    rw [eq_comm, Tuple.eq_sort_iff, Tuple.isStable_iff]
    have hw : ∀ k : Fin 4,
        patternReliability (fun i : Fin 2 ↦ (llrRankVec 1 y i : ℝ) + 1) (revPatternTable2 k) =
          if k = 0 then 3 else if k = 1 then 2 else if k = 2 then 1 else 0 := by
      intro k
      fin_cases k <;>
        simp [patternReliability_def, revPatternTable2, Fin.sum_univ_two, hr0, hr1] <;>
        norm_num
    refine ⟨fun a b hab ↦ ?_, fun a b heq ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;>
        simp [hw, permRevAll] at hab ⊢; linarith
    · fin_cases a <;> fin_cases b <;>
        simp [hw, permRevAll] at heq ⊢
  · exact absurd (hr0.trans hr1.symm) hr_ne

private noncomputable def piSwap23 : OrderingPolicy 2 :=
  fun y ↦ orbgrandPolicy 1 revPatternTable2 y * Equiv.swap 2 3

private theorem isORBType_piSwap23 : IsORBType 1 piSwap23 := by
  rw [isORBType_def]
  have horb := isORBType_orbgrandPolicy 1 revPatternTable2
  rw [isORBType_def] at horb
  obtain ⟨f, hf⟩ := horb
  exact ⟨fun r ↦ f r * Equiv.swap 2 3, fun y ↦ by simp [piSwap23, hf y]⟩

private theorem posterior_piSwap23_bounds (y : Fin 2 → ℝ) :
    let prior := PMF.uniformFintype (Fin 2 → ZMod 2)
    let s := posteriorQueryProb prior 1 revPatternTable2 piSwap23 y
    s 2 ≤ s 3 ∧ s 3 ≤ s 1 ∧ s 1 ≤ s 0 ∧
      (y ∈ Set.pi Set.univ
        (fun i : Fin 2 ↦ if i = 0 then Set.Ioo (1 : ℝ) 2 else Set.Ioo (3 : ℝ) 4) →
        s 2 < s 3 ∧ s 3 < s 1 ∧ s 1 < s 0) := by
  intro prior s
  have heq0 : revPatternTable2 (piSwap23 y 0) = ![0, 0] := by
    rcases orbgrandPolicy_revPatternTable2_cases y with h1 | h2
    · simp only [piSwap23, Equiv.Perm.mul_apply, h1]
      simp [Equiv.swap_apply_def, permRev03, revPatternTable2]
    · simp only [piSwap23, Equiv.Perm.mul_apply, h2]
      simp [Equiv.swap_apply_def, permRevAll, revPatternTable2]
  have heq2 : revPatternTable2 (piSwap23 y 2) = ![1, 1] := by
    rcases orbgrandPolicy_revPatternTable2_cases y with h1 | h2
    · simp only [piSwap23, Equiv.Perm.mul_apply, h1]
      simp [permRev03, revPatternTable2]
    · simp only [piSwap23, Equiv.Perm.mul_apply, h2]
      simp [permRevAll, revPatternTable2]
  have hs0 :
      s 0 = (Real.exp |llr 1 (y 0)| / (1 + Real.exp |llr 1 (y 0)|)) *
        (Real.exp |llr 1 (y 1)| / (1 + Real.exp |llr 1 (y 1)|)) := by
    dsimp [s]
    rw [posteriorQueryProb_uniform_eq_prod zero_lt_one]
    have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (piSwap23 y 0) i = 1) =
        ∅ := by
      ext i; fin_cases i <;> simp [heq0]
    have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (piSwap23 y 0) i = 0) =
        Finset.univ := by
      ext i; fin_cases i <;> simp [heq0]
    rw [hf1, hf0, Finset.prod_empty, one_mul, Fin.prod_univ_two]
  have hs2 :
      s 2 = (1 / (1 + Real.exp |llr 1 (y 0)|)) * (1 / (1 + Real.exp |llr 1 (y 1)|)) := by
    dsimp [s]
    rw [posteriorQueryProb_uniform_eq_prod zero_lt_one]
    have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (piSwap23 y 2) i = 1) =
        Finset.univ := by
      ext i; fin_cases i <;> simp [heq2]
    have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (piSwap23 y 2) i = 0) =
        ∅ := by
      ext i; fin_cases i <;> simp [heq2]
    rw [hf1, hf0, Finset.prod_empty, mul_one, Fin.prod_univ_two]
  have hs_10 : ∀ t : Fin 4, revPatternTable2 (piSwap23 y t) = ![1, 0] →
      s t = (1 / (1 + Real.exp |llr 1 (y 0)|)) *
        (Real.exp |llr 1 (y 1)| / (1 + Real.exp |llr 1 (y 1)|)) := by
    intro t ht
    dsimp [s]
    rw [posteriorQueryProb_uniform_eq_prod zero_lt_one]
    have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (piSwap23 y t) i = 1) =
        {0} := by
      ext i; fin_cases i <;> simp [ht]
    have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (piSwap23 y t) i = 0) =
        {1} := by
      ext i; fin_cases i <;> simp [ht]
    rw [hf1, hf0, Finset.prod_singleton, Finset.prod_singleton]
  have hs_01 : ∀ t : Fin 4, revPatternTable2 (piSwap23 y t) = ![0, 1] →
      s t = (1 / (1 + Real.exp |llr 1 (y 1)|)) *
        (Real.exp |llr 1 (y 0)| / (1 + Real.exp |llr 1 (y 0)|)) := by
    intro t ht
    dsimp [s]
    rw [posteriorQueryProb_uniform_eq_prod zero_lt_one]
    have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (piSwap23 y t) i = 1) =
        {1} := by
      ext i; fin_cases i <;> simp [ht]
    have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (piSwap23 y t) i = 0) =
        {0} := by
      ext i; fin_cases i <;> simp [ht]
    rw [hf1, hf0, Finset.prod_singleton, Finset.prod_singleton]
  have he0_ge : 1 ≤ Real.exp |llr 1 (y 0)| := Real.one_le_exp (abs_nonneg _)
  have he1_ge : 1 ≤ Real.exp |llr 1 (y 1)| := Real.one_le_exp (abs_nonneg _)
  have hd0_pos : 0 < 1 + Real.exp |llr 1 (y 0)| := by positivity
  have hd1_pos : 0 < 1 + Real.exp |llr 1 (y 1)| := by positivity
  have horb_all := isReliabilityOrdered_reliabilityPolicy revPatternTable2 (orbgrandReliability 1)
  rw [isReliabilityOrdered_def] at horb_all
  have horb := horb_all y (1 : Fin 4) (2 : Fin 4) (by decide)
  rw [← orbgrandPolicy_def] at horb
  rcases orbgrandPolicy_revPatternTable2_cases y with hc1 | hc2
  · have h1 : revPatternTable2 (piSwap23 y 1) = ![1, 0] := by
      simp only [piSwap23, Equiv.Perm.mul_apply, hc1]
      simp [Equiv.swap_apply_def, permRev03, revPatternTable2]
    have h3 : revPatternTable2 (piSwap23 y 3) = ![0, 1] := by
      simp only [piSwap23, Equiv.Perm.mul_apply, hc1]
      simp [permRev03, revPatternTable2]
    have h_ord : |llr 1 (y 0)| ≤ |llr 1 (y 1)| := by
      have hr_le : llrRankVec 1 y 0 ≤ llrRankVec 1 y 1 := by
        rw [hc1] at horb
        simp only [patternReliability_def, orbgrandReliability_apply, permRev03,
          revPatternTable2, Fin.sum_univ_two] at horb
        norm_num at horb
        exact horb
      have hsort := Tuple.monotone_sort (fun j : Fin 2 ↦ |llr 1 (y j)|) hr_le
      simpa [llrRankVec_def] using hsort
    have hexp_ord : Real.exp |llr 1 (y 0)| ≤ Real.exp |llr 1 (y 1)| := Real.exp_le_exp.mpr h_ord
    rw [hs_10 1 h1, hs_01 3 h3, hs0, hs2]
    refine ⟨?_, ?_,
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he0_ge hd0_pos.le) (by positivity),
      fun hyU ↦ ?_⟩
    · rw [mul_comm (1 / (1 + Real.exp |llr 1 (y 0)|))]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he0_ge hd0_pos.le)
        (by positivity)
    · rw [div_mul_div_comm, div_mul_div_comm, mul_comm (1 + Real.exp |llr 1 (y 0)|)]
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hd1_pos hd0_pos).le
    · have hy0 := hyU 0 (Set.mem_univ 0)
      have hy1 := hyU 1 (Set.mem_univ 1)
      simp only [↓reduceIte, Set.mem_Ioo] at hy0 hy1
      have hl0 : |llr 1 (y 0)| = 2 * y 0 := by
        rw [llr_eq zero_lt_one, abs_of_pos (by linarith [hy0.1])]
        ring
      have hl1 : |llr 1 (y 1)| = 2 * y 1 := by
        rw [llr_eq zero_lt_one, abs_of_pos (by linarith [hy1.1])]
        ring
      have he0_gt : 1 < Real.exp |llr 1 (y 0)| := Real.one_lt_exp_iff.mpr (by linarith [hy0.1])
      have hexp_lt : Real.exp |llr 1 (y 0)| < Real.exp |llr 1 (y 1)| :=
        Real.exp_lt_exp.mpr (by linarith [hy0.2, hy1.1])
      refine ⟨?_, ?_,
        mul_lt_mul_of_pos_right (div_lt_div_of_pos_right he0_gt hd0_pos) (by positivity)⟩
      · rw [mul_comm (1 / (1 + Real.exp |llr 1 (y 0)|))]
        exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right he0_gt hd0_pos) (by positivity)
      · rw [div_mul_div_comm, div_mul_div_comm, mul_comm (1 + Real.exp |llr 1 (y 0)|)]
        exact div_lt_div_of_pos_right (by linarith) (mul_pos hd1_pos hd0_pos)
  · have h1 : revPatternTable2 (piSwap23 y 1) = ![0, 1] := by
      simp only [piSwap23, Equiv.Perm.mul_apply, hc2]
      simp [Equiv.swap_apply_def, permRevAll, revPatternTable2]
    have h3 : revPatternTable2 (piSwap23 y 3) = ![1, 0] := by
      simp only [piSwap23, Equiv.Perm.mul_apply, hc2]
      simp [permRevAll, revPatternTable2]
    have h_ord : |llr 1 (y 1)| ≤ |llr 1 (y 0)| := by
      have hr_le : llrRankVec 1 y 1 ≤ llrRankVec 1 y 0 := by
        rw [hc2] at horb
        simp only [patternReliability_def, orbgrandReliability_apply, permRevAll,
          revPatternTable2, Fin.sum_univ_two] at horb
        norm_num at horb
        exact horb
      have hsort := Tuple.monotone_sort (fun j : Fin 2 ↦ |llr 1 (y j)|) hr_le
      simpa [llrRankVec_def] using hsort
    have hexp_ord : Real.exp |llr 1 (y 1)| ≤ Real.exp |llr 1 (y 0)| := Real.exp_le_exp.mpr h_ord
    rw [hs_01 1 h1, hs_10 3 h3, hs0, hs2]
    refine ⟨mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he1_ge hd1_pos.le)
        (by positivity),
      ?_, ?_, fun hyU ↦ ?_⟩
    · rw [div_mul_div_comm, div_mul_div_comm, mul_comm (1 + Real.exp |llr 1 (y 1)|)]
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hd0_pos hd1_pos).le
    · rw [mul_comm (Real.exp |llr 1 (y 0)| / (1 + Real.exp |llr 1 (y 0)|))]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he1_ge hd1_pos.le)
        (by positivity)
    · exfalso
      have hy0 := hyU 0 (Set.mem_univ 0)
      have hy1 := hyU 1 (Set.mem_univ 1)
      simp only [↓reduceIte, Set.mem_Ioo] at hy0 hy1
      have hl0 : |llr 1 (y 0)| = 2 * y 0 := by
        rw [llr_eq zero_lt_one, abs_of_pos (by linarith [hy0.1])]
        ring
      have hl1 : |llr 1 (y 1)| = 2 * y 1 := by
        rw [llr_eq zero_lt_one, abs_of_pos (by linarith [hy1.1])]
        ring
      linarith [hy0.2, hy1.1]

private theorem expectedPosterior_piSwap23_order :
    let prior := PMF.uniformFintype (Fin 2 → ZMod 2)
    let a := expectedPosterior prior 1 revPatternTable2 piSwap23
    a 2 < a 3 ∧ a 3 < a 1 ∧ a 1 < a 0 := by
  intro prior a
  have hmeas : IsMeasurablePolicy piSwap23 := isMeasurablePolicy_of_isORBType isORBType_piSwap23
  have hint : ∀ t : Fin 4,
      Integrable (fun y ↦ posteriorQueryProb prior 1 revPatternTable2 piSwap23 y t)
        (outputMeasure prior 1) := fun t ↦
    Integrable.of_bound
      (measurable_posteriorQueryProb prior 1 revPatternTable2 hmeas t).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (posteriorQueryProb_nonneg prior zero_lt_one _ _ y t)]
        exact posteriorQueryProb_le_one prior zero_lt_one _ _ y t)
  have hdiff_pos : ∀ {u v : Fin 4},
      (∀ y, posteriorQueryProb prior 1 revPatternTable2 piSwap23 y u ≤
        posteriorQueryProb prior 1 revPatternTable2 piSwap23 y v) →
      (∀ y ∈ Set.pi Set.univ
        (fun i : Fin 2 ↦ if i = 0 then Set.Ioo (1 : ℝ) 2 else Set.Ioo (3 : ℝ) 4),
        posteriorQueryProb prior 1 revPatternTable2 piSwap23 y u <
          posteriorQueryProb prior 1 revPatternTable2 piSwap23 y v) →
      a u < a v := by
    intro u v hle hlt
    have hpos := integral_pos_of_nonneg_of_pos_on_asym_box2 ((hint v).sub (hint u))
      (fun y ↦ sub_nonneg.mpr (hle y)) (fun y hy ↦ sub_pos.mpr (hlt y hy))
    simp only [Pi.sub_apply] at hpos
    rw [integral_sub (hint v) (hint u)] at hpos
    dsimp [a]
    rw [expectedPosterior_def, expectedPosterior_def]
    linarith
  exact ⟨hdiff_pos (fun y ↦ (posterior_piSwap23_bounds y).1)
      (fun y hy ↦ ((posterior_piSwap23_bounds y).2.2.2 hy).1),
    hdiff_pos (fun y ↦ (posterior_piSwap23_bounds y).2.1)
      (fun y hy ↦ ((posterior_piSwap23_bounds y).2.2.2 hy).2.1),
    hdiff_pos (fun y ↦ (posterior_piSwap23_bounds y).2.2.1)
      (fun y hy ↦ ((posterior_piSwap23_bounds y).2.2.2 hy).2.2)⟩

private theorem reshufflePerm_piSwap23 :
    reshufflePerm (PMF.uniformFintype (Fin 2 → ZMod 2)) 1 revPatternTable2 piSwap23 =
      Equiv.swap 2 3 := by
  let prior := PMF.uniformFintype (Fin 2 → ZMod 2)
  let a := expectedPosterior prior 1 revPatternTable2 piSwap23
  obtain ⟨h23, h31, h10⟩ := expectedPosterior_piSwap23_order
  have ha_inj : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  have hant1 : Antitone (a ∘ Tuple.sortDesc a) := Tuple.antitone_sortDesc a
  have hant2 : Antitone (a ∘ Equiv.swap 2 3) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] at hij ⊢ <;> linarith
  have heq_comp : a ∘ Tuple.sortDesc a = a ∘ Equiv.swap 2 3 :=
    Tuple.unique_antitone hant1 hant2
  rw [reshufflePerm_def]
  ext t
  exact congrArg Fin.val (ha_inj (congrFun heq_comp t))

/-- Counterexample to literal Equation (8) (`\label{eq:m_ij}`, `.tex:448-455`): on `n = 2`,
`σ = 1`, and `prior = PMF.uniformFintype (Fin 2 → ZMod 2)`, there exist a pattern table `e` and
a measurable ORB-type policy `π` with `𝔼_Y[S_2] < 𝔼_Y[S_3]` (`i = 2 < 3 = j`), so literal
`\label{eq:m_ij}` satisfies `literalExcessMatrix ... 3 2 = literalExcessMatrix ... 2 3`
(refuting `ℛ_{3, 2} > ℛ_{2, 3}` in `.tex:455`), whereas the repaired `excessMatrix` satisfies
`excessMatrix ... 2 3 < excessMatrix ... 3 2`. -/
theorem literalExcessMatrix_symmetric_counterexample :
    let prior := PMF.uniformFintype (Fin 2 → ZMod 2)
    ∃ (e : PatternTable 2) (π : OrderingPolicy 2),
      IsMeasurablePolicy π ∧
      IsORBType 1 π ∧
      expectedPosterior prior 1 e π 2 < expectedPosterior prior 1 e π 3 ∧
      literalExcessMatrix prior 1 e π 3 2 = literalExcessMatrix prior 1 e π 2 3 ∧
      excessMatrix prior 1 e π 2 3 < excessMatrix prior 1 e π 3 2 := by
  intro prior
  have hmeas : IsMeasurablePolicy piSwap23 := isMeasurablePolicy_of_isORBType isORBType_piSwap23
  have h23 : expectedPosterior prior 1 revPatternTable2 piSwap23 2 <
      expectedPosterior prior 1 revPatternTable2 piSwap23 3 :=
    expectedPosterior_piSwap23_order.1
  have hsub := excessMatrix_sub_transpose prior zero_lt_one revPatternTable2 hmeas
    (by decide : (2 : Fin 4) < 3)
  exact ⟨revPatternTable2, piSwap23, hmeas, isORBType_piSwap23, h23,
    literalExcessMatrix_symmetric prior 1 revPatternTable2 piSwap23 2 3, by linarith⟩

/-- Counterexample to left-composition `π = π̃ ∘ π_base` in Section III.C (`\label{3.2}`,
`.tex:363`): on `n = 2, σ = 1`, there exist a pattern table `e` and a measurable ORB-type policy
`π` whose reshuffling permutation is `τ = Equiv.swap 2 3`, such that left-composition
`fun y ↦ τ * π y` fails `Antitone (expectedPosterior ...)`, whereas right-composition
`rsOrbgrandPolicy` is `Antitone`. -/
theorem leftComposition_not_antitone_counterexample :
    let prior := PMF.uniformFintype (Fin 2 → ZMod 2)
    ∃ (e : PatternTable 2) (π : OrderingPolicy 2),
      let τ := reshufflePerm prior 1 e π
      τ = Equiv.swap 2 3 ∧
      Antitone (expectedPosterior prior 1 e (rsOrbgrandPolicy prior 1 e π)) ∧
      ¬ Antitone (expectedPosterior prior 1 e (fun y ↦ τ * π y)) := by
  intro prior
  refine ⟨revPatternTable2, piSwap23, ?_⟩
  dsimp only
  have hτ : reshufflePerm prior 1 revPatternTable2 piSwap23 = Equiv.swap 2 3 :=
    reshufflePerm_piSwap23
  let π_left : OrderingPolicy 2 := fun y ↦ Equiv.swap 2 3 * piSwap23 y
  have horb_left : IsORBType 1 π_left := by
    rw [isORBType_def]
    have horb := isORBType_piSwap23
    rw [isORBType_def] at horb
    obtain ⟨f, hf⟩ := horb
    exact ⟨fun r ↦ Equiv.swap 2 3 * f r, fun y ↦ by simp [π_left, hf y]⟩
  have hmeas_left : IsMeasurablePolicy π_left := isMeasurablePolicy_of_isORBType horb_left
  have h_ptwise : ∀ y : Fin 2 → ℝ,
      posteriorQueryProb prior 1 revPatternTable2 π_left y 2 ≤
        posteriorQueryProb prior 1 revPatternTable2 π_left y 3 ∧
        (y ∈ Set.pi Set.univ
          (fun i : Fin 2 ↦ if i = 0 then Set.Ioo (1 : ℝ) 2 else Set.Ioo (3 : ℝ) 4) →
          posteriorQueryProb prior 1 revPatternTable2 π_left y 2 <
            posteriorQueryProb prior 1 revPatternTable2 π_left y 3) := by
    intro y
    have he0_ge : 1 ≤ Real.exp |llr 1 (y 0)| := Real.one_le_exp (abs_nonneg _)
    have he1_ge : 1 ≤ Real.exp |llr 1 (y 1)| := Real.one_le_exp (abs_nonneg _)
    have hd0_pos : 0 < 1 + Real.exp |llr 1 (y 0)| := by positivity
    have hd1_pos : 0 < 1 + Real.exp |llr 1 (y 1)| := by positivity
    rcases orbgrandPolicy_revPatternTable2_cases y with hc1 | hc2
    · have h2 : revPatternTable2 (π_left y 2) = ![1, 1] := by
        simp only [π_left, piSwap23, Equiv.Perm.mul_apply, hc1]
        simp [Equiv.swap_apply_def, permRev03, revPatternTable2]
      have h3 : revPatternTable2 (π_left y 3) = ![0, 0] := by
        simp only [π_left, piSwap23, Equiv.Perm.mul_apply, hc1]
        simp [permRev03, revPatternTable2]
      have hs2 : posteriorQueryProb prior 1 revPatternTable2 π_left y 2 =
          (1 / (1 + Real.exp |llr 1 (y 0)|)) * (1 / (1 + Real.exp |llr 1 (y 1)|)) := by
        rw [posteriorQueryProb_uniform_eq_prod zero_lt_one]
        have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (π_left y 2) i = 1) =
            Finset.univ := by
          ext i; fin_cases i <;> simp [h2]
        have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (π_left y 2) i = 0) =
            ∅ := by
          ext i; fin_cases i <;> simp [h2]
        rw [hf1, hf0, Finset.prod_empty, mul_one, Fin.prod_univ_two]
      have hs3 : posteriorQueryProb prior 1 revPatternTable2 π_left y 3 =
          (Real.exp |llr 1 (y 0)| / (1 + Real.exp |llr 1 (y 0)|)) *
            (Real.exp |llr 1 (y 1)| / (1 + Real.exp |llr 1 (y 1)|)) := by
        rw [posteriorQueryProb_uniform_eq_prod zero_lt_one]
        have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (π_left y 3) i = 1) =
            ∅ := by
          ext i; fin_cases i <;> simp [h3]
        have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (π_left y 3) i = 0) =
            Finset.univ := by
          ext i; fin_cases i <;> simp [h3]
        rw [hf1, hf0, Finset.prod_empty, one_mul, Fin.prod_univ_two]
      rw [hs2, hs3]
      refine ⟨mul_le_mul (div_le_div_of_nonneg_right he0_ge hd0_pos.le)
        (div_le_div_of_nonneg_right he1_ge hd1_pos.le) (by positivity) (by positivity),
        fun hyU ↦ ?_⟩
      have hy0 := hyU 0 (Set.mem_univ 0)
      simp only [↓reduceIte, Set.mem_Ioo] at hy0
      have hl0 : |llr 1 (y 0)| = 2 * y 0 := by
        rw [llr_eq zero_lt_one, abs_of_pos (by linarith [hy0.1])]
        ring
      have he0_gt : 1 < Real.exp |llr 1 (y 0)| := Real.one_lt_exp_iff.mpr (by linarith [hy0.1])
      exact mul_lt_mul (div_lt_div_of_pos_right he0_gt hd0_pos)
        (div_le_div_of_nonneg_right he1_ge hd1_pos.le) (by positivity) (by positivity)
    · have h2 : revPatternTable2 (π_left y 2) = ![1, 1] := by
        simp only [π_left, piSwap23, Equiv.Perm.mul_apply, hc2]
        simp [Equiv.swap_apply_def, permRevAll, revPatternTable2]
      have h3 : revPatternTable2 (π_left y 3) = ![1, 0] := by
        simp only [π_left, piSwap23, Equiv.Perm.mul_apply, hc2]
        simp [Equiv.swap_apply_def, permRevAll, revPatternTable2]
      have hs2 : posteriorQueryProb prior 1 revPatternTable2 π_left y 2 =
          (1 / (1 + Real.exp |llr 1 (y 0)|)) * (1 / (1 + Real.exp |llr 1 (y 1)|)) := by
        rw [posteriorQueryProb_uniform_eq_prod zero_lt_one]
        have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (π_left y 2) i = 1) =
            Finset.univ := by
          ext i; fin_cases i <;> simp [h2]
        have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (π_left y 2) i = 0) =
            ∅ := by
          ext i; fin_cases i <;> simp [h2]
        rw [hf1, hf0, Finset.prod_empty, mul_one, Fin.prod_univ_two]
      have hs3 : posteriorQueryProb prior 1 revPatternTable2 π_left y 3 =
          (1 / (1 + Real.exp |llr 1 (y 0)|)) *
            (Real.exp |llr 1 (y 1)| / (1 + Real.exp |llr 1 (y 1)|)) := by
        rw [posteriorQueryProb_uniform_eq_prod zero_lt_one]
        have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (π_left y 3) i = 1) =
            {0} := by
          ext i; fin_cases i <;> simp [h3]
        have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ revPatternTable2 (π_left y 3) i = 0) =
            {1} := by
          ext i; fin_cases i <;> simp [h3]
        rw [hf1, hf0, Finset.prod_singleton, Finset.prod_singleton]
      rw [hs2, hs3]
      refine ⟨mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he1_ge hd1_pos.le)
        (by positivity), fun hyU ↦ ?_⟩
      have hy1 := hyU 1 (Set.mem_univ 1)
      simp only [one_ne_zero, ↓reduceIte, Set.mem_Ioo] at hy1
      have hl1 : |llr 1 (y 1)| = 2 * y 1 := by
        rw [llr_eq zero_lt_one, abs_of_pos (by linarith [hy1.1])]
        ring
      have he1_gt : 1 < Real.exp |llr 1 (y 1)| := Real.one_lt_exp_iff.mpr (by linarith [hy1.1])
      exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right he1_gt hd1_pos) (by positivity)
  have hint : ∀ t : Fin 4,
      Integrable (fun y ↦ posteriorQueryProb prior 1 revPatternTable2 π_left y t)
        (outputMeasure prior 1) :=
    fun t ↦ Integrable.of_bound
      (measurable_posteriorQueryProb prior 1 revPatternTable2 hmeas_left t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (posteriorQueryProb_nonneg prior zero_lt_one _ _ y t)]
        exact posteriorQueryProb_le_one prior zero_lt_one _ _ y t)
  have hpos := integral_pos_of_nonneg_of_pos_on_asym_box2 ((hint 3).sub (hint 2))
    (fun y ↦ sub_nonneg.mpr (h_ptwise y).1)
    (fun y hy ↦ sub_pos.mpr ((h_ptwise y).2 hy))
  simp only [Pi.sub_apply] at hpos
  rw [integral_sub (hint 3) (hint 2)] at hpos
  refine ⟨hτ, antitone_expectedPosterior_rsOrbgrand prior 1 revPatternTable2 piSwap23,
    fun hant ↦ ?_⟩
  have hle : expectedPosterior prior 1 revPatternTable2
      (fun y ↦ reshufflePerm prior 1 revPatternTable2 piSwap23 * piSwap23 y) 3 ≤
      expectedPosterior prior 1 revPatternTable2
      (fun y ↦ reshufflePerm prior 1 revPatternTable2 piSwap23 * piSwap23 y) 2 :=
    hant (by decide : (2 : Fin 4) ≤ 3)
  have heq_pi :
      (fun y ↦ reshufflePerm prior 1 revPatternTable2 piSwap23 * piSwap23 y) = π_left := by
    ext y
    simp [π_left, hτ]
  rw [heq_pi, expectedPosterior_def, expectedPosterior_def] at hle
  linarith

/-- Non-degenerate strict-improvement witness on a 2-bit BPSK-AWGN channel (`n = 2`, `σ = 1`,
uniform codeword prior): there exist a pattern table `e` and a measurable ORB-type policy
`π_base` such that RS-ORBGRAND strictly reduces expected queries `Q(π_RS) < Q(π_base)` and
strictly eliminates the lower-triangular excess `ℛ_{3, 2}(π_RS) < ℛ_{2, 3}(π_RS)` while
`ℛ_{2, 3}(π_base) < ℛ_{3, 2}(π_base)`. -/
theorem strict_reshuffling_witness_n2_bpsk_awgn :
    let prior := PMF.uniformFintype (Fin 2 → ZMod 2)
    ∃ (e : PatternTable 2) (π_base : OrderingPolicy 2),
      let π_rs := rsOrbgrandPolicy prior 1 e π_base
      IsMeasurablePolicy π_rs ∧
      IsORBType 1 π_rs ∧
      Antitone (expectedPosterior prior 1 e π_rs) ∧
      expectedQueries prior 1 e π_rs < expectedQueries prior 1 e π_base ∧
      excessMatrix prior 1 e π_base 2 3 < excessMatrix prior 1 e π_base 3 2 ∧
      excessMatrix prior 1 e π_rs 3 2 < excessMatrix prior 1 e π_rs 2 3 := by
  intro prior
  refine ⟨revPatternTable2, piSwap23, ?_⟩
  dsimp only
  let π_rs := rsOrbgrandPolicy prior 1 revPatternTable2 piSwap23
  have hmeas_base : IsMeasurablePolicy piSwap23 :=
    isMeasurablePolicy_of_isORBType isORBType_piSwap23
  have hmeas_rs : IsMeasurablePolicy π_rs :=
    isMeasurablePolicy_rsOrbgrandPolicy prior 1 revPatternTable2 hmeas_base
  have h23 : expectedPosterior prior 1 revPatternTable2 piSwap23 2 <
      expectedPosterior prior 1 revPatternTable2 piSwap23 3 :=
    expectedPosterior_piSwap23_order.1
  have h_mat_base :
      excessMatrix prior 1 revPatternTable2 piSwap23 2 3 <
        excessMatrix prior 1 revPatternTable2 piSwap23 3 2 := by
    have hsub := excessMatrix_sub_transpose prior zero_lt_one revPatternTable2 hmeas_base
      (by decide : (2 : Fin 4) < 3)
    linarith
  have h_mat_rs :
      excessMatrix prior 1 revPatternTable2 π_rs 3 2 <
        excessMatrix prior 1 revPatternTable2 π_rs 2 3 := by
    have hsub := excessMatrix_sub_transpose prior zero_lt_one revPatternTable2 hmeas_rs
      (by decide : (2 : Fin 4) < 3)
    have hcomp2 : expectedPosterior prior 1 revPatternTable2 π_rs 2 =
        expectedPosterior prior 1 revPatternTable2 piSwap23 3 := by
      dsimp [π_rs]
      rw [rsOrbgrandPolicy_def, expectedPosterior_comp_perm, reshufflePerm_piSwap23]
      simp
    have hcomp3 : expectedPosterior prior 1 revPatternTable2 π_rs 3 =
        expectedPosterior prior 1 revPatternTable2 piSwap23 2 := by
      dsimp [π_rs]
      rw [rsOrbgrandPolicy_def, expectedPosterior_comp_perm, reshufflePerm_piSwap23]
      simp
    linarith
  have h_q_lt :
      expectedQueries prior 1 revPatternTable2 π_rs <
        expectedQueries prior 1 revPatternTable2 piSwap23 := by
    rw [expectedQueries_eq_sum prior zero_lt_one revPatternTable2 hmeas_rs,
      expectedQueries_eq_sum prior zero_lt_one revPatternTable2 hmeas_base]
    have hcomp : ∀ t : Fin 4,
        expectedPosterior prior 1 revPatternTable2 π_rs t =
          expectedPosterior prior 1 revPatternTable2 piSwap23 (Equiv.swap 2 3 t) := by
      intro t
      dsimp [π_rs]
      rw [rsOrbgrandPolicy_def, expectedPosterior_comp_perm, reshufflePerm_piSwap23]
    simp_rw [hcomp]
    change (∑ t : Fin 4,
        ((t : ℝ) + 1) * expectedPosterior prior 1 revPatternTable2 piSwap23 (Equiv.swap 2 3 t)) <
      ∑ t : Fin 4, ((t : ℝ) + 1) * expectedPosterior prior 1 revPatternTable2 piSwap23 t
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3),
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    linarith
  exact ⟨hmeas_rs, isORBType_piSwap23.rsOrbgrand prior 1 revPatternTable2,
    antitone_expectedPosterior_rsOrbgrand prior 1 revPatternTable2 piSwap23,
    h_q_lt, h_mat_base, h_mat_rs⟩

end Papers.arxiv_2401_15946

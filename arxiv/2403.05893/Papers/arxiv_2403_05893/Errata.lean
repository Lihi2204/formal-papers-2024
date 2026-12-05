module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyas Jain, V. Arvind Rameshwar, Navin
   Kashyap, "Estimating the Weight Enumerators of Reed-Muller Codes via Sampling",
   arXiv:2403.05893 (v1), https://arxiv.org/abs/2403.05893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05893.DyerFriezeGuarantees
public import Papers.arxiv_2403_05893.GibbsAndCooling
public import Papers.arxiv_2403_05893.ReedMullerFoundations
public import Papers.arxiv_2403_05893.WeightSpectrumRM10

import Mathlib.Probability.Independence.Integration

/-!
# Formal Counterexamples for Source Statement Discrepancies

This module provides compiling, non-degenerate counterexamples on genuine carriers for the four
statement discrepancies documented in `README.md#formalization-notes` (`arXiv:2403.05893v1`):

1. **Zero-temperature Gibbs limit when `A(ω) = 0`** (`mainresults.tex:43-46`): for `RM(1, 0)` at
   target weight `ω = 1` (`0 ≤ ω ≤ 2`), `A(1) = 0` so `targetGroundDist (rmCode 1 0) 1 0 = 0`,
   whereas `gibbsDist (rmCode 1 0) (weightEnergy 1) β 0 = 1 / 2` for every `β : ℝ`.
2. **4-divisibility of self-dual `RM(m, (m - 1) / 2)` at `m = 1`** (`numerics.tex:124`): `m = 1`
   is odd and `RM(1, 0)` is self-dual (`isSelfDual_rmCode_odd`), yet the all-ones codeword
   `(1, 1) ∈ RM(1, 0)` has Hamming weight `2`, which is not divisible by `4`.
3. **Omission of the symmetric upper half `ω > 512` in `S_{10, r}`** (`numerics.tex:316-318`): for
   both `r = 3` and `r = 4`, the all-ones codeword belongs to `RM(10, r)` and has weight `1024`,
   so `1024 ∈ weightSpectrum (rmCode 10 r)` while
   `1024 ∉ rmLowSpectrum 10 r ∪ rmCandUpperHalf 10 r`.
4. **Dyer–Frieze product estimator hypotheses** (`thm:dyer`, `app-theoretical-guarantees.tex:4-10`):
   * At `ε = 0` (`t = 1`, `ℓ = 1`, `B = 2`), a `{0, 2}`-valued random variable with mean `1` and
     second moment `2 = B · 1^2` never equals `1`, giving probability `0 < 3 / 4`.
   * With `ε > 0` and negative mean `μ = -1` (`ℓ = 1`, `B = 1`, `ε = 4`, `t = 1`), the constant
     variable `U_1 = -1` satisfies `(1 - ε) μ > (1 + ε) μ`, so the target interval is empty and has
     probability `0 < 3 / 4`.
   * Even with `ε > 0` and strictly positive means `𝔼[U_i] = 1 > 0`, omitting nonnegativity allows
     sign-changing variables (`ℓ = 2`, `B = 100`, `ε = 60`, `t = 1 ≥ 16 B ℓ / ε^2 = 8 / 9`,
     independent `U_i ∈ {-8, 10}` equally likely, so `𝔼[U_i] = 1` and `𝔼[U_i^2] = 82 ≤ 100`), for
     which `U_1 U_2 ∈ {-80, 64, 100}` lies outside `[1 - ε, 1 + ε] = [-59, 61]` with probability
     `1`, so the target event has probability `0 < 3 / 4`.

## Source correspondence

* `mainresults.tex:43-46`: `errata_gibbsDist_limit_zero_weightEnum`.
* `numerics.tex:124`: `errata_not_isDoublyEven_rmCode_one_zero`.
* `numerics.tex:316-318`: `errata_weightSpectrum_rm_10_3_ne_lower_half`,
  `errata_weightSpectrum_rm_10_4_ne_lower_half`.
* `app-theoretical-guarantees.tex:4-10`: `errata_dyerFrieze_eps_zero_counterexample`,
  `errata_dyerFrieze_neg_mean_counterexample`, `errata_dyerFrieze_signed_pos_mean_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_05893

open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti
open scoped BigOperators ENNReal Topology

/-! ### 1. Discrepancy 1: `lim_{β → ∞} p_β(x) = p(x)` when `A(ω) = 0` (`mainresults.tex:43-46`) -/

/-- For `RM(1, 0)` and target weight `ω = 1` (`0 ≤ 1 ≤ 2^1`), `A(1) = 0` so `p(0) = 0`, whereas
`p_β(0) = 1 / 2` for every `β : ℝ`, refuting `lim_{β → ∞} p_β(0) = p(0)` (`mainresults.tex:43-46`).
-/
theorem errata_gibbsDist_limit_zero_weightEnum :
    weightEnum (rmCode 1 0) 1 = 0 ∧
      (∀ β : ℝ, gibbsDist (rmCode 1 0) (weightEnergy 1) β 0 = 1 / 2) ∧
      ¬ Tendsto (fun β : ℝ ↦ gibbsDist (rmCode 1 0) (weightEnergy 1) β 0) atTop
        (𝓝 (targetGroundDist (rmCode 1 0) 1 0)) := by
  have hcode : ∀ c : (Fin 1 → ZMod 2) → ZMod 2, c ∈ rmCode 1 0 ↔ c = 0 ∨ c = 1 := by
    intro c
    have hgen := (LinearCode.isGeneratorMatrix_def _ _).mp (rmCodeGenMatrix_isGeneratorMatrix 1 0)
    rw [← hgen, Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨u, rfl⟩
      have hu01 : u ⟨0, rmDim_pos 1 0⟩ = 0 ∨ u ⟨0, rmDim_pos 1 0⟩ = 1 := by
        generalize u ⟨0, rmDim_pos 1 0⟩ = v
        fin_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hu01 with h0 | h1
      · left
        ext x
        have huniv : (Finset.univ : Finset (Fin (rmDim 1 0))) = {⟨0, rmDim_pos 1 0⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
          exact Nat.lt_one_iff.mp (by simpa using i.isLt)
        simp [Matrix.vecMul, dotProduct, huniv, h0]
      · right
        ext x
        have huniv : (Finset.univ : Finset (Fin (rmDim 1 0))) = {⟨0, rmDim_pos 1 0⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
          exact Nat.lt_one_iff.mp (by simpa using i.isLt)
        simp [Matrix.vecMul, dotProduct, huniv, h1, rmCodeGenMatrix_apply, rmGenMatrix_zero_right]
    · rintro (rfl | rfl)
      · exact ⟨0, by ext x; simp [Matrix.vecMul, dotProduct]⟩
      · refine ⟨fun _ ↦ 1, ?_⟩
        ext x
        have huniv : (Finset.univ : Finset (Fin (rmDim 1 0))) = {⟨0, rmDim_pos 1 0⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
          exact Nat.lt_one_iff.mp (by simpa using i.isLt)
        simp [Matrix.vecMul, dotProduct, huniv, rmCodeGenMatrix_apply, rmGenMatrix_zero_right]
  have hw0 : hammingNorm (0 : (Fin 1 → ZMod 2) → ZMod 2) = 0 := by decide
  have hw1 : hammingNorm (1 : (Fin 1 → ZMod 2) → ZMod 2) = 2 := by decide
  have hA0 : weightEnum (rmCode 1 0) 1 = 0 := by
    by_contra hne
    obtain ⟨c, hc, hwc⟩ := (weightEnum_pos_iff (rmCode 1 0)).mp (Nat.pos_of_ne_zero hne)
    rcases (hcode c).mp hc with rfl | rfl <;> omega
  have hp0 : targetGroundDist (rmCode 1 0) 1 0 = 0 := by
    apply targetGroundDist_apply_notMem
    rintro ⟨_, hw⟩
    omega
  have hgibbs : ∀ β : ℝ, gibbsDist (rmCode 1 0) (weightEnergy 1) β 0 = 1 / 2 := by
    intro β
    rw [gibbsDist_apply_mem _ _ (rmCode 1 0).zero_mem]
    have hset : (Set.toFinite (rmCode 1 0 : Set ((Fin 1 → ZMod 2) → ZMod 2))).toFinset =
        ({0, 1} : Finset ((Fin 1 → ZMod 2) → ZMod 2)) := by
      ext c
      simp [Set.Finite.mem_toFinset, hcode]
    have hne01 : (0 : (Fin 1 → ZMod 2) → ZMod 2) ≠ 1 := by decide
    rw [gibbsPartition_def, hset, Finset.sum_pair hne01]
    have hE0 : weightEnergy 1 (0 : (Fin 1 → ZMod 2) → ZMod 2) = 1 := by
      rw [weightEnergy_apply, hw0]; norm_num
    have hE1 : weightEnergy 1 (1 : (Fin 1 → ZMod 2) → ZMod 2) = 1 := by
      rw [weightEnergy_apply, hw1]; norm_num
    rw [hE0, hE1]
    have hexp : Real.exp (-β * 1) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp]
    ring
  refine ⟨hA0, hgibbs, ?_⟩
  rw [hp0, (funext hgibbs : (fun β ↦ gibbsDist (rmCode 1 0) (weightEnergy 1) β 0) = fun _ ↦ 1 / 2)]
  intro hlim
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq

/-! ### 2. Discrepancy 2: 4-divisibility of self-dual `RM(m, (m - 1) / 2)` at `m = 1` -/

/-- At odd `m = 1`, `RM(1, (1 - 1) / 2) = RM(1, 0)` is self-dual, yet the all-ones codeword has
Hamming weight `2` (not divisible by `4`), refuting `numerics.tex:124` at `m = 1`. -/
theorem errata_not_isDoublyEven_rmCode_one_zero :
    Odd 1 ∧ Submodule.IsSelfDual (rmCode 1 ((1 - 1) / 2)) ∧
      (1 : (Fin 1 → ZMod 2) → ZMod 2) ∈ rmCode 1 ((1 - 1) / 2) ∧
      hammingNorm (1 : (Fin 1 → ZMod 2) → ZMod 2) = 2 ∧
      ¬ BinaryCode.IsDoublyEven (rmCode 1 ((1 - 1) / 2)) := by
  have hodd : Odd 1 := ⟨0, rfl⟩
  have hsd : Submodule.IsSelfDual (rmCode 1 ((1 - 1) / 2)) := isSelfDual_rmCode_odd hodd
  have h1mem : (1 : (Fin 1 → ZMod 2) → ZMod 2) ∈ rmCode 1 0 := by
    rw [mem_rmCode_iff_exists_eval]
    exact ⟨1, by simp, by ext x; simp⟩
  have hw1 : hammingNorm (1 : (Fin 1 → ZMod 2) → ZMod 2) = 2 := by decide
  refine ⟨hodd, hsd, h1mem, hw1, ?_⟩
  rw [← LinearCode.isDivisible_four_iff_isDoublyEven, LinearCode.isDivisible_iff]
  intro hdiv
  have h42 : 4 ∣ 2 := hw1 ▸ hdiv 1 h1mem
  omega

/-! ### 3. Discrepancy 3: Upper-half weights omitted in `S_{10, 3}` and `S_{10, 4}` -/

private lemma allOnes_mem_rmCode (m r : ℕ) :
    (1 : (Fin m → ZMod 2) → ZMod 2) ∈ rmCode m r := by
  rw [mem_rmCode_iff_exists_eval]
  exact ⟨1, by simp, by ext x; simp⟩

private lemma hammingNorm_allOnes (m : ℕ) :
    hammingNorm (1 : (Fin m → ZMod 2) → ZMod 2) = 2 ^ m := by
  simp [hammingNorm]

/-- `1024 ∈ weightSpectrum (rmCode 10 3)` while every element of
`rmLowSpectrum 10 3 ∪ rmCandUpperHalf 10 3` is at most `512`, refuting the literal equality
`S_{10, 3} = S^<_{10, 3} ∪ S̃^>_{10, 3}` in `numerics.tex:316-318`. -/
theorem errata_weightSpectrum_rm_10_3_ne_lower_half :
    1024 ∈ weightSpectrum (rmCode 10 3) ∧
      1024 ∉ rmLowSpectrum 10 3 ∪ rmCandUpperHalf 10 3 ∧
      weightSpectrum (rmCode 10 3) ≠ rmLowSpectrum 10 3 ∪ rmCandUpperHalf 10 3 := by
  have hmem : 1024 ∈ weightSpectrum (rmCode 10 3) := by
    rw [mem_weightSpectrum_iff_exists]
    exact ⟨1, allOnes_mem_rmCode 10 3, by simpa using hammingNorm_allOnes 10⟩
  have hnmem : 1024 ∉ rmLowSpectrum 10 3 ∪ rmCandUpperHalf 10 3 := by
    rw [← halfWeightSpectrum_10_3]
    rintro ⟨_, hle⟩
    norm_num at hle
  exact ⟨hmem, hnmem, fun heq ↦ hnmem (heq ▸ hmem)⟩

/-- `1024 ∈ weightSpectrum (rmCode 10 4)` while every element of
`rmLowSpectrum 10 4 ∪ rmCandUpperHalf 10 4` is at most `512`, refuting the literal equality
`S_{10, 4} = S^<_{10, 4} ∪ S̃^>_{10, 4}` in `numerics.tex:316-318`. -/
theorem errata_weightSpectrum_rm_10_4_ne_lower_half :
    1024 ∈ weightSpectrum (rmCode 10 4) ∧
      1024 ∉ rmLowSpectrum 10 4 ∪ rmCandUpperHalf 10 4 ∧
      weightSpectrum (rmCode 10 4) ≠ rmLowSpectrum 10 4 ∪ rmCandUpperHalf 10 4 := by
  have hmem : 1024 ∈ weightSpectrum (rmCode 10 4) := by
    rw [mem_weightSpectrum_iff_exists]
    exact ⟨1, allOnes_mem_rmCode 10 4, by simpa using hammingNorm_allOnes 10⟩
  have hnmem : 1024 ∉ rmLowSpectrum 10 4 ∪ rmCandUpperHalf 10 4 := by
    rw [← halfWeightSpectrum_10_4]
    rintro ⟨_, hle⟩
    norm_num at hle
  exact ⟨hmem, hnmem, fun heq ↦ hnmem (heq ▸ hmem)⟩

/-! ### 4. Discrepancy 4: Dyer–Frieze hypotheses (`thm:dyer`, `app-theoretical-guarantees.tex:4-10`)
-/

/-- Uniform `PMF` on `Bool` (`P(false) = P(true) = 1 / 2`) used for finite probability
counterexamples. -/
noncomputable def unifBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    exact ENNReal.add_halves 1)

/-- Uniform probability measure on `Bool`. -/
noncomputable def unifBoolMeasure : Measure Bool :=
  unifBoolPMF.toMeasure

private lemma integral_unifBool (f : Bool → ℝ) :
    ∫ b, f b ∂unifBoolMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  rw [unifBoolMeasure, integral_fintype Integrable.of_finite]
  have hfalse : unifBoolPMF.toMeasure.real {false} = 1 / 2 := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
      unifBoolPMF, PMF.ofFintype_apply]
    norm_num
  have htrue : unifBoolPMF.toMeasure.real {true} = 1 / 2 := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
      unifBoolPMF, PMF.ofFintype_apply]
    norm_num
  rw [Fintype.sum_bool, htrue, hfalse, smul_eq_mul, smul_eq_mul]
  ring

/-- Counterexample to `thm:dyer` (`app-theoretical-guarantees.tex:4-10`) at `ε = 0`: on the uniform
probability space over `Bool`, `U(false) = 0` and `U(true) = 2` is nonnegative with mean `1` and
second moment `2 ≤ 2 · 1^2`, yet for `t = 1`, `V ∈ {0, 2}` has probability `0 < 3 / 4` of hitting
`[(1 - 0) · 1, (1 + 0) · 1] = {1}`. -/
theorem errata_dyerFrieze_eps_zero_counterexample :
    let P := unifBoolMeasure
    let U : Bool → ℝ := fun b ↦ if b then 2 else 0
    IsProbabilityMeasure P ∧
      (∀ b, 0 ≤ U b) ∧
      ∫ b, U b ∂P = 1 ∧
      ∫ b, (U b) ^ 2 ∂P ≤ 2 * (∫ b, U b ∂P) ^ 2 ∧
      P {b | (1 - (0 : ℝ)) * (∫ x, U x ∂P) ≤ U b ∧ U b ≤ (1 + (0 : ℝ)) * (∫ x, U x ∂P)} = 0 := by
  dsimp only
  have hprob : IsProbabilityMeasure unifBoolMeasure := PMF.toMeasure.isProbabilityMeasure _
  have hmean : ∫ b, (if b then (2 : ℝ) else 0) ∂unifBoolMeasure = 1 := by
    rw [integral_unifBool]; norm_num
  have hsq : ∫ b, (if b then (2 : ℝ) else 0) ^ 2 ∂unifBoolMeasure ≤ 2 * 1 ^ 2 := by
    rw [integral_unifBool]; norm_num
  refine ⟨hprob, fun b ↦ by cases b <;> norm_num, hmean, by simpa [hmean] using hsq, ?_⟩
  rw [hmean]
  have hemp : {b : Bool | (1 - (0 : ℝ)) * 1 ≤ (if b then (2 : ℝ) else 0) ∧
      (if b then (2 : ℝ) else 0) ≤ (1 + (0 : ℝ)) * 1} = ∅ := by
    ext b; cases b <;> simp
  rw [hemp, measure_empty]

/-- Counterexample to `thm:dyer` (`app-theoretical-guarantees.tex:4-10`) when `ε > 0` and
`𝔼[U_1] < 0`: for `ℓ = 1`, `B = 1`, `ε = 4`, `t = 1 ≥ 16 · 1 · 1 / 4^2`, the constant random
variable `U_1 = -1` on the product space `(Fin 1 × Fin 1) → Bool` satisfies
`𝔼[U_1^2] = 1 ≤ B · (𝔼[U_1])^2`, yet `(1 - ε) 𝔼[U_1] = 3` and `(1 + ε) 𝔼[U_1] = -5`, so
`P((1 - ε) 𝔼[U_1] ≤ V_1 ≤ (1 + ε) 𝔼[U_1]) = 0 < 3 / 4`. -/
theorem errata_dyerFrieze_neg_mean_counterexample :
    let μ : Fin 1 × Fin 1 → Measure Bool := fun _ ↦ unifBoolMeasure
    let P : Measure ((Fin 1 × Fin 1) → Bool) := Measure.pi μ
    let ε : ℝ := 4
    let B : ℝ := 1
    let S : Fin 1 → Fin 1 → ((Fin 1 × Fin 1) → Bool) → ℝ := fun _ _ _ ↦ -1
    let V_hat : ((Fin 1 × Fin 1) → Bool) → ℝ :=
      fun ω ↦ ∏ i : Fin 1, sampleMean (fun j ↦ S i j ω)
    let M : ℝ := ∏ i : Fin 1, ∫ ω, S i 0 ω ∂P
    IsProbabilityMeasure P ∧ 0 < ε ∧ 0 ≤ B ∧ 16 * B * (1 : ℝ) / ε ^ 2 = (1 : ℝ) ∧
      iIndepFun (Function.uncurry S) P ∧
      (∀ i j, ∫ ω, (S i j ω) ^ 2 ∂P ≤ B * (∫ ω, S i j ω ∂P) ^ 2) ∧
      P {ω | (1 - ε) * M ≤ V_hat ω ∧ V_hat ω ≤ (1 + ε) * M} = 0 := by
  dsimp only
  have : IsProbabilityMeasure unifBoolMeasure := PMF.toMeasure.isProbabilityMeasure _
  let μ : Fin 1 × Fin 1 → Measure Bool := fun _ ↦ unifBoolMeasure
  let P : Measure ((Fin 1 × Fin 1) → Bool) := Measure.pi μ
  have hprob : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun
      (Function.uncurry fun (_ : Fin 1) (_ : Fin 1) (_ : (Fin 1 × Fin 1) → Bool) ↦ (-1 : ℝ)) P :=
    iIndepFun_pi (X := fun _ _ ↦ (-1 : ℝ)) fun _ ↦ (measurable_of_finite _).aemeasurable
  have hM : (∏ _ : Fin 1, ∫ _ : (Fin 1 × Fin 1) → Bool, (-1 : ℝ) ∂P) = -1 := by
    simp [probReal_univ]
  have hV : ∀ ω : (Fin 1 × Fin 1) → Bool,
      (∏ i : Fin 1, sampleMean (fun j : Fin 1 ↦ (fun _ _ _ ↦ (-1 : ℝ)) i j ω)) = -1 := by
    intro ω; simp [sampleMean_apply]
  refine ⟨hprob, by norm_num, by norm_num, by norm_num, hind, ?_, ?_⟩
  · intro i j; simp [probReal_univ]
  · have hemp : {ω : (Fin 1 × Fin 1) → Bool |
        (1 - (4 : ℝ)) * (∏ _ : Fin 1, ∫ _ : (Fin 1 × Fin 1) → Bool, (-1 : ℝ) ∂P) ≤
        (∏ i : Fin 1, sampleMean (fun _ : Fin 1 ↦ (-1 : ℝ))) ∧
        (∏ i : Fin 1, sampleMean (fun _ : Fin 1 ↦ (-1 : ℝ))) ≤
          (1 + (4 : ℝ)) * (∏ _ : Fin 1, ∫ _ : (Fin 1 × Fin 1) → Bool, (-1 : ℝ) ∂P)} = ∅ := by
      rw [hM]
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hV ω]
      norm_num
    rw [hemp, measure_empty]

/-- Counterexample to `thm:dyer` (`app-theoretical-guarantees.tex:4-10`) even when `0 < ε` AND
`0 < 𝔼[U_i]` if almost-sure nonnegativity `0 ≤ᵐ U_i` is omitted: take `ℓ = 2`, `B = 225 / 2`,
`ε = 60`, and `t = 16 B ℓ / ε^2 = 1` on the product space `(Fin 2 × Fin 1) → Bool` with independent
draws taking values `-8` and `10` equally likely. Then `𝔼[U_i] = 1 > 0` and
`𝔼[U_i^2] = 82 ≤ (225 / 2) · 1^2 = B · (𝔼[U_i])^2`, yet `V_1 · V_2 ∈ {64, -80, 100}` never lies in
`[(1 - 60) · 1, (1 + 60) · 1] = [-59, 61]`, so the target event has probability `0 < 3 / 4`. -/
theorem errata_dyerFrieze_signed_pos_mean_counterexample :
    let μ : Fin 2 × Fin 1 → Measure Bool := fun _ ↦ unifBoolMeasure
    let P : Measure ((Fin 2 × Fin 1) → Bool) := Measure.pi μ
    let val : Bool → ℝ := fun b ↦ if b then 10 else -8
    let S : Fin 2 → Fin 1 → ((Fin 2 × Fin 1) → Bool) → ℝ := fun i j ω ↦ val (ω (i, j))
    let ε : ℝ := 60
    let B : ℝ := 225 / 2
    let V_hat : ((Fin 2 × Fin 1) → Bool) → ℝ :=
      fun ω ↦ ∏ i : Fin 2, sampleMean (fun j ↦ S i j ω)
    let M : ℝ := ∏ i : Fin 2, ∫ ω, S i 0 ω ∂P
    IsProbabilityMeasure P ∧ 0 < ε ∧ 0 ≤ B ∧ 16 * B * (2 : ℝ) / ε ^ 2 = (1 : ℝ) ∧
      iIndepFun (Function.uncurry S) P ∧
      (∀ i j, 0 < ∫ ω, S i j ω ∂P) ∧
      (∀ i j, ∫ ω, (S i j ω) ^ 2 ∂P ≤ B * (∫ ω, S i j ω ∂P) ^ 2) ∧
      P {ω | (1 - ε) * M ≤ V_hat ω ∧ V_hat ω ≤ (1 + ε) * M} = 0 := by
  dsimp only
  have : IsProbabilityMeasure unifBoolMeasure := PMF.toMeasure.isProbabilityMeasure _
  let μ : Fin 2 × Fin 1 → Measure Bool := fun _ ↦ unifBoolMeasure
  let P : Measure ((Fin 2 × Fin 1) → Bool) := Measure.pi μ
  let val : Bool → ℝ := fun b ↦ if b then 10 else -8
  let S : Fin 2 → Fin 1 → ((Fin 2 × Fin 1) → Bool) → ℝ := fun i j ω ↦ val (ω (i, j))
  have hprob : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun (Function.uncurry S) P :=
    iIndepFun_pi (X := fun _ ↦ val) fun _ ↦ (measurable_of_finite _).aemeasurable
  have hmean_ij : ∀ (i : Fin 2) (j : Fin 1), ∫ ω, S i j ω ∂P = 1 := by
    intro i j
    have hsm : StronglyMeasurable val := (measurable_of_finite _).stronglyMeasurable
    have hmap := integral_map_of_stronglyMeasurable (μ := P) (measurable_pi_apply (i, j)) hsm
    have hev : ∫ ω, S i j ω ∂P = ∫ b, val b ∂unifBoolMeasure := by
      rw [← hmap, (measurePreserving_eval μ (i, j)).map_eq]
    rw [hev, integral_unifBool]
    norm_num [val]
  have hsq_ij : ∀ (i : Fin 2) (j : Fin 1), ∫ ω, (S i j ω) ^ 2 ∂P = 82 := by
    intro i j
    let val2 : Bool → ℝ := fun b ↦ (val b) ^ 2
    have hsm : StronglyMeasurable val2 := (measurable_of_finite _).stronglyMeasurable
    have hmap := integral_map_of_stronglyMeasurable (μ := P) (measurable_pi_apply (i, j)) hsm
    have hev : ∫ ω, (S i j ω) ^ 2 ∂P = ∫ b, val2 b ∂unifBoolMeasure := by
      rw [← hmap, (measurePreserving_eval μ (i, j)).map_eq]
    rw [hev, integral_unifBool]
    norm_num [val2, val]
  have hM : (∏ i : Fin 2, ∫ ω, S i 0 ω ∂P) = 1 := by
    simp [hmean_ij]
  refine ⟨hprob, by norm_num, by norm_num, by norm_num, hind,
    fun i j ↦ by rw [hmean_ij]; norm_num,
    fun i j ↦ by rw [hsq_ij, hmean_ij]; norm_num, ?_⟩
  rw [hM]
  have hemp : {ω : (Fin 2 × Fin 1) → Bool |
      (1 - (60 : ℝ)) * 1 ≤ ∏ i : Fin 2, sampleMean (fun j ↦ S i j ω) ∧
      ∏ i : Fin 2, sampleMean (fun j ↦ S i j ω) ≤ (1 + (60 : ℝ)) * 1} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Fin.prod_univ_two,
      sampleMean_apply, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one, S, val]
    cases ω (0, 0) <;> cases ω (1, 0) <;> norm_num
  rw [hemp, measure_empty]

end Papers.arxiv_2403_05893

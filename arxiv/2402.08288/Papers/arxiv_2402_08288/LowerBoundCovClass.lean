module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.LouniciMinimaxAux
public import Papers.arxiv_2402_08288.LowerBoundMinimax

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Counterexamples Over the Loewner Covariance Class `covClassLe`

Documents why Part 1 of Theorem `thm:second_main_result` and Theorem `prop_lowerbound_strongterm`
(`main.tex`, L235–253 and L330–342) require the spectral class
`covClassSpec S` rather than the Loewner class `covClassLe S` (`𝒫_{⪯ S}`):

* `counterexample_strongterm_covClassLe`: counterexample showing that replacing `covClassSpec S`
  by `covClassLe S` (even together with `SatisfiesL4L2Equiv μ (3^(1/4))`, two-sided quadratic-form
  error `|·|`, positive-definite `S`, `N ≥ 18`, `hrank_idx`, `effectiveRank S ≤ N`, and
  `hrank_tail`) renders the strong-term lower bound false.
* `counterexample_second_main_result_part1_covClassLe`: analogous counterexample for Part 1 of
  Theorem `thm:second_main_result` with constant excess error `S_err ≡ s`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal MatrixOrder

/-! ### 1. Empirical Covariance Estimator and Finset Helpers -/

private noncomputable def empCovTop {d N : ℕ} (k₀ : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (_δ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    if i.1 < k₀ ∧ j.1 < k₀ then
      ((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j
    else 0

private lemma isCovEstimator_empCovTop {d N : ℕ} (k₀ : ℕ) :
    IsCovEstimator (empCovTop (d := d) (N := N) k₀) := by
  intro x δ _ _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [empCovTop, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    split_ifs with h1 h2 h2
    · exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ mul_comm _ _)
    · exact absurd ⟨h1.2, h1.1⟩ h2
    · exact absurd ⟨h2.2, h2.1⟩ h1
    · rfl
  · have hsum : star v ⬝ᵥ (empCovTop k₀ x δ) *ᵥ v =
        ((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N,
          (∑ i : Fin d, if i.1 < k₀ then v i * x m i else 0) ^ 2 := by
      let term (m : Fin N) (i j : Fin d) : ℝ :=
        if i.1 < k₀ ∧ j.1 < k₀ then
          ((1 : ℝ) / (N : ℝ)) * (v i * x m i * (v j * x m j))
        else 0
      have hterm : ∀ m : Fin N,
          ((1 : ℝ) / (N : ℝ)) * (∑ i : Fin d, if i.1 < k₀ then v i * x m i else 0) ^ 2 =
            ∑ i : Fin d, ∑ j : Fin d, term m i j := fun m ↦ by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : i.1 < k₀ <;> by_cases hj : j.1 < k₀ <;> simp [term, hi, hj]
      have hrhs_rw : ((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N,
          (∑ i : Fin d, if i.1 < k₀ then v i * x m i else 0) ^ 2 =
          ∑ m : Fin N, ∑ i : Fin d, ∑ j : Fin d, term m i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ hterm m
      rw [hrhs_rw]
      calc star v ⬝ᵥ (empCovTop k₀ x δ) *ᵥ v
          = ∑ i : Fin d, ∑ j : Fin d, ∑ m : Fin N, term m i j := by
            simp only [dotProduct, Matrix.mulVec, empCovTop, Matrix.of_apply, star_trivial,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hij : i.1 < k₀ ∧ j.1 < k₀
            · simp only [term, hij.1, hij.2, and_self, ↓reduceIte]
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
            · simp [term, hij]
        _ = ∑ i : Fin d, ∑ m : Fin N, ∑ j : Fin d, term m i j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : Fin N, ∑ i : Fin d, ∑ j : Fin d, term m i j := Finset.sum_comm
    rw [hsum]; positivity

private lemma measurable_empCovTop {d N : ℕ} (k₀ : ℕ) (δ : ℝ) :
    Measurable fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ empCovTop k₀ x δ := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [empCovTop, Matrix.of_apply]
  split_ifs
  · have hcoord : ∀ (m : Fin N) (idx : Fin d),
        Measurable fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x m idx := fun m idx ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) idx).comp (continuous_apply m)).measurable
    fun_prop
  · exact measurable_const

private lemma quadForm_empCovTop {d N : ℕ} (k₀ : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    quadForm (empCovTop k₀ x δ) u =
      ∑ i : Fin d, ∑ j : Fin d,
        if i.1 < k₀ ∧ j.1 < k₀ then
          u.ofLp i * u.ofLp j * (((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j)
        else 0 := by
  rw [quadForm_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, empCovTop, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  · ring

private lemma card_fin_Ico (d a b : ℕ) (_hab : a ≤ b) (hbd : b ≤ d) :
    (Finset.univ.filter (fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b)).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi; simp_all [Finset.mem_Ico]
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro m hm; simp only [Finset.mem_Ico] at hm; exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma sum_fin_eq_zero_add_tail {d : ℕ} (hd : 0 < d) (g : Fin d → ℝ) :
    (∑ i : Fin d, g i) = g ⟨0, hd⟩ + ∑ i : Fin d, (if 1 ≤ i.1 then g i else 0) := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ ⟨0, hd⟩)]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  exact ⟨fun h ↦ Nat.pos_of_ne_zero (fun h0 ↦ h (Fin.ext h0)),
    fun h he ↦ by have := congrArg Fin.val he; dsimp at this; omega⟩

private lemma abs_sum_mul_le_sqrt_sum_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |∑ i ∈ s, a i * b i| ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  calc |∑ i ∈ s, a i * b i| ^ 2
      ≤ (∑ i ∈ s, |a i * b i|) ^ 2 := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = (∑ i ∈ s, |a i| * |b i|) ^ 2 := by simp_rw [abs_mul]
    _ ≤ (∑ i ∈ s, |a i| ^ 2) * (∑ i ∈ s, |b i| ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ |a i|) (fun i ↦ |b i|)
    _ = (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by simp_rw [sq_abs]

/-! ### 2. Entrywise Second-Moment Bounds for Empirical Covariance -/

private lemma inner_single_right_eq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪y, EuclideanSpace.single i (1 : ℝ)⟫ = y.ofLp i := by
  rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]

private lemma covMatrix_entry_eq_integral {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) (i j : Fin d) :
    ∫ y : EuclideanSpace ℝ (Fin d), y.ofLp i * y.ofLp j ∂μ = TauCeti.covMatrix μ i j := by
  have hmean' : μ[id] = 0 := hmean
  have hbil := TauCeti.covarianceBilin_eq_covMatrix μ hμ2
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [covarianceBilin_apply hμ2, hmean'] at hbil
  have hcoord : ∀ (y : EuclideanSpace ℝ (Fin d)) (k : Fin d),
      ⟪EuclideanSpace.single k (1 : ℝ), y⟫ = y.ofLp k := fun y k ↦ by
    rw [real_inner_comm, inner_single_right_eq]
  have hlhs : (∫ x : EuclideanSpace ℝ (Fin d),
      ⟪EuclideanSpace.single i (1 : ℝ), x - 0⟫ *
        ⟪EuclideanSpace.single j (1 : ℝ), x - 0⟫ ∂μ) =
      ∫ y : EuclideanSpace ℝ (Fin d), y.ofLp i * y.ofLp j ∂μ :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_zero, hcoord y i, hcoord y j])
  have hrhs : ⟪EuclideanSpace.single i (1 : ℝ),
      (TauCeti.covMatrix μ).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫ =
      TauCeti.covMatrix μ i j := by
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, ← Matrix.toEuclideanCLM_apply]
    simp
  rw [← hlhs, hbil, hrhs]

private lemma marginalVar_single_eq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) (i : Fin d) :
    marginalVar μ (EuclideanSpace.single i 1) = TauCeti.covMatrix μ i i := by
  rw [marginalVar_def, ← covMatrix_entry_eq_integral hμ2 hmean i i]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [inner_single_right_eq, sq])

private lemma holderTriple_4_4_2 : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h1 : ((4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹).toReal = ((2 : ENNReal)⁻¹).toReal := by
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]; norm_num
  exact (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp h1⟩

private lemma memLp_four_coord {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h4 : MemLp id 4 μ) (i : Fin d) :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) 4 μ := by
  have h1 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦
      ⟪EuclideanSpace.single i (1 : ℝ), y⟫) 4 μ :=
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp_memLp' h4
  exact h1.ae_eq (ae_of_all _ fun y ↦ by rw [real_inner_comm, inner_single_right_eq])

private lemma integral_mul_sq_coord_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) (i j : Fin d) :
    ∫ y : EuclideanSpace ℝ (Fin d), y.ofLp i ^ 2 * y.ofLp j ^ 2 ∂μ ≤
      κ ^ 4 * TauCeti.covMatrix μ i i * TauCeti.covMatrix μ j j := by
  have : IsProbabilityMeasure μ := hL4.1
  have := holderTriple_4_4_2
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y.ofLp i ^ 2
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y.ofLp j ^ 2
  have hf2 : MemLp f 2 μ := by
    simpa [f, sq] using (memLp_four_coord hL4.2.1 i).fun_mul (memLp_four_coord hL4.2.1 i)
  have hg2 : MemLp g 2 μ := by
    simpa [g, sq] using (memLp_four_coord hL4.2.1 j).fun_mul (memLp_four_coord hL4.2.1 j)
  set A : ℝ := ∫ y, f y ^ 2 ∂μ
  set B : ℝ := ∫ y, g y ^ 2 ∂μ
  set C : ℝ := ∫ y, f y * g y ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ y, (t * f y - g y) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hintA : Integrable (fun y ↦ t ^ 2 * f y ^ 2) μ := hf2.integrable_sq.const_mul _
    have hintC : Integrable (fun y ↦ 2 * t * (f y * g y)) μ :=
      (hf2.integrable_mul hg2).const_mul (2 * t)
    have hintB : Integrable (fun y ↦ g y ^ 2) μ := hg2.integrable_sq
    have hsplit : ∫ y, (t * f y - g y) ^ 2 ∂μ = t ^ 2 * A - 2 * t * C + B := by
      calc ∫ y, (t * f y - g y) ^ 2 ∂μ
          = ∫ y, ((t ^ 2 * f y ^ 2 - 2 * t * (f y * g y)) + g y ^ 2) ∂μ :=
            integral_congr_ae (ae_of_all _ fun y ↦ by ring)
        _ = (∫ y, (t ^ 2 * f y ^ 2 - 2 * t * (f y * g y)) ∂μ) + ∫ y, g y ^ 2 ∂μ :=
            integral_add (hintA.sub hintC) hintB
        _ = ((∫ y, t ^ 2 * f y ^ 2 ∂μ) - ∫ y, 2 * t * (f y * g y) ∂μ) + ∫ y, g y ^ 2 ∂μ := by
            rw [integral_sub hintA hintC]
        _ = t ^ 2 * A - 2 * t * C + B := by
            rw [integral_const_mul, integral_const_mul]
    linarith
  have hsq_CS : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hne)
        have h := hquad ((B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_sub] at h
        have hs : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_pos.ne']
        linarith
      rw [hC0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h := mul_nonneg (hquad (C / A)) hA_pos.le
      have hs : ((C / A) ^ 2 * A - 2 * (C / A) * C + B) * A = A * B - C ^ 2 := by
        field_simp [hA_pos.ne']; ring
      linarith
  have hCS : C ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA_nn]
    exact Real.le_sqrt_of_sq_le hsq_CS
  have h4_bound : ∀ idx : Fin d,
      Real.sqrt (∫ y : EuclideanSpace ℝ (Fin d), (y.ofLp idx ^ 2) ^ 2 ∂μ) ≤
        κ ^ 2 * TauCeti.covMatrix μ idx idx := fun idx ↦ by
    have h4 := hL4.fourth_moment_le (EuclideanSpace.single idx 1)
    have heq4 : (∫ y : EuclideanSpace ℝ (Fin d), ⟪y, EuclideanSpace.single idx (1 : ℝ)⟫ ^ 4 ∂μ) =
        ∫ y : EuclideanSpace ℝ (Fin d), (y.ofLp idx ^ 2) ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun y ↦ by simp [inner_single_right_eq]; ring)
    rw [heq4, marginalVar_single_eq hL4.memLp_two hL4.2.2.1 idx] at h4
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (sq_nonneg κ)
      (marginalVar_single_eq hL4.memLp_two hL4.2.2.1 idx ▸ marginalVar_nonneg μ _),
      h4.trans_eq (by ring)⟩
  have hcov_i_nn : 0 ≤ κ ^ 2 * TauCeti.covMatrix μ i i :=
    mul_nonneg (sq_nonneg κ)
      (marginalVar_single_eq hL4.memLp_two hL4.2.2.1 i ▸ marginalVar_nonneg μ _)
  calc C ≤ Real.sqrt A * Real.sqrt B := hCS
    _ ≤ (κ ^ 2 * TauCeti.covMatrix μ i i) * (κ ^ 2 * TauCeti.covMatrix μ j j) :=
        mul_le_mul (h4_bound i) (h4_bound j) (Real.sqrt_nonneg B) hcov_i_nn
    _ = κ ^ 4 * TauCeti.covMatrix μ i i * TauCeti.covMatrix μ j j := by ring

private lemma sampleMean_coord_second_moment {d N : ℕ} (hN : 1 ≤ N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) (i j : Fin d) :
    let P_N : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin N ↦ μ
    Integrable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      (((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j - TauCeti.covMatrix μ i j) ^ 2) P_N ∧
    ∫ x : Fin N → EuclideanSpace ℝ (Fin d),
      (((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j - TauCeti.covMatrix μ i j) ^ 2 ∂P_N ≤
      (N : ℝ)⁻¹ * (κ ^ 4 * TauCeti.covMatrix μ i i * TauCeti.covMatrix μ j j) := by
  intro P_N
  have : IsProbabilityMeasure μ := hL4.1
  have := holderTriple_4_4_2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := TauCeti.covMatrix μ i j
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y.ofLp i * y.ofLp j - c
  have hw_meas : Measurable w := by
    have hci : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
    have hcj : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable
    fun_prop
  have hprod2 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i * y.ofLp j) 2 μ :=
    (memLp_four_coord hL4.2.1 i).fun_mul (memLp_four_coord hL4.2.1 j)
  have hw_mem2 : MemLp w 2 μ := hprod2.sub (memLp_const c)
  have hw_mean : ∫ y, w y ∂μ = 0 := by
    rw [integral_sub (hprod2.integrable one_le_two) (integrable_const c),
      covMatrix_entry_eq_integral hL4.memLp_two hL4.2.2.1 i j, integral_const, probReal_univ,
      one_smul, sub_self]
  have hw_var : ∫ y, w y ^ 2 ∂μ ≤
      κ ^ 4 * TauCeti.covMatrix μ i i * TauCeti.covMatrix μ j j := by
    have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i ^ 2 * y.ofLp j ^ 2) μ :=
      hprod2.integrable_sq.congr (ae_of_all _ fun y ↦ by ring)
    have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i * y.ofLp j) μ :=
      hprod2.integrable one_le_two
    have hint2c : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        2 * c * (y.ofLp i * y.ofLp j)) μ := hint1.const_mul (2 * c)
    have h1 : ∫ y, w y ^ 2 ∂μ ≤ ∫ y, y.ofLp i ^ 2 * y.ofLp j ^ 2 ∂μ := by
      have heq : ∫ y, w y ^ 2 ∂μ =
          (∫ y, y.ofLp i ^ 2 * y.ofLp j ^ 2 ∂μ) - c ^ 2 := by
        calc ∫ y, w y ^ 2 ∂μ
            = ∫ y, ((y.ofLp i ^ 2 * y.ofLp j ^ 2 - 2 * c * (y.ofLp i * y.ofLp j)) + c ^ 2) ∂μ :=
              integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [w]; ring)
          _ = (∫ y, (y.ofLp i ^ 2 * y.ofLp j ^ 2 - 2 * c * (y.ofLp i * y.ofLp j)) ∂μ) +
                ∫ _y : EuclideanSpace ℝ (Fin d), c ^ 2 ∂μ :=
              integral_add (hint2.sub hint2c) (integrable_const _)
          _ = ((∫ y, y.ofLp i ^ 2 * y.ofLp j ^ 2 ∂μ) -
                ∫ y, 2 * c * (y.ofLp i * y.ofLp j) ∂μ) + c ^ 2 := by
              rw [integral_sub hint2 hint2c, integral_const, probReal_univ, one_smul]
          _ = (∫ y, y.ofLp i ^ 2 * y.ofLp j ^ 2 ∂μ) - c ^ 2 := by
              rw [integral_const_mul, covMatrix_entry_eq_integral hL4.memLp_two hL4.2.2.1 i j]
              dsimp only [c]; ring
      linarith [sq_nonneg c]
    exact h1.trans (integral_mul_sq_coord_le hL4 i j)
  have hmp : ∀ m : Fin N, MeasurePreserving (Function.eval m) P_N μ :=
    fun m ↦ measurePreserving_eval (fun _ : Fin N ↦ μ) m
  have hsum2 : ∀ s : Finset (Fin N),
      MemLp (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ m ∈ s, w (x m)) 2 P_N := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ m ∈ insert a s, w (x m)) =
          (w ∘ Function.eval a) + fun x ↦ ∑ m ∈ s, w (x m) := by
        ext x; simp [Finset.sum_insert ha]
      rw [heq]; exact (hw_mem2.comp_measurePreserving (hmp a)).add ih
  have hdiff_eq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j - c) =
      fun x ↦ (N : ℝ)⁻¹ * ∑ m : Fin N, w (x m) := by
    ext x
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hsm2 : MemLp (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j - c) 2 P_N := by
    rw [hdiff_eq]; exact (hsum2 Finset.univ).const_mul (N : ℝ)⁻¹
  refine ⟨hsm2.integrable_sq, ?_⟩
  have hrew : ∀ x : Fin N → EuclideanSpace ℝ (Fin d),
      (((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j - c) ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ m₁ : Fin N, ∑ m₂ : Fin N, w (x m₁) * w (x m₂) := fun x ↦ by
    rw [congrFun hdiff_eq x, mul_pow, inv_pow, sq (∑ m : Fin N, w (x m)), Finset.sum_mul_sum]
  have hpi : ∀ m₁ m₂ : Fin N,
      Integrable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ w (x m₁) * w (x m₂)) P_N :=
    fun m₁ m₂ ↦ (hw_mem2.comp_measurePreserving (hmp m₁)).integrable_mul
      (hw_mem2.comp_measurePreserving (hmp m₂))
  simp_rw [hrew, integral_const_mul]
  rw [integral_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦ hpi m₁ m₂]
  have ht : ∀ m₁ m₂ : Fin N,
      ∫ x : Fin N → EuclideanSpace ℝ (Fin d), w (x m₁) * w (x m₂) ∂P_N =
        if m₁ = m₂ then ∫ y, w y ^ 2 ∂μ else 0 := fun m₁ m₂ ↦ by
    by_cases hij : m₁ = m₂
    · subst hij; simp only [ite_true, ← sq]
      have h := integral_map (μ := P_N) (hmp m₁).measurable.aemeasurable
        (hw_meas.pow_const 2).aestronglyMeasurable
      rw [(hmp m₁).map_eq] at h; exact h.symm
    · simp only [hij, ite_false]
      have hind : IndepFun (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ w (x m₁))
          (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ w (x m₂)) P_N :=
        ((iIndepFun_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ a ↦ a)
          (fun _ ↦ aemeasurable_id)).indepFun hij).comp hw_meas hw_meas
      have hm1 : ∫ x : Fin N → EuclideanSpace ℝ (Fin d), w (x m₁) ∂P_N = 0 := by
        have h := integral_map (μ := P_N) (hmp m₁).measurable.aemeasurable
          hw_meas.aestronglyMeasurable
        rw [(hmp m₁).map_eq] at h; rw [← h, hw_mean]
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind
        (hw_meas.comp (measurable_pi_apply m₁)).aestronglyMeasurable
        (hw_meas.comp (measurable_pi_apply m₂)).aestronglyMeasurable, hm1, zero_mul]
  have hs : ∑ m₁ : Fin N, ∫ x : Fin N → EuclideanSpace ℝ (Fin d),
      (∑ m₂ : Fin N, w (x m₁) * w (x m₂)) ∂P_N = (N : ℝ) * ∫ y, w y ^ 2 ∂μ := by
    calc _ = ∑ m₁ : Fin N, ∑ m₂ : Fin N,
            ∫ x : Fin N → EuclideanSpace ℝ (Fin d), w (x m₁) * w (x m₂) ∂P_N :=
          Finset.sum_congr rfl fun m₁ _ ↦ integral_finsetSum _ fun m₂ _ ↦ hpi m₁ m₂
      _ = ∑ m₁ : Fin N, ∑ m₂ : Fin N, (if m₁ = m₂ then ∫ y, w y ^ 2 ∂μ else 0) :=
          Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ht m₁ m₂
      _ = (N : ℝ) * ∫ y, w y ^ 2 ∂μ := by simp
  rw [hs, show ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∫ y, w y ^ 2 ∂μ) =
    (N : ℝ)⁻¹ * ∫ y, w y ^ 2 ∂μ by field_simp [hN_pos.ne']]
  exact mul_le_mul_of_nonneg_left hw_var (by positivity)

/-! ### 3. PSD Loewner Dominance Bounds on `covClassLe` -/

private lemma abs_inner_posSemidef_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (a b : EuclideanSpace ℝ (Fin d)) :
    |⟪a, A.toEuclideanLin b⟫| ≤ Real.sqrt (quadForm A a) * Real.sqrt (quadForm A b) := by
  have hqa_nn : 0 ≤ quadForm A a := quadForm_nonneg_of_posSemidef hA a
  have hqb_nn : 0 ≤ quadForm A b := quadForm_nonneg_of_posSemidef hA b
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * quadForm A a + 2 * t * ⟪a, A.toEuclideanLin b⟫ +
      quadForm A b := fun t ↦ by
    have hnn := quadForm_nonneg_of_posSemidef hA (t • a + b)
    rw [quadForm_add_eq hA.isHermitian (t • a) b, quadForm_smul] at hnn
    simp only [inner_smul_left, conj_trivial] at hnn
    linarith
  have hsq : ⟪a, A.toEuclideanLin b⟫ ^ 2 ≤ quadForm A a * quadForm A b := by
    by_cases ha0 : quadForm A a = 0
    · have hin0 : ⟪a, A.toEuclideanLin b⟫ = 0 := by
        by_contra hne
        have h := hquad (-(quadForm A b + 1) / (2 * ⟪a, A.toEuclideanLin b⟫))
        rw [ha0, mul_zero, zero_add] at h
        have hs : 2 * (-(quadForm A b + 1) / (2 * ⟪a, A.toEuclideanLin b⟫)) *
            ⟪a, A.toEuclideanLin b⟫ = -(quadForm A b + 1) := by field_simp [hne]
        linarith
      rw [hin0, ha0]; norm_num
    · have ha_pos : 0 < quadForm A a := lt_of_le_of_ne hqa_nn (Ne.symm ha0)
      have h := mul_nonneg (hquad (-⟪a, A.toEuclideanLin b⟫ / quadForm A a)) ha_pos.le
      have hs : ((-⟪a, A.toEuclideanLin b⟫ / quadForm A a) ^ 2 * quadForm A a +
          2 * (-⟪a, A.toEuclideanLin b⟫ / quadForm A a) * ⟪a, A.toEuclideanLin b⟫ +
          quadForm A b) * quadForm A a =
          quadForm A a * quadForm A b - ⟪a, A.toEuclideanLin b⟫ ^ 2 := by
        field_simp [ha_pos.ne']; ring
      linarith
  rw [← Real.sqrt_mul hqa_nn, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma quadForm_le_of_sub_posSemidef {d : ℕ} {S A : Matrix (Fin d) (Fin d) ℝ}
    (hsub : (S - A).PosSemidef) (u : EuclideanSpace ℝ (Fin d)) :
    quadForm A u ≤ quadForm S u := by
  have h := quadForm_nonneg_of_posSemidef hsub u
  rw [quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right] at h
  rw [quadForm_def, quadForm_def]
  linarith

private lemma quadForm_diagonal_eq {d : ℕ} (f : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    quadForm (Matrix.diagonal f) u = ∑ i : Fin d, f i * u.ofLp i ^ 2 := by
  rw [quadForm_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma diag_entry_le_of_covClassLe {d : ℕ} {f : Fin d → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ covClassLe (Matrix.diagonal f)) (i : Fin d) :
    0 ≤ TauCeti.covMatrix μ i i ∧ TauCeti.covMatrix μ i i ≤ f i := by
  have : IsProbabilityMeasure μ := hμ.1
  have hcov_psd : (TauCeti.covMatrix μ).PosSemidef := TauCeti.posSemidef_covMatrix μ hμ.2.1
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have h1 : 0 ≤ quadForm (TauCeti.covMatrix μ) e := quadForm_nonneg_of_posSemidef hcov_psd e
  have h2 : quadForm (TauCeti.covMatrix μ) e ≤ quadForm (Matrix.diagonal f) e :=
    quadForm_le_of_sub_posSemidef hμ.2.2.2 e
  have hqcov : quadForm (TauCeti.covMatrix μ) e = TauCeti.covMatrix μ i i := by
    rw [← marginalVar_single_eq hμ.2.1 hμ.2.2.1 i,
      marginalVar_eq_quadForm_covMatrix hμ.2.1 hμ.2.2.1]
  have hqS : quadForm (Matrix.diagonal f) e = f i := by
    rw [quadForm_diagonal_eq]
    simp [e, PiLp.single_apply]
  rw [hqcov] at h1 h2
  rw [hqS] at h2
  exact ⟨h1, h2⟩

/-! ### 4. Ordered Eigenvalues of Antitone Diagonal Matrices -/

private lemma orderedEigenvalue_diagonal_of_antitone {d : ℕ} {f : Fin d → ℝ}
    (hf : ∀ i j : Fin d, i.1 ≤ j.1 → f j ≤ f i) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    orderedEigenvalue (Matrix.diagonal f) k = f ⟨k - 1, by omega⟩ := by
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal f
  have hS_herm : S.IsHermitian := by
    ext i j
    simp only [S, Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    split_ifs <;> simp_all [eq_comm]
  let e_fin : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have hquad_eig : ∀ x : EuclideanSpace ℝ (Fin d),
      quadForm S x =
        ∑ i : Fin d, hS_herm.eigenvalues i * (hS_herm.eigenvectorBasis.repr x i) ^ 2 := fun x ↦ by
    have hrep := (hS_herm.eigenvectorBasis.sum_repr x).symm
    conv_lhs => rw [quadForm_def, hrep]
    simpa [Real.norm_eq_abs, sq_abs] using
      Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hS_herm
        (fun i ↦ hS_herm.eigenvectorBasis.repr x i)
  have hle_all : ∀ m : Fin d,
      f m ≤ hS_herm.eigenvalues₀ ⟨m.1, by rw [Fintype.card_fin]; exact m.2⟩ := by
    intro m
    let vVec : Fin (m.1 + 1) → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ EuclideanSpace.single ⟨j.1, by omega⟩ 1
    have hv_orth : Orthonormal ℝ vVec := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      simp only [vVec, EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.ext_iff]
      split_ifs <;> simp_all
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range vVec)
    have hfinV : Module.finrank ℝ V = m.1 + 1 := by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
    have hV_coord : ∀ x ∈ V, ∀ i : Fin d, m.1 < i.1 → x.ofLp i = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        intro i hi
        have hne : (⟨j.1, by omega⟩ : Fin d) ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [vVec, hne]
      | zero => intro i _; simp
      | add x y _ _ hx hy => intro i hi; simp [hx i hi, hy i hi]
      | smul a x _ hx => intro i hi; simp [hx i hi]
    have hV_quad : ∀ x ∈ V, f m * ‖x‖ ^ 2 ≤ quadForm S x := fun x hx ↦ by
      rw [quadForm_diagonal_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      by_cases him : i.1 ≤ m.1
      · exact mul_le_mul_of_nonneg_right (hf i m him) (sq_nonneg _)
      · simp [hV_coord x hx i (by omega)]
    let wVec : Fin (d - m.1) → EuclideanSpace ℝ (Fin d) :=
      fun r ↦ hS_herm.eigenvectorBasis (e_fin ⟨m.1 + r.1, by rw [Fintype.card_fin]; omega⟩)
    have hw_orth : Orthonormal ℝ wVec := by
      rw [orthonormal_iff_ite]
      intro r₁ r₂
      by_cases hr : r₁ = r₂
      · subst hr; simp [wVec, hS_herm.eigenvectorBasis.orthonormal.1 _]
      · have hne : e_fin ⟨m.1 + r₁.1, by rw [Fintype.card_fin]; omega⟩ ≠
            e_fin ⟨m.1 + r₂.1, by rw [Fintype.card_fin]; omega⟩ := fun he ↦ by
          have hv := congrArg Fin.val (e_fin.injective he)
          dsimp at hv
          exact hr (Fin.ext (by omega))
        simp [wVec, hr, hS_herm.eigenvectorBasis.orthonormal.2 hne]
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range wVec)
    have hfinW : Module.finrank ℝ W = d - m.1 := by
      rw [finrank_span_eq_card hw_orth.linearIndependent, Fintype.card_fin]
    have hW_repr : ∀ x ∈ W, ∀ i : Fin d,
        (e_fin.symm i).1 < m.1 → hS_herm.eigenvectorBasis.repr x i = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨r, rfl⟩ := hy
        intro i hi
        let idx₀ : Fin d := e_fin ⟨m.1 + r.1, by rw [Fintype.card_fin]; omega⟩
        have hne : idx₀ ≠ i := fun h ↦ by
          have hsym := congrArg (fun z : Fin d ↦ (e_fin.symm z).1) h
          simp only [idx₀, Equiv.symm_apply_apply] at hsym; omega
        change (hS_herm.eigenvectorBasis.repr (hS_herm.eigenvectorBasis idx₀)).ofLp i = 0
        rw [hS_herm.eigenvectorBasis.repr_self, PiLp.single_apply, ite_eq_right (Ne.symm hne)]
      | zero => intro i _; simp
      | add x y _ _ hx hy => intro i hi; simp [hx i hi, hy i hi]
      | smul a x _ hx => intro i hi; simp [hx i hi]
    have hW_quad : ∀ x ∈ W,
        quadForm S x ≤
          hS_herm.eigenvalues₀ ⟨m.1, by rw [Fintype.card_fin]; exact m.2⟩ * ‖x‖ ^ 2 :=
      fun x hx ↦ by
        rw [hquad_eig]
        have hnorm_x : (∑ i : Fin d, (hS_herm.eigenvectorBasis.repr x i) ^ 2) = ‖x‖ ^ 2 := by
          have hn : ‖hS_herm.eigenvectorBasis.repr x‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [LinearIsometryEquiv.norm_map]
          rw [EuclideanSpace.norm_sq_eq] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
        rw [← hnorm_x, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases him : (e_fin.symm i).1 < m.1
        · simp [hW_repr x hx i him]
        · have heig_eq : hS_herm.eigenvalues i = hS_herm.eigenvalues₀ (e_fin.symm i) := rfl
          rw [heig_eq]
          exact mul_le_mul_of_nonneg_right
            (hS_herm.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (not_lt.mp him))) (sq_nonneg _)
    have hinf_pos : 0 < Module.finrank ℝ (V ⊓ W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
      have hsup : Module.finrank ℝ (V ⊔ W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≤ d :=
        (Submodule.finrank_le (V ⊔ W)).trans_eq finrank_euclideanSpace_fin
      omega
    have hinf_ne : (V ⊓ W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊥ := fun h ↦ by
      rw [h, finrank_bot] at hinf_pos; omega
    obtain ⟨x, hx, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    exact le_of_mul_le_mul_right ((hV_quad x hx.1).trans (hW_quad x hx.2))
      (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))
  have hsum_eq : (∑ m : Fin d, f m) =
      ∑ m : Fin d, hS_herm.eigenvalues₀ ⟨m.1, by rw [Fintype.card_fin]; exact m.2⟩ := by
    have h1 : (∑ m : Fin d, f m) = S.trace := by simp [S, Matrix.trace_diagonal]
    rw [h1, ← sum_orderedEigenvalue_eq_trace hS_herm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [orderedEigenvalue_of_mem hS_herm (by omega) (by omega)]
    exact congrArg hS_herm.eigenvalues₀ (Fin.ext rfl)
  have heq_all := (Finset.sum_eq_sum_iff_of_le fun m _ ↦ hle_all m).mp hsum_eq
  rw [orderedEigenvalue_of_mem hS_herm hk1 hkd]
  exact (heq_all ⟨k - 1, by omega⟩ (Finset.mem_univ _)).symm

/-! ### 5. Probability Bound on `covClassLe` for `empCovTop` -/

private lemma probReal_gt_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_int : Integrable Z P) {c p : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hE : ∫ ω, Z ω ∂P ≤ c * p) :
    P.real {ω | c < Z ω} ≤ p := by
  by_cases hc0 : c = 0
  · subst hc0; rw [zero_mul] at hE
    have hae := (integral_eq_zero_iff_of_nonneg hZ_nn hZ_int).mp
      (le_antisymm hE (integral_nonneg hZ_nn))
    have hm0 : P {ω | (0 : ℝ) < Z ω} = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hae.mono fun ω hω ↦ by simp [hω])
    simpa [measureReal_def, hm0] using hp
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hsub : {ω | c < Z ω} ⊆ {ω | c ≤ Z ω} := fun ω (h : c < Z ω) ↦ le_of_lt h
    have h1 : c * P.real {ω | c < Z ω} ≤ c * P.real {ω | c ≤ Z ω} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) hc
    have h2 : c * P.real {ω | c ≤ Z ω} ≤ ∫ ω, Z ω ∂P := by
      simpa [measureReal_def] using
        mul_meas_ge_le_integral_of_nonneg (ae_of_all P hZ_nn) hZ_int c
    exact le_of_mul_le_mul_left ((h1.trans h2).trans hE) hc_pos

private lemma quadForm_coord_sq_le_two_marginalVar_add_two {d : ℕ} (hd : 0 < d)
    {f : Fin d → ℝ} (hf1 : ∀ i : Fin d, i.1 ≠ 0 → f i ≤ 1)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ∈ covClassLe (Matrix.diagonal f))
    (u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ unitSphere d) :
    u.ofLp ⟨0, hd⟩ ^ 2 * TauCeti.covMatrix μ ⟨0, hd⟩ ⟨0, hd⟩ ≤
      2 * marginalVar μ u + 2 := by
  have : IsProbabilityMeasure μ := hμ.1
  let i₀ : Fin d := ⟨0, hd⟩
  set S_μ : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix μ
  have hcov_psd : S_μ.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ.2.1
  have hu_sq : ∑ i : Fin d, u.ofLp i ^ 2 = 1 := by
    have hn : ‖u‖ ^ 2 = 1 := by rw [mem_unitSphere_iff.mp hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  let u₀_vec : EuclideanSpace ℝ (Fin d) := u.ofLp i₀ • EuclideanSpace.single i₀ 1
  let w : EuclideanSpace ℝ (Fin d) := u - u₀_vec
  have hquad_S_w : quadForm (Matrix.diagonal f) w ≤ 1 := by
    rw [quadForm_diagonal_eq, ← hu_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp [w, u₀_vec, sq_nonneg]
    · have hw_eq : w.ofLp i = u.ofLp i := by simp [w, u₀_vec, hi]
      rw [hw_eq]
      calc f i * u.ofLp i ^ 2 ≤ 1 * u.ofLp i ^ 2 :=
            mul_le_mul_of_nonneg_right (hf1 i (fun h ↦ hi (Fin.ext h))) (sq_nonneg _)
        _ = u.ofLp i ^ 2 := one_mul _
  have hquad_cov_w_nn : 0 ≤ quadForm S_μ w := quadForm_nonneg_of_posSemidef hcov_psd w
  have hquad_cov_w_le : quadForm S_μ w ≤ 1 :=
    (quadForm_le_of_sub_posSemidef hμ.2.2.2 w).trans hquad_S_w
  have hquad_u₀ : quadForm S_μ u₀_vec = u.ofLp i₀ ^ 2 * S_μ i₀ i₀ := by
    rw [quadForm_smul, ← marginalVar_eq_quadForm_covMatrix hμ.2.1 hμ.2.2.1,
      marginalVar_single_eq hμ.2.1 hμ.2.2.1 i₀]
  have hvar_u : marginalVar μ u = quadForm S_μ (u₀_vec + w) := by
    rw [marginalVar_eq_quadForm_covMatrix hμ.2.1 hμ.2.2.1, show u₀_vec + w = u by simp [w]]
  rw [quadForm_add_eq hcov_psd.isHermitian u₀_vec w] at hvar_u
  have hcs := abs_inner_posSemidef_le hcov_psd u₀_vec w
  set A_sq : ℝ := Real.sqrt (quadForm S_μ u₀_vec)
  set B_sq : ℝ := Real.sqrt (quadForm S_μ w)
  have hsq1 : A_sq ^ 2 = u.ofLp i₀ ^ 2 * S_μ i₀ i₀ := by
    rw [← hquad_u₀]; exact Real.sq_sqrt (quadForm_nonneg_of_posSemidef hcov_psd u₀_vec)
  have hsq2 : B_sq ^ 2 = quadForm S_μ w := Real.sq_sqrt hquad_cov_w_nn
  have h1 : -⟪u₀_vec, S_μ.toEuclideanLin w⟫ ≤ |⟪u₀_vec, S_μ.toEuclideanLin w⟫| := neg_le_abs _
  have hsq_nonneg : 0 ≤ (A_sq - 2 * B_sq) ^ 2 := sq_nonneg _
  nlinarith

private lemma quadForm_empCovTop_sub_expand {d N : ℕ} (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (hk₀d : k₀ ≤ d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    let S_μ : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix μ
    let i₀ : Fin d := ⟨0, by omega⟩
    let I₂ : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ 1 ≤ j.1 ∧ j.1 < k₀)
    let Δ : Fin d → Fin d → ℝ :=
      fun i j ↦ ((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j - S_μ i j
    let u_head : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if i.1 < k₀ then u.ofLp i else 0)
    let u_tail : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if i.1 < k₀ then 0 else u.ofLp i)
    quadForm (empCovTop k₀ x δ - S_μ) u =
      u.ofLp i₀ ^ 2 * Δ i₀ i₀ +
      2 * u.ofLp i₀ * (∑ j ∈ I₂, u.ofLp j * Δ i₀ j) +
      (∑ i ∈ I₂, ∑ j ∈ I₂, u.ofLp i * u.ofLp j * Δ i j) -
      (2 * ⟪u_head, S_μ.toEuclideanLin u_tail⟫ + quadForm S_μ u_tail) := by
  intro S_μ i₀ I₂ Δ u_head u_tail
  have hcov_psd : S_μ.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ2
  have hu_split : u = u_head + u_tail := by
    ext i; simp only [u_head, u_tail, PiLp.add_apply]; split_ifs <;> ring
  have hquad_emp_eq : quadForm (empCovTop k₀ x δ) u = quadForm (empCovTop k₀ x δ) u_head := by
    rw [quadForm_empCovTop, quadForm_empCovTop]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hij
      · simp [u_head, hij.1, hij.2]
      · rfl
  have hsub_head : quadForm (empCovTop k₀ x δ - S_μ) u =
      quadForm (empCovTop k₀ x δ - S_μ) u_head -
        (2 * ⟪u_head, S_μ.toEuclideanLin u_tail⟫ + quadForm S_μ u_tail) := by
    have h1 : quadForm (empCovTop k₀ x δ - S_μ) u =
      quadForm (empCovTop k₀ x δ) u - quadForm S_μ u := by
      rw [quadForm_def, quadForm_def, quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right]
    have h2 : quadForm (empCovTop k₀ x δ - S_μ) u_head =
        quadForm (empCovTop k₀ x δ) u_head - quadForm S_μ u_head := by
      rw [quadForm_def, quadForm_def, quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right]
    have h3 : quadForm S_μ u = quadForm S_μ u_head + quadForm S_μ u_tail +
        2 * ⟪u_head, S_μ.toEuclideanLin u_tail⟫ := by
      rw [hu_split]; exact quadForm_add_eq hcov_psd.isHermitian u_head u_tail
    linarith
  let I₀ : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ j.1 < k₀)
  have hi₀_not_mem : i₀ ∉ I₂ := by simp [I₂, i₀]
  have hI₀_eq : I₀ = insert i₀ I₂ := by
    ext j
    simp only [I₀, I₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    dsimp [i₀]; omega
  have hq_head_sum : quadForm (empCovTop k₀ x δ - S_μ) u_head =
      ∑ i ∈ I₀, ∑ j ∈ I₀, u.ofLp i * u.ofLp j * Δ i j := by
    have h1 : quadForm (empCovTop k₀ x δ - S_μ) u_head =
        quadForm (empCovTop k₀ x δ) u_head - quadForm S_μ u_head := by
      rw [quadForm_def, quadForm_def, quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right]
    have hqcov : quadForm S_μ u_head =
        ∑ i : Fin d, ∑ j : Fin d,
          if i.1 < k₀ ∧ j.1 < k₀ then u.ofLp i * u.ofLp j * S_μ i j else 0 := by
      rw [quadForm_eq_dotProduct]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        by_cases hi : i.1 < k₀ <;> by_cases hj : j.1 < k₀ <;> simp [u_head, hi, hj]; ring
    have hqφ : quadForm (empCovTop k₀ x δ) u_head =
        ∑ i : Fin d, ∑ j : Fin d,
          if i.1 < k₀ ∧ j.1 < k₀ then
            u.ofLp i * u.ofLp j * (((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j)
          else 0 := by
      rw [quadForm_empCovTop]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with hij
        · simp [u_head, hij.1, hij.2]
        · rfl
    have hsub_if : quadForm (empCovTop k₀ x δ - S_μ) u_head =
        ∑ i : Fin d, ∑ j : Fin d,
          if i.1 < k₀ ∧ j.1 < k₀ then u.ofLp i * u.ofLp j * Δ i j else 0 := by
      rw [h1, hqφ, hqcov, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · dsimp only [Δ]; ring
      · ring
    have hsplit_if : (∑ i : Fin d, ∑ j : Fin d,
        if i.1 < k₀ ∧ j.1 < k₀ then u.ofLp i * u.ofLp j * Δ i j else 0) =
        ∑ i : Fin d, if i.1 < k₀ then
          ∑ j : Fin d, if j.1 < k₀ then u.ofLp i * u.ofLp j * Δ i j else 0 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 < k₀ <;> simp [hi]
    rw [hsub_if, hsplit_if]
    simp only [I₀, Finset.sum_filter]
  have hsym_Δ : ∀ i : Fin d, Δ i i₀ = Δ i₀ i := fun i ↦ by
    dsimp only [Δ, S_μ]
    rw [Finset.sum_congr rfl fun m _ ↦ mul_comm (x m i) (x m i₀),
      ← covMatrix_entry_eq_integral hμ2 hmean i i₀, ← covMatrix_entry_eq_integral hμ2 hmean i₀ i,
      integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)]
  rw [hsub_head, hq_head_sum, hI₀_eq, Finset.sum_insert hi₀_not_mem]
  simp_rw [Finset.sum_insert hi₀_not_mem]
  rw [Finset.sum_add_distrib]
  have hcross : (∑ i ∈ I₂, u.ofLp i * u.ofLp i₀ * Δ i i₀) +
      (∑ j ∈ I₂, u.ofLp i₀ * u.ofLp j * Δ i₀ j) =
      2 * u.ofLp i₀ * (∑ j ∈ I₂, u.ofLp j * Δ i₀ j) := by
    have heq1 : (∑ i ∈ I₂, u.ofLp i * u.ofLp i₀ * Δ i i₀) =
        ∑ j ∈ I₂, u.ofLp i₀ * u.ofLp j * Δ i₀ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hsym_Δ j]; ring
    rw [heq1, Finset.mul_sum]
    have heq2 : ∑ j ∈ I₂, 2 * u.ofLp i₀ * (u.ofLp j * Δ i₀ j) =
        2 * ∑ j ∈ I₂, u.ofLp i₀ * u.ofLp j * Δ i₀ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hsq0 : u.ofLp i₀ * u.ofLp i₀ * Δ i₀ i₀ = u.ofLp i₀ ^ 2 * Δ i₀ i₀ := by ring
  linarith

private lemma empCovTop_prob_bound {k₀ K N : ℕ} (hk₀ : 1 ≤ k₀) (hK : 1 ≤ K) (hN : 1 ≤ N)
    {M₁ ε s : ℝ} (hM₁ : 1 ≤ M₁) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (_hs : 0 < s)
    (hN_bound : (48 + 24 * (k₀ : ℝ)) / Real.sqrt (N : ℝ) < s / 2)
    (hε_bound : 2 * Real.sqrt (M₁ * ε) + ε < s / 2) :
    let d : ℕ := k₀ + K
    let diagEntry : Fin d → ℝ := fun i ↦ if i.1 = 0 then M₁ else if i.1 < k₀ then 1 else ε
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal diagEntry
    let φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ := empCovTop k₀
    let γ : ℝ := 100
    let κ : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
    let δ : ℝ := 1 / 16
    ∀ μ ∈ covClassLe S, SatisfiesL4L2Equiv μ κ →
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x | ∃ u ∈ unitSphere d,
          γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
            |quadForm (φ x δ - TauCeti.covMatrix μ) u|} ≤ δ := by
  intro d diagEntry S φ γ κ δ μ hμ hL4
  have : IsProbabilityMeasure μ := hμ.1
  set P_N : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin N ↦ μ
  set S_μ : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix μ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ4 : κ ^ 4 = 3 := by
    dsimp only [κ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hκ2_sq : Real.sqrt 48 * κ ^ 2 = 12 := by
    have h48 : Real.sqrt 48 = 4 * Real.sqrt 3 := by
      rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hκ2 : κ ^ 2 = Real.sqrt 3 := by
      dsimp only [κ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    rw [h48, hκ2, mul_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt_log_gt1 : 1 < Real.sqrt (Real.log (1 / δ)) := by
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp2 : Real.exp 2 < 16 := by
      have hpow : (Real.exp 1) ^ 2 < 3 ^ 2 := by gcongr
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have hlog1 : 1 < Real.log (1 / δ) := by
      rw [show (1 / δ : ℝ) = 16 by norm_num [δ]]
      calc (1 : ℝ) < 2 := by norm_num
        _ = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ < Real.log 16 := Real.log_lt_log (Real.exp_pos 2) hexp2
    nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hlog1
  have hdiag_le : ∀ i : Fin d, 0 ≤ S_μ i i ∧ S_μ i i ≤ diagEntry i :=
    fun i ↦ diag_entry_le_of_covClassLe hμ i
  let i₀ : Fin d := ⟨0, by omega⟩
  let I₂ : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ 1 ≤ j.1 ∧ j.1 < k₀)
  have hI₂_card : (I₂.card : ℝ) ≤ (k₀ : ℝ) := by
    rw [card_fin_Ico d 1 k₀ hk₀ (by omega)]
    exact_mod_cast Nat.sub_le k₀ 1
  let Δ : (Fin N → EuclideanSpace ℝ (Fin d)) → Fin d → Fin d → ℝ :=
    fun x i j ↦ ((1 : ℝ) / (N : ℝ)) * ∑ m : Fin N, x m i * x m j - S_μ i j
  -- Bad event 1: (0, 0) entry
  set t₁ : ℝ := Real.sqrt (48 / (N : ℝ)) * κ ^ 2 * S_μ i₀ i₀
  let E₁ : Set (Fin N → EuclideanSpace ℝ (Fin d)) := {x | t₁ < |Δ x i₀ i₀|}
  have hE₁_prob : P_N.real E₁ ≤ 1 / 48 := by
    obtain ⟨hint1, hsm1⟩ := sampleMean_coord_second_moment hN hL4 i₀ i₀
    have ht₁_sq : t₁ ^ 2 * (1 / 48 : ℝ) = (N : ℝ)⁻¹ * (κ ^ 4 * S_μ i₀ i₀ * S_μ i₀ i₀) := by
      dsimp only [t₁]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsub : E₁ ⊆ {x | t₁ ^ 2 < Δ x i₀ i₀ ^ 2} := fun x hx ↦ by
      simp only [E₁, Set.mem_ofPred_eq] at hx ⊢
      rw [← sq_abs (Δ x i₀ i₀)]
      exact pow_lt_pow_left₀ hx (mul_nonneg (by positivity) (hdiag_le i₀).1) two_ne_zero
    exact (measureReal_mono hsub (measure_ne_top P_N _)).trans
      (probReal_gt_le_of_integral_le (fun _ ↦ sq_nonneg _) hint1 (sq_nonneg t₁) (by norm_num)
        (hsm1.trans_eq ht₁_sq.symm))
  -- Bad event 2: cross entries (0, j) for j ∈ I₂
  let S_cross : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦ ∑ j ∈ I₂, Δ x i₀ j ^ 2
  set t₂ : ℝ := 48 * (k₀ : ℝ) * κ ^ 4 / (N : ℝ) * S_μ i₀ i₀
  let E₂ : Set (Fin N → EuclideanSpace ℝ (Fin d)) := {x | t₂ < S_cross x}
  have hE₂_prob : P_N.real E₂ ≤ 1 / 48 := by
    have hS_nn : ∀ x, 0 ≤ S_cross x := fun x ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hint_term : ∀ j ∈ I₂, Integrable (fun x ↦ Δ x i₀ j ^ 2) P_N := fun j _ ↦
      (sampleMean_coord_second_moment hN hL4 i₀ j).1
    have hE_cross : ∫ x, S_cross x ∂P_N ≤ t₂ * (1 / 48 : ℝ) := by
      rw [integral_finsetSum I₂ hint_term]
      have hterm_le : ∀ j ∈ I₂, ∫ x, Δ x i₀ j ^ 2 ∂P_N ≤ κ ^ 4 / (N : ℝ) * S_μ i₀ i₀ := by
        intro j hj
        simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj_le1 : S_μ j j ≤ 1 := by
          have h := (hdiag_le j).2
          dsimp [diagEntry] at h
          rwa [ite_eq_right (by omega : j.1 ≠ 0), ite_eq_left hj.2] at h
        have hnn : 0 ≤ (N : ℝ)⁻¹ * (κ ^ 4 * S_μ i₀ i₀) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity) (hdiag_le i₀).1)
        calc ∫ x, Δ x i₀ j ^ 2 ∂P_N
            ≤ (N : ℝ)⁻¹ * (κ ^ 4 * S_μ i₀ i₀ * S_μ j j) :=
              (sampleMean_coord_second_moment hN hL4 i₀ j).2
          _ = ((N : ℝ)⁻¹ * (κ ^ 4 * S_μ i₀ i₀)) * S_μ j j := by ring
          _ ≤ ((N : ℝ)⁻¹ * (κ ^ 4 * S_μ i₀ i₀)) * 1 := mul_le_mul_of_nonneg_left hj_le1 hnn
          _ = κ ^ 4 / (N : ℝ) * S_μ i₀ i₀ := by ring
      calc ∑ j ∈ I₂, ∫ x, Δ x i₀ j ^ 2 ∂P_N
          ≤ ∑ _j ∈ I₂, κ ^ 4 / (N : ℝ) * S_μ i₀ i₀ := Finset.sum_le_sum hterm_le
        _ = (I₂.card : ℝ) * (κ ^ 4 / (N : ℝ) * S_μ i₀ i₀) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k₀ : ℝ) * (κ ^ 4 / (N : ℝ) * S_μ i₀ i₀) :=
            mul_le_mul_of_nonneg_right hI₂_card (mul_nonneg (by positivity) (hdiag_le i₀).1)
        _ = t₂ * (1 / 48 : ℝ) := by dsimp only [t₂]; ring
    exact probReal_gt_le_of_integral_le hS_nn (integrable_finsetSum I₂ hint_term)
      (mul_nonneg (by positivity) (hdiag_le i₀).1) (by norm_num) hE_cross
  -- Bad event 3: U₂ block (i, j ∈ I₂)
  let S_U2 : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ ∑ i ∈ I₂, ∑ j ∈ I₂, Δ x i j ^ 2
  set t₃ : ℝ := 48 * (k₀ : ℝ) ^ 2 * κ ^ 4 / (N : ℝ)
  let E₃ : Set (Fin N → EuclideanSpace ℝ (Fin d)) := {x | t₃ < S_U2 x}
  have hE₃_prob : P_N.real E₃ ≤ 1 / 48 := by
    have hS_nn : ∀ x, 0 ≤ S_U2 x := fun x ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hint_ij : ∀ i ∈ I₂, ∀ j ∈ I₂, Integrable (fun x ↦ Δ x i j ^ 2) P_N := fun i _ j _ ↦
      (sampleMean_coord_second_moment hN hL4 i j).1
    have hE_U2 : ∫ x, S_U2 x ∂P_N ≤ t₃ * (1 / 48 : ℝ) := by
      rw [integral_finsetSum I₂ fun i hi ↦ integrable_finsetSum I₂ (hint_ij i hi)]
      have hterm_le : ∀ i ∈ I₂, ∀ j ∈ I₂, ∫ x, Δ x i j ^ 2 ∂P_N ≤ κ ^ 4 / (N : ℝ) := by
        intro i hi j hj
        simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        have hi_le1 : S_μ i i ≤ 1 := by
          have h := (hdiag_le i).2
          dsimp [diagEntry] at h
          rwa [ite_eq_right (by omega : i.1 ≠ 0), ite_eq_left hi.2] at h
        have hj_le1 : S_μ j j ≤ 1 := by
          have h := (hdiag_le j).2
          dsimp [diagEntry] at h
          rwa [ite_eq_right (by omega : j.1 ≠ 0), ite_eq_left hj.2] at h
        calc ∫ x, Δ x i j ^ 2 ∂P_N
            ≤ (N : ℝ)⁻¹ * (κ ^ 4 * S_μ i i * S_μ j j) :=
              (sampleMean_coord_second_moment hN hL4 i j).2
          _ ≤ (N : ℝ)⁻¹ * (κ ^ 4 * 1 * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hi_le1 (by positivity))
                hj_le1 (hdiag_le j).1 (by positivity)
          _ = κ ^ 4 / (N : ℝ) := by ring
      calc ∑ i ∈ I₂, ∫ x, (∑ j ∈ I₂, Δ x i j ^ 2) ∂P_N
          = ∑ i ∈ I₂, ∑ j ∈ I₂, ∫ x, Δ x i j ^ 2 ∂P_N :=
            Finset.sum_congr rfl fun i hi ↦ integral_finsetSum I₂ (hint_ij i hi)
        _ ≤ ∑ _i ∈ I₂, ∑ _j ∈ I₂, κ ^ 4 / (N : ℝ) :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum (hterm_le i hi)
        _ = (I₂.card : ℝ) ^ 2 * (κ ^ 4 / (N : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, sq]; ring
        _ ≤ (k₀ : ℝ) ^ 2 * (κ ^ 4 / (N : ℝ)) := by
            gcongr
        _ = t₃ * (1 / 48 : ℝ) := by dsimp only [t₃]; ring
    exact probReal_gt_le_of_integral_le hS_nn
      (integrable_finsetSum I₂ fun i hi ↦ integrable_finsetSum I₂ (hint_ij i hi))
      (by positivity) (by norm_num) hE_U2
  -- Failure event ⊆ E₁ ∪ E₂ ∪ E₃
  have hsub_union :
      {x : Fin N → EuclideanSpace ℝ (Fin d) | ∃ u ∈ unitSphere d,
        γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
          |quadForm (φ x δ - S_μ) u|} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or, E₁, E₂, E₃, Set.mem_ofPred_eq, not_lt] at hnot
    rcases hnot with ⟨hx1, hx2, hx3⟩
    rcases hx with ⟨u, hu, hle⟩
    have hu_sq : ∑ i : Fin d, u.ofLp i ^ 2 = 1 := by
      have hn : ‖u‖ ^ 2 = 1 := by rw [mem_unitSphere_iff.mp hu, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hcov_psd : S_μ.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ.2.1
    have hu0_var_le : u.ofLp i₀ ^ 2 * S_μ i₀ i₀ ≤ 2 * marginalVar μ u + 2 :=
      quadForm_coord_sq_le_two_marginalVar_add_two (by omega)
        (fun i hi0 ↦ by dsimp [diagEntry]; rw [ite_eq_right hi0]; split_ifs <;> linarith) hμ u hu
    let u_head : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if i.1 < k₀ then u.ofLp i else 0)
    let u_tail : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if i.1 < k₀ then 0 else u.ofLp i)
    have hquad_cov_head_le : quadForm S_μ u_head ≤ M₁ := by
      refine (quadForm_le_of_sub_posSemidef hμ.2.2.2 u_head).trans ?_
      rw [quadForm_diagonal_eq, ← mul_one M₁, ← hu_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i.1 < k₀
      · simp only [u_head, hi, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (by dsimp [diagEntry]; split_ifs <;> linarith)
          (sq_nonneg _)
      · simp only [u_head, hi, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (by linarith) (sq_nonneg _)
    have hquad_cov_tail_le : quadForm S_μ u_tail ≤ ε := by
      refine (quadForm_le_of_sub_posSemidef hμ.2.2.2 u_tail).trans ?_
      rw [quadForm_diagonal_eq, ← mul_one ε, ← hu_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i.1 < k₀
      · simp only [u_tail, hi, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg hε0.le (sq_nonneg _)
      · have hdi : diagEntry i = ε := by
          dsimp [diagEntry]
          rw [ite_eq_right (by omega), ite_eq_right hi]
        simp [u_tail, hi, hdi]
    have htail_abs : |2 * ⟪u_head, S_μ.toEuclideanLin u_tail⟫ + quadForm S_μ u_tail| ≤
        2 * Real.sqrt (M₁ * ε) + ε := by
      have hcs := abs_inner_posSemidef_le hcov_psd u_head u_tail
      have hprod : Real.sqrt (quadForm S_μ u_head) * Real.sqrt (quadForm S_μ u_tail) ≤
          Real.sqrt (M₁ * ε) := by
        rw [Real.sqrt_mul (by linarith)]
        exact mul_le_mul (Real.sqrt_le_sqrt hquad_cov_head_le)
          (Real.sqrt_le_sqrt hquad_cov_tail_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hq_nn : 0 ≤ quadForm S_μ u_tail := quadForm_nonneg_of_posSemidef hcov_psd u_tail
      calc |2 * ⟪u_head, S_μ.toEuclideanLin u_tail⟫ + quadForm S_μ u_tail|
          ≤ |2 * ⟪u_head, S_μ.toEuclideanLin u_tail⟫| + |quadForm S_μ u_tail| := abs_add_le _ _
        _ = 2 * |⟪u_head, S_μ.toEuclideanLin u_tail⟫| + quadForm S_μ u_tail := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hq_nn]
        _ ≤ 2 * Real.sqrt (M₁ * ε) + ε := by linarith
    have hterm1 : |u.ofLp i₀ ^ 2 * Δ x i₀ i₀| ≤
        (24 / Real.sqrt (N : ℝ)) * marginalVar μ u + 24 / Real.sqrt (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hcoef : Real.sqrt (48 / (N : ℝ)) * κ ^ 2 = 12 / Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_div (by norm_num), div_mul_eq_mul_div, hκ2_sq]
      have h2 : u.ofLp i₀ ^ 2 * |Δ x i₀ i₀| ≤
          (12 / Real.sqrt (N : ℝ)) * (u.ofLp i₀ ^ 2 * S_μ i₀ i₀) := by
        calc u.ofLp i₀ ^ 2 * |Δ x i₀ i₀|
            ≤ u.ofLp i₀ ^ 2 * (Real.sqrt (48 / (N : ℝ)) * κ ^ 2 * S_μ i₀ i₀) :=
              mul_le_mul_of_nonneg_left hx1 (sq_nonneg _)
          _ = (12 / Real.sqrt (N : ℝ)) * (u.ofLp i₀ ^ 2 * S_μ i₀ i₀) := by rw [← hcoef]; ring
      have hmul := mul_le_mul_of_nonneg_left hu0_var_le (by positivity : 0 ≤ 12 / Real.sqrt (N : ℝ))
      have hrw : (12 / Real.sqrt (N : ℝ)) * (2 * marginalVar μ u + 2) =
          (24 / Real.sqrt (N : ℝ)) * marginalVar μ u + 24 / Real.sqrt (N : ℝ) := by ring
      linarith
    have hterm2 : |2 * u.ofLp i₀ * (∑ j ∈ I₂, u.ofLp j * Δ x i₀ j)| ≤
        (24 / Real.sqrt (N : ℝ)) * marginalVar μ u +
          (24 + 12 * (k₀ : ℝ)) / Real.sqrt (N : ℝ) := by
      have habs_sum : |∑ j ∈ I₂, u.ofLp j * Δ x i₀ j| ≤ Real.sqrt (S_cross x) := by
        have hcs := abs_sum_mul_le_sqrt_sum_sq I₂ (fun j ↦ u.ofLp j) (fun j ↦ Δ x i₀ j)
        have hle1 : Real.sqrt (∑ j ∈ I₂, u.ofLp j ^ 2) ≤ 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt
            ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq hu_sq)
        calc |∑ j ∈ I₂, u.ofLp j * Δ x i₀ j|
            ≤ Real.sqrt (∑ j ∈ I₂, u.ofLp j ^ 2) * Real.sqrt (S_cross x) := hcs
          _ ≤ 1 * Real.sqrt (S_cross x) := mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg _)
          _ = Real.sqrt (S_cross x) := one_mul _
      have hsqrt_t₂ : Real.sqrt (S_cross x) ≤
          12 * Real.sqrt (k₀ : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt (S_μ i₀ i₀) := by
        have heq : t₂ = (Real.sqrt 48 * κ ^ 2 * Real.sqrt (k₀ : ℝ) / Real.sqrt (N : ℝ) *
            Real.sqrt (S_μ i₀ i₀)) ^ 2 := by
          dsimp only [t₂]
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
            show (κ ^ 2) ^ 2 = κ ^ 4 by ring, Real.sq_sqrt hk₀_pos.le,
            Real.sq_sqrt hN_pos.le, Real.sq_sqrt (hdiag_le i₀).1]
          ring
        calc Real.sqrt (S_cross x) ≤ Real.sqrt t₂ := Real.sqrt_le_sqrt hx2
          _ = 12 * Real.sqrt (k₀ : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt (S_μ i₀ i₀) := by
              rw [heq, Real.sqrt_sq (by positivity), hκ2_sq]
      have hamgm : 2 * |u.ofLp i₀| * Real.sqrt (S_cross x) ≤
          (12 / Real.sqrt (N : ℝ)) * (u.ofLp i₀ ^ 2 * S_μ i₀ i₀) +
            12 * (k₀ : ℝ) / Real.sqrt (N : ℝ) := by
        set a_am : ℝ := Real.sqrt (12 / Real.sqrt (N : ℝ)) * (|u.ofLp i₀| * Real.sqrt (S_μ i₀ i₀))
        set b_am : ℝ := Real.sqrt (12 * (k₀ : ℝ) / Real.sqrt (N : ℝ))
        have hsq_nn : 0 ≤ (a_am - b_am) ^ 2 := sq_nonneg _
        have ha2 : a_am ^ 2 = (12 / Real.sqrt (N : ℝ)) * (u.ofLp i₀ ^ 2 * S_μ i₀ i₀) := by
          dsimp only [a_am]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs, Real.sq_sqrt (hdiag_le i₀).1]
        have hb2 : b_am ^ 2 = 12 * (k₀ : ℝ) / Real.sqrt (N : ℝ) := Real.sq_sqrt (by positivity)
        have hmul_rt : Real.sqrt (12 / Real.sqrt (N : ℝ)) *
            Real.sqrt (12 * (k₀ : ℝ) / Real.sqrt (N : ℝ)) =
            12 * Real.sqrt (k₀ : ℝ) / Real.sqrt (N : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]
          have heq : (12 / Real.sqrt (N : ℝ)) * (12 * (k₀ : ℝ) / Real.sqrt (N : ℝ)) =
              (12 * Real.sqrt (k₀ : ℝ) / Real.sqrt (N : ℝ)) ^ 2 := by
            rw [div_mul_div_comm, ← sq, Real.sq_sqrt hN_pos.le,
              div_pow, mul_pow, Real.sq_sqrt hk₀_pos.le, Real.sq_sqrt hN_pos.le]
            ring
          rw [heq, Real.sqrt_sq (by positivity)]
        have h2ab : 2 * a_am * b_am =
            (24 * Real.sqrt (k₀ : ℝ) / Real.sqrt (N : ℝ)) * (|u.ofLp i₀| * Real.sqrt (S_μ i₀ i₀))
              := by
          dsimp only [a_am, b_am]
          calc 2 * (Real.sqrt (12 / Real.sqrt (N : ℝ)) * (|u.ofLp i₀| * Real.sqrt (S_μ i₀ i₀))) *
                Real.sqrt (12 * (k₀ : ℝ) / Real.sqrt (N : ℝ))
              = 2 * (Real.sqrt (12 / Real.sqrt (N : ℝ)) *
                  Real.sqrt (12 * (k₀ : ℝ) / Real.sqrt (N : ℝ))) *
                  (|u.ofLp i₀| * Real.sqrt (S_μ i₀ i₀)) := by ring
            _ = _ := by rw [hmul_rt]; ring
        have h1 : 2 * |u.ofLp i₀| * Real.sqrt (S_cross x) ≤
            (24 * Real.sqrt (k₀ : ℝ) / Real.sqrt (N : ℝ)) * (|u.ofLp i₀| * Real.sqrt (S_μ i₀ i₀))
              := by
          calc 2 * |u.ofLp i₀| * Real.sqrt (S_cross x)
              ≤ 2 * |u.ofLp i₀| *
                  (12 * Real.sqrt (k₀ : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt (S_μ i₀ i₀)) :=
                mul_le_mul_of_nonneg_left hsqrt_t₂ (by positivity)
            _ = _ := by ring
        linarith
      have habs_tot : |2 * u.ofLp i₀ * (∑ j ∈ I₂, u.ofLp j * Δ x i₀ j)| ≤
          2 * |u.ofLp i₀| * Real.sqrt (S_cross x) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left habs_sum (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hu0_var_le (by positivity : 0 ≤ 12 / Real.sqrt (N : ℝ))
      have hrw : (12 / Real.sqrt (N : ℝ)) * (2 * marginalVar μ u + 2) +
          12 * (k₀ : ℝ) / Real.sqrt (N : ℝ) =
          (24 / Real.sqrt (N : ℝ)) * marginalVar μ u +
            (24 + 12 * (k₀ : ℝ)) / Real.sqrt (N : ℝ) := by
        ring
      linarith
    have hterm3 : |∑ i ∈ I₂, ∑ j ∈ I₂, u.ofLp i * u.ofLp j * Δ x i j| ≤
        12 * (k₀ : ℝ) / Real.sqrt (N : ℝ) := by
      have habs_sum : |∑ i ∈ I₂, ∑ j ∈ I₂, u.ofLp i * u.ofLp j * Δ x i j| ≤
          Real.sqrt (S_U2 x) := by
        rw [← Finset.sum_product']
        have hcs := abs_sum_mul_le_sqrt_sum_sq (I₂ ×ˢ I₂)
          (fun p : Fin d × Fin d ↦ u.ofLp p.1 * u.ofLp p.2) (fun p : Fin d × Fin d ↦ Δ x p.1 p.2)
        have hle1 : Real.sqrt (∑ p ∈ I₂ ×ˢ I₂, (u.ofLp p.1 * u.ofLp p.2) ^ 2) ≤ 1 := by
          rw [← Real.sqrt_one]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ p ∈ I₂ ×ˢ I₂, (u.ofLp p.1 * u.ofLp p.2) ^ 2
              ≤ ∑ p : Fin d × Fin d, (u.ofLp p.1 * u.ofLp p.2) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
            _ = (∑ i : Fin d, u.ofLp i ^ 2) * (∑ j : Fin d, u.ofLp j ^ 2) := by
                rw [Fintype.sum_prod_type, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 1 := by rw [hu_sq, mul_one]
        have hU2_eq : (∑ p ∈ I₂ ×ˢ I₂, Δ x p.1 p.2 ^ 2) = S_U2 x := by
          dsimp only [S_U2]
          rw [← Finset.sum_product']
        rw [hU2_eq] at hcs
        calc |∑ p ∈ I₂ ×ˢ I₂, (u.ofLp p.1 * u.ofLp p.2) * Δ x p.1 p.2|
            ≤ Real.sqrt (∑ p ∈ I₂ ×ˢ I₂, (u.ofLp p.1 * u.ofLp p.2) ^ 2) * Real.sqrt (S_U2 x) := hcs
          _ ≤ 1 * Real.sqrt (S_U2 x) := mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg _)
          _ = Real.sqrt (S_U2 x) := one_mul _
      have heq_t3 : t₃ = (Real.sqrt 48 * κ ^ 2 * (k₀ : ℝ) / Real.sqrt (N : ℝ)) ^ 2 := by
        dsimp only [t₃]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          show (κ ^ 2) ^ 2 = κ ^ 4 by ring, Real.sq_sqrt hN_pos.le]
        ring
      calc |∑ i ∈ I₂, ∑ j ∈ I₂, u.ofLp i * u.ofLp j * Δ x i j|
          ≤ Real.sqrt (S_U2 x) := habs_sum
        _ ≤ Real.sqrt t₃ := Real.sqrt_le_sqrt hx3
        _ = 12 * (k₀ : ℝ) / Real.sqrt (N : ℝ) := by
            rw [heq_t3, Real.sqrt_sq (by positivity), hκ2_sq]
    have hexp := quadForm_empCovTop_sub_expand k₀ hk₀ (by omega) hμ.2.1 hμ.2.2.1 x δ u
    dsimp only at hexp
    have hγ_cmp : 48 / Real.sqrt (N : ℝ) ≤ γ * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
      rw [Real.sqrt_div (Real.log_nonneg (by norm_num [δ])), mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hsqrtN_pos.le
      dsimp only [γ]; linarith
    have hvar_cmp : (48 / Real.sqrt (N : ℝ)) * marginalVar μ u ≤
        γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
      calc (48 / Real.sqrt (N : ℝ)) * marginalVar μ u
          ≤ (γ * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) * marginalVar μ u :=
            mul_le_mul_of_nonneg_right hγ_cmp (marginalVar_nonneg μ u)
        _ = γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by ring
    set T1 := u.ofLp i₀ ^ 2 * Δ x i₀ i₀
    set T2 := 2 * u.ofLp i₀ * (∑ j ∈ I₂, u.ofLp j * Δ x i₀ j)
    set T3 := ∑ i ∈ I₂, ∑ j ∈ I₂, u.ofLp i * u.ofLp j * Δ x i j
    set T4 := 2 * ⟪u_head, S_μ.toEuclideanLin u_tail⟫ + quadForm S_μ u_tail
    have htri_all : |quadForm (φ x δ - S_μ) u| ≤ |T1| + |T2| + |T3| + |T4| := by
      dsimp only [φ]
      rw [hexp]
      calc |T1 + T2 + T3 - T4| ≤ |T1 + T2 + T3| + |T4| := abs_sub _ _
        _ ≤ (|T1 + T2| + |T3|) + |T4| := by gcongr; exact abs_add_le _ _
        _ ≤ ((|T1| + |T2|) + |T3|) + |T4| := by gcongr; exact abs_add_le _ _
        _ = |T1| + |T2| + |T3| + |T4| := by ring
    have hcomb : (24 / Real.sqrt (N : ℝ) * marginalVar μ u + 24 / Real.sqrt (N : ℝ)) +
        (24 / Real.sqrt (N : ℝ) * marginalVar μ u + (24 + 12 * (k₀ : ℝ)) / Real.sqrt (N : ℝ)) +
        12 * (k₀ : ℝ) / Real.sqrt (N : ℝ) =
        (48 / Real.sqrt (N : ℝ)) * marginalVar μ u +
          (48 + 24 * (k₀ : ℝ)) / Real.sqrt (N : ℝ) := by
      ring
    linarith
  have hmeas_union := measureReal_mono hsub_union (measure_ne_top P_N _)
  have hunion1 := measureReal_union_le (μ := P_N) E₁ (E₂ ∪ E₃)
  have hunion2 := measureReal_union_le (μ := P_N) E₂ E₃
  have hδ_eq : (1 / 48 : ℝ) + (1 / 48 + 1 / 48) = δ := by norm_num [δ]
  linarith

/-! ### 6. Core Parameterized Counterexample and Public Counterexample Theorems -/

private lemma exists_covClassLe_counterexample_core
    {c₁ κ_low κ₀ : ℝ} (hc₁ : 0 < c₁) (hκ_low : 0 < κ_low) (hκ₀ : 1 ≤ κ₀) :
    let γ : ℝ := 100
    let κ : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
    let δ : ℝ := 1 / 16
    let k₀ : ℕ := Nat.floor (κ₀ * Real.log (1 / δ))
    ∃ (d N : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
      (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (s : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)),
      18 ≤ N ∧ S.PosDef ∧ IsCovEstimator φ ∧
      0 < δ ∧ δ < louniciBeta ∧ δ ≤ Real.exp (-1) ∧
      (Measurable fun x ↦ φ x δ) ∧ 0 < s ∧ u₀ ∈ unitSphere d ∧
      1 ≤ k₀ ∧ k₀ ≤ N ∧ effectiveRank S ≤ (N : ℝ) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ k₀ → tailEigenSum S k ≤ (N : ℝ) * orderedEigenvalue S k) ∧
      (∀ μ ∈ covClassLe S, SatisfiesL4L2Equiv μ κ →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ u ∈ unitSphere d,
            γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
              |quadForm (φ x δ - TauCeti.covMatrix μ) u|} ≤ δ) ∧
      s < c₁ * orderedEigenvalue S 1 * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ∧
      s < κ_low * Real.sqrt (orderedEigenvalue S k₀) *
            Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) ∧
      s < κ_low * (quadForm S u₀ * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
            max (Real.sqrt (quadForm S u₀)) (Real.sqrt (orderedEigenvalue S k₀)) *
              Real.sqrt (tailEigenSum S k₀ / (N : ℝ))) := by
  intro γ κ δ k₀
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ_beta : δ < louniciBeta := by rw [louniciBeta_def]; norm_num [δ]
  have hδ_exp : δ ≤ Real.exp (-1) := by
    have hexp_le : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (Real.exp_pos 1) hexp_le
    norm_num [δ] at hinv ⊢; exact hinv
  have hlog_gt2 : 2 < Real.log (1 / δ) := by
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp2 : Real.exp 2 < 16 := by
      have hpow : (Real.exp 1) ^ 2 < 3 ^ 2 := by gcongr
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    rw [show (1 / δ : ℝ) = 16 by norm_num [δ]]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log 16 := Real.log_lt_log (Real.exp_pos 2) hexp2
  have hk₀_ge2 : 2 ≤ k₀ := Nat.le_floor (by norm_num; nlinarith)
  have hk₀_pos : 1 ≤ k₀ := by omega
  set s : ℝ := (1 / 2) * (κ_low * Real.sqrt (1 / 2))
  have hs_pos : 0 < s := by positivity
  set N : ℕ := max 18 (max (2 * k₀) (Nat.floor (((96 + 48 * (k₀ : ℝ)) / s) ^ 2) + 1))
  have hN18 : 18 ≤ N := le_max_left 18 _
  have hN1 : 1 ≤ N := by omega
  have h2k₀_le_N : 2 * k₀ ≤ N := (le_max_left _ _).trans (le_max_right 18 _)
  have hk₀_le_N : k₀ ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hN_bound : (48 + 24 * (k₀ : ℝ)) / Real.sqrt (N : ℝ) < s / 2 := by
    have hfl := Nat.lt_floor_add_one (((96 + 48 * (k₀ : ℝ)) / s) ^ 2)
    have hle_nat : Nat.floor (((96 + 48 * (k₀ : ℝ)) / s) ^ 2) + 1 ≤ N :=
      (le_max_right _ _).trans (le_max_right 18 _)
    have hle : (Nat.floor (((96 + 48 * (k₀ : ℝ)) / s) ^ 2) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hle_nat
    have hrt : (96 + 48 * (k₀ : ℝ)) / s < Real.sqrt (N : ℝ) := by
      nth_rw 1 [← Real.sqrt_sq (by positivity : 0 ≤ (96 + 48 * (k₀ : ℝ)) / s)]
      exact Real.sqrt_lt_sqrt (by positivity) (lt_of_lt_of_le hfl hle)
    have hmul := (div_lt_iff₀ hs_pos).mp hrt
    rw [div_lt_div_iff₀ hsqrtN_pos (by norm_num)]; linarith
  have hrate_pos : 0 < c₁ * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by positivity
  set M₁ : ℝ := max (N : ℝ) (s / (c₁ * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) + 1)
  have hN_le_M₁ : (N : ℝ) ≤ M₁ := le_max_left _ _
  have hM₁_ge1 : 1 ≤ M₁ := le_trans (by exact_mod_cast hN1) hN_le_M₁
  have hM₁_gt : s / (c₁ * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) < M₁ := by
    have hle : s / (c₁ * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) + 1 ≤ M₁ := le_max_right _ _
    linarith
  set K : ℕ :=
    max N (max (Nat.floor (2 * (N : ℝ) / s) + 1) (Nat.floor (32 * (N : ℝ) * M₁ / s ^ 2) + 1))
  have hN_le_K : N ≤ K := le_max_left N _
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set ε : ℝ := (N : ℝ) / (2 * (K : ℝ))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]
    linarith [(by exact_mod_cast hN_le_K : (N : ℝ) ≤ K)]
  have hKε_eq : (K : ℝ) * ε = (N : ℝ) / 2 := by dsimp only [ε]; field_simp [hK_pos.ne']
  have hε_bound : 2 * Real.sqrt (M₁ * ε) + ε < s / 2 := by
    have hε_lt_s4 : ε < s / 4 := by
      have h1 : 2 * (N : ℝ) / s < (K : ℝ) := by
        have hfl := Nat.lt_floor_add_one (2 * (N : ℝ) / s)
        have hle_nat : Nat.floor (2 * (N : ℝ) / s) + 1 ≤ K :=
          (le_max_left _ _).trans (le_max_right N _)
        have hle : (Nat.floor (2 * (N : ℝ) / s) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hle_nat
        linarith
      have h2 := (div_lt_iff₀ hs_pos).mp h1
      dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hMε_lt : M₁ * ε < (s / 8) ^ 2 := by
      have h1 : 32 * (N : ℝ) * M₁ / s ^ 2 < (K : ℝ) := by
        have hfl := Nat.lt_floor_add_one (32 * (N : ℝ) * M₁ / s ^ 2)
        have hle_nat : Nat.floor (32 * (N : ℝ) * M₁ / s ^ 2) + 1 ≤ K :=
          (le_max_right _ _).trans (le_max_right N _)
        have hle : (Nat.floor (32 * (N : ℝ) * M₁ / s ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by
          exact_mod_cast hle_nat
        linarith
      have h2 := (div_lt_iff₀ (sq_pos_of_pos hs_pos)).mp h1
      have hrew : M₁ * ((N : ℝ) / (2 * (K : ℝ))) = (M₁ * (N : ℝ)) / (2 * (K : ℝ)) := by ring
      have hsq_s : (s / 8) ^ 2 = s ^ 2 / 64 := by ring
      rw [show ε = (N : ℝ) / (2 * (K : ℝ)) from rfl, hrew, hsq_s,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hsqrt_Mε : Real.sqrt (M₁ * ε) < s / 8 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ s / 8)]
      exact Real.sqrt_lt_sqrt (by positivity) hMε_lt
    linarith
  let d : ℕ := k₀ + K
  let diagEntry : Fin d → ℝ := fun i ↦ if i.1 = 0 then M₁ else if i.1 < k₀ then 1 else ε
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal diagEntry
  have hS_pd : S.PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by dsimp [diagEntry]; split_ifs <;> linarith
  have hdiag_anti : ∀ i j : Fin d, i.1 ≤ j.1 → diagEntry j ≤ diagEntry i := by
    intro i j hij; dsimp [diagEntry]
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · simp [hi0, hj0]
    · simp only [hi0, ↓reduceIte, hj0]; split_ifs <;> linarith
    · omega
    · simp only [hi0, ↓reduceIte, hj0]
      by_cases hi : i.1 < k₀ <;> by_cases hj : j.1 < k₀
      · simp [hi, hj]
      · simp [hi, hj, hε1]
      · omega
      · simp [hi, hj]
  have heig : ∀ (k : ℕ) (_hk1 : 1 ≤ k) (hkd : k ≤ d),
      orderedEigenvalue S k = diagEntry ⟨k - 1, by omega⟩ :=
    fun k hk1 hkd ↦ orderedEigenvalue_diagonal_of_antitone hdiag_anti hk1 hkd
  have heig1 : orderedEigenvalue S 1 = M₁ := by
    rw [heig 1 le_rfl (by dsimp [d]; omega)]; simp [diagEntry]
  have heig_k₀ : orderedEigenvalue S k₀ = 1 := by
    rw [heig k₀ hk₀_pos (by dsimp [d]; omega)]
    dsimp [diagEntry]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hc_tail_eps : (∑ i : Fin d, if k₀ ≤ i.1 then ε else 0) = (K : ℝ) * ε := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hcongr : Finset.univ.filter (fun i : Fin d ↦ k₀ ≤ i.1) =
        Finset.univ.filter (fun i : Fin d ↦ k₀ ≤ i.1 ∧ i.1 < k₀ + K) := by ext i; simp [d]
    rw [hcongr, card_fin_Ico d k₀ (k₀ + K) (by omega) le_rfl, Nat.add_sub_cancel_left]
  have htr_S : S.trace = M₁ + ((k₀ - 1 : ℕ) : ℝ) + (K : ℝ) * ε := by
    simp only [S, Matrix.trace_diagonal]; rw [sum_fin_eq_zero_add_tail (by dsimp [d]; omega)]
    have h0 : diagEntry ⟨0, by dsimp [d]; omega⟩ = M₁ := by simp [diagEntry]
    have hrest : (∑ i : Fin d, if 1 ≤ i.1 then diagEntry i else 0) =
        ((k₀ - 1 : ℕ) : ℝ) + (K : ℝ) * ε := by
      have hsp : (∑ i : Fin d, if 1 ≤ i.1 then diagEntry i else 0) =
          (∑ i : Fin d, if 1 ≤ i.1 ∧ i.1 < k₀ then (1 : ℝ) else 0) +
            (∑ i : Fin d, if k₀ ≤ i.1 then ε else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi1 : 1 ≤ i.1 <;> by_cases hik : i.1 < k₀
        · have hnot : ¬ (k₀ ≤ i.1) := by omega
          have hi0 : i.1 ≠ 0 := by omega
          rw [ite_eq_left hi1, ite_eq_left ⟨hi1, hik⟩, ite_eq_right hnot, add_zero]
          dsimp [diagEntry]; rw [ite_eq_right hi0, ite_eq_left hik]
        · have hge : k₀ ≤ i.1 := by omega
          have hi0 : i.1 ≠ 0 := by omega
          rw [ite_eq_left hi1, ite_eq_right (fun h ↦ hik h.2), ite_eq_left hge, zero_add]
          dsimp [diagEntry]; rw [ite_eq_right hi0, ite_eq_right hik]
        · have hnot : ¬ (k₀ ≤ i.1) := by omega
          rw [ite_eq_right hi1, ite_eq_right (fun h ↦ hi1 h.1), ite_eq_right hnot, add_zero]
        · omega
      have hc1 : (∑ i : Fin d, if 1 ≤ i.1 ∧ i.1 < k₀ then (1 : ℝ) else 0) = ((k₀ - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_boole, card_fin_Ico d 1 k₀ hk₀_pos (by dsimp [d]; omega)]
      rw [hsp, hc1, hc_tail_eps]
    linarith
  have htail_k₀ : tailEigenSum S k₀ = 1 + (K : ℝ) * ε := by
    rw [tailEigenSum_def]
    have hsplit : (∑ i : Fin d, if k₀ ≤ i.1 + 1 then orderedEigenvalue S (i.1 + 1) else 0) =
        (∑ i : Fin d, if i = ⟨k₀ - 1, by dsimp [d]; omega⟩ then orderedEigenvalue S k₀ else 0) +
          (∑ i : Fin d, if k₀ ≤ i.1 then ε else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hik_lt : i.1 < k₀ - 1
      · have hnot1 : ¬ (k₀ ≤ i.1 + 1) := by omega
        have hnot0 : ¬ (k₀ ≤ i.1) := by omega
        have hne : i ≠ ⟨k₀ - 1, by dsimp [d]; omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hnot1, ite_eq_right hne, ite_eq_right hnot0, add_zero]
      · by_cases hik_eq : i.1 = k₀ - 1
        · have heq : i = ⟨k₀ - 1, by dsimp [d]; omega⟩ := Fin.ext hik_eq
          have hge : k₀ ≤ i.1 + 1 := by omega
          have hnot0 : ¬ (k₀ ≤ i.1) := by omega
          rw [ite_eq_left hge, ite_eq_left heq, ite_eq_right hnot0, add_zero,
            show i.1 + 1 = k₀ by omega]
        · have hge1 : k₀ ≤ i.1 + 1 := by omega
          have hge0 : k₀ ≤ i.1 := by omega
          have hne : i ≠ ⟨k₀ - 1, by dsimp [d]; omega⟩ := fun h ↦ hik_eq (congrArg Fin.val h)
          rw [ite_eq_left hge1, ite_eq_right hne, ite_eq_left hge0, zero_add,
            heig (i.1 + 1) (by omega) (by dsimp [d]; omega)]
          dsimp [diagEntry]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsplit
    rw [hsplit, heig_k₀, hc_tail_eps]
  have hk₀_real : ((k₀ - 1 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    have h2 : (2 : ℝ) * ((k₀ - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : 2 * (k₀ - 1) ≤ N)
    linarith
  have hrank_tail : ∀ k : ℕ, 1 ≤ k → k ≤ k₀ →
      tailEigenSum S k ≤ (N : ℝ) * orderedEigenvalue S k := by
    intro k hk1 hkk₀
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      rw [tailEigenSum_one hS_pd.isHermitian, heig1, htr_S, hKε_eq]
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      calc M₁ + ((k₀ - 1 : ℕ) : ℝ) + (N : ℝ) / 2 ≤ M₁ + (N : ℝ) / 2 + (N : ℝ) / 2 := by linarith
        _ ≤ M₁ + M₁ := by linarith
        _ = 2 * M₁ := by ring
        _ ≤ (N : ℝ) * M₁ := mul_le_mul_of_nonneg_right hN_ge2 (by linarith)
    · have hk2 : 2 ≤ k := by omega
      have heig_k : orderedEigenvalue S k = 1 := by
        rw [heig k hk1 (by dsimp [d]; omega)]
        dsimp [diagEntry]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have htail2_eq : tailEigenSum S 2 = ((k₀ - 1 : ℕ) : ℝ) + (K : ℝ) * ε := by
        have hsum := sum_orderedEigenvalue_eq_trace hS_pd.isHermitian
        rw [sum_fin_eq_zero_add_tail (by dsimp [d]; omega)] at hsum
        have htail_eq : (∑ i : Fin d, if 1 ≤ i.1 then orderedEigenvalue S (i.1 + 1) else 0) =
            tailEigenSum S 2 := by
          rw [tailEigenSum_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : 1 ≤ i.1
          · rw [ite_eq_left hi, ite_eq_left (by omega : 2 ≤ i.1 + 1)]
          · rw [ite_eq_right hi, ite_eq_right (by omega : ¬ (2 ≤ i.1 + 1))]
        linarith
      have htail_le := tailEigenSum_antitone hS_pd.posSemidef hk2
      rw [heig_k, mul_one]; linarith
  have hrank_eff : effectiveRank S ≤ (N : ℝ) := by
    rw [effectiveRank_def, div_le_iff₀ (by linarith [heig1])]
    simpa [tailEigenSum_one hS_pd.isHermitian] using hrank_tail 1 le_rfl hk₀_pos
  let φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ := empCovTop k₀
  let u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨k₀ - 1, by dsimp [d]; omega⟩ 1
  have hu₀_sphere : u₀ ∈ unitSphere d := by simp [mem_unitSphere_iff, u₀]
  have hquad_u₀ : quadForm S u₀ = 1 := by
    rw [quadForm_diagonal_eq]
    have hsum1 : (∑ i : Fin d, diagEntry i * u₀.ofLp i ^ 2) =
        diagEntry ⟨k₀ - 1, by dsimp [d]; omega⟩ := by
      rw [Finset.sum_eq_single ⟨k₀ - 1, by dsimp [d]; omega⟩]
      · simp [u₀]
      · intro j _ hj; simp [u₀, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1]; dsimp [diagEntry]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hhalf_lt : Real.sqrt (1 / 2) < Real.sqrt ((1 + (N : ℝ) / 2) / (N : ℝ)) :=
    Real.sqrt_lt_sqrt (by norm_num) (by rw [div_lt_div_iff₀ (by norm_num) hN_pos]; linarith)
  have hbase_pos : 0 < κ_low * Real.sqrt (1 / 2) := by positivity
  refine ⟨d, N, S, φ, s, u₀, hN18, hS_pd, isCovEstimator_empCovTop k₀, hδ0, hδ_beta, hδ_exp,
    measurable_empCovTop k₀ δ, hs_pos, hu₀_sphere, hk₀_pos, hk₀_le_N, hrank_eff, hrank_tail,
    empCovTop_prob_bound hk₀_pos hK1 hN1 hM₁_ge1 hε0 hε1 hs_pos hN_bound hε_bound, ?_, ?_, ?_⟩
  · rw [heig1]; have hmul := (div_lt_iff₀ hrate_pos).mp hM₁_gt; linarith
  · rw [heig_k₀, Real.sqrt_one, mul_one, htail_k₀, hKε_eq]
    have hmul := mul_lt_mul_of_pos_left hhalf_lt hκ_low; dsimp only [s]; linarith [hbase_pos]
  · rw [hquad_u₀, heig_k₀, Real.sqrt_one, max_self, one_mul, one_mul, htail_k₀, hKε_eq]
    have hlt_sum : Real.sqrt (1 / 2) <
        Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + Real.sqrt ((1 + (N : ℝ) / 2) / (N : ℝ)) := by
      linarith [Real.sqrt_nonneg (Real.log (1 / δ) / (N : ℝ))]
    have hmul := mul_lt_mul_of_pos_left hlt_sum hκ_low; dsimp only [s]; linarith [hbase_pos]

private lemma one_le_strongTermIdxConst (γ : ℝ) : 1 ≤ strongTermIdxConst γ := by
  rw [strongTermIdxConst_def]
  linarith [sq_nonneg ((strongTermConst γ + max 0 γ) / louniciKappa)]

/-- Counterexample showing that replacing `covClassSpec S` by `covClassLe S` (`𝒫_{⪯ S}`) in
`lower_bound_strong_term` (`prop_lowerbound_strongterm`, `main.tex:330-342`) makes the universal
lower bound false even when `SatisfiesL4L2Equiv μ (3^(1/4))`, two-sided quadratic-form error
`|·|`, `S.PosDef`, `N ≥ 18`, `hrank_idx`, `effectiveRank S ≤ N`, and `hrank_tail` all hold. -/
theorem counterexample_strongterm_covClassLe :
    let γ : ℝ := 100
    let κ : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
    let δ : ℝ := 1 / 16
    ∃ (d N : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
      (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (s : ℝ),
      18 ≤ N ∧ S.PosDef ∧ IsCovEstimator φ ∧
      0 < δ ∧ δ < louniciBeta ∧ δ ≤ Real.exp (-1) ∧
      (Measurable fun x ↦ φ x δ) ∧ 0 < s ∧
      Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)) ≤ N ∧
      effectiveRank S ≤ (N : ℝ) ∧
      (∀ k : ℕ, 1 ≤ k →
        k ≤ Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)) →
        tailEigenSum S k ≤ (N : ℝ) * orderedEigenvalue S k) ∧
      (∀ μ ∈ covClassLe S, SatisfiesL4L2Equiv μ κ →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ u ∈ unitSphere d,
            γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
              |quadForm (φ x δ - TauCeti.covMatrix μ) u|} ≤ δ) ∧
      s < strongTermConst γ * orderedEigenvalue S 1 *
        Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ∧
      s < (louniciKappa / 2) *
        Real.sqrt (orderedEigenvalue S
          (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)))) *
        Real.sqrt (tailEigenSum S
          (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))) / (N : ℝ)) := by
  intro γ κ δ
  have hκ_low : 0 < louniciKappa / 2 := by rw [louniciKappa_def]; norm_num
  obtain ⟨d, N, S, φ, s, _, hN18, hS_pd, hφ_est, hδ0, hδ_beta, hδ_exp, hφ_meas, hs_pos,
    _, _, hrank_idx, hrank_eff, hrank_tail, h_est, hb1, hb2, _⟩ :=
    exists_covClassLe_counterexample_core
      (strongTermConst_pos γ) hκ_low (one_le_strongTermIdxConst γ)
  exact ⟨d, N, S, φ, s, hN18, hS_pd, hφ_est, hδ0, hδ_beta, hδ_exp, hφ_meas, hs_pos,
    hrank_idx, hrank_eff, hrank_tail, h_est, hb1, hb2⟩

/-- Counterexample showing that replacing `covClassSpec S` by `covClassLe S` (`𝒫_{⪯ S}`) in
Part 1 of Theorem `thm:second_main_result` (`main.tex:235-253`) makes the universal lower bound
false even when `S_err ≡ s` is constant, `SatisfiesL4L2Equiv μ (3^(1/4))`, `S.PosDef`,
`N ≥ 18`, `hrank_idx`, `effectiveRank S ≤ N`, and `hrank_tail` are all enforced. -/
theorem counterexample_second_main_result_part1_covClassLe :
    let γ : ℝ := 100
    let κ : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
    let δ : ℝ := 1 / 16
    ∃ (d N : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
      (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (S_err : EuclideanSpace ℝ (Fin d) → ℝ)
      (s : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)),
      18 ≤ N ∧ S.PosDef ∧ IsCovEstimator φ ∧
      0 < δ ∧ δ < louniciBeta ∧ δ ≤ Real.exp (-1) ∧
      (Measurable fun x ↦ φ x δ) ∧
      0 < s ∧ (∀ u ∈ unitSphere d, S_err u ≤ s) ∧ u₀ ∈ unitSphere d ∧
      Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)) ≤ N ∧
      effectiveRank S ≤ (N : ℝ) ∧
      (∀ k : ℕ, 1 ≤ k →
        k ≤ Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)) →
        tailEigenSum S k ≤ (N : ℝ) * orderedEigenvalue S k) ∧
      (∀ μ ∈ covClassLe S, SatisfiesL4L2Equiv μ κ →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ u ∈ unitSphere d,
            γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + S_err u ≤
              |quadForm (φ x δ - TauCeti.covMatrix μ) u|} ≤ δ) ∧
      S_err u₀ < strongTermConst γ * orderedEigenvalue S 1 *
        Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ∧
      S_err u₀ < (louniciKappa / 2) *
        (quadForm S u₀ * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
          max (Real.sqrt (quadForm S u₀))
            (Real.sqrt (orderedEigenvalue S
              (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))))) *
          Real.sqrt (tailEigenSum S
            (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))) / (N : ℝ))) := by
  intro γ κ δ
  have hκ_low : 0 < louniciKappa / 2 := by rw [louniciKappa_def]; norm_num
  obtain ⟨d, N, S, φ, s, u₀, hN18, hS_pd, hφ_est, hδ0, hδ_beta, hδ_exp, hφ_meas, hs_pos,
    hu₀_sphere, _, hrank_idx, hrank_eff, hrank_tail, h_est, hb1, _, hb2⟩ :=
    exists_covClassLe_counterexample_core
      (strongTermConst_pos γ) hκ_low (one_le_strongTermIdxConst γ)
  exact ⟨d, N, S, φ, (fun _ ↦ s), s, u₀, hN18, hS_pd, hφ_est, hδ0, hδ_beta, hδ_exp, hφ_meas,
    hs_pos, (fun _ _ ↦ le_rfl), hu₀_sphere, hrank_idx, hrank_eff, hrank_tail, h_est, hb1, hb2⟩

end Papers.arxiv_2402_08288

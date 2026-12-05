module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.Deriv2Estimators

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averaging Minimax Equivalence for `deriv2`

Systematic block-averaging data bias bound, averaged error decomposition, minimax error functionals,
two-sided supremum error bounds, and the minimax equivalence theorem for admissible block averaging
(Theorem `\ref{t2}`) from Griebel and Jahn (2025) (`arXiv:2401.16250`), together with an explicit
Rademacher non-vacuity witness.

## Main declarations

- `deriv2BlockAvgBiasSq_le`, `deriv2_averaged_exact_error_decomp`
- `deriv2MinimaxErr`, `deriv2AveragedMinimaxErr`, `deriv2AdmissibleAvgSet`,
  `one_mem_deriv2AdmissibleAvgSet`
- `deriv2_sup_error_bounds`, `deriv2_averaged_sup_error_bounds`,
  `deriv2_averaging_minimax_equiv`, `deriv2_averaging_minimax_equiv_witness`

## Source correspondence

- `\label{s2}` (`\eqref{s1:e2c}`): `deriv2MinimaxErr`
- `\label{s3:s1}`: `deriv2AveragedMinimaxErr`
- `\label{t2}` (`\eqref{t2:def}`, `\eqref{t2e}`, `\eqref{t2e1}`, `\eqref{s3e01}`,
  `\eqref{upbound}`, `\eqref{lowbound}`): `deriv2BlockAvgBiasSq_le`,
  `deriv2_averaged_exact_error_decomp`, `deriv2AdmissibleAvgSet`,
  `deriv2_sup_error_bounds`, `deriv2_averaged_sup_error_bounds`,
  `deriv2_averaging_minimax_equiv`, `deriv2_averaging_minimax_equiv_witness`

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology

section AveragingMinimax

/-- Systematic block-averaging data bias bound
`‖ḡ_{m_o} - K_{m_o} f‖² ≤ (o / (m + 1)) ∫_0^1 (g'(x))² dx` when `1 ≤ o` and `o ∣ m`. -/
theorem deriv2BlockAvgBiasSq_le {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m)
    (f : Lp ℝ 2 unitIccMeasure) :
    ‖fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) -
        deriv2SemiDiscreteOp (m / o) f‖ ^ 2 ≤
      ((o : ℝ) / (m + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2 := by
  set m_o := m / o
  have hm_eq : m_o * o = m := Nat.div_mul_cancel hdvd
  have ho_pos : (0 : ℝ) < o := Nat.cast_pos.2 ho
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  let p : ℕ → ℝ := fun i ↦ ((i * o : ℕ) : ℝ) / (m + 1 : ℝ)
  let g := deriv2Integral f
  let g' := deriv2IntegralDeriv f
  have hg'_cont := continuousOn_deriv2IntegralDeriv f
  have hp_Icc : ∀ i ≤ m_o, p i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ by
    dsimp only [p]; refine ⟨by positivity, div_le_one_of_le₀ ?_ hm1_pos.le⟩
    have hmul : i * o ≤ m := hm_eq ▸ Nat.mul_le_mul_right o hi
    exact_mod_cast hmul.trans (Nat.le_succ m)
  have hcoord : ∀ i : Fin m_o,
      (fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) i -
          deriv2SemiDiscreteOp m_o f i) ^ 2 ≤
        ((o : ℝ) / (m + 1 : ℝ)) * ∫ t in p i.1..p (i.1 + 1), (g' t) ^ 2 := fun i ↦ by
    have hp_le : p i.1 ≤ p (i.1 + 1) := by
      dsimp only [p]; gcongr; exact Nat.le_succ _
    have hsub_Icc : Set.Icc (p i.1) (p (i.1 + 1)) ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc (hp_Icc i.1 i.isLt.le).1 (hp_Icc (i.1 + 1) i.isLt).2
    have hcoarse_mem : uniformGrid m_o i ∈ Set.Icc (p i.1) (p (i.1 + 1)) := by
      rw [uniformGrid_def]; dsimp only [p]
      have hmo_pos : (0 : ℝ) < m_o + 1 := by positivity
      constructor
      · rw [div_le_div_iff₀ hm1_pos hmo_pos]
        have hnat : (i.1 * o) * (m_o + 1) ≤ (i.1 + 1) * (m + 1) := by
          rw [← hm_eq]
          have hi_lt : i.1 < m_o := i.isLt
          nlinarith
        exact_mod_cast hnat
      · rw [div_le_div_iff₀ hmo_pos hm1_pos]
        have hnat : (i.1 + 1) * (m + 1) ≤ ((i.1 + 1) * o) * (m_o + 1) := by
          rw [← hm_eq]; nlinarith [ho]
        exact_mod_cast hnat
    have hfine_mem : ∀ j : Fin o,
        (((i.1 * o + j.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) ∈ Set.Icc (p i.1) (p (i.1 + 1)) :=
      fun j ↦ by
        dsimp only [p]
        exact ⟨div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : i.1 * o ≤ i.1 * o + j.1 + 1)) hm1_pos.le,
          div_le_div_of_nonneg_right
            (by exact_mod_cast (by have := j.isLt; nlinarith : i.1 * o + j.1 + 1 ≤ (i.1 + 1) * o))
            hm1_pos.le⟩
    have hdiff_le : ∀ x₁ ∈ Set.Icc (p i.1) (p (i.1 + 1)), ∀ x₂ ∈ Set.Icc (p i.1) (p (i.1 + 1)),
        |g x₁ - g x₂| ≤ ∫ t in p i.1..p (i.1 + 1), |g' t| := fun x₁ hx₁ x₂ hx₂ ↦ by
      have hg_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = ∫ t in (0 : ℝ)..x, g' t :=
        fun x hx ↦ (integral_deriv2IntegralDeriv_eq f hx).symm
      rw [hg_eq x₁ (hsub_Icc hx₁), hg_eq x₂ (hsub_Icc hx₂)]
      have h0x₂ : IntervalIntegrable g' volume 0 x₂ :=
        (hg'_cont.mono (Set.Icc_subset_Icc_right (hsub_Icc hx₂).2)).intervalIntegrable_of_Icc
          (hsub_Icc hx₂).1
      have hx₂x₁ : IntervalIntegrable g' volume x₂ x₁ :=
        (hg'_cont.mono (Set.uIcc_subset_Icc (hsub_Icc hx₂) (hsub_Icc hx₁))).intervalIntegrable
      have hsub_int : (∫ t in (0 : ℝ)..x₁, g' t) - (∫ t in (0 : ℝ)..x₂, g' t) =
          ∫ t in x₂..x₁, g' t := by
        rw [← intervalIntegral.integral_add_adjacent_intervals h0x₂ hx₂x₁]; ring
      rw [hsub_int]
      rcases le_total x₂ x₁ with hle | hle
      · exact (intervalIntegral.abs_integral_le_integral_abs (a := x₂) (b := x₁) (μ := volume)
            hle).trans
          (intervalIntegral.integral_mono_interval hx₂.1 hle hx₁.2
            (.of_forall fun _ ↦ abs_nonneg _)
            ((hg'_cont.mono hsub_Icc).abs.intervalIntegrable_of_Icc hp_le))
      · rw [intervalIntegral.integral_symm x₁ x₂, abs_neg]
        exact (intervalIntegral.abs_integral_le_integral_abs (a := x₁) (b := x₂) (μ := volume)
            hle).trans
          (intervalIntegral.integral_mono_interval hx₁.1 hle hx₂.2
            (.of_forall fun _ ↦ abs_nonneg _)
            ((hg'_cont.mono hsub_Icc).abs.intervalIntegrable_of_Icc hp_le))
    have havg_abs : |fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) i -
        deriv2SemiDiscreteOp m_o f i| ≤ ∫ t in p i.1..p (i.1 + 1), |g' t| := by
      rw [fineGridBlockAverage_apply, deriv2SemiDiscreteOp_apply]
      have hrew : (1 / (o : ℝ)) * (∑ j : Fin o, deriv2Integral f
            (uniformGrid m ⟨i.1 * o + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
              ((Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right o i.isLt)).trans
                (Nat.div_mul_le_self m o))⟩)) - deriv2Integral f (uniformGrid m_o i) =
          (1 / (o : ℝ)) * ∑ j : Fin o, (g (((i.1 * o + j.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) -
            g (uniformGrid m_o i)) := by
        simp only [uniformGrid_def, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_sub]
        field_simp [ho_pos.ne']
      simp only [deriv2ExactData_apply]
      rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / (o : ℝ))]
      calc (1 / (o : ℝ)) * |∑ j : Fin o, (g (((i.1 * o + j.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) -
              g (uniformGrid m_o i))|
          ≤ (1 / (o : ℝ)) * ∑ j : Fin o, |g (((i.1 * o + j.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) -
              g (uniformGrid m_o i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (o : ℝ)) * ∑ _j : Fin o, ∫ t in p i.1..p (i.1 + 1), |g' t| :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ hdiff_le _ (hfine_mem j) _ hcoarse_mem) (by positivity)
        _ = ∫ t in p i.1..p (i.1 + 1), |g' t| := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [ho_pos.ne']
    have hp_diff : p (i.1 + 1) - p i.1 = (o : ℝ) / (m + 1 : ℝ) := by
      dsimp only [p]; push_cast; ring
    calc (fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) i -
            deriv2SemiDiscreteOp m_o f i) ^ 2
        = |fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) i -
            deriv2SemiDiscreteOp m_o f i| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ t in p i.1..p (i.1 + 1), |g' t|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) havg_abs 2
      _ ≤ (p (i.1 + 1) - p i.1) * ∫ t in p i.1..p (i.1 + 1), (g' t) ^ 2 :=
          intervalIntegral_abs_sq_le hp_le (hg'_cont.mono hsub_Icc)
      _ = ((o : ℝ) / (m + 1 : ℝ)) * ∫ t in p i.1..p (i.1 + 1), (g' t) ^ 2 := by rw [hp_diff]
  have hnorm_sum : ‖fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) -
      deriv2SemiDiscreteOp m_o f‖ ^ 2 =
      ∑ i : Fin m_o, (fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) i -
        deriv2SemiDiscreteOp m_o f i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rfl
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := m_o)
    (f := fun t ↦ (g' t) ^ 2) (μ := volume) fun i hi ↦
      ((hg'_cont.pow 2).mono
        (Set.uIcc_subset_Icc (hp_Icc i hi.le) (hp_Icc (i + 1) hi))).intervalIntegrable
  rw [show p 0 = 0 by simp [p]] at hsum_adj
  calc ‖fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) -
          deriv2SemiDiscreteOp m_o f‖ ^ 2
      ≤ ∑ i : Fin m_o, ((o : ℝ) / (m + 1 : ℝ)) * ∫ t in p i.1..p (i.1 + 1), (g' t) ^ 2 := by
        rw [hnorm_sum]; exact Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ((o : ℝ) / (m + 1 : ℝ)) * ∫ t in (0 : ℝ)..p m_o, (g' t) ^ 2 := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
          (fun i ↦ ∫ t in p i..p (i + 1), (g' t) ^ 2), hsum_adj]
    _ ≤ ((o : ℝ) / (m + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, (g' t) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_interval le_rfl (hp_Icc m_o le_rfl).1
            (hp_Icc m_o le_rfl).2 (.of_forall fun _ ↦ sq_nonneg _)
            ((hg'_cont.pow 2).intervalIntegrable_of_Icc zero_le_one))
          (by positivity)

private lemma isStandardWhiteNoise_comp_equiv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) {Z : Fin m₂ → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    IsStandardWhiteNoise μ (fun l ↦ Z (e l)) := by
  rw [isStandardWhiteNoise_iff]
  exact ⟨fun l ↦ hZ.memLp (e l), fun l ↦ hZ.integral_eq_zero (e l),
    fun l ↦ hZ.integral_sq_eq_one (e l),
    fun _ _ hne ↦ hZ.integral_mul_eq_zero (e.injective.ne hne)⟩

/-- Exact expected squared `L²`-error decomposition for `deriv2AveragedEstimator`
(`1 ≤ o`, `o ∣ m`). -/
theorem deriv2_averaged_exact_error_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m) (k : ℕ)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    ∫ ω, ‖deriv2AveragedEstimator o k m f δ Z ω - f‖ ^ 2 ∂μ =
      (δ ^ 2 / (o : ℝ)) *
          (∑ j : Fin (m / o), if j.1 < k then (deriv2DiscreteSigma (m / o) j)⁻¹ ^ 2 else 0) +
        (∑ j : Fin (m / o), if j.1 < k then
          ⟪fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) -
            deriv2SemiDiscreteOp (m / o) f, discreteSinVec (m / o) j⟫_ℝ ^ 2 /
              deriv2DiscreteSigma (m / o) j ^ 2 else 0) +
        (∑ j : Fin (m / o), if k ≤ j.1 then ⟪f, deriv2DiscreteV (m / o) j⟫_ℝ ^ 2 else 0) +
        ‖f - deriv2Proj (m / o) f‖ ^ 2 := by
  set m_o := m / o
  have hm_eq : m_o * o = m := Nat.div_mul_cancel hdvd
  let e : Fin (m_o * o) ≃ Fin m := finCongr hm_eq
  let Z' : Fin (m_o * o) → Ω → ℝ := fun l ↦ Z (e l)
  let g' : Fin (m_o * o) → ℝ := fun l ↦ deriv2ExactData m f (e l)
  have hZ' : IsStandardWhiteNoise μ Z' := isStandardWhiteNoise_comp_equiv e hZ
  have havg_eq : ∀ ω, fineGridBlockAverage m o (noisyData (deriv2ExactData m f) δ Z ω) =
      blockAverage (noisyData g' δ Z' ω) := fun ω ↦ by
    ext i
    rw [fineGridBlockAverage_apply, blockAverage_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [noisyData_apply, g', Z', e, finCongr_apply, Fin.cast_mk, blockIndex_def]
  have havg_det : fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) =
      blockAverage (WithLp.toLp 2 g') := by
    ext i
    rw [fineGridBlockAverage_apply, blockAverage_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g', e, finCongr_apply, Fin.cast_mk, blockIndex_def]
  set b := fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) -
    deriv2SemiDiscreteOp m_o f
  set s₁ := Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k)
  set r := -(∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ k ≤ j.1),
      ⟪f, deriv2DiscreteV m_o j⟫_ℝ • deriv2DiscreteV m_o j) + (deriv2Proj m_o f - f)
  have hrew : (fun ω ↦ ‖deriv2AveragedEstimator o k m f δ Z ω - f‖ ^ 2) = fun ω ↦
      ‖(∑ j ∈ s₁, ⟪b + noisyData 0 (δ / Real.sqrt o) (blockAvgNoise Z') ω,
          discreteSinVec m_o j⟫_ℝ •
            ((deriv2DiscreteSigma m_o j)⁻¹ • deriv2DiscreteV m_o j)) + r‖ ^ 2 := by
    ext ω
    rw [deriv2AveragedEstimator_def, havg_eq ω, deriv2SpectralCutoff_sub_eq,
      blockAverage_noisyData_eq_add ho, ← havg_det,
      show fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) +
          noisyData 0 (δ / Real.sqrt o) (blockAvgNoise Z') ω - deriv2SemiDiscreteOp m_o f =
        b + noisyData 0 (δ / Real.sqrt o) (blockAvgNoise Z') ω by dsimp [b]; abel]
    congr 2
    dsimp only [m_o, s₁, r]
    simp_rw [smul_smul, ← div_eq_mul_inv]
    abel
  rw [hrew, integral_norm_sq_biased_sum_finset_add_det_of_orthonormal
    (isStandardWhiteNoise_blockAvgNoise ho hZ') (δ / Real.sqrt o) s₁
    (orthonormal_discreteSinVec m_o), div_pow, Real.sq_sqrt (Nat.cast_nonneg o),
    norm_sq_three_part_decomp k m_o b f]
  have hv_norm : ∑ j ∈ s₁, ‖(deriv2DiscreteSigma m_o j)⁻¹ • deriv2DiscreteV m_o j‖ ^ 2 =
      ∑ j : Fin m_o, if j.1 < k then (deriv2DiscreteSigma m_o j)⁻¹ ^ 2 else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [norm_smul, (orthonormal_deriv2DiscreteV m_o).norm_eq_one j, mul_one,
        Real.norm_eq_abs, sq_abs]
    · rfl
  rw [hv_norm]; ring

/-- Minimax expected squared `L²`-error `err(δ, m, s, ρ)` of `deriv2Estimator` over `k ≤ m`. -/
def deriv2MinimaxErr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (s ρ : ℝ) : ℝ :=
  (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one fun k ↦
    sSup ((fun f ↦ ∫ ω, ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2 ∂μ) '' deriv2SourceSet s ρ)
theorem deriv2MinimaxErr_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (s ρ : ℝ) :
    deriv2MinimaxErr μ m δ Z s ρ =
      (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one fun k ↦
        sSup ((fun f ↦ ∫ ω, ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2 ∂μ) ''
          deriv2SourceSet s ρ) := by rfl

/-- Minimax expected squared `L²`-error `ērr(δ, m_o, s, ρ)` of `deriv2AveragedEstimator` over
`k ≤ m / o`. -/
def deriv2AveragedMinimaxErr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (o m : ℕ) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (s ρ : ℝ) : ℝ :=
  (Finset.range (m / o + 1)).inf' Finset.nonempty_range_add_one fun k ↦
    sSup ((fun f ↦ ∫ ω, ‖deriv2AveragedEstimator o k m f δ Z ω - f‖ ^ 2 ∂μ) ''
      deriv2SourceSet s ρ)
theorem deriv2AveragedMinimaxErr_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (o m : ℕ)
    (δ : ℝ) (Z : Fin m → Ω → ℝ) (s ρ : ℝ) :
    deriv2AveragedMinimaxErr μ o m δ Z s ρ =
      (Finset.range (m / o + 1)).inf' Finset.nonempty_range_add_one fun k ↦
        sSup ((fun f ↦ ∫ ω, ‖deriv2AveragedEstimator o k m f δ Z ω - f‖ ^ 2 ∂μ) ''
          deriv2SourceSet s ρ) := by rfl

/-- Admissible block-averaging set `O_{m,δ,ρ}`. -/
def deriv2AdmissibleAvgSet (m : ℕ) (δ ρ : ℝ) : Set ℕ :=
  {o : ℕ | 1 ≤ o ∧ (o : ℝ) ≤ max (Real.sqrt (((m + 1 : ℝ) * δ ^ 2) / ρ ^ 2)) 1 ∧ o ∣ m}
theorem deriv2AdmissibleAvgSet_def (m : ℕ) (δ ρ : ℝ) :
    deriv2AdmissibleAvgSet m δ ρ =
      {o : ℕ | 1 ≤ o ∧ (o : ℝ) ≤ max (Real.sqrt (((m + 1 : ℝ) * δ ^ 2) / ρ ^ 2)) 1 ∧ o ∣ m} := by
  rfl
@[simp, grind =] theorem mem_deriv2AdmissibleAvgSet {m : ℕ} {δ ρ : ℝ} {o : ℕ} :
    o ∈ deriv2AdmissibleAvgSet m δ ρ ↔
      1 ≤ o ∧ (o : ℝ) ≤ max (Real.sqrt (((m + 1 : ℝ) * δ ^ 2) / ρ ^ 2)) 1 ∧ o ∣ m := by rfl

/-- `1` always belongs to `deriv2AdmissibleAvgSet m δ ρ`. -/
theorem one_mem_deriv2AdmissibleAvgSet (m : ℕ) (δ ρ : ℝ) :
    1 ∈ deriv2AdmissibleAvgSet m δ ρ :=
  ⟨le_rfl, by simp, one_dvd m⟩

/-- Two-sided worst-case error bounds on `deriv2Estimator` when `ρ² ≤ (m + 1) δ²` (`k ≤ m`). -/
theorem deriv2_sup_error_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) {s ρ : ℝ}
    (hs : 3 / 4 < s) (hρ : 0 ≤ ρ) (δ : ℝ) (hdom : ρ ^ 2 ≤ (m + 1 : ℝ) * δ ^ 2)
    {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    (16 / Real.pi ^ (4 * (s + 1))) *
        ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 + ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) ≤
      sSup ((fun f ↦ ∫ ω, ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2 ∂μ) '' deriv2SourceSet s ρ) ∧
    sSup ((fun f ↦ ∫ ω, ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2 ∂μ) '' deriv2SourceSet s ρ) ≤
      (3 * Real.pi ^ 4 + 1 / 2) *
        ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 + ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) := by
  let S := (fun f ↦ ∫ ω, ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2 ∂μ) '' deriv2SourceSet s ρ
  have hne : S.Nonempty := ⟨_, ⟨0, zero_mem_deriv2SourceSet hρ, rfl⟩⟩
  have hup_pt : ∀ f ∈ deriv2SourceSet s ρ, ∫ ω, ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2 ∂μ ≤
      (3 * Real.pi ^ 4 + 1 / 2) *
        ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 + ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) := fun f hf ↦ by
    rw [deriv2_exact_error_decomp k m f δ hZ]
    have hv : δ ^ 2 * (∑ j : Fin m, if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0) ≤
        3 * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left
        (sum_inv_sq_deriv2DiscreteSigma_bounds m hk).2 (sq_nonneg δ)
      linarith [show δ ^ 2 * (3 * Real.pi ^ 4 * (k : ℝ) ^ 5 / (m + 1 : ℝ)) =
        3 * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) by ring]
    have ha := sum_inner_deriv2DiscreteV_sq_le m k (by linarith) hf
    have hd := norm_sub_deriv2Proj_sq_le m hs hf
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hd0 : ρ ^ 2 / (2 * (m + 1 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) * (ρ ^ 2 / (0 + 1 : ℝ) ^ (4 * s)) := by
        simp only [zero_add, Real.one_rpow, div_one]
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by nlinarith
        calc ρ ^ 2 / (2 * (m + 1 : ℝ) ^ 2) ≤ ρ ^ 2 / 2 :=
              div_le_div_of_nonneg_left (sq_nonneg ρ) (by norm_num) (by linarith)
          _ = (1 / 2 : ℝ) * ρ ^ 2 := by ring
      have hpos1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((0 : ℕ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) := by positivity
      simp only [Nat.cast_zero] at hv ha hpos1 ⊢
      have ha' : 3 * Real.pi ^ 4 * ρ ^ 2 / (0 + 1 : ℝ) ^ (4 * s) =
          3 * Real.pi ^ 4 * (ρ ^ 2 / (0 + 1 : ℝ) ^ (4 * s)) := by ring
      linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hk_pos)
      have hd1 : ρ ^ 2 / (2 * (m + 1 : ℝ) ^ 2) ≤
          (1 / 2 : ℝ) * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) := by
        calc ρ ^ 2 / (2 * (m + 1 : ℝ) ^ 2)
            ≤ ((m + 1 : ℝ) * δ ^ 2) / (2 * (m + 1 : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hdom (by positivity)
          _ = (1 / 2 : ℝ) * (1 / (m + 1 : ℝ) * δ ^ 2) := by
              field_simp [(by positivity : (m + 1 : ℝ) ≠ 0)]
          _ ≤ (1 / 2 : ℝ) * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) := by
              gcongr
      have hpos2 : 0 ≤ (1 / 2 : ℝ) * (ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) := by positivity
      have ha' : 3 * Real.pi ^ 4 * ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) =
          3 * Real.pi ^ 4 * (ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) := by ring
      linarith
  have hbdd : BddAbove S := ⟨_, by rintro _ ⟨f, hf, rfl⟩; exact hup_pt f hf⟩
  refine ⟨?_, csSup_le hne (by rintro _ ⟨f, hf, rfl⟩; exact hup_pt f hf)⟩
  have hc'_le : 16 / Real.pi ^ (4 * (s + 1)) ≤ 8 / 5 := by
    have hp4 : (81 : ℝ) ≤ Real.pi ^ (4 * (s + 1)) := by
      calc (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ Real.pi ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) Real.pi_gt_three.le (by norm_num)
        _ ≤ Real.pi ^ (4 * (s + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    calc 16 / Real.pi ^ (4 * (s + 1)) ≤ 16 / 81 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp4
      _ ≤ 8 / 5 := by norm_num
  rcases lt_or_eq_of_le hk with hlt | hk_eq
  · obtain ⟨f₀, hf₀, happrox⟩ := exists_mem_deriv2SourceSet_approx_error_ge m hlt s hρ
    refine le_trans ?_ (le_csSup hbdd ⟨f₀, hf₀, rfl⟩)
    dsimp only
    rw [deriv2_exact_error_decomp k m f₀ δ hZ]
    have hvar : (16 / Real.pi ^ (4 * (s + 1))) * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) ≤
        δ ^ 2 * (∑ j : Fin m, if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0) := by
      calc (16 / Real.pi ^ (4 * (s + 1))) * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2)
          ≤ (16 / 5 : ℝ) * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) :=
            mul_le_mul_of_nonneg_right (hc'_le.trans (by norm_num)) (by positivity)
        _ = δ ^ 2 * ((16 : ℝ) * (k : ℝ) ^ 5 / (5 * (m + 1 : ℝ))) := by
            field_simp [(by positivity : (m + 1 : ℝ) ≠ 0)]
        _ ≤ δ ^ 2 * (∑ j : Fin m, if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_deriv2DiscreteSigma_bounds m hk).1 (sq_nonneg δ)
    have hdisc : 0 ≤ ‖f₀ - deriv2Proj m f₀‖ ^ 2 := sq_nonneg _
    have hap' : (16 / Real.pi ^ (4 * (s + 1))) * (ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) =
        16 * ρ ^ 2 / (Real.pi ^ (4 * (s + 1)) * (k + 1 : ℝ) ^ (4 * s)) := by ring
    linarith
  · subst hk_eq
    refine le_trans ?_ (le_csSup hbdd ⟨0, zero_mem_deriv2SourceSet hρ, rfl⟩)
    dsimp only
    rw [deriv2_exact_error_decomp k k 0 δ hZ]
    have hvar := mul_le_mul_of_nonneg_left
      (sum_inv_sq_deriv2DiscreteSigma_bounds k le_rfl).1 (sq_nonneg δ)
    have hm1_ge : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hm)
    have hrpow_ge : (k + 1 : ℝ) ^ 2 ≤ (k + 1 : ℝ) ^ (4 * s) := by
      rw [← Real.rpow_natCast (k + 1 : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
    have hsec : ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) ≤ (k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2 := by
      calc ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)
          ≤ ρ ^ 2 / (k + 1 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) hrpow_ge
        _ ≤ ((k + 1 : ℝ) * δ ^ 2) / (k + 1 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hdom (by positivity)
        _ = 1 / (k + 1 : ℝ) * δ ^ 2 := by
            field_simp [(by positivity : (k + 1 : ℝ) ≠ 0)]
        _ ≤ (k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2 := by gcongr
    have hpos_sum : 0 ≤ (∑ j : Fin k, if k ≤ j.1 then ⟪(0 : Lp ℝ 2 unitIccMeasure),
        deriv2DiscreteV k j⟫_ℝ ^ 2 else 0) + ‖(0 : Lp ℝ 2 unitIccMeasure) - deriv2Proj k 0‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (sq_nonneg _)
    have hsplit16 : δ ^ 2 * ((16 : ℝ) * (k : ℝ) ^ 5 / (5 * (k + 1 : ℝ))) =
        (8 / 5 : ℝ) * ((k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2 +
          (k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2) := by
      field_simp [(by positivity : (k + 1 : ℝ) ≠ 0)]; ring
    have hcomb : (16 / Real.pi ^ (4 * (s + 1))) *
        ((k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2 + ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) ≤
        (8 / 5 : ℝ) * ((k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2 +
          (k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2) := by
      have h1 : (k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2 + ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) ≤
          (k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2 + (k : ℝ) ^ 5 / (k + 1 : ℝ) * δ ^ 2 := by linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        (mul_le_mul_of_nonneg_right hc'_le (by positivity))
    linarith

/-- Two-sided worst-case error bounds on `deriv2AveragedEstimator` when
`(o : ℝ) ^ 2 * ρ ^ 2 ≤ (m + 1) * δ ^ 2` (`1 ≤ o`, `o ∣ m`, `k ≤ m / o`). -/
theorem deriv2_averaged_sup_error_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m o k : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o) (hdvd : o ∣ m)
    (hk : k ≤ m / o) {s ρ : ℝ} (hs : 3 / 4 < s) (hρ : 0 ≤ ρ) (δ : ℝ)
    (ho_dom : (o : ℝ) ^ 2 * ρ ^ 2 ≤ (m + 1 : ℝ) * δ ^ 2)
    {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    (16 / Real.pi ^ (4 * (s + 1))) *
        ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 + ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) ≤
      sSup ((fun f ↦ ∫ ω, ‖deriv2AveragedEstimator o k m f δ Z ω - f‖ ^ 2 ∂μ) ''
        deriv2SourceSet s ρ) ∧
    sSup ((fun f ↦ ∫ ω, ‖deriv2AveragedEstimator o k m f δ Z ω - f‖ ^ 2 ∂μ) ''
        deriv2SourceSet s ρ) ≤
      (15 / 2 : ℝ) * Real.pi ^ 4 *
        ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 + ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) := by
  set m_o := m / o
  have hm_eq : m_o * o = m := Nat.div_mul_cancel hdvd
  have ho_le_m : o ≤ m := Nat.le_of_dvd hm hdvd
  have hmo_ge1 : 1 ≤ m_o := by
    by_contra hc; push Not at hc
    have h0 : m_o = 0 := by omega
    rw [h0, zero_mul] at hm_eq; omega
  have ho_pos : (0 : ℝ) < o := Nat.cast_pos.2 ho
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hmo1_pos : (0 : ℝ) < m_o + 1 := by positivity
  have hm1_le_prod : (m + 1 : ℝ) ≤ (o : ℝ) * (m_o + 1 : ℝ) := by
    have hnat : m + 1 ≤ o * (m_o + 1) := by rw [← hm_eq]; nlinarith
    exact_mod_cast hnat
  have hmo_inv_le : 1 / (m_o + 1 : ℝ) ≤ (o : ℝ) / (m + 1 : ℝ) := by
    rw [div_le_div_iff₀ hmo1_pos hm1_pos, one_mul]; exact hm1_le_prod
  let S := (fun f ↦ ∫ ω, ‖deriv2AveragedEstimator o k m f δ Z ω - f‖ ^ 2 ∂μ) ''
    deriv2SourceSet s ρ
  have hne : S.Nonempty := ⟨_, ⟨0, zero_mem_deriv2SourceSet hρ, rfl⟩⟩
  have hup_pt : ∀ f ∈ deriv2SourceSet s ρ,
      ∫ ω, ‖deriv2AveragedEstimator o k m f δ Z ω - f‖ ^ 2 ∂μ ≤
        (15 / 2 : ℝ) * Real.pi ^ 4 *
          ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 + ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) := fun f hf ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hzero : ∀ ω, ‖deriv2AveragedEstimator o 0 m f δ Z ω - f‖ ^ 2 = ‖f‖ ^ 2 := fun ω ↦ by
        rw [deriv2AveragedEstimator_def, deriv2SpectralCutoff_zero, zero_sub, norm_neg]
      simp_rw [hzero, integral_const, probReal_univ, smul_eq_mul, one_mul, Nat.cast_zero,
        zero_pow (by norm_num : 5 ≠ 0), zero_div, zero_mul, zero_add, Real.one_rpow, div_one]
      have h1 : ‖f‖ ^ 2 ≤ ρ ^ 2 := by
        simpa using pow_le_pow_left₀ (norm_nonneg f)
          (norm_le_of_mem_deriv2SourceSet (by linarith) hf) 2
      have hpi : (1 : ℝ) ≤ (15 / 2 : ℝ) * Real.pi ^ 4 := by
        have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 4; linarith
      exact h1.trans (le_mul_of_one_le_left (sq_nonneg ρ) hpi)
    · rw [deriv2_averaged_exact_error_decomp ho hdvd k f δ hZ]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      have hk5_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ hk1
      have hterm1 : (δ ^ 2 / (o : ℝ)) *
          (∑ j : Fin m_o, if j.1 < k then (deriv2DiscreteSigma m_o j)⁻¹ ^ 2 else 0) ≤
          3 * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) := by
        calc (δ ^ 2 / (o : ℝ)) *
              (∑ j : Fin m_o, if j.1 < k then (deriv2DiscreteSigma m_o j)⁻¹ ^ 2 else 0)
            ≤ (δ ^ 2 / (o : ℝ)) * (3 * Real.pi ^ 4 * (k : ℝ) ^ 5 / (m_o + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (sum_inv_sq_deriv2DiscreteSigma_bounds m_o hk).2 (by positivity)
          _ = 3 * Real.pi ^ 4 * (k : ℝ) ^ 5 * δ ^ 2 / ((o : ℝ) * (m_o + 1 : ℝ)) := by
              field_simp [ho_pos.ne', hmo1_pos.ne']
          _ ≤ 3 * Real.pi ^ 4 * (k : ℝ) ^ 5 * δ ^ 2 / (m + 1 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hm1_pos hm1_le_prod
          _ = 3 * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) := by ring
      set b := fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) -
        deriv2SemiDiscreteOp m_o f
      have hb_sum : ∑ j : Fin m_o, ⟪b, discreteSinVec m_o j⟫_ℝ ^ 2 = ‖b‖ ^ 2 := by
        have h := (discreteSinBasis m_o).sum_sq_inner_right b
        simpa only [coe_discreteSinBasis, real_inner_comm] using h
      have hb_norm : ‖b‖ ^ 2 ≤ ((o : ℝ) / (m + 1 : ℝ)) * ρ ^ 2 :=
        (deriv2BlockAvgBiasSq_le ho hdvd f).trans
          (mul_le_mul_of_nonneg_left
            (intervalIntegral_deriv2IntegralDeriv_sq_le_of_mem_deriv2SourceSet (by linarith) hf)
            (by positivity))
      have hterm2 : (∑ j : Fin m_o, if j.1 < k then
            ⟪b, discreteSinVec m_o j⟫_ℝ ^ 2 / deriv2DiscreteSigma m_o j ^ 2 else 0) ≤
          3 * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) := by
        have hpt : ∀ j : Fin m_o, (if j.1 < k then
            ⟪b, discreteSinVec m_o j⟫_ℝ ^ 2 / deriv2DiscreteSigma m_o j ^ 2 else 0) ≤
            (3 * Real.pi ^ 4 * (k : ℝ) ^ 4 / (m_o + 1 : ℝ)) *
              ⟪b, discreteSinVec m_o j⟫_ℝ ^ 2 := fun j ↦ by
          split_ifs with hjk
          · rw [div_eq_mul_inv, ← inv_pow, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            refine (inv_sq_deriv2DiscreteSigma_bounds m_o j).2.trans ?_
            gcongr; exact_mod_cast Nat.succ_le_of_lt hjk
          · positivity
        calc (∑ j : Fin m_o, if j.1 < k then
              ⟪b, discreteSinVec m_o j⟫_ℝ ^ 2 / deriv2DiscreteSigma m_o j ^ 2 else 0)
            ≤ (3 * Real.pi ^ 4 * (k : ℝ) ^ 4 / (m_o + 1 : ℝ)) *
                ∑ j : Fin m_o, ⟪b, discreteSinVec m_o j⟫_ℝ ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hpt j
          _ = (3 * Real.pi ^ 4 * (k : ℝ) ^ 4) * (1 / (m_o + 1 : ℝ)) * ‖b‖ ^ 2 := by
              rw [hb_sum]; ring
          _ ≤ (3 * Real.pi ^ 4 * (k : ℝ) ^ 4) * ((o : ℝ) / (m + 1 : ℝ)) *
                (((o : ℝ) / (m + 1 : ℝ)) * ρ ^ 2) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hmo_inv_le (by positivity))
                hb_norm (sq_nonneg _) (by positivity)
          _ = 3 * Real.pi ^ 4 * (k : ℝ) ^ 4 * ((o : ℝ) ^ 2 * ρ ^ 2) / (m + 1 : ℝ) ^ 2 := by
              field_simp [hm1_pos.ne']
          _ ≤ 3 * Real.pi ^ 4 * (k : ℝ) ^ 4 * ((m + 1 : ℝ) * δ ^ 2) / (m + 1 : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left ho_dom (by positivity)) (by positivity)
          _ = 3 * Real.pi ^ 4 * ((k : ℝ) ^ 4 / (m + 1 : ℝ) * δ ^ 2) := by
              field_simp [hm1_pos.ne']
          _ ≤ 3 * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) := by
              have hk45 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by
                simpa using pow_le_pow_right₀ hk1 (by norm_num : 4 ≤ 5)
              gcongr
      have hterm3 : (∑ j : Fin m_o, if k ≤ j.1 then ⟪f, deriv2DiscreteV m_o j⟫_ℝ ^ 2 else 0) ≤
          (15 / 2 : ℝ) * Real.pi ^ 4 * (ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) := by
        refine (sum_inner_deriv2DiscreteV_sq_le m_o k (by linarith) hf).trans ?_
        rw [mul_div_assoc]; gcongr; norm_num
      have hterm4 : ‖f - deriv2Proj m_o f‖ ^ 2 ≤
          (3 / 2 : ℝ) * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) := by
        have hmo_sq : (1 / (m_o + 1 : ℝ)) ^ 2 ≤ ((o : ℝ) / (m + 1 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmo_inv_le 2
        have hpi : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * Real.pi ^ 4 := by
          have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 4; linarith
        calc ‖f - deriv2Proj m_o f‖ ^ 2
            ≤ ρ ^ 2 / (2 * (m_o + 1 : ℝ) ^ 2) := norm_sub_deriv2Proj_sq_le m_o hs hf
          _ = (1 / 2 : ℝ) * ρ ^ 2 * (1 / (m_o + 1 : ℝ)) ^ 2 := by field_simp [hmo1_pos.ne']
          _ ≤ (1 / 2 : ℝ) * ρ ^ 2 * ((o : ℝ) / (m + 1 : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hmo_sq (by positivity)
          _ = ((o : ℝ) ^ 2 * ρ ^ 2) / (2 * (m + 1 : ℝ) ^ 2) := by field_simp [hm1_pos.ne']
          _ ≤ ((m + 1 : ℝ) * δ ^ 2) / (2 * (m + 1 : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right ho_dom (by positivity)
          _ = (1 / 2 : ℝ) * (1 / (m + 1 : ℝ) * δ ^ 2) := by field_simp [hm1_pos.ne']
          _ ≤ (3 / 2 : ℝ) * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) :=
              mul_le_mul hpi (by gcongr) (by positivity) (by positivity)
      linarith
  have hbdd : BddAbove S := ⟨_, by rintro _ ⟨f, hf, rfl⟩; exact hup_pt f hf⟩
  refine ⟨?_, csSup_le hne (by rintro _ ⟨f, hf, rfl⟩; exact hup_pt f hf)⟩
  have hprod_le_2m1 : (o : ℝ) * (m_o + 1 : ℝ) ≤ 2 * (m + 1 : ℝ) := by
    have hnat : o * (m_o + 1) ≤ 2 * (m + 1) := by rw [← hm_eq]; nlinarith [ho_le_m]
    exact_mod_cast hnat
  have hc'_le : 16 / Real.pi ^ (4 * (s + 1)) ≤ 4 / 5 := by
    have hp4 : (81 : ℝ) ≤ Real.pi ^ (4 * (s + 1)) := by
      calc (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ Real.pi ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) Real.pi_gt_three.le (by norm_num)
        _ ≤ Real.pi ^ (4 * (s + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    calc 16 / Real.pi ^ (4 * (s + 1)) ≤ 16 / 81 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp4
      _ ≤ 4 / 5 := by norm_num
  rcases lt_or_eq_of_le hk with hlt | rfl
  · obtain ⟨f₀, hf₀, happrox⟩ := exists_mem_deriv2SourceSet_approx_error_ge m_o hlt s hρ
    refine le_trans ?_ (le_csSup hbdd ⟨f₀, hf₀, rfl⟩)
    dsimp only
    rw [deriv2_averaged_exact_error_decomp ho hdvd k f₀ δ hZ]
    have hvar : (16 / Real.pi ^ (4 * (s + 1))) * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) ≤
        (δ ^ 2 / (o : ℝ)) *
          (∑ j : Fin m_o, if j.1 < k then (deriv2DiscreteSigma m_o j)⁻¹ ^ 2 else 0) := by
      calc (16 / Real.pi ^ (4 * (s + 1))) * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2)
          ≤ (8 / 5 : ℝ) * ((k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) :=
            mul_le_mul_of_nonneg_right (hc'_le.trans (by norm_num)) (by positivity)
        _ = 16 * (k : ℝ) ^ 5 * δ ^ 2 / (5 * (2 * (m + 1 : ℝ))) := by
            field_simp [hm1_pos.ne']; ring
        _ ≤ 16 * (k : ℝ) ^ 5 * δ ^ 2 / (5 * ((o : ℝ) * (m_o + 1 : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = (δ ^ 2 / (o : ℝ)) * ((16 : ℝ) * (k : ℝ) ^ 5 / (5 * (m_o + 1 : ℝ))) := by
            field_simp [ho_pos.ne', hmo1_pos.ne']
        _ ≤ (δ ^ 2 / (o : ℝ)) *
              (∑ j : Fin m_o, if j.1 < k then (deriv2DiscreteSigma m_o j)⁻¹ ^ 2 else 0) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_deriv2DiscreteSigma_bounds m_o hk).1
              (by positivity)
    have hbias_nn : 0 ≤ ∑ j : Fin m_o, if j.1 < k then
        ⟪fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f₀)) -
          deriv2SemiDiscreteOp m_o f₀, discreteSinVec m_o j⟫_ℝ ^ 2 /
            deriv2DiscreteSigma m_o j ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hdisc_nn : 0 ≤ ‖f₀ - deriv2Proj m_o f₀‖ ^ 2 := sq_nonneg _
    have hap' : (16 / Real.pi ^ (4 * (s + 1))) * (ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) =
        16 * ρ ^ 2 / (Real.pi ^ (4 * (s + 1)) * (k + 1 : ℝ) ^ (4 * s)) := by ring
    linarith
  · refine le_trans ?_ (le_csSup hbdd ⟨0, zero_mem_deriv2SourceSet hρ, rfl⟩)
    dsimp only
    rw [deriv2_averaged_exact_error_decomp ho hdvd m_o 0 δ hZ]
    have hvar := mul_le_mul_of_nonneg_left
      (sum_inv_sq_deriv2DiscreteSigma_bounds m_o le_rfl).1 (by positivity : 0 ≤ δ ^ 2 / (o : ℝ))
    have hbias_nn : 0 ≤ ∑ j : Fin m_o, if j.1 < m_o then
        ⟪fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m 0)) -
          deriv2SemiDiscreteOp m_o 0, discreteSinVec m_o j⟫_ℝ ^ 2 /
            deriv2DiscreteSigma m_o j ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hrest_nn : 0 ≤ (∑ j : Fin m_o, if m_o ≤ j.1 then
        ⟪(0 : Lp ℝ 2 unitIccMeasure), deriv2DiscreteV m_o j⟫_ℝ ^ 2 else 0) +
        ‖(0 : Lp ℝ 2 unitIccMeasure) - deriv2Proj m_o 0‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (sq_nonneg _)
    have hfirst : (4 / 5 : ℝ) * ((m_o : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2) ≤
        (8 / 5 : ℝ) * ((m_o : ℝ) ^ 5 * δ ^ 2 / ((o : ℝ) * (m_o + 1 : ℝ))) := by
      calc (4 / 5 : ℝ) * ((m_o : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2)
          = (8 / 5 : ℝ) * ((m_o : ℝ) ^ 5 * δ ^ 2 / (2 * (m + 1 : ℝ))) := by
              field_simp [hm1_pos.ne']; ring
        _ ≤ (8 / 5 : ℝ) * ((m_o : ℝ) ^ 5 * δ ^ 2 / ((o : ℝ) * (m_o + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_le_2m1) (by norm_num)
    have hmo5_ge1 : (1 : ℝ) ≤ (m_o : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hmo_ge1)
    have hrpow_ge : (m_o + 1 : ℝ) ^ 2 ≤ (m_o + 1 : ℝ) ^ (4 * s) := by
      rw [← Real.rpow_natCast (m_o + 1 : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
    have hsec : ρ ^ 2 / (m_o + 1 : ℝ) ^ (4 * s) ≤
        (m_o : ℝ) ^ 5 * δ ^ 2 / ((o : ℝ) * (m_o + 1 : ℝ)) := by
      calc ρ ^ 2 / (m_o + 1 : ℝ) ^ (4 * s)
          ≤ ρ ^ 2 / (m_o + 1 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) hrpow_ge
        _ ≤ (m_o : ℝ) ^ 5 * (ρ ^ 2 * (1 / (m_o + 1 : ℝ)) / (m_o + 1 : ℝ)) := by
            rw [show ρ ^ 2 / (m_o + 1 : ℝ) ^ 2 = 1 * (ρ ^ 2 * (1 / (m_o + 1 : ℝ)) / (m_o + 1 : ℝ))
              by field_simp [hmo1_pos.ne']]
            exact mul_le_mul_of_nonneg_right hmo5_ge1 (by positivity)
        _ ≤ (m_o : ℝ) ^ 5 * (ρ ^ 2 * ((o : ℝ) / (m + 1 : ℝ)) / (m_o + 1 : ℝ)) := by gcongr
        _ = (m_o : ℝ) ^ 5 * ((o : ℝ) ^ 2 * ρ ^ 2) / ((o : ℝ) * (m_o + 1 : ℝ) * (m + 1 : ℝ)) := by
            field_simp [ho_pos.ne']
        _ ≤ (m_o : ℝ) ^ 5 * ((m + 1 : ℝ) * δ ^ 2) / ((o : ℝ) * (m_o + 1 : ℝ) * (m + 1 : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ho_dom (by positivity))
              (by positivity)
        _ = (m_o : ℝ) ^ 5 * δ ^ 2 / ((o : ℝ) * (m_o + 1 : ℝ)) := by field_simp [hm1_pos.ne']
    have hsplit : (δ ^ 2 / (o : ℝ)) * ((16 : ℝ) * (m_o : ℝ) ^ 5 / (5 * (m_o + 1 : ℝ))) =
        (8 / 5 : ℝ) * ((m_o : ℝ) ^ 5 * δ ^ 2 / ((o : ℝ) * (m_o + 1 : ℝ))) +
          (8 / 5 : ℝ) * ((m_o : ℝ) ^ 5 * δ ^ 2 / ((o : ℝ) * (m_o + 1 : ℝ))) := by
      field_simp [ho_pos.ne', hmo1_pos.ne']; ring
    have hc'_2 : 16 / Real.pi ^ (4 * (s + 1)) ≤ 8 / 5 := hc'_le.trans (by norm_num)
    have hp1 := mul_le_mul_of_nonneg_right hc'_le
      (by positivity : 0 ≤ (m_o : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2)
    have hp2 : (16 / Real.pi ^ (4 * (s + 1))) * (ρ ^ 2 / (m_o + 1 : ℝ) ^ (4 * s)) ≤
        (8 / 5 : ℝ) * ((m_o : ℝ) ^ 5 * δ ^ 2 / ((o : ℝ) * (m_o + 1 : ℝ))) :=
      (mul_le_mul_of_nonneg_left hsec (by positivity)).trans
        (mul_le_mul_of_nonneg_right hc'_2 (by positivity))
    linarith

/-- Two-sided minimax error equivalence between the fine-grid spectral cut-off estimator and the
block-averaged coarse-grid spectral cut-off estimator for `o ∈ deriv2AdmissibleAvgSet m δ ρ`. -/
theorem deriv2_averaging_minimax_equiv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m o : ℕ} (hm : 1 ≤ m) {s ρ δ : ℝ}
    (hs : 3 / 4 < s) (hρ : 0 < ρ)
    (ho : o ∈ deriv2AdmissibleAvgSet m δ ρ)
    {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    (16 / (Real.pi ^ (4 * s + 4) * (3 * Real.pi ^ 4 + 1 / 2))) *
        deriv2MinimaxErr μ m δ Z s ρ ≤
      deriv2AveragedMinimaxErr μ o m δ Z s ρ ∧
    deriv2AveragedMinimaxErr μ o m δ Z s ρ ≤
      (15 * Real.pi ^ (4 * s + 8) / 16) * deriv2MinimaxErr μ m δ Z s ρ := by
  rcases ho with ⟨ho1, ho_max, hdvd⟩
  set c : ℝ := 16 / (Real.pi ^ (4 * s + 4) * (3 * Real.pi ^ 4 + 1 / 2))
  set C : ℝ := 15 * Real.pi ^ (4 * s + 8) / 16
  have hpi4 : (81 : ℝ) ≤ Real.pi ^ 4 := by
    calc (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
      _ ≤ Real.pi ^ 4 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 4
  have hpi_4s4 : (81 : ℝ) ≤ Real.pi ^ (4 * s + 4) := by
    calc (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) := by norm_num
      _ ≤ Real.pi ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) Real.pi_gt_three.le (by norm_num)
      _ ≤ Real.pi ^ (4 * s + 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
  have hpi_4s8 : (6561 : ℝ) ≤ Real.pi ^ (4 * s + 8) := by
    calc (6561 : ℝ) = (3 : ℝ) ^ (8 : ℝ) := by norm_num
      _ ≤ Real.pi ^ (8 : ℝ) := Real.rpow_le_rpow (by norm_num) Real.pi_gt_three.le (by norm_num)
      _ ≤ Real.pi ^ (4 * s + 8) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
  rcases eq_or_lt_of_le ho1 with rfl | ho_gt1
  · have heq : deriv2AveragedMinimaxErr μ 1 m δ Z s ρ = deriv2MinimaxErr μ m δ Z s ρ := by
      simp_rw [deriv2AveragedMinimaxErr_def, deriv2MinimaxErr_def, Nat.div_one,
        deriv2AveragedEstimator_one]
    have herr_nn : 0 ≤ deriv2MinimaxErr μ m δ Z s ρ := by
      rw [deriv2MinimaxErr_def, Finset.le_inf'_iff]
      intro k _
      have hbdd : BddAbove ((fun f ↦ ∫ ω, ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2 ∂μ) ''
          deriv2SourceSet s ρ) := by
        refine ⟨δ ^ 2 * (∑ j : Fin m, if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0) +
          3 * Real.pi ^ 4 * ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) + ρ ^ 2 / (2 * (m + 1 : ℝ) ^ 2), ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        dsimp only
        rw [deriv2_exact_error_decomp k m f δ hZ]
        have ha := sum_inner_deriv2DiscreteV_sq_le m k (by linarith) hf
        have ha' : 3 * Real.pi ^ 4 * (ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)) =
            3 * Real.pi ^ 4 * ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) := by ring
        linarith [norm_sub_deriv2Proj_sq_le m hs hf]
      exact le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
        (le_csSup hbdd ⟨0, zero_mem_deriv2SourceSet hρ.le, rfl⟩)
    have hc_le1 : c ≤ 1 := by
      dsimp only [c]; rw [div_le_one (by positivity)]; nlinarith
    have h1_leC : 1 ≤ C := by dsimp only [C]; linarith
    rw [heq]
    exact ⟨by simpa using mul_le_mul_of_nonneg_right hc_le1 herr_nn,
      by simpa using mul_le_mul_of_nonneg_right h1_leC herr_nn⟩
  · have ho2 : 2 ≤ o := ho_gt1
    have ho_sqrt : (o : ℝ) ≤ Real.sqrt (((m + 1 : ℝ) * δ ^ 2) / ρ ^ 2) := by
      rcases le_max_iff.1 ho_max with h | h
      · exact h
      · exfalso; have : (2 : ℝ) ≤ o := by exact_mod_cast ho2
        linarith
    have ho_dom : (o : ℝ) ^ 2 * ρ ^ 2 ≤ (m + 1 : ℝ) * δ ^ 2 := by
      have hsq : (o : ℝ) ^ 2 ≤ ((m + 1 : ℝ) * δ ^ 2) / ρ ^ 2 := by
        calc (o : ℝ) ^ 2 ≤ Real.sqrt (((m + 1 : ℝ) * δ ^ 2) / ρ ^ 2) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg o) ho_sqrt 2
          _ = ((m + 1 : ℝ) * δ ^ 2) / ρ ^ 2 := Real.sq_sqrt (by positivity)
      exact (le_div_iff₀ (sq_pos_of_pos hρ)).1 hsq
    have hdom : ρ ^ 2 ≤ (m + 1 : ℝ) * δ ^ 2 := by
      have ho_one : (1 : ℝ) ≤ (o : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast ho1)
      nlinarith [sq_nonneg ρ]
    set m_o := m / o
    have hm_eq : m_o * o = m := Nat.div_mul_cancel hdvd
    have hmo_le_m : m_o ≤ m := Nat.div_le_self m o
    let Φ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 + ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s)
    set c' : ℝ := 16 / Real.pi ^ (4 * (s + 1))
    set C' : ℝ := 3 * Real.pi ^ 4 + 1 / 2
    have hc'_pos : 0 < c' := by positivity
    have hc_eq : c = c' / C' := by
      dsimp only [c, c', C']; rw [show 4 * (s + 1) = 4 * s + 4 by ring, div_div]
    have hC_eq : C = (15 * Real.pi ^ 4) / c' := by
      dsimp only [C, c']
      have hexp : Real.pi ^ (4 * s + 8) = Real.pi ^ 4 * Real.pi ^ (4 * (s + 1)) := by
        rw [show 4 * s + 8 = 4 + 4 * (s + 1) by ring, Real.rpow_add Real.pi_pos,
          show Real.pi ^ (4 : ℝ) = Real.pi ^ 4 by norm_num]
      rw [hexp]; field_simp [Real.pi_ne_zero]
    have hmin_fine_le : deriv2MinimaxErr μ m δ Z s ρ ≤
        C' * (Finset.range (m_o + 1)).inf' Finset.nonempty_range_add_one Φ := by
      obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one Φ
      rw [hkeq, deriv2MinimaxErr_def]
      have hk_m : k ∈ Finset.range (m + 1) :=
        Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.succ_le_succ hmo_le_m))
      exact (Finset.inf'_le _ hk_m).trans
        (deriv2_sup_error_bounds hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_m))
          hs hρ.le δ hdom hZ).2
    have hmin_coarse_ge : c' * (Finset.range (m_o + 1)).inf' Finset.nonempty_range_add_one Φ ≤
        deriv2AveragedMinimaxErr μ o m δ Z s ρ := by
      rw [deriv2AveragedMinimaxErr_def, Finset.le_inf'_iff]
      intro k hk
      exact (mul_le_mul_of_nonneg_left (Finset.inf'_le Φ hk) hc'_pos.le).trans
        (deriv2_averaged_sup_error_bounds hm ho1 hdvd
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hs hρ.le δ ho_dom hZ).1
    have hpart1 : c * deriv2MinimaxErr μ m δ Z s ρ ≤ deriv2AveragedMinimaxErr μ o m δ Z s ρ := by
      rw [hc_eq]
      calc (c' / C') * deriv2MinimaxErr μ m δ Z s ρ
          ≤ (c' / C') * (C' * (Finset.range (m_o + 1)).inf' Finset.nonempty_range_add_one Φ) :=
            mul_le_mul_of_nonneg_left hmin_fine_le (by positivity)
        _ = c' * (Finset.range (m_o + 1)).inf' Finset.nonempty_range_add_one Φ := by
            field_simp [(by positivity : C' ≠ 0)]
        _ ≤ deriv2AveragedMinimaxErr μ o m δ Z s ρ := hmin_coarse_ge
    have hmo_ge1 : 1 ≤ m_o := by
      rcases Nat.eq_zero_or_pos m_o with h0 | hpos
      · rw [h0, zero_mul] at hm_eq; omega
      · exact hpos
    have htail_Φ : ∀ k' : ℕ, m_o < k' → (1 / 2 : ℝ) * Φ m_o ≤ Φ k' := fun k' hk' ↦ by
      dsimp only [Φ]
      have hk'_5 : (m_o : ℝ) ^ 5 ≤ (k' : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk'.le) 5
      have hm1_pos : (0 : ℝ) < m + 1 := by positivity
      have hmo1_pos : (0 : ℝ) < m_o + 1 := by positivity
      have hmo_inv_le : 1 / (m_o + 1 : ℝ) ≤ (o : ℝ) / (m + 1 : ℝ) := by
        rw [div_le_div_iff₀ hmo1_pos hm1_pos, one_mul]
        have hnat : m + 1 ≤ o * (m_o + 1) := by
          rw [Nat.mul_add, mul_comm o m_o, hm_eq, mul_one]; omega
        exact_mod_cast hnat
      have hmo5_ge1 : (1 : ℝ) ≤ (m_o : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hmo_ge1)
      have hrpow_ge : (m_o + 1 : ℝ) ^ 2 ≤ (m_o + 1 : ℝ) ^ (4 * s) := by
        rw [← Real.rpow_natCast (m_o + 1 : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
      have hsec : ρ ^ 2 / (m_o + 1 : ℝ) ^ (4 * s) ≤ (m_o : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 := by
        calc ρ ^ 2 / (m_o + 1 : ℝ) ^ (4 * s)
            ≤ ρ ^ 2 / (m_o + 1 : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) hrpow_ge
          _ = ρ ^ 2 * (1 / (m_o + 1 : ℝ)) ^ 2 := by field_simp [hmo1_pos.ne']
          _ ≤ ρ ^ 2 * ((o : ℝ) / (m + 1 : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmo_inv_le 2)
                (sq_nonneg ρ)
          _ = ((o : ℝ) ^ 2 * ρ ^ 2) / (m + 1 : ℝ) ^ 2 := by field_simp [hm1_pos.ne']
          _ ≤ ((m + 1 : ℝ) * δ ^ 2) / (m + 1 : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right ho_dom (by positivity)
          _ = 1 / (m + 1 : ℝ) * δ ^ 2 := by field_simp [hm1_pos.ne']
          _ ≤ (m_o : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 := by gcongr
      have h1 : (m_o : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 ≤ (k' : ℝ) ^ 5 / (m + 1 : ℝ) * δ ^ 2 := by
        gcongr
      have h2 : 0 ≤ ρ ^ 2 / (k' + 1 : ℝ) ^ (4 * s) := by positivity
      linarith
    have hmin_fine_ge : (c' / 2) *
        (Finset.range (m_o + 1)).inf' Finset.nonempty_range_add_one Φ ≤
        deriv2MinimaxErr μ m δ Z s ρ := by
      rw [deriv2MinimaxErr_def, Finset.le_inf'_iff]
      intro k hk
      have hk_le_m : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine le_trans ?_ (deriv2_sup_error_bounds hm hk_le_m hs hρ.le δ hdom hZ).1
      rcases le_or_gt k m_o with hkle | hkgt
      · have hinf := Finset.inf'_le Φ (Finset.mem_range.2 (Nat.lt_succ_of_le hkle))
        have hinf_nn : 0 ≤ (Finset.range (m_o + 1)).inf' Finset.nonempty_range_add_one Φ := by
          rw [Finset.le_inf'_iff]; intro j _; dsimp only [Φ]; positivity
        nlinarith
      · have hinf := Finset.inf'_le Φ (Finset.mem_range.2 (Nat.lt_succ_self m_o))
        have ht := htail_Φ k hkgt
        nlinarith
    have hmin_coarse_le : deriv2AveragedMinimaxErr μ o m δ Z s ρ ≤
        ((15 / 2 : ℝ) * Real.pi ^ 4) *
          (Finset.range (m_o + 1)).inf' Finset.nonempty_range_add_one Φ := by
      obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one Φ
      rw [hkeq, deriv2AveragedMinimaxErr_def]
      exact (Finset.inf'_le _ hk).trans
        (deriv2_averaged_sup_error_bounds hm ho1 hdvd
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hs hρ.le δ ho_dom hZ).2
    have hpart2 : deriv2AveragedMinimaxErr μ o m δ Z s ρ ≤ C * deriv2MinimaxErr μ m δ Z s ρ := by
      rw [hC_eq]
      calc deriv2AveragedMinimaxErr μ o m δ Z s ρ
          ≤ ((15 / 2 : ℝ) * Real.pi ^ 4) *
              (Finset.range (m_o + 1)).inf' Finset.nonempty_range_add_one Φ := hmin_coarse_le
        _ = ((15 * Real.pi ^ 4) / c') *
              ((c' / 2) * (Finset.range (m_o + 1)).inf' Finset.nonempty_range_add_one Φ) := by
            field_simp [hc'_pos.ne']
        _ ≤ ((15 * Real.pi ^ 4) / c') * deriv2MinimaxErr μ m δ Z s ρ :=
            mul_le_mul_of_nonneg_left hmin_fine_ge (by positivity)
    exact ⟨hpart1, hpart2⟩

/-- Concrete non-vacuity witness on the product Rademacher space (`m = 4, o = 2, m_o = 2, s = 1,
ρ = 1, δ = 2`) satisfying strict positivity and the two-sided minimax averaging equivalence. -/
theorem deriv2_averaging_minimax_equiv_witness :
    2 ∈ deriv2AdmissibleAvgSet 4 2 1 ∧
      0 < (16 / (Real.pi ^ (4 * (1 : ℝ) + 4) * (3 * Real.pi ^ 4 + 1 / 2))) *
        deriv2MinimaxErr (rademacherProductMeasure 4) 4 2 (rademacherWhiteNoise 4) 1 1 ∧
      (16 / (Real.pi ^ (4 * (1 : ℝ) + 4) * (3 * Real.pi ^ 4 + 1 / 2))) *
          deriv2MinimaxErr (rademacherProductMeasure 4) 4 2 (rademacherWhiteNoise 4) 1 1 ≤
        deriv2AveragedMinimaxErr (rademacherProductMeasure 4) 2 4 2 (rademacherWhiteNoise 4) 1 1 ∧
      deriv2AveragedMinimaxErr (rademacherProductMeasure 4) 2 4 2 (rademacherWhiteNoise 4) 1 1 ≤
        (15 * Real.pi ^ (4 * (1 : ℝ) + 8) / 16) *
          deriv2MinimaxErr (rademacherProductMeasure 4) 4 2 (rademacherWhiteNoise 4) 1 1 := by
  have hadm : 2 ∈ deriv2AdmissibleAvgSet 4 2 1 := by
    rw [mem_deriv2AdmissibleAvgSet]
    refine ⟨by omega, ?_, ⟨2, rfl⟩⟩
    refine le_trans ?_ (le_max_left _ _)
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
  have hZ := isStandardWhiteNoise_rademacherWhiteNoise 4
  have heq := deriv2_averaging_minimax_equiv (m := 4) (o := 2) (s := 1) (ρ := 1) (δ := 2)
    (by omega) (by norm_num) zero_lt_one hadm hZ
  have herr_pos : 0 < deriv2MinimaxErr (rademacherProductMeasure 4) 4 2
      (rademacherWhiteNoise 4) 1 1 := by
    rw [deriv2MinimaxErr_def, Finset.lt_inf'_iff]
    intro k hk
    have hk_le : k ≤ 4 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hlow := (deriv2_sup_error_bounds (m := 4) (k := k) (s := 1) (ρ := 1) (δ := 2)
      (by omega) hk_le (by norm_num) zero_le_one (by norm_num) hZ).1
    have hpos : 0 < (16 / Real.pi ^ (4 * ((1 : ℝ) + 1))) *
        ((k : ℝ) ^ 5 / (4 + 1 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) ^ 2 / (k + 1 : ℝ) ^ (4 * (1 : ℝ))) := by
      positivity
    exact hpos.trans_le hlow
  exact ⟨hadm, mul_pos (by positivity) herr_pos, heq.1, heq.2⟩

end AveragingMinimax

end Papers.arxiv_2401_16250

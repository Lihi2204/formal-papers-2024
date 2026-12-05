module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Modern Analysis of
   Sparse Random Projections", arXiv:2407.14518 (v1), https://arxiv.org/abs/2407.14518v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14518.BennettPoisson
public import Papers.arxiv_2407_14518.SingleRowMoments
public import Papers.arxiv_2407_14518.SparseMatrixModel

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Poisson MGF Majorization for Single-Row Sparse Projections

This module formalizes Step 3 (`\eqref{eq:poisson_majorization}` and single-row MGF bound) of
Maciej Skórski's analysis of sparse Johnson–Lindenstrauss transforms (`arXiv:2407.14518v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Poisson MGF majorization**: `mgf_singleRowZ_le_one_add_psi` and
  `mgf_singleRowZ_le_exp_bennettPhi`, bounding `ProbabilityTheory.mgf (singleRowZ x)` by
  `Real.exp (2 * p ^ 2 * ProbabilityTheory.bennettPhi (50 * t) / 50 ^ 2)` for `0 < p ≤ 1 / 30` and
  `0 < t ≤ Real.log (1 / (2 * p)) / 2`.
-/

public section

namespace Papers.arxiv_2407_14518

open MeasureTheory Real Set
open scoped NNReal ENNReal BigOperators

/-! ### Poisson majorization of the single-row MGF -/

section PoissonMGFMajorization

private lemma mgf_singleRowZ_eq_tsum {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp) t =
      ∑' q : ℕ, (t ^ q / (q.factorial : ℝ)) *
        ∫ ω, (singleRowZ x ω) ^ q ∂rowSurrogateMeasure n p hp := by
  rw [ProbabilityTheory.mgf]
  have hexp :
      (fun ω : RowSurrogateOutcome n ↦ Real.exp (t * singleRowZ x ω)) =
        fun ω ↦ ∑' q : ℕ, (t * singleRowZ x ω) ^ q / (q.factorial : ℝ) := by
    ext ω
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp]
  let C : ℝ := ∑ ω : RowSurrogateOutcome n, |t * singleRowZ x ω|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbound :
      ∀ (q : ℕ) (ω : RowSurrogateOutcome n),
        ‖(t * singleRowZ x ω) ^ q / (q.factorial : ℝ)‖ ≤ C ^ q / (q.factorial : ℝ) := by
    intro q ω
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hle : |t * singleRowZ x ω| ≤ C :=
      Finset.single_le_sum (f := fun ω ↦ |t * singleRowZ x ω|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ ω)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle q) (Nat.cast_nonneg _)
  have hsum_C : Summable fun q : ℕ ↦ C ^ q / (q.factorial : ℝ) :=
    Real.summable_pow_div_factorial C
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun _ ↦ .of_finite)
    (hsum_C.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun q ↦ by
      calc
        (∫ ω, ‖(t * singleRowZ x ω) ^ q / (q.factorial : ℝ)‖ ∂rowSurrogateMeasure n p hp)
          ≤ ∫ _ω, C ^ q / (q.factorial : ℝ) ∂rowSurrogateMeasure n p hp :=
            integral_mono .of_finite .of_finite (hbound q)
        _ = C ^ q / (q.factorial : ℝ) := by
            rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul])]
  refine tsum_congr fun q ↦ ?_
  have hterm :
      (fun ω : RowSurrogateOutcome n ↦ (t * singleRowZ x ω) ^ q / (q.factorial : ℝ)) =
        fun ω ↦ (t ^ q / (q.factorial : ℝ)) * (singleRowZ x ω) ^ q := by
    ext ω
    rw [mul_pow, mul_div_right_comm]
  rw [hterm, integral_const_mul]

private lemma tsum_poisson_tail_series {lam : ℝ} (hlam : 0 < lam) (r : ℕ) :
    (∑' j : ℕ, lam ^ (r + j) / ((r + j).factorial : ℝ)) =
      Real.exp lam *
        (ProbabilityTheory.poissonMeasure (⟨lam, hlam.le⟩ : ℝ≥0)).real
          {k : ℕ | (r : ℝ) ≤ (k : ℝ)} := by
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hmeas :
      (ProbabilityTheory.poissonMeasure lamNN).real {k : ℕ | (r : ℝ) ≤ (k : ℝ)} =
        ∑' k : ℕ, if r ≤ k then Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) else 0 := by
    have hset_meas : MeasurableSet {k : ℕ | (r : ℝ) ≤ (k : ℝ)} := MeasurableSet.of_discrete
    have hind :
        (ProbabilityTheory.poissonMeasure lamNN).real {k : ℕ | (r : ℝ) ≤ (k : ℝ)} =
          ∫ k : ℕ, ({k : ℕ | (r : ℝ) ≤ (k : ℝ)} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k
            ∂ProbabilityTheory.poissonMeasure lamNN := by
      rw [integral_indicator_const (1 : ℝ) hset_meas, smul_eq_mul, mul_one]
    rw [hind, ProbabilityTheory.integral_poissonMeasure]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : r ≤ k
    · have hmem : k ∈ {k : ℕ | (r : ℝ) ≤ (k : ℝ)} := by simpa using hk
      rw [Set.indicator_of_mem hmem, smul_eq_mul, mul_one]
      exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h hk)).symm
    · have hmem : k ∉ {k : ℕ | (r : ℝ) ≤ (k : ℝ)} := by simpa using hk
      rw [Set.indicator_of_notMem hmem, smul_eq_mul, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)).symm
  have hshift :
      (∑' k : ℕ, if r ≤ k then Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) else 0) =
        ∑' j : ℕ, Real.exp (-lam) * lam ^ (r + j) / ((r + j).factorial : ℝ) := by
    let g : ℕ → ℝ := fun k ↦ if r ≤ k then Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) else 0
    have hsum_g : Summable g := by
      refine ((Real.summable_pow_div_factorial lam).mul_left (Real.exp (-lam))).of_nonneg_of_le
        (fun k ↦ by dsimp only [g]; split_ifs <;> positivity)
        (fun k ↦ by
          dsimp only [g]
          split_ifs
          · rw [mul_div_assoc]
          · positivity)
    have hsplit := (hsum_g.sum_add_tsum_nat_add r).symm
    have hhead : ∑ k ∈ Finset.range r, g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_range] at hk
      exact ite_eq_right_iff.mpr fun hle ↦ False.elim (by omega)
    rw [hsplit, hhead, zero_add]
    refine tsum_congr fun j ↦ ?_
    have hle : r ≤ j + r := Nat.le_add_left r j
    have hcomm : j + r = r + j := Nat.add_comm j r
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle), hcomm]
  rw [hmeas, hshift]
  simp_rw [mul_div_assoc, tsum_mul_left]
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma tsum_row_geom_bound {term : ℕ → ℕ → ℝ} (hterm_nonneg : ∀ k r : ℕ, 0 ≤ term k r)
    (hr0 : ∀ k : ℕ, term k 0 = 0) (hr1 : ∀ k : ℕ, term k 1 = 0)
    (hcol_sum : ∀ r : ℕ, Summable fun k : ℕ ↦ term k r)
    {base q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hm_le : ∀ m : ℕ, (∑' k : ℕ, term k (m + 3)) ≤ q ^ 3 * q ^ m)
    {a : ℕ → ℝ} (ha_sum : Summable a) (ha_le : ∀ k : ℕ, a k ≤ ∑' r : ℕ, term k r)
    (hr2 : (∑' k : ℕ, term k 2) = base) :
    (∑' k : ℕ, a k) ≤ base + q ^ 3 / (1 - q) := by
  have hsummable_all : Summable fun r : ℕ ↦ ∑' k : ℕ, term k r := by
    rw [← summable_nat_add_iff 3]
    exact ((summable_geometric_of_lt_one hq0 hq1).mul_left _).of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun k ↦ hterm_nonneg k (m + 3)) hm_le
  have hg_prod : Summable fun x : ℕ × ℕ ↦ term x.2 x.1 :=
    (summable_prod_of_nonneg (fun x ↦ hterm_nonneg x.2 x.1)).mpr ⟨hcol_sum, hsummable_all⟩
  have hsummable_prod : Summable fun x : ℕ × ℕ ↦ term x.1 x.2 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_prod
  have hrow_sum : Summable fun k : ℕ ↦ ∑' r : ℕ, term k r :=
    ((summable_prod_of_nonneg (fun x ↦ hterm_nonneg x.1 x.2)).mp hsummable_prod).2
  have htail_le :
      (∑' m : ℕ, ∑' k : ℕ, term k (m + 3)) ≤ ∑' m : ℕ, q ^ 3 * q ^ m :=
    Summable.tsum_le_tsum hm_le ((summable_nat_add_iff 3).mpr hsummable_all)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
  calc
    (∑' k : ℕ, a k) ≤ ∑' k : ℕ, ∑' r : ℕ, term k r :=
      Summable.tsum_le_tsum ha_le ha_sum hrow_sum
    _ = ∑' r : ℕ, ∑' k : ℕ, term k r :=
        Summable.tsum_comm (f := fun r k ↦ term k r) hg_prod
    _ = (∑ i ∈ Finset.range 3, ∑' k : ℕ, term k i) +
          ∑' m : ℕ, ∑' k : ℕ, term k (m + 3) :=
        (hsummable_all.sum_add_tsum_nat_add 3).symm
    _ ≤ base + ∑' m : ℕ, q ^ 3 * q ^ m := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          hr0, hr1, tsum_zero, add_zero, hr2]
        linarith
    _ = base + q ^ 3 / (1 - q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Piecewise Poisson MGF majorant for the single-row surrogate quadratic form:
`mgf (singleRowZ x) (rowSurrogateMeasure n p _) t ≤
  1 + t ^ 2 * p ^ 2 + p ^ 2 * poissonMajorantPsi t p`
for `0 < p ≤ 1 / 30` and `0 < t ≤ Real.log (1 / (2 * p)) / 2`. -/
theorem mgf_singleRowZ_le_one_add_psi {n : ℕ} {p : ℝ≥0} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) ≤ 1 / 30) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ Real.log (1 / (2 * (p : ℝ))) / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∑ i : Fin n, x i ^ 2 = 1) :
    ProbabilityTheory.mgf (singleRowZ x)
      (rowSurrogateMeasure n p (hp.trans (by norm_num))) t ≤
      1 + t ^ 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 2 * poissonMajorantPsi t (p : ℝ) := by
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  let μ := rowSurrogateMeasure n p hp1
  change ProbabilityTheory.mgf (singleRowZ x) μ t ≤ _
  rw [mgf_singleRowZ_eq_tsum]
  have hsummable_mgf :
      Summable fun q : ℕ ↦
        (t ^ q / (q.factorial : ℝ)) * ∫ ω, (singleRowZ x ω) ^ q ∂μ := by
    let C : ℝ := ∑ ω : RowSurrogateOutcome n, |t * singleRowZ x ω|
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine (Real.summable_pow_div_factorial C).of_norm_bounded fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hint_le : |∫ ω, (singleRowZ x ω) ^ q ∂μ| ≤
        ∫ ω, |(singleRowZ x ω) ^ q| ∂μ := abs_integral_le_integral_abs
    have hpt :
        ∀ ω : RowSurrogateOutcome n,
          |t| ^ q * |(singleRowZ x ω) ^ q| ≤ C ^ q := by
      intro ω
      rw [← abs_pow, ← abs_mul, ← mul_pow, abs_pow]
      have h1 : |t * singleRowZ x ω| ≤ C :=
        Finset.single_le_sum (f := fun ω ↦ |t * singleRowZ x ω|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ ω)
      exact pow_le_pow_left₀ (abs_nonneg _) h1 q
    calc
      (|t| ^ q / (q.factorial : ℝ)) * |∫ ω, (singleRowZ x ω) ^ q ∂μ|
        ≤ (|t| ^ q / (q.factorial : ℝ)) * ∫ ω, |(singleRowZ x ω) ^ q| ∂μ :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (∫ ω, |t| ^ q * |(singleRowZ x ω) ^ q| ∂μ) / (q.factorial : ℝ) := by
          rw [integral_const_mul]
          ring
      _ ≤ (∫ _ω, C ^ q ∂μ) / (q.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (integral_mono .of_finite .of_finite hpt) (Nat.cast_nonneg _)
      _ = C ^ q / (q.factorial : ℝ) := by
          rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [← hsummable_mgf.sum_add_tsum_nat_add 3]
  have hsum3 :
      (∑ i ∈ Finset.range 3,
          (t ^ i / (i.factorial : ℝ)) * ∫ ω, (singleRowZ x ω) ^ i ∂μ) ≤
        1 + t ^ 2 * (p : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (t ^ 0 / ((0 : ℕ).factorial : ℝ)) * ∫ _ω, (singleRowZ x _ω) ^ 0 ∂μ = 1 := by
      simp [integral_const, measureReal_def, measure_univ]
    have h1 : (t ^ 1 / ((1 : ℕ).factorial : ℝ)) * ∫ ω, (singleRowZ x ω) ^ 1 ∂μ = 0 := by
      simp [μ, integral_singleRowZ_eq_zero]
    rw [h0, h1, add_zero]
    have h2_coeff : (t ^ 2 / ((2 : ℕ).factorial : ℝ)) = t ^ 2 / 2 := by norm_num [Nat.factorial]
    rw [h2_coeff]
    have hsq := integral_singleRowZ_sq_le p hp1 hx
    have h2 : (t ^ 2 / 2) * ∫ ω, (singleRowZ x ω) ^ 2 ∂μ ≤ (t ^ 2 / 2) * (2 * (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  let term : ℕ → ℕ → ℝ := fun k r ↦
    if r ∈ Finset.Icc 2 (k + 3) then
      (p : ℝ) ^ r * ((2 * t * (r : ℝ)) ^ (k + 3) / ((k + 3).factorial : ℝ))
    else 0
  have hterm_nonneg : ∀ k r : ℕ, 0 ≤ term k r := fun k r ↦ by
    dsimp only [term]
    split_ifs <;> positivity
  have hsupp : ∀ k r : ℕ, r ∉ Finset.Icc 2 (k + 3) → term k r = 0 := fun k r hr ↦ by
    dsimp only [term]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)
  have hrow_r0 : ∀ k : ℕ, term k 0 = 0 := fun k ↦ by simp [term]
  have hrow_r1 : ∀ k : ℕ, term k 1 = 0 := fun k ↦ by simp [term]
  have h2_mem : ∀ k : ℕ, term k 2 =
      (p : ℝ) ^ 2 * ((4 * t) ^ (k + 3) / ((k + 3).factorial : ℝ)) := by
    intro k
    simp only [term, Finset.mem_Icc, le_refl, Nat.le_add_left, and_self, ↓reduceIte]
    congr 2
    push_cast
    ring
  have hrow_r2 :
      (∑' k : ℕ, term k 2) =
        (p : ℝ) ^ 2 * (Real.exp (4 * t) - 8 * t ^ 2 - 4 * t - 1) := by
    simp_rw [h2_mem, tsum_mul_left]
    congr 1
    have hexp_sum : (∑' i : ℕ, (4 * t) ^ i / (i.factorial : ℝ)) = Real.exp (4 * t) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hexp4 := (Real.summable_pow_div_factorial (4 * t)).sum_add_tsum_nat_add 3
    rw [hexp_sum] at hexp4
    norm_num [Finset.sum_range_succ] at hexp4
    linarith
  have hcol_sum : ∀ r : ℕ, Summable fun k : ℕ ↦ term k r := by
    intro r
    rcases r with _ | _ | _ | m
    · simp [hrow_r0]
    · simp [hrow_r1]
    · simp_rw [h2_mem]
      exact ((summable_nat_add_iff 3).mpr (Real.summable_pow_div_factorial (4 * t))).mul_left _
    · rw [← summable_nat_add_iff m]
      have hterm_shift :
          (fun j : ℕ ↦ term (j + m) (m + 1 + 1 + 1)) =
            fun j : ℕ ↦
              (p : ℝ) ^ (m + 3) *
                ((2 * t * ((m + 3 : ℕ) : ℝ)) ^ (j + (m + 3)) /
                  ((j + (m + 3)).factorial : ℝ)) := by
        ext j
        have hmem : m + 1 + 1 + 1 ∈ Finset.Icc 2 ((j + m) + 3) := by
          simp only [Finset.mem_Icc]
          omega
        have hidx : (j + m) + 3 = j + (m + 3) := by omega
        dsimp only [term]
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), hidx]
      rw [hterm_shift]
      exact ((summable_nat_add_iff (m + 3)).mpr
        (Real.summable_pow_div_factorial (2 * t * ((m + 3 : ℕ) : ℝ)))).mul_left _
  have hrow_ge3 :
      ∀ m : ℕ,
        (∑' k : ℕ, term k (m + 3)) =
          (p : ℝ) ^ (m + 3) * Real.exp (2 * t * ((m + 3 : ℕ) : ℝ)) *
            (ProbabilityTheory.poissonMeasure
              (⟨2 * t * ((m + 3 : ℕ) : ℝ), by positivity⟩ : ℝ≥0)).real
              {k : ℕ | ((m + 3 : ℕ) : ℝ) ≤ (k : ℝ)} := by
    intro m
    have hshift :
        (∑' k : ℕ, term k (m + 3)) =
          ∑' j : ℕ,
            (p : ℝ) ^ (m + 3) *
              ((2 * t * ((m + 3 : ℕ) : ℝ)) ^ ((m + 3) + j) /
                (((m + 3) + j).factorial : ℝ)) := by
      have hshift_eq :
          (∑' j : ℕ, term (j + m) (m + 3)) = ∑' k : ℕ, term k (m + 3) := by
        have hsplit := ((hcol_sum (m + 3)).sum_add_tsum_nat_add m).symm
        have hhead : ∑ i ∈ Finset.range m, term i (m + 3) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ hsupp i (m + 3) ?_
          simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
          omega
        linarith
      rw [← hshift_eq]
      refine tsum_congr fun j ↦ ?_
      have hmem : m + 3 ∈ Finset.Icc 2 ((j + m) + 3) := by
        simp only [Finset.mem_Icc]
        omega
      have hidx : (j + m) + 3 = (m + 3) + j := by omega
      dsimp only [term]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), hidx]
    rw [hshift, tsum_mul_left, tsum_poisson_tail_series (by positivity) (m + 3)]
    ring
  have hmaj_k :
      ∀ k : ℕ,
        (t ^ (k + 3) / ((k + 3).factorial : ℝ)) *
            ∫ ω, (singleRowZ x ω) ^ (k + 3) ∂μ ≤
          ∑' r : ℕ, term k r := by
    intro k
    have hpow_le := integral_singleRowZ_pow_le p hp1 (by omega : 2 ≤ k + 3) hx
    rw [tsum_eq_sum (s := Finset.Icc 2 (k + 3)) (hsupp k)]
    have hsum_eq :
        (∑ r ∈ Finset.Icc 2 (k + 3), term k r) =
          ∑ r ∈ Finset.Icc 2 (k + 3),
            (p : ℝ) ^ r * ((2 * t * (r : ℝ)) ^ (k + 3) / ((k + 3).factorial : ℝ)) :=
      Finset.sum_congr rfl fun r hr ↦ by
        dsimp only [term]
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hr)
    rw [hsum_eq]
    calc
      (t ^ (k + 3) / ((k + 3).factorial : ℝ)) * ∫ ω, (singleRowZ x ω) ^ (k + 3) ∂μ
        ≤ (t ^ (k + 3) / ((k + 3).factorial : ℝ)) *
            ((2 : ℝ) ^ (k + 3) *
              ∑ r ∈ Finset.Icc 2 (k + 3), (p : ℝ) ^ r * (r : ℝ) ^ (k + 3)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ∑ r ∈ Finset.Icc 2 (k + 3),
            (p : ℝ) ^ r * ((2 * t * (r : ℝ)) ^ (k + 3) / ((k + 3).factorial : ℝ)) := by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_pow, mul_pow]
          ring
  have htail_bound :
      (∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) *
          ∫ ω, (singleRowZ x ω) ^ (k + 3) ∂μ) ≤
        (p : ℝ) ^ 2 * poissonMajorantPsi t (p : ℝ) := by
    by_cases hlt : t < 1 / 2
    · let q1 : ℝ := 2 * Real.exp 1 * (p : ℝ) * t
      have he1_le : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hq1_lt : q1 < 1 := by
        dsimp only [q1]
        have h1 : 2 * Real.exp 1 * (p : ℝ) ≤ 2 * (272 / 100) * (1 / 30) := by nlinarith
        nlinarith
      have hgeom := tsum_row_geom_bound hterm_nonneg hrow_r0 hrow_r1 hcol_sum
        (by positivity : 0 ≤ q1) hq1_lt (fun m ↦ by
          rw [hrow_ge3 m]
          have hpoiss := poissonMeasure_real_ge_le_of_lt_half ht0 hlt
            (by positivity : (0 : ℝ) < ((m + 3 : ℕ) : ℝ))
          calc
            (p : ℝ) ^ (m + 3) * Real.exp (2 * t * ((m + 3 : ℕ) : ℝ)) *
                (ProbabilityTheory.poissonMeasure
                  (⟨2 * t * ((m + 3 : ℕ) : ℝ), by positivity⟩ : ℝ≥0)).real
                  {k : ℕ | ((m + 3 : ℕ) : ℝ) ≤ (k : ℝ)}
              ≤ (p : ℝ) ^ (m + 3) * Real.exp (2 * t * ((m + 3 : ℕ) : ℝ)) *
                  (Real.exp (-2 * t * ((m + 3 : ℕ) : ℝ)) *
                    (2 * Real.exp 1 * t) ^ ((m + 3 : ℕ) : ℝ)) := by gcongr
            _ = (p : ℝ) ^ (m + 3) * (2 * Real.exp 1 * t) ^ (m + 3) := by
                rw [Real.rpow_natCast]
                calc
                  (p : ℝ) ^ (m + 3) * Real.exp (2 * t * ((m + 3 : ℕ) : ℝ)) *
                      (Real.exp (-2 * t * ((m + 3 : ℕ) : ℝ)) *
                        (2 * Real.exp 1 * t) ^ (m + 3))
                    = (p : ℝ) ^ (m + 3) *
                        (Real.exp (2 * t * ((m + 3 : ℕ) : ℝ)) *
                          Real.exp (-2 * t * ((m + 3 : ℕ) : ℝ))) *
                        (2 * Real.exp 1 * t) ^ (m + 3) := by ring
                  _ = (p : ℝ) ^ (m + 3) * (2 * Real.exp 1 * t) ^ (m + 3) := by
                        rw [← Real.exp_add]
                        have hzero :
                            2 * t * ((m + 3 : ℕ) : ℝ) + -2 * t * ((m + 3 : ℕ) : ℝ) = 0 := by ring
                        rw [hzero, Real.exp_zero, mul_one]
            _ = q1 ^ 3 * q1 ^ m := by
                dsimp only [q1]
                rw [← mul_pow, ← pow_add, Nat.add_comm 3 m]
                ring)
        ((summable_nat_add_iff 3).mpr hsummable_mgf) hmaj_k hrow_r2
      rw [poissonMajorantPsi_of_lt_half hlt]
      refine hgeom.trans_eq ?_
      dsimp only [q1]
      have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [he3]
      ring
    · have hhalf : 1 / 2 ≤ t := not_lt.mp hlt
      let q2 : ℝ := (p : ℝ) * Real.exp (2 * t)
      have hexp2t_le : Real.exp (2 * t) ≤ 1 / (2 * (p : ℝ)) := by
        calc
          Real.exp (2 * t) ≤ Real.exp (Real.log (1 / (2 * (p : ℝ)))) :=
            Real.exp_le_exp.mpr (by linarith)
          _ = 1 / (2 * (p : ℝ)) := Real.exp_log (by positivity)
      have hq2_lt : q2 < 1 := by
        dsimp only [q2]
        have hp_le : (p : ℝ) * Real.exp (2 * t) ≤ 1 / 2 := by
          calc
            (p : ℝ) * Real.exp (2 * t) ≤ (p : ℝ) * (1 / (2 * (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp2t_le hp0.le
            _ = 1 / 2 := by field_simp [hp0.ne']
        linarith
      have hgeom := tsum_row_geom_bound hterm_nonneg hrow_r0 hrow_r1 hcol_sum
        (by positivity : 0 ≤ q2) hq2_lt (fun m ↦ by
          rw [hrow_ge3 m]
          let lamM : ℝ≥0 := ⟨2 * t * ((m + 3 : ℕ) : ℝ), by positivity⟩
          have hprob1 :
              (ProbabilityTheory.poissonMeasure lamM).real
                {k : ℕ | ((m + 3 : ℕ) : ℝ) ≤ (k : ℝ)} ≤ 1 := by
            rw [measureReal_def]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
          calc
            (p : ℝ) ^ (m + 3) * Real.exp (2 * t * ((m + 3 : ℕ) : ℝ)) *
                (ProbabilityTheory.poissonMeasure lamM).real
                  {k : ℕ | ((m + 3 : ℕ) : ℝ) ≤ (k : ℝ)}
              ≤ (p : ℝ) ^ (m + 3) * Real.exp (2 * t * ((m + 3 : ℕ) : ℝ)) * 1 := by gcongr
            _ = q2 ^ 3 * q2 ^ m := by
                dsimp only [q2]
                have hexp_split :
                    Real.exp (2 * t * ((m + 3 : ℕ) : ℝ)) =
                      Real.exp (6 * t) * (Real.exp (2 * t)) ^ m := by
                  rw [← Real.exp_nat_mul, ← Real.exp_add]
                  congr 1
                  push_cast
                  ring
                have hexp6 : Real.exp (6 * t) = (Real.exp (2 * t)) ^ 3 := by
                  rw [← Real.exp_nat_mul]
                  congr 1
                  ring
                rw [mul_one, pow_add, hexp_split, hexp6, mul_pow, mul_pow]
                ring)
        ((summable_nat_add_iff 3).mpr hsummable_mgf) hmaj_k hrow_r2
      rw [poissonMajorantPsi_of_half_le hhalf]
      refine hgeom.trans_eq ?_
      dsimp only [q2]
      have hexp6 : Real.exp (6 * t) = (Real.exp (2 * t)) ^ 3 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp6]
      ring
  linarith

/-- **Sub-Poisson MGF bound for the single-row sparse projection quadratic form** (`K = 50`):
for `0 < (p : ℝ) ≤ 1 / 30`, `0 < t ≤ Real.log (1 / (2 * (p : ℝ))) / 2`, and unit `x`,
`mgf (singleRowZ x) (rowSurrogateMeasure n p _) t ≤
  Real.exp (2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * t) / 50 ^ 2)`. -/
theorem mgf_singleRowZ_le_exp_bennettPhi {n : ℕ} {p : ℝ≥0} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) ≤ 1 / 30) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ Real.log (1 / (2 * (p : ℝ))) / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∑ i : Fin n, x i ^ 2 = 1) :
    ProbabilityTheory.mgf (singleRowZ x)
      (rowSurrogateMeasure n p (hp.trans (by norm_num))) t ≤
      Real.exp (2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * t) / 50 ^ 2) := by
  calc
    ProbabilityTheory.mgf (singleRowZ x)
        (rowSurrogateMeasure n p (hp.trans (by norm_num))) t
      ≤ 1 + t ^ 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 2 * poissonMajorantPsi t (p : ℝ) :=
        mgf_singleRowZ_le_one_add_psi hp0 hp ht0 ht hx
    _ ≤ 1 + 2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * t) / 50 ^ 2 :=
        one_add_sq_mul_add_sq_mul_poissonMajorantPsi_le_exp_bennettPhi hp0 hp ht0 ht
    _ = 2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * t) / 50 ^ 2 + 1 := add_comm _ _
    _ ≤ Real.exp (2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * t) / 50 ^ 2) :=
        Real.add_one_le_exp _

end PoissonMGFMajorization

end Papers.arxiv_2407_14518

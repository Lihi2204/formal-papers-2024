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

public import Papers.arxiv_2401_16250.Deriv2Regularity
public import Papers.arxiv_2401_16250.NoiseModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Spectral Cut-Off Estimators, Variance Sums, and Error Decompositions

Fine-grid and block-averaged coarse-grid spectral cut-off estimators, variance reciprocal sums,
tail approximation bounds, and exact bias-variance-discretization decompositions from Griebel and
Jahn (2025) (`arXiv:2401.16250`).

## Main declarations

- `inv_sq_deriv2DiscreteSigma_bounds`, `sum_inv_sq_deriv2DiscreteSigma_bounds`
- `sum_inner_deriv2DiscreteV_sq_le_pi`, `sum_inner_deriv2DiscreteV_sq_le_jahn`,
  `sum_inner_deriv2DiscreteV_sq_le`, `exists_mem_deriv2SourceSet_approx_error_ge`
- `deriv2ExactData`, `deriv2SpectralCutoff`, `deriv2Estimator`,
  `deriv2Estimator_eq_sum_kernelSliceL2`, `deriv2Estimator_sub_eq`
- `integrable_norm_sq_deriv2Estimator_sub`, `deriv2_exact_error_decomp`,
  `deriv2_explicit_error_bound`
- `fineGridBlockAverage`, `deriv2AveragedEstimator`, `deriv2AveragedEstimator_eq_sum_kernelSliceL2`,
  `deriv2AveragedEstimator_one`

## Source correspondence

- `\label{s2}` (`\eqref{s1:e4}`, `\eqref{disc:est}`): `deriv2Estimator`,
  `deriv2Estimator_eq_sum_kernelSliceL2`
- `\label{s3:s1}` (`\eqref{err:decomp}`, `\eqref{s2:e11}`, `\eqref{s3:e1a}`):
  `deriv2Estimator_sub_eq`, `deriv2_exact_error_decomp`, `deriv2_explicit_error_bound`,
  `fineGridBlockAverage`, `deriv2AveragedEstimator`
- `\label{t2}` (`\eqref{s2:err2}`, `\eqref{s2:err3}`, `\eqref{s3:e01}`):
  `sum_inv_sq_deriv2DiscreteSigma_bounds`, `sum_inner_deriv2DiscreteV_sq_le_jahn`,
  `sum_inner_deriv2DiscreteV_sq_le`, `exists_mem_deriv2SourceSet_approx_error_ge`

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology

/-! ### Variance Reciprocal Sums and Spectral Approximation Bounds -/

section SpectralVarianceAndApproximation

/-- Two-sided bounds on each reciprocal squared discrete singular value `(σ_{jm})⁻¹ ^ 2`. -/
theorem inv_sq_deriv2DiscreteSigma_bounds (m : ℕ) (j : Fin m) :
    16 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ) ≤ (deriv2DiscreteSigma m j)⁻¹ ^ 2 ∧
      (deriv2DiscreteSigma m j)⁻¹ ^ 2 ≤
        3 * Real.pi ^ 4 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ) := by
  set θ : ℝ := ((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hθ0 : 0 ≤ θ := by positivity
  have hθ_pi2 : θ ≤ Real.pi / 2 := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) two_pos]
    have hj : ((j.1 + 1 : ℕ) : ℝ) ≤ m + 1 := by
      exact_mod_cast (Nat.succ_le_of_lt j.isLt).trans (Nat.le_succ m)
    nlinarith [Real.pi_pos]
  have hs_pos : 0 < Real.sin θ := sin_half_angle_pos m j
  have hs_low : ((j.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ) ≤ Real.sin θ := by
    have h := Real.mul_le_sin hθ0 hθ_pi2
    have heq : 2 / Real.pi * θ = ((j.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ) := by
      dsimp only [θ]; field_simp [Real.pi_ne_zero, hm1.ne']
    rwa [heq] at h
  have hs_high : Real.sin θ ≤ θ := Real.sin_le hθ0
  have hrad_pos : 0 < 1 - (2 / 3 : ℝ) * Real.sin θ ^ 2 := by
    nlinarith [Real.sin_le_one θ, sq_nonneg (Real.sin θ)]
  have hrad_le : 1 - (2 / 3 : ℝ) * Real.sin θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin θ)]
  have hrad_ge : (1 / 3 : ℝ) ≤ 1 - (2 / 3 : ℝ) * Real.sin θ ^ 2 := by
    have h1 : Real.sin θ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hs_pos.le (Real.sin_le_one θ) 2
    linarith
  have hinv : (deriv2DiscreteSigma m j)⁻¹ ^ 2 =
      (16 * (m + 1 : ℝ) ^ 3 * Real.sin θ ^ 4) / (1 - (2 / 3 : ℝ) * Real.sin θ ^ 2) := by
    rw [inv_pow, deriv2DiscreteSigma_sq, inv_div]
  rw [hinv]; constructor
  · have hpow4 : (((j.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) ^ 4 ≤ Real.sin θ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hs_low 4
    calc 16 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ)
        = 16 * (m + 1 : ℝ) ^ 3 * (((j.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) ^ 4 := by
            field_simp [hm1.ne']
      _ ≤ 16 * (m + 1 : ℝ) ^ 3 * Real.sin θ ^ 4 :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ ≤ (16 * (m + 1 : ℝ) ^ 3 * Real.sin θ ^ 4) / (1 - (2 / 3 : ℝ) * Real.sin θ ^ 2) :=
            le_div_self (by positivity) hrad_pos hrad_le
  · have hpow4 : Real.sin θ ^ 4 ≤ θ ^ 4 := pow_le_pow_left₀ hs_pos.le hs_high 4
    calc (16 * (m + 1 : ℝ) ^ 3 * Real.sin θ ^ 4) / (1 - (2 / 3 : ℝ) * Real.sin θ ^ 2)
        ≤ (16 * (m + 1 : ℝ) ^ 3 * Real.sin θ ^ 4) / (1 / 3 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hrad_ge
      _ = 48 * (m + 1 : ℝ) ^ 3 * Real.sin θ ^ 4 := by ring
      _ ≤ 48 * (m + 1 : ℝ) ^ 3 * θ ^ 4 := mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ = 3 * Real.pi ^ 4 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ) := by
          dsimp only [θ]; field_simp [hm1.ne']; ring

private lemma sum_range_succ_pow_four_bounds (k : ℕ) :
    (k : ℝ) ^ 5 / 5 ≤ ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ 4 ∧
      ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by
  constructor
  · induction k with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
        have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
        have hid : ((n : ℝ) + 1) ^ 4 - (((n : ℝ) + 1) ^ 5 / 5 - (n : ℝ) ^ 5 / 5) =
            2 * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 4 / 5 := by ring
        linarith
  · calc ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ 4
        ≤ ∑ _i ∈ Finset.range k, (k : ℝ) ^ 4 := Finset.sum_le_sum fun i hi ↦
          pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hi)) 4
      _ = (k : ℝ) ^ 5 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Two-sided bounds on the variance reciprocal sum `∑_{j < k} σ_{jm}⁻²` for `k ≤ m`. -/
theorem sum_inv_sq_deriv2DiscreteSigma_bounds (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    (16 : ℝ) * (k : ℝ) ^ 5 / (5 * (m + 1 : ℝ)) ≤
        ∑ j : Fin m, (if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0) ∧
      ∑ j : Fin m, (if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0) ≤
        3 * Real.pi ^ 4 * (k : ℝ) ^ 5 / (m + 1 : ℝ) := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hsum_range : ∀ g : ℕ → ℝ,
      ∑ j : Fin m, (if j.1 < k then g j.1 else 0) = ∑ i ∈ Finset.range k, g i := fun g ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then g i else 0), ← Finset.sum_filter]
    have hfilt : (Finset.range m).filter (· < k) = Finset.range k := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  have hp := sum_range_succ_pow_four_bounds k
  constructor
  · calc (16 : ℝ) * (k : ℝ) ^ 5 / (5 * (m + 1 : ℝ))
        = (16 / (m + 1 : ℝ)) * ((k : ℝ) ^ 5 / 5) := by field_simp [hm1]
      _ ≤ (16 / (m + 1 : ℝ)) * ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left hp.1 (by positivity)
      _ = ∑ j : Fin m, (if j.1 < k then 16 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ) else 0) := by
          rw [hsum_range (fun i ↦ 16 * ((i + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ)), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ j : Fin m, (if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0) :=
          Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · exact (inv_sq_deriv2DiscreteSigma_bounds m j).1
            · exact le_rfl
  · calc ∑ j : Fin m, (if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0)
        ≤ ∑ j : Fin m, (if j.1 < k then
            3 * Real.pi ^ 4 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · exact (inv_sq_deriv2DiscreteSigma_bounds m j).2
            · exact le_rfl
      _ = (3 * Real.pi ^ 4 / (m + 1 : ℝ)) * ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ 4 := by
          rw [hsum_range (fun i ↦ 3 * Real.pi ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ)),
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (3 * Real.pi ^ 4 / (m + 1 : ℝ)) * (k : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_left hp.2 (by positivity)
      _ = 3 * Real.pi ^ 4 * (k : ℝ) ^ 5 / (m + 1 : ℝ) := by ring

private def aliasSupport (m : ℕ) (j : Fin m) : Set ℕ :=
  {n : ℕ | (n + 1) % (2 * (m + 1)) = j.1 + 1 ∨
    (n + 1) % (2 * (m + 1)) = 2 * (m + 1) - (j.1 + 1)}

private lemma pairwise_disjoint_aliasSupport (m : ℕ) :
    Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (aliasSupport m j₁) (aliasSupport m j₂) := by
  intro j₁ j₂ hne; rw [Set.disjoint_left]; intro n hn₁ hn₂
  have hj₁ : j₁.1 < m := j₁.isLt; have hj₂ : j₂.1 < m := j₂.isLt
  have hval_ne : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
  rcases hn₁ with h1 | h1 <;> rcases hn₂ with h2 | h2 <;> omega

private lemma le_of_mem_aliasSupport {m : ℕ} {j : Fin m} {n : ℕ} (hn : n ∈ aliasSupport m j) :
    j.1 ≤ n := by
  by_contra hlt; push Not at hlt
  have hj : j.1 < m := j.isLt
  have hmod : (n + 1) % (2 * (m + 1)) = n + 1 := Nat.mod_eq_of_lt (by omega)
  rcases hn with h | h <;> omega

/-- Sharp `π ^ (-4 * s)` tail approximation bound on `∑_{k ≤ j} ⟪f, v_{jm}⟫²` for `f ∈ 𝒳_{s,ρ}`. -/
theorem sum_inner_deriv2DiscreteV_sq_le_pi (m k : ℕ) {s ρ : ℝ} (hs : 0 ≤ s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ∑ j : Fin m, (if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0) ≤
      Real.pi ^ (-4 * s) * ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) := by
  classical
  rw [mem_deriv2SourceSet] at hf; rcases hf with ⟨h, hhρ, hcoeff⟩
  set Ck : ℝ := Real.pi ^ (-4 * s) / (k + 1 : ℝ) ^ (4 * s)
  have hCk_nonneg : 0 ≤ Ck := by positivity
  have hj_bound : ∀ j : Fin m, k ≤ j.1 → ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 ≤
      Ck * ∑' n : ℕ, (aliasSupport m j).indicator (fun n ↦ ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2) n := by
    intro j hkj
    let a : ℕ → ℝ := (aliasSupport m j).indicator fun n ↦ ⟪sinBasisL2 n, h⟫_ℝ
    let b : ℕ → ℝ := fun n ↦ deriv2SingularValue n ^ s * ⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ
    have hv_zero : ∀ n, n ∉ aliasSupport m j → ⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ = 0 := by
      intro n hn; rw [inner_sinBasisL2_deriv2DiscreteV_eq]
      simp only [aliasSupport, Set.mem_ofPred_eq, not_or] at hn
      rw [ite_eq_right_iff.2 (fun hc ↦ absurd hc hn.1),
        ite_eq_right_iff.2 (fun hc ↦ absurd hc hn.2)]
    have hparseval := sinBasisL2.hasSum_inner_mul_inner f (deriv2DiscreteV m j)
    have hterm_eq : ∀ n : ℕ,
        ⟪f, sinBasisL2 n⟫_ℝ * ⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ = a n * b n := fun n ↦ by
      rw [real_inner_comm (sinBasisL2 n) f, hcoeff n, deriv2SingularValue_sq_rpow_half]
      by_cases hn : n ∈ aliasSupport m j
      · simp only [a, b, Set.indicator_of_mem hn]; ring
      · simp only [a, b, Set.indicator_of_notMem hn, hv_zero n hn, mul_zero]
    have ha_sq : Summable (fun n ↦ a n ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
        by_cases hn : n ∈ aliasSupport m j <;>
          simp [a, hn, Real.norm_eq_abs, sq_abs, sq_nonneg]) (sinBasisL2.summable_norm_sq_inner h)
    have hb_le : ∀ n : ℕ, b n ^ 2 ≤ Ck * ‖⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ‖ ^ 2 := fun n ↦ by
      by_cases hn : n ∈ aliasSupport m j
      · have hkn : k ≤ n := hkj.trans (le_of_mem_aliasSupport hn)
        have hσ_le : deriv2SingularValue n ^ s ≤ ((k + 1 : ℝ) * Real.pi) ^ (-2 * s) := by
          have h1 := Real.rpow_le_rpow (deriv2SingularValue_pos n).le
            (deriv2SingularValue_antitone hkn) hs
          rw [deriv2SingularValue_rpow_eq k, Nat.cast_add, Nat.cast_one] at h1
          exact h1
        have hsq_le : (deriv2SingularValue n ^ s) ^ 2 ≤ Ck := by
          have hc_eq : (((k + 1 : ℝ) * Real.pi) ^ (-2 * s)) ^ 2 = Ck := by
            dsimp only [Ck]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
              show (-2 * s) * (2 : ℕ) = -4 * s by norm_num; ring,
              Real.mul_rpow (by positivity) Real.pi_pos.le,
              show -4 * s = -(4 * s) by ring,
              Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ)),
              ← div_eq_inv_mul, show -(4 * s) = -4 * s by ring]
          rw [← hc_eq]
          exact pow_le_pow_left₀ (Real.rpow_nonneg (deriv2SingularValue_pos n).le s) hσ_le 2
        dsimp only [b]; rw [mul_pow, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      · simp only [b, hv_zero n hn, mul_zero, zero_pow two_ne_zero, norm_zero, le_rfl]
    have hb_sq : Summable (fun n ↦ b n ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hb_le
        ((sinBasisL2.summable_norm_sq_inner (deriv2DiscreteV m j)).mul_left Ck)
    have hab_summ : Summable (fun n ↦ a n * b n) := by
      simpa only [hterm_eq] using hparseval.summable
    have hinner_eq : ⟪f, deriv2DiscreteV m j⟫_ℝ = ∑' n, a n * b n := by
      simpa only [hterm_eq] using hparseval.tsum_eq.symm
    have ha_ind : (fun n ↦ a n ^ 2) =
        fun n ↦ (aliasSupport m j).indicator (fun n ↦ ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2) n := by
      ext n; by_cases hn : n ∈ aliasSupport m j <;> simp [a, hn, Real.norm_eq_abs, sq_abs]
    have hb_tsum : ∑' n, b n ^ 2 ≤ Ck := by
      calc ∑' n, b n ^ 2
          ≤ ∑' n, Ck * ‖⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ‖ ^ 2 :=
            Summable.tsum_le_tsum hb_le hb_sq
              ((sinBasisL2.summable_norm_sq_inner (deriv2DiscreteV m j)).mul_left Ck)
        _ = Ck * ‖deriv2DiscreteV m j‖ ^ 2 := by
            rw [tsum_mul_left, sinBasisL2.tsum_norm_sq_inner]
        _ = Ck := by rw [(orthonormal_deriv2DiscreteV m).norm_eq_one j, one_pow, mul_one]
    rw [hinner_eq]
    calc (∑' n, a n * b n) ^ 2 ≤ (∑' n, a n ^ 2) * (∑' n, b n ^ 2) :=
          sq_tsum_mul_le_tsum_sq_mul_tsum_sq ha_sq hb_sq hab_summ
      _ ≤ (∑' n, a n ^ 2) * Ck :=
          mul_le_mul_of_nonneg_left hb_tsum (tsum_nonneg fun _ ↦ sq_nonneg _)
      _ = Ck * ∑' n, (aliasSupport m j).indicator (fun n ↦ ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2) n := by
          rw [mul_comm, ha_ind]
  have hind_summ : ∀ j : Fin m, Summable (fun n : ℕ ↦
      if k ≤ j.1 then (aliasSupport m j).indicator (fun n ↦ ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2) n
      else 0) := fun j ↦
    Summable.of_nonneg_of_le
      (fun n ↦ by
        split_ifs <;> [exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) n; exact le_rfl])
      (fun n ↦ by
        split_ifs
        · by_cases hn : n ∈ aliasSupport m j <;> simp [hn, sq_nonneg]
        · exact sq_nonneg _)
      (sinBasisL2.summable_norm_sq_inner h)
  have hpoint_disj : ∀ n : ℕ,
      (∑ j : Fin m, if k ≤ j.1 then
          (aliasSupport m j).indicator (fun n ↦ ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2) n else 0) ≤
        ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2 := fun n ↦ by
    by_cases hex : ∃ j₀ : Fin m, n ∈ aliasSupport m j₀
    · rcases hex with ⟨j₀, hj₀⟩
      rw [Finset.sum_eq_single j₀]
      · split_ifs <;> [simp [hj₀]; exact sq_nonneg _]
      · intro j _ hne
        have hnot : n ∉ aliasSupport m j :=
          Set.disjoint_left.1 (pairwise_disjoint_aliasSupport m hne.symm) hj₀
        simp [hnot]
      · exact fun hc ↦ absurd (Finset.mem_univ j₀) hc
    · push Not at hex; rw [Finset.sum_eq_zero fun j _ ↦ by simp [hex j]]; exact sq_nonneg _
  calc ∑ j : Fin m, (if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0)
      ≤ ∑ j : Fin m, (if k ≤ j.1 then
          Ck * ∑' n, (aliasSupport m j).indicator (fun n ↦ ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2) n else 0) :=
        Finset.sum_le_sum fun j _ ↦ by split_ifs with hkj <;> [exact hj_bound j hkj; exact le_rfl]
    _ = Ck * ∑ j : Fin m, ∑' n : ℕ,
          (if k ≤ j.1 then
            (aliasSupport m j).indicator (fun n ↦ ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2) n else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
    _ = Ck * ∑' n : ℕ, ∑ j : Fin m,
          (if k ≤ j.1 then
            (aliasSupport m j).indicator (fun n ↦ ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2) n else 0) := by
        rw [← Summable.tsum_finsetSum fun j _ ↦ hind_summ j]
    _ ≤ Ck * ∑' n : ℕ, ‖⟪sinBasisL2 n, h⟫_ℝ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum hpoint_disj (summable_sum fun j _ ↦ hind_summ j)
            (sinBasisL2.summable_norm_sq_inner h)) hCk_nonneg
    _ = Ck * ‖h‖ ^ 2 := by rw [sinBasisL2.tsum_norm_sq_inner]
    _ ≤ Ck * ρ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg h) hhρ 2) hCk_nonneg
    _ = Real.pi ^ (-4 * s) * ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) := by dsimp only [Ck]; ring

private lemma rpow_consts_chain {s : ℝ} (hs : 0 ≤ s) :
    Real.pi ^ (-4 * s) ≤ 3 ^ (s + 1) / 2 ^ (4 * s - 1) ∧
      3 ^ (s + 1) / 2 ^ (4 * s - 1) ≤ 3 * Real.pi ^ 4 := by
  have hrewrite : (3 : ℝ) ^ (s + 1) / (2 : ℝ) ^ (4 * s - 1) = 6 * (3 / 16 : ℝ) ^ s := by
    have h3 : (3 : ℝ) ^ (s + 1) = 3 * (3 : ℝ) ^ s := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    have h2 : (2 : ℝ) ^ (4 * s - 1) = (16 : ℝ) ^ s / 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_mul (by norm_num),
        show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]
    rw [h3, h2, show 3 * (3 : ℝ) ^ s / ((16 : ℝ) ^ s / 2) = 6 * ((3 : ℝ) ^ s / (16 : ℝ) ^ s) by
      ring, ← Real.div_rpow (by norm_num) (by norm_num)]
  have h81 : (81 : ℝ) ≤ Real.pi ^ 4 := by
    calc (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
      _ ≤ Real.pi ^ 4 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 4
  have hpi_rpow : Real.pi ^ (-4 * s) = ((Real.pi ^ 4)⁻¹) ^ s := by
    rw [show -4 * s = (-4 : ℝ) * s by ring, Real.rpow_mul Real.pi_pos.le,
      Real.rpow_neg Real.pi_pos.le, show Real.pi ^ (4 : ℝ) = Real.pi ^ 4 by norm_num]
  rw [hrewrite]; constructor
  · rw [hpi_rpow]
    have hbase : (Real.pi ^ 4)⁻¹ ≤ (3 / 16 : ℝ) := by
      rw [show (3 / 16 : ℝ) = (16 / 3 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    calc ((Real.pi ^ 4)⁻¹) ^ s ≤ (3 / 16 : ℝ) ^ s :=
          Real.rpow_le_rpow (by positivity) hbase hs
      _ ≤ 6 * (3 / 16 : ℝ) ^ s := by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16) s]
  · have hle1 : (3 / 16 : ℝ) ^ s ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hs
    linarith

/-- Approximation error bound with constant `3 ^ (s + 1) / 2 ^ (4 * s - 1)` on `𝒳_{s,ρ}`. -/
theorem sum_inner_deriv2DiscreteV_sq_le_jahn (m k : ℕ) {s ρ : ℝ} (hs : 0 ≤ s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ∑ j : Fin m, (if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0) ≤
      (3 ^ (s + 1) / 2 ^ (4 * s - 1)) * ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) :=
  (sum_inner_deriv2DiscreteV_sq_le_pi m k hs hf).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (rpow_consts_chain hs).1 (sq_nonneg ρ)) (by positivity))

/-- Approximation error bound with uniform constant `3 * π ^ 4` on `𝒳_{s,ρ}`. -/
theorem sum_inner_deriv2DiscreteV_sq_le (m k : ℕ) {s ρ : ℝ} (hs : 0 ≤ s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ∑ j : Fin m, (if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0) ≤
      3 * Real.pi ^ 4 * ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) :=
  (sum_inner_deriv2DiscreteV_sq_le_jahn m k hs hf).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (rpow_consts_chain hs).2 (sq_nonneg ρ)) (by positivity))

/-- Lower bound witness `f̃ = σ_k^s ρ v_k ∈ 𝒳_{s,ρ}` for the tail approximation error (`k < m`). -/
theorem exists_mem_deriv2SourceSet_approx_error_ge (m : ℕ) {k : ℕ} (hk : k < m) (s : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ f ∈ deriv2SourceSet s ρ,
      16 * ρ ^ 2 / (Real.pi ^ (4 * (s + 1)) * (k + 1 : ℝ) ^ (4 * s)) ≤
        ∑ j : Fin m, (if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0) := by
  let h : Lp ℝ 2 unitIccMeasure := ρ • sinBasisL2 k
  let f : Lp ℝ 2 unitIccMeasure := (deriv2SingularValue k ^ s * ρ) • sinBasisL2 k
  have hf_mem : f ∈ deriv2SourceSet s ρ := by
    rw [mem_deriv2SourceSet]; refine ⟨h, ?_, fun j ↦ ?_⟩
    · rw [norm_smul, sinBasisL2.orthonormal.norm_eq_one k, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hρ]
    · simp only [f, h, inner_smul_right, deriv2SingularValue_sq_rpow_half,
        orthonormal_iff_ite.1 sinBasisL2.orthonormal j k]
      by_cases hjk : j = k <;> simp [hjk]
  refine ⟨f, hf_mem, ?_⟩
  let j₀ : Fin m := ⟨k, hk⟩
  have hsingle : ⟪f, deriv2DiscreteV m j₀⟫_ℝ ^ 2 ≤
      ∑ j : Fin m, (if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0) := by
    have hle := Finset.single_le_sum
      (f := fun j : Fin m ↦ if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0)
      (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀)
    simpa [j₀] using hle
  refine le_trans ?_ hsingle
  have hinner : ⟪f, deriv2DiscreteV m j₀⟫_ℝ =
      (deriv2SingularValue k ^ s * ρ) *
        (Real.sqrt (m + 1 : ℝ) * deriv2SingularValue k / deriv2DiscreteSigma m j₀) := by
    simp only [f, inner_smul_left, conj_trivial]
    have hv := inner_sinBasisL2_deriv2DiscreteV_self m j₀
    simpa [j₀] using congrArg ((deriv2SingularValue k ^ s * ρ) * ·) hv
  rw [hinner, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
  have hsig_low : 16 * ((k + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ) ≤ (deriv2DiscreteSigma m j₀)⁻¹ ^ 2 := by
    simpa [j₀] using (inv_sq_deriv2DiscreteSigma_bounds m j₀).1
  have hratio : 16 / Real.pi ^ 4 ≤
      (m + 1 : ℝ) * deriv2SingularValue k ^ 2 / deriv2DiscreteSigma m j₀ ^ 2 := by
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    calc 16 / Real.pi ^ 4
        = ((m + 1 : ℝ) * (((k + 1 : ℕ) * Real.pi) ^ 2)⁻¹ ^ 2) *
            (16 * ((k + 1 : ℕ) : ℝ) ^ 4 / (m + 1 : ℝ)) := by
          field_simp [Real.pi_ne_zero, hk_pos.ne']
      _ ≤ ((m + 1 : ℝ) * deriv2SingularValue k ^ 2) * (deriv2DiscreteSigma m j₀)⁻¹ ^ 2 := by
          rw [← deriv2SingularValue_def]
          exact mul_le_mul_of_nonneg_left hsig_low (by positivity)
      _ = (m + 1 : ℝ) * deriv2SingularValue k ^ 2 / deriv2DiscreteSigma m j₀ ^ 2 := by
          rw [inv_pow, div_eq_mul_inv]
  have hrpow_sq : (deriv2SingularValue k ^ s) ^ 2 =
      1 / (Real.pi ^ (4 * s) * (k + 1 : ℝ) ^ (4 * s)) := by
    rw [deriv2SingularValue_rpow_eq, Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity), show (-2 * s) * (2 : ℕ) = -(4 * s) by norm_num; ring,
      Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) Real.pi_pos.le,
      one_div, mul_comm]
  have hpi_exp : Real.pi ^ (4 * (s + 1)) = Real.pi ^ (4 * s) * Real.pi ^ 4 := by
    rw [show 4 * (s + 1) = 4 * s + 4 by ring, Real.rpow_add Real.pi_pos,
      show Real.pi ^ (4 : ℝ) = Real.pi ^ 4 by norm_num]
  calc 16 * ρ ^ 2 / (Real.pi ^ (4 * (s + 1)) * (k + 1 : ℝ) ^ (4 * s))
      = ((deriv2SingularValue k ^ s) ^ 2 * ρ ^ 2) * (16 / Real.pi ^ 4) := by
          rw [hrpow_sq, hpi_exp]; ring
    _ ≤ ((deriv2SingularValue k ^ s) ^ 2 * ρ ^ 2) *
          ((m + 1 : ℝ) * deriv2SingularValue k ^ 2 / deriv2DiscreteSigma m j₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)

end SpectralVarianceAndApproximation

/-! ### Spectral Cut-Off Estimators and Error Decompositions -/

section EstimatorsAndDecomposition

/-- Exact point evaluations `g(ξ_{lm}) = (Kf)(ξ_{lm})` on `uniformGrid m`. -/
def deriv2ExactData (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) : ℝ :=
  deriv2Integral f (uniformGrid m l)
theorem deriv2ExactData_def (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    deriv2ExactData m f l = deriv2Integral f (uniformGrid m l) := by rfl
@[simp] theorem deriv2ExactData_apply (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    deriv2ExactData m f l = deriv2Integral f (uniformGrid m l) := by rfl
@[simp] theorem toLp_deriv2ExactData (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    WithLp.toLp 2 (deriv2ExactData m f) = deriv2SemiDiscreteOp m f := by ext l; simp

/-- Deterministic spectral cut-off reconstruction `∑_{j < k} (⟪g, w_{jm}⟫ / σ_{jm}) v_{jm}`. -/
def deriv2SpectralCutoff (k m : ℕ) (g : EuclideanSpace ℝ (Fin m)) : Lp ℝ 2 unitIccMeasure :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
    (⟪g, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j) • deriv2DiscreteV m j
theorem deriv2SpectralCutoff_def (k m : ℕ) (g : EuclideanSpace ℝ (Fin m)) :
    deriv2SpectralCutoff k m g =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
        (⟪g, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j) • deriv2DiscreteV m j := by rfl
@[simp] theorem deriv2SpectralCutoff_zero (m : ℕ) (g : EuclideanSpace ℝ (Fin m)) :
    deriv2SpectralCutoff 0 m g = 0 := by rw [deriv2SpectralCutoff_def]; simp

/-- Kernel-slice basis representation of `deriv2SpectralCutoff k m g`. -/
theorem deriv2SpectralCutoff_eq_sum_kernelSliceL2 (k m : ℕ) (g : EuclideanSpace ℝ (Fin m)) :
    deriv2SpectralCutoff k m g = ∑ l : Fin m,
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
        (⟪g, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j ^ 2) * discreteSinVec m j l) •
        kernelSliceL2 deriv2Kernel (uniformGrid m l)
          (continuous_deriv2Kernel_left _).continuousOn := by
  have h := semiDiscrete_estimator_eq_sum_kernelSliceL2 deriv2Kernel (uniformGrid m) 1
    (fun l ↦ (continuous_deriv2Kernel_left (uniformGrid m l)).continuousOn)
    (discreteSinVec m) (fun j ↦ deriv2DiscreteSigma m j ^ 2)
    (fun j ↦ sq_pos_of_pos (deriv2DiscreteSigma_pos m j))
    (Finset.univ.filter (fun j : Fin m ↦ j.1 < k)) g
  dsimp only at h
  simp only [Real.sqrt_sq (deriv2DiscreteSigma_pos m _).le, one_smul] at h
  simp_rw [← deriv2SemiDiscreteOp_def, ← deriv2DiscreteV_def] at h
  rw [deriv2SpectralCutoff_def]; exact h

/-- Spectral cut-off estimator `f^δ_{k,m}` on the fine grid of size `m`. -/
def deriv2Estimator {Ω : Type*} (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) : Lp ℝ 2 unitIccMeasure :=
  deriv2SpectralCutoff k m (noisyData (deriv2ExactData m f) δ Z ω)
theorem deriv2Estimator_def {Ω : Type*} (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) :
    deriv2Estimator k m f δ Z ω =
      deriv2SpectralCutoff k m (noisyData (deriv2ExactData m f) δ Z ω) := by rfl

/-- Kernel-slice basis representation of `deriv2Estimator k m f δ Z ω`. -/
theorem deriv2Estimator_eq_sum_kernelSliceL2 {Ω : Type*} (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure)
    (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    deriv2Estimator k m f δ Z ω = ∑ l : Fin m,
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
        (⟪noisyData (deriv2ExactData m f) δ Z ω, discreteSinVec m j⟫_ℝ /
          deriv2DiscreteSigma m j ^ 2) * discreteSinVec m j l) •
        kernelSliceL2 deriv2Kernel (uniformGrid m l)
          (continuous_deriv2Kernel_left _).continuousOn := by
  rw [deriv2Estimator_def, deriv2SpectralCutoff_eq_sum_kernelSliceL2]

/-- Three-term error decomposition for `deriv2SpectralCutoff k m g - f`. -/
theorem deriv2SpectralCutoff_sub_eq (k m : ℕ) (g : EuclideanSpace ℝ (Fin m))
    (f : Lp ℝ 2 unitIccMeasure) :
    deriv2SpectralCutoff k m g - f =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
          (⟪g - deriv2SemiDiscreteOp m f, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j) •
            deriv2DiscreteV m j) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
          ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j) +
        (deriv2Proj m f - f) := by
  have hk_coeff : ∀ j : Fin m,
      ⟪deriv2SemiDiscreteOp m f, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j =
        ⟪f, deriv2DiscreteV m j⟫_ℝ := fun j ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, deriv2SemiDiscreteOp_adjoint_u,
      inner_smul_right, mul_div_cancel_left₀ _ (deriv2DiscreteSigma_pos m j).ne']
  have hproj_split : deriv2Proj m f =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
          ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
          ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j) := by
    rw [deriv2Proj_apply_comm]
    have h := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j : Fin m ↦ j.1 < k)
      (f := fun j ↦ ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j)).symm
    simpa only [not_lt] using h
  have hdiff_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
        (⟪g - deriv2SemiDiscreteOp m f, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j) •
          deriv2DiscreteV m j) =
      deriv2SpectralCutoff k m g -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
          ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j := by
    rw [deriv2SpectralCutoff_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sub_left, sub_div, hk_coeff j, sub_smul]
  rw [hdiff_sum, hproj_split]; abel

/-- Exact samplewise three-term error decomposition for `deriv2Estimator k m f δ Z ω - f`. -/
theorem deriv2Estimator_sub_eq {Ω : Type*} (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) :
    deriv2Estimator k m f δ Z ω - f =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
          (⟪noisyData 0 δ Z ω, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j) •
            deriv2DiscreteV m j) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
          ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j) +
        (deriv2Proj m f - f) := by
  rw [deriv2Estimator_def, deriv2SpectralCutoff_sub_eq]
  have hsub : noisyData (deriv2ExactData m f) δ Z ω - deriv2SemiDiscreteOp m f =
      noisyData 0 δ Z ω := by rw [← toLp_deriv2ExactData, noisyData_sub_toLp]
  rw [hsub]

private lemma orthonormal_norm_sum_smul_sq {ι : Type*}
    {v : ι → Lp ℝ 2 unitIccMeasure} (hv : Orthonormal ℝ v) (s : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have horth : ⟪c a • v a, ∑ i ∈ s, c i • v i⟫_ℝ = 0 := by
        rw [inner_sum]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [inner_smul_left, inner_smul_right, hv.inner_eq_zero (ne_of_mem_of_not_mem hi ha).symm]
        simp
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, horth, mul_zero, add_zero,
        ih, norm_smul, hv.norm_eq_one a, mul_one, Real.norm_eq_abs, sq_abs]

/-- Orthogonal three-part squared-norm identity for low-frequency data error, high-frequency
truncation residual, and ansatz projection residual. -/
theorem norm_sq_three_part_decomp (k m : ℕ) (b : EuclideanSpace ℝ (Fin m))
    (f : Lp ℝ 2 unitIccMeasure) :
    ‖(∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
          ⟪b, discreteSinVec m j⟫_ℝ • ((deriv2DiscreteSigma m j)⁻¹ • deriv2DiscreteV m j)) +
        (-(∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
            ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j) +
          (deriv2Proj m f - f))‖ ^ 2 =
      (∑ j : Fin m, if j.1 < k then ⟪b, discreteSinVec m j⟫_ℝ ^ 2 / deriv2DiscreteSigma m j ^ 2
        else 0) +
      (∑ j : Fin m, if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0) +
      ‖f - deriv2Proj m f‖ ^ 2 := by
  set s₁ := Finset.univ.filter (fun j : Fin m ↦ j.1 < k)
  set s₂ := Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1)
  set A := ∑ j ∈ s₁, ⟪b, discreteSinVec m j⟫_ℝ • ((deriv2DiscreteSigma m j)⁻¹ • deriv2DiscreteV m j)
  set B := -(∑ j ∈ s₂, ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j)
  set C := deriv2Proj m f - f
  have hv := orthonormal_deriv2DiscreteV m
  have horth_C : ∀ j : Fin m, ⟪deriv2DiscreteV m j, C⟫_ℝ = 0 := fun j ↦ by
    rw [show C = -(f - deriv2Proj m f) by dsimp [C]; abel, inner_neg_right, real_inner_comm,
      inner_sub_deriv2Proj_deriv2DiscreteV, neg_zero]
  have horth_AB : ⟪A, B⟫_ℝ = 0 := by
    dsimp only [A, B]; rw [inner_neg_right, sum_inner]
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_sum]; exact Finset.sum_eq_zero fun j hj ↦ by
        have hne : i ≠ j := fun h ↦ by
          subst h; simp only [s₁, s₂, Finset.mem_filter] at hi hj; omega
        simp [inner_smul_left, inner_smul_right, hv.inner_eq_zero hne], neg_zero]
  have horth_AC : ⟪A, C⟫_ℝ = 0 := by
    dsimp only [A]; rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [inner_smul_left, horth_C i]
  have horth_BC : ⟪B, C⟫_ℝ = 0 := by
    dsimp only [B]; rw [inner_neg_left, sum_inner,
      Finset.sum_eq_zero fun j _ ↦ by simp [inner_smul_left, horth_C j], neg_zero]
  have hA_sq : ‖A‖ ^ 2 = ∑ j : Fin m,
      if j.1 < k then ⟪b, discreteSinVec m j⟫_ℝ ^ 2 / deriv2DiscreteSigma m j ^ 2 else 0 := by
    have hc : ∀ j : Fin m, ⟪b, discreteSinVec m j⟫_ℝ •
        ((deriv2DiscreteSigma m j)⁻¹ • deriv2DiscreteV m j) =
        (⟪b, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j) • deriv2DiscreteV m j :=
      fun j ↦ by rw [smul_smul, div_eq_mul_inv]
    dsimp only [A]; simp_rw [hc]
    rw [orthonormal_norm_sum_smul_sq hv, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [div_pow]
  have hB_sq : ‖B‖ ^ 2 = ∑ j : Fin m, if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0 := by
    dsimp only [B]; rw [norm_neg, orthonormal_norm_sum_smul_sq hv, Finset.sum_filter]
  rw [norm_add_sq_real, inner_add_right, horth_AB, horth_AC, add_zero, mul_zero, add_zero,
    norm_add_sq_real, horth_BC, mul_zero, add_zero, hA_sq, hB_sq, norm_sub_rev, add_assoc]

/-- Integrability of `ω ↦ ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2`. -/
theorem integrable_norm_sq_deriv2Estimator_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    Integrable (fun ω ↦ ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2) μ := by
  have hrew : (fun ω ↦ ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2) = fun ω ↦
      ‖(∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
          ⟪noisyData 0 δ Z ω, discreteSinVec m j⟫_ℝ •
            ((deriv2DiscreteSigma m j)⁻¹ • deriv2DiscreteV m j)) +
        (-(∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
            ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j) +
          (deriv2Proj m f - f))‖ ^ 2 := by
    ext ω; rw [deriv2Estimator_sub_eq]; congr 2
    have hs : ∀ j : Fin m,
        (⟪noisyData 0 δ Z ω, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j) •
          deriv2DiscreteV m j =
        ⟪noisyData 0 δ Z ω, discreteSinVec m j⟫_ℝ •
          ((deriv2DiscreteSigma m j)⁻¹ • deriv2DiscreteV m j) :=
      fun j ↦ by rw [smul_smul, div_eq_mul_inv]
    simp_rw [hs]; abel
  rw [hrew]
  exact integrable_norm_sq_random_sum_finset_add_det hZ δ _ (discreteSinVec m) _ _

/-- Exact expected squared `L²`-error decomposition into variance, approximation, and
discretization terms. -/
theorem deriv2_exact_error_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    ∫ ω, ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2 ∂μ =
      δ ^ 2 * (∑ j : Fin m, if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0) +
        (∑ j : Fin m, if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0) +
        ‖f - deriv2Proj m f‖ ^ 2 := by
  set s₁ := Finset.univ.filter (fun j : Fin m ↦ j.1 < k)
  set r := -(∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
      ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j) + (deriv2Proj m f - f)
  have hrew : (fun ω ↦ ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2) = fun ω ↦
      ‖(∑ j ∈ s₁, ⟪noisyData 0 δ Z ω, discreteSinVec m j⟫_ℝ •
          ((deriv2DiscreteSigma m j)⁻¹ • deriv2DiscreteV m j)) + r‖ ^ 2 := by
    ext ω; rw [deriv2Estimator_sub_eq]; congr 2
    have hs : ∀ j : Fin m,
        (⟪noisyData 0 δ Z ω, discreteSinVec m j⟫_ℝ / deriv2DiscreteSigma m j) •
          deriv2DiscreteV m j =
        ⟪noisyData 0 δ Z ω, discreteSinVec m j⟫_ℝ •
          ((deriv2DiscreteSigma m j)⁻¹ • deriv2DiscreteV m j) :=
      fun j ↦ by rw [smul_smul, div_eq_mul_inv]
    simp_rw [hs]; dsimp only [s₁, r]; abel
  rw [hrew, integral_norm_sq_random_sum_finset_add_det_of_orthonormal hZ δ s₁
    (orthonormal_discreteSinVec m)]
  have hv_norm : ∑ j ∈ s₁, ‖(deriv2DiscreteSigma m j)⁻¹ • deriv2DiscreteV m j‖ ^ 2 =
      ∑ j : Fin m, if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [norm_smul, (orthonormal_deriv2DiscreteV m).norm_eq_one j, mul_one,
        Real.norm_eq_abs, sq_abs]
    · rfl
  have hr_norm : ‖r‖ ^ 2 =
      (∑ j : Fin m, if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0) +
        ‖f - deriv2Proj m f‖ ^ 2 := by
    have h0 := norm_sq_three_part_decomp k m 0 f
    simp only [inner_zero_left, zero_smul, Finset.sum_const_zero, zero_add, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, ite_self] at h0
    exact h0
  rw [hv_norm, hr_norm, add_assoc]

/-- Explicit upper bound on `𝔼‖f^δ_{k,m} - f‖²` for `f ∈ 𝒳_{s,ρ}` with `3 / 4 < s` and
`1 ≤ k ≤ m`. -/
theorem deriv2_explicit_error_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k m : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {s ρ : ℝ} (hs : 3 / 4 < s) {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ)
    (δ : ℝ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    ∫ ω, ‖deriv2Estimator k m f δ Z ω - f‖ ^ 2 ∂μ ≤
      3 * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m : ℝ) * δ ^ 2 + (k : ℝ) ^ (-4 * s) * ρ ^ 2 +
        (∫ x in (0 : ℝ)..1, (deriv2SeriesDerivFun f x) ^ 2) / (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  rw [deriv2_exact_error_decomp k m f δ hZ]
  have h1 : δ ^ 2 * (∑ j : Fin m, if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0) ≤
      3 * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m : ℝ) * δ ^ 2) := by
    calc δ ^ 2 * (∑ j : Fin m, if j.1 < k then (deriv2DiscreteSigma m j)⁻¹ ^ 2 else 0)
        ≤ δ ^ 2 * (3 * Real.pi ^ 4 * (k : ℝ) ^ 5 / (m + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_deriv2DiscreteSigma_bounds m hkm).2 (sq_nonneg δ)
      _ ≤ δ ^ 2 * (3 * Real.pi ^ 4 * (k : ℝ) ^ 5 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) hm_pos (by linarith)) (sq_nonneg δ)
      _ = 3 * Real.pi ^ 4 * ((k : ℝ) ^ 5 / (m : ℝ) * δ ^ 2) := by ring
  have h2 : (∑ j : Fin m, if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0) ≤
      3 * Real.pi ^ 4 * ((k : ℝ) ^ (-4 * s) * ρ ^ 2) := by
    have hk_rpow : 1 / (k + 1 : ℝ) ^ (4 * s) ≤ (k : ℝ) ^ (-4 * s) := by
      rw [one_div, ← Real.rpow_neg (by positivity), show -(4 * s) = -4 * s by ring]
      exact Real.rpow_le_rpow_of_nonpos hk_pos (by linarith) (by linarith)
    calc (∑ j : Fin m, if k ≤ j.1 then ⟪f, deriv2DiscreteV m j⟫_ℝ ^ 2 else 0)
        ≤ 3 * Real.pi ^ 4 * ρ ^ 2 / (k + 1 : ℝ) ^ (4 * s) :=
          sum_inner_deriv2DiscreteV_sq_le m k (by linarith) hf
      _ = (3 * Real.pi ^ 4 * ρ ^ 2) * (1 / (k + 1 : ℝ) ^ (4 * s)) := by ring
      _ ≤ (3 * Real.pi ^ 4 * ρ ^ 2) * (k : ℝ) ^ (-4 * s) :=
          mul_le_mul_of_nonneg_left hk_rpow (by positivity)
      _ = 3 * Real.pi ^ 4 * ((k : ℝ) ^ (-4 * s) * ρ ^ 2) := by ring
  have h3 : ‖f - deriv2Proj m f‖ ^ 2 ≤
      3 * Real.pi ^ 4 * ((∫ x in (0 : ℝ)..1, (deriv2SeriesDerivFun f x) ^ 2) / (m : ℝ) ^ 2) := by
    have hF'_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (deriv2SeriesDerivFun f x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hm_sq : (m : ℝ) ^ 2 ≤ 2 * (m + 1 : ℝ) ^ 2 := by nlinarith
    have hpi1 : (1 : ℝ) ≤ 3 * Real.pi ^ 4 := by
      have hp : (3 : ℝ) ^ 4 ≤ Real.pi ^ 4 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 4
      linarith [show (81 : ℝ) = (3 : ℝ) ^ 4 by norm_num]
    calc ‖f - deriv2Proj m f‖ ^ 2
        ≤ (∫ x in (0 : ℝ)..1, (deriv2SeriesDerivFun f x) ^ 2) / (2 * (m + 1 : ℝ) ^ 2) :=
          norm_sub_deriv2Proj_sq_le_deriv m hs hf
      _ ≤ (∫ x in (0 : ℝ)..1, (deriv2SeriesDerivFun f x) ^ 2) / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left hF'_nn (by positivity) hm_sq
      _ ≤ 3 * Real.pi ^ 4 *
            ((∫ x in (0 : ℝ)..1, (deriv2SeriesDerivFun f x) ^ 2) / (m : ℝ) ^ 2) :=
          le_mul_of_one_le_left (div_nonneg hF'_nn (sq_nonneg _)) hpi1
  linarith

/-- Block-averaging operator from `ℝ^m` onto the coarse grid `ℝ^{m / o}` of block size `o`. -/
def fineGridBlockAverage (m o : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m / o)) :=
  WithLp.toLp 2 fun i : Fin (m / o) ↦
    (1 / (o : ℝ)) * ∑ j : Fin o,
      v ⟨i.1 * o + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
        ((Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right o i.isLt)).trans
          (Nat.div_mul_le_self m o))⟩
theorem fineGridBlockAverage_def (m o : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    fineGridBlockAverage m o v = WithLp.toLp 2 fun i : Fin (m / o) ↦
      (1 / (o : ℝ)) * ∑ j : Fin o,
        v ⟨i.1 * o + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
          ((Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right o i.isLt)).trans
            (Nat.div_mul_le_self m o))⟩ := by rfl
@[simp] theorem fineGridBlockAverage_apply (m o : ℕ) (v : EuclideanSpace ℝ (Fin m))
    (i : Fin (m / o)) :
    fineGridBlockAverage m o v i = (1 / (o : ℝ)) * ∑ j : Fin o,
      v ⟨i.1 * o + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
        ((Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right o i.isLt)).trans
          (Nat.div_mul_le_self m o))⟩ := by rfl

/-- Block-averaged coarse-grid spectral cut-off estimator `f̄^δ_{k, m_o}` (`m_o = m / o`). -/
def deriv2AveragedEstimator {Ω : Type*} (o k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) : Lp ℝ 2 unitIccMeasure :=
  deriv2SpectralCutoff k (m / o) (fineGridBlockAverage m o (noisyData (deriv2ExactData m f) δ Z ω))
theorem deriv2AveragedEstimator_def {Ω : Type*} (o k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) :
    deriv2AveragedEstimator o k m f δ Z ω =
      deriv2SpectralCutoff k (m / o)
        (fineGridBlockAverage m o (noisyData (deriv2ExactData m f) δ Z ω)) := by rfl

/-- Coarse kernel-slice basis representation of `deriv2AveragedEstimator o k m f δ Z ω`. -/
theorem deriv2AveragedEstimator_eq_sum_kernelSliceL2 {Ω : Type*} (o k m : ℕ)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    deriv2AveragedEstimator o k m f δ Z ω = ∑ l : Fin (m / o),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m / o) ↦ j.1 < k),
        (⟪fineGridBlockAverage m o (noisyData (deriv2ExactData m f) δ Z ω),
          discreteSinVec (m / o) j⟫_ℝ / deriv2DiscreteSigma (m / o) j ^ 2) *
          discreteSinVec (m / o) j l) •
        kernelSliceL2 deriv2Kernel (uniformGrid (m / o) l)
          (continuous_deriv2Kernel_left _).continuousOn := by
  rw [deriv2AveragedEstimator_def, deriv2SpectralCutoff_eq_sum_kernelSliceL2]

private lemma spectralCutoff_congr {m₁ m₂ : ℕ} (h : m₁ = m₂) (k : ℕ)
    (g₁ : EuclideanSpace ℝ (Fin m₁)) (g₂ : EuclideanSpace ℝ (Fin m₂))
    (hg : ∀ i : Fin m₁, g₁ i = g₂ (finCongr h i)) :
    deriv2SpectralCutoff k m₁ g₁ = deriv2SpectralCutoff k m₂ g₂ := by
  subst h; congr 1; ext i; exact hg i

/-- For `o = 1`, `deriv2AveragedEstimator` coincides identically with `deriv2Estimator`. -/
@[simp] theorem deriv2AveragedEstimator_one {Ω : Type*} (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure)
    (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    deriv2AveragedEstimator 1 k m f δ Z ω = deriv2Estimator k m f δ Z ω := by
  rw [deriv2AveragedEstimator_def, deriv2Estimator_def]
  refine spectralCutoff_congr (Nat.div_one m) k _ _ fun i ↦ ?_
  rw [fineGridBlockAverage_apply, Fin.sum_univ_one]
  simp only [Nat.cast_one, one_div_one, one_mul]
  exact congrArg (noisyData (deriv2ExactData m f) δ Z ω) (Fin.ext (by simp))

end EstimatorsAndDecomposition

end Papers.arxiv_2401_16250

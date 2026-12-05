module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.DesignSpectral
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Statistics.Asymptotic.Contiguity.Basic
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Toeplitz–Whittle Covariance Approximation, KL Bounds, and Mutual Contiguity

Non-asymptotic Toeplitz–Whittle covariance approximation, Gaussian KL bounds, and mutual
contiguity for Claudia Kirch, Alexander Meier, Renate Meyer, and Yifu Tang, *"Asymptotic
considerations in a Bayesian linear model with nonparametrically modelled time series
innovations"* (`arXiv:2409.16207v1`), proved under standard Lean axioms:

1. **Exact periodic-aliasing formula**: under `IsSpectralModelAssump f₀ a`,
   `(F_nᵀ D_n(f₀) F_n)_{s,t} = ∑' q : ℤ, γ₀(s - t + q n)` (`whittleTimeCov_apply`).
2. **Uniform `ℓ¹`, entrywise `O(1/n)`, and Frobenius bounds**:
   `sum_abs_whittleTimeCov_sub_trueInnovationCov_le`, `abs_freqTrueCov_sub_whittleDiag_apply_le`,
   `exists_pos_abs_freqTrueCov_sub_whittleDiag_le`,
   `frobenius_norm_sq_whittleTimeCov_sub_trueInnovationCov_le`,
   `frobenius_norm_sq_freqTrueCov_sub_whittleDiag_le`, `exists_frobenius_norm_sq_cov_diff_le`.
3. **SPD Gaussian KL Frobenius bound and uniform KL bounds**:
   `toReal_klDiv_multivariateGaussian_same_mean_le_frobenius`,
   `klDiv_multivariateGaussian_same_mean_le_frobenius`,
   `exists_nonneg_klDiv_trueObsLaw_whittleLinearLaw_le`.
4. **Mutual contiguity and probability transfer**: `isContiguous_of_klDiv_le`,
   `isMutuallyContiguous_of_klDiv_le`, `isMutuallyContiguous_trueObsLaw_whittleLinearLaw`,
   `tendsto_measureReal_of_isContiguous_outer`,
   `tendsto_trueObsLaw_iff_tendsto_whittleLinearLaw`,
   `tendsto_trueObsLaw_of_tendsto_whittleLinearLaw`.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - L172, L225, L708, L872, L973, L1072, L1155: mutual contiguity between `P₀ⁿ` and `P_{W;0}ⁿ`
    and probability-convergence transfer.
  - L236–259, L369, L401: DFT aliasing identity and uniform `O(1/n)` entrywise bound
    for `Σ̃_n - D_{n,0}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Exact Periodic-Aliasing Formula for `(F_nᵀ D_n(f₀) F_n)_{s,t}` -/

section PeriodicAliasing

private theorem sum_pow_exp_two_pi_I_div_nat_int {n : ℕ} (hn : 0 < n) (m : ℤ) :
    (∑ j ∈ Finset.range n,
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (n : ℂ))) ^ j) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hdiv : (n : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hdiv
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨q, rfl⟩ h]; push_cast
    rw [show Complex.exp (2 * Real.pi * Complex.I * (((n : ℂ) * (q : ℂ)) / (n : ℂ))) = 1 by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((n : ℂ) * (q : ℂ)) / (n : ℂ)) =
          (q : ℂ) * (2 * Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I q]; simp
  · set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (n : ℂ)))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdiv]
    have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h := congrArg Complex.im hk
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (n : ℂ)) =
            ((2 * Real.pi * ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero] at h
      have hdiv_eq : (m : ℝ) / (n : ℝ) = (k : ℝ) :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
      exact hdiv ⟨k, Int.cast_injective (α := ℝ) (by
        push_cast; linarith [(div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')).mp hdiv_eq])⟩
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul, show (n : ℂ) * (2 * Real.pi * Complex.I * ((m : ℂ) / (n : ℂ))) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hζ_ne1, hζn, sub_self, zero_div]

private theorem pow_add_pow_sub_eq_two_mul_cos {n : ℕ} (hn : 0 < n) (m : ℤ) {j : ℕ}
    (hj : j ≤ n) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (n : ℂ)))
    ζ ^ j + ζ ^ (n - j) =
      ((2 * Real.cos (2 * Real.pi * (j : ℝ) * (m : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
  intro ζ; have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set θ : ℝ := 2 * Real.pi * (j : ℝ) * (m : ℝ) / (n : ℝ)
  have hζj : ζ ^ j = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; simp only [θ]; push_cast; ring
  have hζnj : ζ ^ (n - j) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul, show (n : ℂ) * (2 * Real.pi * Complex.I * ((m : ℂ) / (n : ℂ))) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (by
      rw [← hζj, ← pow_add, Nat.add_sub_of_le hj, hζn, hζj, ← Complex.exp_add]; simp)
  rw [hζj, hζnj, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast; rw [← Complex.ofReal_cos θ]; ring

private theorem realDFT_pair_mul_cos_eq {n : ℕ} (hn : 0 < n) (s t : Fin n) (h : ℤ) (j : ℕ)
    (hj0 : 1 ≤ j) (hj : 2 * j < n) :
    let ζp : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I * ((((s : ℤ) - (t : ℤ) + h : ℤ) : ℂ) / (n : ℂ)))
    let ζm : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I * ((((s : ℤ) - (t : ℤ) - h : ℤ) : ℂ) / (n : ℂ)))
    (((realDFTMatrix n ⟨2 * j - 1, by omega⟩ s * realDFTMatrix n ⟨2 * j - 1, by omega⟩ t +
       realDFTMatrix n ⟨2 * j, by omega⟩ s * realDFTMatrix n ⟨2 * j, by omega⟩ t) *
        Real.cos ((h : ℝ) * (2 * Real.pi * (j : ℝ) / (n : ℝ))) : ℝ) : ℂ) =
      (2 * (n : ℂ))⁻¹ * ((ζp ^ j + ζp ^ (n - j)) + (ζm ^ j + ζm ^ (n - j))) := by
  intro ζp ζm
  have h1_nl : ¬ (Even n ∧ 2 * j - 1 = n - 1) := fun ⟨_, heq⟩ ↦ by omega
  have h2_nl : ¬ (Even n ∧ 2 * j = n - 1) := by rintro ⟨⟨m, hm⟩, heq⟩; omega
  have hr1 : ∀ u : Fin n, realDFTMatrix n ⟨2 * j - 1, by omega⟩ u = Real.sqrt (2 / (n : ℝ)) *
      Real.cos (2 * Real.pi * (j : ℝ) * ((u.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := fun u ↦ by
    rw [realDFTMatrix_apply]; simp only [show 2 * j - 1 ≠ 0 by omega, h1_nl,
      show Odd (2 * j - 1) from ⟨j - 1, by omega⟩, show (2 * j - 1 + 1) / 2 = j by omega,
      ↓reduceIte]
  have hr2 : ∀ u : Fin n, realDFTMatrix n ⟨2 * j, by omega⟩ u = -Real.sqrt (2 / (n : ℝ)) *
      Real.sin (2 * Real.pi * (j : ℝ) * ((u.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := fun u ↦ by
    rw [realDFTMatrix_apply]; simp only [show 2 * j ≠ 0 by omega, h2_nl,
      show ¬Odd (2 * j) from Nat.not_odd_iff_even.mpr ⟨j, two_mul j⟩,
      show (2 * j + 1) / 2 = j by omega, ↓reduceIte]
  set α : ℝ := 2 * Real.pi * (j : ℝ) * ((s.1 : ℝ) - (t.1 : ℝ)) / (n : ℝ)
  set β : ℝ := (h : ℝ) * (2 * Real.pi * (j : ℝ) / (n : ℝ))
  have hpair : realDFTMatrix n ⟨2 * j - 1, by omega⟩ s *
      realDFTMatrix n ⟨2 * j - 1, by omega⟩ t +
      realDFTMatrix n ⟨2 * j, by omega⟩ s * realDFTMatrix n ⟨2 * j, by omega⟩ t =
      (2 / (n : ℝ)) * Real.cos α := by
    rw [hr1 s, hr1 t, hr2 s, hr2 t, show α =
      2 * Real.pi * (j : ℝ) * ((s.1 + 1 : ℕ) : ℝ) / (n : ℝ) -
      2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ) by simp only [α]; push_cast; ring,
      Real.cos_sub]
    set cs := Real.cos (2 * Real.pi * (j : ℝ) * ((s.1 + 1 : ℕ) : ℝ) / (n : ℝ))
    set ct := Real.cos (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))
    set ss := Real.sin (2 * Real.pi * (j : ℝ) * ((s.1 + 1 : ℕ) : ℝ) / (n : ℝ))
    set st := Real.sin (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))
    rw [show (Real.sqrt (2 / (n : ℝ)) * cs) * (Real.sqrt (2 / (n : ℝ)) * ct) +
        (-Real.sqrt (2 / (n : ℝ)) * ss) * (-Real.sqrt (2 / (n : ℝ)) * st) =
        (Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ))) * (cs * ct + ss * st) by ring,
      Real.mul_self_sqrt (by positivity)]
  have hcos_prod : (2 / (n : ℝ)) * Real.cos α * Real.cos β =
      (2 * (n : ℝ))⁻¹ * (2 * Real.cos (α + β) + 2 * Real.cos (α - β)) := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2 : 2 * Real.cos α * Real.cos β = Real.cos (α + β) + Real.cos (α - β) := by
      linarith [Real.cos_add α β, Real.cos_sub α β]
    rw [show (2 / (n : ℝ)) * Real.cos α * Real.cos β =
      (2 * (n : ℝ))⁻¹ * (2 * (2 * Real.cos α * Real.cos β)) by field_simp, h2]; ring
  rw [hpair, hcos_prod,
    show α + β = 2 * Real.pi * (j : ℝ) * (((s : ℤ) - (t : ℤ) + h : ℤ) : ℝ) / (n : ℝ) by
      simp only [α, β]; push_cast; ring,
    show α - β = 2 * Real.pi * (j : ℝ) * (((s : ℤ) - (t : ℤ) - h : ℤ) : ℝ) / (n : ℝ) by
      simp only [α, β]; push_cast; ring,
    pow_add_pow_sub_eq_two_mul_cos hn _ (by omega),
    pow_add_pow_sub_eq_two_mul_cos hn _ (by omega)]; push_cast; rfl

private theorem sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (u : ℕ → α) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m + 1), u k) =
      u 0 + ∑ j ∈ Finset.range m, (u (2 * (j + 1) - 1) + u (2 * (j + 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [add_assoc]

private theorem sum_realDFT_mul_cos_whittleFreq {n : ℕ} (hn : 0 < n) (s t : Fin n) (h : ℤ) :
    (∑ k : Fin n,
      realDFTMatrix n k s * realDFTMatrix n k t * Real.cos ((h : ℝ) * (whittleFreq n k : ℝ))) =
      (2 : ℝ)⁻¹ * ((if (n : ℤ) ∣ ((s : ℤ) - (t : ℤ) + h) then (1 : ℝ) else 0) +
        (if (n : ℤ) ∣ ((s : ℤ) - (t : ℤ) - h) then (1 : ℝ) else 0)) := by
  suffices hC : ((∑ k : Fin n, realDFTMatrix n k s * realDFTMatrix n k t *
          Real.cos ((h : ℝ) * (whittleFreq n k : ℝ)) : ℝ) : ℂ) =
        (((2 : ℝ)⁻¹ * ((if (n : ℤ) ∣ ((s : ℤ) - (t : ℤ) + h) then (1 : ℝ) else 0) +
          (if (n : ℤ) ∣ ((s : ℤ) - (t : ℤ) - h) then (1 : ℝ) else 0)) : ℝ) : ℂ) from
    Complex.ofReal_injective hC
  set mp : ℤ := (s : ℤ) - (t : ℤ) + h; set mm : ℤ := (s : ℤ) - (t : ℤ) - h
  set ζp : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((mp : ℂ) / (n : ℂ)))
  set ζm : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((mm : ℂ) / (n : ℂ)))
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← show (2 * (n : ℂ))⁻¹ * ((∑ m ∈ Finset.range n, ζp ^ m) + ∑ m ∈ Finset.range n, ζm ^ m) =
      (((2 : ℝ)⁻¹ * ((if (n : ℤ) ∣ mp then (1 : ℝ) else 0) +
        (if (n : ℤ) ∣ mm then (1 : ℝ) else 0)) : ℝ) : ℂ) by
    rw [sum_pow_exp_two_pi_I_div_nat_int hn mp, sum_pow_exp_two_pi_I_div_nat_int hn mm]
    split_ifs <;> simp <;> field_simp]
  set u : ℕ → ℂ := fun k ↦ if hk : k < n then
    ((realDFTMatrix n ⟨k, hk⟩ s * realDFTMatrix n ⟨k, hk⟩ t *
      Real.cos ((h : ℝ) * (whittleFreq n ⟨k, hk⟩ : ℝ)) : ℝ) : ℂ) else 0
  rw [show ((∑ k : Fin n, realDFTMatrix n k s * realDFTMatrix n k t *
        Real.cos ((h : ℝ) * (whittleFreq n k : ℝ)) : ℝ) : ℂ) = ∑ k ∈ Finset.range n, u k by
    rw [Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [u, k.2]]
  have hu0 : u 0 = (2 * (n : ℂ))⁻¹ * (ζp ^ 0 + ζm ^ 0) := by
    have hidx0 : whittleFreqIdx n ⟨0, hn⟩ = 0 := by simp [whittleFreqIdx_def]
    simp only [u, hn, ↓reduceDIte, realDFTMatrix_apply, ↓reduceIte, coe_whittleFreq, hidx0,
      Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, pow_zero]
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]; push_cast; ring
  have hupair : ∀ j : ℕ, 2 * (j + 1) < n →
      u (2 * (j + 1) - 1) + u (2 * (j + 1)) = (2 * (n : ℂ))⁻¹ *
        ((ζp ^ (j + 1) + ζp ^ (n - (j + 1))) + (ζm ^ (j + 1) + ζm ^ (n - (j + 1)))) :=
    fun j hj ↦ by
      have h1_lt : 2 * (j + 1) - 1 < n := by omega
      have h1_nl : ¬ (Even n ∧ 2 * (j + 1) - 1 = n - 1) := fun ⟨_, heq⟩ ↦ by omega
      have h2_nl : ¬ (Even n ∧ 2 * (j + 1) = n - 1) := by rintro ⟨⟨m, hm⟩, heq⟩; omega
      have hidx1 : whittleFreqIdx n ⟨2 * (j + 1) - 1, h1_lt⟩ = j + 1 := by
        simp only [whittleFreqIdx_def, show 2 * (j + 1) - 1 ≠ 0 by omega, h1_nl, ↓reduceIte]
        omega
      have hidx2 : whittleFreqIdx n ⟨2 * (j + 1), hj⟩ = j + 1 := by
        simp only [whittleFreqIdx_def, show 2 * (j + 1) ≠ 0 by omega, h2_nl, ↓reduceIte]; omega
      simp only [u, h1_lt, hj, ↓reduceDIte, coe_whittleFreq, hidx1, hidx2, ← Complex.ofReal_add]
      simpa only [← add_mul] using realDFT_pair_mul_cos_eq hn s t h (j + 1) (by omega) hj
  rcases Nat.even_or_odd n with ⟨M, hM⟩ | ⟨M, hM⟩
  · have hM_pos : 0 < M := by omega
    have h2M : n = 2 * M := by omega
    have hun : u (n - 1) = (2 * (n : ℂ))⁻¹ * (ζp ^ M + ζm ^ M) := by
      have hidxM : whittleFreqIdx n ⟨n - 1, by omega⟩ = M := by
        simp only [whittleFreqIdx_def]; rw [ite_eq_right_iff.mpr fun _ ↦ by omega,
          ite_eq_left_iff.mpr fun hk ↦ absurd ⟨⟨M, hM⟩, trivial⟩ hk]; omega
      have hr : ∀ v : Fin n,
          realDFTMatrix n ⟨n - 1, by omega⟩ v = (Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (v.1 + 1) :=
        fun v ↦ by simp only [realDFTMatrix_apply]; rw [ite_eq_right_iff.mpr fun _ ↦ by omega,
          ite_eq_left_iff.mpr fun hk ↦ absurd ⟨⟨M, hM⟩, trivial⟩ hk]
      have hpow_p :
          (-1 : ℝ) ^ (s.1 + 1) * (-1 : ℝ) ^ (t.1 + 1) * (-1 : ℝ) ^ h = (-1 : ℝ) ^ mp := by
        rw [← pow_add, ← zpow_natCast,
          show ((s.1 + 1 + (t.1 + 1) : ℕ) : ℤ) = ((s : ℤ) - (t : ℤ)) + 2 * ((t : ℤ) + 1) by
            push_cast; ring,
          zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one,
          ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      have hζM : ∀ m : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (n : ℂ))) ^ M =
          (((-1 : ℝ) ^ m : ℝ) : ℂ) := fun m ↦ by
        have h2MC : (n : ℂ) = 2 * (M : ℂ) := by exact_mod_cast h2M
        have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        rw [← Complex.exp_nat_mul, show (M : ℂ) *
            (2 * Real.pi * Complex.I * ((m : ℂ) / (n : ℂ))) =
            (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by rw [h2MC]; push_cast; field_simp,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.sin_int_mul_pi, Complex.ofReal_zero, zero_mul, add_zero, Real.cos_int_mul_pi]
      simp only [u, show n - 1 < n by omega, ↓reduceDIte, hr s, hr t,
        show (whittleFreq n ⟨n - 1, by omega⟩ : ℝ) = Real.pi by
          rw [coe_whittleFreq, hidxM, h2M]; push_cast; field_simp, Real.cos_int_mul_pi]
      rw [show ((Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (s.1 + 1)) *
          ((Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (t.1 + 1)) * (-1 : ℝ) ^ h =
          (2 * (n : ℝ))⁻¹ * ((-1 : ℝ) ^ mp + (-1 : ℝ) ^ mm) by
        rw [show ((Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (s.1 + 1)) *
            ((Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (t.1 + 1)) * (-1 : ℝ) ^ h =
            ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) *
              ((-1 : ℝ) ^ (s.1 + 1) * (-1 : ℝ) ^ (t.1 + 1) * (-1 : ℝ) ^ h) by ring,
          ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), hpow_p,
          show mp = mm + 2 * h by simp only [mp, mm]; ring,
          zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]; ring,
        show ζp ^ M = (((-1 : ℝ) ^ mp : ℝ) : ℂ) from hζM mp,
        show ζm ^ M = (((-1 : ℝ) ^ mm : ℝ) : ℂ) from hζM mm]; push_cast; rfl
    have hgeom : ∀ ζ : ℂ, (∑ m ∈ Finset.range n, ζ ^ m) =
        ζ ^ 0 + ζ ^ M + ∑ j ∈ Finset.range (M - 1), (ζ ^ (j + 1) + ζ ^ (n - (j + 1))) :=
      fun ζ ↦ by
        rw [show (∑ m ∈ Finset.range n, ζ ^ m) =
            (∑ m ∈ Finset.range M, ζ ^ m) + ∑ m ∈ Finset.range M, ζ ^ (M + m) by
              rw [h2M, two_mul, Finset.sum_range_add],
          show (∑ m ∈ Finset.range M, ζ ^ m) = ζ ^ 0 + ∑ j ∈ Finset.range (M - 1), ζ ^ (j + 1) by
            conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
            simp only [pow_zero, pow_succ']; ring,
          show (∑ m ∈ Finset.range M, ζ ^ (M + m)) =
              ζ ^ M + ∑ j ∈ Finset.range (M - 1), ζ ^ (n - (j + 1)) by
            rw [show Finset.range M = Finset.range ((M - 1) + 1) by congr 1; omega,
              Finset.sum_range_succ', add_zero, add_comm]
            congr 1; rw [← Finset.sum_range_reflect (fun j ↦ ζ ^ (M + (j + 1))) (M - 1)]
            exact Finset.sum_congr rfl fun j hj ↦ by
              congr 1; have := Finset.mem_range.mp hj; omega,
          Finset.sum_add_distrib]; ring
    conv_lhs => rw [show n = (2 * (M - 1) + 1) + 1 by omega, Finset.sum_range_succ,
      sum_range_two_mul_add_one]
    rw [show 2 * (M - 1) + 1 = n - 1 by omega, hu0, hun, show
      (∑ j ∈ Finset.range (M - 1), (u (2 * (j + 1) - 1) + u (2 * (j + 1)))) =
      (2 * (n : ℂ))⁻¹ * ∑ j ∈ Finset.range (M - 1),
        ((ζp ^ (j + 1) + ζp ^ (n - (j + 1))) + (ζm ^ (j + 1) + ζm ^ (n - (j + 1)))) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
          hupair j (by have := Finset.mem_range.mp hj; omega),
      Finset.sum_add_distrib, hgeom ζp, hgeom ζm]; ring
  · have hgeom : ∀ ζ : ℂ, (∑ m ∈ Finset.range n, ζ ^ m) =
        ζ ^ 0 + ∑ j ∈ Finset.range M, (ζ ^ (j + 1) + ζ ^ (n - (j + 1))) := fun ζ ↦ by
      rw [show (∑ m ∈ Finset.range n, ζ ^ m) = ζ ^ 0 + ∑ m ∈ Finset.range (2 * M), ζ ^ (m + 1) by
          rw [hM, Finset.sum_range_succ']; ring,
        two_mul, Finset.sum_range_add, show (∑ j ∈ Finset.range M, ζ ^ (M + j + 1)) =
            ∑ j ∈ Finset.range M, ζ ^ (n - (j + 1)) by
          rw [← Finset.sum_range_reflect (fun j ↦ ζ ^ (M + j + 1)) M]
          exact Finset.sum_congr rfl fun j hj ↦ by congr 1; have := Finset.mem_range.mp hj; omega,
        Finset.sum_add_distrib]
    rw [show (∑ k ∈ Finset.range n, u k) =
        u 0 + ∑ j ∈ Finset.range M, (u (2 * (j + 1) - 1) + u (2 * (j + 1))) by
          rw [hM]; exact sum_range_two_mul_add_one u M,
      hu0, show (∑ j ∈ Finset.range M, (u (2 * (j + 1) - 1) + u (2 * (j + 1)))) =
        (2 * (n : ℂ))⁻¹ * ∑ j ∈ Finset.range M,
          ((ζp ^ (j + 1) + ζp ^ (n - (j + 1))) + (ζm ^ (j + 1) + ζm ^ (n - (j + 1)))) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
            hupair j (by have := Finset.mem_range.mp hj; omega),
      Finset.sum_add_distrib, hgeom ζp, hgeom ζm]; ring

/-- Under `IsSpectralModelAssump f₀ a`, the autocovariance sequence `γ₀ : ℤ → ℝ` is absolutely
summable. -/
theorem summable_abs_specAutocov_int {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) : Summable (fun h : ℤ ↦ |specAutocov f₀ h|) := by
  obtain ⟨_, ha1, _, hsum⟩ := isSpectralModelAssump_iff.mp hf₀
  have hnat : Summable (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)|) :=
    (summable_nat_add_iff 1).mp <| ((summable_nat_add_iff 1).mpr hsum).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) fun n ↦ le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) (by linarith))
  exact Summable.of_nat_of_neg hnat (by simpa only [specAutocov_neg] using hnat)

/-- Under `IsSpectralModelAssump f₀ a`, `h ↦ |γ₀(h)| * h` is summable on `ℕ`. -/
theorem summable_abs_specAutocov_mul_nat {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) :
    Summable (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)| * (h : ℝ)) := by
  obtain ⟨_, ha1, _, hsum⟩ := isSpectralModelAssump_iff.mp hf₀
  exact (summable_nat_add_iff 1).mp <| ((summable_nat_add_iff 1).mpr hsum).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) fun n ↦ mul_le_mul_of_nonneg_left
      (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
          ha1.le)
      (abs_nonneg _)

/-- Under `IsSpectralModelAssump f₀ a`, the `n`-aliased sequence `q ↦ γ₀(s - t + q n)` is
absolutely summable on `ℤ`. -/
theorem summable_abs_specAutocov_shift {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (n : ℕ) (s t : Fin n) :
    Summable (fun q : ℤ ↦ |specAutocov f₀ ((s : ℤ) - (t : ℤ) + q * (n : ℤ))|) :=
  (summable_abs_specAutocov_int hf₀).comp_injective fun q₁ q₂ hq ↦
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt s.2).ne') (by linarith)

/-- Under `IsSpectralModelAssump f₀ a`, `q ↦ γ₀(s - t + q n)` is summable on `ℤ`. -/
theorem summable_specAutocov_shift {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (n : ℕ) (s t : Fin n) :
    Summable (fun q : ℤ ↦ specAutocov f₀ ((s : ℤ) - (t : ℤ) + q * (n : ℤ))) :=
  Summable.of_norm (by
    simpa only [Real.norm_eq_abs] using summable_abs_specAutocov_shift hf₀ n s t)

/-- **Exact periodic-aliasing formula**: under `IsSpectralModelAssump f₀ a`,
`((F_nᵀ D_n(f₀) F_n)_{s,t}) = ∑' q : ℤ, γ₀(s - t + q n)`. -/
theorem whittleTimeCov_apply {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (n : ℕ) (s t : Fin n) :
    ((realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n) s t =
      ∑' q : ℤ, specAutocov f₀ ((s : ℤ) - (t : ℤ) + q * (n : ℤ)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt s.2
  rw [show ((realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n) s t =
      ∑ k : Fin n, realDFTMatrix n k s * realDFTMatrix n k t *
        (2 * Real.pi * f₀ (whittleFreq n k)) by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [whittleDiag_apply, hij])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), whittleDiag_apply_same]; ring]
  have hterm : ∀ k : Fin n,
      realDFTMatrix n k s * realDFTMatrix n k t * (2 * Real.pi * f₀ (whittleFreq n k)) =
        ∑' h : ℤ, (realDFTMatrix n k s * realDFTMatrix n k t *
          Real.cos ((h : ℝ) * (whittleFreq n k : ℝ))) * specAutocov f₀ h := fun k ↦ by
    have hinv := evenExtendSpec_eq_fourierSeries_int hf₀ (whittleFreq n k : ℝ)
    rw [evenExtendSpec_coe] at hinv
    rw [hinv, mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), ← tsum_mul_left]
    congr 1; ext h; ring
  have hsum_k : ∀ k ∈ (Finset.univ : Finset (Fin n)), Summable (fun h : ℤ ↦
      (realDFTMatrix n k s * realDFTMatrix n k t *
        Real.cos ((h : ℝ) * (whittleFreq n k : ℝ))) * specAutocov f₀ h) := fun k _ ↦
    Summable.of_norm <| (summable_abs_specAutocov_int hf₀).mul_left
      |realDFTMatrix n k s * realDFTMatrix n k t| |>.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun h ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (abs_nonneg _)
  simp_rw [hterm]; rw [← Summable.tsum_finsetSum hsum_k, show (∑' h : ℤ, ∑ k : Fin n,
      (realDFTMatrix n k s * realDFTMatrix n k t *
        Real.cos ((h : ℝ) * (whittleFreq n k : ℝ))) * specAutocov f₀ h) =
      ∑' h : ℤ, ((2 : ℝ)⁻¹ *
        ((if (n : ℤ) ∣ ((s : ℤ) - (t : ℤ) + h) then specAutocov f₀ h else 0) +
          (if (n : ℤ) ∣ ((s : ℤ) - (t : ℤ) - h) then specAutocov f₀ h else 0))) by
    congr 1; ext h; rw [← Finset.sum_mul, sum_realDFT_mul_cos_whittleFreq hn s t h]
    split_ifs <;> ring, tsum_mul_left]
  set fP : ℤ → ℝ := fun h ↦ if (n : ℤ) ∣ ((s : ℤ) - (t : ℤ) + h) then specAutocov f₀ h else 0
  set fM : ℤ → ℝ := fun h ↦ if (n : ℤ) ∣ ((s : ℤ) - (t : ℤ) - h) then specAutocov f₀ h else 0
  have hfP : Summable fP := Summable.of_norm <| (summable_abs_specAutocov_int hf₀).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun h ↦ by dsimp only [fP]; rw [Real.norm_eq_abs]; split_ifs <;> simp
  have hfM : Summable fM := Summable.of_norm <| (summable_abs_specAutocov_int hf₀).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun h ↦ by dsimp only [fM]; rw [Real.norm_eq_abs]; split_ifs <;> simp
  rw [hfP.tsum_add hfM, show (∑' h : ℤ, fM h) = ∑' h : ℤ, fP h by
      rw [← (Equiv.neg ℤ).tsum_eq fM]; congr 1; ext h
      simp only [Equiv.neg_apply, fM, fP, sub_neg_eq_add, specAutocov_neg],
    ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  let S : Set ℤ := {h : ℤ | (n : ℤ) ∣ ((s : ℤ) - (t : ℤ) + h)}
  rw [show fP = S.indicator (specAutocov f₀) by
    ext h; dsimp only [fP, S]; rw [Set.indicator_apply]; rfl, ← tsum_subtype S (specAutocov f₀)]
  let e : ℤ ≃ S :=
    { toFun := fun q ↦ ⟨-((s : ℤ) - (t : ℤ)) + (-q) * (n : ℤ), ⟨-q, by ring⟩⟩
      invFun := fun h ↦ -(((s : ℤ) - (t : ℤ) + h.1) / (n : ℤ))
      left_inv := fun q ↦ by
        dsimp only; have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        rw [show (s : ℤ) - (t : ℤ) + (-((s : ℤ) - (t : ℤ)) + -q * (n : ℤ)) =
            (-q) * (n : ℤ) by ring, Int.mul_ediv_cancel _ hnZ, neg_neg]
      right_inv := fun ⟨h, q, hq⟩ ↦ Subtype.ext <| by
        dsimp only; have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hdiv : (s : ℤ) - (t : ℤ) + h = q * (n : ℤ) := by linarith
        rw [show ((s : ℤ) - (t : ℤ) + h) / (n : ℤ) = q by rw [hdiv, Int.mul_ediv_cancel _ hnZ],
          neg_neg]; linarith }
  rw [← e.tsum_eq]; congr 1; ext q
  exact (specAutocov_neg f₀ (-((s : ℤ) - (t : ℤ)) + -q * (n : ℤ))).symm.trans (by congr 1; ring)

end PeriodicAliasing

/-! ### 2. Uniform `ℓ¹`, Entrywise `O(1/n)`, and Frobenius Covariance Approximation Bounds -/

section CovarianceBounds

private theorem equivFinProdNatSubtype_left {n : ℕ} (s t : Fin n) (k : ℕ) :
    n - 1 - (s.1 + (k + 1) * n - t.1 - s.1 - 1) % n = t.1 ∧
      (s.1 + (k + 1) * n - t.1 - s.1 - 1) / n = k := by
  have hlt := t.2; have hn := s.pos
  have hsub : s.1 + (k + 1) * n - t.1 - s.1 - 1 = (n - 1 - t.1) + n * k := by
    have : (k + 1) * n = n * k + n := by ring
    omega
  have hmod_lt : n - 1 - t.1 < n := by omega
  exact ⟨by rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]; omega,
    by rw [hsub, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hmod_lt, zero_add]⟩

private def equivFinProdNatSubtype {n : ℕ} (s : Fin n) :
    Fin n × ℕ ≃ {h : ℕ // s.1 < h} where
  toFun p := ⟨s.1 + (p.2 + 1) * n - p.1.1, by
    have := p.1.2; have : n ≤ (p.2 + 1) * n := Nat.le_mul_of_pos_left n (by omega); omega⟩
  invFun h := (⟨n - 1 - (h.1 - s.1 - 1) % n, by have := s.pos; omega⟩, (h.1 - s.1 - 1) / n)
  left_inv p := by
    ext <;> [exact (equivFinProdNatSubtype_left s p.1 p.2).1;
      exact (equivFinProdNatSubtype_left s p.1 p.2).2]
  right_inv h := by
    rcases h with ⟨h, hs⟩; have hn := s.pos
    have hdm := Nat.div_add_mod (h - s.1 - 1) n; have hmlt := Nat.mod_lt (h - s.1 - 1) hn
    have h1 : ((h - s.1 - 1) / n + 1) * n = n * ((h - s.1 - 1) / n) + n := by ring
    ext; dsimp only; omega

private theorem sum_fin_tsum_nat_shift {n : ℕ} {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) :
    (∑ s : Fin n, ∑ t : Fin n, ∑' k : ℕ,
      |specAutocov f₀ ((s : ℤ) - (t : ℤ) + ((k : ℤ) + 1) * (n : ℤ))|) ≤
      ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact tsum_nonneg fun h ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hsum_abs : Summable (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)|) :=
    (summable_abs_specAutocov_int hf₀).comp_injective Int.ofNat_injective
  have hsum_ite : ∀ s ∈ (Finset.univ : Finset (Fin n)),
      Summable (fun h : ℕ ↦ if s.1 < h then |specAutocov f₀ (h : ℤ)| else 0) := fun s _ ↦
    hsum_abs.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun h ↦ by
      split_ifs <;> simp [abs_nonneg]
  have hreidx : ∀ s : Fin n, (∑ t : Fin n, ∑' k : ℕ,
        |specAutocov f₀ ((s : ℤ) - (t : ℤ) + ((k : ℤ) + 1) * (n : ℤ))|) =
      ∑' h : ℕ, if s.1 < h then |specAutocov f₀ (h : ℤ)| else 0 := fun s ↦ by
    have hshift : ∀ t : Fin n,
        (∑' k : ℕ, |specAutocov f₀ ((s : ℤ) - (t : ℤ) + ((k : ℤ) + 1) * (n : ℤ))|) =
          ∑' k : ℕ, |specAutocov f₀ (((s.1 + (k + 1) * n - t.1 : ℕ) : ℤ))| := fun t ↦ by
      congr 1; ext k; congr 1; congr 1
      have ht : t.1 ≤ s.1 + (k + 1) * n := by
        have := t.2; have : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos k); omega
      rw [Nat.cast_sub ht]; push_cast; ring
    have hp : Summable (fun p : Fin n × ℕ ↦
        |specAutocov f₀ (((s.1 + (p.2 + 1) * n - p.1.1 : ℕ) : ℤ))|) :=
      (hsum_abs.comp_injective Subtype.val_injective).comp_injective
        (equivFinProdNatSubtype s).injective
    have heq := (equivFinProdNatSubtype s).tsum_eq
      (fun h : {h : ℕ // s.1 < h} ↦ |specAutocov f₀ (h.1 : ℤ)|)
    dsimp only [equivFinProdNatSubtype, Equiv.coe_fn_mk] at heq
    simp_rw [hshift]
    rw [← tsum_fintype (L := SummationFilter.unconditional _), ← hp.tsum_prod, heq]
    exact (tsum_subtype {h : ℕ | s.1 < h} (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)|)).trans
      (tsum_congr fun h ↦ by rw [Set.indicator_apply]; rfl)
  simp_rw [hreidx]; rw [← Summable.tsum_finsetSum hsum_ite]
  refine Summable.tsum_le_tsum (fun h ↦ ?_) (summable_sum hsum_ite)
    (summable_abs_specAutocov_mul_nat hf₀)
  have hcard : (Finset.univ.filter (fun s : Fin n ↦ s.1 < h)).card ≤ h := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    exact (Finset.card_le_card fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2).trans_eq (Finset.card_range h)
  rw [show (∑ s : Fin n, if s.1 < h then |specAutocov f₀ (h : ℤ)| else 0) =
      |specAutocov f₀ (h : ℤ)| * ((Finset.univ.filter (fun s : Fin n ↦ s.1 < h)).card : ℝ) by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (abs_nonneg _)

/-- **Uniform `ℓ¹` covariance approximation bound**: under `IsSpectralModelAssump f₀ a`,
`∑_{s, t} |(F_nᵀ D_n(f₀) F_n - Σ_n(f₀))_{s,t}| ≤ 2 ∑_{h ≥ 1} h |γ₀(h)|` uniformly in `n`. -/
theorem sum_abs_whittleTimeCov_sub_trueInnovationCov_le {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (n : ℕ) :
    ∑ s : Fin n, ∑ t : Fin n,
      |((realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n -
        trueInnovationCov n f₀) s t| ≤
      2 * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ) := by
  have hterm_le : ∀ s t : Fin n,
      |((realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n -
          trueInnovationCov n f₀) s t| ≤
        (∑' k : ℕ, |specAutocov f₀ ((s : ℤ) - (t : ℤ) + ((k : ℤ) + 1) * (n : ℤ))|) +
        (∑' k : ℕ, |specAutocov f₀ ((t : ℤ) - (s : ℤ) + ((k : ℤ) + 1) * (n : ℤ))|) := by
    intro s t
    have hdiff : ((realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n -
          trueInnovationCov n f₀) s t =
        ∑' q : ℤ, if q = 0 then (0 : ℝ) else
          specAutocov f₀ ((s : ℤ) - (t : ℤ) + q * (n : ℤ)) := by
      rw [Matrix.sub_apply, whittleTimeCov_apply hf₀ n s t, trueInnovationCov_apply,
        (summable_specAutocov_shift hf₀ n s t).tsum_eq_add_tsum_ite 0]
      simp only [zero_mul, add_zero, add_sub_cancel_left]
    set g : ℤ → ℝ := fun q ↦
      if q = 0 then (0 : ℝ) else |specAutocov f₀ ((s : ℤ) - (t : ℤ) + q * (n : ℤ))|
    have hg_sum : Summable g := (summable_abs_specAutocov_shift hf₀ n s t).of_nonneg_of_le
      (fun _ ↦ by dsimp only [g]; split_ifs <;> positivity) fun q ↦ by
        dsimp only [g]; split_ifs <;> simp
    have hnorm_eq : (fun q : ℤ ↦
        ‖if q = 0 then (0 : ℝ) else specAutocov f₀ ((s : ℤ) - (t : ℤ) + q * (n : ℤ))‖) = g := by
      ext q; dsimp only [g]; rw [Real.norm_eq_abs]; split_ifs <;> simp
    have hsum_norm : Summable (fun q : ℤ ↦
        ‖if q = 0 then (0 : ℝ) else specAutocov f₀ ((s : ℤ) - (t : ℤ) + q * (n : ℤ))‖) := by
      rwa [hnorm_eq]
    have hg_nat : Summable (fun m : ℕ ↦ g (m : ℤ)) := hg_sum.comp_injective Int.ofNat_injective
    have hg_neg : Summable (fun m : ℕ ↦ g (-(m : ℤ))) :=
      hg_sum.comp_injective fun i j hij ↦ Int.ofNat_injective (neg_injective hij)
    rw [hdiff, ← Real.norm_eq_abs]; refine (norm_tsum_le_tsum_norm hsum_norm).trans_eq ?_
    rw [hnorm_eq, hg_nat.tsum_of_nat_of_neg hg_neg, hg_nat.tsum_eq_zero_add,
      hg_neg.tsum_eq_zero_add]
    simp only [Nat.cast_zero, neg_zero, show g 0 = 0 by simp [g], zero_add, sub_zero]
    refine congrArg₂ (· + ·) (tsum_congr fun k ↦ ?_) (tsum_congr fun k ↦ ?_)
    · dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity)]; push_cast; rfl
    · dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr (by positivity)),
        ← specAutocov_neg f₀ ((s : ℤ) - (t : ℤ) + -((k + 1 : ℕ) : ℤ) * (n : ℤ))]
      congr 1; congr 1; push_cast; ring
  calc ∑ s : Fin n, ∑ t : Fin n,
        |((realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n - trueInnovationCov n f₀) s t|
      ≤ ∑ s : Fin n, ∑ t : Fin n,
          ((∑' k : ℕ, |specAutocov f₀ ((s : ℤ) - (t : ℤ) + ((k : ℤ) + 1) * (n : ℤ))|) +
           (∑' k : ℕ, |specAutocov f₀ ((t : ℤ) - (s : ℤ) + ((k : ℤ) + 1) * (n : ℤ))|)) :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ hterm_le s t
    _ = (∑ s : Fin n, ∑ t : Fin n,
          ∑' k : ℕ, |specAutocov f₀ ((s : ℤ) - (t : ℤ) + ((k : ℤ) + 1) * (n : ℤ))|) +
        (∑ t : Fin n, ∑ s : Fin n,
          ∑' k : ℕ, |specAutocov f₀ ((t : ℤ) - (s : ℤ) + ((k : ℤ) + 1) * (n : ℤ))|) := by
        simp only [Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
    _ ≤ (∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) +
          (∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) :=
        add_le_add (sum_fin_tsum_nat_shift hf₀) (sum_fin_tsum_nat_shift hf₀)
    _ = 2 * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ) := (two_mul _).symm

/-- Entrywise upper bound `|(F_n)_{k,t}| ≤ √(2 / n)` for the real DFT matrix. -/
theorem abs_realDFTMatrix_le (n : ℕ) (k t : Fin n) :
    |realDFTMatrix n k t| ≤ Real.sqrt (2 / (n : ℝ)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.2
  have h12 : (Real.sqrt (n : ℝ))⁻¹ ≤ Real.sqrt (2 / (n : ℝ)) := by
    rw [← Real.sqrt_inv, Real.sqrt_le_sqrt_iff (by positivity), inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
  rw [realDFTMatrix_apply]; split_ifs
  · rwa [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; exact h12
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

/-- Orthogonality conjugation identity:
`Σ̃_n - D_n(f₀) = F_n * (-(F_nᵀ D_n(f₀) F_n - Σ_n(f₀))) * F_nᵀ`. -/
theorem freqTrueCov_sub_whittleDiag_eq (n : ℕ) (f₀ : SpecFun) :
    freqTrueCov n f₀ - whittleDiag n f₀ =
      realDFTMatrix n *
        -((realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n - trueInnovationCov n f₀) *
        (realDFTMatrix n)ᵀ := by
  set F := realDFTMatrix n; set D := whittleDiag n f₀
  have hD : F * (Fᵀ * D * F) * Fᵀ = D := by
    rw [show F * (Fᵀ * D * F) * Fᵀ = (F * Fᵀ) * D * (F * Fᵀ) by simp only [Matrix.mul_assoc],
      realDFTMatrix_mul_transpose, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, hD, freqTrueCov_def]; abel

/-- **Explicit entrywise `O(1/n)` bound** (Meier Theorem 4.9, `BvM.tex` L369 & L401):
`|(Σ̃_n - D_n(f₀))_{i,j}| ≤ (4 ∑_{h ≥ 1} h |γ₀(h)|) / n`. -/
theorem abs_freqTrueCov_sub_whittleDiag_apply_le {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (n : ℕ) [NeZero n] (i j : Fin n) :
    |freqTrueCov n f₀ i j - whittleDiag n f₀ i j| ≤
      (4 * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) / (n : ℝ) := by
  set Δ := (realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n - trueInnovationCov n f₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [← Matrix.sub_apply, freqTrueCov_sub_whittleDiag_eq n f₀, Matrix.mul_apply,
    show (∑ t : Fin n, (realDFTMatrix n * -Δ) i t * (realDFTMatrix n)ᵀ t j) =
        ∑ s : Fin n, ∑ t : Fin n, realDFTMatrix n i s * (-Δ s t) * realDFTMatrix n j t by
      simp_rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm]
  calc |∑ s : Fin n, ∑ t : Fin n, realDFTMatrix n i s * (-Δ s t) * realDFTMatrix n j t|
      ≤ ∑ s : Fin n, ∑ t : Fin n, |realDFTMatrix n i s * (-Δ s t) * realDFTMatrix n j t| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ s : Fin n, ∑ t : Fin n, (2 / (n : ℝ)) * |Δ s t| := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
        have hF := mul_le_mul (abs_realDFTMatrix_le n i s) (abs_realDFTMatrix_le n j t)
          (abs_nonneg _) (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt (by positivity)] at hF
        rw [abs_mul, abs_mul, abs_neg, mul_right_comm]
        exact mul_le_mul_of_nonneg_right hF (abs_nonneg _)
    _ = (2 / (n : ℝ)) * ∑ s : Fin n, ∑ t : Fin n, |Δ s t| := by simp only [← Finset.mul_sum]
    _ ≤ (2 / (n : ℝ)) * (2 * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_abs_whittleTimeCov_sub_trueInnovationCov_le hf₀ n)
          (by positivity)
    _ = (4 * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) / (n : ℝ) := by ring

/-- Uniform positive constant version of the entrywise `O(1/n)` bound for `Σ̃_n - D_n(f₀)`. -/
theorem exists_pos_abs_freqTrueCov_sub_whittleDiag_le {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (i j : Fin n),
      |freqTrueCov n f₀ i j - whittleDiag n f₀ i j| ≤ C / (n : ℝ) :=
  ⟨4 * (∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (tsum_nonneg fun h ↦
      mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))) zero_lt_one,
    fun n _ i j ↦ (abs_freqTrueCov_sub_whittleDiag_apply_le hf₀ n i j).trans
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))⟩

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

private theorem frobenius_norm_sq_eq_trace_transpose_mul {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem frobenius_norm_sq_eq_sum_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm

/-- Conjugation by the real orthogonal DFT `F_n` preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_realDFT_conj (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖realDFTMatrix n * A * (realDFTMatrix n)ᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
  set F := realDFTMatrix n
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    show (F * A * Fᵀ)ᵀ * (F * A * Fᵀ) = F * (Aᵀ * A) * Fᵀ by
      calc (F * A * Fᵀ)ᵀ * (F * A * Fᵀ) = F * (Aᵀ * ((Fᵀ * F) * A)) * Fᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
        _ = F * (Aᵀ * A) * Fᵀ := by rw [transpose_mul_realDFTMatrix, Matrix.one_mul],
    Matrix.trace_mul_cycle, transpose_mul_realDFTMatrix, Matrix.one_mul]

/-- **Uniform squared Frobenius approximation bound (time domain)**:
`‖F_nᵀ D_n(f₀) F_n - Σ_n(f₀)‖_F^2 ≤ (2 ∑_{h ≥ 1} h |γ₀(h)|)^2` uniformly for all `n : ℕ`. -/
theorem frobenius_norm_sq_whittleTimeCov_sub_trueInnovationCov_le {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (n : ℕ) :
    ‖(realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n - trueInnovationCov n f₀‖ ^ 2 ≤
      (2 * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) ^ 2 := by
  set Δ := (realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n - trueInnovationCov n f₀
  rw [frobenius_norm_sq_eq_sum_sq]
  calc ∑ s : Fin n, ∑ t : Fin n, (Δ s t) ^ 2
      = ∑ p : Fin n × Fin n, |Δ p.1 p.2| ^ 2 := by rw [Fintype.sum_prod_type]; simp only [sq_abs]
    _ ≤ (∑ p : Fin n × Fin n, |Δ p.1 p.2|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun p _ ↦ abs_nonneg _
    _ = (∑ s : Fin n, ∑ t : Fin n, |Δ s t|) ^ 2 := by rw [Fintype.sum_prod_type]
    _ ≤ (2 * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (sum_abs_whittleTimeCov_sub_trueInnovationCov_le hf₀ n) 2

/-- **Uniform squared Frobenius approximation bound (frequency domain)**:
`‖Σ̃_n - D_n(f₀)‖_F^2 ≤ (2 ∑_{h ≥ 1} h |γ₀(h)|)^2` uniformly for all `n : ℕ`. -/
theorem frobenius_norm_sq_freqTrueCov_sub_whittleDiag_le {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (n : ℕ) :
    ‖freqTrueCov n f₀ - whittleDiag n f₀‖ ^ 2 ≤
      (2 * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) ^ 2 := by
  rw [freqTrueCov_sub_whittleDiag_eq n f₀, frobenius_norm_sq_realDFT_conj, norm_neg]
  exact frobenius_norm_sq_whittleTimeCov_sub_trueInnovationCov_le hf₀ n

/-- Existential uniform squared Frobenius bound for both time- and frequency-domain Whittle
covariance discrepancies. -/
theorem exists_frobenius_norm_sq_cov_diff_le {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖(realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n -
          trueInnovationCov n f₀‖ ^ 2 ≤ C ∧
        ‖freqTrueCov n f₀ - whittleDiag n f₀‖ ^ 2 ≤ C :=
  ⟨_, sq_nonneg _, fun n ↦
    ⟨frobenius_norm_sq_whittleTimeCov_sub_trueInnovationCov_le hf₀ n,
     frobenius_norm_sq_freqTrueCov_sub_whittleDiag_le hf₀ n⟩⟩

end FrobeniusBounds

end CovarianceBounds

/-! ### 3. SPD Gaussian KL Frobenius Bound and Uniform KL Bounds -/

section GaussianKL

open scoped Matrix.Norms.Frobenius

private theorem sub_one_sub_log_le_sq_div {x r_min : ℝ} (hx : 0 < x) (hr : 0 < r_min)
    (hxr : r_min ≤ x) : x - 1 - Real.log x ≤ (x - 1) ^ 2 / r_min := by
  have hlog : -Real.log x ≤ x⁻¹ - 1 := by
    simpa only [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  have hsq : x - 1 + (x⁻¹ - 1) = (x - 1) ^ 2 / x := by field_simp; ring
  exact (by linarith : x - 1 - Real.log x ≤ x - 1 + (x⁻¹ - 1)).trans
    (hsq.symm ▸ div_le_div_of_nonneg_left (sq_nonneg _) hr hxr)

private theorem inv_cfcSqrt_mul_inv_cfcSqrt_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) : (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  have hmul : CFC.sqrt B * (CFC.sqrt B)⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B))
  rw [show B * ((CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹) =
      CFC.sqrt B * (CFC.sqrt B * (CFC.sqrt B)⁻¹) * (CFC.sqrt B)⁻¹ by
    nth_rw 1 [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]; simp only [Matrix.mul_assoc],
    hmul, Matrix.mul_one, hmul]

private theorem trace_transpose_mul_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {K : ℝ}
    (hP : ∀ x : EuclideanSpace ℝ ι, ⟪x, P.toEuclideanLin x⟫ ≤ K * ‖x‖ ^ 2)
    (Y : Matrix ι ι ℝ) : (Yᵀ * P * Y).trace ≤ K * (Yᵀ * Y).trace := by
  let e : ι → EuclideanSpace ℝ ι := fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hdiag : ∀ (W : Matrix ι ι ℝ) (j : ι), W j j = ⟪e j, W.toEuclideanLin (e j)⟫ := fun W j ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [e, hij])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp only [Matrix.trace, Matrix.diag_apply]; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hdiag (Yᵀ * P * Y) j, hdiag (Yᵀ * Y) j]
  have h1 : ⟪e j, (Yᵀ * P * Y).toEuclideanLin (e j)⟫ =
      ⟪Y.toEuclideanLin (e j), P.toEuclideanLin (Y.toEuclideanLin (e j))⟫ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Y.inner_toEuclideanLin_toEuclideanLin P (e j)).symm
  have h2 : ‖Y.toEuclideanLin (e j)‖ ^ 2 = ⟪e j, (Yᵀ * Y).toEuclideanLin (e j)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
      Y.inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι ℝ) (e j)
  rw [h1, ← h2]; exact hP _

private theorem inv_inner_bounds_of_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hB_lo : ∀ i : ι, c₀ ≤ hB.isHermitian.eigenvalues i)
    (hB_hi : ∀ i : ι, hB.isHermitian.eigenvalues i ≤ c₁) (x : EuclideanSpace ℝ ι) :
    c₁⁻¹ * ‖x‖ ^ 2 ≤ ⟪x, B⁻¹.toEuclideanLin x⟫ ∧ ⟪x, B⁻¹.toEuclideanLin x⟫ ≤ c₀⁻¹ * ‖x‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Subsingleton.elim x 0]
  · obtain ⟨i₀, hi₀⟩ := hB.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨i₁, hi₁⟩ := hB.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hmin_ge : c₀ ≤ hB.isHermitian.minEigenvalue := hi₀ ▸ hB_lo i₀
    have hmax_le : hB.isHermitian.maxEigenvalue ≤ c₁ := hi₁ ▸ hB_hi i₁
    have hmax_pos : 0 < hB.isHermitian.maxEigenvalue :=
      (hc₀.trans_le hmin_ge).trans_le hB.isHermitian.minEigenvalue_le_maxEigenvalue
    have hlo := hB.inv.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
    have hhi := hB.inv.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x
    rw [hB.minEigenvalue_inv, RCLike.re_to_real] at hlo
    rw [hB.maxEigenvalue_inv, RCLike.re_to_real] at hhi
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hmax_pos hmax_le) (sq_nonneg _)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ hmin_ge) (sq_nonneg _))⟩

/-- **General SPD Gaussian KL Frobenius bound (real-valued)**: for positive-definite covariance
matrices `A, B` on `ι` with eigenvalues of `A` bounded below by `c₀ > 0` and eigenvalues of `B`
in `[c₀, c₁]`, `(klDiv (multivariateGaussian m A) (multivariateGaussian m B)).toReal ≤`
`(c₁ / (2 c₀^3)) ‖A - B‖_F^2`. -/
theorem toReal_klDiv_multivariateGaussian_same_mean_le_frobenius
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ c₁)
    (hA_lo : ∀ i : ι, c₀ ≤ hA.isHermitian.eigenvalues i)
    (hB_lo : ∀ i : ι, c₀ ≤ hB.isHermitian.eigenvalues i)
    (hB_hi : ∀ i : ι, hB.isHermitian.eigenvalues i ≤ c₁) :
    (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian m A)
      (ProbabilityTheory.multivariateGaussian m B)).toReal ≤
      (c₁ / (2 * c₀ ^ 3)) * ‖A - B‖ ^ 2 := by
  have hc₁_pos : 0 < c₁ := hc₀.trans_le hc₁
  set S : Matrix ι ι ℝ := (CFC.sqrt B)⁻¹; set M : Matrix ι ι ℝ := S * A * S
  have hM_def : M = S * A * S := rfl
  have hS_tr : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    have hsq : (CFC.sqrt B).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
    rw [Matrix.conjTranspose_nonsing_inv, hsq.eq]
  have hSS : S * S = B⁻¹ := inv_cfcSqrt_mul_inv_cfcSqrt_real hB
  have hS_inj : Function.Injective S.mulVec := fun x y hxy ↦ by
    have h1 := congrArg S.mulVec hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSS] at h1
    have h2 := congrArg B.mulVec h1
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit),
      Matrix.one_mulVec, Matrix.one_mulVec] at h2
  have hM : M.PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS_tr] using
      hA.conjTranspose_mul_mul_same hS_inj
  have hdetM : M.det = A.det / B.det := by
    have hdet_sq : (CFC.sqrt B).det * (CFC.sqrt B).det = B.det := by
      rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    rw [hM_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', mul_right_comm, ← mul_inv, hdet_sq, div_eq_mul_inv, mul_comm]
  have hkl_eq : (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian m A)
        (ProbabilityTheory.multivariateGaussian m B)).toReal =
      2⁻¹ * ∑ k : ι, (hM.isHermitian.eigenvalues k - 1 -
        Real.log (hM.isHermitian.eigenvalues k)) := by
    rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_mean m hA hB,
      show Real.log (B.det / A.det) = -∑ k : ι, Real.log (hM.isHermitian.eigenvalues k) by
        rw [show B.det / A.det = M.det⁻¹ by rw [hdetM, inv_div], Real.log_inv,
          hM.isHermitian.det_eq_prod_eigenvalues]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        rw [Real.log_prod fun k _ ↦ (hM.eigenvalues_pos k).ne'],
      show (B⁻¹ * A).trace = ∑ k : ι, hM.isHermitian.eigenvalues k by
        rw [← show M.trace = (B⁻¹ * A).trace by rw [hM_def, Matrix.trace_mul_cycle, hSS],
          hM.isHermitian.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq],
      show (Fintype.card ι : ℝ) = ∑ _k : ι, (1 : ℝ) by simp]
    simp only [Finset.sum_sub_distrib]; ring
  have hM_eig_lo : ∀ k : ι, c₀ / c₁ ≤ hM.isHermitian.eigenvalues k := fun k ↦ by
    set v := hM.isHermitian.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hM.isHermitian.eigenvectorBasis.norm_eq_one k
    have hv_quad : ⟪v, M.toEuclideanLin v⟫ = hM.isHermitian.eigenvalues k := by
      rw [hM.isHermitian.toEuclideanLin_eigenvectorBasis k, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]; rfl
    have hcongr : ⟪v, M.toEuclideanLin v⟫ =
        ⟪S.toEuclideanLin v, A.toEuclideanLin (S.toEuclideanLin v)⟫ := by
      rw [hM_def]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS_tr] using
        (S.inner_toEuclideanLin_toEuclideanLin A v).symm
    have hSnorm : ‖S.toEuclideanLin v‖ ^ 2 = ⟪v, B⁻¹.toEuclideanLin v⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS_tr, hSS, Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
        S.inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι ℝ) v
    have hA_lo_quad : c₀ * ‖S.toEuclideanLin v‖ ^ 2 ≤
        ⟪S.toEuclideanLin v, A.toEuclideanLin (S.toEuclideanLin v)⟫ := by
      let : Nonempty ι := ⟨k⟩
      obtain ⟨i₀, hi₀⟩ := hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      have hlo := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (S.toEuclideanLin v)
      rw [RCLike.re_to_real] at hlo
      exact (mul_le_mul_of_nonneg_right (hi₀ ▸ hA_lo i₀) (sq_nonneg _)).trans hlo
    rw [← hv_quad, hcongr]
    calc c₀ / c₁ = c₀ * (c₁⁻¹ * ‖v‖ ^ 2) := by rw [hv_norm, one_pow, mul_one, div_eq_mul_inv]
      _ ≤ c₀ * ⟪v, B⁻¹.toEuclideanLin v⟫ := mul_le_mul_of_nonneg_left
          (inv_inner_bounds_of_eigenvalues hB hc₀ hB_lo hB_hi v).1 hc₀.le
      _ = c₀ * ‖S.toEuclideanLin v‖ ^ 2 := by rw [hSnorm]
      _ ≤ ⟪S.toEuclideanLin v, A.toEuclideanLin (S.toEuclideanLin v)⟫ := hA_lo_quad
  have hM_sub_norm : ‖M - 1‖ ^ 2 = ∑ k : ι, (hM.isHermitian.eigenvalues k - 1) ^ 2 := by
    have hM1_tr : (M - 1)ᵀ = M - 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (hM.isHermitian.sub Matrix.isHermitian_one).eq]
    rw [frobenius_norm_sq_eq_trace_transpose_mul,
      show (M - 1)ᵀ * (M - 1) = M ^ 2 - 2 • M + 1 by rw [hM1_tr, sq, two_smul]; noncomm_ring,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, nsmul_eq_mul,
      Nat.cast_ofNat, hM.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2,
      hM.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [show ∑ k : ι, hM.isHermitian.eigenvalues k ^ 2 -
          2 * ∑ k : ι, hM.isHermitian.eigenvalues k + (Fintype.card ι : ℝ) =
        ∑ k : ι, (hM.isHermitian.eigenvalues k ^ 2 - 2 * hM.isHermitian.eigenvalues k + 1) by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hM_sub_le : ‖M - 1‖ ^ 2 ≤ c₀⁻¹ ^ 2 * ‖A - B‖ ^ 2 := by
    set E := A - B
    have hM_sub_eq : M - 1 = S * E * S := by
      have hunit : IsUnit (CFC.sqrt B).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
      have hself : S * B * S = 1 := by
        rw [← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg,
          show S * (CFC.sqrt B * CFC.sqrt B) * S = (S * CFC.sqrt B) * (CFC.sqrt B * S) by
            simp only [Matrix.mul_assoc],
          Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      rw [hM_def]; calc S * A * S - 1 = S * A * S - S * B * S := by rw [hself]
        _ = S * (A - B) * S := by noncomm_ring
    have hB_inv_up : ∀ x : EuclideanSpace ℝ ι, ⟪x, B⁻¹.toEuclideanLin x⟫ ≤ c₀⁻¹ * ‖x‖ ^ 2 :=
      fun x ↦ (inv_inner_bounds_of_eigenvalues hB hc₀ hB_lo hB_hi x).2
    have hstep1 : ‖S * E * S‖ ^ 2 ≤ c₀⁻¹ * ((E * S)ᵀ * (E * S)).trace := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul,
        show (S * E * S)ᵀ * (S * E * S) = (E * S)ᵀ * B⁻¹ * (E * S) by
          calc (S * E * S)ᵀ * (S * E * S) = S * Eᵀ * ((S * S) * (E * S)) := by
                rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_tr]
                simp only [Matrix.mul_assoc]
            _ = (E * S)ᵀ * B⁻¹ * (E * S) := by
                rw [hSS, Matrix.transpose_mul, hS_tr]; simp only [Matrix.mul_assoc]]
      exact trace_transpose_mul_mul_le hB_inv_up (E * S)
    have hstep2 : ((E * S)ᵀ * (E * S)).trace = ((Eᵀ)ᵀ * B⁻¹ * Eᵀ).trace := by
      rw [show (E * S)ᵀ * (E * S) = S * (Eᵀ * E) * S by
          rw [Matrix.transpose_mul, hS_tr]; simp only [Matrix.mul_assoc],
        Matrix.trace_mul_cycle, hSS, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (B⁻¹ * Eᵀ) E, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hstep4 : ((Eᵀ)ᵀ * Eᵀ).trace = ‖E‖ ^ 2 := by
      rw [Matrix.transpose_transpose, Matrix.trace_mul_comm E Eᵀ,
        frobenius_norm_sq_eq_trace_transpose_mul]
    rw [hM_sub_eq]
    calc ‖S * E * S‖ ^ 2 ≤ c₀⁻¹ * ((Eᵀ)ᵀ * B⁻¹ * Eᵀ).trace := hstep2 ▸ hstep1
      _ ≤ c₀⁻¹ * (c₀⁻¹ * ((Eᵀ)ᵀ * Eᵀ).trace) :=
          mul_le_mul_of_nonneg_left (trace_transpose_mul_mul_le hB_inv_up Eᵀ) (by positivity)
      _ = c₀⁻¹ ^ 2 * ‖E‖ ^ 2 := by rw [hstep4]; ring
  rw [hkl_eq]
  calc 2⁻¹ * ∑ k : ι, (hM.isHermitian.eigenvalues k - 1 - Real.log (hM.isHermitian.eigenvalues k))
      ≤ 2⁻¹ * ((c₁ / c₀) * ‖M - 1‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ ↦
          sub_one_sub_log_le_sq_div (hM.eigenvalues_pos k) (div_pos hc₀ hc₁_pos)
            (hM_eig_lo k)) |>.trans_eq ?_) (by positivity)
        rw [hM_sub_norm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv, inv_div, mul_comm]
    _ ≤ 2⁻¹ * ((c₁ / c₀) * (c₀⁻¹ ^ 2 * ‖A - B‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM_sub_le (div_nonneg hc₁_pos.le hc₀.le)) (by positivity)
    _ = (c₁ / (2 * c₀ ^ 3)) * ‖A - B‖ ^ 2 := by ring

/-- Extended-nonnegative SPD Gaussian KL Frobenius bound. -/
theorem klDiv_multivariateGaussian_same_mean_le_frobenius
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ c₁)
    (hA_lo : ∀ i : ι, c₀ ≤ hA.isHermitian.eigenvalues i)
    (hB_lo : ∀ i : ι, c₀ ≤ hB.isHermitian.eigenvalues i)
    (hB_hi : ∀ i : ι, hB.isHermitian.eigenvalues i ≤ c₁) :
    InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian m A)
      (ProbabilityTheory.multivariateGaussian m B) ≤
      ENNReal.ofReal ((c₁ / (2 * c₀ ^ 3)) * ‖A - B‖ ^ 2) := by
  rw [← ENNReal.ofReal_toReal (InformationTheory.klDiv_multivariateGaussian_ne_top hA hB)]
  exact ENNReal.ofReal_le_ofReal
    (toReal_klDiv_multivariateGaussian_same_mean_le_frobenius m hA hB hc₀ hc₁ hA_lo hB_lo hB_hi)

/-- `minEigenvalue`/`maxEigenvalue` specialization of the SPD Gaussian KL Frobenius bound for
nonempty index types `ι`. -/
theorem klDiv_multivariateGaussian_same_mean_le_frobenius_minMax
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hA_lo : c₀ ≤ hA.isHermitian.minEigenvalue)
    (hB_lo : c₀ ≤ hB.isHermitian.minEigenvalue)
    (hB_hi : hB.isHermitian.maxEigenvalue ≤ c₁) :
    InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian m A)
      (ProbabilityTheory.multivariateGaussian m B) ≤
      ENNReal.ofReal ((c₁ / (2 * c₀ ^ 3)) * ‖A - B‖ ^ 2) :=
  klDiv_multivariateGaussian_same_mean_le_frobenius m hA hB hc₀
    (hB_lo.trans (hB.isHermitian.minEigenvalue_le_maxEigenvalue.trans hB_hi))
    (fun i ↦ hA_lo.trans (hA.isHermitian.minEigenvalue_le_eigenvalues i))
    (fun i ↦ hB_lo.trans (hB.isHermitian.minEigenvalue_le_eigenvalues i))
    (fun i ↦ (hB.isHermitian.eigenvalues_le_maxEigenvalue i).trans hB_hi)

end GaussianKL

section UniformWhittleKL

open scoped Matrix.Norms.Frobenius

/-- Time-domain Whittle covariance matrix `F_nᵀ D_n(f) F_n` is positive definite whenever `f > 0`
on `[0, π]`. -/
theorem whittleTimeCov_posDef (n : ℕ) {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) :
    ((realDFTMatrix n)ᵀ * whittleDiag n f * realDFTMatrix n).PosDef := by
  have hF_inj : Function.Injective (realDFTMatrix n).mulVec := fun x y hxy ↦ by
    have h1 := congrArg (realDFTMatrix n)ᵀ.mulVec hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transpose_mul_realDFTMatrix,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (whittleDiag_posDef n hf).conjTranspose_mul_mul_same hF_inj

private theorem whittleTimeCov_eigenvalues_bounds {n : ℕ} [NeZero n] {f : SpecFun}
    {m M : ℝ} (hm : ∀ ω : SpecDom, m ≤ f ω) (hM : ∀ ω : SpecDom, f ω ≤ M)
    (hW : ((realDFTMatrix n)ᵀ * whittleDiag n f * realDFTMatrix n).IsHermitian)
    (i : Fin n) : 2 * Real.pi * m ≤ hW.eigenvalues i ∧ hW.eigenvalues i ≤ 2 * Real.pi * M := by
  set v := hW.eigenvectorBasis i; have hv_norm : ‖v‖ = 1 := hW.eigenvectorBasis.norm_eq_one i
  have hv_quad : ⟪v, ((realDFTMatrix n)ᵀ * whittleDiag n f * realDFTMatrix n).toEuclideanLin v⟫ =
      hW.eigenvalues i := by
    rw [hW.toEuclideanLin_eigenvectorBasis i, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hv_norm, one_pow, mul_one]; rfl
  have hcongr : ⟪v, ((realDFTMatrix n)ᵀ * whittleDiag n f * realDFTMatrix n).toEuclideanLin v⟫ =
      ⟪freqObs v, (whittleDiag n f).toEuclideanLin (freqObs v)⟫ := by
    rw [freqObs_apply]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((realDFTMatrix n).inner_toEuclideanLin_toEuclideanLin (whittleDiag n f) v).symm
  have hlo := (isHermitian_whittleDiag n f).minEigenvalue_mul_norm_sq_le_re_inner (freqObs v)
  have hhi := (isHermitian_whittleDiag n f).re_inner_le_maxEigenvalue_mul_norm_sq (freqObs v)
  rw [RCLike.re_to_real, norm_freqObs v, hv_norm, one_pow, mul_one, ← hcongr, hv_quad] at hlo hhi
  exact ⟨(le_minEigenvalue_whittleDiag hm).trans hlo, hhi.trans (maxEigenvalue_whittleDiag_le hM)⟩

/-- **Uniform KL divergence bound in both directions**: under `IsSpectralModelAssump f₀ a`, there
exists `M ≥ 0` independent of `(n, r, X, θ₀)` such that both
`klDiv (trueObsLaw X θ₀ f₀) (whittleLinearLaw X θ₀ f₀) ≤ ENNReal.ofReal M` and
`klDiv (whittleLinearLaw X θ₀ f₀) (trueObsLaw X θ₀ f₀) ≤ ENNReal.ofReal M`. -/
theorem exists_nonneg_klDiv_trueObsLaw_whittleLinearLaw_le {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n r : ℕ) (X : Matrix (Fin n) (Fin r) ℝ)
        (θ₀ : EuclideanSpace ℝ (Fin r)),
      InformationTheory.klDiv (trueObsLaw X θ₀ f₀) (whittleLinearLaw X θ₀ f₀) ≤
          ENNReal.ofReal M ∧
        InformationTheory.klDiv (whittleLinearLaw X θ₀ f₀) (trueObsLaw X θ₀ f₀) ≤
          ENNReal.ofReal M := by
  obtain ⟨⟨m, M₀, hm_pos, hmM⟩, _, _, _⟩ := isSpectralModelAssump_iff.mp hf₀
  set c₀ : ℝ := 2 * Real.pi * m; set c₁ : ℝ := 2 * Real.pi * M₀
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀₁ : c₀ ≤ c₁ := mul_le_mul_of_nonneg_left
    ((hmM zeroSpecDom).1.trans (hmM zeroSpecDom).2) (by positivity)
  have hc₁_nn : 0 ≤ c₁ := hc₀_pos.le.trans hc₀₁
  set C_F : ℝ := (2 * ∑' h : ℕ, |specAutocov f₀ (h : ℤ)| * (h : ℝ)) ^ 2
  refine ⟨(c₁ / (2 * c₀ ^ 3)) * C_F, mul_nonneg (by positivity) (sq_nonneg _), fun n r X θ₀ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hlaw0 : trueObsLaw X θ₀ f₀ = whittleLinearLaw X θ₀ f₀ := by
      rw [trueObsLaw_def, whittleLinearLaw_def, Subsingleton.elim (trueInnovationCov 0 f₀) _]
    have : IsProbabilityMeasure (whittleLinearLaw X θ₀ f₀) :=
      whittleLinearLaw_def X θ₀ f₀ ▸ inferInstance
    rw [hlaw0, InformationTheory.klDiv_self]; exact ⟨zero_le, zero_le⟩
  · have : NeZero n := ⟨hn.ne'⟩
    have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hm_pos.trans_le (hmM ω).1
    have hS_pd := posDef_trueInnovationCov n hf₀_pos
    have hW_pd := whittleTimeCov_posDef n hf₀_pos
    have hS_lo : ∀ i : Fin n, c₀ ≤ hS_pd.isHermitian.eigenvalues i := fun i ↦
      (le_minEigenvalue_trueInnovationCov fun ω ↦ (hmM ω).1).trans
        (hS_pd.isHermitian.minEigenvalue_le_eigenvalues i)
    have hS_hi : ∀ i : Fin n, hS_pd.isHermitian.eigenvalues i ≤ c₁ := fun i ↦
      (hS_pd.isHermitian.eigenvalues_le_maxEigenvalue i).trans
        (maxEigenvalue_trueInnovationCov_le fun ω ↦ (hmM ω).2)
    have hW_lo : ∀ i : Fin n, c₀ ≤ hW_pd.isHermitian.eigenvalues i := fun i ↦
      (whittleTimeCov_eigenvalues_bounds (fun ω ↦ (hmM ω).1) (fun ω ↦ (hmM ω).2)
        hW_pd.isHermitian i).1
    have hW_hi : ∀ i : Fin n, hW_pd.isHermitian.eigenvalues i ≤ c₁ := fun i ↦
      (whittleTimeCov_eigenvalues_bounds (fun ω ↦ (hmM ω).1) (fun ω ↦ (hmM ω).2)
        hW_pd.isHermitian i).2
    have hF_bd := frobenius_norm_sq_whittleTimeCov_sub_trueInnovationCov_le hf₀ n
    have hF_bd' : ‖trueInnovationCov n f₀ -
        (realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n‖ ^ 2 ≤ C_F := by
      rwa [norm_sub_rev]
    rw [trueObsLaw_def, whittleLinearLaw_def]
    exact ⟨(klDiv_multivariateGaussian_same_mean_le_frobenius (X.toEuclideanLin θ₀)
        hS_pd hW_pd hc₀_pos hc₀₁ hS_lo hW_lo hW_hi).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hF_bd' (by positivity))),
      (klDiv_multivariateGaussian_same_mean_le_frobenius (X.toEuclideanLin θ₀)
        hW_pd hS_pd hc₀_pos hc₀₁ hW_lo hS_lo hS_hi).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hF_bd (by positivity)))⟩

end UniformWhittleKL

/-! ### 4. KL-to-Contiguity and Mutual Contiguity of `P₀ⁿ` and `P_Wⁿ` -/

section Contiguity

private theorem neg_log_two_le_mul_log_add_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    -Real.log 2 ≤ u * Real.log u + (1 - u) * Real.log (1 - u) := by
  have hmul_log : ∀ t : ℝ, 0 ≤ t → t - 1 ≤ t * Real.log t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      rw [Real.log_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv ht_pos.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ ht_pos.ne'] at hmul; linarith
  have h1 := hmul_log (2 * u) (by positivity); have h2 := hmul_log (2 * (1 - u)) (by linarith)
  have hl1 : 2 * u * Real.log (2 * u) = 2 * u * Real.log 2 + 2 * (u * Real.log u) := by
    rcases hu0.eq_or_lt with rfl | hu_pos
    · simp
    · rw [Real.log_mul two_ne_zero hu_pos.ne']; ring
  have hl2 : 2 * (1 - u) * Real.log (2 * (1 - u)) =
      2 * (1 - u) * Real.log 2 + 2 * ((1 - u) * Real.log (1 - u)) := by
    rcases (sub_nonneg.mpr hu1).eq_or_lt with h1u | h1u_pos
    · rw [← h1u]; simp
    · rw [Real.log_mul two_ne_zero h1u_pos.ne']; ring
  linarith

/-- **Bounded KL implies contiguity**: if probability measure families `P, Q` satisfy
`∀ᶠ n in atTop, klDiv (P n) (Q n) ≤ ENNReal.ofReal M` with `0 ≤ M`, then
`IsContiguous atTop P Q`. -/
theorem isContiguous_of_klDiv_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P Q : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    {M : ℝ} (hM : 0 ≤ M)
    (hkl : ∀ᶠ n in atTop, InformationTheory.klDiv (P n) (Q n) ≤ ENNReal.ofReal M) :
    IsContiguous atTop P Q := by
  rw [isContiguous_iff_tendsto_measureReal]
  intro A hA hQ; rw [Metric.tendsto_atTop] at hQ ⊢; intro ε hε
  set δ : ℝ := min (1 / 2) (Real.exp (-(M + Real.log 2) / ε) / 2)
  obtain ⟨N₁, hN₁⟩ := hQ δ (lt_min (by norm_num) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hkl
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hQn_lt : (Q n).real (A n) < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using
      hN₁ n (le_of_max_le_left hn)
  set p : ℝ := (P n).real (A n); set q : ℝ := (Q n).real (A n)
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  let pU : unitInterval := ⟨p, hp0, hp1⟩; let qU : unitInterval := ⟨q, hq0, hq1⟩
  have hbin : InformationTheory.binaryKL pU qU ≤ ENNReal.ofReal M :=
    (InformationTheory.binaryKL_measureReal_le_klDiv (P n) (Q n) (hA n)).trans
      (hN₂ n (le_of_max_le_right hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp0]
  rcases hq0.eq_or_lt with hq_eq | hq_pos
  · rw [show qU = 0 from Subtype.ext hq_eq.symm, InformationTheory.binaryKL_zero_right] at hbin
    have hpU0 : pU = 0 := by
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hbin
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hbin)
    rw [show p = 0 from congrArg Subtype.val hpU0]; exact hε
  · have hq_lt1 : q < 1 := by
      linarith [min_le_left (1 / 2) (Real.exp (-(M + Real.log 2) / ε) / 2)]
    rw [InformationTheory.binaryKL_of_pos_of_lt_one pU hq_pos hq_lt1,
      ENNReal.ofReal_le_ofReal_iff hM] at hbin
    have hlog_p : p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
      rcases hp0.eq_or_lt with hp_eq | hp_pos
      · rw [← hp_eq]; simp
      · rw [Real.log_div hp_pos.ne' hq_pos.ne', mul_sub]
    have hlog_1p : (1 - p) * Real.log ((1 - p) / (1 - q)) =
        (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
      rcases (sub_nonneg.mpr hp1).eq_or_lt with h1p | h1p_pos
      · rw [← h1p]; simp
      · rw [Real.log_div h1p_pos.ne' (sub_pos.mpr hq_lt1).ne', mul_sub]
    have h1q_nonpos : (1 - p) * Real.log (1 - q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1)
        (Real.log_nonpos (sub_nonneg.mpr hq1) (by linarith))
    have hent := neg_log_two_le_mul_log_add_one_sub hp0 hp1
    change p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ M at hbin
    rw [hlog_p, hlog_1p] at hbin
    have hmul_neg_log : p * (-Real.log q) ≤ M + Real.log 2 := by linarith
    have hq_exp : q < Real.exp (-(M + Real.log 2) / ε) := by
      have h1 : q < Real.exp (-(M + Real.log 2) / ε) / 2 := hQn_lt.trans_le (min_le_right _ _)
      linarith [Real.exp_pos (-(M + Real.log 2) / ε)]
    have hlog_lt := (Real.log_lt_iff_lt_exp hq_pos).mpr hq_exp
    have hneg_log_gt : (M + Real.log 2) / ε < -Real.log q := by rw [neg_div] at hlog_lt; linarith
    have hneg_log_pos : 0 < -Real.log q := by
      have : 0 ≤ (M + Real.log 2) / ε :=
        div_nonneg (add_nonneg hM (Real.log_nonneg (by norm_num))) hε.le
      linarith
    exact ((le_div_iff₀ hneg_log_pos).mpr hmul_neg_log).trans_lt (by
      rw [div_lt_iff₀ hneg_log_pos]; have := (div_lt_iff₀ hε).mp hneg_log_gt; linarith)

/-- **Symmetric bounded-KL criterion for mutual contiguity**. -/
theorem isMutuallyContiguous_of_klDiv_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P Q : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    {M : ℝ} (hM : 0 ≤ M)
    (hklPQ : ∀ᶠ n in atTop, InformationTheory.klDiv (P n) (Q n) ≤ ENNReal.ofReal M)
    (hklQP : ∀ᶠ n in atTop, InformationTheory.klDiv (Q n) (P n) ≤ ENNReal.ofReal M) :
    IsMutuallyContiguous atTop P Q :=
  ⟨isContiguous_of_klDiv_le hM hklQP, isContiguous_of_klDiv_le hM hklPQ⟩

/-- **Mutual contiguity of exact stationary Gaussian law `P₀ⁿ` and Whittle likelihood `P_{W;0}ⁿ`**
(Choudhuri–Ghosal–Roy 2004b, `BvM.tex` L172, L225, L708) under `IsSpectralModelAssump f₀ a`. -/
theorem isMutuallyContiguous_trueObsLaw_whittleLinearLaw
    {f₀ : SpecFun} {a : ℝ} (hf₀ : IsSpectralModelAssump f₀ a)
    (r : ℕ) (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r)) :
    IsMutuallyContiguous atTop
      (fun n ↦ trueObsLaw (X n) θ₀ f₀) (fun n ↦ whittleLinearLaw (X n) θ₀ f₀) := by
  have : ∀ n, IsProbabilityMeasure (trueObsLaw (X n) θ₀ f₀) := fun n ↦
    trueObsLaw_def (X n) θ₀ f₀ ▸ inferInstance
  have : ∀ n, IsProbabilityMeasure (whittleLinearLaw (X n) θ₀ f₀) := fun n ↦
    whittleLinearLaw_def (X n) θ₀ f₀ ▸ inferInstance
  obtain ⟨M, hM, hkl⟩ := exists_nonneg_klDiv_trueObsLaw_whittleLinearLaw_le hf₀
  exact isMutuallyContiguous_of_klDiv_le hM
    (Eventually.of_forall fun n ↦ (hkl n r (X n) θ₀).1)
    (Eventually.of_forall fun n ↦ (hkl n r (X n) θ₀).2)

/-- Outer-probability transfer of convergence to `0` across contiguous finite measure families for
arbitrary (possibly non-measurable) event sequences `E : (n : ℕ) → Set (Ω n)`. -/
theorem tendsto_measureReal_of_isContiguous_outer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Q P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] [∀ n, IsFiniteMeasure (Q n)]
    (hQP : IsContiguous atTop Q P) (E : (n : ℕ) → Set (Ω n))
    (hP : Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Q n).real (E n)) atTop (𝓝 0) := by
  let B : (n : ℕ) → Set (Ω n) := fun n ↦ toMeasurable (P n) (E n)
  have hPB : Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 0) :=
    hP.congr fun n ↦ by simp [B, measureReal_def, measure_toMeasurable]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hQP.tendsto_measureReal (fun _ ↦ measurableSet_toMeasurable _ _) hPB)
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (subset_toMeasurable (P n) _))

/-- Equivalence of convergence in `P₀ⁿ`-probability and in `P_{W;0}ⁿ`-probability for arbitrary
event sequences under `IsSpectralModelAssump f₀ a`. -/
theorem tendsto_trueObsLaw_iff_tendsto_whittleLinearLaw
    {f₀ : SpecFun} {a : ℝ} (hf₀ : IsSpectralModelAssump f₀ a)
    {r : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r))
    (E : (n : ℕ) → Set (EuclideanSpace ℝ (Fin n))) :
    Tendsto (fun n ↦ (trueObsLaw (X n) θ₀ f₀).real (E n)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (whittleLinearLaw (X n) θ₀ f₀).real (E n)) atTop (𝓝 0) := by
  have : ∀ n, IsProbabilityMeasure (trueObsLaw (X n) θ₀ f₀) := fun n ↦
    trueObsLaw_def (X n) θ₀ f₀ ▸ inferInstance
  have : ∀ n, IsProbabilityMeasure (whittleLinearLaw (X n) θ₀ f₀) := fun n ↦
    whittleLinearLaw_def (X n) θ₀ f₀ ▸ inferInstance
  obtain ⟨hWP, hPW⟩ := isMutuallyContiguous_iff.mp
    (isMutuallyContiguous_trueObsLaw_whittleLinearLaw hf₀ r X θ₀)
  exact ⟨tendsto_measureReal_of_isContiguous_outer hWP E,
    tendsto_measureReal_of_isContiguous_outer hPW E⟩

/-- Transfer of convergence in probability from Whittle law `P_{W;0}ⁿ` to exact observation law
`P₀ⁿ` under `IsSpectralModelAssump f₀ a`. -/
theorem tendsto_trueObsLaw_of_tendsto_whittleLinearLaw
    {f₀ : SpecFun} {a : ℝ} (hf₀ : IsSpectralModelAssump f₀ a)
    {r : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r))
    (E : (n : ℕ) → Set (EuclideanSpace ℝ (Fin n)))
    (hW : Tendsto (fun n ↦ (whittleLinearLaw (X n) θ₀ f₀).real (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (trueObsLaw (X n) θ₀ f₀).real (E n)) atTop (𝓝 0) :=
  (tendsto_trueObsLaw_iff_tendsto_whittleLinearLaw hf₀ X θ₀ E).mpr hW

/-- Transfer of convergence in probability from exact observation law `P₀ⁿ` to Whittle law
`P_{W;0}ⁿ` under `IsSpectralModelAssump f₀ a`. -/
theorem tendsto_whittleLinearLaw_of_tendsto_trueObsLaw
    {f₀ : SpecFun} {a : ℝ} (hf₀ : IsSpectralModelAssump f₀ a)
    {r : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r))
    (E : (n : ℕ) → Set (EuclideanSpace ℝ (Fin n)))
    (hP : Tendsto (fun n ↦ (trueObsLaw (X n) θ₀ f₀).real (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (whittleLinearLaw (X n) θ₀ f₀).real (E n)) atTop (𝓝 0) :=
  (tendsto_trueObsLaw_iff_tendsto_whittleLinearLaw hf₀ X θ₀ E).mp hP

end Contiguity

end Papers.arxiv_2409_16207

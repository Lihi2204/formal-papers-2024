/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Karine Fouchet, Rachid
   Zarouf, "On the Fourier coefficients of powers of a finite Blaschke product",
   arXiv:2401.17520 (v1), https://arxiv.org/abs/2401.17520. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2401_17520.Defs

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lower Bound on the $\ell^\infty$-Norm of Fourier Coefficients of Blaschke Powers

Establishes the lower bound $\|\widehat{B^n}\|_{\ell^\infty} \gtrsim n^{-1/N}$ for every finite
Blaschke product $B$ with at least one nonzero zero in $\mathbb{D}$, where $N \ge 3$ is the maximal
order of vanishing of $\psi_B''$ plus two (`blaschkeMaxOrder`).

## Main declarations

* `Papers.arxiv_2401_17520.blaschkeFourierLinfty_lower_bound`: for any finite Blaschke product
  associated to $\sigma : \mathrm{Fin}\, m \to \mathbb{C}$ with $\sigma_j \in \mathbb{D}$ and at
  least one $\sigma_j \ne 0$, there exists $c > 0$ such that
  $c \cdot n^{-1 / \mathrm{blaschkeMaxOrder}(\sigma)} \le \|\widehat{B^n}\|_{\ell^\infty}$ for
  all $n \ge 1$.

## Source correspondence

Corresponds to `main.tex`:
- Section 4 (lines 659–943, lower bound half of Theorem 1):
  `Papers.arxiv_2401_17520.blaschkeFourierLinfty_lower_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2401_17520

/-! ### Section 1: Analytic, Taylor, and Vandermonde Building Blocks -/

private def blaschkeOsc {m : ℕ} (σ : Fin m → ℂ) (n k : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((n : ℝ) * blaschkeArg σ θ - (k : ℝ) * θ : ℝ) : ℂ))

private lemma tendsto_natCast_rpow_neg_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

private lemma contDiff_iteratedDeriv2_blaschkeArg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 (blaschkeArg σ)) :=
  contDiff_of_differentiable_iteratedDeriv fun k _ ↦ by
    have heq : iteratedDeriv k (iteratedDeriv 2 (blaschkeArg σ)) =
        iteratedDeriv (k + 2) (blaschkeArg σ) := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate]
    rw [heq]
    exact (contDiff_blaschkeArg hσ).differentiable_iteratedDeriv (k + 2) (WithTop.coe_lt_top _)

private lemma continuous_blaschkeArg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) : Continuous (blaschkeArg σ) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_blaschkeArg hσ θ).continuousAt

private lemma continuous_blaschkeOsc {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (n k : ℕ) : Continuous (blaschkeOsc σ n k) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_blaschkeArg hσ)).sub
      (continuous_const.mul continuous_id))))

private lemma iteratedDerivWithin_uIcc_eq {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x₀ x : ℝ} (hx : x₀ ≠ x) (k : ℕ) :
    iteratedDerivWithin k f (uIcc x₀ x) x₀ = iteratedDeriv k f x₀ := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hx)
      (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) left_mem_uIcc]

private lemma norm_sub_taylorSum_le {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {a b M : ℝ}
    {K : ℕ} (hM : ∀ y ∈ Icc a b, |iteratedDeriv (K + 1) f y| ≤ M)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) :
    |f x - ∑ k ∈ Finset.range (K + 1),
        (k ! : ℝ)⁻¹ * (x - x₀) ^ k * iteratedDeriv k f x₀| ≤
      M / ((K + 1)! : ℝ) * |x - x₀| ^ (K + 1) := by
  rcases eq_or_ne x₀ x with rfl | hne
  · simp only [sub_self, zero_pow (Nat.succ_ne_zero K), mul_zero, abs_zero]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀)
    have h0 : ∑ k ∈ Finset.range (K + 1),
        (k ! : ℝ)⁻¹ * (0 : ℝ) ^ k * iteratedDeriv k f x₀ = f x₀ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [zero_pow hk]
      · simp
    simp [h0]
  · obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := K) hne
      (hf.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    have hx'_mem : x' ∈ Icc a b := (uIcc_subset_Icc hx₀ hx) (uIoo_subset_uIcc_self hx')
    have hpoly : taylorWithinEval f K (uIcc x₀ x) x₀ x =
        ∑ k ∈ Finset.range (K + 1),
          (k ! : ℝ)⁻¹ * (x - x₀) ^ k * iteratedDeriv k f x₀ := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul, iteratedDerivWithin_uIcc_eq hf hne k]
    rw [← hpoly, hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hfact_pos : (0 : ℝ) < ((K + 1)! : ℝ) := by positivity
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc |iteratedDeriv (K + 1) f x'| * |x - x₀| ^ (K + 1) * ((K + 1)! : ℝ)⁻¹
        ≤ M * |x - x₀| ^ (K + 1) * ((K + 1)! : ℝ)⁻¹ := by
          gcongr; exact hM x' hx'_mem
      _ = M * ((K + 1)! : ℝ)⁻¹ * |x - x₀| ^ (K + 1) := by ring

private lemma taylor_order_n_bound {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {a b M x₀ : ℝ}
    {N : ℕ} (hN : 2 ≤ N) (hvan : ∀ r, 2 ≤ r → r < N → iteratedDeriv r f x₀ = 0)
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv (N + 1) f y| ≤ M)
    (hx₀ : x₀ ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) :
    |f x - (f x₀ + (x - x₀) * deriv f x₀ +
        iteratedDeriv N f x₀ / (N ! : ℝ) * (x - x₀) ^ N)| ≤
      M / ((N + 1)! : ℝ) * |x - x₀| ^ (N + 1) := by
  have hsum : ∑ k ∈ Finset.range (N + 1),
      (k ! : ℝ)⁻¹ * (x - x₀) ^ k * iteratedDeriv k f x₀ =
      f x₀ + (x - x₀) * deriv f x₀ +
        iteratedDeriv N f x₀ / (N ! : ℝ) * (x - x₀) ^ N := by
    have hmid : ∑ k ∈ Finset.range (N - 1),
        (((k + 1)! : ℝ)⁻¹ * (x - x₀) ^ (k + 1) * iteratedDeriv (k + 1) f x₀) =
        (x - x₀) * deriv f x₀ := by
      have hN2 : N - 1 = (N - 2) + 1 := by omega
      have hrest : ∑ k ∈ Finset.range (N - 2),
          (((k + 1 + 1)! : ℝ)⁻¹ * (x - x₀) ^ (k + 1 + 1) *
            iteratedDeriv (k + 1 + 1) f x₀) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          rw [hvan (k + 2) (by omega) (by omega), mul_zero]
      rw [hN2, Finset.sum_range_succ', hrest, zero_add]
      simp [iteratedDeriv_one, mul_comm]
    have hsplit : ∑ k ∈ Finset.range N,
        (k ! : ℝ)⁻¹ * (x - x₀) ^ k * iteratedDeriv k f x₀ =
        f x₀ + ∑ k ∈ Finset.range (N - 1),
          (((k + 1)! : ℝ)⁻¹ * (x - x₀) ^ (k + 1) * iteratedDeriv (k + 1) f x₀) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, Finset.sum_range_succ']
      simp [add_comm]
    rw [Finset.sum_range_succ, hsplit, hmid]; ring
  rw [← hsum]
  exact norm_sub_taylorSum_le hf hM hx₀ hx

private lemma taylor_order_zero_vanishing_bound {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {a b M x₀ : ℝ} {K : ℕ} (hvan : ∀ r, r < K → iteratedDeriv r f x₀ = 0)
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv (K + 1) f y| ≤ M)
    (hx₀ : x₀ ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) :
    |f x - iteratedDeriv K f x₀ / (K ! : ℝ) * (x - x₀) ^ K| ≤
      M / ((K + 1)! : ℝ) * |x - x₀| ^ (K + 1) := by
  have hsum : ∑ k ∈ Finset.range (K + 1),
      (k ! : ℝ)⁻¹ * (x - x₀) ^ k * iteratedDeriv k f x₀ =
      iteratedDeriv K f x₀ / (K ! : ℝ) * (x - x₀) ^ K := by
    rw [Finset.sum_range_succ]
    have h0 : ∑ k ∈ Finset.range K,
        (k ! : ℝ)⁻¹ * (x - x₀) ^ k * iteratedDeriv k f x₀ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hvan k (Finset.mem_range.mp hk), mul_zero]
    rw [h0, zero_add]; ring
  rw [← hsum]
  exact norm_sub_taylorSum_le hf hM hx₀ hx

open scoped Matrix in
private lemma vandermonde_max_lower_bound {D : ℕ} (hD : 0 < D) {v : Fin D → ℂ}
    (hv : Function.Injective v) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Fin D → ℂ,
      ∃ d : Fin D, ‖u ⟨0, hD⟩‖ ≤ C * ‖∑ j : Fin D, v j ^ d.val * u j‖ := by
  let V : Matrix (Fin D) (Fin D) ℂ := (Matrix.vandermonde v)ᵀ
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdet)
  let j₀ : Fin D := ⟨0, hD⟩
  let C : ℝ := max 1 (∑ d : Fin D, ‖V⁻¹ j₀ d‖)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u ↦ ?_⟩
  obtain ⟨d₀, _, hd₀⟩ := Finset.univ.exists_max_image
    (fun d : Fin D ↦ ‖∑ j : Fin D, v j ^ d.val * u j‖) ⟨j₀, Finset.mem_univ _⟩
  refine ⟨d₀, ?_⟩
  have hu0 : u j₀ = ∑ d : Fin D, V⁻¹ j₀ d * (V *ᵥ u) d := by
    conv_lhs => rw [show u = V⁻¹ *ᵥ (V *ᵥ u) by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]]
    simp [Matrix.mulVec, dotProduct]
  have hmul : ∀ d : Fin D, (V *ᵥ u) d = ∑ j : Fin D, v j ^ d.val * u j := fun d ↦ by
    simp [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  calc ‖u j₀‖ = ‖∑ d : Fin D, V⁻¹ j₀ d * (V *ᵥ u) d‖ := by rw [hu0]
    _ ≤ ∑ d : Fin D, ‖V⁻¹ j₀ d * (V *ᵥ u) d‖ := norm_sum_le _ _
    _ = ∑ d : Fin D, ‖V⁻¹ j₀ d‖ * ‖∑ j : Fin D, v j ^ d.val * u j‖ :=
        Finset.sum_congr rfl fun d _ ↦ by rw [norm_mul, hmul d]
    _ ≤ ∑ d : Fin D, ‖V⁻¹ j₀ d‖ * ‖∑ j : Fin D, v j ^ d₀.val * u j‖ :=
        Finset.sum_le_sum fun d _ ↦
          mul_le_mul_of_nonneg_left (hd₀ d (Finset.mem_univ d)) (norm_nonneg _)
    _ = (∑ d : Fin D, ‖V⁻¹ j₀ d‖) * ‖∑ j : Fin D, v j ^ d₀.val * u j‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖∑ j : Fin D, v j ^ d₀.val * u j‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-! ### Section 2: Oscillatory Gamma Main Term and Step 1 -/

private def gammaMainTerm (N : ℕ) (c : ℝ) : ℂ :=
  if Even N then
    if 0 < c then
      ((2 / (N : ℝ) * |c| ^ (-(1 : ℝ) / N) * Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / (2 * N) : ℝ) : ℂ))
    else
      ((2 / (N : ℝ) * |c| ^ (-(1 : ℝ) / N) * Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((Real.pi / (2 * N) : ℝ) : ℂ)))
  else
    ((2 / (N : ℝ) * |c| ^ (-(1 : ℝ) / N) * Real.cos (Real.pi / (2 * N)) *
      Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ)

private lemma norm_gammaMainTerm_pos {N : ℕ} (hN : 3 ≤ N) {c : ℝ} (hc : c ≠ 0) :
    0 < ‖gammaMainTerm N c‖ := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hgam : 0 < Real.Gamma ((1 : ℝ) / N) := Real.Gamma_pos_of_pos (div_pos one_pos hNpos)
  have hcabs : 0 < |c| ^ (-(1 : ℝ) / N) := Real.rpow_pos_of_pos (abs_pos.mpr hc) _
  have hmag : 0 < 2 / (N : ℝ) * |c| ^ (-(1 : ℝ) / N) * Real.Gamma ((1 : ℝ) / N) :=
    mul_pos (mul_pos (div_pos two_pos hNpos) hcabs) hgam
  by_cases hEven : Even N
  · by_cases hpos : 0 < c
    · simp only [gammaMainTerm, hEven, ↓reduceIte, hpos]
      have hexp : ‖Complex.exp (Complex.I * ((Real.pi / (2 * N) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hmag.le]
      exact hmag
    · simp only [gammaMainTerm, hEven, ↓reduceIte, hpos]
      have hexp : ‖Complex.exp (-(Complex.I * ((Real.pi / (2 * N) : ℝ) : ℂ)))‖ = 1 := by
        rw [show -(Complex.I * ((Real.pi / (2 * N) : ℝ) : ℂ)) =
          ((-(Real.pi / (2 * N)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hmag.le]
      exact hmag
  · simp only [gammaMainTerm, hEven, ↓reduceIte, Complex.norm_real]
    have hcos_pos : 0 < Real.cos (Real.pi / (2 * N)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have hpi_pos : 0 < Real.pi / (2 * (N : ℝ)) :=
          div_pos Real.pi_pos (mul_pos zero_lt_two hNpos)
        linarith [Real.pi_pos]
      · have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
        exact (div_lt_div_iff_of_pos_left Real.pi_pos
          (mul_pos zero_lt_two hNpos) zero_lt_two).mpr (by linarith)
    have hval : 0 < 2 / (N : ℝ) * |c| ^ (-(1 : ℝ) / N) * Real.cos (Real.pi / (2 * N)) *
        Real.Gamma ((1 : ℝ) / N) :=
      mul_pos (mul_pos (mul_pos (div_pos two_pos hNpos) hcabs) hcos_pos) hgam
    rwa [Real.norm_of_nonneg hval.le]

private lemma gammaMainTerm_mul_pos {N : ℕ} {n : ℝ} (hn : 0 < n) (c : ℝ) :
    gammaMainTerm N (n * c) = ((n ^ (-(1 : ℝ) / N) : ℝ) : ℂ) * gammaMainTerm N c := by
  have hrpow : |n * c| ^ (-(1 : ℝ) / N) = n ^ (-(1 : ℝ) / N) * |c| ^ (-(1 : ℝ) / N) := by
    rw [abs_mul, abs_of_pos hn, Real.mul_rpow hn.le (abs_nonneg c)]
  by_cases hEven : Even N
  · by_cases hc : 0 < c
    · have hnc : 0 < n * c := mul_pos hn hc
      simp only [gammaMainTerm, hEven, ↓reduceIte, hc, hnc, hrpow]; push_cast; ring
    · have hnc : ¬ (0 < n * c) := fun h ↦ hc (pos_of_mul_pos_right h hn.le)
      simp only [gammaMainTerm, hEven, ↓reduceIte, hc, hnc, hrpow]; push_cast; ring
  · simp only [gammaMainTerm, hEven, ↓reduceIte, hrpow]; push_cast; ring

private lemma norm_integral_Icc_exp_I_mul_pow_sub_gammaMainTerm_le {N : ℕ} (hN : 3 ≤ N)
    {c ε : ℝ} (hc : c ≠ 0) (hε : 0 < ε) :
    ‖(∫ t in (-ε)..ε, Complex.exp (Complex.I * ((c * t ^ N : ℝ) : ℂ))) -
        gammaMainTerm N c‖ ≤
      (4 / (N : ℝ)) * |c| ^ (-(1 : ℝ) / N) * (|c| * ε ^ N) ^ ((1 : ℝ) / N - 1) := by
  have hN2 : 2 ≤ N := by omega
  rcases Nat.even_or_odd N with hEven | hOdd
  · rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · have hnot : ¬ (0 < c) := not_lt.mpr hcneg.le
      simp only [gammaMainTerm, hEven, ↓reduceIte, hnot]
      exact Complex.norm_integral_Icc_exp_I_mul_pow_even_neg_sub_le hN2 hEven hcneg hε
    · simp only [gammaMainTerm, hEven, ↓reduceIte, hcpos, abs_of_pos hcpos]
      exact Complex.norm_integral_Icc_exp_I_mul_pow_even_pos_sub_le hN2 hEven hcpos hε
  · have hnot : ¬ Even N := Nat.not_even_iff_odd.mpr hOdd
    simp only [gammaMainTerm, hnot, ↓reduceIte]
    exact Complex.norm_integral_Icc_exp_I_mul_pow_odd_sub_le hN2 hOdd hc hε

private lemma step1_B_tendsto {N D : ℕ} (hN : 3 ≤ N) (c₀ M' : ℝ) :
    let δ : ℝ := 1 / (4 * (N : ℝ) ^ 2)
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) *
      (let ε : ℝ := (n : ℝ) ^ (δ - 1 / (N : ℝ))
       2 * (D : ℝ) * ε ^ 2 + 2 * M' * (n : ℝ) * ε ^ (N + 2) +
         (4 / (N : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / N) * |c₀| ^ (-(1 : ℝ) / N) *
           (|c₀| * ((n : ℝ) * ε ^ N)) ^ ((1 : ℝ) / N - 1))) atTop (𝓝 0) := by
  intro δ
  have hNpos : (0 : ℝ) < N := by positivity
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp1 : 0 < 1 / (N : ℝ) - 2 * δ := by
    dsimp only [δ]; rw [sub_pos, show 2 * (1 / (4 * (N : ℝ) ^ 2)) = 1 / (2 * (N : ℝ) ^ 2) by ring,
      div_lt_div_iff₀ (by positivity) hNpos]; nlinarith
  have hexp2 : 0 < 1 / (N : ℝ) - (N + 2 : ℝ) * δ := by
    dsimp only [δ]; rw [sub_pos, show (N + 2 : ℝ) * (1 / (4 * (N : ℝ) ^ 2)) =
      (N + 2 : ℝ) / (4 * (N : ℝ) ^ 2) by ring, div_lt_div_iff₀ (by positivity) hNpos]; nlinarith
  have hexp3 : 0 < ((N : ℝ) - 1) * δ :=
    mul_pos (by linarith) (by dsimp only [δ]; positivity)
  have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) *
      (2 * (D : ℝ) * ((n : ℝ) ^ (δ - 1 / (N : ℝ))) ^ 2)) atTop (𝓝 0) := by
    have ht := (tendsto_natCast_rpow_neg_atTop hexp1).const_mul (2 * (D : ℝ))
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hn0.le, Nat.cast_ofNat]
    calc 2 * (D : ℝ) * (n : ℝ) ^ (-(1 / (N : ℝ) - 2 * δ))
        = 2 * (D : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / N) * (n : ℝ) ^ ((δ - 1 / (N : ℝ)) * 2)) := by
          rw [← Real.rpow_add hn0]; congr 2; ring
      _ = (n : ℝ) ^ ((1 : ℝ) / N) * (2 * (D : ℝ) * (n : ℝ) ^ ((δ - 1 / (N : ℝ)) * 2)) := by
          ring
  have ht2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) *
      (2 * M' * (n : ℝ) * ((n : ℝ) ^ (δ - 1 / (N : ℝ))) ^ (N + 2))) atTop (𝓝 0) := by
    have ht := (tendsto_natCast_rpow_neg_atTop hexp2).const_mul (2 * M')
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hn0.le, Nat.cast_add, Nat.cast_ofNat]
    calc 2 * M' * (n : ℝ) ^ (-(1 / (N : ℝ) - (N + 2 : ℝ) * δ))
        = 2 * M' * ((n : ℝ) ^ ((1 : ℝ) / N) * (n : ℝ) ^ (1 : ℝ) *
            (n : ℝ) ^ ((δ - 1 / (N : ℝ)) * ((N : ℝ) + 2))) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 2; field_simp [hNpos.ne']; ring
      _ = (n : ℝ) ^ ((1 : ℝ) / N) *
            (2 * M' * (n : ℝ) * (n : ℝ) ^ ((δ - 1 / (N : ℝ)) * ((N : ℝ) + 2))) := by
          rw [Real.rpow_one]; ring
  have ht3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) *
      ((4 / (N : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / N) * |c₀| ^ (-(1 : ℝ) / N) *
        (|c₀| * ((n : ℝ) * ((n : ℝ) ^ (δ - 1 / (N : ℝ))) ^ N)) ^ ((1 : ℝ) / N - 1)))
      atTop (𝓝 0) := by
    let hconst : ℝ := (4 / (N : ℝ)) * |c₀| ^ (-(1 : ℝ) / N) * |c₀| ^ ((1 : ℝ) / N - 1)
    have ht := (tendsto_natCast_rpow_neg_atTop hexp3).const_mul hconst
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpowN : (n : ℝ) * ((n : ℝ) ^ (δ - 1 / (N : ℝ))) ^ N = (n : ℝ) ^ ((N : ℝ) * δ) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hn0.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]; congr 1; field_simp [hNpos.ne']; ring
    have hcancel : (n : ℝ) ^ ((1 : ℝ) / N) * (n : ℝ) ^ (-(1 : ℝ) / N) = 1 := by
      rw [← Real.rpow_add hn0, show (1 : ℝ) / N + -(1 : ℝ) / N = 0 by ring, Real.rpow_zero]
    have hrpow_c : (|c₀| * (n : ℝ) ^ ((N : ℝ) * δ)) ^ ((1 : ℝ) / N - 1) =
        |c₀| ^ ((1 : ℝ) / N - 1) * (n : ℝ) ^ (-(((N : ℝ) - 1) * δ)) := by
      rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le]
      congr 2; field_simp [hNpos.ne']; ring
    rw [hpowN, hrpow_c]
    calc hconst * (n : ℝ) ^ (-(((N : ℝ) - 1) * δ))
        = hconst * ((n : ℝ) ^ ((1 : ℝ) / N) * (n : ℝ) ^ (-(1 : ℝ) / N)) *
            (n : ℝ) ^ (-(((N : ℝ) - 1) * δ)) := by rw [hcancel, mul_one]
      _ = (n : ℝ) ^ ((1 : ℝ) / N) * ((4 / (N : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / N) *
            |c₀| ^ (-(1 : ℝ) / N) * (|c₀| ^ ((1 : ℝ) / N - 1) *
            (n : ℝ) ^ (-(((N : ℝ) - 1) * δ)))) := by dsimp only [hconst]; ring
  simpa only [mul_add, zero_add] using (ht1.add ht2).add ht3

private lemma step1_local_asymptotic {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {N : ℕ} (hN : 3 ≤ N) {ξ r0 : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) (2 * Real.pi))
    (hvan : ∀ j, 2 ≤ j → j < N → iteratedDeriv j (blaschkeArg σ) ξ = 0)
    (hN_ne : iteratedDeriv N (blaschkeArg σ) ξ ≠ 0)
    (hderiv_eq : blaschkeArgDeriv σ ξ = blaschkeArgDeriv σ r0)
    {D : ℕ} (hD : 1 ≤ D) (hr0_pos : 0 < blaschkeArgDeriv σ r0) :
    ∃ B : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * B n) atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        0 ≤ ξ - (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) →
        ξ + (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) ≤ 2 * Real.pi →
        ∀ d : Fin D,
          ‖(∫ θ in (ξ - (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)))..
              (ξ + (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ))),
              blaschkeOsc σ n (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ r0) + d.val) θ) -
            Complex.exp (Complex.I * (((n : ℝ) * blaschkeArg σ ξ -
                (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ r0) : ℝ) * ξ : ℝ) : ℂ)) *
              (Complex.exp (-(Complex.I * (ξ : ℂ)))) ^ d.val *
              (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) *
              gammaMainTerm N (iteratedDeriv N (blaschkeArg σ) ξ / (N ! : ℝ))‖ ≤ B n := by
  let δ : ℝ := 1 / (4 * (N : ℝ) ^ 2)
  let c₀ : ℝ := iteratedDeriv N (blaschkeArg σ) ξ / (N ! : ℝ)
  let ψ := blaschkeArg σ
  let ψ' := blaschkeArgDeriv σ
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero hN_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (((contDiff_blaschkeArg hσ).continuous_iteratedDeriv (N + 1) le_top).abs.continuousOn :
      ContinuousOn (fun y ↦ |iteratedDeriv (N + 1) ψ y|) (Icc 0 (2 * Real.pi)))
  have hM_bound : ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi), |iteratedDeriv (N + 1) ψ y| ≤ M :=
    fun y hy ↦ hM (Set.mem_image_of_mem _ hy)
  let M' : ℝ := M / ((N + 1)! : ℝ)
  let B : ℕ → ℝ := fun n ↦
    let ε : ℝ := (n : ℝ) ^ (δ - 1 / (N : ℝ))
    2 * (D : ℝ) * ε ^ 2 + 2 * M' * (n : ℝ) * ε ^ (N + 2) +
      (4 / (N : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / N) * |c₀| ^ (-(1 : ℝ) / N) *
        (|c₀| * ((n : ℝ) * ε ^ N)) ^ ((1 : ℝ) / N - 1)
  refine ⟨B, step1_B_tendsto (D := D) hN c₀ M', fun n hn hlow hupp d ↦ ?_⟩
  set ε : ℝ := (n : ℝ) ^ (δ - 1 / (N : ℝ))
  set k₀ : ℕ := Nat.floor ((n : ℝ) * ψ' r0)
  set kd : ℕ := k₀ + d.val
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hfd_bound : |(n : ℝ) * ψ' ξ - (kd : ℝ)| ≤ (D : ℝ) := by
    have hk₀_le : (k₀ : ℝ) ≤ (n : ℝ) * ψ' r0 :=
      Nat.floor_le (mul_nonneg hn_pos.le hr0_pos.le)
    have hk₀_lt : (n : ℝ) * ψ' r0 < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    dsimp only [kd, ψ']; rw [hderiv_eq, Nat.cast_add, abs_le]
    have hd_lt : (d.val : ℝ) < D := by exact_mod_cast d.isLt
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    constructor <;> linarith
  have hshift :
      (∫ θ in (ξ - ε)..(ξ + ε), blaschkeOsc σ n kd θ) =
        ∫ t in (-ε)..ε, blaschkeOsc σ n kd (ξ + t) := by
    have h := intervalIntegral.integral_comp_add_right (blaschkeOsc σ n kd) ξ
      (a := -ε) (b := ε)
    simp only [add_comm, sub_eq_add_neg] at h ⊢
    exact h.symm
  let p₀ : ℂ := Complex.exp (Complex.I * (((n : ℝ) * ψ ξ - (k₀ : ℝ) * ξ : ℝ) : ℂ))
  let p_d : ℂ := (Complex.exp (-(Complex.I * (ξ : ℂ)))) ^ d.val
  let p : ℂ := p₀ * p_d
  have hp_eq : p = Complex.exp (Complex.I * (((n : ℝ) * ψ ξ - (kd : ℝ) * ξ : ℝ) : ℂ)) := by
    dsimp only [p, p₀, p_d, kd]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hp_norm : ‖p‖ = 1 := by rw [hp_eq, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  let J : ℂ := ∫ t in (-ε)..ε, Complex.exp (Complex.I * (((n : ℝ) * c₀ * t ^ N : ℝ) : ℂ))
  have hcont1 : Continuous (fun t : ℝ ↦ blaschkeOsc σ n kd (ξ + t)) :=
    (continuous_blaschkeOsc hσ n kd).comp (continuous_const.add continuous_id)
  have hcont2 : Continuous (fun t : ℝ ↦
      p * Complex.exp (Complex.I * (((n : ℝ) * c₀ * t ^ N : ℝ) : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_pow N)))))
  have hrem_int : ‖(∫ θ in (ξ - ε)..(ξ + ε), blaschkeOsc σ n kd θ) - p * J‖ ≤
      2 * (D : ℝ) * ε ^ 2 + 2 * M' * (n : ℝ) * ε ^ (N + 2) := by
    rw [hshift, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
        (hcont2.intervalIntegrable _ _)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (D : ℝ) * ε + M' * (n : ℝ) * ε ^ (N + 1)) (a := -ε) (b := ε)
      (f := fun t : ℝ ↦ blaschkeOsc σ n kd (ξ + t) -
          p * Complex.exp (Complex.I * (((n : ℝ) * c₀ * t ^ N : ℝ) : ℂ))) fun t ht ↦ by
      rw [uIoc_of_le (by linarith : -ε ≤ ε)] at ht
      have ht_abs : |t| ≤ ε := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hxt_mem : ξ + t ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hξ_mem : ξ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hξ.1.le, hξ.2.le⟩
      let rem : ℝ := ((n : ℝ) * ψ' ξ - (kd : ℝ)) * t +
        (n : ℝ) * (ψ (ξ + t) - (ψ ξ + t * ψ' ξ + c₀ * t ^ N))
      have hsplit_exp : blaschkeOsc σ n kd (ξ + t) -
            p * Complex.exp (Complex.I * (((n : ℝ) * c₀ * t ^ N : ℝ) : ℂ)) =
          p * Complex.exp (Complex.I * (((n : ℝ) * c₀ * t ^ N : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (rem : ℂ)) - 1) := by
        dsimp only [blaschkeOsc, ψ]
        rw [hp_eq, mul_sub, mul_one, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; congr 1; dsimp only [rem]; push_cast; ring
      have hnorm1 : ‖p * Complex.exp (Complex.I * (((n : ℝ) * c₀ * t ^ N : ℝ) : ℂ))‖ = 1 := by
        rw [norm_mul, hp_norm, one_mul, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
      rw [hsplit_exp, norm_mul, hnorm1, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs]
      have htay := taylor_order_n_bound ((contDiff_blaschkeArg hσ).of_le le_top)
        (by omega : 2 ≤ N) hvan hM_bound hξ_mem hxt_mem
      rw [deriv_blaschkeArg hσ, show ξ + t - ξ = t by ring] at htay
      calc |rem| ≤ |((n : ℝ) * ψ' ξ - (kd : ℝ)) * t| +
            |(n : ℝ) * (ψ (ξ + t) - (ψ ξ + t * ψ' ξ + c₀ * t ^ N))| := abs_add_le _ _
        _ = |(n : ℝ) * ψ' ξ - (kd : ℝ)| * |t| +
            (n : ℝ) * |ψ (ξ + t) - (ψ ξ + t * ψ' ξ + c₀ * t ^ N)| := by
            rw [abs_mul, abs_mul, abs_of_pos hn_pos]
        _ ≤ (D : ℝ) * ε + (n : ℝ) * (M' * |t| ^ (N + 1)) := by gcongr
        _ ≤ (D : ℝ) * ε + (n : ℝ) * (M' * ε ^ (N + 1)) := by
            have : |t| ^ (N + 1) ≤ ε ^ (N + 1) := pow_le_pow_left₀ (abs_nonneg _) ht_abs _
            have hM'0 : 0 ≤ M' :=
              div_nonneg ((abs_nonneg _).trans (hM_bound ξ hξ_mem)) (by positivity)
            gcongr
        _ = (D : ℝ) * ε + M' * (n : ℝ) * ε ^ (N + 1) := by ring
    rw [show ε - (-ε) = 2 * ε by ring, abs_of_pos (by positivity)] at hbd
    exact hbd.trans_eq (by ring)
  have hgam := norm_integral_Icc_exp_I_mul_pow_sub_gammaMainTerm_le hN
    (mul_ne_zero hn_pos.ne' hc₀_ne) hε_pos
  rw [gammaMainTerm_mul_pos hn_pos c₀] at hgam
  have hgam' : ‖p * J - p * (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) * gammaMainTerm N c₀‖ ≤
      (4 / (N : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / N) * |c₀| ^ (-(1 : ℝ) / N) *
        (|c₀| * ((n : ℝ) * ε ^ N)) ^ ((1 : ℝ) / N - 1) := by
    have hfac : p * J - p * (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) * gammaMainTerm N c₀ =
        p * (J - (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) * gammaMainTerm N c₀) := by ring
    rw [hfac, norm_mul, hp_norm, one_mul]
    refine hgam.trans_eq ?_
    rw [abs_mul, abs_of_pos hn_pos, Real.mul_rpow hn_pos.le (abs_nonneg c₀),
      show (n : ℝ) * |c₀| * ε ^ N = |c₀| * ((n : ℝ) * ε ^ N) by ring]; ring
  calc ‖(∫ θ in (ξ - ε)..(ξ + ε), blaschkeOsc σ n kd θ) -
        p₀ * p_d * (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) * gammaMainTerm N c₀‖
      = ‖((∫ θ in (ξ - ε)..(ξ + ε), blaschkeOsc σ n kd θ) - p * J) +
          (p * J - p * (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) * gammaMainTerm N c₀)‖ := by
        dsimp only [p]; ring_nf
    _ ≤ ‖(∫ θ in (ξ - ε)..(ξ + ε), blaschkeOsc σ n kd θ) - p * J‖ +
          ‖p * J - p * (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) * gammaMainTerm N c₀‖ :=
        norm_add_le _ _
    _ ≤ B n := by dsimp only [B]; linarith

/-! ### Section 3: Step 2 and Step 3 Oscillatory Bounds -/

private lemma deriv2_lower_bound_on_cell {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {ξ a b : ℝ}
    (ha0 : 0 ≤ a) (haξ : a < ξ) (hξb : ξ < b) (hb2pi : b ≤ 2 * Real.pi)
    (hne : ∀ θ ∈ Icc a b, θ ≠ ξ → iteratedDeriv 2 (blaschkeArg σ) θ ≠ 0)
    {Nl : ℕ} (hNl : 3 ≤ Nl)
    (hvan : ∀ r, 2 ≤ r → r < Nl → iteratedDeriv r (blaschkeArg σ) ξ = 0)
    (hNl_ne : iteratedDeriv Nl (blaschkeArg σ) ξ ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ θ ∈ Icc a b,
      κ * |θ - ξ| ^ (Nl - 2) ≤ |iteratedDeriv 2 (blaschkeArg σ) θ| := by
  let ψ := blaschkeArg σ
  let ψ'' := iteratedDeriv 2 ψ
  let K : ℕ := Nl - 2
  have hK_pos : 1 ≤ K := by omega
  have hψ''_cd : ContDiff ℝ (⊤ : ℕ∞) ψ'' := contDiff_iteratedDeriv2_blaschkeArg hσ
  have hshift : ∀ k : ℕ, ∀ t : ℝ, iteratedDeriv k ψ'' t = iteratedDeriv (k + 2) ψ t := fun k t ↦ by
    dsimp only [ψ'']
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  have hvan'' : ∀ r, r < K → iteratedDeriv r ψ'' ξ = 0 := fun r hr ↦ by
    rw [hshift]; exact hvan (r + 2) (by omega) (by omega)
  have hK_ne'' : iteratedDeriv K ψ'' ξ ≠ 0 := by
    rw [hshift, show K + 2 = Nl by omega]; exact hNl_ne
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    ((hψ''_cd.continuous_iteratedDeriv (K + 1)
      (WithTop.coe_le_coe.mpr le_top)).abs.continuousOn :
      ContinuousOn (fun y ↦ |iteratedDeriv (K + 1) ψ'' y|) (Icc 0 (2 * Real.pi)))
  have hM_bound : ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi), |iteratedDeriv (K + 1) ψ'' y| ≤ M :=
    fun y hy ↦ hM (Set.mem_image_of_mem _ hy)
  let c₁ : ℝ := |iteratedDeriv K ψ'' ξ| / (K ! : ℝ)
  have hc₁_pos : 0 < c₁ := div_pos (abs_pos.mpr hK_ne'') (by positivity)
  let M' : ℝ := max 1 (M / ((K + 1)! : ℝ))
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ρ : ℝ := c₁ / (2 * M')
  have hρ_pos : 0 < ρ := by positivity
  let S_out : Set ℝ := {θ ∈ Icc a b | ρ ≤ |θ - ξ|}
  have hS_compact : IsCompact S_out := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  obtain ⟨m_out, hm_out_pos, hm_out⟩ :
      ∃ m_out : ℝ, 0 < m_out ∧ ∀ θ ∈ S_out, m_out ≤ |ψ'' θ| := by
    by_cases hne_S : S_out.Nonempty
    · obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
        hS_compact.exists_isMinOn hne_S hψ''_cd.continuous.abs.continuousOn
      have hθ₀_ne : θ₀ ≠ ξ := fun h ↦ by
        have := hθ₀_mem.2; rw [h, sub_self, abs_zero] at this; linarith
      exact ⟨|ψ'' θ₀|, abs_pos.mpr (hne θ₀ hθ₀_mem.1 hθ₀_ne), fun θ hθ ↦ hθ₀_min hθ⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne_S
      exact ⟨1, zero_lt_one, fun θ hθ ↦ by rw [hne_S] at hθ; exact False.elim hθ⟩
  let κ : ℝ := min (c₁ / 2) (m_out / (2 * Real.pi) ^ K)
  refine ⟨κ, lt_min (half_pos hc₁_pos) (div_pos hm_out_pos (by positivity)), fun θ hθ ↦ ?_⟩
  have hθ_2pi : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨ha0.trans hθ.1, hθ.2.trans hb2pi⟩
  have hξ_2pi : ξ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨ha0.trans haξ.le, hξb.le.trans hb2pi⟩
  by_cases hclose : |θ - ξ| ≤ ρ
  · have htay := taylor_order_zero_vanishing_bound hψ''_cd hvan'' hM_bound hξ_2pi hθ_2pi
    have htri : |iteratedDeriv K ψ'' ξ / (K ! : ℝ) * (θ - ξ) ^ K| - |ψ'' θ| ≤
        |ψ'' θ - iteratedDeriv K ψ'' ξ / (K ! : ℝ) * (θ - ξ) ^ K| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    have hmain : |iteratedDeriv K ψ'' ξ / (K ! : ℝ) * (θ - ξ) ^ K| = c₁ * |θ - ξ| ^ K := by
      rw [abs_mul, abs_div, Nat.abs_cast, abs_pow]
    have hrem : M / ((K + 1)! : ℝ) * |θ - ξ| ^ (K + 1) ≤ (c₁ / 2) * |θ - ξ| ^ K := by
      rw [pow_succ]
      calc M / ((K + 1)! : ℝ) * (|θ - ξ| ^ K * |θ - ξ|)
          ≤ M' * (|θ - ξ| ^ K * ρ) := by gcongr; exact le_max_right _ _
        _ = (M' * ρ) * |θ - ξ| ^ K := by ring
        _ = (c₁ / 2) * |θ - ξ| ^ K := by dsimp only [ρ]; field_simp [hM'_pos.ne']
    calc κ * |θ - ξ| ^ K ≤ (c₁ / 2) * |θ - ξ| ^ K :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (abs_nonneg _) _)
      _ ≤ |ψ'' θ| := by linarith
  · push Not at hclose
    have hdist_le : |θ - ξ| ≤ 2 * Real.pi := abs_le.mpr
      ⟨by linarith [hθ_2pi.1, hξ_2pi.2], by linarith [hθ_2pi.2, hξ_2pi.1]⟩
    calc κ * |θ - ξ| ^ K ≤ (m_out / (2 * Real.pi) ^ K) * |θ - ξ| ^ K :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (abs_nonneg _) _)
      _ ≤ (m_out / (2 * Real.pi) ^ K) * (2 * Real.pi) ^ K := by gcongr
      _ = m_out := div_mul_cancel₀ _ (by positivity)
      _ ≤ |ψ'' θ| := hm_out θ ⟨hθ, hclose.le⟩

private lemma const_sign_on_Icc_of_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ x ∈ Icc a b, f x ≠ 0) :
    (∀ x ∈ Icc a b, 0 < f x) ∨ (∀ x ∈ Icc a b, f x < 0) := by
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with ha | ha
  · right; intro x hx
    rcases lt_or_gt_of_ne (hne x hx) with hx' | hx'
    · exact hx'
    · exfalso
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx.1 (hf.mono (Icc_subset_Icc_right hx.2))
        (⟨ha.le, hx'.le⟩ : (0 : ℝ) ∈ Icc (f a) (f x))
      exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hc0
  · left; intro x hx
    rcases lt_or_gt_of_ne (hne x hx) with hx' | hx'
    · exfalso
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1 (hf.mono (Icc_subset_Icc_right hx.2))
        (⟨hx'.le, ha.le⟩ : (0 : ℝ) ∈ Icc (f x) (f a))
      exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hc0
    · exact hx'

private lemma monotoneOn_or_antitoneOn_of_deriv_ne_zero {f f' : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (hf' : Continuous f')
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hne : ∀ x ∈ Ioo u v, f' x ≠ 0) :
    MonotoneOn f (Icc u v) ∨ AntitoneOn f (Icc u v) := by
  rcases huv.eq_or_lt with rfl | huv'
  · left; intro x hx y hy _; simp only [Icc_self, mem_singleton_iff] at hx hy; rw [hx, hy]
  · have hmid_mem : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hne _ hmid_mem) with hneg | hpos
    · right
      refine antitoneOn_of_deriv_nonpos (convex_Icc u v) hf
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Icc] at hx; rw [(hderiv x).deriv]
      by_contra hgt; push Not at hgt
      obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (a := (u + v) / 2) (b := x)
        hf'.continuousOn (Set.Icc_subset_uIcc ⟨hneg.le, hgt.le⟩)
      have hc_Ioo : c ∈ Ioo u v := by
        rcases le_total ((u + v) / 2) x with hle | hle
        · rw [uIcc_of_le hle] at hc; exact ⟨hmid_mem.1.trans_le hc.1, hc.2.trans_lt hx.2⟩
        · rw [uIcc_comm, uIcc_of_le hle] at hc; exact ⟨hx.1.trans_le hc.1, hc.2.trans_lt hmid_mem.2⟩
      exact hne c hc_Ioo hc0
    · left
      refine monotoneOn_of_deriv_nonneg (convex_Icc u v) hf
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Icc] at hx; rw [(hderiv x).deriv]
      by_contra hlt; push Not at hlt
      obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (a := (u + v) / 2) (b := x)
        hf'.continuousOn (Set.Icc_subset_uIcc' ⟨hlt.le, hpos.le⟩)
      have hc_Ioo : c ∈ Ioo u v := by
        rcases le_total ((u + v) / 2) x with hle | hle
        · rw [uIcc_of_le hle] at hc; exact ⟨hmid_mem.1.trans_le hc.1, hc.2.trans_lt hx.2⟩
        · rw [uIcc_comm, uIcc_of_le hle] at hc; exact ⟨hx.1.trans_le hc.1, hc.2.trans_lt hmid_mem.2⟩
      exact hne c hc_Ioo hc0

private lemma step2_case1_bound {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {ξ a b r0 : ℝ}
    (haξ : a < ξ) (hξb : ξ < b)
    (hne2 : ∀ θ ∈ Icc a b, θ ≠ ξ → iteratedDeriv 2 (blaschkeArg σ) θ ≠ 0)
    (hderiv_ne : blaschkeArgDeriv σ ξ ≠ blaschkeArgDeriv σ r0)
    (hr0_pos : 0 < blaschkeArgDeriv σ r0) {D : ℕ} :
    ∃ η : ℝ, 0 < η ∧ a < ξ - η ∧ ξ + η < b ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ d : Fin D,
        ‖∫ θ in (ξ - η)..(ξ + η),
            blaschkeOsc σ n (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ r0) + d.val) θ‖ ≤
          C / (n : ℝ) := by
  let ψ := blaschkeArg σ
  let ψ' := blaschkeArgDeriv σ
  let ψ'' := iteratedDeriv 2 ψ
  let Δ : ℝ := |ψ' ξ - ψ' r0|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hderiv_ne)
  have hψ'_cont : Continuous ψ' :=
    continuousOn_univ.mp (analyticOnNhd_blaschkeArgDeriv hσ).continuousOn
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.mp hψ'_cont.continuousAt (Δ / 2)
    (half_pos hΔ_pos)
  let η : ℝ := min (η₀ / 2) (min ((ξ - a) / 2) ((b - ξ) / 2))
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (lt_min (by linarith) (by linarith))
  have hmin_r : η ≤ min ((ξ - a) / 2) ((b - ξ) / 2) := min_le_right _ _
  have ha_lt : a < ξ - η := by linarith [hmin_r.trans (min_le_left _ _)]
  have hb_gt : ξ + η < b := by linarith [hmin_r.trans (min_le_right _ _)]
  have hΔ_half : ∀ θ ∈ Icc (ξ - η) (ξ + η), Δ / 2 ≤ |ψ' θ - ψ' r0| := fun θ hθ ↦ by
    have hdist : dist θ ξ < η₀ := by
      rw [Real.dist_eq, abs_lt]; have h1 : η ≤ η₀ / 2 := min_le_left _ _
      constructor <;> linarith [hθ.1, hθ.2]
    have hψ'_diff : |ψ' θ - ψ' ξ| < Δ / 2 := by simpa [Real.dist_eq] using hη₀ hdist
    have htri : Δ - |ψ' θ - ψ' ξ| ≤ |ψ' θ - ψ' r0| := by
      have := abs_sub_abs_le_abs_sub (ψ' ξ - ψ' r0) (ψ' ξ - ψ' θ)
      rw [abs_sub_comm (ψ' ξ) (ψ' θ)] at this
      simpa [show (ψ' ξ - ψ' r0) - (ψ' ξ - ψ' θ) = ψ' θ - ψ' r0 by ring] using this
    linarith
  have hψ''_cont : Continuous ψ'' := (contDiff_blaschkeArg hσ).continuous_iteratedDeriv 2 le_top
  have hψ'_deriv : ∀ θ : ℝ, HasDerivAt ψ' (ψ'' θ) θ := fun θ ↦ by
    have hd : DifferentiableAt ℝ ψ' θ :=
      ((analyticOnNhd_blaschkeArgDeriv hσ) θ trivial).differentiableAt
    have heq : deriv ψ' θ = ψ'' θ := by
      dsimp only [ψ'', ψ', ψ]; rw [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one]
    rw [← heq]; exact hd.hasDerivAt
  let N₀ : ℕ := Nat.ceil (4 * ((D : ℝ) + 1) / Δ) + 1
  refine ⟨η, hη_pos, ha_lt, hb_gt, 32 / Δ, by positivity, N₀, fun n hn d ↦ ?_⟩
  set kd : ℕ := Nat.floor ((n : ℝ) * ψ' r0) + d.val
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hD_le : (D : ℝ) + 1 ≤ (n : ℝ) * (Δ / 4) := by
    have hceil : (Nat.ceil (4 * ((D : ℝ) + 1) / Δ) : ℝ) ≤ n := by
      exact_mod_cast Nat.le_of_succ_le hn
    have := (div_le_iff₀ hΔ_pos).mp ((Nat.le_ceil _).trans hceil); linarith
  let g : ℝ → ℝ := fun θ ↦ (n : ℝ) * ψ θ - (kd : ℝ) * θ
  let g' : ℝ → ℝ := fun θ ↦ (n : ℝ) * ψ' θ - (kd : ℝ)
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := fun θ ↦
    ((hasDerivAt_blaschkeArg hσ θ).const_mul (n : ℝ)).sub
      (((hasDerivAt_id' θ).const_mul (kd : ℝ)).congr_deriv (mul_one _))
  have hg'_cont : Continuous g' := (continuous_const.mul hψ'_cont).sub continuous_const
  have hg'_lb : ∀ θ ∈ Icc (ξ - η) (ξ + η), (n : ℝ) * (Δ / 4) ≤ |g' θ| := fun θ hθ ↦ by
    have hk₀_le : (Nat.floor ((n : ℝ) * ψ' r0) : ℝ) ≤ (n : ℝ) * ψ' r0 :=
      Nat.floor_le (mul_nonneg hn_pos.le hr0_pos.le)
    have hk₀_lt : (n : ℝ) * ψ' r0 < (Nat.floor ((n : ℝ) * ψ' r0) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hk_diff : |(n : ℝ) * ψ' r0 - (kd : ℝ)| ≤ (D : ℝ) + 1 := by
      dsimp only [kd]; rw [Nat.cast_add, abs_le]
      have hd_le : (d.val : ℝ) ≤ D := by exact_mod_cast d.isLt.le
      constructor <;> linarith
    have hmain : (n : ℝ) * (Δ / 2) ≤ (n : ℝ) * |ψ' θ - ψ' r0| :=
      mul_le_mul_of_nonneg_left (hΔ_half θ hθ) hn_pos.le
    have htri : |(n : ℝ) * (ψ' θ - ψ' r0)| - |(n : ℝ) * ψ' r0 - (kd : ℝ)| ≤ |g' θ| := by
      have h := abs_sub_abs_le_abs_sub ((n : ℝ) * (ψ' θ - ψ' r0))
        (-((n : ℝ) * ψ' r0 - (kd : ℝ)))
      rw [abs_neg] at h
      refine h.trans_eq ?_; congr 1; dsimp only [g']; ring
    rw [abs_mul, abs_of_pos hn_pos] at htri; linarith
  have hg'_ne : ∀ θ ∈ Icc (ξ - η) (ξ + η), g' θ ≠ 0 := fun θ hθ h0 ↦ by
    have := hg'_lb θ hθ; rw [h0, abs_zero] at this
    have : 0 < (n : ℝ) * (Δ / 4) := by positivity
    linarith
  have hint_half : ∀ u v : ℝ, ξ - η ≤ u → u ≤ v → v ≤ ξ + η →
      (∀ θ ∈ Ioo u v, θ ≠ ξ) →
      ‖∫ θ in u..v, Complex.exp (Complex.I * (g θ : ℂ))‖ ≤ 16 / (Δ * (n : ℝ)) :=
    fun u v hlu huv huvr hno ↦ by
      have hsub : Icc u v ⊆ Icc (ξ - η) (ξ + η) := Icc_subset_Icc hlu huvr
      have hmono_ψ := monotoneOn_or_antitoneOn_of_deriv_ne_zero huv hψ'_cont.continuousOn
        hψ''_cont hψ'_deriv fun θ hθ ↦ hne2 θ ⟨(ha_lt.le.trans hlu).trans hθ.1.le,
          hθ.2.le.trans (huvr.trans hb_gt.le)⟩ (hno θ hθ)
      have hmono_g : MonotoneOn g' (Icc u v) ∨ AntitoneOn g' (Icc u v) := by
        rcases hmono_ψ with hinc | hdec
        · left; intro x hx y hy hxy
          dsimp only [g']; linarith [mul_le_mul_of_nonneg_left (hinc hx hy hxy) hn_pos.le]
        · right; intro x hx y hy hxy
          dsimp only [g']; linarith [mul_le_mul_of_nonneg_left (hdec hx hy hxy) hn_pos.le]
      have hbd := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv huv
        (fun x _ ↦ hg_deriv x) hg'_cont.continuousOn hmono_g (fun x hx ↦ hg'_ne x (hsub hx))
      have h1 : 2 / |g' u| ≤ 8 / (Δ * (n : ℝ)) :=
        (div_le_div_of_nonneg_left zero_le_two (by positivity)
          (hg'_lb u (hsub ⟨le_rfl, huv⟩))).trans_eq (by ring)
      have h2 : 2 / |g' v| ≤ 8 / (Δ * (n : ℝ)) :=
        (div_le_div_of_nonneg_left zero_le_two (by positivity)
          (hg'_lb v (hsub ⟨huv, le_rfl⟩))).trans_eq (by ring)
      exact hbd.trans ((add_le_add h1 h2).trans_eq (by ring))
  have hcont_exp : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (g θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun θ ↦ (hg_deriv θ).continuousAt)))
  have hsplit : (∫ θ in (ξ - η)..(ξ + η), Complex.exp (Complex.I * (g θ : ℂ))) =
      (∫ θ in (ξ - η)..ξ, Complex.exp (Complex.I * (g θ : ℂ))) +
        ∫ θ in ξ..(ξ + η), Complex.exp (Complex.I * (g θ : ℂ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_exp.intervalIntegrable _ _) (hcont_exp.intervalIntegrable _ _)).symm
  have h1 := hint_half (ξ - η) ξ le_rfl (by linarith) (by linarith)
    (fun θ hθ h ↦ by linarith [hθ.2])
  have h2 := hint_half ξ (ξ + η) (by linarith) (by linarith) le_rfl
    (fun θ hθ h ↦ by linarith [hθ.1])
  calc ‖∫ θ in (ξ - η)..(ξ + η), blaschkeOsc σ n kd θ‖
      = ‖∫ θ in (ξ - η)..(ξ + η), Complex.exp (Complex.I * (g θ : ℂ))‖ := rfl
    _ ≤ ‖∫ θ in (ξ - η)..ξ, Complex.exp (Complex.I * (g θ : ℂ))‖ +
          ‖∫ θ in ξ..(ξ + η), Complex.exp (Complex.I * (g θ : ℂ))‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ 16 / (Δ * (n : ℝ)) + 16 / (Δ * (n : ℝ)) := add_le_add h1 h2
    _ = (32 / Δ) / (n : ℝ) := by ring

private lemma step3_outer_bound {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {ξ τ₀ τ₁ κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    {Nl : ℕ}
    (hlb : ∀ θ ∈ Icc τ₀ τ₁, κ * |θ - ξ| ^ (Nl - 2) ≤ |iteratedDeriv 2 (blaschkeArg σ) θ|)
    {a b : ℝ} (hau : τ₀ ≤ a) (hab : a ≤ b) (hbu : b ≤ τ₁)
    (hsep : ∀ θ ∈ Icc a b, ε ≤ |θ - ξ|) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ‖∫ θ in a..b, blaschkeOsc σ n k θ‖ ≤
      4 * Real.sqrt 2 / Real.sqrt ((n : ℝ) * κ * ε ^ (Nl - 2)) := by
  let ψ := blaschkeArg σ
  let ψ' := blaschkeArgDeriv σ
  let ψ'' := iteratedDeriv 2 ψ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ : ℝ := (n : ℝ) * κ * ε ^ (Nl - 2)
  have hμ_pos : 0 < μ := by positivity
  let F : ℝ → ℝ := fun θ ↦ (n : ℝ) * ψ θ - (k : ℝ) * θ
  let F' : ℝ → ℝ := fun θ ↦ (n : ℝ) * ψ' θ - (k : ℝ)
  let F'' : ℝ → ℝ := fun θ ↦ (n : ℝ) * ψ'' θ
  have hF : ∀ θ ∈ Icc a b, HasDerivAt F (F' θ) θ := fun θ _ ↦
    ((hasDerivAt_blaschkeArg hσ θ).const_mul (n : ℝ)).sub
      (((hasDerivAt_id' θ).const_mul (k : ℝ)).congr_deriv (mul_one _))
  have hF' : ∀ θ ∈ Icc a b, HasDerivAt F' (F'' θ) θ := fun θ _ ↦ by
    have hd : DifferentiableAt ℝ ψ' θ :=
      ((analyticOnNhd_blaschkeArgDeriv hσ) θ trivial).differentiableAt
    have heq : deriv ψ' θ = ψ'' θ := by
      dsimp only [ψ'', ψ', ψ]; rw [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one]
    have h1 : HasDerivAt (fun t ↦ (n : ℝ) * ψ' t) ((n : ℝ) * ψ'' θ) θ := by
      rw [← heq]; exact hd.hasDerivAt.const_mul (n : ℝ)
    simpa [F', F''] using h1.sub_const (k : ℝ)
  have hψ''_cont : Continuous ψ'' := (contDiff_blaschkeArg hσ).continuous_iteratedDeriv 2 le_top
  have hψ''_lb : ∀ θ ∈ Icc a b, κ * ε ^ (Nl - 2) ≤ |ψ'' θ| := fun θ hθ ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (hsep θ hθ) _) hκ.le).trans
      (hlb θ ⟨hau.trans hθ.1, hθ.2.trans hbu⟩)
  have hψ''_ne : ∀ θ ∈ Icc a b, ψ'' θ ≠ 0 := fun θ hθ h0 ↦ by
    have := hψ''_lb θ hθ; rw [h0, abs_zero] at this
    have : 0 < κ * ε ^ (Nl - 2) := by positivity
    linarith
  have hcurv : (∀ θ ∈ Icc a b, μ ≤ F'' θ) ∨ (∀ θ ∈ Icc a b, F'' θ ≤ -μ) := by
    rcases const_sign_on_Icc_of_ne_zero hab hψ''_cont.continuousOn hψ''_ne with hpos | hneg
    · left; intro θ hθ; have := hψ''_lb θ hθ; rw [abs_of_pos (hpos θ hθ)] at this
      dsimp only [F'', μ]; nlinarith
    · right; intro θ hθ; have := hψ''_lb θ hθ; rw [abs_of_neg (hneg θ hθ)] at this
      dsimp only [F'', μ]; nlinarith
  exact MeasureTheory.norm_integral_exp_I_le_of_deriv2_ge hab hμ_pos hF hF' hcurv

private lemma step3_cell_outer_bound {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {ξ τ₀ τ₁ κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hleft : τ₀ < ξ - ε) (hright : ξ + ε < τ₁) {Nl : ℕ}
    (hlb : ∀ θ ∈ Icc τ₀ τ₁, κ * |θ - ξ| ^ (Nl - 2) ≤ |iteratedDeriv 2 (blaschkeArg σ) θ|)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ‖∫ θ in τ₀..(ξ - ε), blaschkeOsc σ n k θ‖ +
      ‖∫ θ in (ξ + ε)..τ₁, blaschkeOsc σ n k θ‖ ≤
      8 * Real.sqrt 2 / Real.sqrt ((n : ℝ) * κ * ε ^ (Nl - 2)) := by
  have hb1 := step3_outer_bound hσ hκ hε hlb le_rfl hleft.le (by linarith)
    (fun θ hθ ↦ by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]) hn k
  have hb2 := step3_outer_bound hσ hκ hε hlb (by linarith) hright.le le_rfl
    (fun θ hθ ↦ by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.1]) hn k
  exact (add_le_add hb1 hb2).trans_eq (by ring)

/-! ### Section 4: Partition, Cell Bounds, and Main Theorem -/

private lemma eventually_cell_fit {ε : ℕ → ℝ} {τ₀ ξ τ₁ : ℝ}
    (hτ₀ : τ₀ < ξ) (hτ₁ : ξ < τ₁) (hlim : Tendsto ε atTop (𝓝 0)) :
    ∃ N_fit : ℕ, ∀ n : ℕ, N_fit ≤ n → τ₀ < ξ - ε n ∧ ξ + ε n < τ₁ := by
  have hgap : 0 < min (ξ - τ₀) (τ₁ - ξ) := lt_min (sub_pos.mpr hτ₀) (sub_pos.mpr hτ₁)
  obtain ⟨N_fit, hN_fit⟩ := (hlim.eventually (gt_mem_nhds hgap)).exists_forall_of_atTop
  refine ⟨N_fit, fun n hn ↦ ?_⟩
  have hlt := hN_fit n hn
  exact ⟨by linarith [lt_of_lt_of_le hlt (min_le_left _ _)],
    by linarith [lt_of_lt_of_le hlt (min_le_right _ _)]⟩

private lemma cellMidpoints_spec {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1)
    (h0 : iteratedDeriv 2 (blaschkeArg σ) 0 ≠ 0)
    {s : ℕ} (hs : 0 < s) {ξ : Fin s → ℝ} {N_ : Fin s → ℕ}
    (hξ_mono : StrictMono ξ) (hξ_Ico : ∀ l : Fin s, ξ l ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hξ_zeros : {x ∈ Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 (blaschkeArg σ) x = 0} = range ξ)
    (hN_spec : ∀ l : Fin s, 3 ≤ N_ l ∧
      (∀ r, 2 ≤ r → r < N_ l → iteratedDeriv r (blaschkeArg σ) (ξ l) = 0) ∧
      iteratedDeriv (N_ l) (blaschkeArg σ) (ξ l) ≠ 0) :
    ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ τ s = 2 * Real.pi ∧
      (∀ l : Fin s, ξ l ∈ Ioo (0 : ℝ) (2 * Real.pi)) ∧
      (∀ l : Fin s, τ l.val < ξ l ∧ ξ l < τ (l.val + 1)) ∧
      (∀ i ≤ s, τ i ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ l : Fin s, ∀ θ ∈ Icc (τ l.val) (τ (l.val + 1)), θ ≠ ξ l →
        iteratedDeriv 2 (blaschkeArg σ) θ ≠ 0) := by
  have hξ_pos : ∀ l : Fin s, 0 < ξ l := fun l ↦ by
    rcases (hξ_Ico l).1.eq_or_lt with hzero | hlt
    · exfalso
      have h20 : iteratedDeriv 2 (blaschkeArg σ) 0 = 0 :=
        hzero.symm ▸ (hN_spec l).2.1 2 le_rfl (by have := (hN_spec l).1; omega)
      exact h0 h20
    · exact hlt
  have hξ_Ioo : ∀ l : Fin s, ξ l ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun l ↦ ⟨hξ_pos l, (hξ_Ico l).2⟩
  let τ : ℕ → ℝ := fun i ↦
    if hi0 : i = 0 then 0 else if his : s ≤ i then 2 * Real.pi
    else (ξ ⟨i - 1, by omega⟩ + ξ ⟨i, by omega⟩) / 2
  have hτ_mem : ∀ i ≤ s, τ i ∈ Icc (0 : ℝ) (2 * Real.pi) := fun i hi ↦ by
    dsimp only [τ]; split_ifs with h1 h2
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨by positivity, le_rfl⟩
    · have h1' := hξ_Ico ⟨i - 1, by omega⟩; have h2' := hξ_Ico ⟨i, by omega⟩
      exact ⟨by linarith [h1'.1, h2'.1], by linarith [h1'.2, h2'.2]⟩
  refine ⟨τ, by simp [τ], by simp [τ, hs.ne'], hξ_Ioo, ?_, hτ_mem, ?_⟩
  · intro l; constructor
    · dsimp only [τ]; split_ifs with h1 h2
      · exact hξ_pos l
      · omega
      · have hlt : ξ ⟨l.val - 1, by omega⟩ < ξ l := hξ_mono (Fin.mk_lt_mk.mpr (by omega))
        linarith
    · dsimp only [τ]
      have hne0 : l.val + 1 ≠ 0 := Nat.succ_ne_zero _
      by_cases hs_le : s ≤ l.val + 1
      · simp only [hne0, ↓reduceDIte, hs_le]; exact (hξ_Ico l).2
      · simp only [hne0, ↓reduceDIte, hs_le]
        have hlt : ξ l < ξ ⟨l.val + 1, by omega⟩ := hξ_mono (Fin.mk_lt_mk.mpr (by omega))
        have heq : (⟨l.val + 1 - 1, by omega⟩ : Fin s) = l := Fin.ext (by simp)
        rw [heq]; linarith
  · intro l θ hθ hneθ hzero
    have hθ_2pi : θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨(hτ_mem l.val l.isLt.le).1.trans hθ.1, hθ.2.trans (hτ_mem (l.val + 1) l.isLt).2⟩
    have hθ_lt_2pi : θ < 2 * Real.pi := by
      rcases hθ_2pi.2.eq_or_lt with rfl | hlt
      · exfalso
        have hper := iteratedDeriv_blaschkeArg_periodic hσ (by omega : 1 ≤ 2) 0
        rw [zero_add] at hper; exact h0 (hper.symm.trans hzero)
      · exact hlt
    have hθ_mem_range : θ ∈ range ξ := by rw [← hξ_zeros]; exact ⟨⟨hθ_2pi.1, hθ_lt_2pi⟩, hzero⟩
    obtain ⟨l', rfl⟩ := hθ_mem_range
    have hl'_ne : l' ≠ l := fun h ↦ hneθ (congrArg ξ h)
    rcases lt_or_gt_of_ne hl'_ne with hlt | hgt
    · have hl_pos : l.val ≠ 0 := by intro h0'; have : l'.val < l.val := hlt; omega
      have hτ_eq : τ l.val = (ξ ⟨l.val - 1, by omega⟩ + ξ l) / 2 := by
        dsimp only [τ]
        have hns : ¬ s ≤ l.val := by omega
        simp [hl_pos, hns]
      have hle : ξ l' ≤ ξ ⟨l.val - 1, by omega⟩ :=
        hξ_mono.monotone (Fin.mk_le_mk.mpr (by change l'.val < l.val at hlt; omega))
      have hlt_mid : ξ ⟨l.val - 1, by omega⟩ < ξ l := hξ_mono (Fin.mk_lt_mk.mpr (by omega))
      linarith [hθ.1]
    · have hls : l.val + 1 < s := by change l.val < l'.val at hgt; omega
      have hτ_eq : τ (l.val + 1) = (ξ l + ξ ⟨l.val + 1, by omega⟩) / 2 := by
        dsimp only [τ]
        have hns : ¬ s ≤ l.val + 1 := by omega
        simp [hns]
      have hle : ξ ⟨l.val + 1, by omega⟩ ≤ ξ l' :=
        hξ_mono.monotone (Fin.mk_le_mk.mpr (by change l.val < l'.val at hgt; omega))
      have hlt_mid : ξ l < ξ ⟨l.val + 1, by omega⟩ := hξ_mono (Fin.mk_lt_mk.mpr (by omega))
      linarith [hθ.2]

private lemma cellError_bound_mem_L {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {N D : ℕ} (hN3 : 3 ≤ N)
    {ξ τ₀ τ₁ κ : ℝ} (hκ_pos : 0 < κ) (hτ_left : τ₀ < ξ) (hτ_right : ξ < τ₁)
    (hκ_lb : ∀ θ ∈ Icc τ₀ τ₁, κ * |θ - ξ| ^ (N - 2) ≤ |iteratedDeriv 2 (blaschkeArg σ) θ|)
    (ψ'r : ℝ) :
    let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ))
    ∃ N₀ : ℕ, ∃ E : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * E n) atTop (𝓝 0) ∧
      ∀ n : ℕ, N₀ ≤ n → 1 ≤ n → τ₀ < ξ - ε n ∧ ξ + ε n < τ₁ ∧
        ∀ d : Fin D,
          ‖∫ θ in τ₀..(ξ - ε n), blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ'r) + d.val) θ‖ +
            ‖∫ θ in (ξ + ε n)..τ₁, blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ'r) + d.val) θ‖ ≤
            E n := by
  intro ε
  have hN_pos : (0 : ℝ) < N := by positivity
  let δ : ℝ := 1 / (4 * (N : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hexp_neg : 0 < 1 / (N : ℝ) - δ := by
    dsimp only [δ]; have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hN_pos]; nlinarith
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    refine (tendsto_natCast_rpow_neg_atTop hexp_neg).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    dsimp only [ε, δ]; congr 1; ring
  obtain ⟨N_fit, hN_fit⟩ := eventually_cell_fit hτ_left hτ_right hε_lim
  let E : ℕ → ℝ := fun n ↦ 8 * Real.sqrt 2 / Real.sqrt ((n : ℝ) * κ * (ε n) ^ (N - 2))
  refine ⟨max 1 N_fit, E, ?_, fun n hn hn1 ↦ ?_⟩
  · have hexp : 0 < δ * ((N : ℝ) - 2) / 2 := by
      have : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
      exact div_pos (mul_pos hδ_pos (sub_pos.mpr this)) zero_lt_two
    have ht := (tendsto_natCast_rpow_neg_atTop hexp).const_mul (8 * Real.sqrt 2 / Real.sqrt κ)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn'
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
    have hpow : (n : ℝ) * (ε n) ^ (N - 2) = (n : ℝ) ^ (2 / (N : ℝ) + δ * ((N : ℝ) - 2)) := by
      dsimp only [ε, δ]; rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hn0.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
      congr 1; field_simp [hN_pos.ne']; ring
    have hsqrt : Real.sqrt ((n : ℝ) * κ * (ε n) ^ (N - 2)) =
        Real.sqrt κ * (n : ℝ) ^ (1 / (N : ℝ) + δ * ((N : ℝ) - 2) / 2) := by
      rw [show (n : ℝ) * κ * (ε n) ^ (N - 2) = κ * ((n : ℝ) * (ε n) ^ (N - 2)) by ring,
        hpow, Real.sqrt_mul hκ_pos.le,
        Real.sqrt_eq_rpow ((n : ℝ) ^ (2 / (N : ℝ) + δ * ((N : ℝ) - 2))),
        ← Real.rpow_mul hn0.le]
      congr 2; ring
    dsimp only [E]
    rw [hsqrt, show (8 * Real.sqrt 2) / (Real.sqrt κ *
          (n : ℝ) ^ (1 / (N : ℝ) + δ * ((N : ℝ) - 2) / 2)) =
        (8 * Real.sqrt 2 / Real.sqrt κ) *
          (n : ℝ) ^ (-(1 / (N : ℝ) + δ * ((N : ℝ) - 2) / 2)) by
        rw [Real.rpow_neg hn0.le, div_eq_mul_inv, mul_inv]; ring,
      ← mul_assoc, mul_comm ((n : ℝ) ^ ((1 : ℝ) / N)), mul_assoc, ← Real.rpow_add hn0]
    congr 2; ring
  · obtain ⟨hleft, hright⟩ := hN_fit n ((le_max_right _ _).trans hn)
    have hε_pos : 0 < ε n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
    refine ⟨hleft, hright, fun d ↦ step3_cell_outer_bound hσ hκ_pos hε_pos hleft hright
      hκ_lb hn1 (Nat.floor ((n : ℝ) * ψ'r) + d.val)⟩

private lemma cellError_bound_not_mem_L_max {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {N D : ℕ} (hN3 : 3 ≤ N)
    {ξ τ₀ τ₁ κ r0 : ℝ} (hκ_pos : 0 < κ) (hτ_left : τ₀ < ξ) (hτ_right : ξ < τ₁)
    (hψ''_ne : ∀ θ ∈ Icc τ₀ τ₁, θ ≠ ξ → iteratedDeriv 2 (blaschkeArg σ) θ ≠ 0)
    (hderiv_ne : blaschkeArgDeriv σ ξ ≠ blaschkeArgDeriv σ r0)
    (hr0_pos : 0 < blaschkeArgDeriv σ r0)
    (hκ_lb : ∀ θ ∈ Icc τ₀ τ₁, κ * |θ - ξ| ^ (N - 2) ≤ |iteratedDeriv 2 (blaschkeArg σ) θ|) :
    ∃ η : ℝ, ∃ N₀ : ℕ, ∃ E : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * E n) atTop (𝓝 0) ∧
      ∀ n : ℕ, N₀ ≤ n → 1 ≤ n → τ₀ < ξ - η ∧ ξ + η < τ₁ ∧
        ∀ d : Fin D,
          ‖∫ θ in (ξ - η)..(ξ + η),
            blaschkeOsc σ n (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ r0) + d.val) θ‖ ≤ E n ∧
          ‖∫ θ in τ₀..(ξ - η),
            blaschkeOsc σ n (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ r0) + d.val) θ‖ +
            ‖∫ θ in (ξ + η)..τ₁,
              blaschkeOsc σ n (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ r0) + d.val) θ‖ ≤ E n := by
  obtain ⟨η, hη_pos, hleft, hright, C₂, hC₂_nn, N₂, hB₂⟩ :=
    step2_case1_bound hσ hτ_left hτ_right hψ''_ne hderiv_ne hr0_pos (D := D)
  have hN_pos : (0 : ℝ) < N := by positivity
  let μ₀ : ℝ := κ * η ^ (N - 2)
  have hμ₀_pos : 0 < μ₀ := mul_pos hκ_pos (pow_pos hη_pos _)
  let E : ℕ → ℝ := fun n ↦ max (C₂ / (n : ℝ)) (8 * Real.sqrt 2 / Real.sqrt (μ₀ * (n : ℝ)))
  refine ⟨η, max 1 N₂, E, ?_, fun n hn hn1 ↦ ?_⟩
  · have hexp_lin : 0 < 1 - 1 / (N : ℝ) := by
      have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      rw [sub_pos, div_lt_one hN_pos]; exact this
    have hexp_sqrt : 0 < 1 / 2 - 1 / (N : ℝ) := by
      have : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
      rw [sub_pos, div_lt_div_iff₀ hN_pos zero_lt_two]; linarith
    have htA : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * (C₂ / (n : ℝ))) atTop (𝓝 0) := by
      have ht := (tendsto_natCast_rpow_neg_atTop hexp_lin).const_mul C₂
      rw [mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn'
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
      rw [show C₂ / (n : ℝ) = C₂ * (n : ℝ) ^ (-1 : ℝ) by rw [div_eq_mul_inv, Real.rpow_neg_one],
        ← mul_assoc, mul_comm _ C₂, mul_assoc, ← Real.rpow_add hn0]
      congr 2; ring
    have htB : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) *
        (8 * Real.sqrt 2 / Real.sqrt (μ₀ * (n : ℝ)))) atTop (𝓝 0) := by
      have ht :=
        (tendsto_natCast_rpow_neg_atTop hexp_sqrt).const_mul (8 * Real.sqrt 2 / Real.sqrt μ₀)
      rw [mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn'
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
      rw [Real.sqrt_mul hμ₀_pos.le, Real.sqrt_eq_rpow (n : ℝ),
        show 8 * Real.sqrt 2 / (Real.sqrt μ₀ * (n : ℝ) ^ (1 / 2 : ℝ)) =
          (8 * Real.sqrt 2 / Real.sqrt μ₀) * (n : ℝ) ^ (-(1 / 2 : ℝ)) by
          rw [Real.rpow_neg hn0.le, div_eq_mul_inv, mul_inv]; ring,
        ← mul_assoc, mul_comm ((n : ℝ) ^ ((1 : ℝ) / N)), mul_assoc, ← Real.rpow_add hn0]
      congr 2; ring
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * (C₂ / (n : ℝ)) +
        (n : ℝ) ^ ((1 : ℝ) / N) * (8 * Real.sqrt 2 / Real.sqrt (μ₀ * (n : ℝ)))) atTop (𝓝 0) := by
      simpa using htA.add htB
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (le_trans (div_nonneg hC₂_nn (Nat.cast_nonneg n)) (le_max_left _ _))) ?_ hadd
    filter_upwards with n
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (div_nonneg hC₂_nn (Nat.cast_nonneg n))))
  · refine ⟨hleft, hright, fun d ↦ ⟨(hB₂ n ((le_max_right _ _).trans hn) d).trans
      (le_max_left _ _), ?_⟩⟩
    have hb := step3_cell_outer_bound hσ hκ_pos hη_pos hleft hright hκ_lb hn1
      (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ r0) + d.val)
    rw [show (n : ℝ) * κ * η ^ (N - 2) = μ₀ * (n : ℝ) by dsimp only [μ₀]; ring] at hb
    exact hb.trans (le_max_right _ _)

private lemma cellError_bound_lt_max {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {N Nl D : ℕ} (hNl3 : 3 ≤ Nl) (hNl_lt : Nl < N)
    {ξ τ₀ τ₁ κ : ℝ} (hκ_pos : 0 < κ) (hτ_left : τ₀ < ξ) (hτ_right : ξ < τ₁)
    (hκ_lb : ∀ θ ∈ Icc τ₀ τ₁, κ * |θ - ξ| ^ (Nl - 2) ≤ |iteratedDeriv 2 (blaschkeArg σ) θ|)
    (ψ'r : ℝ) :
    let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 : ℝ) / (Nl : ℝ))
    ∃ N₀ : ℕ, ∃ E : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * E n) atTop (𝓝 0) ∧
      ∀ n : ℕ, N₀ ≤ n → 1 ≤ n → τ₀ < ξ - ε n ∧ ξ + ε n < τ₁ ∧
        ∀ d : Fin D,
          ‖∫ θ in (ξ - ε n)..(ξ + ε n),
            blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ'r) + d.val) θ‖ ≤ E n ∧
          ‖∫ θ in τ₀..(ξ - ε n), blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ'r) + d.val) θ‖ +
            ‖∫ θ in (ξ + ε n)..τ₁, blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ'r) + d.val) θ‖ ≤
            E n := by
  intro ε
  have hNl_pos : (0 : ℝ) < Nl := by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_natCast_rpow_neg_atTop (one_div_pos.mpr hNl_pos)).congr fun n ↦ by
      dsimp only [ε]; congr 1; ring
  obtain ⟨N_fit, hN_fit⟩ := eventually_cell_fit hτ_left hτ_right hε_lim
  let C_out : ℝ := max 2 (8 * Real.sqrt 2 / Real.sqrt κ)
  let E : ℕ → ℝ := fun n ↦ C_out * (n : ℝ) ^ (-(1 : ℝ) / (Nl : ℝ))
  refine ⟨max 1 N_fit, E, ?_, fun n hn hn1 ↦ ?_⟩
  · have hexp : 0 < 1 / (Nl : ℝ) - 1 / (N : ℝ) :=
      sub_pos.mpr (div_lt_div_of_pos_left zero_lt_one hNl_pos (by exact_mod_cast hNl_lt))
    have ht := (tendsto_natCast_rpow_neg_atTop hexp).const_mul C_out
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn'
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
    dsimp only [E]; rw [← mul_assoc, mul_comm _ C_out, mul_assoc, ← Real.rpow_add hn0]
    congr 2; ring
  · obtain ⟨hleft, hright⟩ := hN_fit n ((le_max_right _ _).trans hn)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hε_pos : 0 < ε n := Real.rpow_pos_of_pos hn0 _
    refine ⟨hleft, hright, fun d ↦ ⟨?_, ?_⟩⟩
    · have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := ξ - ε n) (b := ξ + ε n)
        (f := blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ'r) + d.val)) fun θ _ ↦ by
        dsimp only [blaschkeOsc]; rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
      rw [one_mul, show ξ + ε n - (ξ - ε n) = 2 * ε n by ring,
        abs_of_pos (mul_pos zero_lt_two hε_pos)] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn0.le _))
    · have hb := step3_cell_outer_bound hσ hκ_pos hε_pos hleft hright hκ_lb hn1
        (Nat.floor ((n : ℝ) * ψ'r) + d.val)
      have hpow : (n : ℝ) * (ε n) ^ (Nl - 2) = (n : ℝ) ^ ((2 : ℝ) / (Nl : ℝ)) := by
        dsimp only [ε]; rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hn0.le]
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0, Nat.cast_sub (by omega : 2 ≤ Nl), Nat.cast_ofNat]
        congr 1; field_simp [hNl_pos.ne']; ring
      have hsqrt : 8 * Real.sqrt 2 / Real.sqrt ((n : ℝ) * κ * (ε n) ^ (Nl - 2)) =
          (8 * Real.sqrt 2 / Real.sqrt κ) * (n : ℝ) ^ (-(1 : ℝ) / (Nl : ℝ)) := by
        rw [show (n : ℝ) * κ * (ε n) ^ (Nl - 2) = κ * ((n : ℝ) * (ε n) ^ (Nl - 2)) by ring,
          hpow, Real.sqrt_mul hκ_pos.le, Real.sqrt_eq_rpow ((n : ℝ) ^ ((2 : ℝ) / (Nl : ℝ))),
          ← Real.rpow_mul hn0.le,
          show ((2 : ℝ) / (Nl : ℝ)) * (1 / 2 : ℝ) = (1 : ℝ) / (Nl : ℝ) by ring,
          show 8 * Real.sqrt 2 / (Real.sqrt κ * (n : ℝ) ^ ((1 : ℝ) / (Nl : ℝ))) =
            (8 * Real.sqrt 2 / Real.sqrt κ) * (n : ℝ) ^ (-(1 : ℝ) / (Nl : ℝ)) by
            rw [show -(1 : ℝ) / (Nl : ℝ) = -((1 : ℝ) / (Nl : ℝ)) by ring,
              Real.rpow_neg hn0.le, div_eq_mul_inv, mul_inv]; ring]
      rw [hsqrt] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn0.le _))

private lemma large_n_lower_bound {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {s N D : ℕ} (hN3 : 3 ≤ N) (hD_pos : 0 < D)
    {ξ : Fin s → ℝ} {L : Finset (Fin s)} {r : Fin s} {idx : Fin D ↪o Fin s}
    (hidx_mem : ∀ j, idx j ∈ L) (hidx_surj : ∀ l ∈ L, ∃ j : Fin D, idx j = l)
    (τ : ℕ → ℝ) (hτ0 : τ 0 = 0) (hτs : τ s = 2 * Real.pi)
    (hτ_mem : ∀ i ≤ s, τ i ∈ Icc (0 : ℝ) (2 * Real.pi))
    (C_V : ℝ) (hC_V_pos : 0 < C_V) {v : Fin D → ℂ}
    (hV_bound : ∀ u : Fin D → ℂ, ∃ d : Fin D,
      ‖u ⟨0, hD_pos⟩‖ ≤ C_V * ‖∑ j : Fin D, v j ^ d.val * u j‖)
    (B₁ : Fin D → ℕ → ℝ)
    (hB₁_lim : ∀ j, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * B₁ j n) atTop (𝓝 0))
    (hB₁_bound : ∀ (j : Fin D) (n : ℕ), 1 ≤ n →
      0 ≤ ξ (idx j) - (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) →
      ξ (idx j) + (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) ≤ 2 * Real.pi →
      ∀ d : Fin D,
        ‖(∫ θ in (ξ (idx j) - (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)))..
            (ξ (idx j) + (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ))),
            blaschkeOsc σ n (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ (ξ r)) + d.val) θ) -
          Complex.exp (Complex.I * (((n : ℝ) * blaschkeArg σ (ξ (idx j)) -
              (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ (ξ r)) : ℝ) * ξ (idx j) : ℝ) : ℂ)) *
            v j ^ d.val * (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) *
            gammaMainTerm N (iteratedDeriv N (blaschkeArg σ) (ξ (idx j)) / (N ! : ℝ))‖ ≤ B₁ j n)
    (ε : Fin s → ℕ → ℝ) (N_cell : Fin s → ℕ) (E_cell : Fin s → ℕ → ℝ)
    (hε_L : ∀ l ∈ L, ∀ n, ε l n = (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)))
    (hE_lim : ∀ l, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * E_cell l n) atTop (𝓝 0))
    (hE_bound : ∀ l n, N_cell l ≤ n → 1 ≤ n →
      τ l.val < ξ l - ε l n ∧ ξ l + ε l n < τ (l.val + 1) ∧
      ∀ d : Fin D,
        (l ∉ L → ‖∫ θ in (ξ l - ε l n)..(ξ l + ε l n),
          blaschkeOsc σ n (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ (ξ r)) + d.val) θ‖ ≤
          E_cell l n) ∧
        ‖∫ θ in τ l.val..(ξ l - ε l n),
          blaschkeOsc σ n (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ (ξ r)) + d.val) θ‖ +
          ‖∫ θ in (ξ l + ε l n)..τ (l.val + 1),
            blaschkeOsc σ n (Nat.floor ((n : ℝ) * blaschkeArgDeriv σ (ξ r)) + d.val) θ‖ ≤
          E_cell l n)
    (hj₀_ne : iteratedDeriv N (blaschkeArg σ) (ξ (idx ⟨0, hD_pos⟩)) ≠ 0) :
    ∃ N₂ : ℕ, ∃ c_asymp : ℝ, 0 < c_asymp ∧ ∀ n : ℕ, N₂ ≤ n →
      c_asymp * (n : ℝ) ^ (-(1 : ℝ) / N) ≤ blaschkeFourierLinfty σ n := by
  classical
  let ψ := blaschkeArg σ
  let ψ' := blaschkeArgDeriv σ
  let j₀ : Fin D := ⟨0, hD_pos⟩
  let A₀ : ℝ := ‖gammaMainTerm N (iteratedDeriv N ψ (ξ (idx j₀)) / (N ! : ℝ))‖
  have hA₀_pos : 0 < A₀ :=
    norm_gammaMainTerm_pos hN3 (div_ne_zero hj₀_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))
  let c_main : ℝ := A₀ / C_V
  have hc_main_pos : 0 < c_main := div_pos hA₀_pos hC_V_pos
  let E_tot : ℕ → ℝ := fun n ↦ (∑ j : Fin D, B₁ j n) + 2 * ∑ l : Fin s, E_cell l n
  have hE_tot_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * E_tot n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ∑ j : Fin D, (n : ℝ) ^ ((1 : ℝ) / N) * B₁ j n) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hB₁_lim j
    have h2 : Tendsto (fun n : ℕ ↦ 2 * ∑ l : Fin s, (n : ℝ) ^ ((1 : ℝ) / N) * E_cell l n)
        atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun l _ ↦ hE_lim l).const_mul 2
    have hsum := h1.add h2; rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_; dsimp only [E_tot]; simp_rw [← Finset.mul_sum]; ring
  obtain ⟨N_small, hN_small⟩ :=
    (hE_tot_lim.eventually (gt_mem_nhds (half_pos hc_main_pos))).exists_forall_of_atTop
  let N₂ : ℕ := max 1 (max N_small (Finset.univ.sup N_cell))
  refine ⟨N₂, c_main / (4 * Real.pi), by positivity, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_small : N_small ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_cell : ∀ l : Fin s, N_cell l ≤ n := fun l ↦
    (Finset.le_sup (f := N_cell) (Finset.mem_univ l)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let k₀ : ℕ := Nat.floor ((n : ℝ) * ψ' (ξ r))
  let u : Fin D → ℂ := fun j ↦
    Complex.exp (Complex.I * (((n : ℝ) * ψ (ξ (idx j)) - (k₀ : ℝ) * ξ (idx j) : ℝ) : ℂ)) *
      (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) *
      gammaMainTerm N (iteratedDeriv N ψ (ξ (idx j)) / (N ! : ℝ))
  obtain ⟨d, hd_bound⟩ := hV_bound u
  have hu0_norm : ‖u j₀‖ = A₀ * (n : ℝ) ^ (-(1 : ℝ) / N) := by
    dsimp only [u, A₀]
    rw [norm_mul, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]; ring
  have hV_lb : c_main * (n : ℝ) ^ (-(1 : ℝ) / N) ≤ ‖∑ j : Fin D, v j ^ d.val * u j‖ := by
    dsimp only [c_main]; rw [div_mul_eq_mul_div, ← hu0_norm]
    calc ‖u j₀‖ / C_V ≤ (C_V * ‖∑ j : Fin D, v j ^ d.val * u j‖) / C_V :=
          div_le_div_of_nonneg_right hd_bound hC_V_pos.le
      _ = ‖∑ j : Fin D, v j ^ d.val * u j‖ := mul_div_cancel_left₀ _ hC_V_pos.ne'
  let kd : ℕ := k₀ + d.val
  let g : ℝ → ℂ := blaschkeOsc σ n kd
  have hg_cont : Continuous g := continuous_blaschkeOsc hσ n kd
  have hsplit_all : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∑ l : Fin s, ((∫ θ in τ l.val..(ξ l - ε l n), g θ) +
        (∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ) +
        (∫ θ in (ξ l + ε l n)..τ (l.val + 1), g θ)) := by
    have hsum_cells : ∑ l : Fin s, ∫ θ in τ l.val..τ (l.val + 1), g θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∫ θ in τ i..τ (i + 1), g θ)]
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := τ) (n := s) (f := g) fun _ _ ↦ hg_cont.intervalIntegrable _ _
      rwa [hτ0, hτs] at h
    rw [← hsum_cells]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  have hsplit_L : (∑ l : Fin s, ∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ) =
      (∑ l ∈ L, ∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin s ↦ l ∉ L),
          ∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin s ↦ l ∈ L)
      (fun l ↦ ∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ)).symm
    rwa [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
  have hL_sum_eq : ∑ l ∈ L, ∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ =
      ∑ j : Fin D, ∫ θ in (ξ (idx j) - ε (idx j) n)..(ξ (idx j) + ε (idx j) n), g θ :=
    (Finset.sum_bij (fun (j : Fin D) _ ↦ idx j) (fun j _ ↦ hidx_mem j)
      (fun _ _ _ _ h ↦ idx.injective h) (fun l hl ↦ let ⟨j, hj⟩ := hidx_surj l hl
        ⟨j, Finset.mem_univ _, hj⟩) (fun _ _ ↦ rfl)).symm
  have hstep1_err : ‖(∑ l ∈ L, ∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ) -
        ∑ j : Fin D, v j ^ d.val * u j‖ ≤ ∑ j : Fin D, B₁ j n := by
    rw [hL_sum_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hj_cell := hE_bound (idx j) n (hn_cell (idx j)) hn1
    have hj_left : 0 ≤ ξ (idx j) - ε (idx j) n :=
      (hτ_mem (idx j).val (idx j).isLt.le).1.trans hj_cell.1.le
    have hj_right : ξ (idx j) + ε (idx j) n ≤ 2 * Real.pi :=
      hj_cell.2.1.le.trans (hτ_mem ((idx j).val + 1) (idx j).isLt).2
    have hεj := hε_L (idx j) (hidx_mem j) n
    have hbd := hB₁_bound j n hn1 (hεj ▸ hj_left) (hεj ▸ hj_right) d
    rw [← hεj] at hbd; refine hbd.trans_eq' ?_; congr 1; congr 1; dsimp only [u, kd, k₀]; ring
  have hstep2_err : ‖∑ l ∈ Finset.univ.filter (fun l : Fin s ↦ l ∉ L),
        ∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ‖ ≤ ∑ l : Fin s, E_cell l n :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun l hl ↦
      ((hE_bound l n (hn_cell l) hn1).2.2 d).1 (Finset.mem_filter.mp hl).2).trans <|
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ ↦
        (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
          ((hE_bound l n (hn_cell l) hn1).2.2 d).2
  have hstep3_err : ‖∑ l : Fin s, ((∫ θ in τ l.val..(ξ l - ε l n), g θ) +
          ∫ θ in (ξ l + ε l n)..τ (l.val + 1), g θ)‖ ≤ ∑ l : Fin s, E_cell l n :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦
      (norm_add_le _ _).trans ((hE_bound l n (hn_cell l) hn1).2.2 d).2)
  have hE_tot_small : E_tot n < (c_main / 2) * (n : ℝ) ^ (-(1 : ℝ) / N) := by
    have hinv : (n : ℝ) ^ (-(1 : ℝ) / N) * (n : ℝ) ^ ((1 : ℝ) / N) = 1 := by
      rw [← Real.rpow_add hn_pos, show -(1 : ℝ) / N + 1 / N = 0 by ring, Real.rpow_zero]
    calc E_tot n = (n : ℝ) ^ (-(1 : ℝ) / N) * ((n : ℝ) ^ ((1 : ℝ) / N) * E_tot n) := by
          rw [← mul_assoc, hinv, one_mul]
      _ < (n : ℝ) ^ (-(1 : ℝ) / N) * (c_main / 2) :=
          mul_lt_mul_of_pos_left (hN_small n hn_small) (Real.rpow_pos_of_pos hn_pos _)
      _ = (c_main / 2) * (n : ℝ) ^ (-(1 : ℝ) / N) := by ring
  let M_term : ℂ := ∑ j : Fin D, v j ^ d.val * u j
  let R₁ : ℂ := (∑ l ∈ L, ∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ) - M_term
  let R₂ : ℂ := ∑ l ∈ Finset.univ.filter (fun l : Fin s ↦ l ∉ L),
    ∫ θ in (ξ l - ε l n)..(ξ l + ε l n), g θ
  let R₃ : ℂ := ∑ l : Fin s, ((∫ θ in τ l.val..(ξ l - ε l n), g θ) +
    ∫ θ in (ξ l + ε l n)..τ (l.val + 1), g θ)
  have hdecomp : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = M_term + (R₁ + R₂ + R₃) := by
    rw [hsplit_all]; dsimp only [M_term, R₁, R₂, R₃]; simp_rw [Finset.sum_add_distrib]
    rw [hsplit_L]; ring
  have hint_lb : (c_main / 2) * (n : ℝ) ^ (-(1 : ℝ) / N) ≤
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g θ‖ := by
    have h1 : ‖M_term‖ ≤ ‖M_term + (R₁ + R₂ + R₃)‖ + ‖R₁ + R₂ + R₃‖ := by
      conv_lhs => rw [show M_term = (M_term + (R₁ + R₂ + R₃)) - (R₁ + R₂ + R₃) by ring]
      exact norm_sub_le _ _
    have h2 : ‖R₁ + R₂ + R₃‖ ≤ ‖R₁‖ + ‖R₂‖ + ‖R₃‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [← hdecomp] at h1
    have h3 : ‖R₁‖ + ‖R₂‖ + ‖R₃‖ ≤ E_tot n := by dsimp only [E_tot]; linarith
    linarith
  have hcoeff_lb : (c_main / (4 * Real.pi)) * (n : ℝ) ^ (-(1 : ℝ) / N) ≤
      ‖blaschkeFourierCoeff σ n kd‖ := by
    rw [blaschkeFourierCoeff_eq_exp_arg hσ, norm_mul, norm_inv]
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hnorm_pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg hpi.le]
    rw [hnorm_pi]
    calc (c_main / (4 * Real.pi)) * (n : ℝ) ^ (-(1 : ℝ) / N)
        = (2 * Real.pi)⁻¹ * ((c_main / 2) * (n : ℝ) ^ (-(1 : ℝ) / N)) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g θ‖ :=
          mul_le_mul_of_nonneg_left hint_lb (inv_nonneg.mpr hpi.le)
  exact hcoeff_lb.trans (norm_blaschkeFourierCoeff_le_blaschkeFourierLinfty hσ n kd)

private lemma blaschkeFourierLinfty_lower_bound_of_deriv2_zero_ne_zero {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0)
    (h0 : iteratedDeriv 2 (blaschkeArg σ) 0 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder σ : ℝ)) ≤ blaschkeFourierLinfty σ n := by
  classical
  have hm_pos : 0 < m := Fin.pos_iff_nonempty.mpr ⟨hne.choose⟩
  obtain ⟨s, hs, ξ, N_, hξ_mono, hξ_Ico, hξ_zeros, hN_spec, hN_sup⟩ :=
    exists_strictMono_zeros_blaschkeArg hσ hne
  let ψ := blaschkeArg σ; let ψ' := blaschkeArgDeriv σ; let N := blaschkeMaxOrder σ
  have hN3 : 3 ≤ N := three_le_blaschkeMaxOrder hσ hne
  obtain ⟨τ, hτ0, hτs, hξ_Ioo, hτ_lr, hτ_mem, hψ''_cell_ne⟩ :=
    cellMidpoints_spec hσ h0 hs hξ_mono hξ_Ico hξ_zeros hN_spec
  have hnonempty : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin s))
    Finset.univ_nonempty N_
  have hrN : N_ r = N := by dsimp only [N]; rw [hN_sup, hr_eq]
  let L : Finset (Fin s) := Finset.univ.filter (fun l ↦ N_ l = N ∧ ψ' (ξ l) = ψ' (ξ r))
  have hr_mem_L : r ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrN, rfl⟩
  let D : ℕ := L.card
  have hD_pos : 0 < D := Finset.card_pos.mpr ⟨r, hr_mem_L⟩
  let idx : Fin D ↪o Fin s := L.orderEmbOfFin rfl
  have hidx_mem : ∀ j : Fin D, idx j ∈ L := fun j ↦ by
    have : idx j ∈ range idx := ⟨j, rfl⟩
    rwa [Finset.range_orderEmbOfFin L rfl] at this
  have hidx_surj : ∀ l ∈ L, ∃ j : Fin D, idx j = l := fun l hl ↦ by
    change l ∈ (L : Set (Fin s)) at hl
    rwa [← Finset.range_orderEmbOfFin L rfl] at hl
  let v : Fin D → ℂ := fun j ↦ Complex.exp (-(Complex.I * (ξ (idx j) : ℂ)))
  have hv_inj : Function.Injective v := fun j₁ j₂ hveq ↦ by
    have hexp : Complex.exp (((ξ (idx j₁) - ξ (idx j₂) : ℝ) : ℂ) * Complex.I) = 1 := by
      calc Complex.exp (((ξ (idx j₁) - ξ (idx j₂) : ℝ) : ℂ) * Complex.I)
          = Complex.exp (-(Complex.I * (ξ (idx j₂) : ℂ))) *
              Complex.exp (Complex.I * (ξ (idx j₁) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = Complex.exp (-(Complex.I * (ξ (idx j₁) : ℂ))) *
              Complex.exp (Complex.I * (ξ (idx j₁) : ℂ)) := by
            dsimp only [v] at hveq; rw [← hveq]
        _ = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have hdiff : ξ (idx j₁) - ξ (idx j₂) = (k : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (by
        calc ((ξ (idx j₁) - ξ (idx j₂) : ℝ) : ℂ) * Complex.I =
              (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring))
    have h1 := hξ_Ioo (idx j₁); have h2 := hξ_Ioo (idx j₂)
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
    subst hk0; simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hdiff
    exact idx.injective (hξ_mono.injective hdiff)
  obtain ⟨C_V, hC_V_pos, hV_bound⟩ := vandermonde_max_lower_bound hD_pos hv_inj
  have hstep1_all : ∀ j : Fin D, ∃ B : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * B n) atTop (𝓝 0) ∧
      ∀ (n : ℕ), 1 ≤ n →
        0 ≤ ξ (idx j) - (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) →
        ξ (idx j) + (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) ≤ 2 * Real.pi →
        ∀ d : Fin D,
          ‖(∫ θ in (ξ (idx j) - (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ)))..
              (ξ (idx j) + (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ))),
              blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ' (ξ r)) + d.val) θ) -
            Complex.exp (Complex.I * (((n : ℝ) * ψ (ξ (idx j)) -
                (Nat.floor ((n : ℝ) * ψ' (ξ r)) : ℝ) * ξ (idx j) : ℝ) : ℂ)) *
              v j ^ d.val * (((n : ℝ) ^ (-(1 : ℝ) / N) : ℝ) : ℂ) *
              gammaMainTerm N (iteratedDeriv N ψ (ξ (idx j)) / (N ! : ℝ))‖ ≤ B n := fun j ↦ by
    have hjL := Finset.mem_filter.mp (hidx_mem j)
    exact step1_local_asymptotic hσ hN3 (hξ_Ioo (idx j))
      (fun r' hr2 hrN' ↦ (hN_spec (idx j)).2.1 r' hr2 (hjL.2.1 ▸ hrN'))
      (hjL.2.1 ▸ (hN_spec (idx j)).2.2) hjL.2.2 hD_pos (blaschkeArgDeriv_pos hm_pos hσ (ξ r))
  choose B₁ hB₁_lim hB₁_bound using hstep1_all
  have hcell_all : ∀ l : Fin s, ∃ ε : ℕ → ℝ, ∃ N_l₀ : ℕ, ∃ E_l : ℕ → ℝ,
      (l ∈ L → ∀ n : ℕ, ε n = (n : ℝ) ^ ((1 : ℝ) / (4 * (N : ℝ) ^ 2) - 1 / (N : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / N) * E_l n) atTop (𝓝 0) ∧
      ∀ n : ℕ, N_l₀ ≤ n → 1 ≤ n →
        τ l.val < ξ l - ε n ∧ ξ l + ε n < τ (l.val + 1) ∧
        ∀ d : Fin D,
          (l ∉ L → ‖∫ θ in (ξ l - ε n)..(ξ l + ε n),
            blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ' (ξ r)) + d.val) θ‖ ≤ E_l n) ∧
          ‖∫ θ in τ l.val..(ξ l - ε n),
            blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ' (ξ r)) + d.val) θ‖ +
            ‖∫ θ in (ξ l + ε n)..τ (l.val + 1),
              blaschkeOsc σ n (Nat.floor ((n : ℝ) * ψ' (ξ r)) + d.val) θ‖ ≤ E_l n := fun l ↦ by
    have hNl_le : N_ l ≤ N := by
      dsimp only [N]; rw [hN_sup]; exact Finset.le_sup (Finset.mem_univ l)
    obtain ⟨κ, hκ_pos, hκ_lb⟩ := deriv2_lower_bound_on_cell hσ (hτ_mem l.val l.isLt.le).1
      (hτ_lr l).1 (hτ_lr l).2 (hτ_mem (l.val + 1) l.isLt).2 (hψ''_cell_ne l)
      (hN_spec l).1 (hN_spec l).2.1 (hN_spec l).2.2
    by_cases hlL : l ∈ L
    · have hlN : N_ l = N := (Finset.mem_filter.mp hlL).2.1
      obtain ⟨N₀, E, hlim, hb⟩ := cellError_bound_mem_L hσ hN3 (D := D) hκ_pos
        (hτ_lr l).1 (hτ_lr l).2 (hlN ▸ hκ_lb) (ψ' (ξ r))
      exact ⟨_, N₀, E, fun _ _ ↦ rfl, hlim, fun n hn hn1 ↦
        ⟨(hb n hn hn1).1, (hb n hn hn1).2.1, fun d ↦
          ⟨fun hnot ↦ absurd hlL hnot, (hb n hn hn1).2.2 d⟩⟩⟩
    · by_cases hlN : N_ l = N
      · have hne_deriv : ψ' (ξ l) ≠ ψ' (ξ r) := fun h ↦
          hlL (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlN, h⟩)
        obtain ⟨η, N₀, E, hlim, hb⟩ := cellError_bound_not_mem_L_max hσ hN3 (D := D) hκ_pos
          (hτ_lr l).1 (hτ_lr l).2 (hψ''_cell_ne l) hne_deriv
          (blaschkeArgDeriv_pos hm_pos hσ (ξ r)) (hlN ▸ hκ_lb)
        exact ⟨fun _ ↦ η, N₀, E, fun h ↦ absurd h hlL, hlim, fun n hn hn1 ↦
          ⟨(hb n hn hn1).1, (hb n hn hn1).2.1, fun d ↦
            ⟨fun _ ↦ ((hb n hn hn1).2.2 d).1, ((hb n hn hn1).2.2 d).2⟩⟩⟩
      · obtain ⟨N₀, E, hlim, hb⟩ := cellError_bound_lt_max hσ (D := D) (hN_spec l).1
          (lt_of_le_of_ne hNl_le hlN) hκ_pos (hτ_lr l).1 (hτ_lr l).2 hκ_lb (ψ' (ξ r))
        exact ⟨_, N₀, E, fun h ↦ absurd h hlL, hlim, fun n hn hn1 ↦
          ⟨(hb n hn hn1).1, (hb n hn hn1).2.1, fun d ↦
            ⟨fun _ ↦ ((hb n hn hn1).2.2 d).1, ((hb n hn hn1).2.2 d).2⟩⟩⟩
  choose ε N_cell E_cell hε_L hE_lim hE_bound using hcell_all
  have hj₀_ne : iteratedDeriv N ψ (ξ (idx ⟨0, hD_pos⟩)) ≠ 0 :=
    (Finset.mem_filter.mp (hidx_mem ⟨0, hD_pos⟩)).2.1 ▸ (hN_spec (idx ⟨0, hD_pos⟩)).2.2
  obtain ⟨N₂, c_asymp, hc_asymp_pos, hlarge⟩ := large_n_lower_bound hσ hN3 hD_pos hidx_mem
    hidx_surj τ hτ0 hτs hτ_mem C_V hC_V_pos hV_bound B₁ hB₁_lim hB₁_bound ε N_cell E_cell
    hε_L hE_lim hE_bound hj₀_ne
  let ratios : ℕ → ℝ := fun n ↦ blaschkeFourierLinfty σ n / (n : ℝ) ^ (-(1 : ℝ) / N)
  have hratios_pos : ∀ n, 1 ≤ n → 0 < ratios n := fun n hn ↦
    div_pos (blaschkeFourierLinfty_pos hσ n) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  let S_fin : Finset ℕ := insert 1 (Finset.Ico 1 N₂)
  let c : ℝ := min c_asymp (S_fin.inf' (Finset.insert_nonempty _ _) ratios)
  refine ⟨c, lt_min hc_asymp_pos ?_, fun n hn ↦ ?_⟩
  · rw [Finset.lt_inf'_iff]; intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hratios_pos 1 le_rfl
    · exact hratios_pos k (Finset.mem_Ico.mp hk').1
  · by_cases hbig : N₂ ≤ n
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans (hlarge n hbig)
    · push Not at hbig
      have hn_mem : n ∈ S_fin := Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hn, hbig⟩)
      have hc_le : c ≤ ratios n := (min_le_right _ _).trans (Finset.inf'_le ratios hn_mem)
      have hrpow_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / N) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
      calc c * (n : ℝ) ^ (-(1 : ℝ) / N) ≤ ratios n * (n : ℝ) ^ (-(1 : ℝ) / N) :=
            mul_le_mul_of_nonneg_right hc_le hrpow_pos.le
        _ = blaschkeFourierLinfty σ n := div_mul_cancel₀ _ hrpow_pos.ne'

/-- Lower bound half of the sharp asymptotic for the $\ell^\infty$-norm of Fourier coefficients of
powers of a finite Blaschke product: if all zeros of $B_\sigma$ lie in the open unit disc
$\mathbb{D}$ and at least one zero is nonzero, then there exists $c > 0$ such that
$c \cdot n^{-1 / \mathrm{blaschkeMaxOrder}\,\sigma} \le \|\widehat{B_\sigma^n}\|_{\ell^\infty}$
for all $n \ge 1$. -/
theorem blaschkeFourierLinfty_lower_bound {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder σ : ℝ)) ≤ blaschkeFourierLinfty σ n := by
  obtain ⟨α, h0⟩ := exists_rotateZeros_deriv2_zero_ne_zero hσ hne
  have hσ' : ∀ j, rotateZeros α σ j ∈ Metric.ball (0 : ℂ) 1 := rotateZeros_mem_ball α hσ
  have hne' : ∃ j, rotateZeros α σ j ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, mul_ne_zero (Complex.exp_ne_zero _) hj⟩
  obtain ⟨c, hc_pos, hc_bound⟩ :=
    blaschkeFourierLinfty_lower_bound_of_deriv2_zero_ne_zero hσ' hne' h0
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  rw [← blaschkeMaxOrder_rotateZeros α hσ hne, ← blaschkeFourierLinfty_rotateZeros α σ n]
  exact hc_bound n hn

end Papers.arxiv_2401_17520

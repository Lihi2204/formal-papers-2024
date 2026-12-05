module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Alternative Method for
   Estimating Betti Numbers", arXiv:2403.04686, https://arxiv.org/abs/2403.04686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2403_04686.BlockEncoding

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet Kernel, BHMT `8 / π²` Bound, and Hadamard Test

This module proves **Lemma 2** (`\label{lemma: rall}`, `main.tex:130–137`, citing Rall 2020)
unconditionally under standard Lean axioms by explicitly constructing and analyzing:

* The Dirichlet kernel `dirichletKernel M δ` and the sharp Brassard–Høyer–Mosca–Tapp (BHMT)
  lower bound `sinc_pair_ge_eight_div_pi_sq` (`≥ 8 / π²`).
* The Hadamard-test unitary `hadamardTestUnitary U U_ρ` combining an exact block encoding `U` of
  `A` with a purification unitary `U_ρ` of `ρ = Tr_M |Φ⟩⟨Φ|`, proving
  `hadamardTest_prob_false : measureProb Ψ {c = false} = (1 + Re(Tr(A ρ))) / 2`.
* The BHMT Quantum Amplitude Estimation unitary `qaeUnitary W i₀ good M` built on
  `Cslib.Quantum.qft M` and the Grover amplitude-amplification operator `groverOp W i₀ good`,
  proving `qae_success_prob_ge`: for every even `M ≥ 2`, the output estimate
  `qaeEstimate M y = sin²(π y / M)` lies within `π / M` of the true probability `a` with quantum
  measurement probability at least `8 / π²`.
* **Lemma 2** (`lemma_rall` and `lemma_rall_hermitian`): estimating `Tr(A ρ)` to additive error
  `ε > 0` with probability `≥ 8 / π²` and total gate cost `O((T_U + T_ρ) / ε)` (explicitly
  `≤ (4 π + 4) (T_U + T_ρ) / ε` for `0 < ε ≤ 1`).
-/

public section

namespace Papers.arxiv_2403_04686

open Matrix Finset
open scoped Kronecker

/-! ### Dirichlet Kernel and Sharp BHMT `8 / π²` Bound -/

/-- The normalized `M`-term Dirichlet kernel `M⁻¹ ∑_{k=0}^{M-1} exp(2π i k δ)`. -/
noncomputable def dirichletKernel (M : ℕ) (δ : ℝ) : ℂ :=
  ((M : ℂ)⁻¹) * ∑ k : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (δ : ℂ))

/-- Expansion of `dirichletKernel M δ` as the normalized exponential sum over `Fin M`. -/
theorem dirichletKernel_eq_sum (M : ℕ) (δ : ℝ) :
    dirichletKernel M δ =
      ((M : ℂ)⁻¹) * ∑ k : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (δ : ℂ)) := by
  unfold dirichletKernel
  rfl

/-- At `δ = 0`, `dirichletKernel M 0 = 1` for every `0 < M`. -/
theorem dirichletKernel_zero {M : ℕ} (hM : 0 < M) : dirichletKernel M 0 = 1 := by
  unfold dirichletKernel
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  simp [hM_ne]

/-- Negating the frequency conjugates the Dirichlet kernel, preserving its norm. -/
theorem norm_dirichletKernel_neg (M : ℕ) (δ : ℝ) :
    ‖dirichletKernel M (-δ)‖ = ‖dirichletKernel M δ‖ := by
  have hconj : dirichletKernel M (-δ) = star (dirichletKernel M δ) := by
    unfold dirichletKernel
    rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    push_cast
    ring
  rw [hconj, norm_star]

/-- Shifting `δ` by an integer leaves `dirichletKernel M δ` invariant. -/
theorem dirichletKernel_add_int (M : ℕ) (δ : ℝ) (m : ℤ) :
    dirichletKernel M (δ + m) = dirichletKernel M δ := by
  unfold dirichletKernel
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * ((δ + m : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (k.val : ℂ) * (δ : ℂ) +
      ((k.val : ℤ) * m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact norm of `exp(2π i x) - 1`: `‖exp(2π i x) - 1‖ = 2 * |sin(π x)|`. -/
private theorem norm_exp_two_pi_I_sub_one (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hfactor : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1 =
      Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
        (2 * Complex.I * (Real.sin (Real.pi * x) : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
        Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : (1 : ℂ) =
        Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h1, h2, ← mul_sub]
    congr 1
    have hneg : -((Real.pi * x : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I * (x : ℂ)) := by
      push_cast; ring
    have hpos : ((Real.pi * x : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I * (x : ℂ) := by
      push_cast; ring
    rw [hneg, hpos]
    have hi : (2 * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hi]
    linear_combination
      (Complex.exp (Real.pi * Complex.I * (x : ℂ)) -
        Complex.exp (-(Real.pi * Complex.I * (x : ℂ)))) * Complex.I_sq
  rw [hfactor, norm_mul]
  have hunit : ‖Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
    have hcast : Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Closed-form squared norm of the Dirichlet kernel when `sin(π δ) ≠ 0`. -/
theorem norm_dirichletKernel_sq {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hsin : Real.sin (Real.pi * δ) ≠ 0) :
    ‖dirichletKernel M δ‖ ^ 2 =
      Real.sin (Real.pi * M * δ) ^ 2 / ((M : ℝ) ^ 2 * Real.sin (Real.pi * δ) ^ 2) := by
  unfold dirichletKernel
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (δ : ℂ))
  have hz_ne : z ≠ 1 := by
    intro h
    have h0 := norm_exp_two_pi_I_sub_one δ
    rw [show Complex.exp (2 * Real.pi * Complex.I * (δ : ℂ)) = z from rfl, h, sub_self,
      norm_zero] at h0
    have habs : |Real.sin (Real.pi * δ)| = 0 := by linarith
    exact hsin (abs_eq_zero.mp habs)
  have hsum : (∑ k : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (δ : ℂ))) =
      (z ^ M - 1) / (z - 1) := by
    have hpow : ∀ k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (δ : ℂ)) = z ^ k := by
      intro k
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (δ : ℂ)))]
    simp_rw [hpow]
    exact geom_sum_eq hz_ne M
  have hzM : z ^ M = Complex.exp (2 * Real.pi * Complex.I * ((M * δ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, norm_div, hzM,
    norm_exp_two_pi_I_sub_one (M * δ), norm_exp_two_pi_I_sub_one δ]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hring : Real.pi * (M * δ) = Real.pi * M * δ := by ring
  rw [hring, mul_pow, inv_pow, div_pow, mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp [hM_ne, hsin]

/-- Elementary lower bound `‖dirichletKernel M (u / M)‖² ≥ sin²(π u) / (π u)²` for `0 < u < 1`. -/
theorem norm_dirichletKernel_sq_ge_sinc {M : ℕ} (hM : 0 < M) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.sin (Real.pi * u) ^ 2 / (Real.pi * u) ^ 2 ≤ ‖dirichletKernel M (u / M)‖ ^ 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have harg_pos : 0 < Real.pi * (u / M) := by positivity
  have harg_lt : Real.pi * (u / M) < Real.pi := by
    have hdiv_lt : u / M < 1 := (div_lt_one hM_pos).mpr (lt_of_lt_of_le hu1 hM_ge)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * (u / M)) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  rw [norm_dirichletKernel_sq hM (ne_of_gt hsin_pos)]
  have hmul : Real.pi * M * (u / M) = Real.pi * u := by field_simp [ne_of_gt hM_pos]
  rw [hmul]
  have hsin_le : Real.sin (Real.pi * (u / M)) ≤ Real.pi * (u / M) :=
    Real.sin_le (le_of_lt harg_pos)
  have hdenom_le : (M : ℝ) ^ 2 * Real.sin (Real.pi * (u / M)) ^ 2 ≤ (Real.pi * u) ^ 2 := by
    have hsq : Real.sin (Real.pi * (u / M)) ^ 2 ≤ (Real.pi * (u / M)) ^ 2 := by
      nlinarith [hsin_pos]
    calc (M : ℝ) ^ 2 * Real.sin (Real.pi * (u / M)) ^ 2
        ≤ (M : ℝ) ^ 2 * (Real.pi * (u / M)) ^ 2 := by gcongr
      _ = (Real.pi * u) ^ 2 := by field_simp [ne_of_gt hM_pos]
  have hdenom_pos : 0 < (M : ℝ) ^ 2 * Real.sin (Real.pi * (u / M)) ^ 2 := by positivity
  exact div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hdenom_le

/-- Elementary cosine lower bound `1 - x² / 2 ≤ cos x` for all `x : ℝ`. -/
private theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    have hcs := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have ha := Real.abs_sin_le_abs (x := x / 2)
    have hsq : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 := by nlinarith [abs_nonneg (Real.sin (x / 2))]
    simpa only [sq_abs] using hsq
  linarith

/-- Half-interval BHMT bound for `u ∈ (0, 1/2]`. -/
private theorem sinc_pair_ge_eight_div_pi_sq_half {u : ℝ} (hu0 : 0 < u) (hu_half : u ≤ 1 / 2) :
    8 / Real.pi ^ 2 ≤
      Real.sin (Real.pi * u) ^ 2 / (Real.pi * u) ^ 2 +
        Real.sin (Real.pi * (1 - u)) ^ 2 / (Real.pi * (1 - u)) ^ 2 := by
  have hsymm : Real.sin (Real.pi * (1 - u)) = Real.sin (Real.pi * u) := by
    have : Real.pi * (1 - u) = Real.pi - Real.pi * u := by ring
    rw [this, Real.sin_pi_sub]
  rw [hsymm]
  by_cases hquarter : u ≤ 1 / 4
  · -- Concavity of `sin` on `[0, π / 2]`: `sin(π u) ≥ 4 u · sin(π / 4) = 2 √2 u`
    have hconc := strictConcaveOn_sin_Icc.concaveOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, le_of_lt Real.pi_pos⟩
    have hq_mem : Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have ha_nn : 0 ≤ 1 - 4 * u := by linarith
    have hb_nn : 0 ≤ 4 * u := by linarith
    have hab : (1 - 4 * u) + 4 * u = 1 := by ring
    have hsin_ge := hconc.2 h0_mem hq_mem ha_nn hb_nn hab
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_four] at hsin_ge
    have harg : 4 * u * (Real.pi / 4) = Real.pi * u := by ring
    rw [harg] at hsin_ge
    have hsq : 8 * u ^ 2 ≤ Real.sin (Real.pi * u) ^ 2 := by
      have h2 : 4 * u * (Real.sqrt 2 / 2) = 2 * Real.sqrt 2 * u := by ring
      rw [h2] at hsin_ge
      have hnn : 0 ≤ 2 * Real.sqrt 2 * u := by positivity
      calc 8 * u ^ 2 = (2 * Real.sqrt 2 * u) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        _ ≤ Real.sin (Real.pi * u) ^ 2 := by nlinarith
    have hfirst : 8 / Real.pi ^ 2 ≤ Real.sin (Real.pi * u) ^ 2 / (Real.pi * u) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsecond : 0 ≤ Real.sin (Real.pi * u) ^ 2 / (Real.pi * (1 - u)) ^ 2 := by positivity
    linarith
  · -- `1/4 < u ≤ 1/2`: set `t = 1/2 - u ∈ [0, 1/4]` and use `cos(π t) ≥ 1 - (π t)² / 2`
    push Not at hquarter
    set t : ℝ := 1 / 2 - u with ht_def
    have ht0 : 0 ≤ t := by linarith
    have htq : t ≤ 1 / 4 := by linarith
    have hcos_eq : Real.sin (Real.pi * u) = Real.cos (Real.pi * t) := by
      have : Real.pi * u = Real.pi / 2 - Real.pi * t := by rw [ht_def]; ring
      rw [this, Real.sin_pi_div_two_sub]
    rw [hcos_eq]
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hcos_lb : 1 - (Real.pi * t) ^ 2 / 2 ≤ Real.cos (Real.pi * t) :=
      one_sub_sq_div_two_le_cos (Real.pi * t)
    set s : ℝ := t ^ 2 with hs_def
    have hs0 : 0 ≤ s := sq_nonneg t
    have hs16 : s ≤ 1 / 16 := by nlinarith
    have hlin_nn : 0 ≤ 1 - Real.pi ^ 2 * s / 2 := by
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith
      nlinarith
    have hcos_sq : (1 - Real.pi ^ 2 * s / 2) ^ 2 ≤ Real.cos (Real.pi * t) ^ 2 := by
      have heq : (Real.pi * t) ^ 2 / 2 = Real.pi ^ 2 * s / 2 := by rw [hs_def]; ring
      rw [heq] at hcos_lb
      nlinarith
    have hpoly : (1 - 4 * s) ^ 2 ≤ (1 - Real.pi ^ 2 * s / 2) ^ 2 * (1 + 4 * s) := by
      have hpi2_lb : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith
      have hpi2_ub : Real.pi ^ 2 < (9.93 : ℝ) := by nlinarith
      have hpi4_lb : (97 : ℝ) < Real.pi ^ 4 := by nlinarith
      have hdiff : (1 - Real.pi ^ 2 * s / 2) ^ 2 * (1 + 4 * s) - (1 - 4 * s) ^ 2 =
          s * ((12 - Real.pi ^ 2) + (Real.pi ^ 4 / 4 - 4 * Real.pi ^ 2 - 16) * s +
            Real.pi ^ 4 * s ^ 2) := by ring
      have hinner : 0 ≤ (12 - Real.pi ^ 2) + (Real.pi ^ 4 / 4 - 4 * Real.pi ^ 2 - 16) * s +
          Real.pi ^ 4 * s ^ 2 := by
        have h1 : (2.07 : ℝ) ≤ 12 - Real.pi ^ 2 := by linarith
        have h2 : (-31.5 : ℝ) ≤ Real.pi ^ 4 / 4 - 4 * Real.pi ^ 2 - 16 := by linarith
        have h3 : (-31.5 : ℝ) * (1 / 16 : ℝ) ≤ (Real.pi ^ 4 / 4 - 4 * Real.pi ^ 2 - 16) * s := by
          nlinarith
        have h4 : 0 ≤ Real.pi ^ 4 * s ^ 2 := by positivity
        linarith
      have hprod : 0 ≤ s * ((12 - Real.pi ^ 2) + (Real.pi ^ 4 / 4 - 4 * Real.pi ^ 2 - 16) * s +
          Real.pi ^ 4 * s ^ 2) := mul_nonneg hs0 hinner
      linarith
    have hu_sub : 1 - u = 1 / 2 + t := by rw [ht_def]; ring
    have hu_eq : u = 1 / 2 - t := by rw [ht_def]; ring
    have hdenom_pos1 : 0 < u ^ 2 := by positivity
    have hdenom_pos2 : 0 < (1 - u) ^ 2 := by nlinarith
    have hsum_inv : 1 / u ^ 2 + 1 / (1 - u) ^ 2 = 8 * (1 + 4 * s) / (1 - 4 * s) ^ 2 := by
      have hne1 : (1 / 2 - t) ^ 2 ≠ 0 := by
        have : 1 / 2 - t ≠ 0 := by linarith only [htq]
        exact pow_ne_zero 2 this
      have hne2 : (1 / 2 + t) ^ 2 ≠ 0 := by
        have : 1 / 2 + t ≠ 0 := by linarith only [ht0]
        exact pow_ne_zero 2 this
      have hne3 : (1 - 4 * t ^ 2) ^ 2 ≠ 0 := by
        have : 1 - 4 * t ^ 2 ≠ 0 := by nlinarith only [ht0, htq]
        exact pow_ne_zero 2 this
      rw [hu_sub, hu_eq, hs_def, div_add_div _ _ hne1 hne2,
        div_eq_div_iff (mul_ne_zero hne1 hne2) hne3]
      ring
    have hmain : 8 ≤ Real.cos (Real.pi * t) ^ 2 * (1 / u ^ 2 + 1 / (1 - u) ^ 2) := by
      rw [hsum_inv]
      have h14_pos : 0 < (1 - 4 * s) ^ 2 := by nlinarith only [hs16]
      have hstep : 8 * (1 - 4 * s) ^ 2 ≤ Real.cos (Real.pi * t) ^ 2 * (8 * (1 + 4 * s)) := by
        have h1s : 0 ≤ 1 + 4 * s := by linarith only [hs0]
        nlinarith only [hcos_sq, hpoly, h1s]
      rw [mul_div_assoc', le_div_iff₀ h14_pos]
      linarith only [hstep]
    have hrhs_eq :
        Real.cos (Real.pi * t) ^ 2 / (Real.pi * u) ^ 2 +
          Real.cos (Real.pi * t) ^ 2 / (Real.pi * (1 - u)) ^ 2 =
        (Real.cos (Real.pi * t) ^ 2 * (1 / u ^ 2 + 1 / (1 - u) ^ 2)) / Real.pi ^ 2 := by
      rw [mul_add, mul_one_div, mul_one_div, add_div, div_div, div_div, mul_pow, mul_pow,
        mul_comm (u ^ 2), mul_comm ((1 - u) ^ 2)]
    rw [hrhs_eq]
    exact div_le_div_of_nonneg_right hmain (sq_nonneg Real.pi)

/-- **Sharp BHMT `8 / π²` lower bound**: for every `u ∈ (0, 1)`,
`sin²(π u) / (π u)² + sin²(π(1 - u)) / (π(1 - u))² ≥ 8 / π²`. -/
theorem sinc_pair_ge_eight_div_pi_sq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    8 / Real.pi ^ 2 ≤
      Real.sin (Real.pi * u) ^ 2 / (Real.pi * u) ^ 2 +
        Real.sin (Real.pi * (1 - u)) ^ 2 / (Real.pi * (1 - u)) ^ 2 := by
  by_cases h : u ≤ 1 / 2
  · exact sinc_pair_ge_eight_div_pi_sq_half hu0 h
  · push Not at h
    have h1 := sinc_pair_ge_eight_div_pi_sq_half (u := 1 - u) (by linarith) (by linarith)
    have h2 : 1 - (1 - u) = u := by ring
    rw [h2, add_comm] at h1
    exact h1

/-- Elementary `1`-Lipschitz bound for `x ↦ sin² x`: `|sin² α - sin² β| ≤ |α - β|`. -/
theorem abs_sin_sq_sub_sin_sq_le (α β : ℝ) :
    |Real.sin α ^ 2 - Real.sin β ^ 2| ≤ |α - β| := by
  have hid : Real.sin α ^ 2 - Real.sin β ^ 2 = Real.sin (α - β) * Real.sin (α + β) := by
    rw [Real.sin_sub, Real.sin_add]
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 := Real.sin_sq_add_cos_sq β
    nlinarith
  rw [hid, abs_mul]
  calc |Real.sin (α - β)| * |Real.sin (α + β)|
      ≤ |α - β| * 1 :=
          mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one (α + β))
            (abs_nonneg _) (abs_nonneg _)
    _ = |α - β| := mul_one _

/-! ### Hadamard Test for `Re(Tr(A ρ))` -/

/-- Lifts a unitary `U` on `α × σ` to act on `α × (μ × σ)` as `U` on `(α, σ)` and identity on
`μ`. -/
def liftBlockToAnc {α μ σ : Type*} [DecidableEq μ]
    (U : Matrix (α × σ) (α × σ) ℂ) : Matrix (α × (μ × σ)) (α × (μ × σ)) ℂ :=
  Matrix.of fun (a', m', s') (a, m, s) ↦ if m' = m then U (a', s') (a, s) else 0

/-- `liftBlockToAnc U` is unitary whenever `U` is unitary. -/
theorem liftBlockToAnc_mem_unitaryGroup {α μ σ : Type*}
    [Fintype α] [Fintype μ] [Fintype σ] [DecidableEq α] [DecidableEq μ] [DecidableEq σ]
    {U : Matrix (α × σ) (α × σ) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    liftBlockToAnc (μ := μ) U ∈ Matrix.unitaryGroup (α × (μ × σ)) ℂ := by
  let e : (α × σ) × μ ≃ α × (μ × σ) :=
    { toFun := fun p ↦ (p.1.1, (p.2, p.1.2))
      invFun := fun q ↦ ((q.1, q.2.2), q.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq : liftBlockToAnc (μ := μ) U = Matrix.reindex e e (U ⊗ₖ (1 : Matrix μ μ ℂ)) := by
    ext ⟨a', m', s'⟩ ⟨a, m, s⟩
    simp only [liftBlockToAnc, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, e,
      Equiv.coe_fn_symm_mk, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hm : m' = m <;> simp [hm]
  rw [heq]
  exact reindex_mem_unitaryGroup e (kronecker_mem_unitaryGroup hU (Submonoid.one_mem _))

/-- Controlled unitary `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` on `Bool × κ`. -/
def ctrlUnitary {κ : Type*} [DecidableEq κ] (V : Matrix κ κ ℂ) :
    Matrix (Bool × κ) (Bool × κ) ℂ :=
  Matrix.of fun (b', x') (b, x) ↦
    if b' = b then (if b then V x' x else if x' = x then 1 else 0) else 0

/-- `ctrlUnitary V` is unitary whenever `V` is unitary. -/
theorem ctrlUnitary_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Matrix κ κ ℂ} (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    ctrlUnitary V ∈ Matrix.unitaryGroup (Bool × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hV ⊢
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    ctrlUnitary, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  cases b₁ <;> cases b₂
  · simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      zero_add, Prod.mk.injEq, true_and]
    by_cases h : x₁ = x₂
    · subst h; simp
    · simp [h]
  · simp
  · simp
  · simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      add_zero, Prod.mk.injEq, true_and]
    have hentry := congrFun (congrFun hV x₁) x₂
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hentry

/-- The Hadamard-test unitary `W = (H ⊗ I) · ctrl(U_{α,σ} ⊗ I_μ) · (H ⊗ I_α ⊗ U_ρ)` on
`Bool × (α × (μ × σ))`, whose probability of measuring `false` on the control qubit equals
`(1 + Re(Tr(A ρ))) / 2`. -/
noncomputable def hadamardTestUnitary {α μ σ : Type*}
    [Fintype α] [Fintype μ] [Fintype σ] [DecidableEq α] [DecidableEq μ] [DecidableEq σ]
    (U : Matrix (α × σ) (α × σ) ℂ) (U_ρ : Matrix (μ × σ) (μ × σ) ℂ) :
    Matrix (Bool × (α × (μ × σ))) (Bool × (α × (μ × σ))) ℂ :=
  (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (α × (μ × σ)) (α × (μ × σ)) ℂ)) *
    ctrlUnitary (liftBlockToAnc (μ := μ) U) *
    (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ U_ρ))

/-- `hadamardTestUnitary U U_ρ` is unitary whenever `U` and `U_ρ` are unitary. -/
theorem hadamardTestUnitary_mem_unitaryGroup {α μ σ : Type*}
    [Fintype α] [Fintype μ] [Fintype σ] [DecidableEq α] [DecidableEq μ] [DecidableEq σ]
    {U : Matrix (α × σ) (α × σ) ℂ} {U_ρ : Matrix (μ × σ) (μ × σ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) (hU_ρ : U_ρ ∈ Matrix.unitaryGroup (μ × σ) ℂ) :
    hadamardTestUnitary U U_ρ ∈ Matrix.unitaryGroup (Bool × (α × (μ × σ))) ℂ := by
  unfold hadamardTestUnitary
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ ?_) ?_
  · exact kronecker_mem_unitaryGroup Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
      (Submonoid.one_mem _)
  · exact ctrlUnitary_mem_unitaryGroup (liftBlockToAnc_mem_unitaryGroup hU)
  · exact kronecker_mem_unitaryGroup Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
      (kronecker_mem_unitaryGroup (Submonoid.one_mem _) hU_ρ)

/-- **Hadamard Test Identity**: for an exact unitary block encoding `U` of `A` and a purification
unitary `U_ρ` of `ρ = Tr_μ |Φ⟩⟨Φ|`, measuring `false` on the control qubit of
`hadamardTestUnitary U U_ρ |false, a₀, m₀, s₀⟩` has exact probability `(1 + Re(Tr(A ρ))) / 2`. -/
theorem hadamardTest_prob_false {α μ σ : Type*}
    [Fintype α] [Fintype μ] [Fintype σ] [DecidableEq α] [DecidableEq μ] [DecidableEq σ]
    {U : Matrix (α × σ) (α × σ) ℂ} {a₀ : α} {A : Matrix σ σ ℂ}
    (hU : IsBlockEncoding U a₀ A)
    {U_ρ : Matrix (μ × σ) (μ × σ) ℂ} (hU_ρ : U_ρ ∈ Matrix.unitaryGroup (μ × σ) ℂ)
    (m₀ : μ) (s₀ : σ) :
    Cslib.Quantum.measureProb
      ((hadamardTestUnitary U U_ρ).toEuclideanLin (Cslib.Quantum.ket (false, (a₀, (m₀, s₀)))))
      (Finset.univ.filter fun p : Bool × (α × (μ × σ)) ↦ p.1 = false) =
    (1 + (A * Cslib.Quantum.partialTraceLeft
      (Cslib.Quantum.pureState (U_ρ.toEuclideanLin (Cslib.Quantum.ket (m₀,
        s₀))))).trace.re) / 2 := by
  let Φ : EuclideanSpace ℂ (μ × σ) := U_ρ.toEuclideanLin (Cslib.Quantum.ket (m₀, s₀))
  let ρ : Matrix σ σ ℂ := Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ)
  let u : EuclideanSpace ℂ (α × (μ × σ)) := Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) Φ
  let V : Matrix (α × (μ × σ)) (α × (μ × σ)) ℂ := liftBlockToAnc (μ := μ) U
  have hV_unit : V ∈ Matrix.unitaryGroup (α × (μ × σ)) ℂ :=
    liftBlockToAnc_mem_unitaryGroup hU.unitary
  let v : EuclideanSpace ℂ (α × (μ × σ)) := V.toEuclideanLin u
  have hΦ_norm : ‖Φ‖ = 1 := by
    let Uu : Matrix.unitaryGroup (μ × σ) ℂ := ⟨U_ρ, hU_ρ⟩
    have : Φ = Cslib.Quantum.unitaryEquiv Uu (Cslib.Quantum.ket (m₀, s₀)) := by
      ext p; rw [Cslib.Quantum.unitaryEquiv_apply]; rfl
    rw [this, (Cslib.Quantum.unitaryEquiv Uu).norm_map, Cslib.Quantum.norm_ket]
  have hu_norm : ‖u‖ = 1 := by
    rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, hΦ_norm, mul_one]
  have hv_norm : ‖v‖ = 1 := by
    let Vu : Matrix.unitaryGroup (α × (μ × σ)) ℂ := ⟨V, hV_unit⟩
    have : v = Cslib.Quantum.unitaryEquiv Vu u := by
      ext p; rw [Cslib.Quantum.unitaryEquiv_apply]; rfl
    rw [this, (Cslib.Quantum.unitaryEquiv Vu).norm_map, hu_norm]
  -- Compute the `false`-branch amplitude explicitly: `(1/2) * (u + v)`
  have hbranch : ∀ q : α × (μ × σ),
      ((hadamardTestUnitary U U_ρ).toEuclideanLin
        (Cslib.Quantum.ket (false, (a₀, (m₀, s₀))))).ofLp (false, q) =
      ((2 : ℂ)⁻¹) * (u.ofLp q + v.ofLp q) := by
    intro q
    change ((hadamardTestUnitary U U_ρ) *ᵥ
      (Cslib.Quantum.ket (false, (a₀, (m₀, s₀)))).ofLp) (false, q) = _
    unfold hadamardTestUnitary
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    -- Step 1: `(H ⊗ (1 ⊗ U_ρ)) |false, a₀, m₀, s₀⟩`
    have hstep1 : ∀ p : Bool × (α × (μ × σ)),
        ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ U_ρ)) *ᵥ
          (Cslib.Quantum.ket (false, (a₀, (m₀, s₀)))).ofLp) p =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u.ofLp p.2 := by
      intro ⟨b, ⟨a, m, s⟩⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      have hH : Cslib.Quantum.Gate.hadamardMatrix b false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        cases b <;> simp [Cslib.Quantum.Gate.hadamardMatrix]
      rw [hH]
      have hu_val : u.ofLp (a, (m, s)) = (if a = a₀ then (1 : ℂ) else 0) * U_ρ (m, s) (m₀, s₀) := by
        simp only [u, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
        congr 1
        change (U_ρ *ᵥ (Cslib.Quantum.ket (m₀, s₀)).ofLp) (m, s) = U_ρ (m, s) (m₀, s₀)
        simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hu_val]
    -- Step 2: `ctrlUnitary V` applied to Step 1
    have hstep1_fun :
        ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ U_ρ)) *ᵥ
          (Cslib.Quantum.ket (false, (a₀, (m₀, s₀)))).ofLp) =
        fun p ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u.ofLp p.2 := funext hstep1
    have hstep2 : ∀ p : Bool × (α × (μ × σ)),
        (ctrlUnitary V *ᵥ ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ U_ρ)) *ᵥ
          (Cslib.Quantum.ket (false, (a₀, (m₀, s₀)))).ofLp)) p =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if p.1 then v.ofLp p.2 else u.ofLp p.2) := by
      intro ⟨b, r⟩
      rw [hstep1_fun]
      simp only [Matrix.mulVec, dotProduct, ctrlUnitary, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      cases b
      · simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_mul,
          Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ]
      · simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, zero_mul,
          Finset.sum_const_zero, add_zero]
        have hv_val : v.ofLp r = ∑ x : α × (μ × σ), V r x * u.ofLp x := rfl
        rw [hv_val, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    -- Step 3: `H ⊗ 1` applied to Step 2 at `(false, q)`
    have hstep2_fun :
        (ctrlUnitary V *ᵥ ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ U_ρ)) *ᵥ
          (Cslib.Quantum.ket (false, (a₀, (m₀, s₀)))).ofLp)) =
        fun p ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if p.1 then v.ofLp p.2 else u.ofLp p.2) :=
      funext hstep2
    rw [hstep2_fun]
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    have hH0 : Cslib.Quantum.Gate.hadamardMatrix false false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [Cslib.Quantum.Gate.hadamardMatrix]
    have hH1 : Cslib.Quantum.Gate.hadamardMatrix false true = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [Cslib.Quantum.Gate.hadamardMatrix]
    rw [hH0, hH1]
    have hsum_q : ∀ f : α × (μ × σ) → ℂ,
        (∑ x : α × (μ × σ),
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if q = x then (1 : ℂ) else 0)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * f x)) = ((2 : ℂ)⁻¹) * f q := by
      intro f
      have hterm : ∀ x : α × (μ × σ),
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if q = x then (1 : ℂ) else 0)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * f x) =
          if x = q then ((2 : ℂ)⁻¹) * f q else 0 := by
        intro x
        by_cases hxq : x = q
        · subst hxq
          simp only [↓reduceIte, mul_one]
          have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
            simpa only [Nat.cast_ofNat] using Cslib.Quantum.sqrt_inv_mul_sqrt_inv 2
          calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * f x)
              = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * f x := by ring
            _ = ((2 : ℂ)⁻¹) * f x := by rw [hsq]
        · have hqx : q ≠ x := Ne.symm hxq
          simp [hxq, hqx]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_q (fun x ↦ u.ofLp x), hsum_q (fun x ↦ v.ofLp x)]
    ring
  -- Compute `measureProb` on `{p | p.1 = false}` = `‖(1/2) (u + v)‖²`
  have hprob_eq : Cslib.Quantum.measureProb
      ((hadamardTestUnitary U U_ρ).toEuclideanLin (Cslib.Quantum.ket (false, (a₀, (m₀, s₀)))))
      (Finset.univ.filter fun p : Bool × (α × (μ × σ)) ↦ p.1 = false) =
      (1 / 4 : ℝ) * ‖u + v‖ ^ 2 := by
    rw [Cslib.Quantum.measureProb, EuclideanSpace.norm_sq_eq]
    have hbij : (∑ p ∈ Finset.univ.filter (fun p : Bool × (α × (μ × σ)) ↦ p.1 = false),
        ‖((hadamardTestUnitary U U_ρ).toEuclideanLin
          (Cslib.Quantum.ket (false, (a₀, (m₀, s₀))))).ofLp p‖ ^ 2) =
        ∑ q : α × (μ × σ),
          ‖((hadamardTestUnitary U U_ρ).toEuclideanLin
            (Cslib.Quantum.ket (false, (a₀, (m₀, s₀))))).ofLp (false, q)‖ ^ 2 := by
      refine Finset.sum_nbij (fun p ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro ⟨b₁, q₁⟩ h₁ ⟨b₂, q₂⟩ h₂ hq
        have hb1 : b₁ = false := (Finset.mem_filter.mp h₁).2
        have hb2 : b₂ = false := (Finset.mem_filter.mp h₂).2
        exact Prod.ext (hb1.trans hb2.symm) hq
      · intro q _
        exact ⟨(false, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro ⟨b, q⟩ hb
        have hbf : b = false := (Finset.mem_filter.mp hb).2
        subst hbf; rfl
    rw [hbij]
    simp_rw [hbranch, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow, ← Finset.mul_sum]
    have h4 : ((2 : ℝ)⁻¹) ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [h4]
    congr 1
  -- Expand `‖u + v‖² = ‖u‖² + ‖v‖² + 2 Re ⟨u, v⟩ = 2 + 2 Re ⟨u, v⟩`
  have hinner_eq : inner ℂ u v = (A * ρ).trace := by
    rw [PiLp.inner_apply]
    simp only [u, v, V, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    have hv_apply : ∀ (a : α) (m : μ) (s : σ),
        ((liftBlockToAnc (μ := μ) U).toEuclideanLin
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) Φ)).ofLp (a, (m, s)) =
        ∑ s' : σ, U (a, s) (a₀, s') * Φ.ofLp (m, s') := by
      intro a m s
      change (liftBlockToAnc (μ := μ) U *ᵥ
        (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) Φ).ofLp) (a, (m, s)) = _
      simp only [Matrix.mulVec, dotProduct, liftBlockToAnc, Matrix.of_apply,
        Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ (a' : α) (m' : μ) (s' : σ),
          (if m = m' then U (a, s) (a', s') else 0) *
            ((if a' = a₀ then (1 : ℂ) else 0) * Φ.ofLp (m', s')) =
          if a' = a₀ ∧ m' = m then U (a, s) (a₀, s') * Φ.ofLp (m, s') else 0 := by
        intro a' m' s'
        by_cases ha : a' = a₀
        · subst ha
          by_cases hm : m' = m
          · subst hm; simp
          · have hm' : m ≠ m' := Ne.symm hm
            simp [hm, hm']
        · simp [ha]
      simp_rw [hterm]
      have h1 : ∀ a' : α, (∑ m' : μ, ∑ s' : σ,
          if a' = a₀ ∧ m' = m then U (a, s) (a₀, s') * Φ.ofLp (m, s') else 0) =
          if a' = a₀ then ∑ s' : σ, U (a, s) (a₀, s') * Φ.ofLp (m, s') else 0 := by
        intro a'
        by_cases ha : a' = a₀
        · subst ha
          simp only [true_and, ↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ ↦ by simp
        · simp [ha]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, RCLike.inner_apply, ← Complex.star_def, hv_apply]
    have houter : ∀ a : α,
        (∑ m : μ, ∑ s : σ,
          (∑ s' : σ, U (a, s) (a₀, s') * Φ.ofLp (m, s')) *
            star ((if a = a₀ then (1 : ℂ) else 0) * Φ.ofLp (m, s))) =
        if a = a₀ then
          ∑ m : μ, ∑ s : σ, ∑ s' : σ, A s s' * (Φ.ofLp (m, s') * star (Φ.ofLp (m, s)))
        else 0 := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [hU.block_eq s s', mul_assoc]
      · simp [ha]
    simp only [houter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, ρ, Cslib.Quantum.partialTraceLeft_apply,
      Cslib.Quantum.pureState_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hprob_eq, norm_add_sq (𝕜 := ℂ), hu_norm, hv_norm, hinner_eq]
  change (1 / 4 : ℝ) * (1 ^ 2 + 2 * (A * ρ).trace.re + 1 ^ 2) = _
  ring

/-- The trace of a product of two Hermitian matrices has zero imaginary part. -/
theorem trace_mul_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.eq, hA.eq, Matrix.trace_mul_comm]
  have him : (star (A * B).trace).im = (A * B).trace.im := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

end Papers.arxiv_2403_04686

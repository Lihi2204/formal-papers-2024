module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2409_13368.QuasiRiemannSeries

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Circle Method and the Quasi-Riemann Hypothesis

This module formalizes the circle-method estimates and the Quasi-Riemann Hypothesis
of Section 3 of Thi Thu Nguyen, *Goldbach representations with several primes*
(`arXiv:2409.13368v1`), building on the generating-series and major-arc root bounds in
`Papers.«arxiv-2409.13368».QuasiRiemannSeries`:

1. **Circle integral identity**: using the Cauchy shift kernel
   $K(z) = z^{-N-1}(1 - z^N)/(1 - z)$ on $|z| = 1 - 1/N$, the difference $\psi(N) - N$ is
   expressed as a contour integral of $(F(z) - (1 - z)^{-1}) K(z)$.
2. **Major-arc and minor-arc estimates**: combining the major-arc $k$-th root bound with
   Parseval's identity and Cauchy–Schwarz on the minor arc yields
   $|\psi(x) - x| \ll_{k,\delta} x^{1 - \delta/(2(k+1))} (\log x)^{1/2}$.
3. **Quasi-Riemann Hypothesis**: analytic continuation of $-\zeta'(s)/\zeta(s) - s/(s-1)$ via
   its Mellin representation to $\mathrm{Re}(s) > 1 - \delta/(2(k+1))$ rules out zeros of
   $\zeta(s)$ in that half-plane, so $\mathrm{Re}(\rho) \le 1 - \delta/(2(k+1)) < 1$ for every
   nontrivial zero $\rho$.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 3 circle integral `\eqref{psi}`,
  major/minor-arc bounds, and **Theorem `\label{3}`** (Quasi-Riemann Hypothesis).
* **Source discrepancies**: None.

All declarations are stated on canonical `Mathlib` types and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open ArithmeticFunction (vonMangoldt)
open scoped Topology BigOperators

namespace Papers.arxiv_2409_13368

/-! ### Section 3b: Circle Integral Identity, Major Arc, and Parseval Bounds -/

/-- Cauchy shift kernel `K(z) = z^{-(N+1)} (1 - z^N) / (1 - z)`. -/
noncomputable def cauchyShiftKernel (N : ℕ) (z : ℂ) : ℂ :=
  z ^ (-(N + 1 : ℤ)) * (1 - z ^ N) / (1 - z)

@[simp]
theorem cauchyShiftKernel_def (N : ℕ) (z : ℂ) :
    cauchyShiftKernel N z = z ^ (-(N + 1 : ℤ)) * (1 - z ^ N) / (1 - z) := rfl

private lemma continuous_circleFactors (N : ℕ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    Continuous (fun θ : ℝ ↦ ‖vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹‖) ∧
      Continuous (fun θ : ℝ ↦
        ‖cauchyShiftKernel N (circlePt R θ) * (Complex.I * circlePt R θ)‖) := by
  have h1z : ∀ θ : ℝ, 1 - circlePt R θ ≠ 0 := fun θ h ↦ by
    have : ‖circlePt R θ‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_circlePt hR0.le] at this; linarith
  have hz0 : ∀ θ : ℝ, circlePt R θ ≠ 0 ∨ (0 : ℤ) ≤ -(N + 1 : ℤ) := fun θ ↦
    Or.inl (norm_pos_iff.mp (by rw [norm_circlePt hR0.le]; exact hR0))
  refine ⟨((continuous_vonMangoldtSeries_circle hR0.le hR1).sub
      ((continuous_const.sub (continuous_circlePt R)).inv₀ h1z)).norm, ?_⟩
  dsimp only [cauchyShiftKernel]
  exact (((((continuous_circlePt R).zpow₀ (-(N + 1 : ℤ)) hz0).mul
    (continuous_const.sub ((continuous_circlePt R).pow N))).div
    (continuous_const.sub (continuous_circlePt R)) h1z).mul
    (continuous_const.mul (continuous_circlePt R))).norm

private lemma cauchyShiftKernel_mul_I_mul {N : ℕ} {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    cauchyShiftKernel N z * (Complex.I * z) =
      Complex.I * ∑ j ∈ Finset.Icc 1 N, z ^ (-(j : ℤ)) := by
  have hsum : (∑ j ∈ Finset.Icc 1 N, z ^ (-(j : ℤ))) * (1 - z) = z ^ (-(N : ℤ)) - 1 := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.sum_mul]
    simp_rw [fun m : ℕ ↦ (show z ^ (-((1 + m : ℕ) : ℤ)) * (1 - z) =
      z ^ (-((m + 1 : ℕ) : ℤ)) - z ^ (-(m : ℤ)) by
      rw [add_comm 1 m, mul_sub, mul_one, ← zpow_add_one₀ hz0]; congr 2; push_cast; ring)]
    simpa using Finset.sum_range_sub (fun m ↦ z ^ (-(m : ℤ))) N
  have hnum : z ^ (-(N + 1 : ℤ)) * (1 - z ^ N) * z = z ^ (-(N : ℤ)) - 1 :=
    (by ring : z ^ (-(N + 1 : ℤ)) * (1 - z ^ N) * z = (z ^ (-(N + 1 : ℤ)) * z) * (1 - z ^ N)).trans
      (by rw [← zpow_add_one₀ hz0, show -(N + 1 : ℤ) + 1 = -(N : ℤ) by ring,
        mul_sub, mul_one, ← zpow_natCast, ← zpow_add₀ hz0]; simp)
  dsimp only [cauchyShiftKernel]
  rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hz1.symm),
    show z ^ (-(N + 1 : ℤ)) * (1 - z ^ N) * (Complex.I * z) =
      Complex.I * (z ^ (-(N + 1 : ℤ)) * (1 - z ^ N) * z) by ring, hnum, ← hsum]
  ring

private lemma cauchyShiftKernel_mul_norm_le {N : ℕ} (hN : 3 ≤ N) (θ : ℝ) :
    let R : ℝ := 1 - 1 / (N : ℝ)
    let z : ℂ := circlePt R θ
    ‖cauchyShiftKernel N z * (Complex.I * z)‖ ≤ 2 * Real.exp (3 / 2) / ‖1 - z‖ := by
  intro R z
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  obtain ⟨hR_pos, hR_lt1⟩ := circleRadius_pos_lt_one hN
  have hz_norm : ‖z‖ = R := norm_circlePt hR_pos.le θ
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hz_norm ▸ hR_pos)
  have hR_inv_pow : R⁻¹ ^ N ≤ Real.exp (3 / 2) := by
    have h1 : R⁻¹ ≤ Real.exp (1 / ((N : ℝ) - 1)) := by
      rw [show R⁻¹ = 1 + 1 / ((N : ℝ) - 1) by
        dsimp only [R]; field_simp [hN_pos.ne', (by linarith : (N : ℝ) - 1 ≠ 0)]; ring, add_comm]
      exact Real.add_one_le_exp _
    exact (pow_le_pow_left₀ (by positivity) h1 N).trans
      ((by rw [← Real.exp_nat_mul]; congr 1; ring :
        (Real.exp (1 / ((N : ℝ) - 1))) ^ N = Real.exp ((N : ℝ) / ((N : ℝ) - 1))).le.trans
        (Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)))
  have hnum : ‖z ^ (-(N + 1 : ℤ)) * (1 - z ^ N) * (Complex.I * z)‖ ≤ 2 * Real.exp (3 / 2) := by
    rw [show z ^ (-(N + 1 : ℤ)) * (1 - z ^ N) * (Complex.I * z) =
        Complex.I * (z ^ (-(N + 1 : ℤ)) * z) * (1 - z ^ N) by ring,
      show z ^ (-(N + 1 : ℤ)) * z = z ^ (-(N : ℤ)) by rw [← zpow_add_one₀ hz0]; congr 2; ring,
      norm_mul, norm_mul, Complex.norm_I, one_mul, norm_zpow, zpow_neg, zpow_natCast, hz_norm,
      ← inv_pow]
    have h1zn : ‖1 - z ^ N‖ ≤ 2 := (norm_sub_le 1 (z ^ N)).trans (by
      rw [norm_one, norm_pow, hz_norm]; linarith [pow_le_one₀ hR_pos.le hR_lt1.le (n := N)])
    exact (mul_le_mul hR_inv_pow h1zn (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  dsimp only [cauchyShiftKernel]; rw [div_mul_eq_mul_div, norm_div]
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

private lemma integral_exp_I_mul_zpow (m : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * θ)) =
      if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [sub_neg_eq_add, two_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hm_ne : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * t) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * θ)) θ := fun θ _ ↦ by
      convert (((hasDerivAt_id' θ).ofReal_comp.const_mul
        (Complex.I * (m : ℂ))).cexp.div_const (Complex.I * (m : ℂ))) using 1
      simp [mul_div_cancel_right₀ _ hm_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have hpi_pos : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ m := by
      rw [show Complex.I * (m : ℂ) * (Real.pi : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hpi_neg : Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ m := by
      rw [show Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) =
        ((-m : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg]
      exact inv_eq_of_mul_eq_one_right (by rw [← mul_zpow]; norm_num)
    rw [hpi_pos, hpi_neg, sub_self]

/-- Circle integral representation of `ψ(N) - N` via `cauchyShiftKernel`. -/
theorem chebyshevPsi_sub_eq_circleIntegral {N : ℕ} (hN : 3 ≤ N) :
    let R : ℝ := 1 - 1 / (N : ℝ)
    (Chebyshev.psi (N : ℝ) : ℂ) - (N : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          (vonMangoldtSeries ((R : ℂ) * Complex.exp (Complex.I * θ)) -
            (1 - (R : ℂ) * Complex.exp (Complex.I * θ))⁻¹) *
          cauchyShiftKernel N ((R : ℂ) * Complex.exp (Complex.I * θ)) *
          (Complex.I * (R : ℂ) * Complex.exp (Complex.I * θ)) := by
  intro R
  obtain ⟨hR_pos, hR_lt1⟩ := circleRadius_pos_lt_one hN
  let c : ℕ → ℂ := fun n ↦ if n = 0 then -1 else (vonMangoldt n : ℂ) - 1
  have hsumm_u0 := summable_nat_add_one_mul_pow hR_pos.le hR_lt1
  have hz0 : ∀ θ : ℝ, circlePt R θ ≠ 0 := fun θ ↦
    norm_pos_iff.mp (by rw [norm_circlePt hR_pos.le]; exact hR_pos)
  have hsumm_c : ∀ θ : ℝ, Summable (fun n : ℕ ↦ c n * circlePt R θ ^ n) := fun θ ↦
    .of_norm_bounded hsumm_u0 fun n ↦ by
      rw [norm_mul, norm_pow, norm_circlePt hR_pos.le]
      exact mul_le_mul_of_nonneg_right (norm_vonMangoldt_sub_one_le n) (pow_nonneg hR_pos.le n)
  have hint_j : ∀ j ∈ Finset.Icc 1 N,
      (∫ θ in (-Real.pi)..Real.pi,
        (∑' n : ℕ, c n * circlePt R θ ^ n) * circlePt R θ ^ (-(j : ℤ))) =
      2 * (Real.pi : ℂ) * c j := fun j _ ↦ by
    have hbound : ∀ n : ℕ, ∀ θ : ℝ, ‖c n * circlePt R θ ^ n * circlePt R θ ^ (-(j : ℤ))‖ ≤
        ((n : ℝ) + 1) * R ^ n * R ^ (-(j : ℤ)) := fun n θ ↦ by
      rw [norm_mul, norm_mul, norm_pow, norm_zpow, norm_circlePt hR_pos.le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_vonMangoldt_sub_one_le n) (pow_nonneg hR_pos.le n))
        (by positivity)
    have hcont_n : ∀ n : ℕ, Continuous (fun θ : ℝ ↦
        c n * circlePt R θ ^ n * circlePt R θ ^ (-(j : ℤ))) := fun n ↦
      ((continuous_const.mul ((continuous_circlePt R).pow n)).mul
        ((continuous_circlePt R).zpow₀ (-(j : ℤ)) fun θ ↦ Or.inl (hz0 θ)))
    simp_rw [fun θ ↦ ((hsumm_c θ).tsum_mul_right (circlePt R θ ^ (-(j : ℤ)))).symm]
    have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
      (ι := ℕ) (a := -Real.pi) (b := Real.pi)
      (fun n _ ↦ ((n : ℝ) + 1) * R ^ n * R ^ (-(j : ℤ)))
      (fun n ↦ (hcont_n n).aestronglyMeasurable)
      (fun n ↦ Filter.Eventually.of_forall fun θ _ ↦ hbound n θ)
      (Filter.Eventually.of_forall fun _ _ ↦ hsumm_u0.mul_right _)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (Filter.Eventually.of_forall fun θ _ ↦
        (Summable.of_norm_bounded (hsumm_u0.mul_right _) fun n ↦ hbound n θ).hasSum)
    rw [← hhas.tsum_eq]
    have heach : ∀ n : ℕ,
        (∫ θ in (-Real.pi)..Real.pi, c n * circlePt R θ ^ n * circlePt R θ ^ (-(j : ℤ))) =
          if n = j then 2 * (Real.pi : ℂ) * c j else 0 := fun n ↦ by
      simp_rw [fun θ ↦ (by
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (hz0 θ), sub_eq_add_neg,
          circlePt_def, mul_zpow, ← Complex.exp_int_mul,
          show (((n : ℤ) + -(j : ℤ) : ℤ) : ℂ) * (Complex.I * (θ : ℂ)) =
            Complex.I * (((n : ℤ) - (j : ℤ)) : ℂ) * (θ : ℂ) by push_cast; ring]; ring :
        c n * circlePt R θ ^ n * circlePt R θ ^ (-(j : ℤ)) =
          (c n * (R : ℂ) ^ ((n : ℤ) - (j : ℤ))) *
            Complex.exp (Complex.I * (((n : ℤ) - (j : ℤ)) : ℂ) * θ))]
      rw [intervalIntegral.integral_const_mul, ← Int.cast_sub (n : ℤ) (j : ℤ),
        integral_exp_I_mul_zpow ((n : ℤ) - (j : ℤ))]
      by_cases hnj : n = j
      · subst hnj; simp [mul_comm]
      · simp [hnj, show (n : ℤ) - (j : ℤ) ≠ 0 by omega]
    rw [tsum_congr heach, tsum_ite_eq]
  have hint_total :
      (∫ θ in (-Real.pi)..Real.pi,
        (vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹) *
          cauchyShiftKernel N (circlePt R θ) * (Complex.I * circlePt R θ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((Chebyshev.psi (N : ℝ) : ℂ) - (N : ℂ)) := by
    simp_rw [fun θ : ℝ ↦ (by
      have hz1 : circlePt R θ ≠ 1 := fun h ↦ by
        have : ‖circlePt R θ‖ = 1 := by rw [h, norm_one]
        rw [norm_circlePt hR_pos.le] at this; linarith
      rw [mul_assoc, cauchyShiftKernel_mul_I_mul (hz0 θ) hz1,
        ← tsum_vonMangoldt_sub_one_circle hR_pos.le hR_lt1 θ, ← mul_assoc,
        mul_comm _ Complex.I, mul_assoc, Finset.mul_sum, Finset.mul_sum] :
      (vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹) *
          cauchyShiftKernel N (circlePt R θ) * (Complex.I * circlePt R θ) =
        ∑ j ∈ Finset.Icc 1 N,
          Complex.I * ((∑' n : ℕ, c n * circlePt R θ ^ n) * circlePt R θ ^ (-(j : ℤ))))]
    have hcont_tsum : Continuous (fun θ : ℝ ↦ ∑' n : ℕ, c n * circlePt R θ ^ n) :=
      continuous_tsum (fun n ↦ continuous_const.mul ((continuous_circlePt R).pow n)) hsumm_u0
        fun n θ ↦ by
          rw [norm_mul, norm_pow, norm_circlePt hR_pos.le]
          exact mul_le_mul_of_nonneg_right (norm_vonMangoldt_sub_one_le n) (pow_nonneg hR_pos.le n)
    have hcont_j : ∀ j ∈ Finset.Icc 1 N, Continuous (fun θ : ℝ ↦
        Complex.I * ((∑' n : ℕ, c n * circlePt R θ ^ n) * circlePt R θ ^ (-(j : ℤ)))) := fun j _ ↦
      continuous_const.mul (hcont_tsum.mul ((continuous_circlePt R).zpow₀ _ fun θ ↦ Or.inl (hz0 θ)))
    have hsum_int : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.Icc 1 N) →
        Continuous (fun θ : ℝ ↦ ∑ j ∈ s,
          Complex.I * ((∑' n : ℕ, c n * circlePt R θ ^ n) * circlePt R θ ^ (-(j : ℤ)))) ∧
        (∫ θ in (-Real.pi)..Real.pi, ∑ j ∈ s,
          Complex.I * ((∑' n : ℕ, c n * circlePt R θ ^ n) * circlePt R θ ^ (-(j : ℤ)))) =
        ∑ j ∈ s, ∫ θ in (-Real.pi)..Real.pi,
          Complex.I * ((∑' n : ℕ, c n * circlePt R θ ^ n) * circlePt R θ ^ (-(j : ℤ))) := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        obtain ⟨hcs, his⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
        have hca := hcont_j a (hs a (Finset.mem_insert_self _ _))
        simp_rw [Finset.sum_insert ha]
        exact ⟨hca.add hcs, (intervalIntegral.integral_add
          (hca.intervalIntegrable _ _) (hcs.intervalIntegrable _ _)).trans (congrArg _ his)⟩
    rw [(hsum_int _ fun _ hj ↦ hj).2]; simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hint_j j hj]]
    have hpsi : ∑ j ∈ Finset.Icc 1 N, c j = (Chebyshev.psi (N : ℝ) : ℂ) - (N : ℂ) := by
      have h0N : ∑ x ∈ Finset.Icc 0 N, vonMangoldt x = ∑ x ∈ Finset.Icc 1 N, vonMangoldt x := by
        rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc, Nat.Ico_zero_eq_range,
          Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one, Finset.sum_range_succ']
        simp [add_comm]
      rw [Finset.sum_congr rfl fun j hj ↦ (show c j = (vonMangoldt j : ℂ) - 1 by
          have : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
          simp [c, this]), Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one, ← Complex.ofReal_sum, ← h0N,
        Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hpsi]; ring
  have hpref : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  simp_rw [show ∀ θ : ℝ,
      (vonMangoldtSeries ((R : ℂ) * Complex.exp (Complex.I * θ)) -
        (1 - (R : ℂ) * Complex.exp (Complex.I * θ))⁻¹) *
        cauchyShiftKernel N ((R : ℂ) * Complex.exp (Complex.I * θ)) *
        (Complex.I * (R : ℂ) * Complex.exp (Complex.I * θ)) =
      (vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹) *
        cauchyShiftKernel N (circlePt R θ) * (Complex.I * circlePt R θ) from fun _ ↦ by
    rw [circlePt_def]; ring]
  rw [hint_total, ← mul_assoc, inv_mul_cancel₀ hpref, one_mul]

/-- Major-arc contribution to the circle integral is `O(N^{1 - δ / (k + 1)})`. -/
theorem majorArc_integral_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : ∃ C > 0, ∀ X ≥ 1,
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ ((k : ℝ) - δ)) :
    ∃ C_maj : ℝ, 0 < C_maj ∧ ∀ N : ℕ, 3 ≤ N →
      let R : ℝ := 1 - 1 / (N : ℝ)
      let S_maj : Set ℝ :=
        {θ ∈ Set.Icc (-Real.pi) Real.pi |
          isMajorArc k N δ ((R : ℂ) * Complex.exp (Complex.I * θ))}
      (∫ θ in S_maj,
        ‖(vonMangoldtSeries ((R : ℂ) * Complex.exp (Complex.I * θ)) -
            (1 - (R : ℂ) * Complex.exp (Complex.I * θ))⁻¹) *
          cauchyShiftKernel N ((R : ℂ) * Complex.exp (Complex.I * θ)) *
          (Complex.I * ((R : ℂ) * Complex.exp (Complex.I * θ)))‖) ≤
        C_maj * (N : ℝ) ^ (1 - δ / ((k : ℝ) + 1)) := by
  obtain ⟨C₂, hC₂, hmaj_bd⟩ := vonMangoldtSeries_sub_inv_bound_on_majorArc hk hδ0 hδ1 hS
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set C_maj : ℝ := 16 * Real.exp (3 / 2) * C₂
  refine ⟨C_maj, by positivity, fun N hN ↦ ?_⟩
  dsimp only; set R : ℝ := 1 - 1 / (N : ℝ)
  set S_maj : Set ℝ :=
    {θ ∈ Set.Icc (-Real.pi) Real.pi | isMajorArc k N δ ((R : ℂ) * Complex.exp (Complex.I * θ))}
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  obtain ⟨hR_pos, hR_lt1⟩ := circleRadius_pos_lt_one hN
  have hexp_le_neg23 : δ / ((k : ℝ) + 1) - 1 ≤ -(2 / 3 : ℝ) := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have : δ / ((k : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set θ₀ : ℝ := 4 * (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    have hpow_le : (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1) ≤ (3 : ℝ) ^ (-(2 / 3 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le_neg23).trans
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hN3 (by norm_num))
    have hcube : θ₀ ^ 3 < Real.pi ^ 3 := by
      have h1 : θ₀ ^ 3 ≤ (4 * (3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 :=
        pow_le_pow_left₀ hθ₀_pos.le (by dsimp only [θ₀]; gcongr) 3
      have h2 : (4 * (3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = 64 * (9 : ℝ)⁻¹ := by
        rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (-(2 / 3 : ℝ))),
          ← Real.rpow_mul (by norm_num), show (-(2 / 3 : ℝ)) * (3 : ℕ) = (-2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num)]; norm_num
      have h4 : (2 : ℝ) ^ 3 ≤ Real.pi ^ 3 := pow_le_pow_left₀ zero_le_two Real.two_le_pi 3
      linarith
    exact (pow_lt_pow_iff_left₀ hθ₀_pos.le Real.pi_pos.le (by omega : 3 ≠ 0)).mp hcube
  have hS_sub : S_maj ⊆ Set.Ioc (-θ₀) θ₀ := fun θ hθ ↦ by
    have habs_lt : |θ| < θ₀ := by
      by_contra hge; push Not at hge
      have h1 : (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1) ≤ ‖1 - circlePt R θ‖ :=
        (show (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1) ≤ |θ| / 4 by dsimp only [θ₀] at hge; linarith).trans
          (norm_one_sub_circle_lower hN hθ.1).2
      have hmaj := hθ.2; rw [isMajorArc_def] at hmaj; rw [circlePt_def] at h1; linarith
    exact ⟨(abs_lt.mp habs_lt).1, (abs_lt.mp habs_lt).2.le⟩
  obtain ⟨hf_cont, hh_cont⟩ := continuous_circleFactors N hR_pos hR_lt1
  let g : ℝ → ℝ := fun θ ↦
    ‖(vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹) *
      cauchyShiftKernel N (circlePt R θ) * (Complex.I * circlePt R θ)‖
  have hg_cont : Continuous g :=
    (show g = fun θ ↦ ‖vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹‖ *
        ‖cauchyShiftKernel N (circlePt R θ) * (Complex.I * circlePt R θ)‖ from
      funext fun θ ↦ by dsimp only [g]; rw [mul_assoc, norm_mul]) ▸ hf_cont.mul hh_cont
  have hg_bd : ∀ θ ∈ S_maj,
      g θ ≤ 2 * Real.exp (3 / 2) * C₂ * (N : ℝ) ^ (2 - 2 * δ / ((k : ℝ) + 1)) := fun θ hθ ↦ by
    have h1z_pos : 0 < ‖1 - circlePt R θ‖ :=
      lt_of_lt_of_le (by positivity) (norm_one_sub_circle_lower hN hθ.1).1
    have hpow_k1 : ‖1 - circlePt R θ‖ ^ (k - 1) ≤ ((N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)) ^ (k - 1) :=
      pow_le_pow_left₀ h1z_pos.le hθ.2.le (k - 1)
    have hexp_eq :
        ((N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)) ^ (k - 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) =
          (N : ℝ) ^ (2 - 2 * δ / ((k : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos,
        Nat.cast_sub (by omega), Nat.cast_one]; congr 1; field_simp; ring
    have hpow_k : ‖1 - circlePt R θ‖ ^ k = ‖1 - circlePt R θ‖ ^ (k - 1) * ‖1 - circlePt R θ‖ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    dsimp only [g]; rw [mul_assoc, norm_mul]
    refine (mul_le_mul (hmaj_bd N hN θ hθ.2) (cauchyShiftKernel_mul_norm_le hN θ)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [circlePt_def] at hpow_k h1z_pos ⊢
    rw [hpow_k, show (C₂ * (‖1 - (R : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (k - 1) *
        ‖1 - (R : ℂ) * Complex.exp (Complex.I * θ)‖) *
        (N : ℝ) ^ ((k : ℝ) + 1 - δ)) *
        (2 * Real.exp (3 / 2) / ‖1 - (R : ℂ) * Complex.exp (Complex.I * θ)‖) =
      2 * Real.exp (3 / 2) * C₂ *
        (‖1 - (R : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (k - 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ)) by
      field_simp [h1z_pos.ne']]
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_k1 (by positivity))
      (by positivity))).trans_eq (by rw [hexp_eq])
  set M₀ : ℝ := 2 * Real.exp (3 / 2) * C₂ * (N : ℝ) ^ (2 - 2 * δ / ((k : ℝ) + 1))
  have hS_meas : MeasurableSet S_maj := measurableSet_Icc.inter (measurableSet_lt
    ((continuous_const.sub (continuous_circlePt R)).norm.measurable) measurable_const)
  have hS_sub_Ioc : S_maj ⊆ Set.Ioc (-Real.pi) Real.pi := fun _ hθ ↦
    ⟨by linarith [(hS_sub hθ).1, hθ₀_lt_pi], hθ.1.2⟩
  rw [← MeasureTheory.integral_indicator hS_meas]
  refine (MeasureTheory.integral_mono
    ((hg_cont.integrableOn_Ioc.mono_set hS_sub_Ioc).integrable_indicator hS_meas)
    ((integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc)
    fun θ ↦ by
      by_cases hθ : θ ∈ S_maj
      · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem (hS_sub hθ)]; exact hg_bd θ hθ
      · rw [Set.indicator_of_notMem hθ]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) θ
    ).trans_eq ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.setIntegral_const,
    smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
    show (θ₀ - -θ₀) * M₀ = C_maj * ((N : ℝ) ^ (2 - 2 * δ / ((k : ℝ) + 1)) *
      (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)) by dsimp only [M₀, θ₀, C_maj]; ring,
    ← Real.rpow_add hN_pos]
  congr 2; ring

private lemma one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h1 : (5 / 6 : ℝ) ≤ (Real.exp (1 / 6))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : Real.exp (1 / 6) ≤ 6 / 5 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 6) h1; rw [inv_inv] at this; linarith
  have h3 : Real.exp 1 < 3 :=
    (show Real.exp 1 = (Real.exp (1 / 6)) ^ 6 by rw [← Real.exp_nat_mul]; norm_num) ▸
      (pow_le_pow_left₀ (Real.exp_pos _).le h2 6).trans_lt (by norm_num)
  exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr h3).le.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

private lemma parseval_circle_powerSeries {c : ℕ → ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hc_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖c n‖ ≤ B * ((n : ℝ) + 1)) :
    (∫ θ in (-Real.pi)..Real.pi, ‖∑' n : ℕ, c n * circlePt R θ ^ n‖ ^ 2) =
      2 * Real.pi * ∑' n : ℕ, ‖c n‖ ^ 2 * R ^ (2 * n) := by
  obtain ⟨B, hB0, hB⟩ := hc_bound
  have hsumm1 : Summable (fun n : ℕ ↦ B * ((n : ℝ) + 1) * R ^ n) := by
    simpa [mul_assoc] using (summable_nat_add_one_mul_pow hR0 hR1).mul_left B
  have hsumm_c : ∀ θ : ℝ, Summable (fun n : ℕ ↦ c n * circlePt R θ ^ n) := fun θ ↦
    .of_norm_bounded hsumm1 fun n ↦ by
      rw [norm_mul, norm_pow, norm_circlePt hR0]
      exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg hR0 n)
  let bnd : ℕ × ℕ → ℝ := fun p ↦ (B * ((p.1 : ℝ) + 1) * R ^ p.1) * (B * ((p.2 : ℝ) + 1) * R ^ p.2)
  let f : ℕ × ℕ → ℝ → ℂ := fun p θ ↦
    c p.1 * starRingEnd ℂ (c p.2) *
      Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ)) : ℂ) * θ) * (R : ℂ) ^ (p.1 + p.2)
  have hnorm_f : ∀ p : ℕ × ℕ, ∀ θ : ℝ, ‖f p θ‖ ≤ bnd p := fun p θ ↦ by
    dsimp only [f, bnd]
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hR0,
      show (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ)) : ℂ) * (θ : ℂ)).re = 0 by simp [mul_assoc],
      Real.exp_zero, mul_one, pow_add]
    exact (by ring : ‖c p.1‖ * ‖c p.2‖ * (R ^ p.1 * R ^ p.2) =
      (‖c p.1‖ * R ^ p.1) * (‖c p.2‖ * R ^ p.2)) ▸
      mul_le_mul (mul_le_mul_of_nonneg_right (hB p.1) (pow_nonneg hR0 p.1))
        (mul_le_mul_of_nonneg_right (hB p.2) (pow_nonneg hR0 p.2)) (by positivity) (by positivity)
  have hsumm_prod := hsumm1.mul_of_nonneg hsumm1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hprod_eq : ∀ θ : ℝ,
      ((‖∑' n : ℕ, c n * circlePt R θ ^ n‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℕ × ℕ, f p θ := fun θ ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      Complex.conj_tsum (f := fun m : ℕ ↦ c m * circlePt R θ ^ m)]
    have hcauchy := (hsumm_c θ).tsum_mul_tsum (hsumm_c θ).star
      (.of_norm_bounded hsumm_prod fun p ↦ by
        rw [norm_mul, norm_star, norm_mul, norm_mul, norm_pow, norm_pow, norm_circlePt hR0]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hB p.1) (pow_nonneg hR0 p.1))
          (mul_le_mul_of_nonneg_right (hB p.2) (pow_nonneg hR0 p.2))
          (by positivity) (by positivity))
    simp_rw [Complex.star_def] at hcauchy; rw [hcauchy]; refine tsum_congr fun p ↦ ?_
    dsimp only [f]; rw [circlePt_def]
    rw [map_mul, map_pow, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, mul_pow, mul_pow, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    calc c p.1 * ((R : ℂ) ^ p.1 * Complex.exp ((p.1 : ℂ) * (Complex.I * (θ : ℂ)))) *
          (starRingEnd ℂ (c p.2) *
            ((R : ℂ) ^ p.2 * Complex.exp ((p.2 : ℂ) * (-Complex.I * (θ : ℂ)))))
        = c p.1 * starRingEnd ℂ (c p.2) *
            (Complex.exp ((p.1 : ℂ) * (Complex.I * (θ : ℂ))) *
              Complex.exp ((p.2 : ℂ) * (-Complex.I * (θ : ℂ)))) *
            ((R : ℂ) ^ p.1 * (R : ℂ) ^ p.2) := by ring
      _ = _ := by rw [← Complex.exp_add, ← pow_add]; congr 3; push_cast; ring
  have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := -Real.pi) (b := Real.pi) (fun p _ ↦ bnd p)
    (fun p ↦ (by dsimp only [f]; fun_prop : Continuous (f p)).aestronglyMeasurable)
    (fun p ↦ Filter.Eventually.of_forall fun θ _ ↦ hnorm_f p θ)
    (Filter.Eventually.of_forall fun _ _ ↦ hsumm_prod)
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (Filter.Eventually.of_forall fun θ _ ↦
      (Summable.of_norm_bounded hsumm_prod fun p ↦ hnorm_f p θ).hasSum)
  have heach : ∀ p : ℕ × ℕ, (∫ θ in (-Real.pi)..Real.pi, f p θ) =
      if p.1 = p.2 then ((2 * Real.pi * (‖c p.1‖ ^ 2 * R ^ (2 * p.1)) : ℝ) : ℂ) else 0 := fun p ↦ by
    simp_rw [fun θ ↦ (show f p θ = (c p.1 * starRingEnd ℂ (c p.2) * (R : ℂ) ^ (p.1 + p.2)) *
      Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ)) : ℂ) * θ) by dsimp only [f]; ring)]
    rw [intervalIntegral.integral_const_mul, ← Int.cast_sub (p.1 : ℤ) (p.2 : ℤ),
      integral_exp_I_mul_zpow ((p.1 : ℤ) - (p.2 : ℤ))]
    by_cases h12 : p.1 = p.2
    · obtain ⟨a, b⟩ := p; dsimp only at h12; subst h12
      simp only [sub_self, ↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, ← two_mul]; push_cast; ring
    · simp [h12, show (p.1 : ℤ) - (p.2 : ℤ) ≠ 0 by omega]
  have hs_diag : Summable (fun p : ℕ × ℕ ↦
      if p.1 = p.2 then ((2 * Real.pi * (‖c p.1‖ ^ 2 * R ^ (2 * p.1)) : ℝ) : ℂ) else 0) := by
    refine .of_norm ((hsumm_prod.mul_left (2 * Real.pi)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
    split_ifs with h12
    · obtain ⟨a, b⟩ := p; dsimp only at h12; subst h12
      simp only [Complex.norm_real, two_mul, pow_add]; rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖c a‖ ^ 2 ≤ (B * ((a : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB a) 2
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsq (by positivity)) (by positivity)).trans_eq (by ring)
    · simp only [norm_zero]; positivity
  refine Complex.ofReal_injective ?_
  rw [← intervalIntegral.integral_ofReal]; simp_rw [hprod_eq]
  rw [← hhas.tsum_eq, tsum_congr heach, hs_diag.tsum_prod]
  simp_rw [fun a ↦ tsum_ite_eq' a (fun _ : ℕ ↦ ((2 * Real.pi * (‖c a‖ ^ 2 * R ^ (2 * a)) : ℝ) : ℂ))]
  rw [← Complex.ofReal_tsum, tsum_mul_left, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

private lemma parseval_head_bound {N M : ℕ} (hN : 3 ≤ N) (hM_eq : M = N ^ 3) {r : ℝ}
    (hr_pos : 0 < r) (hr_lt1 : r < 1) (hinv1r : (1 - r)⁻¹ ≤ (N : ℝ)) :
    let c : ℕ → ℂ := fun n ↦ if n = 0 then -1 else (vonMangoldt n : ℂ) - 1
    let C_ψ : ℝ := Real.log 4 + 4
    ∑ n ∈ Finset.Icc 1 M, ‖c n‖ ^ 2 * r ^ n ≤ (12 * C_ψ + 2) * (N : ℝ) * Real.log (N : ℝ) := by
  intro c C_ψ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_ψ : 0 < C_ψ := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN
  have hterm_le : ∀ n ∈ Finset.Icc 1 M, ‖c n‖ ^ 2 * r ^ n ≤
      6 * Real.log (N : ℝ) * (vonMangoldt n * r ^ n) + 2 * r ^ n := fun n hn ↦ by
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    have hlog_le : Real.log (n : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (n : ℝ))
        (Nat.cast_le.mpr hnM)
      rw [hM_eq, Nat.cast_pow, Real.log_pow] at h1; norm_num at h1; linarith
    have hc_sq : ‖c n‖ ^ 2 ≤ 6 * Real.log (N : ℝ) * vonMangoldt n + 2 := by
      simp only [c, show n ≠ 0 by omega, ↓reduceIte, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have := ArithmeticFunction.vonMangoldt_le_log (n := n)
      nlinarith [sq_nonneg (vonMangoldt n + 1)]
    exact (mul_le_mul_of_nonneg_right hc_sq (pow_nonneg hr_pos.le n)).trans_eq (by ring)
  have hsum_vm : ∑ n ∈ Finset.Icc 1 M, vonMangoldt n * r ^ n ≤ 2 * C_ψ * (N : ℝ) := by
    have hvm_diff : ∀ n ∈ Finset.Icc 1 M,
        vonMangoldt n = Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n - 1 : ℕ) : ℝ) := fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast,
        ← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
        Order.succ_eq_add_one, show n - 1 + 1 = n by omega, Finset.sum_Ico_succ_top (Nat.zero_le n)]
      ring
    have habp_aux : ∀ K : ℕ, 1 ≤ K →
        ∑ n ∈ Finset.Icc 1 K, (Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n - 1 : ℕ) : ℝ)) * r ^ n =
        Chebyshev.psi (K : ℝ) * r ^ K +
          (1 - r) * ∑ n ∈ Finset.Icc 1 (K - 1), Chebyshev.psi (n : ℝ) * r ^ n := by
      intro K hK1; induction K, hK1 using Nat.le_induction with
      | base => simp [Chebyshev.psi_eq_zero_of_le_one]
      | succ m hm ih =>
        have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
        rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, ih]
        conv_rhs => rw [← hm1, Finset.sum_Icc_succ_top (by omega), hm1]
        rw [pow_succ _ m]; ring
    rw [Finset.sum_congr rfl fun n hn ↦ by rw [hvm_diff n hn],
      habp_aux M (by rw [hM_eq]; exact Nat.one_le_pow 3 N (by omega))]
    have hMr : (M : ℝ) * r ^ M ≤ (N : ℝ) := by
      have hsum_ge : (M : ℝ) * r ^ M ≤ ∑ j ∈ Finset.range M, r ^ j :=
        (by simp : (M : ℝ) * r ^ M = ∑ _ ∈ Finset.range M, r ^ M) ▸
          Finset.sum_le_sum fun j hj ↦
            pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Finset.mem_range.mp hj).le
      have h1 : (1 - r) * ((M : ℝ) * r ^ M) ≤ 1 := by
        have := geom_sum_mul r M; nlinarith [pow_nonneg hr_pos.le M]
      exact (by field_simp [(by linarith : 1 - r ≠ 0)] :
        (M : ℝ) * r ^ M = ((1 - r) * ((M : ℝ) * r ^ M)) * (1 - r)⁻¹) ▸
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by linarith)
    have hsum_lin : ∑ n ∈ Finset.Icc 1 (M - 1), (n : ℝ) * r ^ n ≤ (1 - r)⁻¹ ^ 2 := by
      obtain ⟨hch1, heq1⟩ := tsum_choose_add_mul_pow 1
        (z := (r : ℂ)) (by simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_lt1)
      have hre1 := congrArg Complex.re heq1
      simp_rw [Nat.choose_one_right, Nat.cast_add, ← Complex.ofReal_natCast,
        ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_tsum,
        Complex.ofReal_re] at hre1
      push_cast at hre1
      have hch1' : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) :=
        hch1.congr fun n ↦ by simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hcast : ((1 - (r : ℂ))⁻¹ ^ (1 + 1)).re = (1 - r)⁻¹ ^ 2 := by
        have : (1 - (r : ℂ))⁻¹ ^ (1 + 1) = (((1 - r)⁻¹ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      exact ((Finset.sum_le_sum fun n _ ↦ by nlinarith [pow_nonneg hr_pos.le n]).trans
        (hch1'.sum_le_tsum _ fun _ _ ↦ by positivity)).trans_eq (hre1.trans hcast)
    refine ((add_le_add (mul_le_mul_of_nonneg_right
        (Chebyshev.psi_le_const_mul_self (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
        (Chebyshev.psi_le_const_mul_self (by positivity)) (by positivity)) (by linarith))).trans_eq
      (by simp_rw [mul_assoc, ← Finset.mul_sum]; dsimp only [C_ψ])).trans ?_
    have hinner : (M : ℝ) * r ^ M + (1 - r) * ∑ n ∈ Finset.Icc 1 (M - 1), (n : ℝ) * r ^ n ≤
        2 * (N : ℝ) := by
      have : (1 - r) * (1 - r)⁻¹ ^ 2 = (1 - r)⁻¹ := by
        rw [sq]; field_simp [(by linarith : 1 - r ≠ 0)]
      nlinarith [mul_le_mul_of_nonneg_left hsum_lin (by linarith : 0 ≤ 1 - r)]
    nlinarith
  have hsum_geom : ∑ n ∈ Finset.Icc 1 M, r ^ n ≤ (N : ℝ) := by
    have hnr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_pos.le]
    exact ((summable_geometric_of_norm_lt_one hnr).sum_le_tsum (Finset.Icc 1 M)
      (fun _ _ ↦ by positivity)).trans ((tsum_geometric_of_norm_lt_one hnr).le.trans hinv1r)
  exact ((Finset.sum_le_sum hterm_le).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hsum_vm (by positivity : 0 ≤ 6 * Real.log (N : ℝ))])

private lemma parseval_tail_bound {N M : ℕ} (hN : 3 ≤ N) (hM_eq : M = N ^ 3) {r : ℝ}
    (hr_eq : r = (1 - 1 / (N : ℝ)) ^ 2) (hinv1r : (1 - r)⁻¹ ≤ (N : ℝ)) :
    let c : ℕ → ℂ := fun n ↦ if n = 0 then -1 else (vonMangoldt n : ℂ) - 1
    Summable (fun n : ℕ ↦ ‖c n‖ ^ 2 * r ^ n) ∧
      (∑' m : ℕ, ‖c (m + (M + 1))‖ ^ 2 * r ^ (m + (M + 1))) ≤
        (N : ℝ) * Real.log (N : ℝ) := by
  intro c
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  obtain ⟨hR_pos, hR_lt1⟩ := circleRadius_pos_lt_one hN
  have hr_pos : 0 < r := by rw [hr_eq]; exact sq_pos_of_pos hR_pos
  have hr_lt1 : r < 1 := by rw [hr_eq]; exact pow_lt_one₀ hR_pos.le hR_lt1 (by omega)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN
  have hch2_real := real_tsum_choose_add_mul_pow 2 hr_pos.le hr_lt1
  have hm1_le_ch2 : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((m + 2).choose 2 : ℝ) := fun m ↦ by
    have hdiv : 2 ∣ (m + 2) * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    have hchR : ((m + 2).choose 2 : ℝ) * 2 = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by
        rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]; exact Nat.div_mul_cancel hdiv)
    push_cast at hchR ⊢; nlinarith
  have hsumm_m1 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m) :=
    (hch2_real.1.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦
      (mul_le_mul_of_nonneg_right (hm1_le_ch2 m) (pow_nonneg hr_pos.le m)).trans_eq (by ring)
  have hsumm_lhs : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2 * r ^ n) :=
    hsumm_m1.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_vonMangoldt_sub_one_le n) 2)
      (pow_nonneg hr_pos.le n)
  refine ⟨hsumm_lhs, ?_⟩
  have hrM : r ^ (M + 1) ≤ Real.exp (-2 * (N : ℝ) ^ 2) := by
    have hr_exp : r ≤ Real.exp (-(2 / (N : ℝ))) := by
      rw [hr_eq]
      exact (pow_le_pow_left₀ hR_pos.le (by
        have := Real.add_one_le_exp (-(1 / (N : ℝ))); linarith) 2
        ).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    exact (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Nat.le_succ M)).trans
      ((pow_le_pow_left₀ hr_pos.le hr_exp M).trans_eq (by
        rw [← Real.exp_nat_mul]; congr 1; rw [hM_eq]; push_cast; field_simp [hN_pos.ne']))
  have htsum_m1_le : ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m ≤ 2 * (N : ℝ) ^ 3 := by
    have h1 : ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m ≤
        2 * ∑' m : ℕ, ((m + 2).choose 2 : ℝ) * r ^ m := by
      rw [← tsum_mul_left]
      exact hsumm_m1.tsum_le_tsum (fun m ↦ (mul_le_mul_of_nonneg_right (hm1_le_ch2 m)
        (pow_nonneg hr_pos.le m)).trans_eq (by ring)) (hch2_real.1.mul_left 2)
    rw [hch2_real.2] at h1; exact h1.trans (by gcongr)
  have htail_term : ∀ m : ℕ, ‖c (m + (M + 1))‖ ^ 2 * r ^ (m + (M + 1)) ≤
      (4 * (N : ℝ) ^ 6 * Real.exp (-2 * (N : ℝ) ^ 2)) * (((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m) :=
    fun m ↦ by
      have hlin : ((m + (M + 1) : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) ^ 3 * ((m + 1 : ℕ) : ℝ) := by
        rw [hM_eq]; push_cast; have : (27 : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
      have hsq : ‖c (m + (M + 1))‖ ^ 2 ≤ 4 * (N : ℝ) ^ 6 * ((m + 1 : ℕ) : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_vonMangoldt_sub_one_le _) 2).trans
          ((pow_le_pow_left₀ (by positivity) hlin 2).trans_eq (by ring))
      rw [pow_add]
      exact (mul_le_mul hsq (mul_le_mul_of_nonneg_left hrM (pow_nonneg hr_pos.le m))
        (by positivity) (by positivity)).trans_eq (by ring)
  have hexp_N9 : 8 * (N : ℝ) ^ 9 * Real.exp (-2 * (N : ℝ) ^ 2) ≤ 1 := by
    have hterm10 := (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega : 10 < 11))).trans
      (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ) ^ 2) 11)
    have hN11 : (177147 : ℝ) ≤ (N : ℝ) ^ 11 :=
      (by norm_num : (177147 : ℝ) ≤ (3 : ℝ) ^ 11).trans (pow_le_pow_left₀ (by norm_num) hN3 11)
    have hpow20 : 8 * (N : ℝ) ^ 9 ≤ (2 * (N : ℝ) ^ 2) ^ 10 / (Nat.factorial 10 : ℝ) := by
      rw [le_div_iff₀ (by norm_num), show (Nat.factorial 10 : ℝ) = 3628800 by norm_num]
      nlinarith [pow_nonneg hN_pos.le 9, show (2 * (N : ℝ) ^ 2) ^ 10 =
        (1024 * (N : ℝ) ^ 11) * (N : ℝ) ^ 9 by ring]
    exact (mul_le_mul_of_nonneg_right (hpow20.trans hterm10) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; simp)
  have htsum_tail : ∑' m : ℕ, ‖c (m + (M + 1))‖ ^ 2 * r ^ (m + (M + 1)) ≤
      (4 * (N : ℝ) ^ 6 * Real.exp (-2 * (N : ℝ) ^ 2)) *
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m := by
    rw [← tsum_mul_left]
    exact (hsumm_lhs.comp_injective (fun a b h ↦ by omega)).tsum_le_tsum htail_term
      (hsumm_m1.mul_left _)
  exact (htsum_tail.trans ((mul_le_mul_of_nonneg_left htsum_m1_le (by positivity)).trans_eq
    (by ring))).trans (hexp_N9.trans (by nlinarith))

/-- Parseval second-moment bound on the circle `‖z‖ = 1 - 1 / N`:
`∫ θ in (-π)..π, ‖F(R e^{iθ}) - (1 - R e^{iθ})⁻¹‖² ≤ C_p N log N`. -/
theorem parseval_vonMangoldtSeries_sub_inv :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ N : ℕ, 3 ≤ N →
      let R : ℝ := 1 - 1 / (N : ℝ)
      (∫ θ in (-Real.pi)..Real.pi,
        ‖vonMangoldtSeries ((R : ℂ) * Complex.exp (Complex.I * θ)) -
          (1 - (R : ℂ) * Complex.exp (Complex.I * θ))⁻¹‖ ^ 2) ≤
        C_p * (N : ℝ) * Real.log (N : ℝ) := by
  set C_ψ : ℝ := Real.log 4 + 4
  have hC_ψ : 0 < C_ψ := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  set C_p : ℝ := 2 * Real.pi * (20 * C_ψ + 30)
  refine ⟨C_p, by positivity, fun N hN ↦ ?_⟩
  dsimp only; set R : ℝ := 1 - 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  obtain ⟨hR_pos, hR_lt1⟩ := circleRadius_pos_lt_one hN
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN
  let c : ℕ → ℂ := fun n ↦ if n = 0 then -1 else (vonMangoldt n : ℂ) - 1
  simp_rw [show ∀ θ : ℝ,
      vonMangoldtSeries ((R : ℂ) * Complex.exp (Complex.I * θ)) -
        (1 - (R : ℂ) * Complex.exp (Complex.I * θ))⁻¹ =
      ∑' n : ℕ, c n * circlePt R θ ^ n from fun θ ↦
    (tsum_vonMangoldt_sub_one_circle hR_pos.le hR_lt1 θ).symm]
  rw [parseval_circle_powerSeries hR_pos.le hR_lt1
    ⟨1, zero_le_one, fun n ↦ by simpa using norm_vonMangoldt_sub_one_le n⟩]
  set r : ℝ := R ^ 2
  have hr_pos : 0 < r := sq_pos_of_pos hR_pos
  have hr_lt1 : r < 1 := pow_lt_one₀ hR_pos.le hR_lt1 (by omega)
  have hinv1r : (1 - r)⁻¹ ≤ (N : ℝ) := by
    rw [inv_le_comm₀ (by linarith) hN_pos, ← one_div]
    have h2 : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hN_pos (by nlinarith)
    have h1 : 1 - r = 2 / (N : ℝ) - 1 / (N : ℝ) ^ 2 := by dsimp only [r, R]; ring
    linarith [show 2 / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) by ring]
  simp_rw [pow_mul]
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = N ^ 3 := ⟨N ^ 3, rfl⟩
  obtain ⟨hsumm_lhs, htail_bd⟩ :=
    parseval_tail_bound hN hM_eq (rfl : r = (1 - 1 / (N : ℝ)) ^ 2) hinv1r
  have hhead_bd := parseval_head_bound hN hM_eq hr_pos hr_lt1 hinv1r
  have hhead_range : ∑ k ∈ Finset.range M, ‖c (k + 1)‖ ^ 2 * r ^ (k + 1) ≤
      (12 * C_ψ + 2) * (N : ℝ) * Real.log (N : ℝ) := by
    have hrew : ∑ k ∈ Finset.range M, ‖c (k + 1)‖ ^ 2 * r ^ (k + 1) =
        ∑ n ∈ Finset.Icc 1 M, ‖c n‖ ^ 2 * r ^ n := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [add_comm]
    rw [hrew]; exact hhead_bd
  rw [← hsumm_lhs.sum_add_tsum_nat_add (M + 1), Finset.sum_range_succ']
  simp only [↓reduceIte, norm_neg, norm_one, one_pow, pow_zero, mul_one]
  have h1_le : (1 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith
  dsimp only [C_p]
  nlinarith [Real.pi_pos, show 0 ≤ (N : ℝ) * Real.log (N : ℝ) by positivity,
    show 0 ≤ C_ψ * ((N : ℝ) * Real.log (N : ℝ)) by positivity]

/-! ### Section 3c: Minor-Arc Cauchy–Schwarz Bound and Chebyshev `ψ(x) - x` Estimate -/

private lemma cauchy_schwarz_setIntegral {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.Icc (-Real.pi) Real.pi) {f h : ℝ → ℝ}
    (hf : Continuous f) (hh : Continuous h) :
    (∫ θ in S, f θ * h θ) ≤ Real.sqrt (∫ θ in S, f θ ^ 2) * Real.sqrt (∫ θ in S, h θ ^ 2) := by
  set I_f : ℝ := ∫ θ in S, f θ ^ 2; set I_h : ℝ := ∫ θ in S, h θ ^ 2
  have hIf0 : 0 ≤ I_f := MeasureTheory.setIntegral_nonneg hS_meas fun _ _ ↦ sq_nonneg _
  have hIh0 : 0 ≤ I_h := MeasureTheory.setIntegral_nonneg hS_meas fun _ _ ↦ sq_nonneg _
  set A : ℝ := Real.sqrt I_h; set B : ℝ := Real.sqrt I_f
  by_cases hAB : A * B = 0
  · have hzero : ∀ {u v : ℝ → ℝ}, Continuous u → (∫ θ in S, u θ ^ 2) = 0 →
        (∫ θ in S, u θ * v θ) = 0 := fun hu h0 ↦ by
      have hae := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hu.pow 2).integrableOn_Icc.mono_set hS_sub)).mp h0
      exact MeasureTheory.integral_eq_zero_of_ae (by
        filter_upwards [hae] with θ hθ; simp only [Pi.zero_apply, sq_eq_zero_iff] at hθ ⊢
        rw [hθ, zero_mul])
    suffices (∫ θ in S, f θ * h θ) = 0 by rw [this]; positivity
    rcases mul_eq_zero.mp hAB with hA | hB
    · simpa [mul_comm] using hzero (v := f) hh (by nlinarith [Real.sq_sqrt hIh0])
    · exact hzero (v := h) hf (by nlinarith [Real.sq_sqrt hIf0])
  · have hAB_pos : 0 < A * B :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hAB)
    have hnonneg : 0 ≤ ∫ θ in S, (A ^ 2 * f θ ^ 2 + B ^ 2 * h θ ^ 2 - 2 * A * B * (f θ * h θ)) :=
      MeasureTheory.setIntegral_nonneg hS_meas fun θ _ ↦ by
        nlinarith [sq_nonneg (A * f θ - B * h θ)]
    have hint_f2' : Integrable (fun θ ↦ A ^ 2 * f θ ^ 2) (volume.restrict S) :=
      ((by fun_prop : Continuous fun θ ↦ A ^ 2 * f θ ^ 2).integrableOn_Icc).mono_set hS_sub
    have hint_h2' : Integrable (fun θ ↦ B ^ 2 * h θ ^ 2) (volume.restrict S) :=
      ((by fun_prop : Continuous fun θ ↦ B ^ 2 * h θ ^ 2).integrableOn_Icc).mono_set hS_sub
    have hint_fh' : Integrable (fun θ ↦ 2 * A * B * (f θ * h θ)) (volume.restrict S) :=
      ((by fun_prop : Continuous fun θ ↦ 2 * A * B * (f θ * h θ)).integrableOn_Icc).mono_set hS_sub
    have hrew : (∫ θ in S, (A ^ 2 * f θ ^ 2 + B ^ 2 * h θ ^ 2 - 2 * A * B * (f θ * h θ))) =
        A ^ 2 * I_f + B ^ 2 * I_h - 2 * A * B * (∫ θ in S, f θ * h θ) := by
      rw [MeasureTheory.integral_sub
          (f := fun θ ↦ A ^ 2 * f θ ^ 2 + B ^ 2 * h θ ^ 2)
          (g := fun θ ↦ 2 * A * B * (f θ * h θ))
          (hint_f2'.add hint_h2') hint_fh',
        MeasureTheory.integral_add
          (f := fun θ ↦ A ^ 2 * f θ ^ 2) (g := fun θ ↦ B ^ 2 * h θ ^ 2)
          hint_f2' hint_h2',
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    exact (le_of_mul_le_mul_left (by
      nlinarith [Real.sq_sqrt hIh0, Real.sq_sqrt hIf0, hnonneg, hrew] :
      (2 * (A * B)) * (∫ θ in S, f θ * h θ) ≤ (2 * (A * B)) * (A * B))
      (mul_pos zero_lt_two hAB_pos)).trans_eq (mul_comm _ _)

private lemma setIntegral_le_intervalIntegral_pi {S : Set ℝ}
    (hS_sub : S ⊆ Set.Icc (-Real.pi) Real.pi) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ θ, 0 ≤ g θ) :
    (∫ θ in S, g θ) ≤ ∫ θ in (-Real.pi)..Real.pi, g θ := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact MeasureTheory.setIntegral_mono_set (hg.integrableOn_Icc (μ := MeasureTheory.volume))
    (Filter.Eventually.of_forall hg0) (Filter.Eventually.of_forall fun _ hθ ↦ hS_sub hθ)

/-- Minor-arc contribution to the circle integral is
`O(N^{1 - δ / (2(k + 1))} (log N)^{1/2})`. -/
theorem minorArc_integral_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C_min : ℝ, 0 < C_min ∧ ∀ N : ℕ, 3 ≤ N →
      let R : ℝ := 1 - 1 / (N : ℝ)
      let S_min : Set ℝ :=
        {θ ∈ Set.Icc (-Real.pi) Real.pi |
          ¬ isMajorArc k N δ ((R : ℂ) * Complex.exp (Complex.I * θ))}
      (∫ θ in S_min,
        ‖(vonMangoldtSeries ((R : ℂ) * Complex.exp (Complex.I * θ)) -
            (1 - (R : ℂ) * Complex.exp (Complex.I * θ))⁻¹) *
          cauchyShiftKernel N ((R : ℂ) * Complex.exp (Complex.I * θ)) *
          (Complex.I * ((R : ℂ) * Complex.exp (Complex.I * θ)))‖) ≤
        C_min * (N : ℝ) ^ (1 - δ / (2 * ((k : ℝ) + 1))) *
          (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C_p, hC_p, hparseval⟩ := parseval_vonMangoldtSeries_sub_inv
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set C_min : ℝ := Real.sqrt (128 * Real.exp 3 * C_p)
  refine ⟨C_min, by positivity, fun N hN ↦ ?_⟩
  dsimp only; set R : ℝ := 1 - 1 / (N : ℝ)
  set S_min : Set ℝ :=
    {θ ∈ Set.Icc (-Real.pi) Real.pi | ¬ isMajorArc k N δ ((R : ℂ) * Complex.exp (Complex.I * θ))}
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hR_pos, hR_lt1⟩ := circleRadius_pos_lt_one hN
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by linarith [one_le_log_of_three_le hN]
  obtain ⟨hf_cont, hh_cont⟩ := continuous_circleFactors N hR_pos hR_lt1
  let f : ℝ → ℝ := fun θ ↦ ‖vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹‖
  let h : ℝ → ℝ := fun θ ↦ ‖cauchyShiftKernel N (circlePt R θ) * (Complex.I * circlePt R θ)‖
  have hS_meas : MeasurableSet S_min := measurableSet_Icc.inter (measurableSet_lt
    ((continuous_const.sub (continuous_circlePt R)).norm.measurable) measurable_const).compl
  have hS_sub_Icc : S_min ⊆ Set.Icc (-Real.pi) Real.pi := fun _ hθ ↦ hθ.1
  set c₀ : ℝ := (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)
  have hc₀_pos : 0 < c₀ := by positivity
  have hh_sq_pt : ∀ θ ∈ S_min, h θ ^ 2 ≤ 16 * Real.exp 3 * (c₀ + |θ| / 4)⁻¹ ^ 2 := fun θ hθ ↦ by
    have hmin : c₀ ≤ ‖1 - circlePt R θ‖ := by
      have hnot := hθ.2; rw [isMajorArc_def] at hnot; rw [circlePt_def]; exact le_of_not_gt hnot
    have hden_le : (c₀ + |θ| / 4) / 2 ≤ ‖1 - circlePt R θ‖ := by
      rw [circlePt_def] at hmin ⊢; linarith [(norm_one_sub_circle_lower hN hθ.1).2]
    have hh_le : h θ ≤ 4 * Real.exp (3 / 2) * (c₀ + |θ| / 4)⁻¹ :=
      (cauchyShiftKernel_mul_norm_le hN θ).trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans_eq
          (by rw [div_div_eq_mul_div, div_eq_mul_inv]; ring))
    have hexp3 : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hh_le 2).trans_eq (by rw [← hexp3]; ring)
  have hint_pos_half : (∫ θ in (0 : ℝ)..Real.pi, (c₀ + θ / 4)⁻¹ ^ 2) ≤ 4 * c₀⁻¹ := by
    have hcont_inv : ContinuousOn (fun t : ℝ ↦ (c₀ + t / 4)⁻¹ ^ 2) (Set.uIcc 0 Real.pi) := by
      rw [Set.uIcc_of_le Real.pi_pos.le]
      exact .pow (.inv₀ (by fun_prop) fun t ht ↦ by linarith [ht.1]) 2
    have hderiv : ∀ t ∈ Set.uIcc 0 Real.pi,
        HasDerivAt (fun u : ℝ ↦ -4 * (c₀ + u / 4)⁻¹) ((c₀ + t / 4)⁻¹ ^ 2) t := fun t ht ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      convert (((hasDerivAt_id' t).div_const 4).const_add c₀ |>.inv
        (by linarith [ht.1])).const_mul (-4) using 1; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_inv.intervalIntegrable]
    have : 0 ≤ 4 * (c₀ + Real.pi / 4)⁻¹ := by positivity
    linarith [show -4 * (c₀ + Real.pi / 4)⁻¹ - -4 * (c₀ + 0 / 4)⁻¹ =
      4 * c₀⁻¹ - 4 * (c₀ + Real.pi / 4)⁻¹ by ring]
  have hcont_abs : Continuous (fun θ : ℝ ↦ (c₀ + |θ| / 4)⁻¹ ^ 2) :=
    .pow (.inv₀ (by fun_prop) fun θ ↦ by positivity) 2
  have hint_abs : (∫ θ in (-Real.pi)..Real.pi, (c₀ + |θ| / 4)⁻¹ ^ 2) ≤ 8 * c₀⁻¹ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable (-Real.pi) 0) (hcont_abs.intervalIntegrable 0 Real.pi)]
    have h2 : (∫ θ in (0 : ℝ)..Real.pi, (c₀ + |θ| / 4)⁻¹ ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, (c₀ + θ / 4)⁻¹ ^ 2 := intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ; rw [abs_of_nonneg hθ.1]
    have h1 : (∫ θ in (-Real.pi)..(0 : ℝ), (c₀ + |θ| / 4)⁻¹ ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, (c₀ + θ / 4)⁻¹ ^ 2 := by
      have hneg := intervalIntegral.integral_comp_neg
        (a := (0 : ℝ)) (b := Real.pi) (fun θ : ℝ ↦ (c₀ + |θ| / 4)⁻¹ ^ 2)
      simp only [neg_zero, abs_neg] at hneg; exact hneg.symm.trans h2
    rw [h1, h2]; linarith
  have hIh_le : (∫ θ in S_min, h θ ^ 2) ≤ 128 * Real.exp 3 * (N : ℝ) ^ (1 - δ / ((k : ℝ) + 1)) := by
    have h1 := MeasureTheory.setIntegral_mono_on (μ := MeasureTheory.volume)
      ((hh_cont.pow 2).integrableOn_Icc.mono_set hS_sub_Icc)
      ((hcont_abs.const_mul (16 * Real.exp 3)).integrableOn_Icc.mono_set hS_sub_Icc)
      hS_meas hh_sq_pt
    have h2 : (∫ θ in S_min, 16 * Real.exp 3 * (c₀ + |θ| / 4)⁻¹ ^ 2) ≤
        16 * Real.exp 3 * ∫ θ in (-Real.pi)..Real.pi, (c₀ + |θ| / 4)⁻¹ ^ 2 :=
      (setIntegral_le_intervalIntegral_pi hS_sub_Icc (hcont_abs.const_mul _)
        fun _ ↦ by positivity).trans_eq
        (intervalIntegral.integral_const_mul _ (fun θ : ℝ ↦ (c₀ + |θ| / 4)⁻¹ ^ 2))
    exact ((h1.trans h2).trans (mul_le_mul_of_nonneg_left hint_abs (by positivity))).trans_eq (by
      rw [show c₀⁻¹ = (N : ℝ) ^ (1 - δ / ((k : ℝ) + 1)) by
        dsimp only [c₀]; rw [← Real.rpow_neg hN_pos.le, neg_sub]]; ring)
  have hIf_le : (∫ θ in S_min, f θ ^ 2) ≤ C_p * (N : ℝ) * Real.log (N : ℝ) :=
    (setIntegral_le_intervalIntegral_pi hS_sub_Icc (hf_cont.pow 2) fun _ ↦ sq_nonneg _).trans
      (hparseval N hN)
  simp_rw [show ∀ θ : ℝ,
      ‖(vonMangoldtSeries ((R : ℂ) * Complex.exp (Complex.I * θ)) -
          (1 - (R : ℂ) * Complex.exp (Complex.I * θ))⁻¹) *
        cauchyShiftKernel N ((R : ℂ) * Complex.exp (Complex.I * θ)) *
        (Complex.I * ((R : ℂ) * Complex.exp (Complex.I * θ)))‖ = f θ * h θ from fun θ ↦ by
    dsimp only [f, h]; rw [circlePt_def, mul_assoc, norm_mul]]
  have hsqrt_f : Real.sqrt (∫ θ in S_min, f θ ^ 2) ≤
      Real.sqrt C_p * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
    (Real.sqrt_le_sqrt hIf_le).trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow (N : ℝ), Real.sqrt_eq_rpow (Real.log (N : ℝ))])
  have hsqrt_h : Real.sqrt (∫ θ in S_min, h θ ^ 2) ≤
      Real.sqrt (128 * Real.exp 3) * (N : ℝ) ^ ((1 - δ / ((k : ℝ) + 1)) / 2) :=
    (Real.sqrt_le_sqrt hIh_le).trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((N : ℝ) ^ _),
        ← Real.rpow_mul hN_pos.le]; congr 2; ring)
  have hp : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 - δ / ((k : ℝ) + 1)) / 2) =
      (N : ℝ) ^ (1 - δ / (2 * ((k : ℝ) + 1))) := by
    rw [← Real.rpow_add hN_pos]; congr 1; field_simp; ring
  exact ((cauchy_schwarz_setIntegral hS_meas hS_sub_Icc hf_cont hh_cont).trans
    (mul_le_mul hsqrt_f hsqrt_h (Real.sqrt_nonneg _) (by positivity))).trans_eq (by
    rw [show C_min = Real.sqrt (128 * Real.exp 3) * Real.sqrt C_p from
      Real.sqrt_mul (by positivity) C_p, ← hp]; ring)

/-- Under an asymptotic formula `S_k(X) = X^k / k! + O(X^{k - δ})`, Chebyshev's function
satisfies `|ψ(x) - x| ≤ C₃ x^{1 - δ / (2(k + 1))} (log x)^{1/2}` for all `x ≥ 2`. -/
theorem exists_abs_psi_sub_le_of_goldbach_error {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hS : ∃ C > 0, ∀ X ≥ 1,
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ ((k : ℝ) - δ)) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤
        C₃ * x ^ (1 - δ / (2 * ((k : ℝ) + 1))) * (Real.log x) ^ (1 / 2 : ℝ) := by
  obtain ⟨C_maj, hC_maj, hmaj⟩ := majorArc_integral_bound hk hδ0 hδ1 hS
  obtain ⟨C_min, hC_min, hmin⟩ := minorArc_integral_bound hk hδ0 hδ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := 1 - δ / (2 * ((k : ℝ) + 1))
  have hα_pos : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  set B₀ : ℝ := (2 * Real.pi)⁻¹ * (C_maj + C_min)
  set C₃ : ℝ := max (B₀ + 2) ((|Chebyshev.psi 2 - 2| + 1) /
    ((2 : ℝ) ^ α * (Real.log 2) ^ (1 / 2 : ℝ)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₃, by positivity, fun x hx ↦ ?_⟩
  set N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hx)
  have hNx_le : (N : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hxN_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hN_eq2 : N = 2
  · have hx2 : |(2 : ℝ) - x| ≤ 1 := by
      have : (N : ℝ) = 2 := by exact_mod_cast hN_eq2
      rw [abs_le]; constructor <;> linarith
    have hdiff_le : |Chebyshev.psi x - x| ≤ |Chebyshev.psi 2 - 2| + 1 := by
      rw [Chebyshev.psi_eq_psi_coe_floor x]; simp only [N, hN_eq2, Nat.cast_ofNat]
      rw [show Chebyshev.psi 2 - x = (Chebyshev.psi 2 - 2) + (2 - x) by ring]
      linarith [abs_add_le (Chebyshev.psi 2 - 2) (2 - x)]
    have hmono : (2 : ℝ) ^ α * (Real.log 2) ^ (1 / 2 : ℝ) ≤
        x ^ α * (Real.log x) ^ (1 / 2 : ℝ) := by gcongr
    exact (hdiff_le.trans_eq (by
      rw [show (|Chebyshev.psi 2 - 2| + 1) / ((2 : ℝ) ^ α * (Real.log 2) ^ (1 / 2 : ℝ)) *
        ((2 : ℝ) ^ α * (Real.log 2) ^ (1 / 2 : ℝ)) = |Chebyshev.psi 2 - 2| + 1 by
          field_simp])).trans
      ((mul_le_mul (le_max_right (B₀ + 2) _) hmono (by positivity) (by positivity)).trans_eq
        (by ring))
  · have hN3 : 3 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN3
    set R : ℝ := 1 - 1 / (N : ℝ)
    obtain ⟨hR_pos, hR_lt1⟩ := circleRadius_pos_lt_one hN3
    obtain ⟨hf_cont, hh_cont⟩ := continuous_circleFactors N hR_pos hR_lt1
    let g : ℝ → ℝ := fun θ ↦
      ‖(vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹) *
        cauchyShiftKernel N (circlePt R θ) * (Complex.I * circlePt R θ)‖
    let S_maj : Set ℝ := {θ ∈ Set.Icc (-Real.pi) Real.pi | isMajorArc k N δ (circlePt R θ)}
    let S_min : Set ℝ := {θ ∈ Set.Icc (-Real.pi) Real.pi | ¬ isMajorArc k N δ (circlePt R θ)}
    have hg_cont : Continuous g :=
      (show g = fun θ ↦ ‖vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹‖ *
          ‖cauchyShiftKernel N (circlePt R θ) * (Complex.I * circlePt R θ)‖ from
        funext fun θ ↦ by dsimp only [g]; rw [mul_assoc, norm_mul]) ▸ hf_cont.mul hh_cont
    have hS_min_meas : MeasurableSet S_min := measurableSet_Icc.inter (measurableSet_lt
      ((continuous_const.sub (continuous_circlePt R)).norm.measurable) measurable_const).compl
    have hunion : S_maj ∪ S_min = Set.Icc (-Real.pi) Real.pi := by ext θ; simp [S_maj, S_min]; tauto
    have hsplit_int : (∫ θ in (-Real.pi)..Real.pi, g θ) =
        (∫ θ in S_maj, g θ) + (∫ θ in S_min, g θ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← hunion,
        MeasureTheory.setIntegral_union
          (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S_maj) (h2 : _ ∈ S_min) ↦ h2.2 h1.2)
          hS_min_meas (hg_cont.integrableOn_Icc.mono_set (fun _ (h : _ ∈ S_maj) ↦ h.1))
          (hg_cont.integrableOn_Icc.mono_set (fun _ (h : _ ∈ S_min) ↦ h.1))]
    have hmaj_le : (∫ θ in S_maj, g θ) ≤
        C_maj * (N : ℝ) ^ α * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
      have hpow_le : (N : ℝ) ^ (1 - δ / ((k : ℝ) + 1)) ≤ (N : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          dsimp only [α]
          linarith [div_le_div_of_nonneg_left hδ0.le (by positivity : 0 < (k : ℝ) + 1)
            (by linarith : (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1))])
      have hprod_le : (N : ℝ) ^ (1 - δ / ((k : ℝ) + 1)) ≤
          (N : ℝ) ^ α * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
        (by linarith [hpow_le] : (N : ℝ) ^ (1 - δ / ((k : ℝ) + 1)) ≤ (N : ℝ) ^ α * 1).trans
          (mul_le_mul_of_nonneg_left (Real.one_le_rpow hlogN_ge1 (by norm_num)) (by positivity))
      exact ((hmaj N hN3).trans (mul_le_mul_of_nonneg_left hprod_le hC_maj.le)).trans_eq (by ring)
    have hpsiN : |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
        B₀ * (N : ℝ) ^ α * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← show ‖(Chebyshev.psi (N : ℝ) : ℂ) - (N : ℂ)‖ = |Chebyshev.psi (N : ℝ) - (N : ℝ)| by
          rw [← Complex.ofReal_natCast N, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs],
        chebyshevPsi_sub_eq_circleIntegral hN3, norm_mul, norm_inv, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
        mul_one]
      have hint_norm :
          ‖∫ θ in (-Real.pi)..Real.pi,
            (vonMangoldtSeries ((R : ℂ) * Complex.exp (Complex.I * θ)) -
              (1 - (R : ℂ) * Complex.exp (Complex.I * θ))⁻¹) *
            cauchyShiftKernel N ((R : ℂ) * Complex.exp (Complex.I * θ)) *
            (Complex.I * (R : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
          ∫ θ in (-Real.pi)..Real.pi, g θ :=
        (intervalIntegral.norm_integral_le_integral_norm
          (by linarith [Real.pi_pos])).trans_eq (intervalIntegral.integral_congr fun θ _ ↦ by
            dsimp only [g]; rw [circlePt_def]; ring_nf)
      have hmin' : (∫ θ in S_min, g θ) ≤ C_min * (N : ℝ) ^ α * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
        hmin N hN3
      have htot_le : (∫ θ in (-Real.pi)..Real.pi, g θ) ≤
          (C_maj + C_min) * (N : ℝ) ^ α * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [hsplit_int]; linarith [hmaj_le, hmin']
      exact (mul_le_mul_of_nonneg_left (hint_norm.trans htot_le) (by positivity)).trans_eq
        (by dsimp only [B₀]; ring)
    have hxN_abs : |(N : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h1_le : 1 ≤ (N : ℝ) ^ α * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
      have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ (N : ℝ)) hα_pos.le
      have := Real.one_le_rpow hlogN_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith
    have hdiff_x : |Chebyshev.psi x - x| ≤
        (B₀ + 2) * ((N : ℝ) ^ α * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
      rw [Chebyshev.psi_eq_psi_coe_floor x,
        show Chebyshev.psi (N : ℝ) - x = (Chebyshev.psi (N : ℝ) - (N : ℝ)) + ((N : ℝ) - x) by ring]
      linarith [abs_add_le (Chebyshev.psi (N : ℝ) - (N : ℝ)) ((N : ℝ) - x)]
    exact (hdiff_x.trans (mul_le_mul (le_max_left _ _)
      (by gcongr : (N : ℝ) ^ α * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤
        x ^ α * (Real.log x) ^ (1 / 2 : ℝ)) (by positivity) (by positivity))).trans_eq (by ring)

/-! ### Section 4: Mellin Representation and Quasi-Riemann Hypothesis (Theorem `\label{3}`) -/

private lemma log_rpow_three_halves_le {x ε : ℝ} (hx : 2 ≤ x) (hε : 0 < ε) :
    (Real.log x) ^ (1 / 2 : ℝ) * Real.log x ≤ ε ^ (-(3 / 2 : ℝ)) * x ^ (3 * ε / 2) := by
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : (Real.log x) ^ (1 / 2 : ℝ) * Real.log x = (Real.log x) ^ (3 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_add hlog_pos]; norm_num
  have h3 : (x ^ ε / ε) ^ (3 / 2 : ℝ) = ε ^ (-(3 / 2 : ℝ)) * x ^ (3 * ε / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by linarith), Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, mul_comm]
    congr 2; ring
  exact h1.trans_le ((Real.rpow_le_rpow hlog_pos.le (Real.log_le_rpow_div (by linarith) hε)
    (by norm_num)).trans_eq h3)

private lemma halfPlane_sdiff_one_isPreconnected {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    IsPreconnected ({s : ℂ | σ₀ < s.re} \ {1}) := by
  let U₁ : Set ℂ := {s | σ₀ < s.re} ∩ {s | 0 < s.im}
  let U₂ : Set ℂ := {s | σ₀ < s.re} ∩ {s | s.im < 0}
  let U₃ : Set ℂ := {s | 1 < s.re}
  let U₄ : Set ℂ := {s | σ₀ < s.re} ∩ {s | s.re < 1}
  have hU₁ := ((convex_halfSpace_re_gt σ₀).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hU₂ := ((convex_halfSpace_re_gt σ₀).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hU₃ := (convex_halfSpace_re_gt 1).isPreconnected
  have hU₄ := ((convex_halfSpace_re_gt σ₀).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have h1234 := (((hU₃.union (2 + Complex.I)
    (show (2 + Complex.I) ∈ U₃ by dsimp only [U₃]; simp)
    (show (2 + Complex.I) ∈ U₁ from ⟨by simp; linarith, by simp⟩) hU₁).union
    (2 - Complex.I) (Or.inl (show (2 - Complex.I) ∈ U₃ by dsimp only [U₃]; simp))
    (show (2 - Complex.I) ∈ U₂ from ⟨by simp; linarith, by simp⟩) hU₂).union
    (((σ₀ + 1) / 2 : ℝ) + Complex.I)
    (Or.inl (Or.inr
      (show (((σ₀ + 1) / 2 : ℝ) + Complex.I) ∈ U₁ from ⟨by simp; linarith, by simp⟩)))
    (show (((σ₀ + 1) / 2 : ℝ) + Complex.I) ∈ U₄ from ⟨by simp; linarith, by simp; linarith⟩)
    hU₄)
  convert h1234 using 1
  ext s; simp only [U₁, U₂, U₃, U₄, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Set.mem_union, Set.mem_inter_iff]
  refine ⟨fun ⟨h1, hne1⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy s.im 0 with hi | hi | hi
    · exact Or.inl (Or.inr ⟨h1, hi⟩)
    · rcases lt_trichotomy s.re 1 with hr | hr | hr
      · exact Or.inr ⟨h1, hr⟩
      · exact absurd (Complex.ext hr hi) hne1
      · exact Or.inl (Or.inl (Or.inl hr))
    · exact Or.inl (Or.inl (Or.inr ⟨h1, hi⟩))
  · rcases h with ((h3 | ⟨h1, hi⟩) | ⟨h1, hi⟩) | ⟨h1, h1'⟩ <;>
      refine ⟨by linarith, fun hs1 ↦ ?_⟩ <;> subst hs1 <;> simp at *

/-- Mellin transform identity for `-ζ'(s)/ζ(s) - s / (s - 1)` on `1 < s.re`. -/
theorem neg_logDeriv_riemannZeta_sub_eq_mellin {s : ℂ} (hs : 1 < s.re) :
    -(deriv riemannZeta s / riemannZeta s) - s / (s - 1) =
      s * ∫ x in Set.Ioi (1 : ℝ), ((Chebyshev.psi x - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; linarith
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hL : LSeries (fun n ↦ (vonMangoldt n : ℂ)) s = -(deriv riemannZeta s / riemannZeta s) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]; ring
  have hIcc : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, vonMangoldt k = ∑ k ∈ Finset.Icc 0 m, vonMangoldt k :=
    fun m ↦ by
      rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc, Nat.Ico_zero_eq_range,
        Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one, Finset.sum_range_succ']
      simp [add_comm]
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, vonMangoldt k) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := .of_bound (Real.log 4 + 4) (Eventually.of_forall fun n ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg),
      Real.norm_of_nonneg (by positivity), Real.rpow_one, hIcc]
    simpa [Chebyshev.psi_eq_sum_Icc] using Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n))
  have hL_eq : LSeries (fun n ↦ (vonMangoldt n : ℂ)) s =
      s * ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1) := by
    rw [LSeries_eq_mul_integral_of_nonneg (fun n ↦ vonMangoldt n)
      zero_le_one hs hO (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [← Complex.ofReal_sum, hIcc, ← Chebyshev.psi_eq_sum_Icc, neg_add', sub_eq_add_neg]
  have hrew : Set.EqOn (fun x : ℝ ↦ (x : ℂ) * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) := fun x hx ↦ by
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp hx])
    calc (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-s - 1) := by
          rw [Complex.cpow_one]
      _ = (x : ℂ) ^ (-s) := by rw [← Complex.cpow_add _ _ hx0]; congr 1; ring
  have hcpow_int : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).mono'
      ((continuousOn_of_forall_continuousAt fun x hx ↦ Complex.continuousAt_ofReal_cpow_const x (-s)
        (Or.inr (by linarith [Set.mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [Set.mem_Ioi.mp hx]), neg_re])
  have hint_x : (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) * (x : ℂ) ^ (-s - 1)) = (s - 1)⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hrew]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun x : ℝ ↦ (x : ℂ) ^ (1 - s) / (1 - s)) (f' := fun x : ℝ ↦ (x : ℂ) ^ (-s)) (a := 1)
      ((Complex.continuousAt_ofReal_cpow_const 1 (1 - s) (Or.inr one_ne_zero)).div_const
        _).continuousWithinAt
      (fun x hx ↦ by
        have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (1 - s) / (1 - s))
            ((1 - s) * (x : ℂ) ^ ((1 - s) - 1) * 1 / (1 - s)) (x : ℂ) :=
          ((hasDerivAt_id' (x : ℂ)).cpow_const
            (Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hx]))).div_const (1 - s)
        exact (h1.comp x (Complex.ofRealCLM.hasDerivAt (x := x))).congr_deriv (by
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
            show (1 - s) - 1 = -s by ring, mul_div_cancel_left₀ _ h1s]))
      hcpow_int (tendsto_zero_iff_norm_tendsto_zero.mpr <|
        (tendsto_congr' (by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)])).mpr <| by
          simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).div_const ‖1 - s‖)
    rw [hftc, show ((1 : ℝ) : ℂ) ^ (1 - s) = 1 by simp, zero_sub]
    field_simp [h1s, sub_ne_zero.mpr hs1]; ring
  have hint_psi : IntegrableOn (fun x : ℝ ↦ (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).const_mul
      (Real.log 4 + 4)).mono' ((Complex.continuous_ofReal.measurable.comp
      Chebyshev.psi_mono.measurable).mul
      (Complex.continuous_ofReal.measurable.pow_const (-s - 1))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg x),
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp only [sub_re, neg_re, one_re]
    exact (mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (by linarith))
      (by positivity)).trans_eq (by
      rw [mul_assoc]; conv_lhs => rhs; left; rw [← Real.rpow_one x]
      rw [← Real.rpow_add (by linarith)]; congr 2; ring)
  have hsub : (∫ x in Set.Ioi (1 : ℝ), ((Chebyshev.psi x - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      (∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1)) -
        (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) * (x : ℂ) ^ (-s - 1)) := by
    simp_rw [fun x : ℝ ↦ (show ((Chebyshev.psi x - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1) - (x : ℂ) * (x : ℂ) ^ (-s - 1) by
        rw [Complex.ofReal_sub, sub_mul])]
    exact integral_sub hint_psi (hcpow_int.congr_fun hrew.symm measurableSet_Ioi)
  rw [← hL, hL_eq, hsub, hint_x, mul_sub, div_eq_mul_inv]

/-- Quasi-Riemann Hypothesis: if `k ≥ 2` and `0 < δ < 1` satisfy
`S_k(X) = X^k / k! + O_k(X^{k - δ})` for all `X ≥ 1`, then every zero `ρ` of `ζ(s)` with
`0 < Re(ρ)` satisfies `Re(ρ) ≤ 1 - δ / (2(k + 1))`. -/
theorem quasi_riemann_hypothesis {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hS : ∃ C > 0, ∀ X ≥ 1,
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ ((k : ℝ) - δ)) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re →
      ρ.re ≤ 1 - δ / (2 * ((k : ℝ) + 1)) := by
  obtain ⟨C₃, hC₃, hpsi_bd⟩ := exists_abs_psi_sub_le_of_goldbach_error hk hδ0 hδ1 hS
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set σ₀ : ℝ := 1 - δ / (2 * ((k : ℝ) + 1))
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hσ₀_lt1 : σ₀ < 1 := by dsimp only [σ₀]; exact sub_lt_self 1 (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hψ_meas : Measurable (fun x : ℝ ↦ ((Chebyshev.psi x - x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)
  have hlog_norm : ∀ x : ℝ, 1 ≤ x → ‖-Complex.log (x : ℂ)‖ = Real.log x := fun x hx ↦ by
    rw [norm_neg, ← Complex.ofReal_log (by linarith), Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hx)]
  let G : ℂ → ℂ := fun s ↦
    s * ∫ x in Set.Ioi (1 : ℝ), ((Chebyshev.psi x - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | σ₀ < s.re} := by
    intro s₀ (hs₀ : σ₀ < s₀.re)
    set r : ℝ := (s₀.re - σ₀) / 2; have hr_pos : 0 < r := by dsimp only [r]; linarith
    set σ₁ : ℝ := σ₀ + r; have hσ₁_gt : σ₀ < σ₁ := by dsimp only [σ₁]; linarith
    set ε : ℝ := (σ₁ - σ₀) / 4; have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    let F : ℂ → ℝ → ℂ := fun s x ↦ ((Chebyshev.psi x - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
    let F' : ℂ → ℝ → ℂ := fun s x ↦
      ((Chebyshev.psi x - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) * (-Complex.log (x : ℂ)))
    let bound : ℝ → ℝ := fun x ↦
      if x < 2 then 2 else C₃ * ε ^ (-(3 / 2 : ℝ)) * x ^ (-1 - 5 * (σ₁ - σ₀) / 8)
    have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) := by
      have hdom : IntegrableOn (fun x : ℝ ↦ (Set.Ioo (1 : ℝ) 2).indicator (fun _ ↦ (2 : ℝ)) x +
          C₃ * ε ^ (-(3 / 2 : ℝ)) * x ^ (-1 - 5 * (σ₁ - σ₀) / 8)) (Set.Ioi (1 : ℝ)) :=
        ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
          measurableSet_Ioo).integrableOn.add
          ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _)
      refine hdom.mono' (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := by linarith [Set.mem_Ioi.mp hx]
      dsimp only [bound]; split_ifs with hx2
      · rw [Set.indicator_of_mem (s := Set.Ioo (1 : ℝ) 2) (f := fun _ ↦ (2 : ℝ))
            ⟨Set.mem_Ioi.mp hx, hx2⟩, Real.norm_of_nonneg (by positivity)]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.rpow_nonneg hx0 _))
      · rw [Set.indicator_of_notMem (s := Set.Ioo (1 : ℝ) 2) (f := fun _ ↦ (2 : ℝ))
            fun h ↦ hx2 (Set.mem_Ioo.mp h).2, zero_add,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0 _))]
    have hball_re : ∀ s ∈ Metric.ball s₀ r, σ₁ ≤ s.re := fun s hs ↦ by
      have h1 : |s₀.re - s.re| ≤ ‖s₀ - s‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s₀ - s)
      have h2 : ‖s₀ - s‖ < r := by simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hs
      have := (abs_le.mp (h1.trans h2.le)).2; dsimp only [σ₁, r] at *; linarith
    have hx_lt2 : ∀ (x : ℝ) (s : ℂ), 1 < x → x < 2 → σ₁ ≤ s.re →
        |Chebyshev.psi x - x| ≤ 2 ∧ x ^ (-s.re - 1) ≤ 1 := fun x s hx1 hx2 hs_re ↦
      ⟨by rw [Chebyshev.psi_eq_zero_of_lt_two hx2, zero_sub, abs_neg, abs_of_pos (by linarith)]
          linarith,
       Real.rpow_le_one_of_one_le_of_nonpos (hx := by linarith)
         (hz := by linarith [hs_re, hσ₁_gt, hσ₀_pos])⟩
    have hF_deriv : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)),
        ∀ s ∈ Metric.ball s₀ r, HasDerivAt (fun z ↦ F z x) (F' s x) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hcp := HasDerivAt.const_cpow ((hasDerivAt_id s).neg.sub_const 1) (c := (x : ℂ))
        (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp hx])))
      simp only [Pi.neg_apply, id_eq] at hcp
      convert hcp.const_mul ((Chebyshev.psi x - x : ℝ) : ℂ) using 1; ring
    have hF'_le : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)),
        ∀ s ∈ Metric.ball s₀ r, ‖F' s x‖ ≤ bound x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hx1 : 1 < x := Set.mem_Ioi.mp hx; have hx0 : 0 < x := by linarith
      have hs_re : σ₁ ≤ s.re := hball_re s hs
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, hlog_norm x hx1.le]
      simp only [sub_re, neg_re, one_re]; split_ifs with hx2
      · obtain ⟨hd, hp⟩ := hx_lt2 x s hx1 hx2 hs_re
        exact (mul_le_mul hd (mul_le_mul hp ((Real.log_le_log hx0 hx2.le).trans hlog2_le1)
          (Real.log_nonneg hx1.le) zero_le_one)
          (mul_nonneg (by positivity) (Real.log_nonneg hx1.le)) zero_le_two).trans_eq (by ring)
      · push Not at hx2
        exact (mul_le_mul (hpsi_bd x hx2) (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
          (Real.log_nonneg hx1.le))
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.log_nonneg hx1.le))
          (mul_nonneg (mul_nonneg hC₃.le (Real.rpow_nonneg hx0.le _))
            (Real.rpow_nonneg (Real.log_nonneg hx1.le) _))).trans
          ((by ring : (C₃ * x ^ σ₀ * (Real.log x) ^ (1 / 2 : ℝ)) * (x ^ (-σ₁ - 1) * Real.log x) =
            C₃ * (x ^ σ₀ * x ^ (-σ₁ - 1)) * ((Real.log x) ^ (1 / 2 : ℝ) * Real.log x)).le.trans
            ((mul_le_mul_of_nonneg_left (log_rpow_three_halves_le hx2 hε_pos)
              (mul_nonneg hC₃.le (mul_nonneg (Real.rpow_nonneg hx0.le _)
                (Real.rpow_nonneg hx0.le _)))).trans_eq (by
              rw [show C₃ * (x ^ σ₀ * x ^ (-σ₁ - 1)) * (ε ^ (-(3 / 2 : ℝ)) * x ^ (3 * ε / 2)) =
                C₃ * ε ^ (-(3 / 2 : ℝ)) * (x ^ σ₀ * x ^ (-σ₁ - 1) * x ^ (3 * ε / 2)) by ring,
                ← Real.rpow_add hx0, ← Real.rpow_add hx0]
              congr 2; dsimp only [ε]; ring)))
    have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      fun s ↦ (hψ_meas.mul
        (Complex.continuous_ofReal.measurable.pow_const (-s - 1))).aestronglyMeasurable
    have hF_int : ∀ s ∈ Metric.ball s₀ r, IntegrableOn (F s) (Set.Ioi (1 : ℝ)) := by
      intro s hs; refine (hbound_int.const_mul (Real.log 2)⁻¹).mono' (hF_meas s) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hF'_le] with x hx hder
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      by_cases hx2 : x < 2
      · obtain ⟨hd, hp⟩ := hx_lt2 x s hx1 hx2 (hball_re s hs)
        have h1_le : 1 ≤ (Real.log 2)⁻¹ := (one_le_inv₀ hlog2_pos).mpr hlog2_le1
        dsimp only [F, bound]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx2 h, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        simp only [sub_re, neg_re, one_re]
        exact (mul_le_mul hd hp (by positivity) zero_le_two).trans (by linarith)
      · push Not at hx2
        have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log x := by
          rw [inv_mul_eq_div, one_le_div hlog2_pos]; exact Real.log_le_log (by norm_num) hx2
        have hrel : ‖F s x‖ ≤ (Real.log 2)⁻¹ * ‖F' s x‖ :=
          (by simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (F s x)) :
            ‖F s x‖ ≤ ((Real.log 2)⁻¹ * Real.log x) * ‖F s x‖).trans_eq (by
            dsimp only [F, F']; rw [norm_mul, norm_mul, norm_mul, hlog_norm x (by linarith)]; ring)
        exact hrel.trans (mul_le_mul_of_nonneg_left (hder s hs) (by positivity))
    have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (hψ_meas.mul ((Complex.continuous_ofReal.measurable.pow_const (-s₀ - 1)).mul
        (Complex.measurable_log.comp
          Complex.continuous_ofReal.measurable).neg)).aestronglyMeasurable
    exact ((hasDerivAt_id s₀).mul (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s₀ hr_pos) (Eventually.of_forall hF_meas)
      (hF_int s₀ (Metric.mem_ball_self hr_pos)) hF'_meas hF'_le hbound_int hF_deriv).2
      ).differentiableAt.differentiableWithinAt
  intro ρ hρ0 _; by_contra hρ_gt; push Not at hρ_gt
  have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_one_ne_zero (h ▸ hρ0)
  let U : Set ℂ := {s : ℂ | σ₀ < s.re} \ {1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hU_conn : IsPreconnected U := halfPlane_sdiff_one_isPreconnected hσ₀_lt1
  have hζ_diff : DifferentiableOn ℂ riemannZeta U :=
    fun s hs ↦ (differentiableAt_riemannZeta hs.2).differentiableWithinAt
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U := hζ_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := fun s hs ↦
    (hG_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) s hs.1
  have hrat_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ s / (s - 1)) U :=
    fun s hs ↦ analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs.2)
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hev_nhds2 : (fun s ↦ -deriv riemannZeta s) =ᶠ[𝓝 (2 : ℂ)]
      fun s ↦ riemannZeta s * (G s + s / (s - 1)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with s hs1
    dsimp only [G]; rw [← neg_logDeriv_riemannZeta_sub_eq_mellin hs1]
    calc -deriv riemannZeta s = riemannZeta s * (-(deriv riemannZeta s / riemannZeta s)) := by
          rw [mul_neg, mul_div_cancel₀ _ (riemannZeta_ne_zero_of_one_lt_re hs1)]
      _ = riemannZeta s *
          (-(deriv riemannZeta s / riemannZeta s) - s / (s - 1) + s / (s - 1)) := by ring
  have hρU : ρ ∈ U := ⟨hρ_gt, hρ1⟩
  have heqU := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun s hs ↦ ((hζ_diff.deriv hU_open).analyticOnNhd hU_open s hs).neg)
    (fun s hs ↦ (hζ_an s hs).mul ((hG_an s hs).add (hrat_an s hs))) hU_conn h2U hev_nhds2
  have hev_eq : (fun s ↦ -deriv riemannZeta s) =ᶠ[𝓝 ρ]
      fun s ↦ riemannZeta s * (G s + s / (s - 1)) :=
    eventuallyEq_of_mem (hU_open.mem_nhds hρU) fun s hs ↦ heqU hs
  have hf_an : AnalyticAt ℂ riemannZeta ρ := hζ_an ρ hρU
  have hord_ne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := fun htop ↦
    riemannZeta_ne_zero_of_one_lt_re (by simp : (1 : ℝ) < (2 : ℂ).re)
      (hζ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hρU
        (analyticOrderAt_eq_top.mp htop) h2U)
  obtain ⟨g, hg_an, hg0, hfac⟩ := hf_an.analyticOrderAt_ne_top.mp hord_ne_top
  set n : ℕ := analyticOrderNatAt riemannZeta ρ
  have hn_ne : n ≠ 0 := fun hn0 ↦ (hf_an.analyticOrderAt_eq_zero.mp
    (by rw [← ENat.natCast_toNat hord_ne_top]; exact mod_cast hn0)) hρ0
  have hderiv_fac : deriv riemannZeta =ᶠ[𝓝 ρ]
      fun z ↦ (n : ℂ) * (z - ρ) ^ (n - 1) * g z + (z - ρ) ^ n * deriv g z := by
    obtain ⟨δ_r, hδr_pos, hδr_eq⟩ := Metric.eventually_nhds_iff.mp hfac
    refine eventuallyEq_of_mem (Filter.inter_mem (Metric.ball_mem_nhds ρ hδr_pos)
      hg_an.eventually_analyticAt) fun z ⟨hzV, hgz⟩ ↦ ?_
    have hev_z : riemannZeta =ᶠ[𝓝 z] fun w ↦ (w - ρ) ^ n • g w :=
      eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzV) fun w hw ↦
        hδr_eq (Metric.mem_ball.mp hw)
    have hfn : (fun w ↦ (w - ρ) ^ n • g w) = ((fun x : ℂ ↦ x - ρ) ^ n * g) := by
      ext w; simp [smul_eq_mul]
    rw [hev_z.deriv_eq, hfn,
      (((hasDerivAt_id' z).sub_const ρ).pow n |>.mul hgz.differentiableAt.hasDerivAt).deriv]
    simp only [Pi.pow_apply]; ring
  have hlimit_eq : (fun z : ℂ ↦ -((n : ℂ) * g z + (z - ρ) * deriv g z)) =ᶠ[𝓝[≠] ρ]
      fun z : ℂ ↦ (z - ρ) * g z * (G z + z / (z - 1)) := by
    filter_upwards [self_mem_nhdsWithin, hev_eq.filter_mono nhdsWithin_le_nhds,
      hfac.filter_mono nhdsWithin_le_nhds, hderiv_fac.filter_mono nhdsWithin_le_nhds]
      with z hz_ne hev hfz hdz
    simp only [smul_eq_mul] at hfz
    have hn_split : (z - ρ) ^ n = (z - ρ) ^ (n - 1) * (z - ρ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    refine mul_left_cancel₀ (a := (z - ρ) ^ (n - 1)) (pow_ne_zero _ (sub_ne_zero.mpr hz_ne)) ?_
    calc (z - ρ) ^ (n - 1) * (-((n : ℂ) * g z + (z - ρ) * deriv g z))
        = -((n : ℂ) * (z - ρ) ^ (n - 1) * g z + ((z - ρ) ^ (n - 1) * (z - ρ)) * deriv g z) := by
          ring
      _ = -deriv riemannZeta z := by rw [← hn_split, ← hdz]
      _ = riemannZeta z * (G z + z / (z - 1)) := hev
      _ = ((z - ρ) ^ (n - 1) * (z - ρ)) * g z * (G z + z / (z - 1)) := by rw [hfz, hn_split]
      _ = (z - ρ) ^ (n - 1) * ((z - ρ) * g z * (G z + z / (z - 1))) := by ring
  have hcont_l : ContinuousAt (fun z : ℂ ↦ -((n : ℂ) * g z + (z - ρ) * deriv g z)) ρ := by
    have := hg_an.deriv.continuousAt; have := hg_an.continuousAt; fun_prop
  have hcont_r : ContinuousAt (fun z : ℂ ↦ (z - ρ) * g z * (G z + z / (z - 1))) ρ :=
    ((continuousAt_id.sub continuousAt_const).mul hg_an.continuousAt).mul
      ((hG_an ρ hρU).add (hrat_an ρ hρU)).continuousAt
  have hat_ρ := tendsto_nhds_unique_of_eventuallyEq
    hcont_l.continuousWithinAt hcont_r.continuousWithinAt hlimit_eq
  simp only [sub_self, zero_mul, add_zero, neg_eq_zero, mul_eq_zero, Nat.cast_eq_zero] at hat_ρ
  exact hat_ρ.elim hn_ne hg0

end Papers.arxiv_2409_13368

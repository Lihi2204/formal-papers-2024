module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2405_11084.DirichletCoeffs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2405_11084.ConditionalZetaBounds
import Papers.arxiv_2405_11084.ShiftedConvolutionSum
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Dyadic Shifted Convolution Sum Bounds under RH

This module formalizes the conditional dyadic shifted-convolution estimate for the Dirichlet
coefficients $D_y(n)$ from W. D. Banks, *Shifting the ordinates of zeros of the Riemann zeta
function* (`arXiv:2405.11084v2`, Section 2, Lemma 2.3), together with unconditional
counterexamples refuting the unamended `O(|y|⁻¹ + ... + 1)` formulations of `\eqref{eq:GGLps}`
and Lemma 2.3.

## Main declarations

* `Papers.arxiv_2405_11084.dyadic_shifted_convolution_sum_bound`: conditional bound on
  `∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊, shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * Complex.I)`
  under `RiemannHypothesis`, including the amended `(Real.log (|y| + 2)) ^ 2` term.
* `Papers.arxiv_2405_11084.exists_twisted_vonMangoldt_div_sum_unamended_counterexample`:
  refutation of the unamended `\eqref{eq:GGLps}` inequality without `(Real.log (|y| + 2)) ^ 2`.
* `Papers.arxiv_2405_11084.dyadic_shifted_convolution_sum_unamended_counterexample`:
  refutation of the unamended Lemma 2.3 inequality without `(Real.log (|y| + 2)) ^ 2`.

## Source correspondence

* `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Section 2):
  - `\label{lem:summation bound}` (amended): `dyadic_shifted_convolution_sum_bound`.
  - `\eqref{eq:GGLps}` (literal):
    `exists_twisted_vonMangoldt_div_sum_unamended_counterexample`.
  - `\label{lem:summation bound}` (literal):
    `dyadic_shifted_convolution_sum_unamended_counterexample`.

## Formalization Notes

* `\label{lem:summation bound}` (`arXiv:2405.11084v2`, Section 2): The source proof invokes the
  unamended bound `\eqref{eq:GGLps}`, which omits `(Real.log (|y| + 2)) ^ 2` and consequently
  states Lemma 2.3 without `(Real.log (|y| + 2)) ^ 2` in the coefficient of `t - t'`. Taking
  `κ = Real.exp 1` and summing over dyadic intervals `(N/2, N]`, Abel summation for
  `∑ n, D_{-t}(n) n^{-1 - η - i t} = (ζ'/ζ)(1 + η + i t) ζ(1 + η)` would otherwise force
  `‖(ζ'/ζ)(1 + η + i t)‖` to remain uniformly bounded as `η → 0⁺` and `t → ∞`, contradicting
  simultaneous Dirichlet approximation of `log p / (2π)`. `dyadic_shifted_convolution_sum_bound`
  includes `(Real.log (|y| + 2)) ^ 2`, while both `*_unamended_counterexample` theorems refute
  the literal unamended statements.
-/

public section

open Complex Real Filter Set Finset Topology
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

namespace Papers.arxiv_2405_11084

/-! ### Section 1: Conditional dyadic shifted convolution sum bound -/

private lemma sum_Icc_rpow_neg_half_le (K : ℕ) :
    ∑ b ∈ Finset.Icc 1 K, (b : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * Real.sqrt K := by
  have hstep : ∀ b ∈ Finset.Icc 1 K,
      (b : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * (Real.sqrt b - Real.sqrt ((b - 1 : ℕ) : ℝ)) := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have hsqrt_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
    have hdiff_sq : (Real.sqrt b - Real.sqrt ((b - 1 : ℕ) : ℝ)) *
        (Real.sqrt b + Real.sqrt ((b - 1 : ℕ) : ℝ)) = 1 := by
      have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb1, Nat.cast_one]
      nlinarith [Real.mul_self_sqrt hb_pos.le,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) from Nat.cast_nonneg _)]
    have hsum_pos : 0 < Real.sqrt b + Real.sqrt ((b - 1 : ℕ) : ℝ) := by positivity
    have hsum_le : Real.sqrt b + Real.sqrt ((b - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt b := by
      linarith [Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega : b - 1 ≤ b))]
    have hrpow : (b : ℝ) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt b := by
      rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hb_pos.le, inv_eq_one_div]
    calc (b : ℝ) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt b := hrpow
      _ ≤ 2 / (Real.sqrt b + Real.sqrt ((b - 1 : ℕ) : ℝ)) := by
          rw [div_le_div_iff₀ hsqrt_pos hsum_pos]; linarith
      _ = 2 * (Real.sqrt b - Real.sqrt ((b - 1 : ℕ) : ℝ)) := by
          rw [div_eq_iff hsum_pos.ne', mul_assoc, hdiff_sq, mul_one]
  have htel : ∀ M : ℕ, ∑ b ∈ Finset.Icc 1 M, 2 * (Real.sqrt b - Real.sqrt ((b - 1 : ℕ) : ℝ)) =
      2 * Real.sqrt M := by
    intro M; induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.add_sub_cancel]; ring
  exact (Finset.sum_le_sum hstep).trans_eq (htel K)

private lemma dyadic_part_A_bound {C_ggl : ℝ} (_hC_ggl : 0 < C_ggl)
    (hggl : ∀ (y u : ℝ), y ≠ 0 → 2 ≤ u →
      ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I) / (n : ℂ)‖ ≤
        C_ggl * (|y|⁻¹ + u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2 +
          (Real.log (|y| + 2)) ^ 2))
    {y t' t κ : ℝ} (hy : y ≠ 0) (ht' : 10 ≤ t') (ht't : t' < t)
    (hκ_lo : Real.exp 1 ≤ κ) (hκ_hi : κ ≤ t / Real.exp 1) :
    let P_A := ((Finset.Icc 1 ⌊t⌋₊ ×ˢ Finset.Icc 1 ⌊t⌋₊).filter
      (fun p ↦ ⌊t'⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ ⌊t⌋₊)).filter (fun p ↦ p.1 ≤ ⌊t / κ⌋₊)
    ‖∑ p ∈ P_A, (Λ p.1 : ℂ) * (p.1 : ℂ) ^ ((y : ℂ) * I)‖ ≤
      C_ggl * ((t - t') * (|y|⁻¹ +
        (κ / t) ^ (1 / 2 : ℝ) * (Real.log (t / κ + |y|)) ^ 2 +
        (Real.log (|y| + 2)) ^ 2)) + (Real.log 4 + 4) * (t / κ) := by
  dsimp only
  have hκ_pos : 0 < κ := lt_of_lt_of_le (Real.exp_pos 1) hκ_lo
  have ht_pos : 0 < t := by linarith
  have hexp_gt2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have htκ_ge2 : 2 ≤ t / κ := by
    have h1 : Real.exp 1 ≤ t / κ := (le_div_iff₀ hκ_pos).mpr <| by
      calc Real.exp 1 * κ = κ * Real.exp 1 := mul_comm _ _
        _ ≤ (t / Real.exp 1) * Real.exp 1 := by gcongr
        _ = t := div_mul_cancel₀ t (Real.exp_pos 1).ne'
    linarith
  have htκ_pos : 0 < t / κ := by linarith
  let U : ℕ := ⌊t / κ⌋₊
  have hU_le_t : U ≤ ⌊t⌋₊ := Nat.floor_mono (div_le_self ht_pos.le (by linarith))
  let f : ℕ → ℂ := fun a ↦ (Λ a : ℂ) * (a : ℂ) ^ ((y : ℂ) * I)
  let P_A := ((Finset.Icc 1 ⌊t⌋₊ ×ˢ Finset.Icc 1 ⌊t⌋₊).filter
    (fun p ↦ ⌊t'⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ ⌊t⌋₊)).filter (fun p ↦ p.1 ≤ U)
  let S_A : Finset (Σ a : ℕ, ℕ) :=
    (Finset.Icc 1 U).sigma (fun a ↦ Finset.Ioc ⌊t' / (a : ℝ)⌋₊ ⌊t / (a : ℝ)⌋₊)
  have hbij : ∑ p ∈ P_A, f p.1 = ∑ q ∈ S_A, f q.1 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [P_A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      obtain ⟨⟨⟨ha, _⟩, hlt, hle⟩, haU⟩ := hp
      have ha_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr ha.1
      have hlt_r : t' < (p.1 : ℝ) * (p.2 : ℝ) := by
        exact_mod_cast (Nat.floor_lt (by linarith)).mp hlt
      have hle_r : (p.1 : ℝ) * (p.2 : ℝ) ≤ t := by
        exact_mod_cast (Nat.le_floor_iff ht_pos.le).mp hle
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha.1, haU⟩, Finset.mem_Ioc.mpr
        ⟨(Nat.floor_lt (div_nonneg (by linarith) ha_pos.le)).mpr
            ((div_lt_iff₀' ha_pos).mpr hlt_r),
          (Nat.le_floor_iff (div_nonneg ht_pos.le ha_pos.le)).mpr
            ((le_div_iff₀' ha_pos).mpr hle_r)⟩⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Sigma.mk.injEq] at heq
      exact Prod.ext heq.1 (eq_of_heq heq.2)
    · intro q hq
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hq
      obtain ⟨⟨ha1, haU⟩, hb1, hb2⟩ := hq
      have ha_pos : (0 : ℝ) < q.1 := Nat.cast_pos.mpr ha1
      have hlt_r : t' < (q.1 : ℝ) * (q.2 : ℝ) :=
        (div_lt_iff₀' ha_pos).mp ((Nat.floor_lt (div_nonneg (by linarith) ha_pos.le)).mp hb1)
      have hle_r : (q.1 : ℝ) * (q.2 : ℝ) ≤ t :=
        (le_div_iff₀' ha_pos).mp ((Nat.le_floor_iff (div_nonneg ht_pos.le ha_pos.le)).mp hb2)
      have hle_nat : q.1 * q.2 ≤ ⌊t⌋₊ :=
        (Nat.le_floor_iff ht_pos.le).mpr (by exact_mod_cast hle_r)
      have hb_pos : 1 ≤ q.2 := by
        by_contra h0; push Not at h0
        have hq0 : q.2 = 0 := by omega
        simp [hq0] at hlt_r; linarith
      refine ⟨(q.1, q.2), ?_, rfl⟩
      simp only [P_A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨ha1, haU.trans hU_le_t⟩, hb_pos,
          le_trans (Nat.le_mul_of_pos_left q.2 ha1) hle_nat⟩,
        (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hlt_r), hle_nat⟩, haU⟩
  rw [hbij, Finset.sum_sigma]
  let err : ℕ → ℝ := fun a ↦
    (t / (a : ℝ) - (⌊t / (a : ℝ)⌋₊ : ℝ)) - (t' / (a : ℝ) - (⌊t' / (a : ℝ)⌋₊ : ℝ))
  have herr_abs : ∀ a ∈ Finset.Icc 1 U, |err a| ≤ 1 := fun a ha ↦ by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
    have h1a : 0 ≤ t / (a : ℝ) - (⌊t / (a : ℝ)⌋₊ : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le (div_nonneg ht_pos.le ha_pos.le))
    have h2a : 0 ≤ t' / (a : ℝ) - (⌊t' / (a : ℝ)⌋₊ : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le (div_nonneg (by linarith) ha_pos.le))
    dsimp only [err]; rw [abs_le]
    constructor <;>
      linarith [Nat.lt_floor_add_one (t / (a : ℝ)), Nat.lt_floor_add_one (t' / (a : ℝ))]
  have hfib : ∀ a ∈ Finset.Icc 1 U,
      (∑ _b ∈ Finset.Ioc ⌊t' / (a : ℝ)⌋₊ ⌊t / (a : ℝ)⌋₊, f a) =
        ((t - t' : ℝ) : ℂ) * (f a / (a : ℂ)) - (err a : ℂ) * f a := fun a ha ↦ by
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
    have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle_fl : ⌊t' / (a : ℝ)⌋₊ ≤ ⌊t / (a : ℝ)⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right ht't.le ha_pos.le)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have hcast : ((⌊t / (a : ℝ)⌋₊ - ⌊t' / (a : ℝ)⌋₊ : ℕ) : ℂ) =
        ((t - t' : ℝ) : ℂ) / (a : ℂ) - (err a : ℂ) := by
      have hr : ((⌊t / (a : ℝ)⌋₊ - ⌊t' / (a : ℝ)⌋₊ : ℕ) : ℝ) = (t - t') / (a : ℝ) - err a := by
        rw [Nat.cast_sub hle_fl]; dsimp only [err]; ring
      rw [← Complex.ofReal_natCast, hr]; push_cast; ring
    rw [hcast]; field_simp [ha_ne]
  rw [Finset.sum_congr rfl hfib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hmain_bd :
      ‖((t - t' : ℝ) : ℂ) * ∑ a ∈ Finset.Icc 1 U, f a / (a : ℂ)‖ ≤
        C_ggl * ((t - t') * (|y|⁻¹ +
          (κ / t) ^ (1 / 2 : ℝ) * (Real.log (t / κ + |y|)) ^ 2 +
          (Real.log (|y| + 2)) ^ 2)) := by
    have h1 := hggl y (t / κ) hy htκ_ge2
    rw [show (t / κ) ^ (-1 / 2 : ℝ) = (κ / t) ^ (1 / 2 : ℝ) by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg htκ_pos.le,
        ← Real.inv_rpow htκ_pos.le, inv_div]] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (by ring)
  have herr_bd :
      ‖∑ a ∈ Finset.Icc 1 U, (err a : ℂ) * f a‖ ≤ (Real.log 4 + 4) * (t / κ) := by
    calc ‖∑ a ∈ Finset.Icc 1 U, (err a : ℂ) * f a‖
        ≤ ∑ a ∈ Finset.Icc 1 U, ‖(err a : ℂ) * f a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 U, Λ a := Finset.sum_le_sum fun a ha ↦ by
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
          have hfnorm : ‖f a‖ = Λ a := by
            dsimp only [f]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos ha_pos]
            simp
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hfnorm]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (herr_abs a ha)
      _ = Chebyshev.psi (t / κ) := by rw [Chebyshev.psi]; rfl
      _ ≤ (Real.log 4 + 4) * (t / κ) := Chebyshev.psi_le_const_mul_self htκ_pos.le
  exact (norm_sub_le _ _).trans (add_le_add hmain_bd herr_bd)

private lemma dyadic_part_B_bound {C_vk : ℝ} (hC_vk : 0 < C_vk)
    (hvk : ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n - x| ≤ C_vk * Real.sqrt x * (Real.log x) ^ 2)
    {y t' t κ : ℝ} (ht' : 10 ≤ t') (ht't : t' < t)
    (hκ_lo : Real.exp 1 ≤ κ) (hκ_hi : κ ≤ t / Real.exp 1) :
    let P_B := ((Finset.Icc 1 ⌊t⌋₊ ×ˢ Finset.Icc 1 ⌊t⌋₊).filter
      (fun p ↦ ⌊t'⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ ⌊t⌋₊)).filter (fun p ↦ ¬ p.1 ≤ ⌊t / κ⌋₊)
    ‖∑ p ∈ P_B, (Λ p.1 : ℂ) * (p.1 : ℂ) ^ ((y : ℂ) * I)‖ ≤
      2 * (t - t') * Real.log κ +
        2 * (2 * C_vk + 2) * (t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2 := by
  dsimp only
  have hκ_pos : 0 < κ := lt_of_lt_of_le (Real.exp_pos 1) hκ_lo
  have ht_pos : 0 < t := by linarith
  have hexp_gt2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlogt_gt2 : 2 < Real.log t := two_lt_log_of_ten_le (by linarith)
  let U : ℕ := ⌊t / κ⌋₊
  let K : ℕ := ⌊κ⌋₊
  have hK_ge1 : 1 ≤ K := Nat.le_floor (by push_cast; linarith)
  let P_B := ((Finset.Icc 1 ⌊t⌋₊ ×ˢ Finset.Icc 1 ⌊t⌋₊).filter
    (fun p ↦ ⌊t'⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ ⌊t⌋₊)).filter (fun p ↦ ¬ p.1 ≤ U)
  let Q_B : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 K).sigma (fun b ↦ Finset.Ioc ⌊t' / (b : ℝ)⌋₊ ⌊t / (b : ℝ)⌋₊)).map
      ⟨fun q ↦ (q.2, q.1), fun ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; rw [h.1, h.2]⟩
  have hsub : P_B ⊆ Q_B := by
    intro p hp
    simp only [P_B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_le] at hp
    obtain ⟨⟨⟨⟨_, _⟩, ⟨hb1, _⟩⟩, hlt, hle⟩, haU⟩ := hp
    have hU_lt : t / κ < (p.1 : ℝ) := (Nat.floor_lt (div_nonneg ht_pos.le hκ_pos.le)).mp haU
    have hle_r : (p.1 : ℝ) * (p.2 : ℝ) ≤ t := by
      exact_mod_cast (Nat.le_floor_iff ht_pos.le).mp hle
    have hlt_r : t' < (p.1 : ℝ) * (p.2 : ℝ) := by
      exact_mod_cast (Nat.floor_lt (by linarith)).mp hlt
    have hb_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hb1
    have hb_lt_κ : (p.2 : ℝ) < κ := by
      have hmul : (t / κ) * (p.2 : ℝ) < t :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hU_lt hb_pos) hle_r
      exact (div_lt_one hκ_pos).mp ((div_lt_one hκ_pos).mpr <| by
        nlinarith [div_mul_cancel₀ t hκ_pos.ne'])
    rw [Finset.mem_map]
    refine ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, Nat.le_floor hb_lt_κ.le⟩,
      Finset.mem_Ioc.mpr
        ⟨(Nat.floor_lt (div_nonneg (by linarith) hb_pos.le)).mpr ((div_lt_iff₀ hb_pos).mpr hlt_r),
          (Nat.le_floor_iff (div_nonneg ht_pos.le hb_pos.le)).mpr
            ((le_div_iff₀ hb_pos).mpr hle_r)⟩⟩,
      rfl⟩
  have hnorm_sum :
      ‖∑ p ∈ P_B, (Λ p.1 : ℂ) * (p.1 : ℂ) ^ ((y : ℂ) * I)‖ ≤
        ∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc ⌊t' / (b : ℝ)⌋₊ ⌊t / (b : ℝ)⌋₊, Λ a := by
    calc ‖∑ p ∈ P_B, (Λ p.1 : ℂ) * (p.1 : ℂ) ^ ((y : ℂ) * I)‖
        ≤ ∑ p ∈ P_B, ‖(Λ p.1 : ℂ) * (p.1 : ℂ) ^ ((y : ℂ) * I)‖ := norm_sum_le _ _
      _ = ∑ p ∈ P_B, Λ p.1 := Finset.sum_congr rfl fun p hp ↦ by
          simp only [P_B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          have ha_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp.1.1.1.1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos ha_pos]
          simp
      _ ≤ ∑ p ∈ Q_B, Λ p.1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc ⌊t' / (b : ℝ)⌋₊ ⌊t / (b : ℝ)⌋₊, Λ a := by
          dsimp only [Q_B]; rw [Finset.sum_map, Finset.sum_sigma]; rfl
  have hfib : ∀ b ∈ Finset.Icc 1 K,
      ∑ a ∈ Finset.Ioc ⌊t' / (b : ℝ)⌋₊ ⌊t / (b : ℝ)⌋₊, Λ a ≤
        (t - t') * (1 / (b : ℝ)) +
          (2 * C_vk + 2) * (t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2) * (b : ℝ) ^ (-1 / 2 : ℝ) := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbK : b ≤ K := (Finset.mem_Icc.mp hb).2
    have hb_ge1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb1
    have hb_pos : (0 : ℝ) < b := by linarith
    have hb_le_κ : (b : ℝ) ≤ κ := le_trans (Nat.cast_le.mpr hbK) (Nat.floor_le hκ_pos.le)
    have htb_ge_e : Real.exp 1 ≤ t / (b : ℝ) := by
      calc Real.exp 1 ≤ t / κ := (le_div_iff₀ hκ_pos).mpr <| by
            calc Real.exp 1 * κ = κ * Real.exp 1 := mul_comm _ _
              _ ≤ (t / Real.exp 1) * Real.exp 1 := by gcongr
              _ = t := div_mul_cancel₀ t (Real.exp_pos 1).ne'
        _ ≤ t / (b : ℝ) := div_le_div_of_nonneg_left ht_pos.le hb_pos hb_le_κ
    have htb_ge2 : 2 ≤ t / (b : ℝ) := by linarith
    have htb_le_t : t / (b : ℝ) ≤ t := div_le_self ht_pos.le hb_ge1
    have hsqrt_tb : 1 ≤ Real.sqrt (t / (b : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hlog_tb_ge0 : 0 ≤ Real.log (t / (b : ℝ)) := Real.log_nonneg (by linarith)
    have hlog_tb_le : Real.log (t / (b : ℝ)) ≤ Real.log t :=
      Real.log_le_log (by linarith) htb_le_t
    have hvk_hi_base : ∑ a ∈ Finset.Icc 1 ⌊t / (b : ℝ)⌋₊, Λ a ≤
        t / (b : ℝ) + C_vk * Real.sqrt (t / (b : ℝ)) * (Real.log t) ^ 2 := by
      have h1 := (abs_le.mp (hvk (t / (b : ℝ)) htb_ge2)).2
      have h2 : C_vk * Real.sqrt (t / (b : ℝ)) * (Real.log (t / (b : ℝ))) ^ 2 ≤
          C_vk * Real.sqrt (t / (b : ℝ)) * (Real.log t) ^ 2 := by gcongr
      linarith
    have hsplit_Ioc : ∑ a ∈ Finset.Ioc ⌊t' / (b : ℝ)⌋₊ ⌊t / (b : ℝ)⌋₊, Λ a =
        (∑ a ∈ Finset.Icc 1 ⌊t / (b : ℝ)⌋₊, Λ a) -
          (∑ a ∈ Finset.Icc 1 ⌊t' / (b : ℝ)⌋₊, Λ a) := by
      have hdisj : Disjoint (Finset.Icc 1 ⌊t' / (b : ℝ)⌋₊)
          (Finset.Ioc ⌊t' / (b : ℝ)⌋₊ ⌊t / (b : ℝ)⌋₊) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
      have hunion : Finset.Icc 1 ⌊t' / (b : ℝ)⌋₊ ∪
          Finset.Ioc ⌊t' / (b : ℝ)⌋₊ ⌊t / (b : ℝ)⌋₊ = Finset.Icc 1 ⌊t / (b : ℝ)⌋₊ := by
        have hle_fl : ⌊t' / (b : ℝ)⌋₊ ≤ ⌊t / (b : ℝ)⌋₊ :=
          Nat.floor_mono (div_le_div_of_nonneg_right ht't.le hb_pos.le)
        ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [← hunion, Finset.sum_union hdisj]; ring
    have herr_bd : ∑ a ∈ Finset.Ioc ⌊t' / (b : ℝ)⌋₊ ⌊t / (b : ℝ)⌋₊, Λ a ≤
        (t - t') / (b : ℝ) + (2 * C_vk + 2) * Real.sqrt (t / (b : ℝ)) * (Real.log t) ^ 2 := by
      rw [hsplit_Ioc]
      have hsub_eq : (t - t') / (b : ℝ) = t / (b : ℝ) - t' / (b : ℝ) := by ring
      by_cases ht'b : 2 ≤ t' / (b : ℝ)
      · have hlo_base : t' / (b : ℝ) - C_vk * Real.sqrt (t / (b : ℝ)) * (Real.log t) ^ 2 ≤
            ∑ a ∈ Finset.Icc 1 ⌊t' / (b : ℝ)⌋₊, Λ a := by
          have h1 := (abs_le.mp (hvk (t' / (b : ℝ)) ht'b)).1
          have h2 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht't.le hb_pos.le)
          have h3 := Real.log_le_log (by linarith) (le_trans (div_le_div_of_nonneg_right ht't.le
            hb_pos.le) htb_le_t)
          have hnn : 0 ≤ Real.log (t' / (b : ℝ)) := Real.log_nonneg (by linarith)
          have h4 : C_vk * Real.sqrt (t' / (b : ℝ)) * (Real.log (t' / (b : ℝ))) ^ 2 ≤
              C_vk * Real.sqrt (t / (b : ℝ)) * (Real.log t) ^ 2 := by gcongr
          linarith
        have hpos_err : 0 ≤ Real.sqrt (t / (b : ℝ)) * (Real.log t) ^ 2 := by positivity
        linarith
      · push Not at ht'b
        have hlo_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 ⌊t' / (b : ℝ)⌋₊, Λ a :=
          Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
        have h2_le : (2 : ℝ) ≤ 2 * Real.sqrt (t / (b : ℝ)) * (Real.log t) ^ 2 := by
          have hsq1 : (1 : ℝ) ≤ (Real.log t) ^ 2 := by nlinarith
          nlinarith
        have hpos_err : 0 ≤ C_vk * Real.sqrt (t / (b : ℝ)) * (Real.log t) ^ 2 := by positivity
        linarith
    have hsqrt_split : Real.sqrt (t / (b : ℝ)) = t ^ (1 / 2 : ℝ) * (b : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow ht_pos.le hb_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hb_pos.le, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    exact herr_bd.trans_eq (by rw [hsqrt_split]; ring)
  have hharm : ∑ b ∈ Finset.Icc 1 K, (1 / (b : ℝ)) ≤ 2 * Real.log κ := by
    have h1 := sum_recip_sub_le (s := Finset.Icc 1 K) (f := id) hK_ge1
      (fun _ _ _ _ h ↦ h) (fun _ h ↦ h)
    have hlogK := Real.log_le_log (Nat.cast_pos.mpr hK_ge1) (Nat.floor_le hκ_pos.le)
    have hlogκ1 : 1 ≤ Real.log κ := (Real.le_log_iff_exp_le hκ_pos).mpr hκ_lo
    dsimp only [id] at h1; linarith
  have hsqrt_sum : ∑ b ∈ Finset.Icc 1 K, (b : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * κ ^ (1 / 2 : ℝ) := by
    calc ∑ b ∈ Finset.Icc 1 K, (b : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * Real.sqrt K :=
          sum_Icc_rpow_neg_half_le K
      _ ≤ 2 * Real.sqrt κ := by gcongr; exact Nat.floor_le hκ_pos.le
      _ = 2 * κ ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
  calc ‖∑ p ∈ P_B, (Λ p.1 : ℂ) * (p.1 : ℂ) ^ ((y : ℂ) * I)‖
      ≤ ∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc ⌊t' / (b : ℝ)⌋₊ ⌊t / (b : ℝ)⌋₊, Λ a := hnorm_sum
    _ ≤ ∑ b ∈ Finset.Icc 1 K, ((t - t') * (1 / (b : ℝ)) +
          (2 * C_vk + 2) * (t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2) * (b : ℝ) ^ (-1 / 2 : ℝ)) :=
        Finset.sum_le_sum hfib
    _ = (t - t') * (∑ b ∈ Finset.Icc 1 K, (1 / (b : ℝ))) +
          (2 * C_vk + 2) * (t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2) *
            (∑ b ∈ Finset.Icc 1 K, (b : ℝ) ^ (-1 / 2 : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (t - t') * (2 * Real.log κ) +
          (2 * C_vk + 2) * (t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2) * (2 * κ ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = 2 * (t - t') * Real.log κ +
          2 * (2 * C_vk + 2) * (t ^ (1 / 2 : ℝ) * κ ^ (1 / 2 : ℝ)) * (Real.log t) ^ 2 := by ring
    _ = 2 * (t - t') * Real.log κ +
          2 * (2 * C_vk + 2) * (t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2 := by
        rw [← Real.mul_rpow ht_pos.le hκ_pos.le]

/-- Under `RiemannHypothesis`, the dyadic shifted-convolution sum satisfies
`‖∑_{t' < n ≤ t} D_y(n) n^{iy}‖ ≪ (t - t')(|y|⁻¹ + (κ/t)^{1/2} log^2(t/κ+|y|) +
log^2(|y|+2) + log κ) + t/κ + (tκ)^{1/2} log^2 t` uniformly for `y ≠ 0`, `10 ≤ t' < t`,
and `exp 1 ≤ κ ≤ t / exp 1` (`arXiv:2405.11084v2`, Lemma 2.3 amended). -/
theorem dyadic_shifted_convolution_sum_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ (y t' t κ : ℝ), y ≠ 0 → 10 ≤ t' → t' < t →
      Real.exp 1 ≤ κ → κ ≤ t / Real.exp 1 →
      ‖∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊,
          shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * Complex.I)‖ ≤
        C * ((t - t') * (|y|⁻¹ +
            (κ / t) ^ (1 / 2 : ℝ) * (Real.log (t / κ + |y|)) ^ 2 +
            (Real.log (|y| + 2)) ^ 2 + Real.log κ) +
          t / κ + (t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2) := by
  obtain ⟨C_ggl, hC_ggl, hggl⟩ := exists_twisted_vonMangoldt_div_sum_bound hRH
  obtain ⟨C_vk, hC_vk, hvk⟩ := vonKoch_psi_bound hRH
  let C_cheb : ℝ := Real.log 4 + 4
  have hC_cheb : 0 < C_cheb := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  let C_tot : ℝ := C_ggl + C_cheb + 2 + 2 * (2 * C_vk + 2)
  refine ⟨C_tot, by positivity, fun y t' t κ hy ht' ht't hκ_lo hκ_hi ↦ ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le (Real.exp_pos 1) hκ_lo
  have ht_pos : 0 < t := by linarith
  let f : ℕ → ℂ := fun a ↦ (Λ a : ℂ) * (a : ℂ) ^ ((y : ℂ) * I)
  have hphase : ∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊, shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * I) =
      -∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊, ∑ a ∈ n.divisors, f a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn10 : 10 ≤ ⌊t'⌋₊ := Nat.le_floor ht'
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    exact shiftDirichletCoeff_mul_cpow_im y hn1
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊t⌋₊ ×ˢ Finset.Icc 1 ⌊t⌋₊).filter
    (fun p ↦ ⌊t'⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ ⌊t⌋₊)
  have hbij : ∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊, ∑ a ∈ n.divisors, f a = ∑ p ∈ P, f p.1 := by
    trans ∑ q ∈ (Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊).sigma Nat.divisors, f q.2
    · rw [Finset.sum_sigma]
    refine Finset.sum_bij (fun q _ ↦ (q.2, q.1 / q.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro q hq
      rw [Finset.mem_sigma, Finset.mem_Ioc] at hq
      have hn10 : 10 ≤ ⌊t'⌋₊ := Nat.le_floor ht'
      have hn_pos : 0 < q.1 := by omega
      have hdvd : q.2 ∣ q.1 := Nat.dvd_of_mem_divisors hq.2
      have ha1 : 1 ≤ q.2 := Nat.pos_of_mem_divisors hq.2
      have hmul : q.2 * (q.1 / q.2) = q.1 := Nat.mul_div_cancel' hdvd
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨ha1, (Nat.le_of_dvd hn_pos hdvd).trans hq.1.2⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) ha1, (Nat.div_le_self q.1 q.2).trans hq.1.2⟩⟩,
        by rw [hmul]; exact hq.1.1, by rw [hmul]; exact hq.1.2⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_sigma] at hq₁ hq₂
      simp only [Prod.mk.injEq] at heq
      have hfst : q₁.1 = q₂.1 := calc q₁.1 = q₁.2 * (q₁.1 / q₁.2) :=
            (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq₁.2)).symm
        _ = q₂.2 * (q₂.1 / q₂.2) := by rw [heq.2, heq.1]
        _ = q₂.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq₂.2)
      exact Sigma.ext hfst (heq_of_eq heq.1)
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      obtain ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hlt, hle⟩ := hp
      refine ⟨⟨p.1 * p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hle⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, (Nat.mul_pos ha1 hb1).ne'⟩⟩,
        Prod.ext rfl (Nat.mul_div_cancel_left p.2 ha1)⟩
  let P_A := P.filter (fun p ↦ p.1 ≤ ⌊t / κ⌋₊)
  let P_B := P.filter (fun p ↦ ¬ p.1 ≤ ⌊t / κ⌋₊)
  have hsplit : ∑ p ∈ P, f p.1 = (∑ p ∈ P_A, f p.1) + (∑ p ∈ P_B, f p.1) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p ↦ p.1 ≤ ⌊t / κ⌋₊) (fun p ↦ f p.1)).symm
  have hA := dyadic_part_A_bound hC_ggl hggl hy ht' ht't hκ_lo hκ_hi
  have hB := dyadic_part_B_bound hC_vk hvk (y := y) ht' ht't hκ_lo hκ_hi
  have hnorm_eq :
      ‖∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊, shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * I)‖ ≤
        ‖∑ p ∈ P_A, f p.1‖ + ‖∑ p ∈ P_B, f p.1‖ := by
    rw [hphase, norm_neg, hbij, hsplit]; exact norm_add_le _ _
  have hlogκ_nn : 0 ≤ Real.log κ :=
    Real.log_nonneg (le_trans (by linarith [Real.exp_one_gt_d9]) hκ_lo)
  let A₁ : ℝ := (t - t') * (|y|⁻¹ +
    (κ / t) ^ (1 / 2 : ℝ) * (Real.log (t / κ + |y|)) ^ 2 + (Real.log (|y| + 2)) ^ 2)
  let A₂ : ℝ := t / κ
  let B₁ : ℝ := (t - t') * Real.log κ
  let B₂ : ℝ := (t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2
  have hA₁_nn : 0 ≤ A₁ := mul_nonneg (by linarith) (add_nonneg (add_nonneg (by positivity)
    (mul_nonneg (Real.rpow_nonneg (div_nonneg hκ_pos.le ht_pos.le) _) (sq_nonneg _)))
    (sq_nonneg _))
  have hA₂_nn : 0 ≤ A₂ := div_nonneg ht_pos.le hκ_pos.le
  have hB₁_nn : 0 ≤ B₁ := mul_nonneg (by linarith) hlogκ_nn
  have hB₂_nn : 0 ≤ B₂ :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg ht_pos.le hκ_pos.le) _) (sq_nonneg _)
  have hA' : ‖∑ p ∈ P_A, f p.1‖ ≤ C_ggl * A₁ + C_cheb * A₂ :=
    hA.trans_eq (by dsimp [A₁, A₂, C_cheb])
  have hB' : ‖∑ p ∈ P_B, f p.1‖ ≤ 2 * B₁ + 2 * (2 * C_vk + 2) * B₂ :=
    hB.trans_eq (by dsimp [B₁, B₂]; ring)
  have hcomb : C_ggl * A₁ + C_cheb * A₂ + (2 * B₁ + 2 * (2 * C_vk + 2) * B₂) ≤
      C_tot * ((A₁ + B₁) + A₂ + B₂) := by
    have h1 : C_ggl * A₁ ≤ C_tot * A₁ := by dsimp [C_tot]; nlinarith
    have h2 : C_cheb * A₂ ≤ C_tot * A₂ := by dsimp [C_tot]; nlinarith
    have h3 : 2 * B₁ ≤ C_tot * B₁ := by dsimp [C_tot]; nlinarith
    have h4 : 2 * (2 * C_vk + 2) * B₂ ≤ C_tot * B₂ := by dsimp [C_tot]; nlinarith
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊, shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * I)‖
      ≤ ‖∑ p ∈ P_A, f p.1‖ + ‖∑ p ∈ P_B, f p.1‖ := hnorm_eq
    _ ≤ (C_ggl * A₁ + C_cheb * A₂) + (2 * B₁ + 2 * (2 * C_vk + 2) * B₂) := add_le_add hA' hB'
    _ ≤ C_tot * ((A₁ + B₁) + A₂ + B₂) := hcomb
    _ = C_tot * ((t - t') * (|y|⁻¹ +
          (κ / t) ^ (1 / 2 : ℝ) * (Real.log (t / κ + |y|)) ^ 2 +
          (Real.log (|y| + 2)) ^ 2 + Real.log κ) +
        t / κ + (t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2) := by
        dsimp [A₁, A₂, B₁, B₂]; ring

/-! ### Section 2: Shared unconditional counterexample core and partial-summation refutations -/

private lemma rpow_neg_sub_succ_bounds {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    α * ((k + 1 : ℕ) : ℝ) ^ (-1 - α) ≤ (k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α) ∧
    (k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ α * (k : ℝ) ^ (-1 - α) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (f := fun t : ℝ ↦ t ^ (-α)) (f' := fun t : ℝ ↦ (-α) * t ^ (-α - 1))
    (by push_cast; linarith : (k : ℝ) < ((k + 1 : ℕ) : ℝ))
    (ContinuousOn.rpow_const (fun _ _ ↦ continuousAt_id.continuousWithinAt)
      (fun t ht ↦ Or.inl (by linarith [ht.1])))
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1])))
  rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
  have hc_pos : 0 < c := by linarith [hc.1]
  have hdiff_eq : (k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α) = α * c ^ (-1 - α) := by
    have h1 : (-α) * c ^ (-α - 1) = -α * c ^ (-1 - α) := by ring_nf
    linarith
  have hlo : ((k + 1 : ℕ) : ℝ) ^ (-1 - α) ≤ c ^ (-1 - α) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  have hhi : c ^ (-1 - α) ≤ (k : ℝ) ^ (-1 - α) :=
    Real.rpow_le_rpow_of_nonpos hk_pos hc.1.le (by linarith)
  rw [hdiff_eq]
  exact ⟨mul_le_mul_of_nonneg_left hlo hα.le, mul_le_mul_of_nonneg_left hhi hα.le⟩

private lemma sum_Icc_two_rpow_neg_sub_one_le {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∑ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (-1 - α) ≤ 1 / α := by
  rcases lt_or_ge M 2 with hM | hM
  · rw [Finset.Icc_eq_empty (by omega : ¬ 2 ≤ M), Finset.sum_empty]; positivity
  · have hstep : ∀ k ∈ Finset.Icc 2 M,
        (k : ℝ) ^ (-1 - α) ≤
          (1 / α) * (((k - 1 : ℕ) : ℝ) ^ (-α) - (k : ℝ) ^ (-α)) := fun k hk ↦ by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlo := (rpow_neg_sub_succ_bounds hα (by omega : 1 ≤ k - 1)).1
      rw [show ((k - 1 : ℕ) + 1 : ℕ) = k by omega] at hlo
      calc (k : ℝ) ^ (-1 - α) = (1 / α) * (α * (k : ℝ) ^ (-1 - α)) := by field_simp [hα.ne']
        _ ≤ (1 / α) * (((k - 1 : ℕ) : ℝ) ^ (-α) - (k : ℝ) ^ (-α)) :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
    have htel : ∀ n : ℕ, 2 ≤ n →
        ∑ k ∈ Finset.Icc 2 n, (((k - 1 : ℕ) : ℝ) ^ (-α) - (k : ℝ) ^ (-α)) =
          1 - (n : ℝ) ^ (-α) := by
      intro n hn; induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1), ih, Nat.add_sub_cancel]; ring
    calc ∑ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (-1 - α)
        ≤ ∑ k ∈ Finset.Icc 2 M, (1 / α) * (((k - 1 : ℕ) : ℝ) ^ (-α) - (k : ℝ) ^ (-α)) :=
          Finset.sum_le_sum hstep
      _ = (1 / α) * (1 - (M : ℝ) ^ (-α)) := by rw [← Finset.mul_sum, htel M hM]
      _ ≤ 1 / α := by
          have hnn : 0 ≤ (M : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg M) (-α)
          nlinarith [show (0 : ℝ) ≤ 1 / α by positivity]

private lemma log_add_sq_le_of_le {k : ℕ} (hk : 1 ≤ k) {t T' : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T') :
    (Real.log ((k : ℝ) + t)) ^ 2 ≤
      128 * (k : ℝ) ^ (1 / 4 : ℝ) + 2 * (Real.log (T' + 1)) ^ 2 := by
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hlog_le : Real.log (k : ℝ) ≤ 8 * (k : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / 8 : ℝ))
    rw [Real.log_rpow hk_pos] at h1; linarith
  have hlog_add : Real.log ((k : ℝ) + t) ≤ Real.log (k : ℝ) + Real.log (T' + 1) := by
    have hle : (k : ℝ) + t ≤ (k : ℝ) * (T' + 1) := by nlinarith
    exact (Real.log_le_log (by linarith) hle).trans_eq
      (Real.log_mul hk_pos.ne' (by linarith : (0 : ℝ) < T' + 1).ne')
  have hnn_kt : 0 ≤ Real.log ((k : ℝ) + t) := Real.log_nonneg (by linarith)
  have hnn_k : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
  have hsq_k : (Real.log (k : ℝ)) ^ 2 ≤ 64 * (k : ℝ) ^ (1 / 4 : ℝ) := by
    calc (Real.log (k : ℝ)) ^ 2 ≤ (8 * (k : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
      _ = 64 * ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = 64 * (k : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
  have h1 : (Real.log ((k : ℝ) + t)) ^ 2 ≤
      2 * (Real.log (k : ℝ)) ^ 2 + 2 * (Real.log (T' + 1)) ^ 2 := by
    calc (Real.log ((k : ℝ) + t)) ^ 2 ≤ (Real.log (k : ℝ) + Real.log (T' + 1)) ^ 2 := by gcongr
      _ ≤ 2 * (Real.log (k : ℝ)) ^ 2 + 2 * (Real.log (T' + 1)) ^ 2 := by
          linarith [sq_nonneg (Real.log (k : ℝ) - Real.log (T' + 1))]
  linarith

private lemma sum_Icc_two_rpow_neg_three_halves_mul_log_sq_le
    {t T' : ℝ} (ht : 1 ≤ t) (htT : t ≤ T') (M : ℕ) :
    ∑ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 ≤
      512 + 4 * (Real.log (T' + 1)) ^ 2 := by
  have hpt : ∀ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 ≤
      128 * (k : ℝ) ^ (-5 / 4 : ℝ) + 2 * (Real.log (T' + 1)) ^ 2 * (k : ℝ) ^ (-3 / 2 : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hsq_kt := log_add_sq_le_of_le (by omega : 1 ≤ k) (by linarith) htT
    have hrpow_prod :
        (k : ℝ) ^ (-3 / 2 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = (k : ℝ) ^ (-5 / 4 : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2
        ≤ (k : ℝ) ^ (-3 / 2 : ℝ) * (128 * (k : ℝ) ^ (1 / 4 : ℝ) + 2 * (Real.log (T' + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_kt (Real.rpow_nonneg hk_pos.le _)
      _ = 128 * (k : ℝ) ^ (-5 / 4 : ℝ) +
            2 * (Real.log (T' + 1)) ^ 2 * (k : ℝ) ^ (-3 / 2 : ℝ) := by rw [← hrpow_prod]; ring
  have h54 : ∑ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (-5 / 4 : ℝ) ≤ 4 := by
    have h := sum_Icc_two_rpow_neg_sub_one_le (α := 1 / 4) (by norm_num) M
    convert h using 2 <;> norm_num
  have h32 : ∑ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (-3 / 2 : ℝ) ≤ 2 := by
    have h := sum_Icc_two_rpow_neg_sub_one_le (α := 1 / 2) (by norm_num) M
    convert h using 2 <;> norm_num
  calc ∑ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2
      ≤ ∑ k ∈ Finset.Icc 2 M,
          (128 * (k : ℝ) ^ (-5 / 4 : ℝ) + 2 * (Real.log (T' + 1)) ^ 2 * (k : ℝ) ^ (-3 / 2 : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = 128 * ∑ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (-5 / 4 : ℝ) +
          2 * (Real.log (T' + 1)) ^ 2 * ∑ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 128 * 4 + 2 * (Real.log (T' + 1)) ^ 2 * 2 := by gcongr
    _ = 512 + 4 * (Real.log (T' + 1)) ^ 2 := by ring

private lemma abel_sum_Icc_one (S : ℕ → ℂ) (hS0 : S 0 = 0) (w : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (S n - S (n - 1)) * (w n : ℂ) =
      S N * (w N : ℂ) + ∑ k ∈ Finset.Icc 1 (N - 1), S k * (((w k - w (k + 1) : ℝ) : ℂ)) := by
  induction N, hN using Nat.le_induction with
  | base => simp [hS0]
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.add_sub_cancel,
      hsplit, Finset.sum_insert (by simp; omega)]
    push_cast; ring

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, f k = ∑ n ∈ Finset.range M, f (n + 1) := by
  induction M with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]

private lemma riemannZeta_one_add_real_and_ge_inv {η : ℝ} (hη : 0 < η) :
    (riemannZeta (1 + (η : ℂ))).im = 0 ∧ η⁻¹ ≤ (riemannZeta (1 + (η : ℂ))).re ∧
      ‖riemannZeta (1 + (η : ℂ))‖ = (riemannZeta (1 + (η : ℂ))).re ∧
      ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-(1 + η)) ≤
        (riemannZeta (1 + (η : ℂ))).re := by
  have hs_re : 1 < (1 + (η : ℂ)).re := by simpa using hη
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 + η))
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hsumR : Summable u :=
    (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (show 1 < 1 + η by linarith)).summable
  have hterm : ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (1 + (η : ℂ)) = (u n : ℂ) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 + (η : ℂ)) = (((1 + η : ℝ) : ℂ)) by push_cast; ring,
      one_div, ← Complex.cpow_neg, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn_pos.le]
  have hζ_eq : riemannZeta (1 + (η : ℂ)) = ((∑' n : ℕ, u n : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re, Complex.ofReal_tsum]; exact tsum_congr hterm
  have htsum_nn : 0 ≤ ∑' n : ℕ, u n := tsum_nonneg fun n ↦ (hu_pos n).le
  have hge_inv : η⁻¹ ≤ ∑' n : ℕ, u n := by
    have hpartial : ∀ M : ℕ, 1 ≤ M →
        1 - ((M + 1 : ℕ) : ℝ) ^ (-η) ≤ η * ∑ n ∈ Finset.range M, u n := by
      intro M hM
      have htel : 1 - ((M + 1 : ℕ) : ℝ) ^ (-η) =
          ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) := by
        induction M, hM using Nat.le_induction with
        | base => simp; norm_num
        | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih]; ring
      have hIcc_range : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-(1 + η)) =
          ∑ n ∈ Finset.range M, u n := by
        rw [sum_Icc_one_eq_sum_range]
        exact Finset.sum_congr rfl fun n _ ↦ by dsimp [u]; push_cast; ring
      rw [htel, ← hIcc_range, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      simpa [show -1 - η = -(1 + η) by ring] using
        (rpow_neg_sub_succ_bounds hη (Finset.mem_Icc.mp hk).1).2
    have hlim_rhs : ∀ᶠ M in atTop, 1 - ((M + 1 : ℕ) : ℝ) ^ (-η) ≤ η * ∑' n : ℕ, u n := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact (hpartial M hM).trans (mul_le_mul_of_nonneg_left
        (hsumR.sum_le_tsum (Finset.range M) fun n _ ↦ (hu_pos n).le) hη.le)
    have htend : Tendsto (fun M : ℕ ↦ 1 - ((M + 1 : ℕ) : ℝ) ^ (-η)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop hη).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    exact (inv_le_iff_one_le_mul₀' hη).mpr (le_of_tendsto htend hlim_rhs)
  refine ⟨by rw [hζ_eq, Complex.ofReal_im], by rw [hζ_eq, Complex.ofReal_re]; exact hge_inv,
    by rw [hζ_eq, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg htsum_nn], fun M ↦ ?_⟩
  rw [hζ_eq, Complex.ofReal_re, sum_Icc_one_eq_sum_range, show ∑ n ∈ Finset.range M,
    ((n + 1 : ℕ) : ℝ) ^ (-(1 + η)) = ∑ n ∈ Finset.range M, u n from
      Finset.sum_congr rfl fun n _ ↦ by dsimp [u]; push_cast; ring]
  exact hsumR.sum_le_tsum (Finset.range M) fun n _ ↦ (hu_pos n).le

private lemma neg_logDeriv_riemannZeta_re_eq_tsum_vonMangoldt {σ : ℝ} (hσ : 1 < σ) :
    (-logDeriv riemannZeta (σ : ℂ)).re =
        ∑' n : ℕ, (if n = 0 then 0 else Λ n / (n : ℝ) ^ σ) ∧
      Summable (fun n : ℕ ↦ if n = 0 then 0 else Λ n / (n : ℝ) ^ σ) := by
  have hs_re : 1 < (σ : ℂ).re := by simpa using hσ
  have hLsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
  have hL_zeta := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Λ n / (n : ℝ) ^ σ
  have hterm : ∀ n : ℕ, LSeries.term (↗Λ) (σ : ℂ) n = (a n : ℂ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a]
    · simp only [LSeries.term_of_ne_zero hn, a, hn, ↓reduceIte, Complex.ofReal_div]
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  have ha_sum : Summable a := (Complex.reCLM.summable hLsum).congr fun n ↦ by
    rw [Complex.reCLM_apply, hterm n, Complex.ofReal_re]
  have hneg_eq : -logDeriv riemannZeta (σ : ℂ) = ((∑' n : ℕ, a n : ℝ) : ℂ) := by
    rw [logDeriv_apply, ← neg_div, ← hL_zeta, LSeries, Complex.ofReal_tsum]
    exact tsum_congr hterm
  exact ⟨by rw [hneg_eq, Complex.ofReal_re], ha_sum⟩

private lemma abel_limit_of_partial_sum {D f : ℕ → ℂ} {α decay : ℝ} (hdecay : 0 < decay)
    {L_val : ℂ} {K_top B_lim : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n : ℕ, 1 ≤ n → f n = D n * (((n : ℝ) ^ (-α) : ℝ) : ℂ))
    (hhas : HasSum f L_val)
    (htop : ∀ N : ℕ, 2 ≤ N →
      ‖(∑ n ∈ Finset.Icc 1 N, D n) * (((N : ℝ) ^ (-α) : ℝ) : ℂ)‖ ≤ K_top * (N : ℝ) ^ (-decay))
    (hsum : ∀ N : ℕ, 2 ≤ N →
      ‖∑ k ∈ Finset.Icc 1 (N - 1), (∑ n ∈ Finset.Icc 1 k, D n) *
        ((((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ))‖ ≤ B_lim) :
    ‖L_val‖ ≤ B_lim := by
  let S : ℕ → ℂ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, D n
  have hpartial : ∀ N : ℕ, 2 ≤ N →
      ‖∑ n ∈ Finset.range (N + 1), f n‖ ≤ K_top * (N : ℝ) ^ (-decay) + B_lim := by
    intro N hN
    have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hrange : ∑ n ∈ Finset.range (N + 1), f n =
        ∑ n ∈ Finset.Icc 1 N, (S n - S (n - 1)) * (((n : ℝ) ^ (-α) : ℝ) : ℂ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ N + 1), Finset.sum_range_one, hf0,
        zero_add, hIco]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hsp : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hf n hn1, show S n - S (n - 1) = D n by
        dsimp [S]; rw [hsp, Finset.sum_insert (by simp; omega)]; ring]
    rw [hrange, abel_sum_Icc_one S (by simp [S]) (fun n ↦ (n : ℝ) ^ (-α)) (by omega)]
    exact (norm_add_le _ _).trans (add_le_add (htop N hN) (hsum N hN))
  have htend_rhs : Tendsto (fun N : ℕ ↦ K_top * (N : ℝ) ^ (-decay) + B_lim) atTop (𝓝 B_lim) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hdecay).comp tendsto_natCast_atTop_atTop)).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto ((hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm)
    htend_rhs (Filter.eventually_ge_atTop 2 |>.mono fun N hN ↦ hpartial N hN)

private lemma sum_Icc_two_rpow_neg_sub_succ_le {η : ℝ} (hη : 0 < η) (M : ℕ) :
    ∑ k ∈ Finset.Icc 2 M, ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) ≤ 1 := by
  rcases lt_or_ge M 2 with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hind : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 2 m, ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) =
          (2 : ℝ) ^ (-η) - ((m + 1 : ℕ) : ℝ) ^ (-η) := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]; ring
    rw [hind M hge]
    have h1 : (2 : ℝ) ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (M + 1)) (-η)]

private lemma sum_Icc_mul_rpow_neg_sub_succ_le (α : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) ≤
      ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-α) := by
  have hind : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) =
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-α) - (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-α) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]; push_cast; ring
  rw [hind M]
  linarith [mul_nonneg (Nat.cast_nonneg M) (Real.rpow_nonneg (Nat.cast_nonneg (M + 1)) (-α))]

private lemma not_uniform_norm_logDeriv_riemannZeta_near_one (M : ℝ) (hM : 0 < M) :
    ¬ ∀ T' : ℝ, 10 ≤ T' → ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 / 2 ∧
      ∀ η : ℝ, 0 < η → η < η₀ → ∀ t : ℝ, 1 ≤ t → t ≤ T' →
        ‖logDeriv riemannZeta ((1 + η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M := by
  intro h
  have hM_right : ∀ t : ℝ,
      ‖logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (-logDeriv riemannZeta (2 : ℂ)).re := fun t ↦ by
    have hs_re : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
    have hLsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
    have hL_eq : LSeries (↗Λ) ((2 : ℂ) + (t : ℂ) * I) =
        -logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) := by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re, logDeriv_apply]
      ring
    have h2 := neg_logDeriv_riemannZeta_re_eq_tsum_vonMangoldt (σ := 2) (by norm_num)
    rw [← norm_neg, ← hL_eq, LSeries]
    refine (norm_tsum_le_tsum_norm hLsum.norm).trans ?_
    conv_rhs => rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, h2.1]
    refine le_of_eq (tsum_congr fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hre2 : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp
      rw [LSeries.norm_term_eq, hre2, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  let M_right : ℝ := (-logDeriv riemannZeta (2 : ℂ)).re
  let M_tot : ℝ := max M (max M_right 1)
  have hM_tot_ge1 : 1 ≤ M_tot := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_tot_geM : M ≤ M_tot := le_max_left _ _
  have hM_tot_geR : M_right ≤ M_tot := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨C_pole, hC_pole⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  let σ₀ : ℝ := (|C_pole| + 100 * Real.exp 1 * M_tot + 200)⁻¹
  have hσ₀_pos : 0 < σ₀ := by positivity
  have hσ₀_lt : σ₀ < 1 / 4 := by
    have hden : 4 < |C_pole| + 100 * Real.exp 1 * M_tot + 200 := by
      have : 0 < 100 * Real.exp 1 * M_tot := by positivity
      linarith [abs_nonneg C_pole]
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hden
  have h1σ₀_re : 100 * Real.exp 1 * M_tot + 200 ≤ (-logDeriv riemannZeta (1 + (σ₀ : ℂ))).re := by
    have hre := (Complex.abs_re_le_norm (-logDeriv riemannZeta (1 + (σ₀ : ℂ)) - (σ₀ : ℂ)⁻¹)).trans
      (hC_pole σ₀ hσ₀_pos (by linarith))
    have hdiff : (-logDeriv riemannZeta (1 + (σ₀ : ℂ)) - (σ₀ : ℂ)⁻¹).re =
        (-logDeriv riemannZeta (1 + (σ₀ : ℂ))).re - σ₀⁻¹ := by simp
    rw [hdiff, show σ₀⁻¹ = |C_pole| + 100 * Real.exp 1 * M_tot + 200 from inv_inv _,
      abs_le] at hre
    linarith [hre.1, le_abs_self C_pole]
  obtain ⟨h1σ₀_eq, ha_sum⟩ :=
    neg_logDeriv_riemannZeta_re_eq_tsum_vonMangoldt (σ := 1 + σ₀) (by linarith)
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Λ n / (n : ℝ) ^ (1 + σ₀)
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    dsimp [a]; split_ifs
    · exact le_rfl
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  obtain ⟨N₀, hN₀⟩ := (ha_sum.hasSum.tendsto_sum_nat.eventually
    (Ioi_mem_nhds (by linarith : (∑' n : ℕ, a n) - 1 < ∑' n : ℕ, a n))).exists
  let N : ℕ := max N₀ 2 + 1
  have hN_ge2 : 2 ≤ N := by dsimp [N]; omega
  have hN_tail : ∑' i : ℕ, a (i + (N + 1)) < 1 := by
    have hmono : ∑ n ∈ Finset.range N₀, a n ≤ ∑ n ∈ Finset.range (N + 1), a n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by dsimp [N]; omega))
        (fun n _ _ ↦ ha_nn n)
    have hsplit := ha_sum.sum_add_tsum_nat_add (N + 1)
    change ∑ n ∈ Finset.range (N + 1), a n + ∑' i : ℕ, a (i + (N + 1)) = ∑' n : ℕ, a n at hsplit
    linarith
  have hIcc_sum : 100 * Real.exp 1 * M_tot + 199 ≤ ∑ n ∈ Finset.Icc 2 N, a n := by
    have hIco : Finset.Ico 2 (N + 1) = Finset.Icc 2 N := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hsub_range : ∑ n ∈ Finset.range (N + 1), a n = ∑ n ∈ Finset.Icc 2 N, a n := by
      rw [← Finset.sum_range_add_sum_Ico a (by omega : 2 ≤ N + 1), Finset.sum_range_succ,
        Finset.sum_range_one, show a 0 = 0 by simp [a],
        show a 1 = 0 by simp [a, ArithmeticFunction.vonMangoldt_apply_one],
        zero_add, zero_add, hIco]
    have hsplit := ha_sum.sum_add_tsum_nat_add (N + 1)
    change ∑ n ∈ Finset.range (N + 1), a n + ∑' i : ℕ, a (i + (N + 1)) = ∑' n : ℕ, a n at hsplit
    rw [show (1 + (σ₀ : ℂ)) = ((1 + σ₀ : ℝ) : ℂ) by push_cast; ring, h1σ₀_eq] at h1σ₀_re
    linarith
  let K_bot : Set ℂ := Set.Icc (1 : ℝ) 2 ×ℂ {1}
  obtain ⟨C_bot, hC_bot⟩ := (isCompact_Icc.reProdIm
    isCompact_singleton).exists_norm_logDeriv_riemannZeta_add_inv_sub_one_le
    (fun (s : ℂ) (hs : s ∈ K_bot) ↦ (hs.1.1 : 1 ≤ s.re))
  obtain ⟨C_good, hC_good, hgood⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  let Y_min : ℝ := 10 + (|C_bot| + 1) * Real.exp 1 + 16 * Real.exp 1 * C_good
  have hY_ge10 : 10 ≤ Y_min := by
    have h1 : 0 ≤ (|C_bot| + 1) * Real.exp 1 + 16 * Real.exp 1 * C_good := by positivity
    dsimp [Y_min]; linarith
  let α : Finset.Icc 2 N → ℝ := fun n ↦ Y_min * (Real.log (n.1 : ℝ) / (2 * Real.pi))
  obtain ⟨x, q, hq_pos, _, hdir⟩ := TauCeti.simultaneous_dirichlet α (Q := 12) (by norm_num)
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
  let t₀ : ℝ := (q : ℝ) * Y_min
  have ht₀_ge : Y_min ≤ t₀ := (one_mul Y_min).symm.trans_le (by dsimp [t₀]; gcongr)
  have ht₀_ge10 : 10 ≤ t₀ := le_trans hY_ge10 ht₀_ge
  let s₀ : ℂ := (1 + σ₀ : ℂ) + (t₀ : ℂ) * I
  have hs₀_re : 1 < s₀.re := by simp [s₀]; linarith
  have hcos_ge : ∀ n ∈ Finset.Icc 2 N, (1 / 2 : ℝ) ≤ ((n : ℂ) ^ (-(t₀ : ℂ) * I)).re := by
    intro n hn
    let m : Finset.Icc 2 N := ⟨n, hn⟩
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := by positivity
    let θ : ℝ := 2 * Real.pi * (x m - α m * q)
    have hlog_eq : t₀ * Real.log (n : ℝ) = 2 * Real.pi * (α m * q) := by
      dsimp [t₀, α, m]; field_simp [Real.pi_ne_zero]
    have hcpow_eq : (n : ℂ) ^ (-(t₀ : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hn_pos.le]
      have hexp_eq : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(t₀ : ℂ) * I) =
          (θ : ℂ) * I - (x m : ℂ) * (2 * Real.pi * I) := by
        have hr : -(t₀ * Real.log (n : ℝ)) = θ - 2 * Real.pi * (x m : ℝ) := by dsimp [θ]; linarith
        calc ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(t₀ : ℂ) * I)
            = ((-(t₀ * Real.log (n : ℝ)) : ℝ) : ℂ) * I := by push_cast; ring
          _ = (((θ - 2 * Real.pi * (x m : ℝ) : ℝ) : ℂ)) * I := by rw [hr]
          _ = (θ : ℂ) * I - (x m : ℂ) * (2 * Real.pi * I) := by push_cast; ring
      rw [hexp_eq, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    rw [hcpow_eq, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs]
    have hθ_abs : |θ| ≤ Real.pi / 3 := by
      dsimp [θ]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have h2 := mul_le_mul_of_nonneg_left (hdir m) (by positivity : 0 ≤ 2 * Real.pi)
      linarith [Real.pi_pos]
    exact (Real.cos_pi_div_three).symm.trans_le
      (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ_abs)
  have hs₀_lower : 10 * Real.exp 1 * M_tot < ‖logDeriv riemannZeta s₀‖ := by
    have hLsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hs₀_re
    have hL_eq : LSeries (↗Λ) s₀ = -logDeriv riemannZeta s₀ := by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs₀_re, logDeriv_apply]
      ring
    have hneg_s₀ : (-logDeriv riemannZeta s₀).re = ∑' n : ℕ, (LSeries.term (↗Λ) s₀ n).re := by
      rw [← hL_eq, LSeries, ← Complex.reCLM_apply]; exact Complex.reCLM.map_tsum hLsum
    have hterm_re : ∀ n : ℕ, (LSeries.term (↗Λ) s₀ n).re =
        a n * ((n : ℂ) ^ (-(t₀ : ℂ) * I)).re := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [a]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hs_eq : -s₀ = ((-(1 + σ₀) : ℝ) : ℂ) + (-(t₀ : ℂ) * I) := by
          dsimp [s₀]; push_cast; ring
        have hcpow : (n : ℂ) ^ (-s₀) =
            (((n : ℝ) ^ (-(1 + σ₀)) : ℝ) : ℂ) * (n : ℂ) ^ (-(t₀ : ℂ) * I) := by
          rw [hs_eq, Complex.cpow_add _ _ hn_ne, ← Complex.ofReal_natCast,
            ← Complex.ofReal_cpow hn_pos.le]
        rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hcpow,
          ← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        simp only [a, hn, ↓reduceIte, Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
    have hre_sum : Summable (fun n : ℕ ↦ (LSeries.term (↗Λ) s₀ n).re) :=
      Complex.reCLM.summable hLsum
    have hsplit := hre_sum.sum_add_tsum_nat_add (N + 1)
    have hIco : Finset.Ico 2 (N + 1) = Finset.Icc 2 N := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hrange_eq : ∑ n ∈ Finset.range (N + 1), (LSeries.term (↗Λ) s₀ n).re =
        ∑ n ∈ Finset.Icc 2 N, a n * ((n : ℂ) ^ (-(t₀ : ℂ) * I)).re := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ N + 1), Finset.sum_range_succ,
        Finset.sum_range_one, show (LSeries.term (↗Λ) s₀ 0).re = 0 by simp,
        show (LSeries.term (↗Λ) s₀ 1).re = 0 by simp [ArithmeticFunction.vonMangoldt_apply_one],
        zero_add, zero_add, hIco]
      exact Finset.sum_congr rfl fun n _ ↦ hterm_re n
    have hhead_ge : (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 2 N, a n ≤
        ∑ n ∈ Finset.Icc 2 N, a n * ((n : ℂ) ^ (-(t₀ : ℂ) * I)).re := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n hn ↦ by
        rw [mul_comm (1 / 2)]; exact mul_le_mul_of_nonneg_left (hcos_ge n hn) (ha_nn n)
    have htail_ge : -(∑' i : ℕ, a (i + (N + 1))) ≤
        ∑' i : ℕ, (LSeries.term (↗Λ) s₀ (i + (N + 1))).re := by
      have hsum_neg := ((summable_nat_add_iff (N + 1)).mpr ha_sum).neg
      have hsum_tail := (summable_nat_add_iff (N + 1)).mpr hre_sum
      rw [← tsum_neg]; refine hsum_neg.tsum_le_tsum (fun i ↦ ?_) hsum_tail
      rw [hterm_re]
      have hnorm1 : ‖((i + (N + 1) : ℕ) : ℂ) ^ (-(t₀ : ℂ) * I)‖ = 1 := by
        have hi_pos : (0 : ℝ) < (i + (N + 1) : ℕ) := by positivity
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hi_pos]; simp
      have habs := Complex.abs_re_le_norm (((i + (N + 1) : ℕ) : ℂ) ^ (-(t₀ : ℂ) * I))
      rw [hnorm1, abs_le] at habs
      have h1_le := mul_le_mul_of_nonneg_left habs.1 (ha_nn (i + (N + 1)))
      linarith
    have hexpM : 0 ≤ Real.exp 1 * M_tot := by positivity
    have hre_lower : 10 * Real.exp 1 * M_tot < (-logDeriv riemannZeta s₀).re := by
      rw [hneg_s₀, ← hsplit, hrange_eq]; linarith
    exact hre_lower.trans_le ((Complex.re_le_norm _).trans_eq (norm_neg _))
  obtain ⟨T', hT'lo, hT'hi, _, htop⟩ := hgood (2 * t₀) (by linarith)
  obtain ⟨η₀, hη₀_pos, hη₀_lt, hη⟩ := h T' (by linarith)
  let η : ℝ := min (σ₀ / 2) (η₀ / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_lt_η₀ : η < η₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hη_lt_σ₀ : η < σ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let U : Set ℂ := Set.Icc (1 + η) 2 ×ℂ Set.Icc 1 T'
  let G : ℂ → ℂ := fun s ↦ logDeriv riemannZeta s * Complex.exp ((s - s₀) ^ 2)
  have hU_bdd : Bornology.IsBounded U := isCompact_Icc.isBounded.reProdIm isCompact_Icc.isBounded
  have hU_closed : IsClosed U := isClosed_Icc.reProdIm isClosed_Icc
  have hG_diff : DiffContOnCl ℂ G U := by
    rw [hU_closed.diffContOnCl_iff]
    let W : Set ℂ := {s : ℂ | 1 < s.re}
    have hW_open : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
    have hUW : U ⊆ W := fun s hs ↦ by change 1 < s.re; linarith [hs.1.1]
    have hζ_diff : DifferentiableOn ℂ riemannZeta W := differentiableOn_riemannZeta.mono
      fun s hs h1 ↦ by change 1 < s.re at hs; rw [Set.mem_singleton_iff.mp h1] at hs; simp at hs
    have hld_diff : DifferentiableOn ℂ (logDeriv riemannZeta) W := by
      rw [show logDeriv riemannZeta = fun s ↦ deriv riemannZeta s / riemannZeta s from
        funext fun s ↦ logDeriv_apply riemannZeta s]
      exact (hζ_diff.deriv hW_open).div hζ_diff fun s hs ↦ riemannZeta_ne_zero_of_one_le_re hs.le
    exact (hld_diff.mono hUW).mul ((differentiable_id.sub_const s₀).pow 2).cexp.differentiableOn
  have hexp_sq : ∀ s ∈ U, ‖Complex.exp ((s - s₀) ^ 2)‖ ≤ Real.exp (1 - (s.im - t₀) ^ 2) := by
    intro s hs; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have hre_sq : ((s - s₀) ^ 2).re = (s.re - (1 + σ₀)) ^ 2 - (s.im - t₀) ^ 2 := by
      rw [sq, Complex.mul_re]; simp [s₀]; ring
    have hre_abs : |s.re - (1 + σ₀)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hs.1.1, hs.1.2]
    have hsq1 : (s.re - (1 + σ₀)) ^ 2 ≤ 1 := by
      have := sq_le_sq' (abs_le.mp hre_abs).1 (abs_le.mp hre_abs).2; linarith
    linarith
  have h1_le_Mexp : (1 : ℝ) ≤ M_tot * Real.exp 1 :=
    calc (1 : ℝ) ≤ 1 * 2 := by norm_num
      _ ≤ M_tot * Real.exp 1 := mul_le_mul hM_tot_ge1 (by linarith [Real.exp_one_gt_d9])
          (by norm_num) (by linarith)
  have hfrontier : ∀ s ∈ frontier U, ‖G s‖ ≤ M_tot * Real.exp 1 := by
    intro s hs
    have hsU : s ∈ U := by have h := frontier_subset_closure hs; rwa [hU_closed.closure_eq] at h
    have hexp_le1 : ‖Complex.exp ((s - s₀) ^ 2)‖ ≤ Real.exp 1 :=
      (hexp_sq s hsU).trans (Real.exp_le_exp.mpr (by linarith [sq_nonneg (s.im - t₀)]))
    rw [Complex.frontier_reProdIm, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq,
      frontier_Icc (by linarith : 1 + η ≤ 2), frontier_Icc (by linarith : 1 ≤ T')] at hs
    dsimp [G]; rw [norm_mul]
    rcases hs with ⟨hre, him⟩ | ⟨hre, him⟩
    · rcases him with him_eq | him_eq
      · have him1 : s.im = 1 := Set.mem_singleton_iff.mp him_eq
        have hsK : s ∈ K_bot := ⟨⟨by linarith [hre.1], hre.2⟩, him_eq⟩
        have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [him1] at this
        have hbot := hC_bot s hsK hs1
        have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := by
          rw [norm_inv]; refine inv_le_one_of_one_le₀ ?_
          have h1 : |(s - 1).im| = 1 := by simp [him1]
          exact h1 ▸ Complex.abs_im_le_norm (s - 1)
        have hld : ‖logDeriv riemannZeta s‖ ≤ |C_bot| + 1 := by
          have htri := norm_sub_le (logDeriv riemannZeta s + (s - 1)⁻¹) (s - 1)⁻¹
          rw [add_sub_cancel_right] at htri; linarith [le_abs_self C_bot]
        have hexp_bot : ‖Complex.exp ((s - s₀) ^ 2)‖ ≤
            Real.exp 1 / Real.exp ((Y_min - 1) ^ 2) := by
          refine (hexp_sq s hsU).trans ?_
          rw [him1, Real.exp_sub, show (1 - t₀) ^ 2 = (t₀ - 1) ^ 2 by ring]
          exact div_le_div_of_nonneg_left (Real.exp_pos 1).le (Real.exp_pos _)
            (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) 2))
        have hden_ge : (|C_bot| + 1) * Real.exp 1 ≤ Real.exp ((Y_min - 1) ^ 2) := by
          have h0 : 0 ≤ 16 * Real.exp 1 * C_good := by positivity
          have hY1 : (|C_bot| + 1) * Real.exp 1 ≤ Y_min - 1 := by dsimp [Y_min]; linarith
          have hsq : Y_min - 1 ≤ (Y_min - 1) ^ 2 := by
            simpa [sq] using mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Y_min - 1)
              (by linarith : 0 ≤ Y_min - 1)
          exact (hY1.trans hsq).trans (by linarith [Real.add_one_le_exp ((Y_min - 1) ^ 2)])
        have hG1 : ‖logDeriv riemannZeta s‖ * ‖Complex.exp ((s - s₀) ^ 2)‖ ≤ 1 := by
          calc ‖logDeriv riemannZeta s‖ * ‖Complex.exp ((s - s₀) ^ 2)‖
              ≤ (|C_bot| + 1) * (Real.exp 1 / Real.exp ((Y_min - 1) ^ 2)) :=
                mul_le_mul hld hexp_bot (norm_nonneg _) (by positivity)
            _ = (|C_bot| + 1) * Real.exp 1 / Real.exp ((Y_min - 1) ^ 2) := by ring
            _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr hden_ge
        exact hG1.trans h1_le_Mexp
      · rw [Set.mem_singleton_iff] at him_eq
        have hs_eq : s = (s.re : ℂ) + (T' : ℂ) * I := by apply Complex.ext <;> simp [him_eq]
        have htop_bd := (htop s.re (by linarith [hre.1]) (by linarith [hre.2])).1
        rw [← hs_eq] at htop_bd
        have hlog_le : Real.log (2 * t₀) ≤ 2 * t₀ := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * t₀)]
        have hlog_nn : 0 ≤ Real.log (2 * t₀) := Real.log_nonneg (by linarith)
        have hexp_half : t₀ ^ 4 / 4 ≤ Real.exp (t₀ ^ 2) := by
          have h1 : t₀ ^ 2 / 2 ≤ Real.exp (t₀ ^ 2 / 2) := by
            linarith [Real.add_one_le_exp (t₀ ^ 2 / 2)]
          have hsq : (t₀ ^ 2 / 2) ^ 2 ≤ (Real.exp (t₀ ^ 2 / 2)) ^ 2 := by gcongr
          rw [← Real.exp_nat_mul,
            show (2 : ℕ) * (t₀ ^ 2 / 2) = t₀ ^ 2 by push_cast; ring] at hsq
          linarith
        have hexp_top : ‖Complex.exp ((s - s₀) ^ 2)‖ ≤ Real.exp 1 / (t₀ ^ 4 / 4) := by
          refine (hexp_sq s hsU).trans ?_
          rw [him_eq, Real.exp_sub]
          have h1 : t₀ ^ 2 ≤ (T' - t₀) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          exact div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity)
            (hexp_half.trans (Real.exp_le_exp.mpr h1))
        have hden_ge : 16 * Real.exp 1 * C_good ≤ t₀ ^ 2 := by
          have h0 : 0 ≤ (|C_bot| + 1) * Real.exp 1 := by positivity
          have h1 : 16 * Real.exp 1 * C_good ≤ t₀ := by dsimp [Y_min] at ht₀_ge; linarith
          have hsq : t₀ ≤ t₀ ^ 2 := by
            simpa [sq] using mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t₀) (by linarith)
          exact h1.trans hsq
        have hG1 : ‖logDeriv riemannZeta s‖ * ‖Complex.exp ((s - s₀) ^ 2)‖ ≤ 1 := by
          calc ‖logDeriv riemannZeta s‖ * ‖Complex.exp ((s - s₀) ^ 2)‖
              ≤ (C_good * (Real.log (2 * t₀)) ^ 2) * (Real.exp 1 / (t₀ ^ 4 / 4)) :=
                mul_le_mul htop_bd hexp_top (norm_nonneg _) (by positivity)
            _ ≤ (C_good * (2 * t₀) ^ 2) * (Real.exp 1 / (t₀ ^ 4 / 4)) := by gcongr
            _ = (16 * Real.exp 1 * C_good) / t₀ ^ 2 := by field_simp; ring
            _ ≤ 1 := (div_le_one (by positivity)).mpr hden_ge
        exact hG1.trans h1_le_Mexp
    · rcases hre with hre_eq | hre_eq
      · have hs_eq : s = ((1 + η : ℂ) + (s.im : ℂ) * I) := by apply Complex.ext <;> simp [hre_eq]
        have hleft := hη η hη_pos hη_lt_η₀ s.im him.1 him.2
        rw [← hs_eq] at hleft
        exact mul_le_mul (hleft.trans hM_tot_geM) hexp_le1 (norm_nonneg _) (by positivity)
      · rw [Set.mem_singleton_iff] at hre_eq
        have hs_eq : s = (2 : ℂ) + (s.im : ℂ) * I := by apply Complex.ext <;> simp [hre_eq]
        have hright := hM_right s.im
        rw [← hs_eq] at hright
        exact mul_le_mul (hright.trans hM_tot_geR) hexp_le1 (norm_nonneg _) (by positivity)
  have hs₀_mem : s₀ ∈ closure U := subset_closure ⟨⟨by simp [s₀]; linarith,
    by simp [s₀]; linarith⟩, ⟨by simp [s₀]; linarith, by simp [s₀]; linarith⟩⟩
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hG_diff hfrontier hs₀_mem
  have hGs₀ : ‖G s₀‖ = ‖logDeriv riemannZeta s₀‖ := by simp [G]
  rw [hGs₀] at hmax
  linarith

/-- Counterexample refuting the unamended `\eqref{eq:GGLps}` inequality without
`(Real.log (|y| + 2)) ^ 2`. -/
theorem exists_twisted_vonMangoldt_div_sum_unamended_counterexample :
    ¬ ∃ C > 0, ∀ (y u : ℝ), y ≠ 0 → 2 ≤ u →
      ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (n : ℂ) ^ ((y : ℂ) * Complex.I) / (n : ℂ)‖ ≤
        C * (|y|⁻¹ + u ^ (-1 / 2 : ℝ) * (Real.log (u + |y|)) ^ 2 + 1) := by
  rintro ⟨C, hC, h⟩
  refine not_uniform_norm_logDeriv_riemannZeta_near_one (2 * C + 1) (by positivity) ?_
  intro T' hT'
  let B : ℝ := C * (512 + 4 * (Real.log (T' + 1)) ^ 2)
  have hB_nn : 0 ≤ B := by positivity
  let η₀ : ℝ := min (1 / 4) (1 / (B + 1))
  refine ⟨η₀, by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    fun η hη0 hη_lt t ht1 htT' ↦ ?_⟩
  have hηB : η * B ≤ 1 := by
    have h1 : η * (B + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp
      (le_of_lt (lt_of_lt_of_le hη_lt (min_le_right _ _)))
    nlinarith
  let D : ℕ → ℂ := fun m ↦ (Λ m : ℂ) * (m : ℂ) ^ (((-t : ℝ) : ℂ) * I) / (m : ℂ)
  let S : ℕ → ℂ := fun n ↦ ∑ m ∈ Finset.Icc 1 n, D m
  have hS_bd : ∀ k : ℕ, 2 ≤ k →
      ‖S k‖ ≤ 2 * C + C * (k : ℝ) ^ (-1 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 := fun k hk ↦ by
    have h1 := h (-t) (k : ℝ) (by linarith) (by exact_mod_cast hk)
    rw [Nat.floor_natCast, abs_neg, abs_of_nonneg (by linarith)] at h1
    have htinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    calc ‖S k‖ ≤ C * (t⁻¹ + (k : ℝ) ^ (-1 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 + 1) := h1
      _ ≤ 2 * C + C * (k : ℝ) ^ (-1 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 := by
          have : C * t⁻¹ ≤ C * 1 := mul_le_mul_of_nonneg_left htinv hC.le; linarith
  let s : ℂ := (1 + η : ℂ) + (t : ℂ) * I
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hL_eq : LSeries (↗Λ) s = -logDeriv riemannZeta s := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re, logDeriv_apply]
    ring
  have hhas : HasSum (LSeries.term (↗Λ) s) (-logDeriv riemannZeta s) := by
    rw [← hL_eq, LSeries]; exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re).hasSum
  let K_N : ℝ := C * (2 + 128 + 2 * (Real.log (T' + 1)) ^ 2)
  have hlim := abel_limit_of_partial_sum (D := D) (f := LSeries.term (↗Λ) s)
    (α := η) (decay := η) hη0 (L_val := -logDeriv riemannZeta s) (K_top := K_N)
    (B_lim := 2 * C + 1) (by simp)
    (fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs_eq : -s = ((((-t : ℝ) : ℂ) * I + (-1 : ℂ)) + ((-η : ℝ) : ℂ)) := by
        dsimp [s]; push_cast; ring
      rw [LSeries.term_of_ne_zero (by omega), div_eq_mul_inv, ← Complex.cpow_neg, hs_eq,
        Complex.cpow_add _ _ hn_ne, Complex.cpow_add _ _ hn_ne, Complex.cpow_neg_one,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
      dsimp [D]; simp only [ArithmeticFunction.vonMangoldt_apply]; ring)
    hhas
    (fun N hN ↦ by
      have hN_pos : (0 : ℝ) < N := by positivity
      have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
      have hsq := log_add_sq_le_of_le (by omega : 1 ≤ N) (by linarith) htT'
      have hr1 : (N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (-1 / 4 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hle1 : (N : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
      have hle2 : (N : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
      have hSN_bd : ‖S N‖ ≤ K_N := by
        calc ‖S N‖ ≤ 2 * C + C * (N : ℝ) ^ (-1 / 2 : ℝ) * (Real.log ((N : ℝ) + t)) ^ 2 :=
              hS_bd N hN
          _ ≤ 2 * C + C * ((N : ℝ) ^ (-1 / 2 : ℝ) *
                (128 * (N : ℝ) ^ (1 / 4 : ℝ) + 2 * (Real.log (T' + 1)) ^ 2)) := by
              have : 0 ≤ C * (N : ℝ) ^ (-1 / 2 : ℝ) := by positivity
              nlinarith
          _ = 2 * C + C * (128 * (N : ℝ) ^ (-1 / 4 : ℝ) +
                2 * (Real.log (T' + 1)) ^ 2 * (N : ℝ) ^ (-1 / 2 : ℝ)) := by rw [← hr1]; ring
          _ ≤ 2 * C + C * (128 * 1 + 2 * (Real.log (T' + 1)) ^ 2 * 1) := by gcongr
          _ = K_N := by dsimp [K_N]; ring
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
      exact mul_le_mul_of_nonneg_right hSN_bd (Real.rpow_nonneg hN_pos.le _))
    (fun N hN ↦ by
      have hD1 : ∑ m ∈ Finset.Icc 1 1, D m = 0 := by
        simp [D, ArithmeticFunction.vonMangoldt_apply_one]
      have hsplit1 : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp), hD1, zero_mul, zero_add]
      have hterm_bd : ∀ k ∈ Finset.Icc 2 (N - 1),
          ‖S k * ((((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η) : ℝ) : ℂ))‖ ≤
            2 * C * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) +
            η * C * ((k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2) := fun k hk ↦ by
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        have hmv := rpow_neg_sub_succ_bounds hη0 (by omega : 1 ≤ k)
        have hdiff_nn : 0 ≤ (k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η) :=
          le_trans (mul_nonneg hη0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hmv.1
        have hdiff_le : (k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η) ≤ η * (k : ℝ) ^ (-1 : ℝ) :=
          hmv.2.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)) hη0.le)
        have hrpow_mul : (k : ℝ) ^ (-1 / 2 : ℝ) * (k : ℝ) ^ (-1 : ℝ) =
            (k : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
        have hstep1 : ‖S k‖ * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) ≤
            2 * C * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) +
              C * (k : ℝ) ^ (-1 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 *
                (η * (k : ℝ) ^ (-1 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right (hS_bd k hk2) hdiff_nn
          have h2 : 0 ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 := by
            positivity
          nlinarith
        exact hstep1.trans_eq (by rw [← hrpow_mul]; ring)
      have htel := sum_Icc_two_rpow_neg_sub_succ_le hη0 (N - 1)
      have hlog_sum := sum_Icc_two_rpow_neg_three_halves_mul_log_sq_le ht1 htT' (N - 1)
      have hsum_le : ∑ k ∈ Finset.Icc 2 (N - 1),
          ‖S k * ((((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η) : ℝ) : ℂ))‖ ≤
            2 * C * 1 + η * C * (512 + 4 * (Real.log (T' + 1)) ^ 2) := by
        refine (Finset.sum_le_sum hterm_bd).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hηC : 0 ≤ η * C := by positivity
        gcongr
      refine (norm_sum_le _ _).trans (hsum_le.trans ?_)
      have hB_eq : η * C * (512 + 4 * (Real.log (T' + 1)) ^ 2) = η * B := by dsimp [B]; ring
      linarith)
  simpa [norm_neg] using hlim

/-- Counterexample refuting the unamended Lemma 2.3 inequality
without `(Real.log (|y| + 2)) ^ 2`. -/
theorem dyadic_shifted_convolution_sum_unamended_counterexample :
    ¬ ∃ C > 0, ∀ (y t' t κ : ℝ), y ≠ 0 → 10 ≤ t' → t' < t →
      Real.exp 1 ≤ κ → κ ≤ t / Real.exp 1 →
      ‖∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊,
          shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * Complex.I)‖ ≤
        C * ((t - t') * (|y|⁻¹ +
            (κ / t) ^ (1 / 2 : ℝ) * (Real.log (t / κ + |y|)) ^ 2 +
            Real.log κ) +
          t / κ + (t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2) := by
  rintro ⟨C, hC, h⟩
  let K₁ : ℝ := max (Real.log 19) (4 * C)
  let K₂ : ℝ := 20 * C
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hK₂_pos : 0 < K₂ := by positivity
  refine not_uniform_norm_logDeriv_riemannZeta_near_one (K₁ + 1) (by positivity) ?_
  intro T' hT'
  let B₂ : ℝ := (3 / 2 : ℝ) * K₂ *
    ((Real.log (1 + T')) ^ 2 + 512 + 4 * (Real.log (T' + 1)) ^ 2)
  have hB₂_nn : 0 ≤ B₂ := by positivity
  let η₀ : ℝ := min (1 / 4) (1 / (B₂ + 1))
  refine ⟨η₀, by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    fun η hη0 hη_lt t ht1 htT' ↦ ?_⟩
  have hη_half : η < 1 / 2 := lt_of_lt_of_le hη_lt (le_trans (min_le_left _ _) (by norm_num))
  have hηB : η * B₂ ≤ 1 := by
    have h1 : η * (B₂ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp
      (le_of_lt (lt_of_lt_of_le hη_lt (min_le_right _ _)))
    nlinarith
  let D : ℕ → ℂ := fun n ↦ shiftDirichletCoeff (-t) n * (n : ℂ) ^ (((-t : ℝ) : ℂ) * I)
  let S : ℕ → ℂ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, D n
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp_half_le2 : (Real.exp 1) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (Real.exp 1) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htwo_neg_half : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 4 / 5 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 4)
      (Real.le_sqrt_of_sq_le (by norm_num : (5 / 4 : ℝ) ^ 2 ≤ 2))]
  have hS_bd : ∀ N : ℕ,
      ‖S N‖ ≤ K₁ * (N : ℝ) + K₂ * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((N : ℝ) + t)) ^ 2 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      rcases lt_or_ge N 20 with hN20 | hN20
      · have hsum_le : ‖S N‖ ≤ K₁ * (N : ℝ) := by
          calc ‖S N‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖D n‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Icc 1 N, K₁ := Finset.sum_le_sum fun n hn ↦ by
                have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
                have hn19 : (n : ℝ) ≤ 19 := by
                  exact_mod_cast le_trans (Finset.mem_Icc.mp hn).2 (by omega)
                have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
                have hDnorm : ‖D n‖ = ‖shiftDirichletCoeff (-t) n‖ := by
                  dsimp [D]; rw [norm_mul, ← Complex.ofReal_natCast,
                    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
                rw [hDnorm]
                exact (norm_shiftDirichletCoeff_le (-t) hn1).trans
                  ((Real.log_le_log hn_pos hn19).trans (le_max_left _ _))
            _ = K₁ * (N : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
        have hnn := mul_nonneg (mul_nonneg hK₂_pos.le
            (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 2 : ℝ)))
          (sq_nonneg (Real.log ((N : ℝ) + t)))
        linarith
      · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
        let M : ℕ := N / 2
        have hM_lt : M < N := Nat.div_lt_self (by omega) (by norm_num)
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
        have hsplit_Icc : S N = S M + ∑ n ∈ Finset.Ioc M N, D n := by
          dsimp [S]; rw [← Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
            rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)]
          congr 1; ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
        have hdyad := h (-t) (M : ℝ) (N : ℝ) (Real.exp 1)
          (by linarith) (by exact_mod_cast (by dsimp [M]; omega : 10 ≤ M))
          (by exact_mod_cast hM_lt) le_rfl (by
            rw [le_div_iff₀ (Real.exp_pos 1)]
            have he2 := mul_le_mul hexp_lt3.le hexp_lt3.le (Real.exp_pos 1).le (by norm_num)
            linarith [show (20 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN20])
        rw [Nat.floor_natCast, Nat.floor_natCast, abs_neg, abs_of_nonneg (by linarith),
          Real.log_exp] at hdyad
        have hM_le : (M : ℝ) ≤ (N : ℝ) / 2 := by
          have : ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by dsimp [M]; omega : 2 * M ≤ N)
          push_cast at this; linarith
        have hN_sub_M : (N : ℝ) - (M : ℝ) ≤ (N : ℝ) / 2 + 1 / 2 := by
          have : (N : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by dsimp [M]; omega : N ≤ 2 * M + 1)
          push_cast at this; linarith
        have htinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
        have hlog_Ne : (Real.log ((N : ℝ) / Real.exp 1 + t)) ^ 2 ≤
            (Real.log ((N : ℝ) + t)) ^ 2 := by
          have h1 : 1 ≤ (N : ℝ) / Real.exp 1 := (one_le_div (Real.exp_pos 1)).mpr
            (by linarith [show (20 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN20])
          have h2 := div_le_self hN_pos.le (by linarith [Real.exp_one_gt_d9] : 1 ≤ Real.exp 1)
          exact pow_le_pow_left₀ (Real.log_nonneg (by linarith))
            (Real.log_le_log (by linarith) (by linarith)) 2
        have hlog_N : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log ((N : ℝ) + t)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg hN_ge1)
            (Real.log_le_log hN_pos (by linarith : (N : ℝ) ≤ (N : ℝ) + t)) 2
        have hlog_M : (Real.log ((M : ℝ) + t)) ^ 2 ≤ (Real.log ((N : ℝ) + t)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ (M : ℝ) + t))
            (Real.log_le_log (by linarith)
              (by linarith [show (M : ℝ) ≤ (N : ℝ) by exact_mod_cast hM_lt.le] :
                (M : ℝ) + t ≤ (N : ℝ) + t)) 2
        have hrpow_M : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hM_pos.le hM_le (by norm_num)
            _ = (N : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-1 / 2 : ℝ) := by
                rw [Real.div_rpow hN_pos.le (by norm_num), div_eq_mul_inv,
                  ← Real.rpow_neg (by norm_num), show -(1 / 2 : ℝ) = -1 / 2 by ring]
            _ ≤ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
                rw [mul_comm (4 / 5 : ℝ)]; exact mul_le_mul_of_nonneg_left htwo_neg_half
                  (Real.rpow_nonneg hN_pos.le _)
        have hrpow_eN : ((N : ℝ) - (M : ℝ)) * (Real.exp 1 / (N : ℝ)) ^ (1 / 2 : ℝ) ≤
            2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          have hNM : (N : ℝ) - (M : ℝ) ≤ (N : ℝ) := by linarith
          have hhalf : (N : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]; norm_num
          calc ((N : ℝ) - (M : ℝ)) * (Real.exp 1 / (N : ℝ)) ^ (1 / 2 : ℝ)
              ≤ (N : ℝ) * ((Real.exp 1) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ)) := by
                  rw [Real.div_rpow (Real.exp_pos 1).le hN_pos.le, div_eq_mul_inv,
                    ← Real.rpow_neg hN_pos.le, show -(1 / 2 : ℝ) = -1 / 2 by ring]
                  exact mul_le_mul_of_nonneg_right hNM (by positivity)
            _ = (Real.exp 1) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← hhalf]; ring
            _ ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        have hrpow_Ne : ((N : ℝ) * Real.exp 1) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow hN_pos.le (Real.exp_pos 1).le, mul_comm ((N : ℝ) ^ (1 / 2 : ℝ))]
          gcongr
        have hlin_bd : ((N : ℝ) - (M : ℝ)) * (t⁻¹ + 1) + (N : ℝ) / Real.exp 1 ≤ 2 * (N : ℝ) := by
          have h1 := mul_le_mul hN_sub_M (by linarith : t⁻¹ + 1 ≤ 2)
            (by positivity) (by positivity)
          have h2 : (N : ℝ) / Real.exp 1 ≤ (N : ℝ) / 2 :=
            div_le_div_of_nonneg_left hN_pos.le (by norm_num) (by linarith [Real.exp_one_gt_d9])
          linarith [show (20 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN20]
        have hsub1 : ((N : ℝ) - (M : ℝ)) * ((Real.exp 1 / (N : ℝ)) ^ (1 / 2 : ℝ) *
            (Real.log ((N : ℝ) / Real.exp 1 + t)) ^ 2) ≤
            2 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((N : ℝ) + t)) ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul hrpow_eN hlog_Ne (sq_nonneg _) (by positivity)
        have hsub2 : ((N : ℝ) * Real.exp 1) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
            2 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((N : ℝ) + t)) ^ 2 := by gcongr
        have hmul_bd : ((N : ℝ) - (M : ℝ)) * (t⁻¹ + (Real.exp 1 / (N : ℝ)) ^ (1 / 2 : ℝ) *
            (Real.log ((N : ℝ) / Real.exp 1 + t)) ^ 2 + 1) + (N : ℝ) / Real.exp 1 +
            ((N : ℝ) * Real.exp 1) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
            2 * (N : ℝ) + 4 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((N : ℝ) + t)) ^ 2 := by
          linarith [show ((N : ℝ) - (M : ℝ)) * (t⁻¹ + (Real.exp 1 / (N : ℝ)) ^ (1 / 2 : ℝ) *
              (Real.log ((N : ℝ) / Real.exp 1 + t)) ^ 2 + 1) + (N : ℝ) / Real.exp 1 +
              ((N : ℝ) * Real.exp 1) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 =
            (((N : ℝ) - (M : ℝ)) * (t⁻¹ + 1) + (N : ℝ) / Real.exp 1) +
              ((N : ℝ) - (M : ℝ)) * ((Real.exp 1 / (N : ℝ)) ^ (1 / 2 : ℝ) *
                (Real.log ((N : ℝ) / Real.exp 1 + t)) ^ 2) +
              ((N : ℝ) * Real.exp 1) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 from by ring]
        have hdyad_bd : ‖∑ n ∈ Finset.Ioc M N, D n‖ ≤
            2 * C * (N : ℝ) + 4 * C * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((N : ℝ) + t)) ^ 2 :=
          (hdyad.trans (mul_le_mul_of_nonneg_left hmul_bd hC.le)).trans_eq (by ring)
        have hSM_bd : ‖S M‖ ≤ (K₁ / 2) * (N : ℝ) +
            ((4 / 5 : ℝ) * K₂) * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((N : ℝ) + t)) ^ 2 := by
          have h1 : K₁ * (M : ℝ) + K₂ * (M : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((M : ℝ) + t)) ^ 2 ≤
              K₁ * ((N : ℝ) / 2) +
                K₂ * ((4 / 5 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (Real.log ((N : ℝ) + t)) ^ 2 := by
            gcongr
          exact ((ih M hM_lt).trans h1).trans_eq (by ring)
        have hK₁_ge : 2 * C ≤ K₁ / 2 := by linarith [le_max_right (Real.log 19) (4 * C)]
        have hK₂_eq : (4 / 5 : ℝ) * K₂ + 4 * C = K₂ := by dsimp [K₂]; ring
        have hcomb : ‖S N‖ ≤ (K₁ / 2 + 2 * C) * (N : ℝ) +
            ((4 / 5 : ℝ) * K₂ + 4 * C) * (N : ℝ) ^ (1 / 2 : ℝ) *
              (Real.log ((N : ℝ) + t)) ^ 2 := by
          rw [hsplit_Icc]; linarith [norm_add_le (S M) (∑ n ∈ Finset.Ioc M N, D n)]
        exact hcomb.trans (by rw [hK₂_eq]; gcongr; linarith)
  let s : ℂ := (1 + η : ℂ) + (t : ℂ) * I
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hζ_prop := riemannZeta_one_add_real_and_ge_inv hη0
  have heq_shift : shiftZetaMeromorphic (-t) s =
      logDeriv riemannZeta s * riemannZeta (1 + (η : ℂ)) := by
    rw [shiftZetaMeromorphic_def]; congr 2; dsimp [s]; push_cast; ring
  have hhas : HasSum (LSeries.term (shiftDirichletCoeff (-t)) s)
      (logDeriv riemannZeta s * riemannZeta (1 + (η : ℂ))) := by
    rw [← heq_shift, ← LSeries_shiftDirichletCoeff_eq (-t) hs_re, LSeries]
    exact (LSeriesSummable_shiftDirichletCoeff (-t) hs_re).hasSum
  let K_top : ℝ := K₁ + K₂ * (128 + 2 * (Real.log (T' + 1)) ^ 2)
  have hprod_le := abel_limit_of_partial_sum (D := D)
    (f := LSeries.term (shiftDirichletCoeff (-t)) s) (α := 1 + η) (decay := η) hη0
    (L_val := logDeriv riemannZeta s * riemannZeta (1 + (η : ℂ)))
    (K_top := K_top) (B_lim := (K₁ + 1) * (riemannZeta (1 + (η : ℂ))).re)
    (by simp)
    (fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs_eq : -s = (((-t : ℝ) : ℂ) * I) + ((-(1 + η) : ℝ) : ℂ) := by
        dsimp [s]; push_cast; ring
      rw [LSeries.term_of_ne_zero (by omega), div_eq_mul_inv, ← Complex.cpow_neg, hs_eq,
        Complex.cpow_add _ _ hn_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
      dsimp [D]; ring)
    hhas
    (fun N hN ↦ by
      have hN_pos : (0 : ℝ) < N := by positivity
      have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
      have hsq := log_add_sq_le_of_le (by omega : 1 ≤ N) (by linarith) htT'
      have h1 : (N : ℝ) * (N : ℝ) ^ (-(1 + η)) = (N : ℝ) ^ (-η) := by
        conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; ring_nf
      have h2 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 + η)) =
          (N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ) ^ (-η) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
      have h3 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 + η)) =
          (N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (-η) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
      have hle1 : (N : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
      have hle2 : (N : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
      have hNη : 0 ≤ (N : ℝ) ^ (-η) := Real.rpow_nonneg hN_pos.le _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
      calc ‖S N‖ * (N : ℝ) ^ (-(1 + η))
          ≤ (K₁ * (N : ℝ) + K₂ * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((N : ℝ) + t)) ^ 2) *
              (N : ℝ) ^ (-(1 + η)) :=
            mul_le_mul_of_nonneg_right (hS_bd N) (Real.rpow_nonneg hN_pos.le _)
        _ ≤ (K₁ * (N : ℝ) + K₂ * (N : ℝ) ^ (1 / 2 : ℝ) *
              (128 * (N : ℝ) ^ (1 / 4 : ℝ) + 2 * (Real.log (T' + 1)) ^ 2)) *
              (N : ℝ) ^ (-(1 + η)) := by
            have : 0 ≤ K₂ * (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
            gcongr
        _ = K₁ * ((N : ℝ) * (N : ℝ) ^ (-(1 + η))) +
              K₂ * (128 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
                (N : ℝ) ^ (-(1 + η))) + 2 * (Real.log (T' + 1)) ^ 2 *
                  ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 + η)))) := by
            ring
        _ ≤ K₁ * (N : ℝ) ^ (-η) + K₂ * (128 * (1 * (N : ℝ) ^ (-η)) +
              2 * (Real.log (T' + 1)) ^ 2 * (1 * (N : ℝ) ^ (-η))) := by
            rw [h1, h2, h3]; gcongr
        _ = K_top * (N : ℝ) ^ (-η) := by dsimp [K_top]; ring)
    (fun N hN ↦ by
      have hdiff_nn : ∀ k : ℕ, 1 ≤ k →
          0 ≤ (k : ℝ) ^ (-(1 + η)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 + η)) := fun k hk ↦
        le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (rpow_neg_sub_succ_bounds (by linarith : 0 < 1 + η) hk).1
      have hterm_bd : ∀ k ∈ Finset.Icc 1 (N - 1),
          ‖S k * ((((k : ℝ) ^ (-(1 + η)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 + η)) : ℝ) : ℂ))‖ ≤
            K₁ * ((k : ℝ) * ((k : ℝ) ^ (-(1 + η)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 + η)))) +
            (3 / 2 : ℝ) * K₂ * ((k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2) :=
        fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
        have hk_pos : (0 : ℝ) < k := by linarith
        have hmv := rpow_neg_sub_succ_bounds (by linarith : 0 < 1 + η) hk1
        have hdiff_le : (k : ℝ) ^ (-(1 + η)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 + η)) ≤
            (3 / 2 : ℝ) * (k : ℝ) ^ (-2 : ℝ) :=
          hmv.2.trans (mul_le_mul (by linarith)
            (Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith))
            (Real.rpow_nonneg hk_pos.le _) (by norm_num))
        have hrpow_mul : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-2 : ℝ) = (k : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdiff_nn k hk1)]
        have hstep1 : ‖S k‖ * ((k : ℝ) ^ (-(1 + η)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 + η))) ≤
            K₁ * ((k : ℝ) * ((k : ℝ) ^ (-(1 + η)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 + η)))) +
              K₂ * (k : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 *
                ((3 / 2 : ℝ) * (k : ℝ) ^ (-2 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right (hS_bd k) (hdiff_nn k hk1)
          have h2 : 0 ≤ K₂ * (k : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 := by
            positivity
          nlinarith
        exact hstep1.trans_eq (by rw [← hrpow_mul]; ring)
      have htel_lin := (sum_Icc_mul_rpow_neg_sub_succ_le (1 + η) (N - 1)).trans
        (hζ_prop.2.2.2 (N - 1))
      have hlog_sum : ∑ k ∈ Finset.Icc 1 (N - 1),
          (k : ℝ) ^ (-3 / 2 : ℝ) * (Real.log ((k : ℝ) + t)) ^ 2 ≤
            (Real.log (1 + T')) ^ 2 + 512 + 4 * (Real.log (T' + 1)) ^ 2 := by
        have hsplit1 : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit1, Finset.sum_insert (by simp)]
        have h1_bd : (1 : ℝ) ^ (-3 / 2 : ℝ) * (Real.log ((1 : ℝ) + t)) ^ 2 ≤
            (Real.log (1 + T')) ^ 2 := by
          rw [Real.one_rpow, one_mul]
          exact pow_le_pow_left₀ (Real.log_nonneg (by linarith))
            (Real.log_le_log (by linarith) (by linarith)) 2
        linarith [sum_Icc_two_rpow_neg_three_halves_mul_log_sq_le ht1 htT' (N - 1)]
      have hB₂_le : B₂ ≤ (riemannZeta (1 + (η : ℂ))).re :=
        ((inv_eq_one_div η ▸ (le_div_iff₀ hη0).mpr (by linarith)) : B₂ ≤ η⁻¹).trans hζ_prop.2.1
      have hsum_le : ∑ k ∈ Finset.Icc 1 (N - 1),
          ‖S k * ((((k : ℝ) ^ (-(1 + η)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 + η)) : ℝ) : ℂ))‖ ≤
            K₁ * (riemannZeta (1 + (η : ℂ))).re + B₂ := by
        refine (Finset.sum_le_sum hterm_bd).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hK2 : 0 ≤ (3 / 2 : ℝ) * K₂ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hlog_sum hK2
        have hlin := mul_le_mul_of_nonneg_left htel_lin hK₁_pos.le
        dsimp [B₂]; linarith
      exact (norm_sum_le _ _).trans (hsum_le.trans (by linarith)))
  rw [norm_mul, hζ_prop.2.2.1] at hprod_le
  exact le_of_mul_le_mul_right hprod_le (lt_of_lt_of_le (inv_pos.mpr hη0) hζ_prop.2.1)

end Papers.arxiv_2405_11084

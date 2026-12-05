/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2401_14108.LyapunovSchmidt
public import Papers.arxiv_2401_14108.PlanarCubic

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Shared Resonance Helpers and Theorem 2

This module provides shared simple-resonance profile estimates and lattice-lifting lemmas together
with Theorem 2 (`\label{Th2}`, `\eqref{eqScala}`–`\eqref{eqR11a}`) of Section 3
in `arXiv:2401.14108v1`: existence and $O(|\varepsilon|^{2/3})$ `pairMode` asymptotics of
$O(|\varepsilon|^{1/3})$ periodic travelling-wave and lattice solutions when
$(\mu_{k_0}, \nu_{k_0}) \ne (0, 0)$.

## Main declarations

* `upsilon_ne_zero`, `coeff_ne_zero_iff`,
  `pairMode_zero_eq_zero`, `norm_pairModeReal_sub_le`,
  `norm_pairModeReal_le`, `norm_pairModeReal_ge`,
  `exists_lyapunovSchmidtU2_linear_expansion`,
  `lattice_of_resFullOp`,
  `exists_analytic_branch_of_rescaled_jet`: shared simple-resonance estimates, solution lifters,
  and analytic blow-up implicit-function upgrade.
* `theorem_two`, `theorem_two_smooth_branch`: Theorem 2 (`\label{Th2}`,
  `\eqref{eqScala}`–`\eqref{eqR11a}`) in cube-root parameter `ε` and smooth rescaled parameter
  `s` with `ε = s ^ 3`.

## Source correspondence

* `P3.tex` (`arXiv:2401.14108v1`):
  * Theorem 2 (`\label{Th2}`, `\eqref{eqScala}`–`\eqref{eqR11a}`, lines 661–691):
    `theorem_two`, `theorem_two_smooth_branch`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108

section SharedHelpers

/-- The parameter $\upsilon = 2(1 - \delta_{2k_0}) / \delta_{2k_0}$ is nonzero under `(R)`. -/
theorem upsilon_ne_zero {la ω p : ℝ} {k₀ : ℤ} (hR : IsSimpleResonance la ω p k₀) :
    2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀) ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero hR.one_sub_resMultiplier_two_mul_ne_zero)
    hR.resMultiplier_two_mul_ne_zero

private theorem rpow_two_thirds_eq_abs_sq_realCbrt (ε : ℝ) :
    |realCbrt ε| ^ 2 = |ε| ^ ((2 : ℝ) / 3) := by
  rw [abs_realCbrt, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg ε)]
  norm_num

/-- Equivalence between `PeriodicWiener.coeff h k₀ ≠ 0` and `(muCoeff h k₀, nuCoeff h k₀) ≠ (0, 0)`.
-/
theorem coeff_ne_zero_iff {m : ℕ} (h : PeriodicWiener m) (k₀ : ℤ) :
    PeriodicWiener.coeff h k₀ ≠ 0 ↔ (muCoeff h k₀, nuCoeff h k₀) ≠ (0, 0) := by
  rw [ne_eq, ne_eq, coeff_eq_zero_iff_muCoeff_nuCoeff, Prod.ext_iff]

/-- Zero coefficient gives the zero `pairMode`. -/
theorem pairMode_zero_eq_zero (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    PeriodicWiener.pairMode 2 k₀ hk₀ 0 = 0 :=
  PeriodicWiener.ext_coeff fun k ↦ by
    rw [PeriodicWiener.coeff_pairMode, PeriodicWiener.coeff_zero]
    split_ifs <;> simp

/-- Lipschitz norm bound for real `pairMode` in `PeriodicWiener 2`. -/
theorem norm_pairModeReal_sub_le (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (w v : ℝ × ℝ) :
    ‖PeriodicWiener.pairMode 2 k₀ hk₀ ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I) -
        PeriodicWiener.pairMode 2 k₀ hk₀ ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I)‖ ≤
      4 * ((k₀ : ℝ) ^ 2 + 1) * ‖w - v‖ := by
  let U := PeriodicWiener.pairMode 2 k₀ hk₀
    (((w.1 - v.1 : ℝ) : ℂ) + ((w.2 - v.2 : ℝ) : ℂ) * Complex.I)
  have hsub : PeriodicWiener.pairMode 2 k₀ hk₀ ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I) -
      PeriodicWiener.pairMode 2 k₀ hk₀ ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I) = U := by
    refine PeriodicWiener.ext_coeff fun k ↦ ?_
    rw [PeriodicWiener.coeff_sub, PeriodicWiener.coeff_pairMode, PeriodicWiener.coeff_pairMode,
      PeriodicWiener.coeff_pairMode]
    split_ifs <;> simp [star_sub] <;> ring
  rw [hsub, PeriodicWiener.norm_def, tsum_eq_sum (s := {k₀, -k₀})]
  · have hne : k₀ ≠ -k₀ := fun h ↦ hk₀ (by omega)
    rw [Finset.sum_pair hne, PeriodicWiener.coeff_pairMode, PeriodicWiener.coeff_pairMode,
      wienerWeight_neg]
    simp only [↓reduceIte, hne.symm, norm_star]
    have hc : ‖((w.1 - v.1 : ℝ) : ℂ) + ((w.2 - v.2 : ℝ) : ℂ) * Complex.I‖ ≤ 2 * ‖w - v‖ := by
      have h1 : ‖((w.1 - v.1 : ℝ) : ℂ)‖ ≤ ‖w - v‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact norm_fst_le (w - v)
      have h2 : ‖((w.2 - v.2 : ℝ) : ℂ) * Complex.I‖ ≤ ‖w - v‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact norm_snd_le (w - v)
      linarith [norm_add_le ((w.1 - v.1 : ℝ) : ℂ) (((w.2 - v.2 : ℝ) : ℂ) * Complex.I)]
    have hw_eq : wienerWeight 2 k₀ = (k₀ : ℝ) ^ 2 := by
      rw [wienerWeight_of_ne_zero 2 hk₀]
      have habs : (k₀.natAbs : ℝ) = |(k₀ : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs, sq_abs]
    rw [hw_eq]
    have hkpos : 0 ≤ (k₀ : ℝ) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (w - v)]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [PeriodicWiener.coeff_pairMode, ite_eq_right_iff.mpr fun h ↦ absurd h hk.1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk.2, norm_zero, mul_zero]

/-- Linear norm bound for real `pairMode` in `PeriodicWiener 2`. -/
theorem norm_pairModeReal_le (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (w : ℝ × ℝ) :
    ‖PeriodicWiener.pairMode 2 k₀ hk₀ ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)‖ ≤
      4 * ((k₀ : ℝ) ^ 2 + 1) * ‖w‖ := by
  have hsub := norm_pairModeReal_sub_le k₀ hk₀ w (0, 0)
  have hz : PeriodicWiener.pairMode 2 k₀ hk₀ 0 = 0 := pairMode_zero_eq_zero k₀ hk₀
  have h00 : w - (0, 0) = w := Prod.ext (sub_zero w.1) (sub_zero w.2)
  simpa [hz, h00] using hsub

/-- Lower norm bound recovering the planar coordinates `w` from `pairMode`. -/
theorem norm_pairModeReal_ge (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (w : ℝ × ℝ) :
    ‖w‖ ≤ ‖PeriodicWiener.pairMode 2 k₀ hk₀ ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)‖ := by
  let U := PeriodicWiener.pairMode 2 k₀ hk₀ ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)
  have hcoeff : PeriodicWiener.coeff U k₀ = (w.1 : ℂ) + (w.2 : ℂ) * Complex.I := by simp [U]
  have hn := PeriodicWiener.norm_coeff_le U k₀
  rw [hcoeff] at hn
  have hre : |w.1| ≤ ‖(w.1 : ℂ) + (w.2 : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)
  have him : |w.2| ≤ ‖(w.1 : ℂ) + (w.2 : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_im_le_norm ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (max_le hre him).trans hn

/-- First-order expansion of `lyapunovSchmidtU2`: `U₂(w, ε) = ε • resRightInvCLM hR h +
O(‖w‖^2 + |ε| (‖w‖ + |ε|))` near `((0, 0), 0)`. -/
theorem exists_lyapunovSchmidtU2_linear_expansion (γ la ω p : ℝ) {k₀ : ℤ}
    (h : PeriodicWiener 0) (hR : IsSimpleResonance la ω p k₀) :
    ∃ C > 0, ∀ᶠ p_arg : (ℝ × ℝ) × ℝ in 𝓝 ((0, 0), 0),
      ‖(lyapunovSchmidtU2 γ la ω p h hR p_arg).1 - p_arg.2 • resRightInvCLM hR h‖ ≤
        C * (‖p_arg.1‖ ^ 2 + |p_arg.2| * (‖p_arg.1‖ + |p_arg.2|)) := by
  obtain ⟨C₀, hC₀, hev₀⟩ := exists_lyapunovSchmidtU2_eps_zero_bound γ la ω p h hR
  obtain ⟨C₁, hC₁, hev₁⟩ := exists_lyapunovSchmidtU2_sub_eps_zero_bound γ la ω p h hR
  have hev₀' := (continuous_fst.tendsto ((0, 0), (0 : ℝ))).eventually hev₀
  let Kq : ℝ := ‖resRightInvCLM hR‖ * ‖quadLinear 0 la ω p‖
  let K₁ : ℝ := 4 * ((k₀ : ℝ) ^ 2 + 1)
  let C : ℝ := Kq * 4 * K₁ ^ 2 + C₀ + C₁ + 1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hev₀', hev₁, Metric.ball_mem_nhds (0 : (ℝ × ℝ) × ℝ) zero_lt_one] with
    p_arg h0 h1 hb
  have hp_lt : ‖p_arg‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
  have hw1 : ‖p_arg.1‖ ≤ 1 := (norm_fst_le p_arg).trans hp_lt.le
  let U₁ := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
    ((p_arg.1.1 : ℂ) + (p_arg.1.2 : ℂ) * Complex.I)
  have hU₁ : ‖U₁‖ ≤ K₁ * ‖p_arg.1‖ := norm_pairModeReal_le k₀ hR.k₀_ne_zero p_arg.1
  have hW₂ : ‖resRightInvCLM hR (resQuadOp la ω p U₁)‖ ≤ Kq * 4 * K₁ ^ 2 * ‖p_arg.1‖ ^ 2 := by
    rw [resQuadOp_def]
    have hlin := (resRightInvCLM hR).le_opNorm
      (quadLinear 0 la ω p (PeriodicWiener.mulWeighted U₁ U₁))
    have hq := (quadLinear 0 la ω p).le_opNorm (PeriodicWiener.mulWeighted U₁ U₁)
    have hmul := PeriodicWiener.norm_mulWeighted_le U₁ U₁
    have h1 : ‖U₁‖ ^ 2 ≤ K₁ ^ 2 * ‖p_arg.1‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hU₁ 2
      linarith [show (K₁ * ‖p_arg.1‖) ^ 2 = K₁ ^ 2 * ‖p_arg.1‖ ^ 2 by ring]
    calc
      ‖resRightInvCLM hR (quadLinear 0 la ω p (PeriodicWiener.mulWeighted U₁ U₁))‖
          ≤ ‖resRightInvCLM hR‖ * (‖quadLinear 0 la ω p‖ * ‖PeriodicWiener.mulWeighted U₁ U₁‖) :=
            hlin.trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
      _ ≤ ‖resRightInvCLM hR‖ * (‖quadLinear 0 la ω p‖ * (4 * ‖U₁‖ * ‖U₁‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hmul) (norm_nonneg _))
              (norm_nonneg _)
      _ = Kq * 4 * ‖U₁‖ ^ 2 := by dsimp only [Kq]; ring
      _ ≤ Kq * 4 * (K₁ ^ 2 * ‖p_arg.1‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Kq * 4 * K₁ ^ 2 * ‖p_arg.1‖ ^ 2 := by ring
  have hu₀ : ‖(lyapunovSchmidtU2 γ la ω p h hR (p_arg.1, 0)).1‖ ≤
      (Kq * 4 * K₁ ^ 2 + C₀) * ‖p_arg.1‖ ^ 2 := by
    have htri := norm_add_le
      ((lyapunovSchmidtU2 γ la ω p h hR (p_arg.1, 0)).1 - resRightInvCLM hR (resQuadOp la ω p U₁))
      (resRightInvCLM hR (resQuadOp la ω p U₁))
    rw [sub_add_cancel] at htri
    have hw3 : ‖p_arg.1‖ ^ 3 ≤ ‖p_arg.1‖ ^ 2 := by
      have : ‖p_arg.1‖ ^ 3 = ‖p_arg.1‖ ^ 2 * ‖p_arg.1‖ := by ring
      rw [this]; exact (mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)).trans_eq (mul_one _)
    nlinarith [h0, hW₂, htri, hC₀.le]
  have hsplit : (lyapunovSchmidtU2 γ la ω p h hR p_arg).1 - p_arg.2 • resRightInvCLM hR h =
      ((lyapunovSchmidtU2 γ la ω p h hR p_arg).1 -
        (lyapunovSchmidtU2 γ la ω p h hR (p_arg.1, 0)).1 - p_arg.2 • resRightInvCLM hR h) +
      (lyapunovSchmidtU2 γ la ω p h hR (p_arg.1, 0)).1 := by abel
  rw [hsplit]
  have htri := norm_add_le
    ((lyapunovSchmidtU2 γ la ω p h hR p_arg).1 -
      (lyapunovSchmidtU2 γ la ω p h hR (p_arg.1, 0)).1 - p_arg.2 • resRightInvCLM hR h)
    (lyapunovSchmidtU2 γ la ω p h hR (p_arg.1, 0)).1
  have hsum_le : C₁ * |p_arg.2| * (‖p_arg.1‖ + |p_arg.2|) +
      (Kq * 4 * K₁ ^ 2 + C₀) * ‖p_arg.1‖ ^ 2 ≤
      C * (‖p_arg.1‖ ^ 2 + |p_arg.2| * (‖p_arg.1‖ + |p_arg.2|)) := by
    have h1n : 0 ≤ ‖p_arg.1‖ ^ 2 := sq_nonneg _
    have h2n : 0 ≤ |p_arg.2| * (‖p_arg.1‖ + |p_arg.2|) :=
      mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))
    dsimp only [C]
    nlinarith [hC₀.le, hC₁.le, show 0 ≤ Kq * 4 * K₁ ^ 2 by positivity]
  linarith [htri, h1, hu₀, hsum_le]

/-- Lift a root of `resFullOp` to both `IsTravellingWaveSolution` and `IsLatticeSolution`. -/
theorem lattice_of_resFullOp {γ la ω p : ℝ} {k₀ : ℤ} {h : PeriodicWiener 0}
    (hR : IsSimpleResonance la ω p k₀) {U : PeriodicWiener 2} {ε : ℝ}
    (hsol : resFullOp γ la ω p h U ε = 0) :
    IsTravellingWaveSolution (ε * γ) la ω p (ε • h) U ∧
      IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U (ω * t + p * n)) := by
  have htw := (resFullOp_eq_zero_iff_isTravellingWaveSolution γ la ω p h U ε).mp hsol
  refine ⟨htw, (isTravellingWaveODE_iff_isLatticeSolution (ε * γ) la ω p hR.omega_ne_zero
    (ε • h) U).mp ?_⟩
  rw [isTravellingWaveODE_def]
  exact ⟨U.contDiff_two, (isTravellingWaveSolution_iff (ε * γ) la ω p (ε • h) U).mp htw⟩

private def divFstTerm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (M : (ℝ × E) [×(n + 1)]→L[ℝ] G) : (ℝ × E) [×n]→L[ℝ] G :=
  ∑ i : Fin (n + 1),
    (M.curryMid i ((1 : ℝ), (0 : E))).compContinuousLinearMap fun j : Fin n ↦
      if i.succAbove j < i then
        (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
      else ContinuousLinearMap.id ℝ (ℝ × E)

private theorem norm_divFstTerm_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (M : (ℝ × E) [×(n + 1)]→L[ℝ] G) :
    ‖divFstTerm M‖ ≤ (n + 1 : ℝ) * ‖M‖ := by
  have hproj : ‖(0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      simp [Prod.norm_def, norm_nonneg]
  have hid : ‖ContinuousLinearMap.id ℝ (ℝ × E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have he1 : ‖((1 : ℝ), (0 : E))‖ ≤ 1 := by simp [Prod.norm_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin (n + 1),
      ‖(M.curryMid i ((1 : ℝ), (0 : E))).compContinuousLinearMap (fun j : Fin n ↦
        if i.succAbove j < i then
          (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
        else ContinuousLinearMap.id ℝ (ℝ × E))‖ ≤ ‖M‖ := fun i ↦ by
    have hprod : (∏ j : Fin n, ‖if i.succAbove j < i then
        (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
      else ContinuousLinearMap.id ℝ (ℝ × E)‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        fun _ _ ↦ by split_ifs <;> assumption
    have hcm : ‖M.curryMid i ((1 : ℝ), (0 : E))‖ ≤ ‖M‖ := by
      calc ‖M.curryMid i ((1 : ℝ), (0 : E))‖
          ≤ ‖M.curryMid i‖ * ‖((1 : ℝ), (0 : E))‖ := (M.curryMid i).le_opNorm _
        _ = ‖M‖ * ‖((1 : ℝ), (0 : E))‖ := by rw [M.norm_curryMid i]
        _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left he1 (norm_nonneg _)
        _ = ‖M‖ := mul_one _
    exact ((M.curryMid i _).norm_compContinuousLinearMap_le _).trans
      ((mul_le_mul hcm hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_one _))
  calc (∑ i : Fin (n + 1), _) ≤ ∑ _i : Fin (n + 1), ‖M‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n + 1 : ℝ) * ‖M‖ := by simp [Nat.cast_add, Nat.cast_one]

private theorem smul_divFstTerm_apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (M : (ℝ × E) [×(n + 1)]→L[ℝ] G) (s : ℝ) (u : E) :
    s • divFstTerm M (fun _ ↦ (s, u)) =
      M (fun _ ↦ (s, u)) - M (fun _ ↦ (0, u)) := by
  let x : ℝ × E := (s, u)
  let y : ℝ × E := (0, u)
  let tup : ℕ → Fin (n + 1) → ℝ × E := fun k r ↦ if r.1 < k then y else x
  have ht0 : tup 0 = fun _ ↦ x := funext fun r ↦ by simp [tup]
  have htn : tup (n + 1) = fun _ ↦ y := funext fun r ↦ by simp [tup, r.2]
  have hstep : ∀ i : Fin (n + 1),
      s • ((M.curryMid i ((1 : ℝ), (0 : E))).compContinuousLinearMap (fun j : Fin n ↦
        if i.succAbove j < i then
          (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
        else ContinuousLinearMap.id ℝ (ℝ × E))) (fun _ ↦ x) =
      M (tup i.1) - M (tup (i.1 + 1)) := fun i ↦ by
    let m : Fin n → ℝ × E := fun j ↦ if i.succAbove j < i then y else x
    have hm_eq : (fun j : Fin n ↦ (if i.succAbove j < i then
        (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
      else ContinuousLinearMap.id ℝ (ℝ × E)) x) = m := funext fun j ↦ by
      dsimp only [m]; split_ifs <;> simp [x, y]
    have hins_x : i.insertNth x m = tup i.1 := funext fun r ↦ by
      by_cases hr : r = i
      · subst hr; simp [tup]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
        simp [m, tup]
    have hins_y : i.insertNth y m = tup (i.1 + 1) := funext fun r ↦ by
      by_cases hr : r = i
      · subst hr; simp [tup]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
        have hne : (i.succAbove j).1 ≠ i.1 := Fin.val_ne_of_ne (Fin.succAbove_ne i j)
        have hiff : (i.succAbove j).1 < i.1 + 1 ↔ (i.succAbove j).1 < i.1 := by omega
        simp [m, tup, hiff]
    have hxy : x - y = s • ((1 : ℝ), (0 : E)) := by ext <;> simp [x, y]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hm_eq,
      ← smul_apply, ← (M.curryMid i).map_smul, ← hxy,
      (M.curryMid i).map_sub, sub_apply,
      M.curryMid_apply, M.curryMid_apply, hins_x, hins_y]
  rw [divFstTerm, sum_apply, Finset.smul_sum]
  calc (∑ i : Fin (n + 1), _)
      = ∑ i : Fin (n + 1), (M (tup i.1) - M (tup (i.1 + 1))) :=
        Finset.sum_congr rfl fun i _ ↦ hstep i
    _ = ∑ k ∈ Finset.range (n + 1), (M (tup k) - M (tup (k + 1))) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ M (tup k) - M (tup (k + 1))) (n + 1)
    _ = M (tup 0) - M (tup (n + 1)) := Finset.sum_range_sub' (fun k ↦ M (tup k)) (n + 1)
    _ = M (fun _ ↦ x) - M (fun _ ↦ y) := by rw [ht0, htn]

private theorem analyticAt_div_fst {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {f : ℝ × E → G} {w₀ : E}
    (hf : AnalyticAt ℝ f (0, w₀)) (hf0 : ∀ᶠ v in 𝓝 w₀, f (0, v) = 0) :
    ∃ g : ℝ × E → G, AnalyticAt ℝ g (0, w₀) ∧
      ∀ᶠ z : ℝ × E in 𝓝 (0, w₀), f z = z.1 • g z := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries ℝ (ℝ × E) G := fun n ↦ divFstTerm (p (n + 1))
  have hrad : p.radius ≤ q.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun ρ hρ0 hρ ↦ ?_
    obtain ⟨a, ⟨ha0, ha1⟩, C, _, hp_bd⟩ := p.norm_mul_pow_le_mul_pow_of_lt_radius hρ
    have hρ_pos : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr hρ0
    have ha_norm : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha0.le]
    have hsum : Summable fun n : ℕ ↦
        (C * a / (ρ : ℝ)) * ((n : ℝ) ^ 1 * a ^ n + (n : ℝ) ^ 0 * a ^ n) :=
      ((summable_pow_mul_geometric_of_norm_lt_one 1 ha_norm).add
        (summable_pow_mul_geometric_of_norm_lt_one 0 ha_norm)).mul_left _
    refine q.le_radius_of_summable_norm (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ ?_) hsum)
    have hqn : ‖q n‖ ≤ (n + 1 : ℝ) * ‖p (n + 1)‖ := norm_divFstTerm_le (p (n + 1))
    have hpn : ‖p (n + 1)‖ * (ρ : ℝ) ^ n ≤ (C * a / (ρ : ℝ)) * a ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ_pos]
      calc ‖p (n + 1)‖ * (ρ : ℝ) ^ n * (ρ : ℝ)
          = ‖p (n + 1)‖ * (ρ : ℝ) ^ (n + 1) := by ring
        _ ≤ C * a ^ (n + 1) := hp_bd (n + 1)
        _ = C * a * a ^ n := by ring
    calc ‖q n‖ * (ρ : ℝ) ^ n ≤ ((n + 1 : ℝ) * ‖p (n + 1)‖) * (ρ : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hqn (by positivity)
      _ = (n + 1 : ℝ) * (‖p (n + 1)‖ * (ρ : ℝ) ^ n) := by ring
      _ ≤ (n + 1 : ℝ) * ((C * a / (ρ : ℝ)) * a ^ n) :=
          mul_le_mul_of_nonneg_left hpn (by positivity)
      _ = (C * a / (ρ : ℝ)) * ((n : ℝ) ^ 1 * a ^ n + (n : ℝ) ^ 0 * a ^ n) := by ring
  have hq_pos : 0 < q.radius := hp.r_pos.trans_le (hp.r_le.trans hrad)
  have hq_ball : HasFPowerSeriesOnBall q.sum q 0 q.radius := q.hasFPowerSeriesOnBall hq_pos
  let subMap : ℝ × E → ℝ × E := fun z ↦ z - (0, w₀)
  let g : ℝ × E → G := q.sum ∘ subMap
  have hg_an : AnalyticAt ℝ g (0, w₀) := by
    have h0 : AnalyticAt ℝ q.sum (subMap (0, w₀)) := by simpa [subMap] using hq_ball.analyticAt
    exact h0.comp (analyticAt_id.sub analyticAt_const)
  refine ⟨g, hg_an, ?_⟩
  have hsub_tend : Tendsto subMap (𝓝 (0, w₀)) (𝓝 (0 : ℝ × E)) := by
    have hcont : Continuous subMap := by dsimp [subMap]; fun_prop
    simpa [subMap] using (hcont.continuousAt (x := ((0 : ℝ), w₀))).tendsto
  have heball : ∀ᶠ z : ℝ × E in 𝓝 (0, w₀), subMap z ∈ Metric.eball (0 : ℝ × E) r :=
    hsub_tend.eventually (Metric.eball_mem_nhds 0 hp.r_pos)
  filter_upwards [heball, continuous_snd.continuousAt.eventually hf0] with ⟨s, v⟩ hball hfv
  let x : ℝ × E := (s, v - w₀)
  let y : ℝ × E := (0, v - w₀)
  have hx_eq : subMap (s, v) = x := by ext <;> simp [subMap, x]
  have hx_r : x ∈ Metric.eball (0 : ℝ × E) r := hx_eq ▸ hball
  have hy_r : y ∈ Metric.eball (0 : ℝ × E) r := by
    rw [Metric.mem_eball, edist_zero_right] at hx_r ⊢
    refine lt_of_le_of_lt ?_ hx_r
    rw [eNorm_le_iff_norm_le]
    simp [x, y, Prod.norm_def]
  have hx_q : x ∈ Metric.eball (0 : ℝ × E) q.radius :=
    Metric.eball_subset_eball (hp.r_le.trans hrad) hx_r
  have hsum_x : HasSum (fun n ↦ p n (fun _ ↦ x)) (f (s, v)) := by
    simpa [x] using hp.hasSum hx_r
  have hsum_y : HasSum (fun n ↦ p n (fun _ ↦ y)) 0 := by
    simpa [y, hfv] using hp.hasSum hy_r
  have hsub := hsum_x.sub hsum_y
  rw [sub_zero] at hsub
  have h0_eq : p 0 (fun _ ↦ x) - p 0 (fun _ ↦ y) = 0 := by
    rw [Subsingleton.elim (fun _ : Fin 0 ↦ x) (fun _ : Fin 0 ↦ y), sub_self]
  have hshift := (hasSum_nat_add_iff' 1).mpr hsub
  rw [Finset.sum_range_one, h0_eq, sub_zero] at hshift
  have hq_sum := (hq_ball.hasSum hx_q).const_smul s
  rw [zero_add] at hq_sum
  have hterm_eq : (fun n ↦ s • q n (fun _ ↦ x)) =
      fun n ↦ p (n + 1) (fun _ ↦ x) - p (n + 1) (fun _ ↦ y) :=
    funext fun n ↦ smul_divFstTerm_apply (p (n + 1)) s (v - w₀)
  have hxg : q.sum x = g (s, v) := congrArg q.sum hx_eq.symm
  rw [hterm_eq, hxg] at hq_sum
  exact hshift.unique hq_sum

private theorem analyticAt_div_fst_pow {R : ℝ × (ℝ × ℝ) → ℝ × ℝ} {w₀ : ℝ × ℝ} {C : ℝ}
    (hC : 0 ≤ C) :
    ∀ (k : ℕ) {R' : ℝ × (ℝ × ℝ) → ℝ × ℝ}, AnalyticAt ℝ R' (0, w₀) →
      (∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, w₀), ‖R' z‖ ≤ C * |z.1| ^ (k + 1)) →
      ∃ Q : ℝ × (ℝ × ℝ) → ℝ × ℝ, AnalyticAt ℝ Q (0, w₀) ∧
        (∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, w₀), R' z = z.1 ^ k • Q z ∧ ‖Q z‖ ≤ C * |z.1|)
  | 0, R', hR', hbd => ⟨R', hR', hbd.mono fun z hz ↦ ⟨by simp, by simpa using hz⟩⟩
  | k + 1, R', hR', hbd => by
    have hf0 : ∀ᶠ v : ℝ × ℝ in 𝓝 w₀, R' (0, v) = 0 := by
      have h0 : Tendsto (fun v : ℝ × ℝ ↦ ((0 : ℝ), v)) (𝓝 w₀) (𝓝 (0, w₀)) :=
        (continuous_const.prodMk continuous_id).continuousAt.tendsto
      filter_upwards [h0.eventually hbd] with v hv
      exact norm_le_zero_iff.mp (by simpa [zero_pow (Nat.succ_ne_zero (k + 1))] using hv)
    obtain ⟨R₁, hR₁_an, hev₁⟩ := analyticAt_div_fst hR' hf0
    have hbd₁ : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, w₀), ‖R₁ z‖ ≤ C * |z.1| ^ (k + 1) := by
      obtain ⟨O, hO_sub, hO_open, h0_O⟩ :=
        mem_nhds_iff.mp ((hev₁.and hbd).and hR₁_an.eventually_analyticAt)
      refine Filter.mem_of_superset (hO_open.mem_nhds h0_O) fun ⟨s, v⟩ hzO ↦ ?_
      have hstep_ne : ∀ t : ℝ, t ≠ 0 → (t, v) ∈ O → ‖R₁ (t, v)‖ ≤ C * |t| ^ (k + 1) := by
        intro t ht htO
        obtain ⟨⟨heq, hle⟩, _⟩ := hO_sub htO
        have hnorm : |t| * ‖R₁ (t, v)‖ = ‖R' (t, v)‖ := by
          rw [heq, norm_smul, Real.norm_eq_abs]
        have hrhs : C * |t| ^ (k + 2) = |t| * (C * |t| ^ (k + 1)) := by rw [pow_succ']; ring
        exact le_of_mul_le_mul_left (by linarith) (abs_pos.mpr ht)
      rcases eq_or_ne s 0 with rfl | hs0
      · have hcont : ContinuousAt (fun t : ℝ ↦ R₁ (t, v)) 0 :=
          ContinuousAt.comp (f := fun t : ℝ ↦ (t, v)) (hO_sub hzO).2.continuousAt
            (by fun_prop : Continuous fun t : ℝ ↦ (t, v)).continuousAt
        let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
        have hseq_pos : ∀ n : ℕ, 0 < seq n := fun _ ↦ by positivity
        have hseq_tend : Tendsto seq atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hmem_ev : ∀ᶠ n : ℕ in atTop, (seq n, v) ∈ O :=
          ((hseq_tend.prodMk_nhds tendsto_const_nhds) :
            Tendsto (fun n ↦ (seq n, v)) atTop (𝓝 (0, v))).eventually (hO_open.mem_nhds hzO)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hmem_ev
        have hlim0 : Tendsto (fun n : ℕ ↦ R₁ (seq (n + N), v)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun n ↦ hstep_ne _ (hseq_pos _).ne' (hN (n + N) (by omega))) ?_
          have hst : Tendsto (fun n : ℕ ↦ |seq (n + N)|) atTop (𝓝 0) := by
            simpa using (hseq_tend.comp (tendsto_add_atTop_nat N)).abs
          simpa [zero_pow (Nat.succ_ne_zero k)] using (hst.pow (k + 1)).const_mul C
        have hlim1 : Tendsto (fun n : ℕ ↦ R₁ (seq (n + N), v)) atTop (𝓝 (R₁ (0, v))) :=
          hcont.tendsto.comp (hseq_tend.comp (tendsto_add_atTop_nat N))
        have hzero : R₁ (0, v) = 0 := tendsto_nhds_unique hlim1 hlim0
        simp [hzero, zero_pow (Nat.succ_ne_zero k)]
      · exact hstep_ne s hs0 hzO
    obtain ⟨Q, hQ_an, hevQ⟩ := analyticAt_div_fst_pow (R := R) hC k hR₁_an hbd₁
    refine ⟨Q, hQ_an, ?_⟩
    filter_upwards [hev₁, hevQ] with z hz1 ⟨hzQ, hQz_bd⟩
    refine ⟨?_, hQz_bd⟩
    rw [hz1, hzQ, smul_smul, ← pow_succ']

/-- **Analytic Rescaling and Blow-Up Implicit Function Theorem**: when an analytic planar map `Φ`
rescaled by `((s * w.1, s * w.2), σ * s ^ d)` agrees with `s ^ m • G w` up to `O(|s| ^ (m + 1))`
around a root `w₀` of `G` with invertible Jacobian `fderiv ℝ G w₀`, there is a locally unique
real-analytic (`ContDiffAt ℝ (⊤ : WithTop ℕ∞)`) branch `w : ℝ → ℝ × ℝ` with `w 0 = w₀` solving the
rescaled equation for `|s| < δ₁`, together with quantitative first- and second-order Taylor bounds.
-/
theorem exists_analytic_branch_of_rescaled_jet
    {Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ} {w₀ : ℝ × ℝ} {m d : ℕ} {σ : ℝ}
    (hΦ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Φ ((0, 0), 0)) (hG : ContDiff ℝ (⊤ : WithTop ℕ∞) G)
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hjet : ∃ U ∈ 𝓝 w₀, ∃ δ > 0, ∃ C > 0, ∀ w ∈ U, ∀ s : ℝ, |s| < δ →
      ‖Φ ((s * w.1, s * w.2), σ * s ^ d) - s ^ m • G w‖ ≤ C * |s| ^ (m + 1))
    (hroot : G w₀ = (0, 0)) (hinv : (fderiv ℝ G w₀).IsInvertible) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ w₀ ∈ W ∧
      ∃ δ₁ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ w : ℝ → ℝ × ℝ,
        w 0 = w₀ ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) w 0 ∧
        (∀ s : ℝ, |s| < δ₁ → w s ∈ W ∧ Φ ((s * (w s).1, s * (w s).2), σ * s ^ d) = (0, 0)) ∧
        (∀ s : ℝ, |s| < δ₁ → ∀ v ∈ W, s ≠ 0 →
          (Φ ((s * v.1, s * v.2), σ * s ^ d) = (0, 0) ↔ v = w s)) ∧
        (∀ s : ℝ, |s| < δ₁ → ‖w s - w₀‖ ≤ C₁ * |s| ∧
          ‖(s * (w s).1, s * (w s).2) - (s * w₀.1, s * w₀.2)‖ ≤ C₁ * s ^ 2 ∧
          ‖w s - (w₀ + s • deriv w 0)‖ ≤ C₂ * s ^ 2) := by
  obtain ⟨W, hW_open, hw₀_W, δ₁, hδ₁, C₁, hC₁, C₂, hC₂, w, hw0, _, hbranch, huniq, hbounds⟩ :=
    exists_smooth_branch_of_rescaled_jet hΦ hG hm hd hjet hroot hinv
  obtain ⟨U, hU_nhds, δ, hδ_pos, C, hC_pos, hjet_le⟩ := hjet
  let scaleMap : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ :=
    fun p ↦ ((p.1 * p.2.1, p.1 * p.2.2), σ * p.1 ^ d)
  have hscale : ContDiff ℝ (⊤ : WithTop ℕ∞) scaleMap :=
    ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_const.mul (contDiff_fst.pow d))
  have hscale0 : scaleMap (0, w₀) = ((0, 0), 0) := by
    simp [scaleMap, zero_pow (by omega : d ≠ 0)]
  let R : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ Φ (scaleMap p) - p.1 ^ m • G p.2
  have hΦ_comp : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (Φ ∘ scaleMap) (0, w₀) := by
    have hΦ0 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Φ (scaleMap (0, w₀)) := hscale0.symm ▸ hΦ
    exact hΦ0.comp (0, w₀) hscale.contDiffAt
  have hR_an : AnalyticAt ℝ R (0, w₀) :=
    (hΦ_comp.sub (((contDiff_fst.pow m).smul (hG.comp contDiff_snd)).contDiffAt)).analyticAt
  have hR_ev : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, w₀), ‖R z‖ ≤ C * |z.1| ^ (m + 1) := by
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) hU_nhds] with
      ⟨s, v⟩ ⟨hs, hv⟩
    exact hjet_le v hv s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
  obtain ⟨Q, hQ_an, hQ_ev⟩ := analyticAt_div_fst_pow (R := R) hC_pos.le m hR_an hR_ev
  have hQ0 : ∀ᶠ v : ℝ × ℝ in 𝓝 w₀, Q (0, v) = (0, 0) := by
    have h0 : Tendsto (fun v : ℝ × ℝ ↦ ((0 : ℝ), v)) (𝓝 w₀) (𝓝 (0, w₀)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    filter_upwards [h0.eventually hQ_ev] with v ⟨_, hv⟩
    exact norm_le_zero_iff.mp (by simpa using hv)
  let Ha : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ G p.2 + Q p
  have hHa_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Ha (0, w₀) :=
    ((hG.comp contDiff_snd).contDiffAt).add hQ_an.contDiffAt
  have hHa_slice : (Ha ∘ fun v : ℝ × ℝ ↦ ((0 : ℝ), v)) =ᶠ[𝓝 w₀] G := by
    filter_upwards [hQ0] with v hv; simp [Ha, hv]
  have hHa0 : Ha (0, w₀) = (0, 0) := by simpa [hroot] using hHa_slice.self_of_nhds
  have hpn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hfderiv : fderiv ℝ Ha (0, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = fderiv ℝ G w₀ := by
    have hcomp := (hHa_cd.differentiableAt hpn).hasFDerivAt.comp w₀
      ((hasFDerivAt_const (0 : ℝ) w₀).prodMk (hasFDerivAt_id w₀))
    exact (hcomp.congr_of_eventuallyEq hHa_slice.symm).fderiv.symm
  have hif₂ : (fderiv ℝ Ha (0, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rwa [hfderiv]
  let wa : ℝ → ℝ × ℝ := hHa_cd.implicitFunction hpn hif₂
  have hwa_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) wa 0 := hHa_cd.contDiffAt_implicitFunction hpn hif₂
  have hwa0 : wa 0 = w₀ := hHa_cd.implicitFunction_apply_self hpn hif₂
  have hev_sol : ∀ᶠ s : ℝ in 𝓝 0, Ha (s, wa s) = (0, 0) := by
    filter_upwards [hHa_cd.eventually_apply_implicitFunction hpn hif₂] with s hs
    rwa [hHa0] at hs
  have hwa_pair : Tendsto (fun s : ℝ ↦ (s, wa s)) (𝓝 0) (𝓝 (0, w₀)) :=
    continuous_id.continuousAt.tendsto.prodMk_nhds (hwa0 ▸ hwa_cd.continuousAt.tendsto)
  have hev_R : ∀ᶠ s : ℝ in 𝓝 0, R (s, wa s) = s ^ m • Q (s, wa s) :=
    (hwa_pair.eventually hQ_ev).mono fun _ h ↦ h.1
  have hev_W : ∀ᶠ s : ℝ in 𝓝 0, wa s ∈ W :=
    (hwa0 ▸ hwa_cd.continuousAt.tendsto).eventually (hW_open.mem_nhds hw₀_W)
  have hev_eq : w =ᶠ[𝓝 0] wa := by
    filter_upwards [hev_sol, hev_R, hev_W, Metric.ball_mem_nhds (0 : ℝ) hδ₁] with
      s hsol hRs hWs hbs
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [hw0, hwa0]
    · have hs_lt : |s| < δ₁ := by simpa [Metric.mem_ball, Real.dist_eq] using hbs
      have hΦ0 : Φ ((s * (wa s).1, s * (wa s).2), σ * s ^ d) = (0, 0) := by
        have hsub : Φ ((s * (wa s).1, s * (wa s).2), σ * s ^ d) - s ^ m • G (wa s) =
          R (s, wa s) := rfl
        rw [sub_eq_iff_eq_add'.mp hsub, hRs, ← smul_add,
          show G (wa s) + Q (s, wa s) = Ha (s, wa s) from rfl, hsol]
        simp
      exact ((huniq s hs_lt (wa s) hWs hs0).mp hΦ0).symm
  exact ⟨W, hW_open, hw₀_W, δ₁, hδ₁, C₁, hC₁, C₂, hC₂, w, hw0,
    hwa_cd.congr_of_eventuallyEq hev_eq, hbranch, huniq, hbounds⟩

end SharedHelpers
/-! ### Theorem 2: resonant solution of order `O(|ε|^(1/3))` -/

section TheoremTwo

private theorem thm2_jet_remainder (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    let υ := 2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀)
    let G := isotropicCubicMap (muCoeff h k₀) (nuCoeff h k₀) υ
    let w₀ := cubicRootThm2 (muCoeff h k₀) (nuCoeff h k₀) υ
    ∃ U ∈ 𝓝 w₀, ∃ δ > 0, ∃ C > 0, ∀ w ∈ U, ∀ s : ℝ, |s| < δ →
      ‖bifurcationMap γ la ω p h hR ((s * w.1, s * w.2), 1 * s ^ 3) - s ^ 3 • G w‖ ≤
        C * |s| ^ (3 + 1) := by
  intro υ G w₀
  obtain ⟨C₀, hC₀, hev⟩ := exists_bifurcationMap_sub_jet_bound γ la ω p h hR
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
  let R₀ : ℝ := ‖w₀‖ + 1
  let B₀ : Set (ℝ × ℝ) := Metric.ball w₀ 1
  have hB₀_nhds : B₀ ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ zero_lt_one
  have hB₀_norm : ∀ w ∈ B₀, ‖w‖ ≤ R₀ := fun w hw ↦ by
    have := norm_add_le (w - w₀) w₀
    rw [sub_add_cancel] at this
    have hlt : ‖w - w₀‖ < 1 := by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hw
    linarith [show R₀ = ‖w₀‖ + 1 by rfl]
  let δ := min (min (r / (2 * (R₀ + 1))) 1) (r ^ ((1 : ℝ) / 3) / 2)
  have hδ_pos : 0 < δ := by positivity
  let A₁ : ℝ := 2 * |muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| +
    |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)| +
    |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)| +
    2 * |-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| +
    2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 +
    2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 + 1
  let C : ℝ := C₀ * (R₀ ^ 4 + (R₀ ^ 2 + 1)) + A₁ * (R₀ + 1) + 1
  refine ⟨B₀, hB₀_nhds, δ, hδ_pos, C, by positivity, fun w hw s hs ↦ ?_⟩
  rw [one_mul]
  have hwR : ‖w‖ ≤ R₀ := hB₀_norm w hw
  have hs1 : |s| ≤ 1 := (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hs_r : |s| < r / (2 * (R₀ + 1)) := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_cbrt : |s| < r ^ ((1 : ℝ) / 3) / 2 := hs.trans_le (min_le_right _ _)
  have harg_ball : ((s * w.1, s * w.2), s ^ 3) ∈ Metric.ball ((0, 0), (0 : ℝ)) r := by
    rw [Metric.mem_ball, dist_eq_norm,
      show ((s * w.1, s * w.2), s ^ 3) - ((0, 0), (0 : ℝ)) = ((s * w.1, s * w.2), s ^ 3) by
        ext <;> simp,
      Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsw1 : |s * w.1| ≤ |s| * R₀ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le w).trans hwR) (abs_nonneg s)
    have hsw2 : |s * w.2| ≤ |s| * R₀ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((norm_snd_le w).trans hwR) (abs_nonneg s)
    have hsw : max |s * w.1| |s * w.2| < r := by
      have : |s| * R₀ < r := by
        have hlt1 : |s| * (R₀ + 1) < (r / (2 * (R₀ + 1))) * (R₀ + 1) :=
          mul_lt_mul_of_pos_right hs_r (by positivity)
        have heq1 : (r / (2 * (R₀ + 1))) * (R₀ + 1) = r / 2 := by
          field_simp [show R₀ + 1 ≠ 0 by positivity]
        have hle0 : |s| * R₀ ≤ |s| * (R₀ + 1) := by nlinarith [abs_nonneg s]
        linarith
      exact (max_le hsw1 hsw2).trans_lt this
    have hs3 : |s ^ 3| < r := by
      rw [abs_pow]
      have hpos : 0 < r ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hr_pos _
      have hlt : |s| < r ^ ((1 : ℝ) / 3) := hs_cbrt.trans (by linarith)
      have hpow := pow_lt_pow_left₀ hlt (abs_nonneg s) (by decide : 3 ≠ 0)
      rw [← Real.rpow_natCast (r ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hr_pos.le] at hpow
      norm_num at hpow; exact hpow
    exact max_lt hsw hs3
  have hjet_bd := hr_sub harg_ball
  have hsw_norm : ‖(s * w.1, s * w.2)‖ ≤ |s| * R₀ := by
    rw [show (s * w.1, s * w.2) = s • w by ext <;> simp, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hwR (abs_nonneg s)
  have hrem_bd : C₀ * (‖(s * w.1, s * w.2)‖ ^ 4 +
      |s ^ 3| * (‖(s * w.1, s * w.2)‖ ^ 2 + |s ^ 3| ^ 2)) ≤
      C₀ * (R₀ ^ 4 + (R₀ ^ 2 + 1)) * |s| ^ 4 := by
    have h4 : ‖(s * w.1, s * w.2)‖ ^ 4 ≤ R₀ ^ 4 * |s| ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hsw_norm 4
      linarith [show (|s| * R₀) ^ 4 = R₀ ^ 4 * |s| ^ 4 by ring]
    have h2 : ‖(s * w.1, s * w.2)‖ ^ 2 ≤ R₀ ^ 2 * |s| ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hsw_norm 2
      linarith [show (|s| * R₀) ^ 2 = R₀ ^ 2 * |s| ^ 2 by ring]
    have hs3_eq : |s ^ 3| = |s| ^ 3 := abs_pow s 3
    have hs6 : |s ^ 3| ^ 2 ≤ |s| ^ 2 := by
      rw [hs3_eq, show (|s| ^ 3) ^ 2 = |s| ^ 2 * |s| ^ 4 by ring]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg s) hs1) (sq_nonneg _)).trans_eq
        (mul_one _)
    have hprod : |s ^ 3| * (‖(s * w.1, s * w.2)‖ ^ 2 + |s ^ 3| ^ 2) ≤ (R₀ ^ 2 + 1) * |s| ^ 4 := by
      have h1 : |s ^ 3| * (‖(s * w.1, s * w.2)‖ ^ 2 + |s ^ 3| ^ 2) ≤
          |s ^ 3| * (R₀ ^ 2 * |s| ^ 2 + |s| ^ 2) := by gcongr
      rw [hs3_eq] at h1 ⊢
      have h2' : |s| ^ 3 * (R₀ ^ 2 * |s| ^ 2 + |s| ^ 2) = (R₀ ^ 2 + 1) * |s| ^ 4 * |s| := by ring
      have h54 : (R₀ ^ 2 + 1) * |s| ^ 4 * |s| ≤ (R₀ ^ 2 + 1) * |s| ^ 4 :=
        (mul_le_mul_of_nonneg_left hs1 (by positivity)).trans_eq (mul_one _)
      linarith
    calc C₀ * (‖(s * w.1, s * w.2)‖ ^ 4 + |s ^ 3| * (‖(s * w.1, s * w.2)‖ ^ 2 + |s ^ 3| ^ 2))
        ≤ C₀ * (R₀ ^ 4 * |s| ^ 4 + (R₀ ^ 2 + 1) * |s| ^ 4) := by gcongr
      _ = C₀ * (R₀ ^ 4 + (R₀ ^ 2 + 1)) * |s| ^ 4 := by ring
  have hjet_diff : ‖bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s ^ 3) - s ^ 3 • G w‖ ≤
      A₁ * (R₀ + 1) * |s| ^ 4 := by
    have h1eq : (bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s ^ 3) - s ^ 3 • G w).1 =
        2 * (muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) * s ^ 4 * w.1 +
        (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)) * s ^ 4 * w.2 -
        2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2 * s ^ 6 := by
      simp only [Prod.fst_sub, bifurcationJet_fst, Prod.smul_fst, smul_eq_mul, G, υ,
        isotropicCubicMap_def]
      ring
    have h2eq : (bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s ^ 3) - s ^ 3 • G w).2 =
        (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)) * s ^ 4 * w.1 +
        2 * (-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) * s ^ 4 * w.2 -
        2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2 * s ^ 6 := by
      simp only [Prod.snd_sub, bifurcationJet_snd, Prod.smul_snd, smul_eq_mul, G, υ,
        isotropicCubicMap_def]
      ring
    have hw1_bd : |w.1| ≤ R₀ :=
      (by simpa [Real.norm_eq_abs] using norm_fst_le w : |w.1| ≤ ‖w‖).trans hwR
    have hw2_bd : |w.2| ≤ R₀ :=
      (by simpa [Real.norm_eq_abs] using norm_snd_le w : |w.2| ≤ ‖w‖).trans hwR
    have hs64 : |s ^ 6| ≤ |s| ^ 4 := by
      rw [abs_pow, show |s| ^ 6 = |s| ^ 4 * |s| ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg s) hs1) (by positivity)).trans_eq
        (mul_one _)
    have hs4 : |s ^ 4| = |s| ^ 4 := abs_pow s 4
    have hb1 : |(bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s ^ 3) - s ^ 3 • G w).1| ≤
        A₁ * (R₀ + 1) * |s| ^ 4 := by
      rw [h1eq]
      have htri : |2 * (muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) *
            s ^ 4 * w.1 +
          (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)) *
            s ^ 4 * w.2 -
          2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2 * s ^ 6| ≤
          |2 * (muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) *
            s ^ 4 * w.1| +
          |(2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)) *
            s ^ 4 * w.2| +
          |2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2 * s ^ 6| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      simp only [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k₀ : ℝ)),
        show |(2 : ℝ)| = 2 by norm_num, hs4] at htri
      have hterm1 : 2 * |muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
          |s| ^ 4 * |w.1| ≤ 2 * |muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
          (R₀ + 1) * |s| ^ 4 := by
        have h1w : |w.1| ≤ R₀ + 1 := by linarith [hw1_bd]
        have hcoe : 0 ≤ 2 * |muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
            |s| ^ 4 := by positivity
        calc 2 * |muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
              |s| ^ 4 * |w.1|
            ≤ 2 * |muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
                |s| ^ 4 * (R₀ + 1) := mul_le_mul_of_nonneg_left h1w hcoe
          _ = 2 * |muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
                (R₀ + 1) * |s| ^ 4 := by ring
      have hterm2 : |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)| *
          |s| ^ 4 * |w.2| ≤ |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) +
          γ * ω * (k₀ : ℝ)| * (R₀ + 1) * |s| ^ 4 := by
        have h2w : |w.2| ≤ R₀ + 1 := by linarith [hw2_bd]
        have hcoe : 0 ≤ |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) +
            γ * ω * (k₀ : ℝ)| * |s| ^ 4 := by positivity
        calc |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)| *
              |s| ^ 4 * |w.2|
            ≤ |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)| *
                |s| ^ 4 * (R₀ + 1) := mul_le_mul_of_nonneg_left h2w hcoe
          _ = |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)| *
                (R₀ + 1) * |s| ^ 4 := by ring
      have hterm3 : 2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 * |s ^ 6| ≤
          2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 * (R₀ + 1) * |s| ^ 4 := by
        have hR1 : 1 ≤ R₀ + 1 := by linarith [norm_nonneg w₀]
        have hcoe : 0 ≤ 2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 := by positivity
        calc 2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 * |s ^ 6|
            ≤ 2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 * |s| ^ 4 :=
              mul_le_mul_of_nonneg_left hs64 hcoe
          _ = 2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 * 1 * |s| ^ 4 := by ring
          _ ≤ 2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 * (R₀ + 1) * |s| ^ 4 := by gcongr
      have hsum_A : (2 * |muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| +
          |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)| +
          2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2) * ((R₀ + 1) * |s| ^ 4) ≤
          A₁ * (R₀ + 1) * |s| ^ 4 := by
        have hleA : 2 * |muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| +
            |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)| +
            2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 ≤ A₁ := by
          dsimp only [A₁]
          linarith [abs_nonneg (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) -
              γ * ω * (k₀ : ℝ)),
            abs_nonneg (-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0),
            abs_nonneg (bifQuadSumIm la ω p k₀ h), sq_nonneg (k₀ : ℝ),
            div_nonneg (mul_nonneg zero_le_two (abs_nonneg (bifQuadSumIm la ω p k₀ h)))
              (sq_nonneg (k₀ : ℝ))]
        exact (mul_le_mul_of_nonneg_right hleA (mul_nonneg (by linarith [norm_nonneg w₀])
          (pow_nonneg (abs_nonneg s) 4))).trans_eq (by ring)
      linarith [htri, hterm1, hterm2, hterm3, hsum_A]
    have hb2 : |(bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s ^ 3) - s ^ 3 • G w).2| ≤
        A₁ * (R₀ + 1) * |s| ^ 4 := by
      rw [h2eq]
      have htri : |(2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)) *
          s ^ 4 * w.1 + 2 * (-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) *
          s ^ 4 * w.2 - 2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2 * s ^ 6| ≤
          |(2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)) *
            s ^ 4 * w.1| +
          |2 * (-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) *
            s ^ 4 * w.2| +
          |2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2 * s ^ 6| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      simp only [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k₀ : ℝ)),
        show |(2 : ℝ)| = 2 by norm_num, hs4] at htri
      have hterm1 : |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)| *
          |s| ^ 4 * |w.1| ≤
          |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)| *
          (R₀ + 1) * |s| ^ 4 := by
        have h1w : |w.1| ≤ R₀ + 1 := by linarith [hw1_bd]
        have hcoe : 0 ≤ |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) -
            γ * ω * (k₀ : ℝ)| * |s| ^ 4 := by positivity
        calc |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)| *
              |s| ^ 4 * |w.1|
            ≤ |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)| *
                |s| ^ 4 * (R₀ + 1) := mul_le_mul_of_nonneg_left h1w hcoe
          _ = |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)| *
                (R₀ + 1) * |s| ^ 4 := by ring
      have hterm2 : 2 * |-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
          |s| ^ 4 * |w.2| ≤
          2 * |-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
          (R₀ + 1) * |s| ^ 4 := by
        have h2w : |w.2| ≤ R₀ + 1 := by linarith [hw2_bd]
        have hcoe : 0 ≤ 2 * |-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
            |s| ^ 4 := by positivity
        calc 2 * |-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
              |s| ^ 4 * |w.2|
            ≤ 2 * |-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
                |s| ^ 4 * (R₀ + 1) := mul_le_mul_of_nonneg_left h2w hcoe
          _ = 2 * |-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| *
                (R₀ + 1) * |s| ^ 4 := by ring
      have hterm3 : 2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 * |s ^ 6| ≤
          2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 * (R₀ + 1) * |s| ^ 4 := by
        have hR1 : 1 ≤ R₀ + 1 := by linarith [norm_nonneg w₀]
        have hcoe : 0 ≤ 2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 := by positivity
        calc 2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 * |s ^ 6|
            ≤ 2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 * |s| ^ 4 :=
              mul_le_mul_of_nonneg_left hs64 hcoe
          _ = 2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 * 1 * |s| ^ 4 := by ring
          _ ≤ 2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 * (R₀ + 1) * |s| ^ 4 := by gcongr
      have hsum_A : (|2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)| +
          2 * |-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| +
          2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2) * ((R₀ + 1) * |s| ^ 4) ≤
          A₁ * (R₀ + 1) * |s| ^ 4 := by
        have hleA : |2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)| +
            2 * |-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0| +
            2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 ≤ A₁ := by
          dsimp only [A₁]
          linarith [abs_nonneg (muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0),
            abs_nonneg (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) +
              γ * ω * (k₀ : ℝ)),
            div_nonneg (mul_nonneg zero_le_two (abs_nonneg (bifQuadSumRe la ω p k₀ h)))
              (sq_nonneg (k₀ : ℝ))]
        exact (mul_le_mul_of_nonneg_right hleA (mul_nonneg (by linarith [norm_nonneg w₀])
          (pow_nonneg (abs_nonneg s) 4))).trans_eq (by ring)
      linarith [htri, hterm1, hterm2, hterm3, hsum_A]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hb1 hb2
  have htri_tot := norm_add_le
    (bifurcationMap γ la ω p h hR ((s * w.1, s * w.2), s ^ 3) -
      bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s ^ 3))
    (bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s ^ 3) - s ^ 3 • G w)
  rw [sub_add_sub_cancel] at htri_tot
  have hjet_bd' : ‖bifurcationMap γ la ω p h hR ((s * w.1, s * w.2), s ^ 3) -
      bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s ^ 3)‖ ≤
      C₀ * (R₀ ^ 4 + (R₀ ^ 2 + 1)) * |s| ^ 4 := hjet_bd.trans hrem_bd
  have hpow4 : (3 + 1 : ℕ) = 4 := rfl
  rw [hpow4]
  have hC_ge : C₀ * (R₀ ^ 4 + (R₀ ^ 2 + 1)) + A₁ * (R₀ + 1) ≤ C := by dsimp only [C]; linarith
  have h4nn : 0 ≤ |s| ^ 4 := pow_nonneg (abs_nonneg s) 4
  have hmul_le := mul_le_mul_of_nonneg_right hC_ge h4nn
  linarith [htri_tot, hjet_bd', hjet_diff, hmul_le]

/-- Under simple resonance `IsSimpleResonance la ω p k₀` and nonvanishing resonant forcing mode
`(muCoeff h k₀, nuCoeff h k₀) ≠ (0, 0)`,
there exist `δ > 0`, `C > 0`, and a curve `U : ℝ → PeriodicWiener 2` (`U 0 = 0`) such that for
all nonzero `ε` with `|ε| < δ`:
1. `U ε` solves `resFullOp γ la ω p h (U ε) ε = 0` (equivalently `IsTravellingWaveSolution` and
   `IsLatticeSolution` with parameters `(ε * γ, la, ω, p, ε • h)`),
2. `‖U ε‖ ≤ C * |ε| ^ ((1 : ℝ) / 3)` (so `U ε → 0` as `ε → 0` along `𝓝[≠] 0`), and
3. `U ε` matches the leading `O(|ε|^(1/3))` `pairMode` asymptotics determined by `cubicRootThm2`
   up to an `O(|ε|^(2/3))` remainder. -/
theorem theorem_two (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) ≠ (0, 0)) :
    let υ := 2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀)
    let w₀ := cubicRootThm2 (muCoeff h k₀) (nuCoeff h k₀) υ
    ∃ δ > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2, U 0 = 0 ∧
      (∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        resFullOp γ la ω p h (U ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U ε) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U ε (ω * t + p * n)) ∧
        ‖U ε‖ ≤ C * |ε| ^ ((1 : ℝ) / 3) ∧
        ‖U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((realCbrt ε * w₀.1 : ℝ) : ℂ) + ((realCbrt ε * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤
          C * |ε| ^ ((2 : ℝ) / 3)) ∧
      Tendsto U (𝓝[≠] 0) (𝓝 0) := by
  intro υ w₀
  have hυ : υ ≠ 0 := upsilon_ne_zero hR
  have hΦ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (bifurcationMap γ la ω p h hR) ((0, 0), 0) :=
    (contDiffAt_bifurcationMap γ la ω p h hR).of_le le_top
  have hG : ContDiff ℝ (⊤ : WithTop ℕ∞) (isotropicCubicMap (muCoeff h k₀) (nuCoeff h k₀) υ) :=
    contDiff_isotropicCubicMap _ _ _
  have hroot : isotropicCubicMap (muCoeff h k₀) (nuCoeff h k₀) υ w₀ = (0, 0) :=
    isotropicCubicMap_cubicRootThm2 hmode hυ
  have hinv : (fderiv ℝ (isotropicCubicMap (muCoeff h k₀) (nuCoeff h k₀) υ) w₀).IsInvertible :=
    isInvertible_fderiv_isotropicCubicMap_cubicRootThm2 hmode hυ
  obtain ⟨_, _, _, δ₁, hδ₁, C₁, _, _, _, w, _, _, hbranch, _, hbounds⟩ :=
    exists_smooth_branch_of_rescaled_jet (σ := 1) hΦ hG (by omega : 1 ≤ 3) (by omega : 1 ≤ 3)
      (thm2_jet_remainder γ la ω p h hR) hroot hinv
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (eventually_bifurcationMap_eq_zero_iff γ la ω p h hR)
  obtain ⟨Cu, hCu, hevU⟩ := exists_lyapunovSchmidtU2_linear_expansion γ la ω p h hR
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hevU
  let r₀ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  let R := ‖w₀‖ + C₁ * δ₁ + 1
  have hR_pos : 0 < R := by positivity
  let δ := min (min (δ₁ ^ 3) 1) (min ((r₀ / (2 * R)) ^ 3) (r₀ / 2))
  have hδ_pos : 0 < δ := by positivity
  let K₁ : ℝ := 4 * ((k₀ : ℝ) ^ 2 + 1)
  let Kv : ℝ := ‖resRightInvCLM hR h‖
  let C_rem : ℝ := Cu * (R ^ 2 + R + 1) + Kv + K₁ * C₁
  let C : ℝ := K₁ * R + C_rem + 1
  let U : ℝ → PeriodicWiener 2 := fun ε ↦
    lyapunovSchmidtTotal γ la ω p h hR ((realCbrt ε * (w (realCbrt ε)).1,
      realCbrt ε * (w (realCbrt ε)).2), ε)
  have hU0 : U 0 = 0 := by simp [U]
  have hmain : ∀ ε : ℝ, |ε| < δ →
      (ε ≠ 0 → resFullOp γ la ω p h (U ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U ε) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U ε (ω * t + p * n))) ∧
      ‖U ε‖ ≤ C * |ε| ^ ((1 : ℝ) / 3) ∧
      ‖U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        (((realCbrt ε * w₀.1 : ℝ) : ℂ) + ((realCbrt ε * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤
        C * |ε| ^ ((2 : ℝ) / 3) := by
    intro ε hε_lt
    have hε1 : |ε| < 1 := hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_δ1 : |ε| < δ₁ ^ 3 := hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_r0a : |ε| < (r₀ / (2 * R)) ^ 3 :=
      hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_r0b : |ε| < r₀ / 2 := hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    set s := realCbrt ε
    have hs3 : s ^ 3 = ε := realCbrt_pow_three ε
    have hs_abs : |s| = |ε| ^ ((1 : ℝ) / 3) := abs_realCbrt ε
    have hs_lt_δ1 : |s| < δ₁ := by
      rw [hs_abs]
      have hlt := Real.rpow_lt_rpow (abs_nonneg ε) hε_δ1 (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [← Real.rpow_natCast δ₁ 3, ← Real.rpow_mul hδ₁.le,
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hlt
    have hs_lt_1 : |s| < 1 := by
      rw [hs_abs]
      simpa using Real.rpow_lt_rpow (abs_nonneg ε) hε1 (by norm_num : (0 : ℝ) < 1 / 3)
    have hs_lt_r : |s| < r₀ / (2 * R) := by
      rw [hs_abs]
      have hlt := Real.rpow_lt_rpow (abs_nonneg ε) hε_r0a (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [← Real.rpow_natCast (r₀ / (2 * R)) 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hlt
    have hb_s := hbounds s hs_lt_δ1
    have hw_norm : ‖w s‖ ≤ R := by
      have htri := norm_add_le (w s - w₀) w₀
      rw [sub_add_cancel] at htri
      have : C₁ * |s| ≤ C₁ * δ₁ := mul_le_mul_of_nonneg_left hs_lt_δ1.le (by positivity)
      dsimp only [R]; linarith [hb_s.1]
    let arg := ((s * (w s).1, s * (w s).2), ε)
    have harg_norm : ‖arg.1‖ ≤ |s| * R := by
      rw [show arg.1 = s • w s by ext <;> simp [arg], norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hw_norm (abs_nonneg s)
    have harg_ball : ∀ r' : ℝ, r₀ ≤ r' → arg ∈ Metric.ball ((0, 0), (0 : ℝ)) r' := fun r' hr' ↦ by
      rw [Metric.mem_ball, dist_eq_norm,
        show arg - ((0, 0), (0 : ℝ)) = arg by ext <;> simp, Prod.norm_def, Real.norm_eq_abs]
      have h1 : ‖arg.1‖ < r₀ := by
        calc ‖arg.1‖ ≤ |s| * R := harg_norm
          _ < (r₀ / (2 * R)) * R := mul_lt_mul_of_pos_right hs_lt_r hR_pos
          _ = r₀ / 2 := by field_simp [hR_pos.ne']
          _ < r₀ := by linarith
      exact (max_lt h1 (by linarith [hε_r0b])).trans_le hr'
    have hu2_diff : ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1 - ε • resRightInvCLM hR h‖ ≤
        Cu * (R ^ 2 + R + 1) * |s| ^ 2 := by
      have hev := hr₂_sub (harg_ball r₂ (min_le_right _ _))
      have hε_eq : |arg.2| = |s| ^ 3 := by change |ε| = |s| ^ 3; rw [← hs3, abs_pow]
      have harg1_sq : ‖arg.1‖ ^ 2 ≤ R ^ 2 * |s| ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) harg_norm 2
        linarith [show (|s| * R) ^ 2 = R ^ 2 * |s| ^ 2 by ring]
      have harg_eps : |arg.2| * (‖arg.1‖ + |arg.2|) ≤ (R + 1) * |s| ^ 2 := by
        rw [hε_eq]
        have hsum1 : |s| * R + |s| ^ 3 ≤ (R + 1) * |s| := by
          have : |s| ^ 3 ≤ |s| := by
            rw [show |s| ^ 3 = |s| * |s| ^ 2 by ring]
            exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg s) hs_lt_1.le)
              (abs_nonneg s)).trans_eq (mul_one _)
          nlinarith [abs_nonneg s]
        calc |s| ^ 3 * (‖arg.1‖ + |s| ^ 3)
            ≤ |s| ^ 3 * (|s| * R + |s| ^ 3) := by gcongr
          _ ≤ |s| ^ 3 * ((R + 1) * |s|) := by gcongr
          _ = (R + 1) * |s| ^ 2 * |s| ^ 2 := by ring
          _ ≤ (R + 1) * |s| ^ 2 * 1 := by
              gcongr; exact pow_le_one₀ (abs_nonneg s) hs_lt_1.le
          _ = (R + 1) * |s| ^ 2 := by ring
      have hsum_bd : Cu * (‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|)) ≤
          Cu * (R ^ 2 + R + 1) * |s| ^ 2 := by
        have h1 : ‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|) ≤ (R ^ 2 + R + 1) * |s| ^ 2 := by
          linarith [harg1_sq, harg_eps]
        exact (mul_le_mul_of_nonneg_left h1 hCu.le).trans_eq (by ring)
      exact hev.trans hsum_bd
    have hu2_bd : ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1‖ ≤
        (Cu * (R ^ 2 + R + 1) + Kv) * |s| ^ 2 := by
      have htri := norm_add_le ((lyapunovSchmidtU2 γ la ω p h hR arg).1 - ε • resRightInvCLM hR h)
        (ε • resRightInvCLM hR h)
      rw [sub_add_cancel] at htri
      have hsm : ‖ε • resRightInvCLM hR h‖ ≤ Kv * |s| ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, show |ε| = |s| ^ 3 by rw [← hs3, abs_pow],
          show |s| ^ 3 = |s| ^ 2 * |s| by ring]
        have : |s| ^ 2 * |s| * Kv ≤ |s| ^ 2 * 1 * Kv := by gcongr
        linarith
      linarith [htri, hu2_diff, hsm]
    have hlead : ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
        PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ K₁ * C₁ * |s| ^ 2 := by
      have hpm := norm_pairModeReal_sub_le k₀ hR.k₀_ne_zero (s * (w s).1, s * (w s).2)
        (s * w₀.1, s * w₀.2)
      have h2 : ‖(s * (w s).1, s * (w s).2) - (s * w₀.1, s * w₀.2)‖ ≤ C₁ * |s| ^ 2 := by
        simpa [sq_abs] using hb_s.2.1
      calc ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
          PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖
          ≤ K₁ * ‖(s * (w s).1, s * (w s).2) - (s * w₀.1, s * w₀.2)‖ := hpm
        _ ≤ K₁ * (C₁ * |s| ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = K₁ * C₁ * |s| ^ 2 := by ring
    have hasymp_s2 : ‖U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C_rem * |s| ^ 2 := by
      have hU_eq : U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I) =
          (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
          PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)) +
          (lyapunovSchmidtU2 γ la ω p h hR arg).1 := by
        dsimp only [U, s, arg]
        rw [lyapunovSchmidtTotal_def]; abel
      rw [hU_eq]
      have htri := norm_add_le
        (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
        PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I))
        (lyapunovSchmidtU2 γ la ω p h hR arg).1
      dsimp only [C_rem]; linarith [htri, hlead, hu2_bd]
    have hasymp : ‖U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * |ε| ^ ((2 : ℝ) / 3) := by
      rw [← rpow_two_thirds_eq_abs_sq_realCbrt ε]
      refine hasymp_s2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      dsimp only [C]; linarith [show 0 ≤ K₁ * R by positivity]
    have hnormU : ‖U ε‖ ≤ C * |ε| ^ ((1 : ℝ) / 3) := by
      have hU1 : ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I)‖ ≤ K₁ * R * |s| := by
        have hpm := norm_pairModeReal_le k₀ hR.k₀_ne_zero arg.1
        exact hpm.trans ((mul_le_mul_of_nonneg_left harg_norm (by positivity)).trans_eq (by ring))
      have hs21 : |s| ^ 2 ≤ |s| := by
        rw [sq]; exact (mul_le_mul_of_nonneg_left hs_lt_1.le (abs_nonneg s)).trans_eq (mul_one _)
      have htri : ‖U ε‖ ≤ ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I)‖ +
          ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1‖ := by
        dsimp only [U, s, arg]; rw [lyapunovSchmidtTotal_def]; exact norm_add_le _ _
      rw [← hs_abs]
      have hCu_le : (Cu * (R ^ 2 + R + 1) + Kv) * |s| ^ 2 ≤ C_rem * |s| := by
        calc (Cu * (R ^ 2 + R + 1) + Kv) * |s| ^ 2
            ≤ (Cu * (R ^ 2 + R + 1) + Kv) * |s| :=
              mul_le_mul_of_nonneg_left hs21 (by positivity)
          _ ≤ C_rem * |s| := mul_le_mul_of_nonneg_right
              (by dsimp only [C_rem]; linarith [show 0 ≤ K₁ * C₁ by positivity]) (abs_nonneg s)
      have hC_ge : K₁ * R * |s| + C_rem * |s| ≤ C * |s| := by
        have hC_eq : (K₁ * R + C_rem) * |s| ≤ C * |s| :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg s)
        linarith
      linarith [htri, hU1, hu2_bd, hCu_le, hC_ge]
    refine ⟨fun _ ↦ ?_, hnormU, hasymp⟩
    have hbif_zero : bifurcationMap γ la ω p h hR arg = (0, 0) := by
      have := (hbranch s hs_lt_δ1).2
      simpa [arg, hs3] using this
    have hsol : resFullOp γ la ω p h (U ε) ε = 0 :=
      (hr₁_sub (harg_ball r₁ (min_le_left _ _))).mp hbif_zero
    exact ⟨hsol, lattice_of_resFullOp hR hsol⟩
  refine ⟨δ, hδ_pos, C, by positivity, U, hU0, fun ε hε0 hε_lt ↦
    ⟨(hmain ε hε_lt).1 hε0 |>.1, (hmain ε hε_lt).1 hε0 |>.2.1,
      (hmain ε hε_lt).1 hε0 |>.2.2, (hmain ε hε_lt).2.1, (hmain ε hε_lt).2.2⟩, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let δ' := min δ ((η / (2 * C)) ^ 3)
  refine ⟨δ', by positivity, fun {ε} _ hdist ↦ ?_⟩
  have hε_abs : |ε| < δ' := by simpa [Real.dist_eq] using hdist
  have h1 := (hmain ε (hε_abs.trans_le (min_le_left _ _))).2.1
  have hε_pow : |ε| ^ ((1 : ℝ) / 3) < η / (2 * C) := by
    have hlt : |ε| < (η / (2 * C)) ^ 3 := hε_abs.trans_le (min_le_right _ _)
    have hlt2 := Real.rpow_lt_rpow (abs_nonneg ε) hlt (by norm_num : (0 : ℝ) < 1 / 3)
    rwa [← Real.rpow_natCast (η / (2 * C)) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hlt2
  have hCpos : 0 < C := by positivity
  rw [dist_zero_right]
  calc ‖U ε‖ ≤ C * |ε| ^ ((1 : ℝ) / 3) := h1
    _ < C * (η / (2 * C)) := mul_lt_mul_of_pos_left hε_pow hCpos
    _ = η / 2 := by field_simp [hCpos.ne']
    _ < η := by linarith

/-- Smooth rescaled amplitude-branch formulation under `IsSimpleResonance la ω p k₀` and
`(muCoeff h k₀, nuCoeff h k₀) ≠ (0, 0)`: there exist an open neighbourhood `W` of
`w₀ = cubicRootThm2 (muCoeff h k₀) (nuCoeff h k₀) υ`, `δ₁ > 0`, `C > 0`, and a real-analytic
coordinate curve `w : ℝ → ℝ × ℝ` (`ContDiffAt ℝ (⊤ : WithTop ℕ∞) w 0`, `w 0 = w₀`) uniquely
solving the rescaled bifurcation equation for `0 < |s| < δ₁` (`ε = s ^ 3`) and reconstructing the
periodic travelling-wave solution `U_s = lyapunovSchmidtTotal ... ((s * (w s).1, s * (w s).2),
s ^ 3)`. -/
theorem theorem_two_smooth_branch (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) ≠ (0, 0)) :
    let υ := 2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀)
    let w₀ := cubicRootThm2 (muCoeff h k₀) (nuCoeff h k₀) υ
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ w₀ ∈ W ∧
      ∃ δ₁ > 0, ∃ C > 0, ∃ w : ℝ → ℝ × ℝ,
        w 0 = w₀ ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) w 0 ∧
        (∀ s : ℝ, |s| < δ₁ → w s ∈ W ∧
          bifurcationMap γ la ω p h hR ((s * (w s).1, s * (w s).2), s ^ 3) = (0, 0) ∧
          ‖w s - w₀‖ ≤ C * |s|) ∧
        (∀ s : ℝ, |s| < δ₁ → ∀ v ∈ W, s ≠ 0 →
          (bifurcationMap γ la ω p h hR ((s * v.1, s * v.2), s ^ 3) = (0, 0) ↔ v = w s)) ∧
        ∀ s : ℝ, s ≠ 0 → |s| < δ₁ →
          let U_s := lyapunovSchmidtTotal γ la ω p h hR ((s * (w s).1, s * (w s).2), s ^ 3)
          resFullOp γ la ω p h U_s (s ^ 3) = 0 ∧
          IsTravellingWaveSolution (s ^ 3 * γ) la ω p ((s ^ 3) • h) U_s ∧
          IsLatticeSolution (s ^ 3 * γ) la ω p ((s ^ 3) • h) (fun n t ↦ U_s (ω * t + p * n)) ∧
          ‖U_s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 := by
  intro υ w₀
  have hυ : υ ≠ 0 := upsilon_ne_zero hR
  have hΦ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (bifurcationMap γ la ω p h hR) ((0, 0), 0) :=
    (contDiffAt_bifurcationMap γ la ω p h hR).of_le le_top
  have hG : ContDiff ℝ (⊤ : WithTop ℕ∞) (isotropicCubicMap (muCoeff h k₀) (nuCoeff h k₀) υ) :=
    contDiff_isotropicCubicMap _ _ _
  have hroot : isotropicCubicMap (muCoeff h k₀) (nuCoeff h k₀) υ w₀ = (0, 0) :=
    isotropicCubicMap_cubicRootThm2 hmode hυ
  have hinv : (fderiv ℝ (isotropicCubicMap (muCoeff h k₀) (nuCoeff h k₀) υ) w₀).IsInvertible :=
    isInvertible_fderiv_isotropicCubicMap_cubicRootThm2 hmode hυ
  obtain ⟨W, hW_open, hw₀_W, δ₀, hδ₀, C₁, hC₁, _, _, w, hw0, hw_cd, hbranch, huniq, hbounds⟩ :=
    exists_analytic_branch_of_rescaled_jet (σ := 1) hΦ hG (by omega : 1 ≤ 3) (by omega : 1 ≤ 3)
      (thm2_jet_remainder γ la ω p h hR) hroot hinv
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (eventually_bifurcationMap_eq_zero_iff γ la ω p h hR)
  obtain ⟨Cu, hCu, hevU⟩ := exists_lyapunovSchmidtU2_linear_expansion γ la ω p h hR
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hevU
  let r₀ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  let R := ‖w₀‖ + C₁ * δ₀ + 1
  have hR_pos : 0 < R := by positivity
  let δ₁ := min (min δ₀ 1) (min (r₀ / (2 * R)) (r₀ ^ ((1 : ℝ) / 3) / 2))
  have hδ₁ : 0 < δ₁ := by positivity
  let K₁ : ℝ := 4 * ((k₀ : ℝ) ^ 2 + 1)
  let Kv : ℝ := ‖resRightInvCLM hR h‖
  let C : ℝ := Cu * (R ^ 2 + R + 1) + Kv + (K₁ + 1) * C₁ + 1
  refine ⟨W, hW_open, hw₀_W, δ₁, hδ₁, C, by positivity, w, hw0, hw_cd,
    fun s hs ↦ ?_, fun s hs v hv hs0 ↦ ?_, fun s _ hs ↦ ?_⟩
  · have hs_δ0 : |s| < δ₀ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hb := hbranch s hs_δ0
    rw [one_mul] at hb
    refine ⟨hb.1, hb.2, (hbounds s hs_δ0).1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg s))⟩
    dsimp only [C]
    nlinarith [hCu.le, norm_nonneg (resRightInvCLM hR h), hC₁.le, sq_nonneg (k₀ : ℝ)]
  · have hs_δ0 : |s| < δ₀ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    simpa [one_mul] using huniq s hs_δ0 v hv hs0
  · have hs_δ0 : |s| < δ₀ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hs1 : |s| < 1 := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hs_r0a : |s| < r₀ / (2 * R) := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hs_r0b : |s| < r₀ ^ ((1 : ℝ) / 3) / 2 :=
      hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hb_s := hbounds s hs_δ0
    have hw_norm : ‖w s‖ ≤ R := by
      have htri := norm_add_le (w s - w₀) w₀
      rw [sub_add_cancel] at htri
      have : C₁ * |s| ≤ C₁ * δ₀ := mul_le_mul_of_nonneg_left hs_δ0.le hC₁.le
      dsimp only [R]; linarith [hb_s.1]
    let arg : (ℝ × ℝ) × ℝ := ((s * (w s).1, s * (w s).2), s ^ 3)
    have harg_norm : ‖arg.1‖ ≤ |s| * R := by
      rw [show arg.1 = s • w s by ext <;> simp [arg], norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hw_norm (abs_nonneg s)
    have hs3_lt : |s ^ 3| < r₀ := by
      rw [abs_pow]
      have hpos : 0 < r₀ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hr₀ _
      have hlt : |s| < r₀ ^ ((1 : ℝ) / 3) := hs_r0b.trans (by linarith)
      have hpow := pow_lt_pow_left₀ hlt (abs_nonneg s) (by decide : 3 ≠ 0)
      rw [← Real.rpow_natCast (r₀ ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hr₀.le] at hpow
      norm_num at hpow; exact hpow
    have harg_ball : ∀ r' : ℝ, r₀ ≤ r' → arg ∈ Metric.ball ((0, 0), (0 : ℝ)) r' := fun r' hr' ↦ by
      rw [Metric.mem_ball, dist_eq_norm,
        show arg - ((0, 0), (0 : ℝ)) = arg by ext <;> simp, Prod.norm_def, Real.norm_eq_abs]
      have h1 : ‖arg.1‖ < r₀ := by
        calc ‖arg.1‖ ≤ |s| * R := harg_norm
          _ < (r₀ / (2 * R)) * R := mul_lt_mul_of_pos_right hs_r0a hR_pos
          _ = r₀ / 2 := by field_simp [hR_pos.ne']
          _ < r₀ := by linarith
      exact (max_lt h1 hs3_lt).trans_le hr'
    have hbif0 : bifurcationMap γ la ω p h hR arg = (0, 0) := by
      simpa [arg, one_mul] using (hbranch s hs_δ0).2
    have hsol : resFullOp γ la ω p h (lyapunovSchmidtTotal γ la ω p h hR arg) (s ^ 3) = 0 :=
      (hr₁_sub (harg_ball r₁ (min_le_left _ _))).mp hbif0
    have hu2_bd : ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1‖ ≤
        (Cu * (R ^ 2 + R + 1) + Kv) * s ^ 2 := by
      have hev : ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1 - (s ^ 3) • resRightInvCLM hR h‖ ≤
          Cu * (‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|)) :=
        hr₂_sub (harg_ball r₂ (min_le_right _ _))
      have htri := norm_add_le
        ((lyapunovSchmidtU2 γ la ω p h hR arg).1 - (s ^ 3) • resRightInvCLM hR h)
        ((s ^ 3) • resRightInvCLM hR h)
      rw [sub_add_cancel] at htri
      have harg1_sq : ‖arg.1‖ ^ 2 ≤ R ^ 2 * s ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) harg_norm 2
        linarith [show (|s| * R) ^ 2 = R ^ 2 * s ^ 2 by rw [mul_pow, sq_abs]; ring]
      have hs3_le_s : |s| ^ 3 ≤ |s| := by
        rw [show |s| ^ 3 = |s| * |s| ^ 2 by ring]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg s) hs1.le)
          (abs_nonneg s)).trans_eq (mul_one _)
      have harg_eps : |arg.2| * (‖arg.1‖ + |arg.2|) ≤ (R + 1) * s ^ 2 := by
        change |s ^ 3| * (‖arg.1‖ + |s ^ 3|) ≤ (R + 1) * s ^ 2
        rw [abs_pow]
        have hsum1 : |s| * R + |s| ^ 3 ≤ (R + 1) * |s| := by nlinarith [abs_nonneg s]
        calc |s| ^ 3 * (‖arg.1‖ + |s| ^ 3) ≤ |s| ^ 3 * (|s| * R + |s| ^ 3) := by gcongr
          _ ≤ |s| ^ 3 * ((R + 1) * |s|) := by gcongr
          _ = (R + 1) * s ^ 2 * |s| ^ 2 := by rw [← sq_abs s]; ring
          _ ≤ (R + 1) * s ^ 2 * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg s) hs1.le
          _ = (R + 1) * s ^ 2 := by ring
      have hdiff_bd : Cu * (‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|)) ≤
          Cu * (R ^ 2 + R + 1) * s ^ 2 := by
        have h1 : ‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|) ≤ (R ^ 2 + R + 1) * s ^ 2 := by
          linarith [harg1_sq, harg_eps]
        exact (mul_le_mul_of_nonneg_left h1 hCu.le).trans_eq (by ring)
      have hsm : ‖(s ^ 3) • resRightInvCLM hR h‖ ≤ Kv * s ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, show |s| ^ 3 = s ^ 2 * |s| by
          rw [← sq_abs s]; ring]
        have : s ^ 2 * |s| * Kv ≤ s ^ 2 * 1 * Kv := by gcongr
        linarith
      have hsum_s2 : Cu * (R ^ 2 + R + 1) * s ^ 2 + Kv * s ^ 2 =
          (Cu * (R ^ 2 + R + 1) + Kv) * s ^ 2 := by ring
      linarith [htri, hev, hdiff_bd, hsm, hsum_s2]
    have hlead : ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
        PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ K₁ * C₁ * s ^ 2 :=
      (norm_pairModeReal_sub_le k₀ hR.k₀_ne_zero (s * (w s).1, s * (w s).2)
        (s * w₀.1, s * w₀.2)).trans
        ((mul_le_mul_of_nonneg_left hb_s.2.1 (by positivity)).trans_eq (by ring))
    have hasymp : ‖lyapunovSchmidtTotal γ la ω p h hR arg -
        PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 := by
      have heq_sub : lyapunovSchmidtTotal γ la ω p h hR arg -
          PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I) =
          (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
          PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)) +
          (lyapunovSchmidtU2 γ la ω p h hR arg).1 := by
        rw [lyapunovSchmidtTotal_def]; dsimp only [arg]; abel
      rw [heq_sub]
      have htri := norm_add_le
        (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
        PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I))
        (lyapunovSchmidtU2 γ la ω p h hR arg).1
      have hC_ge : (Cu * (R ^ 2 + R + 1) + Kv + K₁ * C₁) * s ^ 2 ≤ C * s ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [hC₁.le]) (sq_nonneg s)
      linarith [htri, hlead, hu2_bd, hC_ge]
    exact ⟨hsol, (lattice_of_resFullOp hR hsol).1, (lattice_of_resFullOp hR hsol).2, hasymp⟩

end TheoremTwo
end Papers.arxiv_2401_14108

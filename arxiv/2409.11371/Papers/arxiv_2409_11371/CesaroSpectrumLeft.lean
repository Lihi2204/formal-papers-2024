module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11371.CesaroLogContinuity
public import Papers.arxiv_2409_11371.CesaroOperator
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.InductiveLimits
public import Papers.arxiv_2409_11371.LogGrowthSpace
public import Papers.arxiv_2409_11371.WeightedSpaces

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_11371.CesaroIntegrals
import Papers.arxiv_2409_11371.CesaroResolvent
import Papers.arxiv_2409_11371.CesaroSpectrumPoint

/-!
# Left Half-Plane Resolvent of the Classical Cesàro Operator on $VH(\mathbb{D})$

This module formalizes the resolvent membership of the open left half-plane
$\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda < 0\} \subseteq \rho(\mathsf{C}; VH(\mathbb{D}))$
via the weighted composition semigroup $S_t$ and Persson's Laplace-transform resolvent identity
(equation (3.16) in Persson / Section 2 of José Bonet's *Cesàro operators on the space of analytic
functions with logarithmic growth*, `arXiv:2409.11371`) under standard Lean axioms.

## Main declarations

* `cesaroSemigroupPhi`, `cesaroSemigroupFun`, `radialWeight_mul_norm_cesaroSemigroupFun_le`:
  the disc self-maps $\varphi_t(z) = \frac{e^{-t} z}{(e^{-t} - 1) z + 1}$ and contraction
  semigroup $(S_t f)(z) = \frac{e^{-t}}{(e^{-t} - 1) z + 1} f(\varphi_t(z))$ on $H_v^\infty$.
* `mem_lchsResolventSet_cesaroLogCLM_of_re_neg`:
  $\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda < 0\} \subseteq
  \rho(\mathsf{C}; VH(\mathbb{D}))$.

## Source correspondence

* `main.tex`, Section 2 (lines 329–349):
  semigroup $S_t$, Persson's identity `(3.16)`, step norm bound, and left half-plane resolvent
  inclusion (`mem_lchsResolventSet_cesaroLogCLM_of_re_neg`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### Left half-plane resolvent ($\mathrm{Re}\,\lambda < 0$) via semigroup $S_t$ -/

section LeftHalfPlaneResolvent

/-- The disc self-map $\varphi_t(z) = \frac{e^{-t} z}{(e^{-t} - 1) z + 1}$ ($t \ge 0$). -/
noncomputable def cesaroSemigroupPhi (t : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (-t) : ℂ) * z / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)

/-- Denominator bound $|(e^{-t} - 1) z + 1| \ge 1 - (1 - e^{-t}) |z|$ for $t \ge 0$ and
$z \in \mathbb{C}$. -/
theorem norm_cesaroSemigroupDen_ge {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    1 - (1 - Real.exp (-t)) * ‖z‖ ≤ ‖(((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖ := by
  have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub := norm_sub_norm_le (1 : ℂ) (-(((Real.exp (-t) - 1 : ℝ) : ℂ) * z))
  rw [norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith),
    neg_sub, sub_neg_eq_add, add_comm] at hsub
  exact hsub

/-- Positivity of $1 - (1 - e^{-t}) |z|$ (in fact $\ge 1 - |z| > 0$) for $t \ge 0$ and $|z| < 1$.
-/
theorem one_sub_cesaroSemigroupDen_pos {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < 1 - (1 - Real.exp (-t)) * ‖z‖ := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [norm_nonneg z]

/-- Nonvanishing of the semigroup denominator $(e^{-t} - 1) z + 1$ on $\mathbb{D}$ for $t \ge 0$. -/
theorem cesaroSemigroupDen_ne_zero {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ < 1) :
    (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ≠ 0 := by
  intro hzero
  have hge := norm_cesaroSemigroupDen_ge ht z
  rw [hzero, norm_zero] at hge
  linarith [one_sub_cesaroSemigroupDen_pos ht hz]

/-- Contraction bound $|\varphi_t(z)| \le |z|$ for $t \ge 0$ and $|z| < 1$. -/
theorem norm_cesaroSemigroupPhi_le {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖cesaroSemigroupPhi t z‖ ≤ ‖z‖ := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - (1 - Real.exp (-t)) * ‖z‖ := one_sub_cesaroSemigroupDen_pos ht hz
  have hden_ge : 1 - (1 - Real.exp (-t)) * ‖z‖ ≤ ‖(((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖ :=
    norm_cesaroSemigroupDen_ge ht z
  have ha_le : Real.exp (-t) ≤ 1 - (1 - Real.exp (-t)) * ‖z‖ := by nlinarith
  dsimp [cesaroSemigroupPhi]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
  calc (Real.exp (-t) * ‖z‖) / ‖(((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖
      ≤ (Real.exp (-t) * ‖z‖) / (1 - (1 - Real.exp (-t)) * ‖z‖) :=
        div_le_div_of_nonneg_left (mul_nonneg hexp_pos.le (norm_nonneg z)) hden_pos hden_ge
    _ ≤ ((1 - (1 - Real.exp (-t)) * ‖z‖) * ‖z‖) / (1 - (1 - Real.exp (-t)) * ‖z‖) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le (norm_nonneg z)) hden_pos.le
    _ = ‖z‖ := mul_div_cancel_left₀ ‖z‖ hden_pos.ne'

/-- Pointwise evaluation of the weighted composition semigroup
$(S_t f)(z) = \frac{e^{-t}}{(e^{-t} - 1) z + 1} f(\varphi_t(z))$. -/
noncomputable def cesaroSemigroupFun (t : ℝ) (f : HolomorphicOnDisc) (z : ℂ) : ℂ :=
  ((Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)) *
    toFunC f (cesaroSemigroupPhi t z)

/-- Pointwise contraction estimate $v(\|z\|) \|(S_t f)(z)\| \le \|f\|_v$ for any disc weight
$v$, $t \ge 0$, and $z \in \mathbb{D}$. -/
theorem radialWeight_mul_norm_cesaroSemigroupFun_le {v : ℝ → ℝ} [IsDiscWeight v]
    (f : WeightedHolomorphicInfty v) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ < 1) :
    v ‖z‖ * ‖cesaroSemigroupFun t f.toHolomorphic z‖ ≤ ‖f‖ := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - (1 - Real.exp (-t)) * ‖z‖ := one_sub_cesaroSemigroupDen_pos ht hz
  have hden_ge := norm_cesaroSemigroupDen_ge ht z
  have ha_le : Real.exp (-t) ≤ 1 - (1 - Real.exp (-t)) * ‖z‖ := by nlinarith
  have hfac_le1 :
      ‖(Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le,
      div_le_one (hden_pos.trans_le hden_ge)]
    exact ha_le.trans hden_ge
  have hphi_le : ‖cesaroSemigroupPhi t z‖ ≤ ‖z‖ := norm_cesaroSemigroupPhi_le ht hz
  have hphi_lt : ‖cesaroSemigroupPhi t z‖ < 1 := hphi_le.trans_lt hz
  have hv_mono : v ‖z‖ ≤ v ‖cesaroSemigroupPhi t z‖ :=
    IsDiscWeight.antitoneOn ⟨norm_nonneg _, hphi_lt⟩ ⟨norm_nonneg _, hz⟩ hphi_le
  dsimp [cesaroSemigroupFun]
  rw [norm_mul]
  calc v ‖z‖ *
        (‖(Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖ *
          ‖toFunC f.toHolomorphic (cesaroSemigroupPhi t z)‖)
      ≤ v ‖cesaroSemigroupPhi t z‖ *
          (1 * ‖toFunC f.toHolomorphic (cesaroSemigroupPhi t z)‖) :=
        mul_le_mul hv_mono
          (mul_le_mul_of_nonneg_right hfac_le1 (norm_nonneg _))
          (by positivity) (IsDiscWeight.pos _ ⟨norm_nonneg _, hphi_lt⟩).le
    _ = v ‖cesaroSemigroupPhi t z‖ * ‖toFunC f.toHolomorphic (cesaroSemigroupPhi t z)‖ := by
          rw [one_mul]
    _ ≤ ‖f‖ := f.radialWeight_mul_norm_le_norm hphi_lt

private noncomputable def cesaroNegHalfPlaneResolventFun (lam : ℂ) (h : HolomorphicOnDisc)
    (z : ℂ) : ℂ :=
  toFunC h z / lam +
    (1 / lam ^ 2) *
      ∫ t in Ioi (0 : ℝ), Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t h z

private lemma integrableOn_exp_cesaroSemigroupFun {lam : ℂ} (hre : lam.re < 0)
    (h : HolomorphicOnDisc) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t h z₀)
      (Ioi (0 : ℝ)) volume := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ by simp [h0] at hre
  have hinv_re : (1 / lam).re < 0 := by
    rw [one_div, Complex.inv_re]
    exact div_neg_of_neg_of_pos hre (Complex.normSq_pos.mpr hlam0)
  let r : ℝ := (‖z₀‖ + 1) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z₀‖ ≤ r := by dsimp [r]; linarith
  let M₀ : ℝ := max (maxModulus h r) 0
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t h z₀)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : 0 ≤ t := ht.le
    have hden0 : (((Real.exp (-t) - 1 : ℝ) : ℂ) * z₀ + 1) ≠ 0 :=
      cesaroSemigroupDen_ne_zero ht0 hz₀
    have hphi_lt : ‖cesaroSemigroupPhi t z₀‖ < 1 :=
      (norm_cesaroSemigroupPhi_le ht0 hz₀).trans_lt hz₀
    have hphi_cont : ContinuousAt (fun s : ℝ ↦ cesaroSemigroupPhi s z₀) t := by
      dsimp [cesaroSemigroupPhi]
      refine ContinuousAt.div ?_ ?_ hden0
      · fun_prop
      · fun_prop
    have hf_cont : ContinuousAt (fun s : ℝ ↦ toFunC h (cesaroSemigroupPhi s z₀)) t :=
      ((differentiableOn_toFunC h).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hphi_lt))).comp
        (f := fun s : ℝ ↦ cesaroSemigroupPhi s z₀) hphi_cont
    have hfac_cont : ContinuousAt
        (fun s : ℝ ↦ (Real.exp (-s) : ℂ) / (((Real.exp (-s) - 1 : ℝ) : ℂ) * z₀ + 1)) t := by
      refine ContinuousAt.div ?_ ?_ hden0
      · fun_prop
      · fun_prop
    have hexp_cont : ContinuousAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) / lam)) t := by fun_prop
    exact (hexp_cont.mul (hfac_cont.mul hf_cont)).continuousWithinAt
  refine ((integrableOn_exp_mul_Ioi hinv_re 0).const_mul M₀).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := ht.le
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden_pos := one_sub_cesaroSemigroupDen_pos ht0 hz₀
  have hden_ge := norm_cesaroSemigroupDen_ge ht0 z₀
  have ha_le : Real.exp (-t) ≤ 1 - (1 - Real.exp (-t)) * ‖z₀‖ := by nlinarith
  have hfac_le1 :
      ‖(Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z₀ + 1)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le,
      div_le_one (hden_pos.trans_le hden_ge)]
    exact ha_le.trans hden_ge
  have hphi_r : ‖cesaroSemigroupPhi t z₀‖ ≤ r :=
    (norm_cesaroSemigroupPhi_le ht0 hz₀).trans hzr
  have hf_le : ‖toFunC h (cesaroSemigroupPhi t z₀)‖ ≤ M₀ :=
    (norm_le_maxModulus_of_norm_le h hphi_r hr1).trans (le_max_left _ _)
  dsimp [cesaroSemigroupFun]
  have hre_mul : ((t : ℂ) / lam).re = (1 / lam).re * t := by
    rw [div_eq_mul_inv, mul_comm, ← one_div]; simp [Complex.mul_re]
  rw [norm_mul, norm_mul, Complex.norm_exp, hre_mul]
  calc Real.exp ((1 / lam).re * t) *
        (‖(Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z₀ + 1)‖ *
          ‖toFunC h (cesaroSemigroupPhi t z₀)‖)
      ≤ Real.exp ((1 / lam).re * t) * (1 * M₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfac_le1 hf_le (norm_nonneg _) zero_le_one)
          (Real.exp_pos _).le
    _ = M₀ * Real.exp ((1 / lam).re * t) := by ring

private lemma differentiableOn_cesaroNegHalfPlaneResolventFun {lam : ℂ} (hre : lam.re < 0)
    (h : HolomorphicOnDisc) :
    DifferentiableOn ℂ (cesaroNegHalfPlaneResolventFun lam h) (ball (0 : ℂ) 1) := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ by simp [h0] at hre
  have hinv_re : (1 / lam).re < 0 := by
    rw [one_div, Complex.inv_re]
    exact div_neg_of_neg_of_pos hre (Complex.normSq_pos.mpr hlam0)
  intro z₀ hz₀
  have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let r : ℝ := (‖z₀‖ + 1) / 2
  let δ : ℝ := (1 - ‖z₀‖) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hball_r : ∀ z ∈ ball z₀ δ, ‖z‖ ≤ r := fun z hz ↦ by
    have hdz : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
    dsimp [r, δ] at hdz ⊢; linarith
  let h' : HolomorphicOnDisc :=
    ofHolomorphicOn (deriv (toFunC h)) ((differentiableOn_toFunC h).deriv isOpen_ball)
  let M₀ : ℝ := max (maxModulus h r) 0
  let M₁ : ℝ := max (maxModulus h' r) 0
  let C_d : ℝ := (1 / (1 - r) ^ 2) * M₀ + (1 / (1 - r) ^ 2) * M₁
  let F : ℂ → ℝ → ℂ := fun z t ↦ Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t h z
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    Complex.exp ((t : ℂ) / lam) *
      (((-((Real.exp (-t) : ℂ) * ((Real.exp (-t) - 1 : ℝ) : ℂ))) /
          (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ^ 2) *
          toFunC h (cesaroSemigroupPhi t z) +
        ((Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)) *
          (deriv (toFunC h) (cesaroSemigroupPhi t z) *
            ((Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ^ 2)))
  have hF_meas : ∀ z ∈ ball z₀ δ,
      AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) := fun z hz ↦
    (integrableOn_exp_cesaroSemigroupFun hre h ((hball_r z hz).trans_lt hr1)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : 0 ≤ t := ht.le
    have hden0 : (((Real.exp (-t) - 1 : ℝ) : ℂ) * z₀ + 1) ≠ 0 :=
      cesaroSemigroupDen_ne_zero ht0 hz₀_norm
    have hphi_lt : ‖cesaroSemigroupPhi t z₀‖ < 1 :=
      (norm_cesaroSemigroupPhi_le ht0 hz₀_norm).trans_lt hz₀_norm
    have hphi_cont : ContinuousAt (fun s : ℝ ↦ cesaroSemigroupPhi s z₀) t := by
      dsimp [cesaroSemigroupPhi]
      refine ContinuousAt.div ?_ ?_ hden0
      · fun_prop
      · fun_prop
    have hf_cont : ContinuousAt (fun s : ℝ ↦ toFunC h (cesaroSemigroupPhi s z₀)) t :=
      ((differentiableOn_toFunC h).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hphi_lt))).comp
        (f := fun s : ℝ ↦ cesaroSemigroupPhi s z₀) hphi_cont
    have hdf_cont : ContinuousAt (fun s : ℝ ↦ deriv (toFunC h) (cesaroSemigroupPhi s z₀)) t :=
      (((differentiableOn_toFunC h).deriv isOpen_ball).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hphi_lt))).comp
        (f := fun s : ℝ ↦ cesaroSemigroupPhi s z₀) hphi_cont
    have hfac1 : ContinuousAt
        (fun s : ℝ ↦ (-((Real.exp (-s) : ℂ) * ((Real.exp (-s) - 1 : ℝ) : ℂ))) /
          (((Real.exp (-s) - 1 : ℝ) : ℂ) * z₀ + 1) ^ 2) t := by
      refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 hden0)
      · fun_prop
      · fun_prop
    have hfac2 : ContinuousAt
        (fun s : ℝ ↦ (Real.exp (-s) : ℂ) / (((Real.exp (-s) - 1 : ℝ) : ℂ) * z₀ + 1)) t := by
      refine ContinuousAt.div ?_ ?_ hden0
      · fun_prop
      · fun_prop
    have hfac3 : ContinuousAt
        (fun s : ℝ ↦ (Real.exp (-s) : ℂ) / (((Real.exp (-s) - 1 : ℝ) : ℂ) * z₀ + 1) ^ 2) t := by
      refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 hden0)
      · fun_prop
      · fun_prop
    have hexp_cont : ContinuousAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) / lam)) t := by fun_prop
    exact
      (hexp_cont.mul ((hfac1.mul hf_cont).add (hfac2.mul (hdf_cont.mul hfac3)))).continuousWithinAt
  have hF_int : Integrable (F z₀) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_cesaroSemigroupFun hre h hz₀_norm
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ ball z₀ δ,
      ‖F' z t‖ ≤ C_d * Real.exp ((1 / lam).re * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : 0 ≤ t := ht.le
    have hzr : ‖z‖ ≤ r := hball_r z hz
    have hz1 : ‖z‖ < 1 := hzr.trans_lt hr1
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hden_ge1r : 1 - r ≤ ‖(((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖ := by
      have h1 := norm_cesaroSemigroupDen_ge ht0 z
      have h2 : 1 - r ≤ 1 - (1 - Real.exp (-t)) * ‖z‖ := by nlinarith [norm_nonneg z]
      exact h2.trans h1
    have hden_sq : (1 - r) ^ 2 ≤ ‖(((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖ ^ 2 :=
      pow_le_pow_left₀ h1r_pos.le hden_ge1r 2
    have hden_sq_pos : 0 < (1 - r) ^ 2 := pow_pos h1r_pos 2
    have hfac1_le : ‖(-((Real.exp (-t) : ℂ) * ((Real.exp (-t) - 1 : ℝ) : ℂ))) /
        (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ^ 2‖ ≤ 1 / (1 - r) ^ 2 := by
      rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hexp_pos.le, Real.norm_of_nonpos (by linarith)]
      refine div_le_div₀ zero_le_one ?_ hden_sq_pos hden_sq
      nlinarith
    have hfac2_le : ‖(Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖ ≤ 1 := by
      have ha_le : Real.exp (-t) ≤ 1 - (1 - Real.exp (-t)) * ‖z‖ := by nlinarith
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le,
        div_le_one (h1r_pos.trans_le hden_ge1r)]
      exact ha_le.trans (norm_cesaroSemigroupDen_ge ht0 z)
    have hfac3_le : ‖(Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ^ 2‖ ≤
        1 / (1 - r) ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
      exact div_le_div₀ zero_le_one hexp_le1 hden_sq_pos hden_sq
    have hphi_r : ‖cesaroSemigroupPhi t z‖ ≤ r := (norm_cesaroSemigroupPhi_le ht0 hz1).trans hzr
    have hf_le : ‖toFunC h (cesaroSemigroupPhi t z)‖ ≤ M₀ :=
      (norm_le_maxModulus_of_norm_le h hphi_r hr1).trans (le_max_left _ _)
    have hdf_le : ‖deriv (toFunC h) (cesaroSemigroupPhi t z)‖ ≤ M₁ := by
      have hval : toFunC h' (cesaroSemigroupPhi t z) = deriv (toFunC h) (cesaroSemigroupPhi t z) :=
        toFunC_ofHolomorphicOn _ _ (hphi_r.trans_lt hr1)
      rw [← hval]
      exact (norm_le_maxModulus_of_norm_le h' hphi_r hr1).trans (le_max_left _ _)
    dsimp [F']
    have hre_mul : ((t : ℂ) / lam).re = (1 / lam).re * t := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]; simp [Complex.mul_re]
    rw [norm_mul, Complex.norm_exp, hre_mul]
    have hsum_le : ‖((-((Real.exp (-t) : ℂ) * ((Real.exp (-t) - 1 : ℝ) : ℂ))) /
          (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ^ 2) *
          toFunC h (cesaroSemigroupPhi t z) +
        ((Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)) *
          (deriv (toFunC h) (cesaroSemigroupPhi t z) *
            ((Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ^ 2))‖ ≤ C_d := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      dsimp [C_d]
      refine add_le_add (mul_le_mul hfac1_le hf_le (norm_nonneg _) (by positivity)) ?_
      calc ‖(Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1)‖ *
            (‖deriv (toFunC h) (cesaroSemigroupPhi t z)‖ *
              ‖(Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ^ 2‖)
          ≤ 1 * (M₁ * (1 / (1 - r) ^ 2)) :=
            mul_le_mul hfac2_le
              (mul_le_mul hdf_le hfac3_le (norm_nonneg _) (le_max_right _ _))
              (by positivity) zero_le_one
        _ = (1 / (1 - r) ^ 2) * M₁ := by ring
    calc Real.exp ((1 / lam).re * t) * ‖_‖
        ≤ Real.exp ((1 / lam).re * t) * C_d :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = C_d * Real.exp ((1 / lam).re * t) := by ring
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ ball z₀ δ,
      HasDerivAt (F · t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : 0 ≤ t := ht.le
    have hz1 : ‖z‖ < 1 := (hball_r z hz).trans_lt hr1
    have hden0 : (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ≠ 0 := cesaroSemigroupDen_ne_zero ht0 hz1
    have hphi_lt : ‖cesaroSemigroupPhi t z‖ < 1 :=
      (norm_cesaroSemigroupPhi_le ht0 hz1).trans_lt hz1
    have hden_at : HasDerivAt (fun u : ℂ ↦ ((Real.exp (-t) - 1 : ℝ) : ℂ) * u + 1)
        ((Real.exp (-t) - 1 : ℝ) : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul ((Real.exp (-t) - 1 : ℝ) : ℂ)).add_const (1 : ℂ)
    have hfac_at : HasDerivAt
        (fun u : ℂ ↦ (Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * u + 1))
        ((-((Real.exp (-t) : ℂ) * ((Real.exp (-t) - 1 : ℝ) : ℂ))) /
          (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ^ 2) z := by
      refine ((hasDerivAt_const z (Real.exp (-t) : ℂ)).div hden_at hden0).congr_deriv ?_
      ring
    have hphi_at : HasDerivAt (cesaroSemigroupPhi t)
        ((Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * z + 1) ^ 2) z := by
      refine (((hasDerivAt_id z).const_mul (Real.exp (-t) : ℂ)).div hden_at hden0).congr_deriv ?_
      simp only [id_eq]; ring
    have hf_at := ((differentiableOn_toFunC h).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hphi_lt))).hasDerivAt.comp z hphi_at
    exact ((hfac_at.mul hf_at).const_mul (Complex.exp ((t : ℂ) / lam)))
  have hint_at := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ hδ)
    (Filter.mem_of_superset (ball_mem_nhds z₀ hδ) hF_meas)
    hF_int hF'_meas hbound ((integrableOn_exp_mul_Ioi hinv_re 0).const_mul C_d) hdiff).2
  have hh_at := ((differentiableOn_toFunC h).differentiableAt (isOpen_ball.mem_nhds hz₀)).div_const
    lam
  exact (hh_at.fun_add (hint_at.const_mul (1 / lam ^ 2)).differentiableAt).differentiableWithinAt

private lemma ofReal_pos_cpow_eq_exp {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (a : ℂ) ^ w = Complex.exp ((Real.log a : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.ofReal_log ha.le]

private lemma continuousOn_ofReal_cpow_Ici {α : ℂ} (hα : 0 < α.re) :
    ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ α) (Ici (0 : ℝ)) := by
  have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  intro s hs
  rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
  · rw [ContinuousWithinAt, Complex.ofReal_zero, Complex.zero_cpow hα0,
      tendsto_zero_iff_norm_tendsto_zero]
    have hrpow : Tendsto (fun u : ℝ ↦ u ^ α.re) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hα.le).tendsto 0
      rw [Real.zero_rpow hα.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine hrpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 ≤ u)
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [Complex.ofReal_zero, Complex.zero_cpow hα0, norm_zero, Real.zero_rpow hα.ne']
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
  · exact (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
      (Or.inl (by simp [hs_pos]))).continuousWithinAt

private lemma toFunC_cesaroResolventFormula_eq_negHalfPlane (h : HolomorphicOnDisc) {lam : ℂ}
    (hre : lam.re < 0) (hlam0 : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (1 / lam).re - 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (cesaroResolventFormula h lam hlam0 hm) z =
      cesaroNegHalfPlaneResolventFun lam h z := by
  have hinv_re : (1 / lam).re < 0 := by
    rw [one_div, Complex.inv_re]
    exact div_neg_of_neg_of_pos hre (Complex.normSq_pos.mpr hlam0)
  have hre_lt1 : (1 / lam).re < 1 := by linarith
  have hα_re : 0 < (-(1 / lam)).re := by rw [Complex.neg_re]; linarith
  have hreal : ∀ x ∈ Ioo (0 : ℝ) 1,
      toFunC (cesaroResolventFormula h lam hlam0 hm) (x : ℂ) =
        cesaroNegHalfPlaneResolventFun lam h (x : ℂ) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
    have hx_norm : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
    rw [toFunC_cesaroResolventFormula_ofReal h lam hlam0 hm hre_lt1 hx]
    dsimp [cesaroNegHalfPlaneResolventFun]
    congr 1
    let r : ℝ := (x + 1) / 2
    have hxr : x < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hr0 : 0 < r := by linarith
    let g : ℝ → ℂ := fun s ↦
      (s : ℂ) ^ (-(1 / lam)) * (1 - (s : ℂ)) ^ (1 / lam - 1) * toFunC h (s : ℂ)
    have hg_cont : ContinuousOn g (Icc (0 : ℝ) r) := by
      have hc1 : ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ (-(1 / lam))) (Icc (0 : ℝ) r) :=
        (continuousOn_ofReal_cpow_Ici hα_re).mono fun s hs ↦ hs.1
      have hc2 : ContinuousOn (fun s : ℝ ↦ (1 - (s : ℂ)) ^ (1 / lam - 1)) (Icc (0 : ℝ) r) := by
        intro s hs
        have h1s : 0 < 1 - s := by linarith [hs.2]
        exact (ContinuousAt.cpow (continuous_const.sub Complex.continuous_ofReal).continuousAt
          continuousAt_const (Or.inl (by simp [h1s]))).continuousWithinAt
      have hc3 : ContinuousOn (fun s : ℝ ↦ toFunC h (s : ℂ)) (Icc (0 : ℝ) r) :=
        (differentiableOn_toFunC h).continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun s hs ↦ mem_ball_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2.trans_lt hr1)
      exact (hc1.mul hc2).mul hc3
    let clamp : ℝ → ℝ := fun s ↦ max 0 (min s r)
    have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc (0 : ℝ) r := fun s ↦
      ⟨le_max_left _ _, max_le hr0.le (min_le_right _ _)⟩
    have hclamp_eq : ∀ s ∈ Icc (0 : ℝ) r, clamp s = s := fun s hs ↦ by
      dsimp [clamp]; rw [min_eq_left hs.2, max_eq_right hs.1]
    let g_ext : ℝ → ℂ := fun s ↦ g (clamp s)
    have hg_ext_cont : Continuous g_ext :=
      hg_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp_mem
    let den : ℝ → ℝ := fun t ↦ (Real.exp (-t) - 1) * x + 1
    let ψ : ℝ → ℝ := fun t ↦ Real.exp (-t) * x / den t
    let ψ' : ℝ → ℝ := fun t ↦ -(Real.exp (-t) * x * (1 - x)) / (den t) ^ 2
    have hden_pos : ∀ t : ℝ, 0 ≤ t → 0 < den t := fun t ht ↦ by
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
      have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp [den]; nlinarith
    have hψ_pos : ∀ t : ℝ, 0 ≤ t → 0 < ψ t := fun t ht ↦
      div_pos (mul_pos (Real.exp_pos (-t)) hx0) (hden_pos t ht)
    have hψ_le_x : ∀ t : ℝ, 0 ≤ t → ψ t ≤ x := fun t ht ↦ by
      have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hd := hden_pos t ht
      dsimp [ψ]
      rw [div_le_iff₀ hd]
      dsimp [den]
      nlinarith [mul_nonneg (sub_nonneg.mpr hexp_le1) hx0.le]
    have h1ψ_eq : ∀ t : ℝ, 0 ≤ t → 1 - ψ t = (1 - x) / den t := fun t ht ↦ by
      have hd := (hden_pos t ht).ne'
      dsimp only [ψ]
      rw [one_sub_div hd]
      dsimp only [den]; congr 1; ring
    have hψ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
      have hd0 : den t ≠ 0 := (hden_pos t ht).ne'
      have hexp_at : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((hasDerivAt_id t).neg.exp).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
      have hnum_at : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * x) (-Real.exp (-t) * x) t :=
        hexp_at.mul_const x
      have hden_at : HasDerivAt den (-Real.exp (-t) * x) t := by
        simpa [den] using ((hexp_at.sub_const 1).mul_const x).add_const 1
      refine (hnum_at.div hden_at hd0).congr_deriv ?_
      dsimp [den, ψ']; congr 1; ring
    have hψ_tendsto : Tendsto ψ atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hnum0 : Tendsto (fun t : ℝ ↦ Real.exp (-t) * x) atTop (𝓝 (0 * x)) :=
        hexp0.mul_const x
      have hden_lim : Tendsto den atTop (𝓝 ((0 - 1) * x + 1)) :=
        ((hexp0.sub_const 1).mul_const x).add_const 1
      have hlim := hnum0.div hden_lim (by linarith)
      rw [zero_mul, zero_div] at hlim
      exact hlim.congr fun _ ↦ rfl
    let P : ℝ → ℂ := fun u ↦ ∫ s in (0 : ℝ)..u, g_ext s
    let c_pre : ℂ := -((x : ℂ) ^ (1 / lam - 1) * (1 - (x : ℂ)) ^ (-(1 / lam)))
    let H : ℝ → ℂ := fun t ↦ c_pre * P (ψ t)
    have hH_cont0 : ContinuousWithinAt H (Ici (0 : ℝ)) 0 := by
      have hP_cont : Continuous P :=
        (intervalIntegral.differentiable_integral_of_continuous hg_ext_cont (a := 0)).continuous
      have hψ_at0 : ContinuousAt ψ 0 := (hψ_deriv 0 le_rfl).continuousAt
      exact (continuousAt_const.mul (hP_cont.continuousAt.comp hψ_at0)).continuousWithinAt
    have hH_tendsto : Tendsto H atTop (𝓝 0) := by
      have hP_cont : Continuous P :=
        (intervalIntegral.differentiable_integral_of_continuous hg_ext_cont (a := 0)).continuous
      have hlim := ((hP_cont.tendsto 0).comp hψ_tendsto).const_mul c_pre
      simpa [H, P] using hlim
    have hH_deriv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt H (Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t h (x : ℂ)) t := by
      intro t ht
      have ht0 : 0 ≤ t := ht.le
      have hP_at : HasDerivAt P (g_ext (ψ t)) (ψ t) :=
        (hg_ext_cont.integral_hasStrictDerivAt 0 (ψ t)).hasDerivAt
      have hcomp : HasDerivAt (fun s : ℝ ↦ P (ψ s)) (ψ' t • g_ext (ψ t)) t :=
        hP_at.scomp t (hψ_deriv t ht0)
      have hmul_at : HasDerivAt H (c_pre * (ψ' t • g_ext (ψ t))) t :=
        hcomp.const_mul c_pre
      refine hmul_at.congr_deriv ?_
      have hψ_mem : ψ t ∈ Icc (0 : ℝ) r :=
        ⟨(hψ_pos t ht0).le, (hψ_le_x t ht0).trans hxr.le⟩
      have hg_val : g_ext (ψ t) = g (ψ t) := congrArg g (hclamp_eq (ψ t) hψ_mem)
      rw [hg_val, Complex.real_smul]
      dsimp [c_pre, g]
      have hd_pos : 0 < den t := hden_pos t ht0
      have hψp : 0 < ψ t := hψ_pos t ht0
      have h1ψ_pos : 0 < 1 - ψ t := by rw [h1ψ_eq t ht0]; exact div_pos h1x_pos hd_pos
      have hnψ'_pos : 0 < -ψ' t := by
        dsimp [ψ']
        rw [neg_div, neg_neg]
        exact div_pos (mul_pos (mul_pos (Real.exp_pos (-t)) hx0) h1x_pos) (pow_pos hd_pos 2)
      have hlog_ψ : Real.log (ψ t) = -t + Real.log x - Real.log (den t) := by
        dsimp [ψ]
        rw [Real.log_div (mul_pos (Real.exp_pos (-t)) hx0).ne' hd_pos.ne',
          Real.log_mul (Real.exp_pos (-t)).ne' hx0.ne', Real.log_exp]
      have hlog_1ψ : Real.log (1 - ψ t) = Real.log (1 - x) - Real.log (den t) := by
        rw [h1ψ_eq t ht0, Real.log_div h1x_pos.ne' hd_pos.ne']
      have hlog_nψ' : Real.log (-ψ' t) =
          -t + Real.log x + Real.log (1 - x) - 2 * Real.log (den t) := by
        dsimp [ψ']
        rw [neg_div, neg_neg,
          Real.log_div (mul_pos (mul_pos (Real.exp_pos (-t)) hx0) h1x_pos).ne'
            (pow_pos hd_pos 2).ne',
          Real.log_mul (mul_pos (Real.exp_pos (-t)) hx0).ne' h1x_pos.ne',
          Real.log_mul (Real.exp_pos (-t)).ne' hx0.ne', Real.log_exp, Real.log_pow]
        push_cast; ring
      have hnψ'_exp : ((-ψ' t : ℝ) : ℂ) = Complex.exp (Real.log (-ψ' t)) := by
        rw [← Complex.ofReal_exp, Real.exp_log hnψ'_pos]
      have h1_sub_x : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
      have h1_sub_ψ : (1 : ℂ) - (ψ t : ℂ) = ((1 - ψ t : ℝ) : ℂ) := by push_cast; ring
      have hprod_eq :
          -((x : ℂ) ^ (1 / lam - 1) * (1 - (x : ℂ)) ^ (-(1 / lam))) *
            ((ψ' t : ℂ) * ((ψ t : ℂ) ^ (-(1 / lam)) * (1 - (ψ t : ℂ)) ^ (1 / lam - 1))) =
          Complex.exp ((t : ℂ) / lam) *
            ((Real.exp (-t) : ℂ) / (((Real.exp (-t) - 1 : ℝ) : ℂ) * (x : ℂ) + 1)) := by
        have hsign :
            -((x : ℂ) ^ (1 / lam - 1) * (1 - (x : ℂ)) ^ (-(1 / lam))) *
              ((ψ' t : ℂ) * ((ψ t : ℂ) ^ (-(1 / lam)) * (1 - (ψ t : ℂ)) ^ (1 / lam - 1))) =
            (x : ℂ) ^ (1 / lam - 1) * (1 - (x : ℂ)) ^ (-(1 / lam)) * ((-ψ' t : ℝ) : ℂ) *
              (ψ t : ℂ) ^ (-(1 / lam)) * (1 - (ψ t : ℂ)) ^ (1 / lam - 1) := by
          push_cast; ring
        rw [hsign, h1_sub_x, h1_sub_ψ,
          ofReal_pos_cpow_eq_exp hx0, ofReal_pos_cpow_eq_exp h1x_pos, hnψ'_exp,
          ofReal_pos_cpow_eq_exp hψp, ofReal_pos_cpow_eq_exp h1ψ_pos,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
          hlog_ψ, hlog_1ψ, hlog_nψ']
        have hexp_sum :
            (Real.log x : ℂ) * (1 / lam - 1) + (Real.log (1 - x) : ℂ) * -(1 / lam) +
              (((-t + Real.log x + Real.log (1 - x) - 2 * Real.log (den t) : ℝ) : ℂ)) +
              (((-t + Real.log x - Real.log (den t) : ℝ) : ℂ)) * -(1 / lam) +
              (((Real.log (1 - x) - Real.log (den t) : ℝ) : ℂ)) * (1 / lam - 1) =
            (t : ℂ) / lam + (((-t - Real.log (den t) : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hexp_sum, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_sub,
          Real.exp_log hd_pos]
        have hden_c : ((den t : ℝ) : ℂ) = ((Real.exp (-t) - 1 : ℝ) : ℂ) * (x : ℂ) + 1 := by
          dsimp [den]; push_cast; ring
        rw [Complex.ofReal_div, hden_c]
      have hphi_c : (ψ t : ℂ) = cesaroSemigroupPhi t (x : ℂ) := by
        dsimp [ψ, den, cesaroSemigroupPhi]; push_cast; ring
      calc -((x : ℂ) ^ (1 / lam - 1) * (1 - (x : ℂ)) ^ (-(1 / lam))) *
              ((ψ' t : ℂ) * ((ψ t : ℂ) ^ (-(1 / lam)) * (1 - (ψ t : ℂ)) ^ (1 / lam - 1) *
                toFunC h (ψ t : ℂ)))
          = (-((x : ℂ) ^ (1 / lam - 1) * (1 - (x : ℂ)) ^ (-(1 / lam))) *
              ((ψ' t : ℂ) * ((ψ t : ℂ) ^ (-(1 / lam)) * (1 - (ψ t : ℂ)) ^ (1 / lam - 1)))) *
              toFunC h (ψ t : ℂ) := by ring
        _ = Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t h (x : ℂ) := by
              rw [hprod_eq, hphi_c]; dsimp [cesaroSemigroupFun]; ring
    have hint_eq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hH_cont0 hH_deriv
      (integrableOn_exp_cesaroSemigroupFun hre h hx_norm) hH_tendsto
    have hψ0 : ψ 0 = x := by dsimp [ψ, den]; simp
    have hP_x : P x = ∫ s in (0 : ℝ)..x, g s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx0.le] at hs
      exact congrArg g (hclamp_eq s ⟨hs.1, hs.2.trans hxr.le⟩)
    have hH0 : (0 : ℂ) - H 0 =
        (x : ℂ) ^ (1 / lam - 1) * (1 - (x : ℂ)) ^ (-(1 / lam)) * ∫ s in (0 : ℝ)..x, g s := by
      dsimp [H, c_pre]; rw [hψ0, hP_x]; ring
    rw [hH0] at hint_eq
    rw [hint_eq]
    dsimp [g]; ring
  have hfreq := frequently_real_Ioo_nhdsNE
    (P := fun w ↦ toFunC (cesaroResolventFormula h lam hlam0 hm) w =
      cesaroNegHalfPlaneResolventFun lam h w) hreal
  exact (analyticOnNhd_toFunC _).eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_cesaroNegHalfPlaneResolventFun hre h).analyticOnNhd isOpen_ball)
    (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_zero_iff.mpr (by norm_num)) hfreq (mem_ball_zero_iff.mpr hz)

private lemma memWeightedInfty_cesaroNegHalfPlaneStep {lam : ℂ} (hre : lam.re < 0)
    (hlam0 : lam ≠ 0) (k : ℕ) (f : WeightedHolomorphicInfty (logWeight k))
    (hm : ((zeroMultiplicityAtOrigin f.toHolomorphic : ℕ) : ℝ) > (1 / lam).re - 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    logWeight k ‖z‖ * ‖toFunC (cesaroResolventFormula f.toHolomorphic lam hlam0 hm) z‖ ≤
      (‖lam‖⁻¹ + ‖lam‖⁻¹ ^ 2 * (-(1 / lam).re)⁻¹) * ‖f‖ := by
  have hinv_re : (1 / lam).re < 0 := by
    rw [one_div, Complex.inv_re]
    exact div_neg_of_neg_of_pos hre (Complex.normSq_pos.mpr hlam0)
  have hneg_pos : 0 < -(1 / lam).re := neg_pos.mpr hinv_re
  have hwt_pos : 0 < logWeight k ‖z‖ := logWeight_pos k hz
  rw [toFunC_cesaroResolventFormula_eq_negHalfPlane f.toHolomorphic hre hlam0 hm hz]
  dsimp [cesaroNegHalfPlaneResolventFun]
  have htri : logWeight k ‖z‖ *
      ‖toFunC f.toHolomorphic z / lam +
        (1 / lam ^ 2) *
          ∫ t in Ioi (0 : ℝ),
            Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖ ≤
      logWeight k ‖z‖ * ‖toFunC f.toHolomorphic z / lam‖ +
        logWeight k ‖z‖ *
          ‖(1 / lam ^ 2) *
            ∫ t in Ioi (0 : ℝ),
              Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hwt_pos.le
  have hterm1 : logWeight k ‖z‖ * ‖toFunC f.toHolomorphic z / lam‖ ≤ ‖lam‖⁻¹ * ‖f‖ := by
    rw [norm_div]
    calc logWeight k ‖z‖ * (‖toFunC f.toHolomorphic z‖ / ‖lam‖)
        = ‖lam‖⁻¹ * (logWeight k ‖z‖ * ‖toFunC f.toHolomorphic z‖) := by ring
      _ ≤ ‖lam‖⁻¹ * ‖f‖ :=
          mul_le_mul_of_nonneg_left (f.radialWeight_mul_norm_le_norm hz) (by positivity)
  have hint_norm :
      logWeight k ‖z‖ *
        ‖∫ t in Ioi (0 : ℝ),
          Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖ ≤
        (-(1 / lam).re)⁻¹ * ‖f‖ := by
    have hint1 : IntegrableOn
        (fun t : ℝ ↦ ‖Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖)
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_cesaroSemigroupFun hre f.toHolomorphic hz).norm
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ (‖f‖ / logWeight k ‖z‖) * Real.exp ((1 / lam).re * t))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi hinv_re 0).const_mul _
    have hmono : ∫ t in Ioi (0 : ℝ),
        ‖Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖ ≤
        ∫ t in Ioi (0 : ℝ), (‖f‖ / logWeight k ‖z‖) * Real.exp ((1 / lam).re * t) := by
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp, show ((t : ℂ) / lam).re = (1 / lam).re * t by
        rw [div_eq_mul_inv, mul_comm, ← one_div]; simp [Complex.mul_re],
        mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [le_div_iff₀' hwt_pos]
      exact radialWeight_mul_norm_cesaroSemigroupFun_le f ht.le hz
    have hval : ∫ t in Ioi (0 : ℝ), Real.exp ((1 / lam).re * t) = (-(1 / lam).re)⁻¹ := by
      rw [integral_exp_mul_Ioi hinv_re 0, mul_zero, Real.exp_zero, neg_div, one_div, inv_neg]
    calc logWeight k ‖z‖ *
          ‖∫ t in Ioi (0 : ℝ),
            Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖
        ≤ logWeight k ‖z‖ *
            ∫ t in Ioi (0 : ℝ),
              ‖Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hwt_pos.le
      _ ≤ logWeight k ‖z‖ *
            ∫ t in Ioi (0 : ℝ), (‖f‖ / logWeight k ‖z‖) * Real.exp ((1 / lam).re * t) :=
          mul_le_mul_of_nonneg_left hmono hwt_pos.le
      _ = logWeight k ‖z‖ * ((‖f‖ / logWeight k ‖z‖) * (-(1 / lam).re)⁻¹) := by
          rw [MeasureTheory.integral_const_mul, hval]
      _ = (-(1 / lam).re)⁻¹ * ‖f‖ := by field_simp [hwt_pos.ne']
  have hterm2 : logWeight k ‖z‖ *
      ‖(1 / lam ^ 2) *
        ∫ t in Ioi (0 : ℝ),
          Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖ ≤
      (‖lam‖⁻¹ ^ 2 * (-(1 / lam).re)⁻¹) * ‖f‖ := by
    rw [norm_mul, one_div, norm_inv, norm_pow, ← inv_pow]
    calc logWeight k ‖z‖ *
          (‖lam‖⁻¹ ^ 2 *
            ‖∫ t in Ioi (0 : ℝ),
              Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖)
        = ‖lam‖⁻¹ ^ 2 *
            (logWeight k ‖z‖ *
              ‖∫ t in Ioi (0 : ℝ),
                Complex.exp ((t : ℂ) / lam) * cesaroSemigroupFun t f.toHolomorphic z‖) := by ring
      _ ≤ ‖lam‖⁻¹ ^ 2 * ((-(1 / lam).re)⁻¹ * ‖f‖) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = (‖lam‖⁻¹ ^ 2 * (-(1 / lam).re)⁻¹) * ‖f‖ := by ring
  exact htri.trans ((add_le_add hterm1 hterm2).trans_eq (add_mul _ _ _).symm)

/-- The open left half-plane $\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda < 0\}$ is contained
in the resolvent set $\rho(\mathsf{C}; VH(\mathbb{D}))$. -/
theorem mem_lchsResolventSet_cesaroLogCLM_of_re_neg {lam : ℂ} (hre : lam.re < 0) :
    lam ∈ lchsResolventSet cesaroLogCLM := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ by simp [h0] at hre
  have hinv_re : (1 / lam).re < 0 := by
    rw [one_div, Complex.inv_re]
    exact div_neg_of_neg_of_pos hre (Complex.normSq_pos.mpr hlam0)
  have hnat : ∀ n : ℕ, lam ≠ 1 / (((n + 1 : ℕ) : ℂ)) := by
    intro n heq
    have hn0 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hpos : 0 < (1 / (((n + 1 : ℕ) : ℂ))).re := by
      rw [one_div, Complex.inv_re, Complex.natCast_re]
      exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (Complex.normSq_pos.mpr hn0)
    rw [heq] at hre
    linarith
  have hinj := injective_sub_cesaroHolomorphicCLM hnat
  have hm_all : ∀ g : HolomorphicOnDisc,
      ((zeroMultiplicityAtOrigin g : ℕ) : ℝ) > (1 / lam).re - 1 :=
    fun g ↦ by linarith [Nat.cast_nonneg (α := ℝ) (zeroMultiplicityAtOrigin g)]
  let R_hol : HolomorphicOnDisc → HolomorphicOnDisc :=
    fun g ↦ cesaroResolventFormula g lam hlam0 (hm_all g)
  have hR_eq : ∀ g : HolomorphicOnDisc,
      (lam • ContinuousLinearMap.id ℂ HolomorphicOnDisc - cesaroHolomorphicCLM) (R_hol g) = g :=
    fun g ↦ cesaroResolventFormula_eq g lam hlam0 (hm_all g)
  have hR_add : ∀ g₁ g₂ : HolomorphicOnDisc, R_hol (g₁ + g₂) = R_hol g₁ + R_hol g₂ :=
    fun g₁ g₂ ↦ hinj (by rw [map_add, hR_eq, hR_eq, hR_eq])
  have hR_smul : ∀ (c : ℂ) (g : HolomorphicOnDisc), R_hol (c • g) = c • R_hol g :=
    fun c g ↦ hinj (by rw [map_smul, hR_eq, hR_eq])
  let C_lam : ℝ := ‖lam‖⁻¹ + ‖lam‖⁻¹ ^ 2 * (-(1 / lam).re)⁻¹
  let stepCLM (k : ℕ) :
      WeightedHolomorphicInfty (logWeight k) →L[ℂ] WeightedHolomorphicInfty (logWeight k) :=
    let toLin : WeightedHolomorphicInfty (logWeight k) →ₗ[ℂ]
        WeightedHolomorphicInfty (logWeight k) :=
      { toFun := fun f ↦
          ⟨⟨R_hol f.toHolomorphic,
            (mem_weightedInftySubmodule_iff (logWeight k)).mpr
              (memWeightedInfty_iff.mpr ⟨C_lam * ‖f‖, fun z hz ↦
                memWeightedInfty_cesaroNegHalfPlaneStep hre hlam0 k f (hm_all _) hz⟩)⟩⟩
        map_add' := fun f g ↦ WeightedHolomorphicInfty.ext (by
          change R_hol (f + g).toHolomorphic = _
          rw [WeightedHolomorphicInfty.toHolomorphic_add, hR_add]; rfl)
        map_smul' := fun c f ↦ WeightedHolomorphicInfty.ext (by
          change R_hol (c • f).toHolomorphic = _
          rw [WeightedHolomorphicInfty.toHolomorphic_smul, hR_smul]; rfl) }
    LinearMap.mkContinuous toLin C_lam fun f ↦
      WeightedHolomorphicInfty.norm_le_iff.mpr fun z hz ↦
        memWeightedInfty_cesaroNegHalfPlaneStep hre hlam0 k f (hm_all _) hz
  have hmem_log : ∀ f : LogGrowthHolomorphic, R_hol f.toHolomorphic ∈ logGrowthSubmodule :=
    fun f ↦ by
      obtain ⟨k, hk⟩ := mem_logGrowthSubmodule_iff.mp f.toSubtype.2
      exact mem_logGrowthSubmodule_iff.mpr ⟨k,
        (stepCLM k ⟨⟨f.toHolomorphic,
          (mem_weightedInftySubmodule_iff (logWeight k)).mpr hk⟩⟩).toSubtype.2⟩
  let R_lin : LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic :=
    { toFun := fun f ↦ ⟨⟨R_hol f.toHolomorphic, hmem_log f⟩⟩
      map_add' := fun f g ↦ LogGrowthHolomorphic.ext (by
        change R_hol (f + g).toHolomorphic = _
        rw [LogGrowthHolomorphic.toHolomorphic_add, hR_add]; rfl)
      map_smul' := fun c f ↦ LogGrowthHolomorphic.ext (by
        change R_hol (c • f).toHolomorphic = _
        rw [LogGrowthHolomorphic.toHolomorphic_smul, hR_smul]; rfl) }
  let R : LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic :=
    { toLinearMap := R_lin
      cont := (isLBSystem_logGrowth.continuous_linearMap_iff_forall_exists_step
        isLBSystem_logGrowth R_lin).mpr fun k ↦
        ⟨k, stepCLM k, LinearMap.ext fun _ ↦ LogGrowthHolomorphic.ext rfl⟩ }
  have hR_toHol : ∀ f : LogGrowthHolomorphic, (R f).toHolomorphic = R_hol f.toHolomorphic :=
    fun _ ↦ rfl
  refine mem_lchsResolventSet_iff_exists_inv.mpr ⟨R, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun f ↦ LogGrowthHolomorphic.ext ?_
    change ((lam • ContinuousLinearMap.id ℂ LogGrowthHolomorphic - cesaroLogCLM)
      (R f)).toHolomorphic = f.toHolomorphic
    rw [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, LogGrowthHolomorphic.toHolomorphic_sub,
      LogGrowthHolomorphic.toHolomorphic_smul, toHolomorphic_cesaroLogCLM, hR_toHol]
    exact hR_eq f.toHolomorphic
  · refine ContinuousLinearMap.ext fun f ↦ LogGrowthHolomorphic.ext (hinj ?_)
    change (lam • ContinuousLinearMap.id ℂ HolomorphicOnDisc - cesaroHolomorphicCLM)
      (R ((lam • ContinuousLinearMap.id ℂ LogGrowthHolomorphic - cesaroLogCLM) f)).toHolomorphic =
      (lam • ContinuousLinearMap.id ℂ HolomorphicOnDisc - cesaroHolomorphicCLM) f.toHolomorphic
    rw [hR_toHol, hR_eq, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, LogGrowthHolomorphic.toHolomorphic_sub,
      LogGrowthHolomorphic.toHolomorphic_smul, toHolomorphic_cesaroLogCLM]
    rfl

end LeftHalfPlaneResolvent

end Papers.arxiv_2409_11371

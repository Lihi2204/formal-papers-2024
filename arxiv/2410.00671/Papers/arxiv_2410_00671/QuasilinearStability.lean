module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicWeights
public import Papers.arxiv_2410_00671.QuasilinearSystem

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stabilization of Quasilinear 2×2 Balance Laws with Hyperbolic Weights

This module formalizes Theorem 1 from Section 7 of Martin Gugat,
*New Lyapunov functions for systems with source terms* (`arXiv:2410.00671`), together with an
explicit non-degenerate intended-domain solution witness verifying joint consistency of all
hypotheses. (Section 8 instability, Theorem 2 `\label{proposition2223in}`, is formalized in
`Papers.arxiv_2410_00671.QuasilinearInstability`.)

## Main declarations

- **Weighted Lyapunov functional with centered hyperbolic weights (`\eqref{evontdefi}`)**:
  - `Papers.arxiv_2410_00671.HyperbolicBalance.quasilinearHyperbolicLyapunov`:
    $\mathcal{E}(t) = \frac{1}{2} \int_0^L \bigl(h_+(\upsilon, \psi, x - L/2)\,\delta_+(t,x)^2
    + h_-(\upsilon, \psi, x - L/2)\,\delta_-(t,x)^2\bigr)\,dx$.
- **Section 7 Stabilization (`\label{proposition2223}`, Theorem 1)**:
  - `HyperbolicBalance.hasDerivWithinAt_quasilinearHyperbolicLyapunov_decay`:
    differential inequality $\mathcal{E}'(t) \le -c\psi\sqrt{\upsilon}\,\mathcal{E}(t)$ on $[0, T]$.
  - `HyperbolicBalance.quasilinear_exp_stabilization_of_hyperbolicWeights`:
    exponential decay $\mathcal{E}(t) \le \mathcal{E}(0)\exp(-c\psi\sqrt{\upsilon}\,t)$ and $L^2$
    energy decay on $[0, T]$ under `\eqref{1007202312}` and `\eqref{suffsmallgain}`.
  - `HyperbolicBalance.quasilinear_exp_stabilization_of_small_length`:
    under $(2\varepsilon_0 + 6M)L < c$ (`\eqref{lbedingung}`) and sufficiently small boundary gains
    $|k_0|, |k_L|$, existence of $\psi > 0, \upsilon \in (\tanh^2(\psi L), 1)$ yielding exponential
    decay of both the Lyapunov functional $\mathcal{E}(t)$ and the $L^2$ energy on $[0, T]$.
  - `HyperbolicBalance.quasilinear_stabilization_witness_nonvacuous`:
    concrete non-zero smooth solution witness satisfying all hypotheses of Theorem 1.
  - `HyperbolicBalance.quasilinear_stabilization_witness_strict_hyperbolic`:
    strictly hyperbolic ($\upsilon < 1$), non-zero-source ($M > 0$), strictly separated speed
    ($0 < c < d$, $\varepsilon_0 > 0$) smooth solution witness jointly satisfying every hypothesis
    of `quasilinear_exp_stabilization_of_hyperbolicWeights`.

## Source correspondence

- `main.tex`, Section 7:
  - `\eqref{evontdefi}`:
    `HyperbolicBalance.quasilinearHyperbolicLyapunov`.
  - `\eqref{1007202312}`, `\eqref{suffsmallgain}`, `\eqref{lbedingung}`, Theorem 1:
    `HyperbolicBalance.quasilinear_exp_stabilization_of_hyperbolicWeights`,
    `HyperbolicBalance.quasilinear_exp_stabilization_of_small_length`.

## Formalization Notes

None for Section 7. (See `Papers/arxiv_2410_00671/README.md`,
`## Formalization Notes`, and `QuasilinearInstability.lean` regarding Section 8, Theorem 2
`\label{proposition2223in}`.)
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 1. Centered Hyperbolic Lyapunov Functional (`\eqref{evontdefi}`) -/

/-- Weighted Lyapunov functional `\eqref{evontdefi}` with centered hyperbolic weights
$w_\pm(x) = h_\pm(\upsilon, \psi, x - L/2)$:
$$\mathcal{E}(t) = \frac{1}{2} \int_0^L \bigl(h_+(\upsilon, \psi, x - L/2)\,\delta_+(t,x)^2
  + h_-(\upsilon, \psi, x - L/2)\,\delta_-(t,x)^2\bigr)\,dx.$$ -/
noncomputable def quasilinearHyperbolicLyapunov (L υ ψ : ℝ) (δPlus δMinus : ℝ → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  quasilinearLyapunov L (fun x ↦ Real.hyperbolicWeightPlus υ ψ (x - L / 2))
    (fun x ↦ Real.hyperbolicWeightMinus υ ψ (x - L / 2)) δPlus δMinus t

/-- Unfolding formula for `quasilinearHyperbolicLyapunov`. -/
theorem quasilinearHyperbolicLyapunov_def (L υ ψ : ℝ) (δPlus δMinus : ℝ → ℝ → ℝ) (t : ℝ) :
    quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus t =
      quasilinearLyapunov L (fun x ↦ Real.hyperbolicWeightPlus υ ψ (x - L / 2))
        (fun x ↦ Real.hyperbolicWeightMinus υ ψ (x - L / 2)) δPlus δMinus t := by
  rw [quasilinearHyperbolicLyapunov]

/-- Integral evaluation formula for `quasilinearHyperbolicLyapunov`. -/
@[simp]
theorem quasilinearHyperbolicLyapunov_apply (L υ ψ : ℝ) (δPlus δMinus : ℝ → ℝ → ℝ) (t : ℝ) :
    quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus t =
      (1 / 2) * ∫ x in (0 : ℝ)..L,
        (Real.hyperbolicWeightPlus υ ψ (x - L / 2) * (δPlus t x) ^ 2 +
          Real.hyperbolicWeightMinus υ ψ (x - L / 2) * (δMinus t x) ^ 2) := by
  rw [quasilinearHyperbolicLyapunov_def, quasilinearLyapunov_apply]

private lemma contDiff_hyperbolicWeightPlus_shift (υ ψ s : ℝ) :
    ContDiff ℝ 1 (fun x ↦ Real.hyperbolicWeightPlus υ ψ (x - s)) :=
  (Real.contDiff_hyperbolicWeightPlus υ ψ).comp (contDiff_id.sub contDiff_const)

private lemma contDiff_hyperbolicWeightMinus_shift (υ ψ s : ℝ) :
    ContDiff ℝ 1 (fun x ↦ Real.hyperbolicWeightMinus υ ψ (x - s)) :=
  (Real.contDiff_hyperbolicWeightMinus υ ψ).comp (contDiff_id.sub contDiff_const)

private lemma deriv_hyperbolicWeightPlus_shift (υ ψ s x : ℝ) :
    deriv (fun y ↦ Real.hyperbolicWeightPlus υ ψ (y - s)) x =
      deriv (Real.hyperbolicWeightPlus υ ψ) (x - s) := by
  have hcomp : HasDerivAt (Real.hyperbolicWeightPlus υ ψ ∘ fun y ↦ y - s)
      ((ψ * (Real.sqrt υ * Real.sinh (ψ * (x - s)) - Real.cosh (ψ * (x - s)))) * 1) x :=
    (Real.hasDerivAt_hyperbolicWeightPlus υ ψ (x - s)).comp x ((hasDerivAt_id x).sub_const s)
  have h1 : HasDerivAt (fun y ↦ Real.hyperbolicWeightPlus υ ψ (y - s))
      (ψ * (Real.sqrt υ * Real.sinh (ψ * (x - s)) - Real.cosh (ψ * (x - s)))) x :=
    hcomp.congr_deriv (by ring)
  rw [h1.deriv, Real.deriv_hyperbolicWeightPlus]

private lemma deriv_hyperbolicWeightMinus_shift (υ ψ s x : ℝ) :
    deriv (fun y ↦ Real.hyperbolicWeightMinus υ ψ (y - s)) x =
      deriv (Real.hyperbolicWeightMinus υ ψ) (x - s) := by
  have hcomp : HasDerivAt (Real.hyperbolicWeightMinus υ ψ ∘ fun y ↦ y - s)
      ((ψ * (Real.sqrt υ * Real.sinh (ψ * (x - s)) + Real.cosh (ψ * (x - s)))) * 1) x :=
    (Real.hasDerivAt_hyperbolicWeightMinus υ ψ (x - s)).comp x ((hasDerivAt_id x).sub_const s)
  have h1 : HasDerivAt (fun y ↦ Real.hyperbolicWeightMinus υ ψ (y - s))
      (ψ * (Real.sqrt υ * Real.sinh (ψ * (x - s)) + Real.cosh (ψ * (x - s)))) x :=
    hcomp.congr_deriv (by ring)
  rw [h1.deriv, Real.deriv_hyperbolicWeightMinus]

private lemma hyperbolicWeightPlus_shift_pos {L υ ψ x : ℝ} (hL : 0 ≤ L) (hψ : 0 < ψ)
    (hυ : Real.tanh (ψ * L) ^ 2 < υ) (hx : x ∈ Icc 0 L) :
    0 < Real.hyperbolicWeightPlus υ ψ (x - L / 2) :=
  Real.hyperbolicWeightPlus_pos hL hψ hυ ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

private lemma hyperbolicWeightMinus_shift_pos {L υ ψ x : ℝ} (hL : 0 ≤ L) (hψ : 0 < ψ)
    (hυ : Real.tanh (ψ * L) ^ 2 < υ) (hx : x ∈ Icc 0 L) :
    0 < Real.hyperbolicWeightMinus υ ψ (x - L / 2) :=
  Real.hyperbolicWeightMinus_pos hL hψ hυ ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

private lemma hyperbolicWeightPlus_half_le_shift {L υ ψ x : ℝ} (hL : 0 < L) (hψ : 0 < ψ)
    (hυ_lo : Real.tanh (ψ * L) ^ 2 < υ) (hυ_hi : υ ≤ 1) (hx : x ∈ Icc 0 L) :
    Real.hyperbolicWeightPlus υ ψ (L / 2) ≤ Real.hyperbolicWeightPlus υ ψ (x - L / 2) := by
  have hanti := Real.strictAntiOn_hyperbolicWeightPlus hL hψ hυ_lo hυ_hi
  exact hanti.antitoneOn ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    ⟨by linarith, by linarith⟩ (by linarith [hx.2])

private lemma hyperbolicWeightPlus_half_le_shift_minus {L υ ψ x : ℝ} (hL : 0 < L) (hψ : 0 < ψ)
    (hυ_lo : Real.tanh (ψ * L) ^ 2 < υ) (hυ_hi : υ ≤ 1) (hx : x ∈ Icc 0 L) :
    Real.hyperbolicWeightPlus υ ψ (L / 2) ≤ Real.hyperbolicWeightMinus υ ψ (x - L / 2) := by
  rw [Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg]
  have hanti := Real.strictAntiOn_hyperbolicWeightPlus hL hψ hυ_lo hυ_hi
  exact hanti.antitoneOn ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    ⟨by linarith, by linarith⟩ (by linarith [hx.1])

private lemma hyperbolicWeightPlus_shift_le_minus_half {L υ ψ x : ℝ} (hL : 0 < L) (hψ : 0 < ψ)
    (hυ_lo : Real.tanh (ψ * L) ^ 2 < υ) (hυ_hi : υ ≤ 1) (hx : x ∈ Icc 0 L) :
    Real.hyperbolicWeightPlus υ ψ (x - L / 2) ≤ Real.hyperbolicWeightMinus υ ψ (L / 2) := by
  rw [Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg]
  have hanti := Real.strictAntiOn_hyperbolicWeightPlus hL hψ hυ_lo hυ_hi
  exact hanti.antitoneOn ⟨by linarith, by linarith⟩
    ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩ (by linarith [hx.1])

private lemma hyperbolicWeightMinus_shift_le_minus_half {L υ ψ x : ℝ} (hL : 0 < L) (hψ : 0 < ψ)
    (hυ_lo : Real.tanh (ψ * L) ^ 2 < υ) (hυ_hi : υ ≤ 1) (hx : x ∈ Icc 0 L) :
    Real.hyperbolicWeightMinus υ ψ (x - L / 2) ≤ Real.hyperbolicWeightMinus υ ψ (L / 2) := by
  have hmono := Real.strictMonoOn_hyperbolicWeightMinus hL hψ hυ_lo hυ_hi
  exact hmono.monotoneOn ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    ⟨by linarith, by linarith⟩ (by linarith [hx.2])

/-! ### 2. Section 7: Stabilization of Quasilinear Systems (Theorem 1) -/

section Stabilization

private lemma quasilinear_stab_bc0
    {L T : ℝ} {lamPlus lamMinus : ℝ → ℝ → ℝ} {k₀ : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {ε₀ c d ψ υ : ℝ}
    (hL : 0 < L)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hk0 : k₀ ^ 2 ≤ (c / d) *
      (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2)))
    (hhPlusHalf : 0 < Real.hyperbolicWeightPlus υ ψ (L / 2))
    (hhMinusHalf : 0 < Real.hyperbolicWeightMinus υ ψ (L / 2))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.hyperbolicWeightPlus υ ψ (0 - L / 2) *
        lamPlus (δPlus t 0) (δMinus t 0) * k₀ ^ 2 * (δMinus t 0) ^ 2 +
      Real.hyperbolicWeightMinus υ ψ (0 - L / 2) *
        lamMinus (δPlus t 0) (δMinus t 0) * (δMinus t 0) ^ 2 ≤ 0 := by
  have hc : 0 < c := hspd.pos_c
  have hd : 0 < d := lt_of_lt_of_le hc hspd.c_le_d
  have hfac :
      Real.hyperbolicWeightPlus υ ψ (0 - L / 2) *
          lamPlus (δPlus t 0) (δMinus t 0) * k₀ ^ 2 * (δMinus t 0) ^ 2 +
        Real.hyperbolicWeightMinus υ ψ (0 - L / 2) *
          lamMinus (δPlus t 0) (δMinus t 0) * (δMinus t 0) ^ 2 =
      (k₀ ^ 2 * Real.hyperbolicWeightPlus υ ψ (0 - L / 2) *
          lamPlus (δPlus t 0) (δMinus t 0) +
        Real.hyperbolicWeightMinus υ ψ (0 - L / 2) *
          lamMinus (δPlus t 0) (δMinus t 0)) * (δMinus t 0) ^ 2 := by ring
  rw [hfac]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have h0L : (0 : ℝ) - L / 2 = -(L / 2) := by ring
  rw [h0L, ← Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg,
    Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg υ ψ (-(L / 2)), neg_neg]
  have hlam0_le : lamPlus (δPlus t 0) (δMinus t 0) ≤ d :=
    (hspd.lamPlus_bounds ht ⟨le_rfl, hL.le⟩).2
  have hlam0m_le : lamMinus (δPlus t 0) (δMinus t 0) ≤ -c :=
    (hspd.lamMinus_bounds ht ⟨le_rfl, hL.le⟩).2
  have hstep1 : k₀ ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2) *
      lamPlus (δPlus t 0) (δMinus t 0) ≤
      ((c / d) * (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2))) *
        Real.hyperbolicWeightMinus υ ψ (L / 2) * d := by
    have h1 : k₀ ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2) ≤
        ((c / d) *
          (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2))) *
          Real.hyperbolicWeightMinus υ ψ (L / 2) :=
      mul_le_mul_of_nonneg_right hk0 hhMinusHalf.le
    calc k₀ ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2) *
            lamPlus (δPlus t 0) (δMinus t 0)
        ≤ k₀ ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2) * d :=
          mul_le_mul_of_nonneg_left hlam0_le
            (mul_nonneg (sq_nonneg _) hhMinusHalf.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hd.le
  have hcancel : ((c / d) * (Real.hyperbolicWeightPlus υ ψ (L / 2) /
      Real.hyperbolicWeightMinus υ ψ (L / 2))) * Real.hyperbolicWeightMinus υ ψ (L / 2) * d =
      c * Real.hyperbolicWeightPlus υ ψ (L / 2) := by
    field_simp [hd.ne', hhMinusHalf.ne']
  have hstep2 : Real.hyperbolicWeightPlus υ ψ (L / 2) * lamMinus (δPlus t 0) (δMinus t 0) ≤
      -c * Real.hyperbolicWeightPlus υ ψ (L / 2) := by
    nlinarith
  linarith

private lemma quasilinear_stab_bcL
    {L T : ℝ} {lamPlus lamMinus : ℝ → ℝ → ℝ} {kL : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {ε₀ c d ψ υ : ℝ}
    (hL : 0 < L)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hkL : kL ^ 2 ≤ (c / d) *
      (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2)))
    (hhPlusHalf : 0 < Real.hyperbolicWeightPlus υ ψ (L / 2))
    (hhMinusHalf : 0 < Real.hyperbolicWeightMinus υ ψ (L / 2))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    -Real.hyperbolicWeightPlus υ ψ (L - L / 2) *
        lamPlus (δPlus t L) (δMinus t L) * (δPlus t L) ^ 2 -
      Real.hyperbolicWeightMinus υ ψ (L - L / 2) * lamMinus (δPlus t L) (δMinus t L) *
        kL ^ 2 * (δPlus t L) ^ 2 ≤ 0 := by
  have hc : 0 < c := hspd.pos_c
  have hd : 0 < d := lt_of_lt_of_le hc hspd.c_le_d
  have hLL : L - L / 2 = L / 2 := by ring
  rw [hLL]
  have hfac :
      -Real.hyperbolicWeightPlus υ ψ (L / 2) * lamPlus (δPlus t L) (δMinus t L) * (δPlus t L) ^ 2 -
        Real.hyperbolicWeightMinus υ ψ (L / 2) * lamMinus (δPlus t L) (δMinus t L) *
          kL ^ 2 * (δPlus t L) ^ 2 =
      (-(Real.hyperbolicWeightPlus υ ψ (L / 2) * lamPlus (δPlus t L) (δMinus t L) +
          kL ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2) * lamMinus (δPlus t L) (δMinus t L))) *
        (δPlus t L) ^ 2 := by ring
  rw [hfac]
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) (sq_nonneg _)
  have hlamL_ge : c ≤ lamPlus (δPlus t L) (δMinus t L) :=
    (hspd.lamPlus_bounds ht ⟨hL.le, le_rfl⟩).1
  have hlamLm_ge : -d ≤ lamMinus (δPlus t L) (δMinus t L) :=
    (hspd.lamMinus_bounds ht ⟨hL.le, le_rfl⟩).1
  have hstep1 : -d * (kL ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2)) ≤
      kL ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2) * lamMinus (δPlus t L) (δMinus t L) := by
    have hmul := mul_le_mul_of_nonneg_left hlamLm_ge (mul_nonneg (sq_nonneg kL) hhMinusHalf.le)
    linarith
  have hstep2 : kL ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2) ≤
      (c / d) * Real.hyperbolicWeightPlus υ ψ (L / 2) := by
    calc kL ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2)
        ≤ ((c / d) * (Real.hyperbolicWeightPlus υ ψ (L / 2) /
            Real.hyperbolicWeightMinus υ ψ (L / 2))) *
            Real.hyperbolicWeightMinus υ ψ (L / 2) :=
          mul_le_mul_of_nonneg_right hkL hhMinusHalf.le
      _ = (c / d) * Real.hyperbolicWeightPlus υ ψ (L / 2) := by
          field_simp [hhMinusHalf.ne']
  have hstep3 : -c * Real.hyperbolicWeightPlus υ ψ (L / 2) ≤
      -d * (kL ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2)) := by
    have : d * (kL ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2)) ≤
        c * Real.hyperbolicWeightPlus υ ψ (L / 2) := by
      calc d * (kL ^ 2 * Real.hyperbolicWeightMinus υ ψ (L / 2))
          ≤ d * ((c / d) * Real.hyperbolicWeightPlus υ ψ (L / 2)) :=
            mul_le_mul_of_nonneg_left hstep2 hd.le
        _ = c * Real.hyperbolicWeightPlus υ ψ (L / 2) := by field_simp [hd.ne']
    linarith
  have hstep4 : c * Real.hyperbolicWeightPlus υ ψ (L / 2) ≤
      Real.hyperbolicWeightPlus υ ψ (L / 2) * lamPlus (δPlus t L) (δMinus t L) := by
    have hmul := mul_le_mul_of_nonneg_left hlamL_ge hhPlusHalf.le
    linarith
  linarith

/-- Differential Lyapunov inequality for Theorem 1: under source bound
`\eqref{quelltermvoraussetzung}`, speed bounds `\eqref{sourcetermassumption}` and
`\eqref{aprioribound1lemma}`, parameter bound `\eqref{1007202312}`, and small boundary gains
`\eqref{suffsmallgain}`, the time derivative of `quasilinearHyperbolicLyapunov` satisfies
$\mathcal{E}'(t) \le -c \psi \sqrt{\upsilon}\,\mathcal{E}(t)$ for all $t \in [0, T]$. -/
theorem hasDerivWithinAt_quasilinearHyperbolicLyapunov_decay
    {L T : ℝ} {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ} {k₀ kL : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {ε₀ c d M ψ υ : ℝ}
    (hsol : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hsrc : HasLinearSourceUpperBound M GPlus GMinus)
    (hψ : 0 < ψ) (hυ_lo : Real.tanh (ψ * L) ^ 2 < υ) (hυ_hi : υ ≤ 1)
    (hparam : 3 * M * L + ε₀ * L ≤ (c / 2) * (ψ * L) * (1 / Real.sqrt υ - Real.sqrt υ))
    (hk0 : k₀ ^ 2 ≤ (c / d) *
      (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2)))
    (hkL : kL ^ 2 ≤ (c / d) *
      (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2))) :
    ∃ E' : ℝ → ℝ,
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt (quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus) (E' t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, E' t ≤ -(c * ψ * Real.sqrt υ) *
        quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus t := by
  have hL : 0 < L := hsol.pos_L
  have hT_nn : 0 ≤ T := hsol.nonneg_T
  have hc : 0 < c := hspd.pos_c
  have hd : 0 < d := lt_of_lt_of_le hc hspd.c_le_d
  have hυ_pos : 0 < υ := lt_of_le_of_lt (sq_nonneg _) hυ_lo
  have hsqrtυ_pos : 0 < Real.sqrt υ := Real.sqrt_pos.mpr hυ_pos
  have hsqrtυ_ne : Real.sqrt υ ≠ 0 := hsqrtυ_pos.ne'
  by_cases hT : 0 < T
  · refine ⟨_, fun t ht ↦ hasDerivWithinAt_quasilinearLyapunov hT
      (contDiff_hyperbolicWeightPlus_shift υ ψ (L / 2))
      (contDiff_hyperbolicWeightMinus_shift υ ψ (L / 2)) hsol hspd ht, fun t ht ↦ ?_⟩
    have hparam' : 3 * M + ε₀ ≤ (c / 2) * ψ * (1 / Real.sqrt υ - Real.sqrt υ) := by
      have hmul : (3 * M + ε₀) * L ≤ ((c / 2) * ψ * (1 / Real.sqrt υ - Real.sqrt υ)) * L := by
        linarith
      exact le_of_mul_le_mul_right hmul hL
    have hMψ : M / ψ ≤ c * (1 - υ) / (2 * Real.sqrt υ) := by
      have hM_nn := hsrc.nonneg
      have h1 : 3 * M ≤ (c / 2) * ψ * (1 / Real.sqrt υ - Real.sqrt υ) := by
        linarith [hspd.nonneg_eps]
      have h2 : M ≤ (c / 2) * ψ * (1 / Real.sqrt υ - Real.sqrt υ) := by linarith
      rw [div_le_iff₀ hψ]
      calc M ≤ (c / 2) * ψ * (1 / Real.sqrt υ - Real.sqrt υ) := h2
        _ = c * (1 - υ) / (2 * Real.sqrt υ) * ψ := by
            have : Real.sqrt υ ^ 2 = υ := Real.sq_sqrt hυ_pos.le
            field_simp [hsqrtυ_ne]
            linarith
    have hhPlusHalf : 0 < Real.hyperbolicWeightPlus υ ψ (L / 2) :=
      Real.hyperbolicWeightPlus_pos hL.le hψ hυ_lo ⟨by linarith, by linarith⟩
    have hhMinusHalf : 0 < Real.hyperbolicWeightMinus υ ψ (L / 2) :=
      Real.hyperbolicWeightMinus_pos hL.le hψ hυ_lo ⟨by linarith, by linarith⟩
    have hbc0 := quasilinear_stab_bc0 hL hspd hk0 hhPlusHalf hhMinusHalf ht
    have hbcL := quasilinear_stab_bcL hL hspd hkL hhPlusHalf hhMinusHalf ht
    have hd1 := hsol.continuousOn_slice_plus ht
    have hd2 := hsol.continuousOn_slice_minus ht
    have hw1 : ContinuousOn (fun y ↦ Real.hyperbolicWeightPlus υ ψ (y - L / 2)) (Icc 0 L) :=
      (contDiff_hyperbolicWeightPlus_shift υ ψ (L / 2)).continuous.continuousOn
    have hw2 : ContinuousOn (fun y ↦ Real.hyperbolicWeightMinus υ ψ (y - L / 2)) (Icc 0 L) :=
      (contDiff_hyperbolicWeightMinus_shift υ ψ (L / 2)).continuous.continuousOn
    have hdw1 : ContinuousOn (deriv (fun y ↦ Real.hyperbolicWeightPlus υ ψ (y - L / 2)))
        (Icc 0 L) :=
      ((contDiff_hyperbolicWeightPlus_shift υ ψ (L / 2)).continuous_deriv le_rfl).continuousOn
    have hdw2 : ContinuousOn (deriv (fun y ↦ Real.hyperbolicWeightMinus υ ψ (y - L / 2)))
        (Icc 0 L) :=
      ((contDiff_hyperbolicWeightMinus_shift υ ψ (L / 2)).continuous_deriv le_rfl).continuousOn
    have hlam1 := hspd.continuousOn_lamPlus ht
    have hlam2 := hspd.continuousOn_lamMinus ht
    have hdlam1 := hspd.intervalIntegrable_derivWithin_lamPlus hL.le ht
    have hdlam2 := hspd.intervalIntegrable_derivWithin_lamMinus hL.le ht
    have hint_sp :
        (∫ x in (0 : ℝ)..L,
          ((deriv (fun y ↦ Real.hyperbolicWeightPlus υ ψ (y - L / 2)) x *
              lamPlus (δPlus t x) (δMinus t x) +
            Real.hyperbolicWeightPlus υ ψ (x - L / 2) *
              derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) *
              (δPlus t x) ^ 2 +
           (deriv (fun y ↦ Real.hyperbolicWeightMinus υ ψ (y - L / 2)) x *
              lamMinus (δPlus t x) (δMinus t x) +
            Real.hyperbolicWeightMinus υ ψ (x - L / 2) *
              derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) *
              (δMinus t x) ^ 2)) ≤
        ∫ x in (0 : ℝ)..L,
          ((-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
              Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
              Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δPlus t x) ^ 2 +
          (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
              Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
              Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δMinus t x) ^ 2 := by
      refine intervalIntegral.integral_mono_on hL.le ?_ ?_ fun x hx ↦ ?_
      · have hi1 : IntervalIntegrable
            (fun x ↦ (deriv (fun y ↦ Real.hyperbolicWeightPlus υ ψ (y - L / 2)) x *
              lamPlus (δPlus t x) (δMinus t x)) * (δPlus t x) ^ 2) volume 0 L :=
          ((hdw1.mul hlam1).mul (hd1.pow 2)).intervalIntegrable_of_Icc hL.le
        have hi2 : IntervalIntegrable
            (fun x ↦ (Real.hyperbolicWeightPlus υ ψ (x - L / 2) * (δPlus t x) ^ 2) *
              derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) volume 0 L :=
          hdlam1.continuousOn_mul
            ((Set.uIcc_of_le hL.le ▸ (hw1.mul (hd1.pow 2))).congr fun _ _ ↦ rfl)
        have hi3 : IntervalIntegrable
            (fun x ↦ (deriv (fun y ↦ Real.hyperbolicWeightMinus υ ψ (y - L / 2)) x *
              lamMinus (δPlus t x) (δMinus t x)) * (δMinus t x) ^ 2) volume 0 L :=
          ((hdw2.mul hlam2).mul (hd2.pow 2)).intervalIntegrable_of_Icc hL.le
        have hi4 : IntervalIntegrable
            (fun x ↦ (Real.hyperbolicWeightMinus υ ψ (x - L / 2) * (δMinus t x) ^ 2) *
              derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) volume 0 L :=
          hdlam2.continuousOn_mul
            ((Set.uIcc_of_le hL.le ▸ (hw2.mul (hd2.pow 2))).congr fun _ _ ↦ rfl)
        convert (hi1.add hi2).add (hi3.add hi4) using 1
        ext x; ring
      · exact (((continuousOn_const.mul hw1).add (continuousOn_const.mul hw2)).mul
        (hd1.pow 2) |>.add
          (((continuousOn_const.mul hw1).add (continuousOn_const.mul hw2)).mul
            (hd2.pow 2))).intervalIntegrable_of_Icc hL.le
      · set hP := Real.hyperbolicWeightPlus υ ψ (x - L / 2)
        set hM := Real.hyperbolicWeightMinus υ ψ (x - L / 2)
        set a := δPlus t x
        set b := δMinus t x
        have hhP_pos : 0 < hP := hyperbolicWeightPlus_shift_pos hL.le hψ hυ_lo hx
        have hhM_pos : 0 < hM := hyperbolicWeightMinus_shift_pos hL.le hψ hυ_lo hx
        have hodeP : deriv (fun y ↦ Real.hyperbolicWeightPlus υ ψ (y - L / 2)) x =
            -ψ * ((υ + 1) / (2 * Real.sqrt υ)) * hP +
              ψ * ((υ - 1) / (2 * Real.sqrt υ)) * hM := by
          rw [deriv_hyperbolicWeightPlus_shift,
            Real.deriv_hyperbolicWeightPlus_eq_linear_comb hυ_pos]
        have hodeM : deriv (fun y ↦ Real.hyperbolicWeightMinus υ ψ (y - L / 2)) x =
            -ψ * ((υ - 1) / (2 * Real.sqrt υ)) * hP +
              ψ * ((υ + 1) / (2 * Real.sqrt υ)) * hM := by
          rw [deriv_hyperbolicWeightMinus_shift,
            Real.deriv_hyperbolicWeightMinus_eq_linear_comb hυ_pos]
        have hlamP_ge : c ≤ lamPlus a b := (hspd.lamPlus_bounds ht hx).1
        have hlamM_le : lamMinus a b ≤ -c := (hspd.lamMinus_bounds ht hx).2
        have hdlamP_le : derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x ≤ ε₀ :=
          (abs_le.mp (hspd.abs_derivWithin_lamPlus_le ht hx)).2
        have hdlamM_le : derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x ≤ ε₀ :=
          (abs_le.mp (hspd.abs_derivWithin_lamMinus_le ht hx)).2
        have hterm1 : (deriv (fun y ↦ Real.hyperbolicWeightPlus υ ψ (y - L / 2)) x * lamPlus a b +
            hP * derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) * a ^ 2 ≤
            ((-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) * hP +
              ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c * hM) * a ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg a)
          rw [hodeP]
          have h1 : (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * hP) * lamPlus a b ≤
              (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * hP) * c := by
            have hneg : -ψ * ((υ + 1) / (2 * Real.sqrt υ)) * hP ≤ 0 := by
              have : 0 ≤ ψ * ((υ + 1) / (2 * Real.sqrt υ)) * hP := by positivity
              linarith
            exact mul_le_mul_of_nonpos_left hlamP_ge hneg
          have h2 : (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * hM) * lamPlus a b ≤
              (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * hM) * c := by
            have hnonpos : ψ * ((υ - 1) / (2 * Real.sqrt υ)) * hM ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos hψ.le
                  (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) hhM_pos.le
            exact mul_le_mul_of_nonpos_left hlamP_ge hnonpos
          have h3 : hP * derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x ≤
              hP * ε₀ := mul_le_mul_of_nonneg_left hdlamP_le hhP_pos.le
          linarith
        have hterm2 : (deriv (fun y ↦ Real.hyperbolicWeightMinus υ ψ (y - L / 2)) x * lamMinus a b +
            hM * derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) * b ^ 2 ≤
            (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c * hP +
              (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) * hM) * b ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg b)
          rw [hodeM]
          have h1 : (-ψ * ((υ - 1) / (2 * Real.sqrt υ)) * hP) * lamMinus a b ≤
              (-ψ * ((υ - 1) / (2 * Real.sqrt υ)) * hP) * (-c) := by
            have hnonneg : 0 ≤ -ψ * ((υ - 1) / (2 * Real.sqrt υ)) * hP := by
              have : ψ * ((υ - 1) / (2 * Real.sqrt υ)) * hP ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonneg_of_nonpos hψ.le
                    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) hhP_pos.le
              linarith
            exact mul_le_mul_of_nonneg_left hlamM_le hnonneg
          have h2 : (ψ * ((υ + 1) / (2 * Real.sqrt υ)) * hM) * lamMinus a b ≤
              (ψ * ((υ + 1) / (2 * Real.sqrt υ)) * hM) * (-c) := by
            have hnonneg : 0 ≤ ψ * ((υ + 1) / (2 * Real.sqrt υ)) * hM := by positivity
            exact mul_le_mul_of_nonneg_left hlamM_le hnonneg
          have h3 : hM * derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x ≤
              hM * ε₀ := mul_le_mul_of_nonneg_left hdlamM_le hhM_pos.le
          linarith
        linarith
    have hint_src :
        (∫ x in (0 : ℝ)..L,
          (δPlus t x * GPlus (δPlus t x) (δMinus t x) *
              Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            δMinus t x * GMinus (δPlus t x) (δMinus t x) *
              Real.hyperbolicWeightMinus υ ψ (x - L / 2))) ≤
        ∫ x in (0 : ℝ)..L,
          (M * ((3 / 2) * (δPlus t x) ^ 2 + (1 / 2) * (δMinus t x) ^ 2) *
              Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            M * ((1 / 2) * (δPlus t x) ^ 2 + (3 / 2) * (δMinus t x) ^ 2) *
              Real.hyperbolicWeightMinus υ ψ (x - L / 2)) := by
      have hG1_cont : ContinuousOn (fun x ↦ GPlus (δPlus t x) (δMinus t x)) (Icc 0 L) := by
        have h1 : ContinuousOn
            (fun x ↦ (fderivWithin ℝ (Function.uncurry δPlus) (Icc 0 T ×ˢ Icc 0 L) (t, x)) (1, 0) +
              lamPlus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δPlus t y) (Icc 0 L) x)
            (Icc 0 L) := by
          have hK_uniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc 0 L) :=
            UniqueDiffOn.prod (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc hL)
          have hfd := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn
            ((hsol.contDiffOn_plus.continuousOn_fderivWithin hK_uniq le_rfl).comp
              (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨ht, hy⟩)
          exact hfd.add (hlam1.mul (hsol.continuousOn_derivWithin_plus ht))
        refine h1.congr fun x hx ↦ ?_
        have hhasf :=
          (hsol.contDiffOn_plus.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
        have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, (0 : ℝ)) (Icc 0 T) t :=
          (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)).hasDerivWithinAt
        have hcomp := hhasf.comp_hasDerivWithinAt_of_eq t hline (fun _ hs ↦ ⟨hs, hx⟩) rfl
        have huniq : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
        have heq := (hsol.pde_plus ht hx).derivWithin huniq |>.symm.trans (hcomp.derivWithin huniq)
        linarith
      have hG2_cont : ContinuousOn (fun x ↦ GMinus (δPlus t x) (δMinus t x)) (Icc 0 L) := by
        have h1 : ContinuousOn
            (fun x ↦ (fderivWithin ℝ (Function.uncurry δMinus) (Icc 0 T ×ˢ Icc 0 L) (t, x)) (1, 0) +
              lamMinus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δMinus t y) (Icc 0 L) x)
            (Icc 0 L) := by
          have hK_uniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc 0 L) :=
            UniqueDiffOn.prod (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc hL)
          have hfd := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn
            ((hsol.contDiffOn_minus.continuousOn_fderivWithin hK_uniq le_rfl).comp
              (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨ht, hy⟩)
          exact hfd.add (hlam2.mul (hsol.continuousOn_derivWithin_minus ht))
        refine h1.congr fun x hx ↦ ?_
        have hhasf :=
          (hsol.contDiffOn_minus.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
        have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, (0 : ℝ)) (Icc 0 T) t :=
          (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)).hasDerivWithinAt
        have hcomp := hhasf.comp_hasDerivWithinAt_of_eq t hline (fun _ hs ↦ ⟨hs, hx⟩) rfl
        have huniq : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
        have heq := (hsol.pde_minus ht hx).derivWithin huniq |>.symm.trans (hcomp.derivWithin huniq)
        linarith
      have hG1_int : IntervalIntegrable
          (fun x ↦ δPlus t x * GPlus (δPlus t x) (δMinus t x) *
            Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            δMinus t x * GMinus (δPlus t x) (δMinus t x) *
            Real.hyperbolicWeightMinus υ ψ (x - L / 2)) volume 0 L :=
        (((hd1.mul hG1_cont).mul hw1).add
          ((hd2.mul hG2_cont).mul hw2)).intervalIntegrable_of_Icc hL.le
      have hG2_int : IntervalIntegrable
          (fun x ↦ M * ((3 / 2) * (δPlus t x) ^ 2 + (1 / 2) * (δMinus t x) ^ 2) *
              Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            M * ((1 / 2) * (δPlus t x) ^ 2 + (3 / 2) * (δMinus t x) ^ 2) *
              Real.hyperbolicWeightMinus υ ψ (x - L / 2)) volume 0 L :=
        (((continuousOn_const.mul ((continuousOn_const.mul (hd1.pow 2)).add
            (continuousOn_const.mul (hd2.pow 2)))).mul hw1).add
          ((continuousOn_const.mul ((continuousOn_const.mul (hd1.pow 2)).add
            (continuousOn_const.mul (hd2.pow 2)))).mul hw2)).intervalIntegrable_of_Icc hL.le
      refine intervalIntegral.integral_mono_on hL.le hG1_int hG2_int fun x hx ↦ ?_
      have hhP_pos := hyperbolicWeightPlus_shift_pos hL.le hψ hυ_lo hx
      have hhM_pos := hyperbolicWeightMinus_shift_pos hL.le hψ hυ_lo hx
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hsrc.mul_GPlus_le _ _) hhP_pos.le)
        (mul_le_mul_of_nonneg_right (hsrc.mul_GMinus_le _ _) hhM_pos.le)
    have hint_comb :
        (1 / 2 : ℝ) *
          (∫ x in (0 : ℝ)..L,
            ((-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
                Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
              ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
                Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δPlus t x) ^ 2 +
            (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
                Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
              (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
                Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δMinus t x) ^ 2) +
        (∫ x in (0 : ℝ)..L,
          (M * ((3 / 2) * (δPlus t x) ^ 2 + (1 / 2) * (δMinus t x) ^ 2) *
              Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            M * ((1 / 2) * (δPlus t x) ^ 2 + (3 / 2) * (δMinus t x) ^ 2) *
              Real.hyperbolicWeightMinus υ ψ (x - L / 2))) ≤
        -(c * ψ * Real.sqrt υ) * quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus t := by
      rw [quasilinearHyperbolicLyapunov_apply]
      have hiA : IntervalIntegrable
          (fun x ↦ ((-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
              Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
              Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δPlus t x) ^ 2 +
          (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
              Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
              Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δMinus t x) ^ 2) volume 0 L :=
        (((continuousOn_const.mul hw1).add (continuousOn_const.mul hw2)).mul (hd1.pow 2) |>.add
          (((continuousOn_const.mul hw1).add (continuousOn_const.mul hw2)).mul
            (hd2.pow 2))).intervalIntegrable_of_Icc hL.le
      have hiB : IntervalIntegrable
          (fun x ↦ M * ((3 / 2) * (δPlus t x) ^ 2 + (1 / 2) * (δMinus t x) ^ 2) *
              Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
            M * ((1 / 2) * (δPlus t x) ^ 2 + (3 / 2) * (δMinus t x) ^ 2) *
              Real.hyperbolicWeightMinus υ ψ (x - L / 2)) volume 0 L :=
        (((continuousOn_const.mul ((continuousOn_const.mul (hd1.pow 2)).add
            (continuousOn_const.mul (hd2.pow 2)))).mul hw1).add
          ((continuousOn_const.mul ((continuousOn_const.mul (hd1.pow 2)).add
            (continuousOn_const.mul (hd2.pow 2)))).mul hw2)).intervalIntegrable_of_Icc hL.le
      have hiC : IntervalIntegrable
          (fun x ↦ -(c * ψ * Real.sqrt υ) *
            (Real.hyperbolicWeightPlus υ ψ (x - L / 2) * (δPlus t x) ^ 2 +
              Real.hyperbolicWeightMinus υ ψ (x - L / 2) * (δMinus t x) ^ 2)) volume 0 L :=
        (continuousOn_const.mul ((hw1.mul (hd1.pow 2)).add
          (hw2.mul (hd2.pow 2)))).intervalIntegrable_of_Icc hL.le
      have hlin_int :
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L,
            ((-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
                Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
              ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
                Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δPlus t x) ^ 2 +
            (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
                Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
              (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
                Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δMinus t x) ^ 2) +
          (∫ x in (0 : ℝ)..L,
            (M * ((3 / 2) * (δPlus t x) ^ 2 + (1 / 2) * (δMinus t x) ^ 2) *
                Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
              M * ((1 / 2) * (δPlus t x) ^ 2 + (3 / 2) * (δMinus t x) ^ 2) *
                Real.hyperbolicWeightMinus υ ψ (x - L / 2))) =
          (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L,
            (((-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
                Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
              ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
                Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δPlus t x) ^ 2 +
            (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c *
                Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
              (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀) *
                Real.hyperbolicWeightMinus υ ψ (x - L / 2)) * (δMinus t x) ^ 2 +
            2 * (M * ((3 / 2) * (δPlus t x) ^ 2 + (1 / 2) * (δMinus t x) ^ 2) *
                Real.hyperbolicWeightPlus υ ψ (x - L / 2) +
              M * ((1 / 2) * (δPlus t x) ^ 2 + (3 / 2) * (δMinus t x) ^ 2) *
                Real.hyperbolicWeightMinus υ ψ (x - L / 2))) := by
        rw [intervalIntegral.integral_add hiA (hiB.const_mul 2),
          intervalIntegral.integral_const_mul]
        ring
      rw [hlin_int,
        show -(c * ψ * Real.sqrt υ) * ((1 / 2) * ∫ x in (0 : ℝ)..L,
          Real.hyperbolicWeightPlus υ ψ (x - L / 2) * (δPlus t x) ^ 2 +
            Real.hyperbolicWeightMinus υ ψ (x - L / 2) * (δMinus t x) ^ 2) =
          (1 / 2) * ∫ x in (0 : ℝ)..L, -(c * ψ * Real.sqrt υ) *
            (Real.hyperbolicWeightPlus υ ψ (x - L / 2) * (δPlus t x) ^ 2 +
              Real.hyperbolicWeightMinus υ ψ (x - L / 2) * (δMinus t x) ^ 2) by
          rw [intervalIntegral.integral_const_mul]; ring]
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hL.le
        (hiA.add (hiB.const_mul 2)) hiC fun x hx ↦ ?_) (by norm_num)
      set hP := Real.hyperbolicWeightPlus υ ψ (x - L / 2)
      set hM := Real.hyperbolicWeightMinus υ ψ (x - L / 2)
      set a := δPlus t x
      set b := δMinus t x
      have hhP_pos := hyperbolicWeightPlus_shift_pos hL.le hψ hυ_lo hx
      have hhM_pos := hyperbolicWeightMinus_shift_pos hL.le hψ hυ_lo hx
      have hc1 : -ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀ + 3 * M ≤ -(c * ψ * Real.sqrt υ) := by
        have hsq : Real.sqrt υ ^ 2 = υ := Real.sq_sqrt hυ_pos.le
        have : -ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + c * ψ * Real.sqrt υ =
            -((c / 2) * ψ * (1 / Real.sqrt υ - Real.sqrt υ)) := by
          field_simp [hsqrtυ_ne]; nlinarith
        linarith
      have hc2 : ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c + M ≤ 0 := by
        have : ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c = -(c * (1 - υ) / (2 * Real.sqrt υ) * ψ) := by
          ring
        have hM_le : M ≤ c * (1 - υ) / (2 * Real.sqrt υ) * ψ := (div_le_iff₀ hψ).mp hMψ
        linarith
      have hcomb1 : (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀ + 3 * M) * hP * a ^ 2 ≤
          (-(c * ψ * Real.sqrt υ)) * hP * a ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hhP_pos.le) (sq_nonneg a)
      have hcomb2 : (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c + M) * hM * a ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc2 hhM_pos.le) (sq_nonneg a)
      have hcomb3 : (ψ * ((υ - 1) / (2 * Real.sqrt υ)) * c + M) * hP * b ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc2 hhP_pos.le) (sq_nonneg b)
      have hcomb4 : (-ψ * ((υ + 1) / (2 * Real.sqrt υ)) * c + ε₀ + 3 * M) * hM * b ^ 2 ≤
          (-(c * ψ * Real.sqrt υ)) * hM * b ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hhM_pos.le) (sq_nonneg b)
      linarith
    linarith
  · have hT0 : T = 0 := le_antisymm (not_lt.mp hT) hT_nn
    subst hT0
    refine ⟨fun t ↦ -(c * ψ * Real.sqrt υ) *
        quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus t,
      fun t ht ↦ ?_, fun _ _ ↦ le_rfl⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    have htend := tendsto_pure_nhds (fun x' : ℝ ↦ ‖x' - 0‖⁻¹ *
      ‖quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus x' -
        quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus 0 -
        (x' - 0) • (-(c * ψ * Real.sqrt υ) *
          quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus 0)‖) 0
    rw [sub_self, norm_zero, inv_zero, zero_mul] at htend
    rw [Set.Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
    exact htend

/-- **Theorem 1** — exponential stabilization of the quasilinear
$2 \times 2$ diagonal balance law system on $[0, T]$ with centered hyperbolic weights:
under `\eqref{quelltermvoraussetzung}`, `\eqref{sourcetermassumption}`,
`\eqref{aprioribound1lemma}`, `\eqref{1007202312}`, and `\eqref{suffsmallgain}`, both the Lyapunov
functional $\mathcal{E}(t)$ (`\eqref{evontdefi}`) and the $L^2$ energy $\mathcal{E}_{L^2}(t)$
decay exponentially with rate $c \psi \sqrt{\upsilon} > 0$ on $[0, T]$. -/
theorem quasilinear_exp_stabilization_of_hyperbolicWeights
    {L T : ℝ} {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ} {k₀ kL : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {ε₀ c d M ψ υ : ℝ}
    (hsol : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hsrc : HasLinearSourceUpperBound M GPlus GMinus)
    (hψ : 0 < ψ) (hυ_lo : Real.tanh (ψ * L) ^ 2 < υ) (hυ_hi : υ ≤ 1)
    (hparam : 3 * M * L + ε₀ * L ≤ (c / 2) * (ψ * L) * (1 / Real.sqrt υ - Real.sqrt υ))
    (hk0 : k₀ ^ 2 ≤ (c / d) *
      (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2)))
    (hkL : kL ^ 2 ≤ (c / d) *
      (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2))) :
    0 < c * ψ * Real.sqrt υ ∧
      (∀ t ∈ Icc 0 T,
        quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus t ≤
          quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus 0 *
            Real.exp (-(c * ψ * Real.sqrt υ) * t)) ∧
      (∀ t ∈ Icc 0 T,
        quasilinearEnergyL2 L δPlus δMinus t ≤
          (Real.hyperbolicWeightMinus υ ψ (L / 2) / Real.hyperbolicWeightPlus υ ψ (L / 2)) *
            quasilinearEnergyL2 L δPlus δMinus 0 *
            Real.exp (-(c * ψ * Real.sqrt υ) * t)) := by
  have hL : 0 < L := hsol.pos_L
  have hT : 0 ≤ T := hsol.nonneg_T
  have hυ_pos : 0 < υ := lt_of_le_of_lt (sq_nonneg _) hυ_lo
  have hrate : 0 < c * ψ * Real.sqrt υ :=
    mul_pos (mul_pos hspd.pos_c hψ) (Real.sqrt_pos.mpr hυ_pos)
  obtain ⟨E', hE'⟩ := hasDerivWithinAt_quasilinearHyperbolicLyapunov_decay
    hsol hspd hsrc hψ hυ_lo hυ_hi hparam hk0 hkL
  have hE_decay : ∀ t ∈ Icc 0 T,
      quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus t ≤
        quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus 0 *
          Real.exp (-(c * ψ * Real.sqrt υ) * t) :=
    fun t ht ↦ le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hE'.1 hE'.2 ht
  refine ⟨hrate, hE_decay, fun t ht ↦ ?_⟩
  set wMin := Real.hyperbolicWeightPlus υ ψ (L / 2)
  set wMax := Real.hyperbolicWeightMinus υ ψ (L / 2)
  have hwMin_pos : 0 < wMin :=
    Real.hyperbolicWeightPlus_pos hL.le hψ hυ_lo ⟨by linarith, by linarith⟩
  have hwMax_pos : 0 < wMax :=
    Real.hyperbolicWeightMinus_pos hL.le hψ hυ_lo ⟨by linarith, by linarith⟩
  have hcoerc_t : (wMin / 2) * quasilinearEnergyL2 L δPlus δMinus t ≤
      quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus t :=
    le_quasilinearLyapunov_of_le hL.le
      (contDiff_hyperbolicWeightPlus_shift υ ψ (L / 2)).continuous.continuousOn
      (contDiff_hyperbolicWeightMinus_shift υ ψ (L / 2)).continuous.continuousOn
      (hsol.continuousOn_slice_plus ht) (hsol.continuousOn_slice_minus ht)
      (fun x hx ↦ hyperbolicWeightPlus_half_le_shift hL hψ hυ_lo hυ_hi hx)
      (fun x hx ↦ hyperbolicWeightPlus_half_le_shift_minus hL hψ hυ_lo hυ_hi hx)
  have hcoerc_0 : quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus 0 ≤
      (wMax / 2) * quasilinearEnergyL2 L δPlus δMinus 0 :=
    quasilinearLyapunov_le_of_le hL.le
      (contDiff_hyperbolicWeightPlus_shift υ ψ (L / 2)).continuous.continuousOn
      (contDiff_hyperbolicWeightMinus_shift υ ψ (L / 2)).continuous.continuousOn
      (hsol.continuousOn_slice_plus ⟨le_rfl, hT⟩)
      (hsol.continuousOn_slice_minus ⟨le_rfl, hT⟩)
      (fun x hx ↦ hyperbolicWeightPlus_shift_le_minus_half hL hψ hυ_lo hυ_hi hx)
      (fun x hx ↦ hyperbolicWeightMinus_shift_le_minus_half hL hψ hυ_lo hυ_hi hx)
  have hE0_bound : quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus 0 *
      Real.exp (-(c * ψ * Real.sqrt υ) * t) ≤
      ((wMax / 2) * quasilinearEnergyL2 L δPlus δMinus 0) *
        Real.exp (-(c * ψ * Real.sqrt υ) * t) :=
    mul_le_mul_of_nonneg_right hcoerc_0 (Real.exp_pos _).le
  have hmul : (wMin / 2) * quasilinearEnergyL2 L δPlus δMinus t ≤
      ((wMax / 2) * quasilinearEnergyL2 L δPlus δMinus 0) *
        Real.exp (-(c * ψ * Real.sqrt υ) * t) :=
    hcoerc_t.trans ((hE_decay t ht).trans hE0_bound)
  calc quasilinearEnergyL2 L δPlus δMinus t
      = ((wMin / 2) * quasilinearEnergyL2 L δPlus δMinus t) / (wMin / 2) := by
          field_simp [hwMin_pos.ne']
    _ ≤ (((wMax / 2) * quasilinearEnergyL2 L δPlus δMinus 0) *
          Real.exp (-(c * ψ * Real.sqrt υ) * t)) / (wMin / 2) :=
        div_le_div_of_nonneg_right hmul (by positivity)
    _ = (wMax / wMin) * quasilinearEnergyL2 L δPlus δMinus 0 *
          Real.exp (-(c * ψ * Real.sqrt υ) * t) := by
        field_simp [hwMin_pos.ne']

/-- Existential small-length / small-gain form of **Theorem 1**:
if $(2 \varepsilon_0 + 6 M) L < c$ (`\eqref{lbedingung}`), there exist $\psi > 0$,
$\upsilon \in (\tanh^2(\psi L), 1)$, and a small-gain threshold $\kappa > 0$ such that for all
$k_0^2 \le \kappa$ and $k_L^2 \le \kappa$, every classical solution on $[0, T]$ satisfying
`\eqref{sourcetermassumption}` and `\eqref{aprioribound1lemma}` decays exponentially in both the
Lyapunov functional $\mathcal{E}(t)$ and the $L^2$ energy on $[0, T]$. -/
theorem quasilinear_exp_stabilization_of_small_length
    {L ε₀ c d M : ℝ} (hL : 0 < L) (hc : 0 < c) (hcd : c ≤ d)
    (hlen : (2 * ε₀ + 6 * M) * L < c) :
    ∃ (ψ υ κ : ℝ), 0 < ψ ∧ Real.tanh (ψ * L) ^ 2 < υ ∧ υ < 1 ∧ 0 < κ ∧
      ∀ {T k₀ kL : ℝ} {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ} {δPlus δMinus : ℝ → ℝ → ℝ},
        IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus →
        HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus →
        HasLinearSourceUpperBound M GPlus GMinus →
        k₀ ^ 2 ≤ κ → kL ^ 2 ≤ κ →
        (∀ t ∈ Icc 0 T,
          quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus t ≤
            quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus 0 *
              Real.exp (-(c * ψ * Real.sqrt υ) * t)) ∧
        (∀ t ∈ Icc 0 T,
          quasilinearEnergyL2 L δPlus δMinus t ≤
            (Real.hyperbolicWeightMinus υ ψ (L / 2) / Real.hyperbolicWeightPlus υ ψ (L / 2)) *
              quasilinearEnergyL2 L δPlus δMinus 0 *
              Real.exp (-(c * ψ * Real.sqrt υ) * t)) := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hML : ((3 * M + ε₀) / c) * L < 1 / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
    linarith
  obtain ⟨ψ, hψ, υ, ⟨hυ_lo, hυ_hi⟩, hparam0, _⟩ :=
    (@Real.exists_hyperbolicWeight_joint_iff L ((3 * M + ε₀) / c) 0 hL).mpr
      ⟨by norm_num, by norm_num; exact hML⟩
  have hparam : 3 * M * L + ε₀ * L ≤ (c / 2) * (ψ * L) * (1 / Real.sqrt υ - Real.sqrt υ) := by
    have h1 : (((3 * M + ε₀) / c) * L) * c ≤
        ((ψ * L) / 2 * (1 / Real.sqrt υ - Real.sqrt υ)) * c :=
      mul_le_mul_of_nonneg_right hparam0 hc.le
    have h2 : (((3 * M + ε₀) / c) * L) * c = (3 * M + ε₀) * L := by
      field_simp [hc.ne']
    linarith
  set κ := (c / d) *
    (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2))
  have hκ_pos : 0 < κ :=
    mul_pos (div_pos hc hd)
      (div_pos (Real.hyperbolicWeightPlus_pos hL.le hψ hυ_lo ⟨by linarith, by linarith⟩)
        (Real.hyperbolicWeightMinus_pos hL.le hψ hυ_lo ⟨by linarith, by linarith⟩))
  refine ⟨ψ, υ, κ, hψ, hυ_lo, hυ_hi, hκ_pos, fun hsol hspd hsrc hk0 hkL ↦ ?_⟩
  exact (quasilinear_exp_stabilization_of_hyperbolicWeights
    hsol hspd hsrc hψ hυ_lo hυ_hi.le hparam hk0 hkL).2

/-- Intended-domain non-vacuity witness for **Theorem 1**:
on $(L, T) = (1, 1)$ with unit transport speeds $\lambda_+ \equiv 1$, $\lambda_- \equiv -1$,
zero source $G_\pm \equiv 0$, gains $k_0 = k_L = e^{-1}$, and weights $\psi = 1, \upsilon = 1$,
the non-zero smooth traveling-wave solution $\delta_+(t,x) = e^{x-t}$,
$\delta_-(t,x) = e^{1-x-t}$ satisfies every hypothesis of Theorem 1 and decays strictly. -/
theorem quasilinear_stabilization_witness_nonvacuous :
    let L : ℝ := 1
    let T : ℝ := 1
    let lamPlus : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let lamMinus : ℝ → ℝ → ℝ := fun _ _ ↦ -1
    let GPlus : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let GMinus : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let k₀ : ℝ := Real.exp (-1)
    let kL : ℝ := Real.exp (-1)
    let δPlus : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (x - t)
    let δMinus : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (1 - x - t)
    IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus ∧
      HasQuasilinearSpeedBounds L T 1 1 0 lamPlus lamMinus δPlus δMinus ∧
      HasLinearSourceUpperBound 0 GPlus GMinus ∧
      Real.tanh (1 * L) ^ 2 < (1 : ℝ) ∧
      (3 * (0 : ℝ) * L + 0 * L ≤ (1 / 2) * (1 * L) * (1 / Real.sqrt 1 - Real.sqrt 1)) ∧
      (k₀ ^ 2 ≤ (1 / 1) *
        (Real.hyperbolicWeightPlus 1 1 (L / 2) / Real.hyperbolicWeightMinus 1 1 (L / 2))) ∧
      0 < quasilinearHyperbolicLyapunov L 1 1 δPlus δMinus 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨zero_lt_one, zero_le_one⟩, ?_, ?_, ?_, ?_⟩
    · exact (Real.contDiff_exp.comp (contDiff_snd.sub contDiff_fst)).contDiffOn
    · exact (Real.contDiff_exp.comp
        ((contDiff_const.sub contDiff_snd).sub contDiff_fst)).contDiffOn
    · intro t _ x hx
      refine ⟨?_, ?_⟩
      · have hdt : HasDerivAt (fun s ↦ Real.exp (x - s)) (-Real.exp (x - t)) t := by
          have hlin : HasDerivAt (fun s ↦ x - s) (-1) t :=
            ((hasDerivAt_const t x).sub (hasDerivAt_id t)).congr_deriv (by ring)
          exact (hlin.exp).congr_deriv (by ring)
        have hdx : HasDerivAt (fun y ↦ Real.exp (y - t)) (Real.exp (x - t)) x := by
          have hlin : HasDerivAt (fun y ↦ y - t) 1 x :=
            ((hasDerivAt_id x).sub_const t).congr_deriv (by ring)
          exact (hlin.exp).congr_deriv (by ring)
        rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
        exact hdt.hasDerivWithinAt.congr_deriv (by ring)
      · have hdt : HasDerivAt (fun s ↦ Real.exp (1 - x - s)) (-Real.exp (1 - x - t)) t := by
          have hlin : HasDerivAt (fun s ↦ 1 - x - s) (-1) t :=
            ((hasDerivAt_const t (1 - x)).sub (hasDerivAt_id t)).congr_deriv (by ring)
          exact (hlin.exp).congr_deriv (by ring)
        have hdx : HasDerivAt (fun y ↦ Real.exp (1 - y - t)) (-Real.exp (1 - x - t)) x := by
          have hlin : HasDerivAt (fun y ↦ 1 - y - t) (-1) x :=
            (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).sub_const t).congr_deriv (by ring)
          exact (hlin.exp).congr_deriv (by ring)
        rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
        exact hdt.hasDerivWithinAt.congr_deriv (by ring)
    · intro t _
      refine ⟨?_, ?_⟩
      · simp only [zero_sub, sub_zero]
        rw [← Real.exp_add]
        congr 1; ring
      · simp only [sub_self, zero_sub]
        rw [← Real.exp_add]
        congr 1; ring
  · exact hasQuasilinearSpeedBounds_of_const zero_lt_one le_rfl le_rfl
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  · exact hasLinearSourceUpperBound_zero le_rfl
  · have ht1 : Real.tanh 1 < 1 := Real.tanh_lt_one 1
    have ht0 : 0 ≤ Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_nonneg
        (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))) (by norm_num))
        (Real.cosh_pos _).le
    rw [one_mul]
    nlinarith
  · simp
  · simp only [one_div, inv_one, one_mul, Real.hyperbolicWeightPlus_one,
      Real.hyperbolicWeightMinus_one]
    rw [sq, ← Real.exp_add, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by norm_num)
  · rw [quasilinearHyperbolicLyapunov_apply]
    refine mul_pos (by norm_num) ?_
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    · exact ((Real.continuous_hyperbolicWeightPlus 1 1).comp
          (continuous_id.sub continuous_const) |>.mul
        ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).pow 2) |>.add
        ((Real.continuous_hyperbolicWeightMinus 1 1).comp
          (continuous_id.sub continuous_const) |>.mul
        ((Real.continuous_exp.comp
          ((continuous_const.sub continuous_id).sub continuous_const)).pow 2))).continuousOn
    · intro x _
      rw [Real.hyperbolicWeightPlus_one, Real.hyperbolicWeightMinus_one]
      positivity
    · rw [Real.hyperbolicWeightPlus_one, Real.hyperbolicWeightMinus_one]
      positivity

private lemma strict_hyperbolic_exp_half_le : Real.exp (1 / 2) ≤ 2 := by
  have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hmul : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

private lemma strict_hyperbolic_tanh_half_sq_lt : Real.tanh ((1 / 2 : ℝ) * 1) ^ 2 < 1 / 2 := by
  rw [mul_one]
  have hexp_half : Real.exp (1 / 2) ≤ 2 := strict_hyperbolic_exp_half_le
  have hexp_one : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    rw [hsq]; nlinarith
  have hfrac : Real.tanh (1 / 2) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hp : Real.exp (1 / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hden : Real.exp (1 / 2) + (Real.exp (1 / 2))⁻¹ ≠ 0 := by positivity
    field_simp [hp, hden]
    rw [← hsq]; ring
  have h1_le : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have ht_nn : 0 ≤ Real.tanh (1 / 2) := by
    rw [hfrac]; exact div_nonneg (by linarith) (by positivity)
  have ht_le : Real.tanh (1 / 2) ≤ 3 / 5 := by
    rw [hfrac, div_le_iff₀ (by positivity)]
    linarith
  nlinarith

private lemma strict_hyperbolic_gain_bound :
    (Real.exp (-1)) ^ 2 ≤ (10 / 12 : ℝ) *
      (Real.hyperbolicWeightPlus (1 / 2) (1 / 2) (1 / 2) /
        Real.hyperbolicWeightMinus (1 / 2) (1 / 2) (1 / 2)) := by
  have hlhs : (Real.exp (-1)) ^ 2 ≤ 1 / 4 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith
    have hmul : (Real.exp (-1)) ^ 2 * Real.exp 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith [sq_nonneg (Real.exp (-1))]
  have hratio : Real.hyperbolicWeightPlus (1 / 2) (1 / 2) (1 / 2) /
      Real.hyperbolicWeightMinus (1 / 2) (1 / 2) (1 / 2) =
      (Real.sqrt (1 / 2) - Real.tanh (1 / 4)) / (Real.sqrt (1 / 2) + Real.tanh (1 / 4)) := by
    rw [Real.hyperbolicWeightPlus_eq_cosh_mul, Real.hyperbolicWeightMinus_eq_cosh_mul]
    have harg : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
    rw [harg]
    exact mul_div_mul_left _ _ (Real.cosh_pos _).ne'
  have ht4_le : Real.tanh (1 / 4) ≤ 1 / 3 := by
    have hfrac : Real.tanh (1 / 4) = (Real.exp (1 / 2) - 1) / (Real.exp (1 / 2) + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      have hp : Real.exp (1 / 4) ≠ 0 := (Real.exp_pos _).ne'
      have hsq : Real.exp (1 / 4) * Real.exp (1 / 4) = Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      have hden : Real.exp (1 / 4) + (Real.exp (1 / 4))⁻¹ ≠ 0 := by positivity
      field_simp [hp, hden]
      rw [← hsq]; ring
    rw [hfrac, div_le_iff₀ (by positivity)]
    linarith [strict_hyperbolic_exp_half_le]
  have ht4_nn : 0 ≤ Real.tanh (1 / 4) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_nonneg
      (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))) (by norm_num))
      (Real.cosh_pos _).le
  have hsqrt_ge : (7 / 10 : ℝ) ≤ Real.sqrt (1 / 2) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hrhs : (1 / 4 : ℝ) ≤ (10 / 12) *
      ((Real.sqrt (1 / 2) - Real.tanh (1 / 4)) / (Real.sqrt (1 / 2) + Real.tanh (1 / 4))) := by
    have hden : 0 < Real.sqrt (1 / 2) + Real.tanh (1 / 4) := by linarith
    rw [show (10 / 12 : ℝ) * ((Real.sqrt (1 / 2) - Real.tanh (1 / 4)) /
          (Real.sqrt (1 / 2) + Real.tanh (1 / 4))) =
        ((10 / 12) * (Real.sqrt (1 / 2) - Real.tanh (1 / 4))) /
          (Real.sqrt (1 / 2) + Real.tanh (1 / 4)) by ring,
      le_div_iff₀ hden]
    linarith
  rw [hratio]
  exact hlhs.trans hrhs

private lemma strict_hyperbolic_sol :
    IsClassicalQuasilinearSol 1 1 (fun _ _ ↦ 11) (fun _ _ ↦ -11)
      (fun u _ ↦ -(1 / 10) * u) (fun _ v ↦ -(1 / 10) * v)
      (Real.exp (-1)) (Real.exp (-1))
      (fun t x ↦ Real.exp (-(111 / 10) * t + x))
      (fun t x ↦ Real.exp (-(111 / 10) * t + (1 - x))) := by
  refine ⟨⟨zero_lt_one, zero_le_one⟩, ?_, ?_, ?_, ?_⟩
  · exact (Real.contDiff_exp.comp
      ((contDiff_const.mul contDiff_fst).add contDiff_snd)).contDiffOn
  · exact (Real.contDiff_exp.comp
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.sub contDiff_snd))).contDiffOn
  · intro t _ x hx
    refine ⟨?_, ?_⟩
    · have hdt : HasDerivAt (fun s ↦ Real.exp (-(111 / 10) * s + x))
          (-(111 / 10) * Real.exp (-(111 / 10) * t + x)) t := by
        have hlin : HasDerivAt (fun s ↦ -(111 / 10) * s + x) (-(111 / 10)) t := by
          simpa using ((hasDerivAt_id t).const_mul (-(111 / 10 : ℝ))).add_const x
        exact hlin.exp.congr_deriv (by ring)
      have hdx : HasDerivAt (fun y ↦ Real.exp (-(111 / 10) * t + y))
          (Real.exp (-(111 / 10) * t + x)) x := by
        have hlin : HasDerivAt (fun y ↦ -(111 / 10) * t + y) 1 x :=
          ((hasDerivAt_id x).const_add (-(111 / 10) * t)).congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
      exact hdt.hasDerivWithinAt.congr_deriv (by ring)
    · have hdt : HasDerivAt (fun s ↦ Real.exp (-(111 / 10) * s + (1 - x)))
          (-(111 / 10) * Real.exp (-(111 / 10) * t + (1 - x))) t := by
        have hlin : HasDerivAt (fun s ↦ -(111 / 10) * s + (1 - x)) (-(111 / 10)) t := by
          simpa using ((hasDerivAt_id t).const_mul (-(111 / 10 : ℝ))).add_const (1 - x)
        exact hlin.exp.congr_deriv (by ring)
      have hdx : HasDerivAt (fun y ↦ Real.exp (-(111 / 10) * t + (1 - y)))
          (-Real.exp (-(111 / 10) * t + (1 - x))) x := by
        have hlin : HasDerivAt (fun y ↦ -(111 / 10) * t + (1 - y)) (-1) x :=
          (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).const_add
            (-(111 / 10) * t)).congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
      exact hdt.hasDerivWithinAt.congr_deriv (by ring)
  · intro t _
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [← Real.exp_add]
      congr 1; ring
    · dsimp only
      rw [← Real.exp_add]
      congr 1; ring

private lemma strict_hyperbolic_lyapunov_pos :
    0 < quasilinearHyperbolicLyapunov 1 (1 / 2) (1 / 2)
      (fun t x ↦ Real.exp (-(111 / 10) * t + x))
      (fun t x ↦ Real.exp (-(111 / 10) * t + (1 - x))) 0 := by
  rw [quasilinearHyperbolicLyapunov_apply]
  refine mul_pos (by norm_num) ?_
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  · exact ((Real.continuous_hyperbolicWeightPlus (1 / 2) (1 / 2)).comp
        (continuous_id.sub continuous_const) |>.mul
      ((Real.continuous_exp.comp (continuous_const.add continuous_id)).pow 2) |>.add
      ((Real.continuous_hyperbolicWeightMinus (1 / 2) (1 / 2)).comp
        (continuous_id.sub continuous_const) |>.mul
      ((Real.continuous_exp.comp
        (continuous_const.add (continuous_const.sub continuous_id))).pow 2))).continuousOn
  · intro x hx
    have hp := hyperbolicWeightPlus_shift_pos zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)
      strict_hyperbolic_tanh_half_sq_lt (Ioc_subset_Icc_self hx)
    have hm := hyperbolicWeightMinus_shift_pos zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)
      strict_hyperbolic_tanh_half_sq_lt (Ioc_subset_Icc_self hx)
    exact add_nonneg (mul_nonneg hp.le (sq_nonneg _)) (mul_nonneg hm.le (sq_nonneg _))
  · have hp := hyperbolicWeightPlus_shift_pos zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)
      strict_hyperbolic_tanh_half_sq_lt ⟨le_rfl, zero_le_one⟩
    have hm := hyperbolicWeightMinus_shift_pos zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)
      strict_hyperbolic_tanh_half_sq_lt ⟨le_rfl, zero_le_one⟩
    exact add_pos (mul_pos hp (sq_pos_of_pos (Real.exp_pos _)))
      (mul_pos hm (sq_pos_of_pos (Real.exp_pos _)))

/-- Strictly hyperbolic, non-zero-source non-vacuity witness for **Theorem 1**: on
$(L, T) = (1, 1)$ with $c = 10 < d = 12$,
$\varepsilon_0 = M = 1/10 > 0$, strictly hyperbolic weight parameters $\psi = 1/2$,
$\upsilon = 1/2 \in (\tanh^2(1/2), 1)$, transport speeds $\lambda_\pm \equiv \pm 11$, non-zero
dissipative source $G_+(\delta_+, \delta_-) = -\frac{1}{10}\delta_+$,
$G_-(\delta_+, \delta_-) = -\frac{1}{10}\delta_-$, and boundary gains $k_0 = k_L = e^{-1}$, the
smooth solution $\delta_+(t, x) = e^{-(111/10)t + x}$, $\delta_-(t, x) = e^{-(111/10)t + (1 - x)}$
jointly satisfies every hypothesis of `quasilinear_exp_stabilization_of_hyperbolicWeights` with
strictly positive initial Lyapunov energy. -/
theorem quasilinear_stabilization_witness_strict_hyperbolic :
    let L : ℝ := 1
    let T : ℝ := 1
    let c : ℝ := 10
    let d : ℝ := 12
    let ε₀ : ℝ := 1 / 10
    let M : ℝ := 1 / 10
    let ψ : ℝ := 1 / 2
    let υ : ℝ := 1 / 2
    let lamPlus : ℝ → ℝ → ℝ := fun _ _ ↦ 11
    let lamMinus : ℝ → ℝ → ℝ := fun _ _ ↦ -11
    let GPlus : ℝ → ℝ → ℝ := fun u _ ↦ -(1 / 10) * u
    let GMinus : ℝ → ℝ → ℝ := fun _ v ↦ -(1 / 10) * v
    let k₀ : ℝ := Real.exp (-1)
    let kL : ℝ := Real.exp (-1)
    let δPlus : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-(111 / 10) * t + x)
    let δMinus : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-(111 / 10) * t + (1 - x))
    (0 < c ∧ c < d ∧ 0 < ε₀ ∧ 0 < M ∧ 0 < ψ ∧ Real.tanh (ψ * L) ^ 2 < υ ∧ υ < 1) ∧
      IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus ∧
      HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus ∧
      HasLinearSourceUpperBound M GPlus GMinus ∧
      (3 * M * L + ε₀ * L ≤ (c / 2) * (ψ * L) * (1 / Real.sqrt υ - Real.sqrt υ)) ∧
      (k₀ ^ 2 ≤ (c / d) *
        (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2))) ∧
      (kL ^ 2 ≤ (c / d) *
        (Real.hyperbolicWeightPlus υ ψ (L / 2) / Real.hyperbolicWeightMinus υ ψ (L / 2))) ∧
      0 < quasilinearHyperbolicLyapunov L υ ψ δPlus δMinus 0 := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      strict_hyperbolic_tanh_half_sq_lt, by norm_num⟩,
    strict_hyperbolic_sol,
    hasQuasilinearSpeedBounds_of_const (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
    ?_, ?_, strict_hyperbolic_gain_bound, strict_hyperbolic_gain_bound,
    strict_hyperbolic_lyapunov_pos⟩
  · refine ⟨by norm_num, fun u v ↦ ⟨?_, ?_⟩⟩
    · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      nlinarith [abs_nonneg v]
    · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      nlinarith [abs_nonneg u]
  · have hs_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hs_le : Real.sqrt (1 / 2) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
    have hrhs : (10 / 2 : ℝ) * ((1 / 2) * 1) * (1 / Real.sqrt (1 / 2) - Real.sqrt (1 / 2)) =
        (5 / 4) / Real.sqrt (1 / 2) := by
      field_simp [hs_pos.ne']
      rw [hs_sq]; ring
    rw [hrhs, le_div_iff₀ hs_pos]
    linarith

end Stabilization

end HyperbolicBalance

end arxiv_2410_00671

end Papers

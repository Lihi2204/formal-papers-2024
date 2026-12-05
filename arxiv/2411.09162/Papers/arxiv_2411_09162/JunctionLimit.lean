module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Redle, Michael Herty, "An
   Asymptotic-Preserving Scheme for Isentropic Flow in Pipe Networks", arXiv:2411.09162,
   https://arxiv.org/abs/2411.09162v1, DOI: https://doi.org/10.3934/nhm.2025013. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09162.Discretization

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Junction Half-Riemann Lax Curves, Low-Mach Limit (Lemma 3.2), and Boundary Stencils

This module formalizes Section 3.5 of
Michael Redle and Michael Herty, *An Asymptotic-Preserving Scheme for Isentropic Flow in Pipe
Networks*, *Networks and Heterogeneous Media* **20**(1) (2025), 254–285 (`arXiv:2411.09162v1`):

1. **Outward junction sign convention, half-Riemann initial data, and isentropic Lax curves**
   (`\eqref{eq:half_R}`, `\eqref{eq:Lax}`):
   outward sign convention `orientOutward` converting `IsJunctionMassConserved` into a signed sum
   over all $K$ pipes, half-Riemann initial profile `halfRiemannInit`, rarefaction and shock
   momentum jumps `laxRarefactionTerm`, `laxShockTerm`, and `laxWaveJump`, forward 1-Lax curve
   `laxCurve1Plus` and reversed 2-Lax curve `laxCurve2Minus`, closed-form evaluation of
   `ConservationLaw.rarefactionIntegral` for the isentropic pressure law, and exact bridges
   identifying `laxCurve1Plus`, `laxCurve2Minus`, and `laxWaveJump` with
   `ConservationLaw.backWaveCurve` and `ConservationLaw.frontWaveCurve`.
2. **Nonlinear junction coupling system, Lemma 3.2, and Remark 3.3** (`\eqref{eq:Lax_sys}`,
   `\eqref{eq:syseps}`, `\eqref{eq:syslim}`):
   composed half-Riemann flux `junctionComposedLaxTerm`, exact $\varepsilon$-rescaled identity
   across all four rarefaction/shock branch pairings, pure-shock specialization `\eqref{eq:syseps}`,
   finite-$\varepsilon$ system `IsJunctionLaxSystemSolution` and limiting system
   `IsLimitingJunctionLaxSolution` (with zero-momentum equivalence matching line 1010), sharp
   necessary-and-sufficient positive unique solvability (`∃!`) of both the finite-$\varepsilon$ and
   limiting junction systems, unconditional unique positive solvability under $\rho^0 \le \rho^n$
   (covering Lemma 3.2's shock regime $\rho^0 < \rho^n$ and steady states), unconditional
   $\varepsilon \to 0^+$ convergence of the finite-$\varepsilon$ junction solution to the unique
   limiting solution, and Remark 3.3's $\varepsilon \to 0^+$ reduction for equal-momentum and
   pressure-loss junction conditions.
3. **Additional boundary reconstructions at pipe intersections**:
   first-order ghost-cell interface evaluation `centralUpwindFlux_junction_firstOrder` and
   left/right boundary flux-ratio difference stencils `leftBoundaryRatioDiff` and
   `rightBoundaryRatioDiff` with ghost-extrapolation and `forwardDiff`/`backwardDiff` reductions.

## Main declarations

- Lax curves & bridges: `ConservationLaw.PipeNetwork.orientOutward`,
  `ConservationLaw.PipeNetwork.halfRiemannInit`,
  `ConservationLaw.PipeNetwork.laxRarefactionTerm`,
  `ConservationLaw.PipeNetwork.laxShockTerm`,
  `ConservationLaw.PipeNetwork.laxWaveJump`,
  `ConservationLaw.PipeNetwork.laxCurve1Plus`,
  `ConservationLaw.PipeNetwork.laxCurve2Minus`,
  `ConservationLaw.PipeNetwork.rarefactionIntegral_isentropicPressureDeriv`,
  `ConservationLaw.PipeNetwork.laxWaveJump_eq_mul_frontWaveCurve`,
  `ConservationLaw.PipeNetwork.laxCurve1Plus_eq_mul_backWaveCurve`,
  `ConservationLaw.PipeNetwork.laxCurve2Minus_eq_mul_frontWaveCurve`.
- Junction limit (Lemma 3.2 & Remark 3.3): `ConservationLaw.PipeNetwork.junctionComposedLaxTerm`,
  `ConservationLaw.PipeNetwork.IsJunctionLaxSystemSolution`,
  `ConservationLaw.PipeNetwork.IsLimitingJunctionLaxSolution`,
  `ConservationLaw.PipeNetwork.isLimitingJunctionLaxSolution_iff_zero_momentum`,
  `ConservationLaw.PipeNetwork.existsUnique_pos_isLimitingJunctionLaxSolution_iff`,
  `ConservationLaw.PipeNetwork.existsUnique_pos_isLimitingJunctionLaxSolution_of_le`,
  `ConservationLaw.PipeNetwork.existsUnique_pos_isJunctionLaxSystemSolution_iff`,
  `ConservationLaw.PipeNetwork.tendsto_junctionLaxSystem_to_limiting`,
  `ConservationLaw.PipeNetwork.isLimitingJunctionLaxSolution_of_tendsto_equalMomentum`,
  `ConservationLaw.PipeNetwork.isLimitingJunctionLaxSolution_of_tendsto_pressureLoss`.
- Boundary stencils: `ConservationLaw.PipeNetwork.centralUpwindFlux_junction_firstOrder`,
  `ConservationLaw.PipeNetwork.leftBoundaryRatioDiff`,
  `ConservationLaw.PipeNetwork.rightBoundaryRatioDiff`,
  `ConservationLaw.PipeNetwork.leftBoundaryRatioDiff_eq_forwardDiff`,
  `ConservationLaw.PipeNetwork.rightBoundaryRatioDiff_eq_backwardDiff`,
  `ConservationLaw.PipeNetwork.centralDiff_boundary_eq_half_ratioDiff`.

## Source correspondence

- `main.tex` (`arXiv:2411.09162v1`):
  `\label{sec3.5}`, `\eqref{eq:half_R}`, `\eqref{eq:Lax_sys}`,
  `\eqref{eq:Lax}`, `\eqref{eq:syseps}`, `\eqref{eq:syslim}`,
  `\label{sec3.5.2}`.

## Formalization Notes

None for the declarations in this module; see `README.md#formalization-notes` for
compiled-source discrepancies in Sections 2.2 and 3.6.
-/

@[expose] public section

noncomputable section

open Filter Set Topology NumericalAnalysis.FiniteVolume

namespace ConservationLaw.PipeNetwork

/-! ### 1. Outward Junction Orientation, Half-Riemann Data, and Isentropic Lax Curves -/

section LaxCurves

/-- Outward-from-junction orientation of pipe fluxes: ingoing pipes ($k < m$, where the junction is
at the right pipe end $x_{N+1/2}^{(k)}$) carry a minus sign, and outgoing pipes ($k \ge m$, where
the junction is at $x_{1/2}^{(k)}$) carry a plus sign. -/
def orientOutward (m : ℕ) {K : ℕ} (q : Fin K → ℝ) (k : Fin K) : ℝ :=
  if k.val < m then -q k else q k

theorem orientOutward_def (m : ℕ) {K : ℕ} (q : Fin K → ℝ) (k : Fin K) :
    orientOutward m q k = if k.val < m then -q k else q k := rfl

/-- Junction mass conservation `IsJunctionMassConserved` is equivalent to vanishing of the signed
sum of `orientOutward` fluxes across all $K$ pipes. -/
theorem isJunctionMassConserved_iff_sum_orientOutward_eq_zero (m : ℕ) {K : ℕ}
    (ρ u : Fin K → ℝ) :
    IsJunctionMassConserved m ρ u ↔
      ∑ k : Fin K, orientOutward m (fun i ↦ ρ i * u i) k = 0 := by
  rw [isJunctionMassConserved_iff]
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin K ↦ k.val < m)
    (fun k ↦ orientOutward m (fun i ↦ ρ i * u i) k)).symm
  have hin : (Finset.univ.filter fun k : Fin K ↦ k.val < m).sum
        (fun k ↦ orientOutward m (fun i ↦ ρ i * u i) k) =
      -(Finset.univ.filter fun k : Fin K ↦ k.val < m).sum (fun k ↦ ρ k * u k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [orientOutward_def, (Finset.mem_filter.mp hk).2]
  have hout : (Finset.univ.filter fun k : Fin K ↦ ¬ k.val < m).sum
        (fun k ↦ orientOutward m (fun i ↦ ρ i * u i) k) =
      (Finset.univ.filter fun l : Fin K ↦ m ≤ l.val).sum (fun l ↦ ρ l * u l) := by
    have hset : (Finset.univ.filter fun k : Fin K ↦ ¬ k.val < m) =
        Finset.univ.filter fun l : Fin K ↦ m ≤ l.val := by
      ext k; simp [not_lt]
    rw [hset]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [orientOutward_def, not_lt.mpr (Finset.mem_filter.mp hk).2]
  rw [hpart, hin, hout]
  constructor <;> intro h <;> linarith

/-- Piecewise-constant initial condition of the junction half-Riemann problem:
$\bm{U}(x, 0) = \bm{U}^*$ for $x \le 0$ and $(\bm{U}^0)^{(k)}$ for $x > 0$. -/
def halfRiemannInit (uStar u0 : Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  if x ≤ 0 then uStar else u0

theorem halfRiemannInit_def (uStar u0 : Fin 2 → ℝ) (x : ℝ) :
    halfRiemannInit uStar u0 x = if x ≤ 0 then uStar else u0 := rfl

@[simp, grind =]
theorem halfRiemannInit_of_le (uStar u0 : Fin 2 → ℝ) {x : ℝ} (hx : x ≤ 0) :
    halfRiemannInit uStar u0 x = uStar := by simp [halfRiemannInit, hx]

@[simp, grind =]
theorem halfRiemannInit_of_gt (uStar u0 : Fin 2 → ℝ) {x : ℝ} (hx : 0 < x) :
    halfRiemannInit uStar u0 x = u0 := by simp [halfRiemannInit, not_le.mpr hx]

/-- Unscaled rarefaction momentum jump
$g(\rho, \widehat{\rho}) = \frac{2}{\gamma - 1} \rho (\sqrt{p'(\rho)} - \sqrt{p'(\widehat{\rho})})$.
-/
def laxRarefactionTerm (γ ρ ρHat : ℝ) : ℝ :=
  (2 / (γ - 1)) * ρ *
    (Real.sqrt (isentropicPressureDeriv γ ρ) - Real.sqrt (isentropicPressureDeriv γ ρHat))

theorem laxRarefactionTerm_def (γ ρ ρHat : ℝ) :
    laxRarefactionTerm γ ρ ρHat =
      (2 / (γ - 1)) * ρ *
        (Real.sqrt (isentropicPressureDeriv γ ρ) -
          Real.sqrt (isentropicPressureDeriv γ ρHat)) := rfl

@[simp, grind =]
theorem laxRarefactionTerm_self (γ ρ : ℝ) : laxRarefactionTerm γ ρ ρ = 0 := by
  simp [laxRarefactionTerm]

/-- Unscaled Rankine–Hugoniot shock momentum jump
$h(\rho, \widehat{\rho}) = \sqrt{\frac{\rho}{\widehat{\rho}} (\rho - \widehat{\rho})
(p(\rho) - p(\widehat{\rho}))}$. -/
def laxShockTerm (γ ρ ρHat : ℝ) : ℝ :=
  Real.sqrt ((ρ / ρHat) * (ρ - ρHat) *
    (isentropicPressure γ ρ - isentropicPressure γ ρHat))

theorem laxShockTerm_def (γ ρ ρHat : ℝ) :
    laxShockTerm γ ρ ρHat =
      Real.sqrt ((ρ / ρHat) * (ρ - ρHat) *
        (isentropicPressure γ ρ - isentropicPressure γ ρHat)) := rfl

@[simp, grind =]
theorem laxShockTerm_self (γ ρ : ℝ) : laxShockTerm γ ρ ρ = 0 := by
  simp [laxShockTerm]

/-- Combined $\varepsilon$-independent Lax momentum jump matching $g(\rho, \widehat{\rho})$ for
$\rho \le \widehat{\rho}$ and $h(\rho, \widehat{\rho})$ for $\rho > \widehat{\rho}$. -/
def laxWaveJump (γ ρ ρHat : ℝ) : ℝ :=
  if ρ ≤ ρHat then laxRarefactionTerm γ ρ ρHat else laxShockTerm γ ρ ρHat

theorem laxWaveJump_def (γ ρ ρHat : ℝ) :
    laxWaveJump γ ρ ρHat =
      if ρ ≤ ρHat then laxRarefactionTerm γ ρ ρHat else laxShockTerm γ ρ ρHat := rfl

@[simp, grind =]
theorem laxWaveJump_self (γ ρ : ℝ) : laxWaveJump γ ρ ρ = 0 := by
  simp [laxWaveJump]

theorem laxWaveJump_of_le (γ : ℝ) {ρ ρHat : ℝ} (h : ρ ≤ ρHat) :
    laxWaveJump γ ρ ρHat = laxRarefactionTerm γ ρ ρHat := by simp [laxWaveJump, h]

theorem laxWaveJump_of_gt (γ : ℝ) {ρ ρHat : ℝ} (h : ρHat < ρ) :
    laxWaveJump γ ρ ρHat = laxShockTerm γ ρ ρHat := by simp [laxWaveJump, not_le.mpr h]

/-- Forward 1-Lax momentum curve $L_1^+(\rho; \widehat{\rho}, \widehat{q})$ at scale
$\varepsilon$. -/
def laxCurve1Plus (γ ε ρ ρHat qHat : ℝ) : ℝ :=
  if ρ ≤ ρHat then
    (ρ / ρHat) * qHat -
      (2 / (γ - 1)) * ρ * (1 / ε) *
        (Real.sqrt (isentropicPressureDeriv γ ρ) - Real.sqrt (isentropicPressureDeriv γ ρHat))
  else
    (ρ / ρHat) * qHat -
      (1 / ε) * Real.sqrt ((ρ / ρHat) * (ρ - ρHat) *
        (isentropicPressure γ ρ - isentropicPressure γ ρHat))

theorem laxCurve1Plus_def (γ ε ρ ρHat qHat : ℝ) :
    laxCurve1Plus γ ε ρ ρHat qHat =
      if ρ ≤ ρHat then
        (ρ / ρHat) * qHat -
          (2 / (γ - 1)) * ρ * (1 / ε) *
            (Real.sqrt (isentropicPressureDeriv γ ρ) -
              Real.sqrt (isentropicPressureDeriv γ ρHat))
      else
        (ρ / ρHat) * qHat -
          (1 / ε) * Real.sqrt ((ρ / ρHat) * (ρ - ρHat) *
            (isentropicPressure γ ρ - isentropicPressure γ ρHat)) := rfl

/-- Reversed 2-Lax momentum curve $L_2^-(\rho; \widehat{\rho}, \widehat{q})$ at scale
$\varepsilon$. -/
def laxCurve2Minus (γ ε ρ ρHat qHat : ℝ) : ℝ :=
  if ρ ≤ ρHat then
    (ρ / ρHat) * qHat -
      (2 / (γ - 1)) * ρ * (1 / ε) *
        (Real.sqrt (isentropicPressureDeriv γ ρHat) - Real.sqrt (isentropicPressureDeriv γ ρ))
  else
    (ρ / ρHat) * qHat +
      (1 / ε) * Real.sqrt ((ρ / ρHat) * (ρ - ρHat) *
        (isentropicPressure γ ρ - isentropicPressure γ ρHat))

theorem laxCurve2Minus_def (γ ε ρ ρHat qHat : ℝ) :
    laxCurve2Minus γ ε ρ ρHat qHat =
      if ρ ≤ ρHat then
        (ρ / ρHat) * qHat -
          (2 / (γ - 1)) * ρ * (1 / ε) *
            (Real.sqrt (isentropicPressureDeriv γ ρHat) -
              Real.sqrt (isentropicPressureDeriv γ ρ))
      else
        (ρ / ρHat) * qHat +
          (1 / ε) * Real.sqrt ((ρ / ρHat) * (ρ - ρHat) *
            (isentropicPressure γ ρ - isentropicPressure γ ρHat)) := rfl

/-- Unified decomposition $L_1^+(\rho; \widehat{\rho}, \widehat{q}) =
\frac{\rho}{\widehat{\rho}} \widehat{q} - \frac{1}{\varepsilon} \mathrm{laxWaveJump}_\gamma(\rho,
\widehat{\rho})$. -/
theorem laxCurve1Plus_eq_sub_laxWaveJump (γ ε ρ ρHat qHat : ℝ) :
    laxCurve1Plus γ ε ρ ρHat qHat = (ρ / ρHat) * qHat - laxWaveJump γ ρ ρHat / ε := by
  rw [laxCurve1Plus_def, laxWaveJump_def]
  split_ifs <;> simp only [laxRarefactionTerm_def, laxShockTerm_def] <;> ring

/-- Unified decomposition $L_2^-(\rho; \widehat{\rho}, \widehat{q}) =
\frac{\rho}{\widehat{\rho}} \widehat{q} + \frac{1}{\varepsilon} \mathrm{laxWaveJump}_\gamma(\rho,
\widehat{\rho})$. -/
theorem laxCurve2Minus_eq_add_laxWaveJump (γ ε ρ ρHat qHat : ℝ) :
    laxCurve2Minus γ ε ρ ρHat qHat = (ρ / ρHat) * qHat + laxWaveJump γ ρ ρHat / ε := by
  rw [laxCurve2Minus_def, laxWaveJump_def]
  split_ifs <;> simp only [laxRarefactionTerm_def, laxShockTerm_def] <;> ring

@[simp, grind =]
theorem laxCurve1Plus_self (γ ε : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (q : ℝ) :
    laxCurve1Plus γ ε ρ ρ q = q := by
  rw [laxCurve1Plus_eq_sub_laxWaveJump, laxWaveJump_self, zero_div, sub_zero, div_self hρ, one_mul]

@[simp, grind =]
theorem laxCurve2Minus_self (γ ε : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (q : ℝ) :
    laxCurve2Minus γ ε ρ ρ q = q := by
  rw [laxCurve2Minus_eq_add_laxWaveJump, laxWaveJump_self, zero_div, add_zero, div_self hρ, one_mul]

/-- Explicit power formula $\sqrt{p'(\rho)} = \sqrt{\gamma}\,\rho^{(\gamma - 1)/2}$ for
$\gamma \ge 0$ and $\rho > 0$. -/
theorem sqrt_isentropicPressureDeriv_eq_rpow {γ ρ : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) :
    Real.sqrt (isentropicPressureDeriv γ ρ) = Real.sqrt γ * ρ ^ ((γ - 1) / 2) := by
  rw [isentropicPressureDeriv_def, Real.sqrt_mul hγ]
  have hsq : (ρ ^ ((γ - 1) / 2)) ^ 2 = ρ ^ (γ - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hρ.le]
    ring_nf
  rw [← hsq, Real.sqrt_sq (Real.rpow_pos_of_pos hρ _).le]

/-- Closed-form evaluation of `ConservationLaw.rarefactionIntegral` for the unscaled isentropic
pressure law ($\gamma > 1$, $a > 0$, $b > 0$). -/
theorem rarefactionIntegral_isentropicPressureDeriv {γ a b : ℝ} (hγ : 1 < γ)
    (ha : 0 < a) (hb : 0 < b) :
    ConservationLaw.rarefactionIntegral (isentropicPressureDeriv γ) a b =
      (2 / (γ - 1)) *
        (Real.sqrt (isentropicPressureDeriv γ b) - Real.sqrt (isentropicPressureDeriv γ a)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  let F : ℝ → ℝ := fun s ↦ (2 * Real.sqrt γ / (γ - 1)) * s ^ ((γ - 1) / 2)
  have hsub : uIcc a b ⊆ Ioi 0 := fun s hs ↦ by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hs; exact ha.trans_le hs.1
    · rw [uIcc_of_ge h] at hs; exact hb.trans_le hs.1
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt F (Real.sqrt (isentropicPressureDeriv γ s) / s) s := fun s hs ↦ by
    have hs_pos : 0 < s := hsub hs
    have hd := (Real.hasDerivAt_rpow_const (p := (γ - 1) / 2) (Or.inl hs_pos.ne')).const_mul
      (2 * Real.sqrt γ / (γ - 1))
    refine hd.congr_deriv ?_
    rw [sqrt_isentropicPressureDeriv_eq_rpow hγ_pos.le hs_pos,
      Real.rpow_sub hs_pos ((γ - 1) / 2) 1, Real.rpow_one]
    field_simp [hγ1, hs_pos.ne']
  have hint : IntervalIntegrable (fun s ↦ Real.sqrt (isentropicPressureDeriv γ s) / s)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable (fun s hs ↦ ?_)
    have hs_pos : 0 < s := hsub hs
    have hc : ContinuousAt (fun r ↦ Real.sqrt (γ * r ^ (γ - 1)) / r) s := by
      refine ContinuousAt.div ?_ continuousAt_id hs_pos.ne'
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.mul (Real.continuousAt_rpow_const s (γ - 1) (Or.inl hs_pos.ne')))
    exact hc.continuousWithinAt
  rw [ConservationLaw.rarefactionIntegral_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [sqrt_isentropicPressureDeriv_eq_rpow hγ_pos.le ha,
    sqrt_isentropicPressureDeriv_eq_rpow hγ_pos.le hb]
  ring

/-- Closed-form evaluation of `ConservationLaw.rarefactionIntegral` for the $\varepsilon$-scaled
isentropic pressure derivative $p'(\rho)/\varepsilon^2$ ($\gamma > 1$, $\varepsilon > 0$,
$a > 0$, $b > 0$). -/
theorem rarefactionIntegral_scaled_isentropicPressureDeriv {γ ε a b : ℝ} (hγ : 1 < γ)
    (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    ConservationLaw.rarefactionIntegral (fun s ↦ isentropicPressureDeriv γ s / ε ^ 2) a b =
      (2 / (γ - 1)) * (isentropicSoundSpeed γ ε b - isentropicSoundSpeed γ ε a) := by
  rw [ConservationLaw.rarefactionIntegral_def]
  have hsub : uIcc a b ⊆ Ioi 0 := fun s hs ↦ by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hs; exact ha.trans_le hs.1
    · rw [uIcc_of_ge h] at hs; exact hb.trans_le hs.1
  have hcongr : ∫ s in a..b, Real.sqrt (isentropicPressureDeriv γ s / ε ^ 2) / s =
      ∫ s in a..b, (1 / ε) * (Real.sqrt (isentropicPressureDeriv γ s) / s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_pos : 0 < s := hsub hs
    rw [Real.sqrt_div (isentropicPressureDeriv_nonneg (zero_lt_one.trans hγ).le hs_pos.le),
      Real.sqrt_sq hε.le]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← ConservationLaw.rarefactionIntegral_def,
    rarefactionIntegral_isentropicPressureDeriv hγ ha hb, isentropicSoundSpeed_eq_sqrt_div,
    isentropicSoundSpeed_eq_sqrt_div]
  ring

/-- Exact bridge identifying `laxWaveJump` with $\rho$ times `ConservationLaw.frontWaveCurve` at
zero reference velocity ($\gamma > 1$, $\rho > 0$, $\widehat{\rho} > 0$). -/
theorem laxWaveJump_eq_mul_frontWaveCurve {γ ρ ρHat : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (hρHat : 0 < ρHat) :
    laxWaveJump γ ρ ρHat =
      ρ * ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ)
        ρHat 0 ρ := by
  by_cases hle : ρ ≤ ρHat
  · rw [laxWaveJump_of_le γ hle, ConservationLaw.frontWaveCurve_of_le _ _ hle,
      rarefactionIntegral_isentropicPressureDeriv hγ hρ hρHat, laxRarefactionTerm_def]
    ring
  · push Not at hle
    rw [laxWaveJump_of_gt γ hle, ConservationLaw.frontWaveCurve_of_gt _ _ hle,
      ConservationLaw.frontShockVelocity_def, zero_add, laxShockTerm_def,
      ConservationLaw.shockJumpFactor_def]
    have hmul : ρ * Real.sqrt ((isentropicPressure γ ρHat - isentropicPressure γ ρ) *
          (1 / ρ - 1 / ρHat)) =
        Real.sqrt (ρ ^ 2 * ((isentropicPressure γ ρHat - isentropicPressure γ ρ) *
          (1 / ρ - 1 / ρHat))) := by
      rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    rw [hmul]
    congr 1
    field_simp [hρ.ne', hρHat.ne']
    ring

/-- Exact bridge identifying the forward 1-Lax curve `laxCurve1Plus` with $\rho$ times
`ConservationLaw.backWaveCurve` for the $\varepsilon$-scaled isentropic pressure law. -/
theorem laxCurve1Plus_eq_mul_backWaveCurve {γ ε ρ ρHat uHat : ℝ} (hγ : 1 < γ) (hε : 0 < ε)
    (hρ : 0 < ρ) (hρHat : 0 < ρHat) :
    laxCurve1Plus γ ε ρ ρHat (ρHat * uHat) =
      ρ * ConservationLaw.backWaveCurve (fun r ↦ isentropicPressure γ r / ε ^ 2)
        (fun r ↦ isentropicPressureDeriv γ r / ε ^ 2) ρHat uHat ρ := by
  rw [laxCurve1Plus_eq_sub_laxWaveJump]
  by_cases hle : ρ ≤ ρHat
  · rw [laxWaveJump_of_le γ hle, ConservationLaw.backWaveCurve_of_le _ _ hle,
      rarefactionIntegral_scaled_isentropicPressureDeriv hγ hε hρHat hρ,
      isentropicSoundSpeed_eq_sqrt_div, isentropicSoundSpeed_eq_sqrt_div, laxRarefactionTerm_def]
    field_simp [hρHat.ne', hε.ne']
  · push Not at hle
    rw [laxWaveJump_of_gt γ hle, ConservationLaw.backWaveCurve_of_gt _ _ hle,
      ConservationLaw.backShockVelocity_def, ConservationLaw.shockJumpFactor_def, laxShockTerm_def]
    have hrad : (isentropicPressure γ ρ / ε ^ 2 - isentropicPressure γ ρHat / ε ^ 2) *
          (1 / ρHat - 1 / ρ) =
        ((ρ / ρHat) * (ρ - ρHat) *
          (isentropicPressure γ ρ - isentropicPressure γ ρHat)) / (ε * ρ) ^ 2 := by
      field_simp [hε.ne', hρ.ne', hρHat.ne']
    have hnum_nonneg : 0 ≤ (ρ / ρHat) * (ρ - ρHat) *
        (isentropicPressure γ ρ - isentropicPressure γ ρHat) := by
      refine mul_nonneg (mul_nonneg (div_pos hρ hρHat).le (sub_pos.mpr hle).le) ?_
      exact sub_nonneg.mpr
        ((strictMonoOn_isentropicPressure (zero_lt_one.trans hγ) hρHat hρ hle).le)
    rw [hrad, Real.sqrt_div hnum_nonneg, Real.sqrt_sq (mul_pos hε hρ).le]
    field_simp [hε.ne', hρ.ne', hρHat.ne']

/-- Exact bridge identifying the reversed 2-Lax curve `laxCurve2Minus` with $\rho$ times
`ConservationLaw.frontWaveCurve` for the $\varepsilon$-scaled isentropic pressure law. -/
theorem laxCurve2Minus_eq_mul_frontWaveCurve {γ ε ρ ρHat uHat : ℝ} (hγ : 1 < γ) (hε : 0 < ε)
    (hρ : 0 < ρ) (hρHat : 0 < ρHat) :
    laxCurve2Minus γ ε ρ ρHat (ρHat * uHat) =
      ρ * ConservationLaw.frontWaveCurve (fun r ↦ isentropicPressure γ r / ε ^ 2)
        (fun r ↦ isentropicPressureDeriv γ r / ε ^ 2) ρHat uHat ρ := by
  rw [laxCurve2Minus_eq_add_laxWaveJump, laxWaveJump_eq_mul_frontWaveCurve hγ hρ hρHat]
  by_cases hle : ρ ≤ ρHat
  · rw [ConservationLaw.frontWaveCurve_of_le _ _ hle,
      ConservationLaw.frontWaveCurve_of_le _ _ hle,
      rarefactionIntegral_isentropicPressureDeriv hγ hρ hρHat,
      rarefactionIntegral_scaled_isentropicPressureDeriv hγ hε hρ hρHat,
      isentropicSoundSpeed_eq_sqrt_div, isentropicSoundSpeed_eq_sqrt_div]
    field_simp [hρHat.ne', hε.ne']
    ring
  · push Not at hle
    rw [ConservationLaw.frontWaveCurve_of_gt _ _ hle,
      ConservationLaw.frontWaveCurve_of_gt _ _ hle,
      ConservationLaw.frontShockVelocity_def, ConservationLaw.frontShockVelocity_def,
      ConservationLaw.shockJumpFactor_def, ConservationLaw.shockJumpFactor_def]
    have hrad : (isentropicPressure γ ρHat / ε ^ 2 - isentropicPressure γ ρ / ε ^ 2) *
          (1 / ρ - 1 / ρHat) =
        ((isentropicPressure γ ρHat - isentropicPressure γ ρ) * (1 / ρ - 1 / ρHat)) / ε ^ 2 := by
      field_simp [hε.ne']
    have hnn : 0 ≤ (isentropicPressure γ ρHat - isentropicPressure γ ρ) * (1 / ρ - 1 / ρHat) := by
      have hp_lt := strictMonoOn_isentropicPressure (zero_lt_one.trans hγ) hρHat hρ hle
      have hinv_lt : 1 / ρ < 1 / ρHat := one_div_lt_one_div_of_lt hρHat hle
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp_lt.le) (sub_nonpos.mpr hinv_lt.le)
    rw [hrad, Real.sqrt_div hnn, Real.sqrt_sq hε.le]
    field_simp [hρHat.ne', hε.ne']
    ring

end LaxCurves

/-! ### 2. Nonlinear Junction System, Lemma 3.2 (Low-Mach Limit), and Remark 3.3 -/

section JunctionLaxLimit

/-- Composed half-Riemann junction momentum flux
$(\rho^* u^*)^{(k)} = L_2^-((\rho^*)^{(k)}; (\rho^n)^{(k)}, L_1^+((\rho^n)^{(k)}; (\rho^0)^{(k)},
(q^0)^{(k)}))$. -/
def junctionComposedLaxTerm (γ ε ρStar ρn ρ0 q0 : ℝ) : ℝ :=
  laxCurve2Minus γ ε ρStar ρn (laxCurve1Plus γ ε ρn ρ0 q0)

theorem junctionComposedLaxTerm_def (γ ε ρStar ρn ρ0 q0 : ℝ) :
    junctionComposedLaxTerm γ ε ρStar ρn ρ0 q0 =
      laxCurve2Minus γ ε ρStar ρn (laxCurve1Plus γ ε ρn ρ0 q0) := rfl

/-- Exact $\varepsilon$-rescaled identity for `junctionComposedLaxTerm` valid across all four
rarefaction/shock branch pairings whenever $\varepsilon \neq 0$ and $\rho^n \neq 0$. -/
theorem mul_eps_junctionComposedLaxTerm {γ ε ρStar ρn ρ0 q0 : ℝ} (hε : ε ≠ 0) (hρn : ρn ≠ 0) :
    ε * junctionComposedLaxTerm γ ε ρStar ρn ρ0 q0 =
      ε * (ρStar / ρ0) * q0 + laxWaveJump γ ρStar ρn -
        (ρStar / ρn) * laxWaveJump γ ρn ρ0 := by
  rw [junctionComposedLaxTerm_def, laxCurve2Minus_eq_add_laxWaveJump,
    laxCurve1Plus_eq_sub_laxWaveJump]
  field_simp [hε, hρn]
  ring

/-- Pure-shock specialization of `junctionComposedLaxTerm` when $\rho^0 < \rho^n < \rho^*$. -/
theorem junctionComposedLaxTerm_of_shock {γ ε ρStar ρn ρ0 q0 : ℝ} (h1 : ρ0 < ρn)
    (h2 : ρn < ρStar) :
    junctionComposedLaxTerm γ ε ρStar ρn ρ0 q0 =
      (ρStar / ρn) * ((ρn / ρ0) * q0 - laxShockTerm γ ρn ρ0 / ε) +
        laxShockTerm γ ρStar ρn / ε := by
  rw [junctionComposedLaxTerm_def, laxCurve2Minus_eq_add_laxWaveJump,
    laxCurve1Plus_eq_sub_laxWaveJump, laxWaveJump_of_gt γ h1, laxWaveJump_of_gt γ h2]

/-- Nonlinear half-Riemann junction coupling system at scale $\varepsilon > 0$ for unknown
junction densities $\rho^* : \mathrm{Fin}\,K \to \mathbb{R}$. -/
def IsJunctionLaxSystemSolution (γ ε : ℝ) {K : ℕ} (ρ0 q0 ρn ρStar : Fin K → ℝ) : Prop :=
  (∑ k : Fin K, junctionComposedLaxTerm γ ε (ρStar k) (ρn k) (ρ0 k) (q0 k) = 0) ∧
    ∀ k l : Fin K, isentropicPressure γ (ρStar k) = isentropicPressure γ (ρStar l)

@[simp, grind =]
theorem isJunctionLaxSystemSolution_iff (γ ε : ℝ) {K : ℕ}
    {ρ0 q0 ρn ρStar : Fin K → ℝ} :
    IsJunctionLaxSystemSolution γ ε ρ0 q0 ρn ρStar ↔
      (∑ k : Fin K, junctionComposedLaxTerm γ ε (ρStar k) (ρn k) (ρ0 k) (q0 k) = 0) ∧
        ∀ k l : Fin K, isentropicPressure γ (ρStar k) = isentropicPressure γ (ρStar l) := Iff.rfl

/-- Limiting ($\varepsilon \to 0^+$) nonlinear junction coupling system for
$\rho^* : \mathrm{Fin}\,K \to \mathbb{R}$ across all four rarefaction/shock branch pairings. -/
def IsLimitingJunctionLaxSolution (γ : ℝ) {K : ℕ} (ρ0 ρn ρStar : Fin K → ℝ) : Prop :=
  (∑ k : Fin K, (laxWaveJump γ (ρStar k) (ρn k) -
      (ρStar k / ρn k) * laxWaveJump γ (ρn k) (ρ0 k)) = 0) ∧
    ∀ k l : Fin K, isentropicPressure γ (ρStar k) = isentropicPressure γ (ρStar l)

@[simp, grind =]
theorem isLimitingJunctionLaxSolution_iff (γ : ℝ) {K : ℕ} {ρ0 ρn ρStar : Fin K → ℝ} :
    IsLimitingJunctionLaxSolution γ ρ0 ρn ρStar ↔
      (∑ k : Fin K, (laxWaveJump γ (ρStar k) (ρn k) -
          (ρStar k / ρn k) * laxWaveJump γ (ρn k) (ρ0 k)) = 0) ∧
        ∀ k l : Fin K, isentropicPressure γ (ρStar k) = isentropicPressure γ (ρStar l) := Iff.rfl

/-- Specialization of `IsLimitingJunctionLaxSolution` to the pure-shock regime
$(\rho^0)^{(k)} < (\rho^n)^{(k)} < (\rho^*)^{(k)}$. -/
theorem isLimitingJunctionLaxSolution_iff_shock {γ : ℝ} {K : ℕ} {ρ0 ρn ρStar : Fin K → ℝ}
    (h1 : ∀ k, ρ0 k < ρn k) (h2 : ∀ k, ρn k < ρStar k) :
    IsLimitingJunctionLaxSolution γ ρ0 ρn ρStar ↔
      (∑ k : Fin K, (laxShockTerm γ (ρStar k) (ρn k) -
          (ρStar k / ρn k) * laxShockTerm γ (ρn k) (ρ0 k)) = 0) ∧
        ∀ k l : Fin K, isentropicPressure γ (ρStar k) = isentropicPressure γ (ρStar l) := by
  rw [isLimitingJunctionLaxSolution_iff]
  refine and_congr_left fun _ ↦ ?_
  have hsum : (∑ k : Fin K, (laxWaveJump γ (ρStar k) (ρn k) -
        (ρStar k / ρn k) * laxWaveJump γ (ρn k) (ρ0 k))) =
      ∑ k : Fin K, (laxShockTerm γ (ρStar k) (ρn k) -
        (ρStar k / ρn k) * laxShockTerm γ (ρn k) (ρ0 k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [laxWaveJump_of_gt γ (h2 k), laxWaveJump_of_gt γ (h1 k)]
  rw [hsum]

/-- Equivalence of `IsLimitingJunctionLaxSolution` with `IsJunctionLaxSystemSolution` at zero
initial momentum $q^0 = 0$. -/
theorem isLimitingJunctionLaxSolution_iff_zero_momentum {γ ε : ℝ} (hε : ε ≠ 0) {K : ℕ}
    {ρ0 ρn ρStar : Fin K → ℝ} (hρn : ∀ k, ρn k ≠ 0) :
    IsLimitingJunctionLaxSolution γ ρ0 ρn ρStar ↔
      IsJunctionLaxSystemSolution γ ε ρ0 0 ρn ρStar := by
  rw [isLimitingJunctionLaxSolution_iff, isJunctionLaxSystemSolution_iff]
  simp only [Pi.zero_apply]
  refine and_congr_left fun _ ↦ ?_
  have hmul : ε * ∑ k : Fin K, junctionComposedLaxTerm γ ε (ρStar k) (ρn k) (ρ0 k) 0 =
      ∑ k : Fin K, (laxWaveJump γ (ρStar k) (ρn k) -
        (ρStar k / ρn k) * laxWaveJump γ (ρn k) (ρ0 k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa using mul_eps_junctionComposedLaxTerm (γ := γ) (ρStar := ρStar k) (ρ0 := ρ0 k)
      hε (hρn k) (q0 := 0)
  rw [← hmul, mul_eq_zero, or_iff_right hε]

/-- Scalar junction front-wave sum $G(r) = \sum_{k=1}^K g_3(r; (\rho^n)^{(k)}, 0)$ governing the
common positive junction density $r = (\rho^*)^{(k)}$. -/
def junctionFrontWaveSum (γ : ℝ) {K : ℕ} (ρn : Fin K → ℝ) (r : ℝ) : ℝ :=
  ∑ k : Fin K,
    ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ) (ρn k) 0 r

theorem junctionFrontWaveSum_def (γ : ℝ) {K : ℕ} (ρn : Fin K → ℝ) (r : ℝ) :
    junctionFrontWaveSum γ ρn r =
      ∑ k : Fin K,
        ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ)
          (ρn k) 0 r := rfl

private lemma continuousOn_isentropicPressure_Ioi (γ : ℝ) :
    ContinuousOn (isentropicPressure γ) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_isentropicPressure hx).continuousAt.continuousWithinAt

private lemma continuousOn_isentropicPressureDeriv_Ioi (γ : ℝ) :
    ContinuousOn (isentropicPressureDeriv γ) (Ioi 0) :=
  fun r hr ↦ (continuousAt_const.mul
    (Real.continuousAt_rpow_const r (γ - 1) (Or.inl (Set.mem_Ioi.mp hr).ne'))).continuousWithinAt

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_laxWaveJump_eq_mul_frontWaveSum {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) {K : ℕ}
    {ρ0 ρn : Fin K → ℝ} (hρn : ∀ k, 0 < ρn k) :
    ∑ k : Fin K, (laxWaveJump γ r (ρn k) - (r / ρn k) * laxWaveJump γ (ρn k) (ρ0 k)) =
      r * (junctionFrontWaveSum γ ρn r - ∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k) := by
  rw [junctionFrontWaveSum_def, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [laxWaveJump_eq_mul_frontWaveCurve hγ hr (hρn k)]
  ring

private lemma mul_eps_sum_junctionComposedLaxTerm_eq {γ ε r : ℝ} (hγ : 1 < γ) (hε : ε ≠ 0)
    (hr : 0 < r) {K : ℕ} {ρ0 q0 ρn : Fin K → ℝ} (hρn : ∀ k, 0 < ρn k) :
    ε * ∑ k : Fin K, junctionComposedLaxTerm γ ε r (ρn k) (ρ0 k) (q0 k) =
      r * (junctionFrontWaveSum γ ρn r -
        ((∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k) -
          ε * ∑ k : Fin K, q0 k / ρ0 k)) := by
  have hlin : r * (junctionFrontWaveSum γ ρn r -
        ((∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k) -
          ε * ∑ k : Fin K, q0 k / ρ0 k)) =
      r * junctionFrontWaveSum γ ρn r -
        r * ∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k +
        (r * ε) * ∑ k : Fin K, q0 k / ρ0 k := by ring
  rw [Finset.mul_sum, hlin, junctionFrontWaveSum_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_eps_junctionComposedLaxTerm hε (hρn k).ne',
    laxWaveJump_eq_mul_frontWaveCurve hγ hr (hρn k)]
  ring

/-- Strict monotonicity of `junctionFrontWaveSum` on $(0, \infty)$ for $\gamma > 1$, $K > 0$, and
positive pipe densities $\rho^n > 0$. -/
theorem strictMonoOn_junctionFrontWaveSum {γ : ℝ} (hγ : 1 < γ) {K : ℕ} [NeZero K]
    {ρn : Fin K → ℝ} (hρn : ∀ k, 0 < ρn k) :
    StrictMonoOn (junctionFrontWaveSum γ ρn) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [junctionFrontWaveSum_def, junctionFrontWaveSum_def]
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hmono : ∀ k : Fin K,
      ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ)
        (ρn k) 0 r₁ <
      ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ)
        (ρn k) 0 r₂ := fun k ↦
    ConservationLaw.strictMonoOn_frontWaveCurve
      (strictMonoOn_isentropicPressure hγ0)
      (continuousOn_isentropicPressureDeriv_Ioi γ)
      (fun _ hρ ↦ isentropicPressureDeriv_pos hγ0 hρ)
      (hρn k) hr₁ hr₂ hlt
  exact Finset.sum_lt_sum (fun k _ ↦ (hmono k).le)
    ⟨⟨0, NeZero.pos K⟩, Finset.mem_univ _, hmono ⟨0, NeZero.pos K⟩⟩

/-- Continuity of `junctionFrontWaveSum` on $(0, \infty)$ for $\rho^n > 0$. -/
theorem continuousOn_junctionFrontWaveSum (γ : ℝ) {K : ℕ} {ρn : Fin K → ℝ}
    (hρn : ∀ k, 0 < ρn k) :
    ContinuousOn (junctionFrontWaveSum γ ρn) (Ioi 0) :=
  continuousOn_sum Finset.univ fun k _ ↦
    ConservationLaw.continuousOn_frontWaveCurve
      (continuousOn_isentropicPressure_Ioi γ)
      (continuousOn_isentropicPressureDeriv_Ioi γ)
      (hρn k)

/-- Coercivity $\lim_{r \to +\infty} G(r) = +\infty$ of `junctionFrontWaveSum` for $\gamma > 0$,
$K > 0$, and $\rho^n > 0$. -/
theorem tendsto_junctionFrontWaveSum_atTop {γ : ℝ} (hγ : 0 < γ) {K : ℕ} [NeZero K]
    {ρn : Fin K → ℝ} (hρn : ∀ k, 0 < ρn k) :
    Tendsto (junctionFrontWaveSum γ ρn) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have htop : ∀ k : Fin K, Tendsto
      (ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ) (ρn k) 0)
      atTop atTop := fun k ↦
    ConservationLaw.tendsto_frontWaveCurve_atTop_atTop (tendsto_rpow_atTop hγ) (hρn k)
  let k₀ : Fin K := ⟨0, NeZero.pos K⟩
  have h0 : ∀ᶠ r in atTop, M ≤
      ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ)
        (ρn k₀) 0 r := (tendsto_atTop.mp (htop k₀)) M
  have hall : ∀ᶠ r in atTop, ∀ k ∈ Finset.univ.erase k₀, 0 ≤
      ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ)
        (ρn k) 0 r :=
    (Filter.eventually_all_finset (Finset.univ.erase k₀)).mpr fun k _ ↦
      (tendsto_atTop.mp (htop k)) 0
  filter_upwards [h0, hall] with r hr0 hrall
  rw [junctionFrontWaveSum_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  linarith [Finset.sum_nonneg hrall]

/-- Vacuum-limit ($r \to 0^+$) evaluation of `junctionFrontWaveSum` for $\gamma > 1$ and
$\rho^n > 0$:
$\lim_{r \to 0^+} G(r) = -\frac{2}{\gamma - 1} \sum_{k=1}^K \sqrt{p'((\rho^n)^{(k)})}$. -/
theorem tendsto_junctionFrontWaveSum_zero {γ : ℝ} (hγ : 1 < γ) {K : ℕ}
    {ρn : Fin K → ℝ} (hρn : ∀ k, 0 < ρn k) :
    Tendsto (junctionFrontWaveSum γ ρn) (nhdsWithin 0 (Ioi 0))
      (nhds (-(2 / (γ - 1)) * ∑ k : Fin K, Real.sqrt (isentropicPressureDeriv γ (ρn k)))) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hexp_pos : 0 < (γ - 1) / 2 := by linarith
  have hrpow0 : Tendsto (fun r : ℝ ↦ r ^ ((γ - 1) / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ r ^ ((γ - 1) / 2)) 0 :=
      Real.continuousAt_rpow_const 0 ((γ - 1) / 2) (Or.inr hexp_pos.le)
    have ht := hc.tendsto
    rw [Real.zero_rpow hexp_pos.ne'] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  have hsqrt0 : Tendsto (fun r : ℝ ↦ Real.sqrt (isentropicPressureDeriv γ r))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hmul0 : Tendsto (fun r : ℝ ↦ Real.sqrt γ * r ^ ((γ - 1) / 2))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := Real.sqrt γ)).mul hrpow0
    refine hmul0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (sqrt_isentropicPressureDeriv_eq_rpow hγ0.le hr).symm
  have hterm : ∀ k : Fin K,
      Tendsto (ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ)
        (ρn k) 0) (nhdsWithin 0 (Ioi 0))
        (nhds (-(2 / (γ - 1)) * Real.sqrt (isentropicPressureDeriv γ (ρn k)))) := fun k ↦ by
    have ht : Tendsto (fun r : ℝ ↦ 0 - (2 / (γ - 1)) *
        (Real.sqrt (isentropicPressureDeriv γ (ρn k)) -
          Real.sqrt (isentropicPressureDeriv γ r))) (nhdsWithin 0 (Ioi 0))
        (nhds (0 - (2 / (γ - 1)) *
          (Real.sqrt (isentropicPressureDeriv γ (ρn k)) - 0))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hsqrt0))
    refine (ht.congr' ?_).trans (by ring_nf; exact tendsto_id)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (hρn k))] with r hr hlt
    rw [ConservationLaw.frontWaveCurve_of_le _ _ hlt.le,
      rarefactionIntegral_isentropicPressureDeriv hγ hr (hρn k)]
  rw [Finset.mul_sum]
  exact tendsto_sum Finset.univ fun k _ ↦ hterm k

private lemma existsUnique_pos_junctionFrontWaveSum_eq_iff {γ : ℝ} (hγ : 1 < γ) {K : ℕ}
    [NeZero K] {ρn : Fin K → ℝ} (hρn : ∀ k, 0 < ρn k) (B : ℝ) :
    (∃! r : ℝ, 0 < r ∧ junctionFrontWaveSum γ ρn r = B) ↔
      -(2 / (γ - 1)) * ∑ k : Fin K, Real.sqrt (isentropicPressureDeriv γ (ρn k)) < B := by
  have hmono := strictMonoOn_junctionFrontWaveSum hγ hρn
  have hcont := continuousOn_junctionFrontWaveSum γ hρn
  have htop := tendsto_junctionFrontWaveSum_atTop (zero_lt_one.trans hγ) hρn
  have hbot := tendsto_junctionFrontWaveSum_zero hγ hρn
  constructor
  · rintro ⟨r, ⟨hr_pos, hr_eq⟩, _⟩
    have ha_pos : 0 < r / 2 := half_pos hr_pos
    have hlt : junctionFrontWaveSum γ ρn (r / 2) < B :=
      hr_eq ▸ hmono ha_pos hr_pos (half_lt_self hr_pos)
    have hle : -(2 / (γ - 1)) * ∑ k : Fin K, Real.sqrt (isentropicPressureDeriv γ (ρn k)) ≤
        junctionFrontWaveSum γ ρn (r / 2) := by
      refine le_of_tendsto hbot ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds ha_pos)] with s hs_pos hs_lt
      exact (hmono hs_pos ha_pos hs_lt).le
    exact hle.trans_lt hlt
  · intro hB
    have hev_lo : ∀ᶠ r in nhdsWithin 0 (Ioi 0), junctionFrontWaveSum γ ρn r < B :=
      hbot.eventually (gt_mem_nhds hB)
    obtain ⟨a, ha_lt, ha_pos⟩ := (hev_lo.and self_mem_nhdsWithin).exists
    obtain ⟨b, hb_gt, hab⟩ :=
      ((htop.eventually_gt_atTop B).and (eventually_gt_atTop a)).exists
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hab.le
      (hcont.mono fun _ hx ↦ ha_pos.trans_le hx.1) ⟨ha_lt.le, hb_gt.le⟩
    have hr_pos : 0 < r := ha_pos.trans_le hr_mem.1
    exact ⟨r, ⟨hr_pos, hr_eq⟩, fun r' hr' ↦
      hmono.injOn hr'.1 hr_pos (hr'.2.trans hr_eq.symm)⟩

private lemma pos_const_iff_pressure_eq {γ : ℝ} (hγ : 0 < γ) {K : ℕ} [NeZero K]
    {ρStar : Fin K → ℝ} (hpos : ∀ k, 0 < ρStar k) :
    (∀ k l : Fin K, isentropicPressure γ (ρStar k) = isentropicPressure γ (ρStar l)) ↔
      ∃ r : ℝ, 0 < r ∧ ρStar = fun _ ↦ r := by
  let k₀ : Fin K := ⟨0, NeZero.pos K⟩
  constructor
  · intro heq
    refine ⟨ρStar k₀, hpos k₀, funext fun k ↦ ?_⟩
    exact (isentropicPressure_eq_iff hγ (hpos k) (hpos k₀)).mp (heq k k₀)
  · rintro ⟨r, _, rfl⟩ _ _; rfl

/-- **Sharp well-posedness characterization of the limiting junction system**: for $\gamma > 1$,
$K > 0$, and positive pipe densities $\rho^n > 0$, `IsLimitingJunctionLaxSolution γ ρ0 ρn`
admits a unique positive solution $\rho^* > 0$ if and only if the right-hand wave sum strictly
exceeds the isentropic vacuum cavitation threshold. -/
theorem existsUnique_pos_isLimitingJunctionLaxSolution_iff {γ : ℝ} (hγ : 1 < γ) {K : ℕ}
    [NeZero K] {ρ0 ρn : Fin K → ℝ} (hρn : ∀ k, 0 < ρn k) :
    (∃! ρStar : Fin K → ℝ, (∀ k, 0 < ρStar k) ∧
        IsLimitingJunctionLaxSolution γ ρ0 ρn ρStar) ↔
      -(2 / (γ - 1)) * ∑ k : Fin K, Real.sqrt (isentropicPressureDeriv γ (ρn k)) <
        ∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k := by
  set B := ∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k
  rw [← existsUnique_pos_junctionFrontWaveSum_eq_iff hγ hρn B]
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hchar : ∀ ρStar : Fin K → ℝ,
      ((∀ k, 0 < ρStar k) ∧ IsLimitingJunctionLaxSolution γ ρ0 ρn ρStar) ↔
        ∃ r : ℝ, 0 < r ∧ junctionFrontWaveSum γ ρn r = B ∧ ρStar = fun _ ↦ r := by
    intro ρStar
    constructor
    · rintro ⟨hpos, hsum, hpress⟩
      obtain ⟨r, hr_pos, rfl⟩ := (pos_const_iff_pressure_eq hγ0 hpos).mp hpress
      rw [sum_laxWaveJump_eq_mul_frontWaveSum hγ hr_pos hρn, mul_eq_zero,
        or_iff_right hr_pos.ne', sub_eq_zero] at hsum
      exact ⟨r, hr_pos, hsum, rfl⟩
    · rintro ⟨r, hr_pos, hG, rfl⟩
      refine ⟨fun _ ↦ hr_pos, ?_, fun _ _ ↦ rfl⟩
      rw [sum_laxWaveJump_eq_mul_frontWaveSum hγ hr_pos hρn, hG, sub_self, mul_zero]
  constructor
  · rintro ⟨ρStar, hρStar, huniq⟩
    obtain ⟨r, hr_pos, hG, rfl⟩ := (hchar ρStar).mp hρStar
    refine ⟨r, ⟨hr_pos, hG⟩, fun r' ⟨hr'_pos, hG'⟩ ↦ ?_⟩
    exact congrFun (huniq (fun _ ↦ r') ((hchar _).mpr ⟨r', hr'_pos, hG', rfl⟩)) ⟨0, NeZero.pos K⟩
  · rintro ⟨r, ⟨hr_pos, hG⟩, huniq⟩
    refine ⟨fun _ ↦ r, (hchar _).mpr ⟨r, hr_pos, hG, rfl⟩, fun ρStar hρStar ↦ ?_⟩
    obtain ⟨r', hr'_pos, hG', rfl⟩ := (hchar ρStar).mp hρStar
    rw [huniq r' ⟨hr'_pos, hG'⟩]

/-- **Unconditional unique positive solvability of the limiting junction system under
$(\rho^0)^{(k)} \le (\rho^n)^{(k)}$**: covers both strict shock states
$(\rho^0)^{(k)} < (\rho^n)^{(k)}$ and equilibrium states $\rho^0 = \rho^n$. -/
theorem existsUnique_pos_isLimitingJunctionLaxSolution_of_le {γ : ℝ} (hγ : 1 < γ) {K : ℕ}
    [NeZero K] {ρ0 ρn : Fin K → ℝ} (hρ0 : ∀ k, 0 < ρ0 k) (hle : ∀ k, ρ0 k ≤ ρn k) :
    ∃! ρStar : Fin K → ℝ, (∀ k, 0 < ρStar k) ∧ IsLimitingJunctionLaxSolution γ ρ0 ρn ρStar := by
  have hρn : ∀ k, 0 < ρn k := fun k ↦ (hρ0 k).trans_le (hle k)
  rw [existsUnique_pos_isLimitingJunctionLaxSolution_iff hγ hρn]
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hlhs_neg : -(2 / (γ - 1)) * ∑ k : Fin K, Real.sqrt (isentropicPressureDeriv γ (ρn k)) <
      0 := by
    have hsum_pos : 0 < ∑ k : Fin K, Real.sqrt (isentropicPressureDeriv γ (ρn k)) :=
      Finset.sum_pos (fun k _ ↦ Real.sqrt_pos.mpr (isentropicPressureDeriv_pos hγ0 (hρn k)))
        Finset.univ_nonempty
    have h2_pos : 0 < 2 / (γ - 1) := div_pos two_pos (sub_pos.mpr hγ)
    linarith [mul_pos h2_pos hsum_pos]
  have hrhs_nonneg : 0 ≤ ∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k := by
    refine Finset.sum_nonneg fun k _ ↦ div_nonneg ?_ (hρn k).le
    rcases eq_or_lt_of_le (hle k) with heq | hlt
    · rw [heq, laxWaveJump_self]
    · rw [laxWaveJump_of_gt γ hlt, laxShockTerm_def]
      exact Real.sqrt_nonneg _
  exact hlhs_neg.trans_le hrhs_nonneg

/-- **Sharp finite-$\varepsilon$ unique positive solvability**: for $\gamma > 1$,
$\varepsilon > 0$, $K > 0$, and positive $\rho^n > 0$,
`IsJunctionLaxSystemSolution γ ε ρ0 q0 ρn` admits a unique positive solution $\rho^* > 0$ iff
$\sum_k ((\mathrm{laxWaveJump}_\gamma(\rho^n_k, \rho^0_k)/\rho^n_k) - \varepsilon q^0_k/\rho^0_k)$
exceeds the vacuum cavitation threshold. -/
theorem existsUnique_pos_isJunctionLaxSystemSolution_iff {γ ε : ℝ} (hγ : 1 < γ) (hε : 0 < ε)
    {K : ℕ} [NeZero K] {ρ0 q0 ρn : Fin K → ℝ} (hρn : ∀ k, 0 < ρn k) :
    (∃! ρStar : Fin K → ℝ, (∀ k, 0 < ρStar k) ∧
        IsJunctionLaxSystemSolution γ ε ρ0 q0 ρn ρStar) ↔
      -(2 / (γ - 1)) * ∑ k : Fin K, Real.sqrt (isentropicPressureDeriv γ (ρn k)) <
        (∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k) -
          ε * ∑ k : Fin K, q0 k / ρ0 k := by
  set Bε := (∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k) - ε * ∑ k : Fin K, q0 k / ρ0 k
  rw [← existsUnique_pos_junctionFrontWaveSum_eq_iff hγ hρn Bε]
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hchar : ∀ ρStar : Fin K → ℝ,
      ((∀ k, 0 < ρStar k) ∧ IsJunctionLaxSystemSolution γ ε ρ0 q0 ρn ρStar) ↔
        ∃ r : ℝ, 0 < r ∧ junctionFrontWaveSum γ ρn r = Bε ∧ ρStar = fun _ ↦ r := by
    intro ρStar
    constructor
    · rintro ⟨hpos, hsum, hpress⟩
      obtain ⟨r, hr_pos, rfl⟩ := (pos_const_iff_pressure_eq hγ0 hpos).mp hpress
      have hzero : ε * ∑ k : Fin K, junctionComposedLaxTerm γ ε r (ρn k) (ρ0 k) (q0 k) = 0 := by
        rw [hsum, mul_zero]
      rw [mul_eps_sum_junctionComposedLaxTerm_eq hγ hε.ne' hr_pos hρn, mul_eq_zero,
        or_iff_right hr_pos.ne', sub_eq_zero] at hzero
      exact ⟨r, hr_pos, hzero, rfl⟩
    · rintro ⟨r, hr_pos, hG, rfl⟩
      refine ⟨fun _ ↦ hr_pos, ?_, fun _ _ ↦ rfl⟩
      have hmul := mul_eps_sum_junctionComposedLaxTerm_eq (ρ0 := ρ0) (q0 := q0)
        hγ hε.ne' hr_pos hρn
      rw [hG, sub_self, mul_zero, mul_eq_zero, or_iff_right hε.ne'] at hmul
      exact hmul
  constructor
  · rintro ⟨ρStar, hρStar, huniq⟩
    obtain ⟨r, hr_pos, hG, rfl⟩ := (hchar ρStar).mp hρStar
    refine ⟨r, ⟨hr_pos, hG⟩, fun r' ⟨hr'_pos, hG'⟩ ↦ ?_⟩
    exact congrFun (huniq (fun _ ↦ r') ((hchar _).mpr ⟨r', hr'_pos, hG', rfl⟩)) ⟨0, NeZero.pos K⟩
  · rintro ⟨r, ⟨hr_pos, hG⟩, huniq⟩
    refine ⟨fun _ ↦ r, (hchar _).mpr ⟨r, hr_pos, hG, rfl⟩, fun ρStar hρStar ↦ ?_⟩
    obtain ⟨r', hr'_pos, hG', rfl⟩ := (hchar ρStar).mp hρStar
    rw [huniq r' ⟨hr'_pos, hG'⟩]

/-- **Unconditional $\varepsilon \to 0^+$ convergence of the junction Lax system**: any family
$\varepsilon \mapsto \rho^*_\varepsilon$ of positive solutions to `IsJunctionLaxSystemSolution`
for $\varepsilon > 0$ converges as $\varepsilon \to 0^+$ to the unique positive solution
$\rho^*_{\mathrm{lim}}$ of `IsLimitingJunctionLaxSolution`. -/
theorem tendsto_junctionLaxSystem_to_limiting {γ : ℝ} (hγ : 1 < γ) {K : ℕ} [NeZero K]
    {ρ0 q0 ρn ρLim : Fin K → ℝ} (hρn : ∀ k, 0 < ρn k)
    (hLim_pos : ∀ k, 0 < ρLim k) (hLim : IsLimitingJunctionLaxSolution γ ρ0 ρn ρLim)
    {ρStar : ℝ → Fin K → ℝ}
    (hSol : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      (∀ k, 0 < ρStar ε k) ∧ IsJunctionLaxSystemSolution γ ε ρ0 q0 ρn (ρStar ε)) :
    Tendsto ρStar (nhdsWithin 0 (Ioi 0)) (nhds ρLim) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  let k₀ : Fin K := ⟨0, NeZero.pos K⟩
  obtain ⟨rLim, hrLim_pos, rfl⟩ := (pos_const_iff_pressure_eq hγ0 hLim_pos).mp hLim.2
  set B := ∑ k : Fin K, laxWaveJump γ (ρn k) (ρ0 k) / ρn k
  have hGLim : junctionFrontWaveSum γ ρn rLim = B := by
    have hsum := hLim.1
    rw [sum_laxWaveJump_eq_mul_frontWaveSum hγ hrLim_pos hρn, mul_eq_zero,
      or_iff_right hrLim_pos.ne', sub_eq_zero] at hsum
    exact hsum
  have hy_lim : Tendsto (fun ε : ℝ ↦ B - ε * ∑ k : Fin K, q0 k / ρ0 k)
      (nhdsWithin 0 (Ioi 0)) (nhds B) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.sub (h0.mul tendsto_const_nhds)
  have hev_eq : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      0 < ρStar ε k₀ ∧ (∀ k, ρStar ε k = ρStar ε k₀) ∧
        junctionFrontWaveSum γ ρn (ρStar ε k₀) = B - ε * ∑ k : Fin K, q0 k / ρ0 k := by
    filter_upwards [self_mem_nhdsWithin, hSol] with ε hε hS
    obtain ⟨r, hr_pos, hr_fn⟩ := (pos_const_iff_pressure_eq hγ0 hS.1).mp hS.2.2
    have hr_k0 : ρStar ε k₀ = r := congrFun hr_fn k₀
    refine ⟨hr_k0 ▸ hr_pos, fun k ↦ (congrFun hr_fn k).trans hr_k0.symm, ?_⟩
    rw [hr_k0]
    have hsum := hS.2.1
    rw [hr_fn] at hsum
    have hzero : ε * ∑ k : Fin K, junctionComposedLaxTerm γ ε r (ρn k) (ρ0 k) (q0 k) = 0 := by
      rw [hsum, mul_zero]
    rw [mul_eps_sum_junctionComposedLaxTerm_eq hγ (Set.mem_Ioi.mp hε).ne' hr_pos hρn,
      mul_eq_zero, or_iff_right hr_pos.ne', sub_eq_zero] at hzero
    exact hzero
  have hmono := strictMonoOn_junctionFrontWaveSum hγ hρn
  have hr_tendsto : Tendsto (fun ε ↦ ρStar ε k₀) (nhdsWithin 0 (Ioi 0)) (nhds rLim) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      let a' := max a (rLim / 2)
      have ha'_pos : 0 < a' := (half_pos hrLim_pos).trans_le (le_max_right _ _)
      have ha'_lt : a' < rLim := max_lt ha (half_lt_self hrLim_pos)
      have hGa' : junctionFrontWaveSum γ ρn a' < B := hGLim ▸ hmono ha'_pos hrLim_pos ha'_lt
      filter_upwards [hev_eq, hy_lim.eventually (lt_mem_nhds hGa')] with ε hε hy
      have hlt_r : a' < ρStar ε k₀ := by
        by_contra hle
        push Not at hle
        have := hmono.monotoneOn hε.1 ha'_pos hle
        linarith [hε.2.2]
      exact (le_max_left a (rLim / 2)).trans_lt hlt_r
    · intro b hb
      have hb_pos : 0 < b := hrLim_pos.trans hb
      have hGb : B < junctionFrontWaveSum γ ρn b := hGLim ▸ hmono hrLim_pos hb_pos hb
      filter_upwards [hev_eq, hy_lim.eventually (gt_mem_nhds hGb)] with ε hε hy
      by_contra hge
      push Not at hge
      have := hmono.monotoneOn hb_pos hε.1 hge
      linarith [hε.2.2]
  rw [tendsto_pi_nhds]
  intro k
  refine hr_tendsto.congr' ?_
  filter_upwards [hev_eq] with ε hε
  exact (hε.2.1 k).symm

/-- On any genuine junction with both ingoing and outgoing pipes ($0 < m < K$), the bipartite
predicate `IsEqualJunctionPressure γ m ρ` is equivalent to pairwise equality of all $K$ pressures.
-/
theorem isEqualJunctionPressure_iff_forall_eq (γ : ℝ) {m K : ℕ} (hm0 : 0 < m) (hmK : m < K)
    (ρ : Fin K → ℝ) :
    IsEqualJunctionPressure γ m ρ ↔
      ∀ k l : Fin K, isentropicPressure γ (ρ k) = isentropicPressure γ (ρ l) := by
  let kIn : Fin K := ⟨0, hm0.trans hmK⟩
  let lOut : Fin K := ⟨m, hmK⟩
  constructor
  · intro heq k l
    have hk : isentropicPressure γ (ρ k) = isentropicPressure γ (ρ lOut) := by
      by_cases h : k.val < m
      · exact heq k lOut h le_rfl
      · exact (heq kIn k hm0 (not_lt.mp h)).symm.trans (heq kIn lOut hm0 le_rfl)
    have hl : isentropicPressure γ (ρ l) = isentropicPressure γ (ρ lOut) := by
      by_cases h : l.val < m
      · exact heq l lOut h le_rfl
      · exact (heq kIn l hm0 (not_lt.mp h)).symm.trans (heq kIn lOut hm0 le_rfl)
    exact hk.trans hl.symm
  · intro hall k l _ _
    exact hall k l

private lemma tendsto_laxWaveJump_left {γ ρHat ρLim : ℝ} (hγ : 1 < γ) (hρHat : 0 < ρHat)
    (hρLim : 0 < ρLim) :
    ContinuousAt (fun ρ ↦ laxWaveJump γ ρ ρHat) ρLim := by
  have hc : ContinuousOn (fun ρ ↦ ρ *
      ConservationLaw.frontWaveCurve (isentropicPressure γ) (isentropicPressureDeriv γ) ρHat 0 ρ)
      (Ioi 0) :=
    continuousOn_id.mul (ConservationLaw.continuousOn_frontWaveCurve
      (continuousOn_isentropicPressure_Ioi γ) (continuousOn_isentropicPressureDeriv_Ioi γ) hρHat)
  refine (hc.continuousAt (Ioi_mem_nhds hρLim)).congr ?_
  filter_upwards [Ioi_mem_nhds hρLim] with ρ hρ
  exact (laxWaveJump_eq_mul_frontWaveCurve hγ hρ hρHat).symm

private lemma isLimitingJunctionLaxSolution_of_tendsto_of_equalPressure {γ : ℝ} (hγ : 1 < γ)
    {m K : ℕ} (hm0 : 0 < m) (hmK : m < K) {ρ0 q0 ρn ρLim : Fin K → ℝ}
    (hρn : ∀ k, 0 < ρn k) (hLim_pos : ∀ k, 0 < ρLim k)
    {ρStar : ℝ → Fin K → ℝ}
    (hρ_lim : Tendsto ρStar (nhdsWithin 0 (Ioi 0)) (nhds ρLim))
    (hlax : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ∑ k : Fin K, junctionComposedLaxTerm γ ε (ρStar ε k) (ρn k) (ρ0 k) (q0 k) = 0)
    (hpress : IsEqualJunctionPressure γ m ρLim) :
    IsLimitingJunctionLaxSolution γ ρ0 ρn ρLim := by
  refine ⟨?_, (isEqualJunctionPressure_iff_forall_eq γ hm0 hmK ρLim).mp hpress⟩
  have hpi := tendsto_pi_nhds.mp hρ_lim
  have h0 : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htend : Tendsto (fun ε : ℝ ↦ ∑ k : Fin K,
      (ε * (ρStar ε k / ρ0 k) * q0 k + laxWaveJump γ (ρStar ε k) (ρn k) -
        (ρStar ε k / ρn k) * laxWaveJump γ (ρn k) (ρ0 k)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∑ k : Fin K, (laxWaveJump γ (ρLim k) (ρn k) -
        (ρLim k / ρn k) * laxWaveJump γ (ρn k) (ρ0 k)))) := by
    refine tendsto_sum Finset.univ fun k _ ↦ ?_
    have ht1 : Tendsto (fun ε ↦ ε * (ρStar ε k / ρ0 k) * q0 k)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using ((h0.mul ((hpi k).div_const (ρ0 k))).mul tendsto_const_nhds)
    have ht2 : Tendsto (fun ε ↦ laxWaveJump γ (ρStar ε k) (ρn k))
        (nhdsWithin 0 (Ioi 0)) (nhds (laxWaveJump γ (ρLim k) (ρn k))) :=
      (tendsto_laxWaveJump_left hγ (hρn k) (hLim_pos k)).tendsto.comp (hpi k)
    have ht3 : Tendsto (fun ε ↦ (ρStar ε k / ρn k) * laxWaveJump γ (ρn k) (ρ0 k))
        (nhdsWithin 0 (Ioi 0)) (nhds ((ρLim k / ρn k) * laxWaveJump γ (ρn k) (ρ0 k))) :=
      ((hpi k).div_const (ρn k)).mul tendsto_const_nhds
    simpa using (ht1.add ht2).sub ht3
  have hev0 : (fun ε : ℝ ↦ ∑ k : Fin K,
      (ε * (ρStar ε k / ρ0 k) * q0 k + laxWaveJump γ (ρStar ε k) (ρn k) -
        (ρStar ε k / ρn k) * laxWaveJump γ (ρn k) (ρ0 k))) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin, hlax] with ε hε hsum
    have hmul : ε * ∑ k : Fin K, junctionComposedLaxTerm γ ε (ρStar ε k) (ρn k) (ρ0 k) (q0 k) =
        0 := by rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans hmul
    exact mul_eps_junctionComposedLaxTerm (Set.mem_Ioi.mp hε).ne' (hρn k).ne'
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev0.symm)

private lemma isEqualJunctionPressure_of_tendsto_momentum_bdd {γ : ℝ} {m K : ℕ}
    {ρStar uStar : ℝ → Fin K → ℝ} {ρLim : Fin K → ℝ} {M : ℝ}
    (hLim_pos : ∀ k : Fin K, 0 < ρLim k)
    (hρ_lim : Tendsto ρStar (nhdsWithin 0 (Ioi 0)) (nhds ρLim))
    (hu_bdd : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ∀ i : Fin K, |uStar ε i| ≤ M)
    (hmom : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      IsEqualJunctionMomentum γ ε m (ρStar ε) (uStar ε)) :
    IsEqualJunctionPressure γ m ρLim := by
  intro k l hk hl
  have hpi := tendsto_pi_nhds.mp hρ_lim
  have hdiff_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      isentropicPressure γ (ρStar ε k) - isentropicPressure γ (ρStar ε l) =
        ε ^ 2 * (ρStar ε l * uStar ε l ^ 2 - ρStar ε k * uStar ε k ^ 2) := by
    filter_upwards [hmom, self_mem_nhdsWithin] with ε hε hε_pos
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε_pos).ne'
    have hmul := congrArg (fun z ↦ ε ^ 2 * z) (hε k l hk hl)
    have hlhs : ε ^ 2 * (ρStar ε k * uStar ε k ^ 2 +
        isentropicPressure γ (ρStar ε k) / ε ^ 2) =
        ε ^ 2 * (ρStar ε k * uStar ε k ^ 2) + isentropicPressure γ (ρStar ε k) := by
      field_simp [hε_ne]
    have hrhs : ε ^ 2 * (ρStar ε l * uStar ε l ^ 2 +
        isentropicPressure γ (ρStar ε l) / ε ^ 2) =
        ε ^ 2 * (ρStar ε l * uStar ε l ^ 2) + isentropicPressure γ (ρStar ε l) := by
      field_simp [hε_ne]
    rw [hlhs, hrhs] at hmul; linarith
  have hcont : ∀ j : Fin K, ContinuousAt (isentropicPressure γ) (ρLim j) := fun j ↦
    (hasDerivAt_isentropicPressure (hLim_pos j)).continuousAt
  have hl_lhs : Tendsto
      (fun ε ↦ isentropicPressure γ (ρStar ε k) - isentropicPressure γ (ρStar ε l))
      (nhdsWithin 0 (Ioi 0))
      (nhds (isentropicPressure γ (ρLim k) - isentropicPressure γ (ρLim l))) :=
    ((hcont k).tendsto.comp (hpi k)).sub ((hcont l).tendsto.comp (hpi l))
  let B := (ρLim l + 1 + (ρLim k + 1)) * max M 0 ^ 2
  have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * B) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (0 ^ 2)) :=
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0.mul_const B
  have hneg : Tendsto (fun ε : ℝ ↦ -(ε ^ 2 * B)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hε2.neg
  have hρl_ev : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), 0 < ρStar ε l ∧ ρStar ε l < ρLim l + 1 :=
    ((hpi l).eventually (lt_mem_nhds (hLim_pos l))).and
      ((hpi l).eventually (gt_mem_nhds (lt_add_one (ρLim l))))
  have hρk_ev : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), 0 < ρStar ε k ∧ ρStar ε k < ρLim k + 1 :=
    ((hpi k).eventually (lt_mem_nhds (hLim_pos k))).and
      ((hpi k).eventually (gt_mem_nhds (lt_add_one (ρLim k))))
  have hl_rhs : Tendsto
      (fun ε : ℝ ↦ ε ^ 2 * (ρStar ε l * uStar ε l ^ 2 - ρStar ε k * uStar ε k ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hε2 ?_ ?_
    · filter_upwards [hu_bdd, hρl_ev, hρk_ev] with ε hu hρl hρk
      have huk : uStar ε k ^ 2 ≤ max M 0 ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (le_max_right M 0)]; exact (hu k).trans (le_max_left M 0))
      have hterm1 : 0 ≤ ρStar ε l * uStar ε l ^ 2 := mul_nonneg hρl.1.le (sq_nonneg _)
      have hterm2 : ρStar ε k * uStar ε k ^ 2 ≤ (ρLim l + 1 + (ρLim k + 1)) * max M 0 ^ 2 := by
        calc ρStar ε k * uStar ε k ^ 2
            ≤ (ρLim k + 1) * max M 0 ^ 2 :=
              mul_le_mul hρk.2.le huk (sq_nonneg _) (by linarith [hLim_pos k])
          _ ≤ (ρLim l + 1 + (ρLim k + 1)) * max M 0 ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith [hLim_pos l]) (sq_nonneg _)
      have hsub : -B ≤ ρStar ε l * uStar ε l ^ 2 - ρStar ε k * uStar ε k ^ 2 := by
        dsimp [B]; linarith
      have := mul_le_mul_of_nonneg_left hsub (sq_nonneg ε)
      linarith
    · filter_upwards [hu_bdd, hρl_ev, hρk_ev] with ε hu hρl hρk
      have hul : uStar ε l ^ 2 ≤ max M 0 ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (le_max_right M 0)]; exact (hu l).trans (le_max_left M 0))
      have hterm2 : 0 ≤ ρStar ε k * uStar ε k ^ 2 := mul_nonneg hρk.1.le (sq_nonneg _)
      have hterm1 : ρStar ε l * uStar ε l ^ 2 ≤ (ρLim l + 1 + (ρLim k + 1)) * max M 0 ^ 2 := by
        calc ρStar ε l * uStar ε l ^ 2
            ≤ (ρLim l + 1) * max M 0 ^ 2 :=
              mul_le_mul hρl.2.le hul (sq_nonneg _) (by linarith [hLim_pos l])
          _ ≤ (ρLim l + 1 + (ρLim k + 1)) * max M 0 ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith [hLim_pos k]) (sq_nonneg _)
      have hsub : ρStar ε l * uStar ε l ^ 2 - ρStar ε k * uStar ε k ^ 2 ≤ B := by
        dsimp [B]; linarith
      exact mul_le_mul_of_nonneg_left hsub (sq_nonneg ε)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hl_lhs.congr' hdiff_eq) hl_rhs)

private lemma isEqualJunctionPressure_of_tendsto_pressureLoss_bdd {γ : ℝ} {m K : ℕ}
    {ρStar : ℝ → Fin K → ℝ} {hLoss : ℝ → Fin K → Fin K → ℝ} {ρLim : Fin K → ℝ} {M : ℝ}
    (hLim_pos : ∀ k : Fin K, 0 < ρLim k)
    (hρ_lim : Tendsto ρStar (nhdsWithin 0 (Ioi 0)) (nhds ρLim))
    (hLoss_bdd : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ∀ k l : Fin K, |hLoss ε k l| ≤ M)
    (hloss : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      IsPressureLossJunction γ ε m (hLoss ε) (ρStar ε)) :
    IsEqualJunctionPressure γ m ρLim := by
  intro k l hk hl
  have hpi := tendsto_pi_nhds.mp hρ_lim
  have hdiff_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      isentropicPressure γ (ρStar ε k) - isentropicPressure γ (ρStar ε l) =
        -(ε ^ 2 * hLoss ε k l) := by
    filter_upwards [hloss, self_mem_nhdsWithin] with ε hε hε_pos
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε_pos).ne'
    have hmul := congrArg (fun z ↦ ε ^ 2 * z) (hε k l hk hl)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hε_ne), mul_sub,
      mul_div_cancel₀ _ (pow_ne_zero 2 hε_ne)] at hmul
    linarith
  have hcont : ∀ j : Fin K, ContinuousAt (isentropicPressure γ) (ρLim j) := fun j ↦
    (hasDerivAt_isentropicPressure (hLim_pos j)).continuousAt
  have hl_lhs : Tendsto
      (fun ε ↦ isentropicPressure γ (ρStar ε k) - isentropicPressure γ (ρStar ε l))
      (nhdsWithin 0 (Ioi 0))
      (nhds (isentropicPressure γ (ρLim k) - isentropicPressure γ (ρLim l))) :=
    ((hcont k).tendsto.comp (hpi k)).sub ((hcont l).tendsto.comp (hpi l))
  have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * max M 0) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (0 ^ 2)) :=
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0.mul_const (max M 0)
  have hneg : Tendsto (fun ε : ℝ ↦ -(ε ^ 2 * max M 0)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hε2.neg
  have hl_rhs : Tendsto (fun ε : ℝ ↦ -(ε ^ 2 * hLoss ε k l)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hε2 ?_ ?_
    · filter_upwards [hLoss_bdd] with ε hb
      have hle : hLoss ε k l ≤ max M 0 := (le_abs_self _).trans ((hb k l).trans (le_max_left M 0))
      have := mul_le_mul_of_nonneg_left hle (sq_nonneg ε)
      linarith
    · filter_upwards [hLoss_bdd] with ε hb
      have hge : -max M 0 ≤ hLoss ε k l := by
        have := (abs_le.mp ((hb k l).trans (le_max_left M 0))).1
        linarith
      have := mul_le_mul_of_nonneg_left hge (sq_nonneg ε)
      linarith
  exact sub_eq_zero.mp (tendsto_nhds_unique (hl_lhs.congr' hdiff_eq) hl_rhs)

/-- **Equal-momentum junction limit**: if junction states $\rho^*_\varepsilon$ satisfy the
half-Riemann mass equation and `IsEqualJunctionMomentum` with bounded junction velocities as
$\varepsilon \to 0^+$, then any positive limit $\rho^*_{\mathrm{lim}}$ satisfies
`IsLimitingJunctionLaxSolution`. -/
theorem isLimitingJunctionLaxSolution_of_tendsto_equalMomentum {γ : ℝ} (hγ : 1 < γ)
    {m K : ℕ} (hm0 : 0 < m) (hmK : m < K) {ρ0 q0 ρn ρLim : Fin K → ℝ}
    (hρn : ∀ k, 0 < ρn k) (hLim_pos : ∀ k, 0 < ρLim k)
    {ρStar uStar : ℝ → Fin K → ℝ} {M : ℝ}
    (hρ_lim : Tendsto ρStar (nhdsWithin 0 (Ioi 0)) (nhds ρLim))
    (hu_bdd : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ∀ i : Fin K, |uStar ε i| ≤ M)
    (hlax : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ∑ k : Fin K, junctionComposedLaxTerm γ ε (ρStar ε k) (ρn k) (ρ0 k) (q0 k) = 0)
    (hmom : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      IsEqualJunctionMomentum γ ε m (ρStar ε) (uStar ε)) :
    IsLimitingJunctionLaxSolution γ ρ0 ρn ρLim :=
  isLimitingJunctionLaxSolution_of_tendsto_of_equalPressure hγ hm0 hmK hρn hLim_pos hρ_lim hlax
    (isEqualJunctionPressure_of_tendsto_momentum_bdd hLim_pos hρ_lim hu_bdd hmom)

/-- **Pressure-loss junction limit**: if junction states $\rho^*_\varepsilon$ satisfy the
half-Riemann mass equation and `IsPressureLossJunction` with bounded junction losses as
$\varepsilon \to 0^+$, then any positive limit $\rho^*_{\mathrm{lim}}$ satisfies
`IsLimitingJunctionLaxSolution`. -/
theorem isLimitingJunctionLaxSolution_of_tendsto_pressureLoss {γ : ℝ} (hγ : 1 < γ)
    {m K : ℕ} (hm0 : 0 < m) (hmK : m < K) {ρ0 q0 ρn ρLim : Fin K → ℝ}
    (hρn : ∀ k, 0 < ρn k) (hLim_pos : ∀ k, 0 < ρLim k)
    {ρStar : ℝ → Fin K → ℝ} {hLoss : ℝ → Fin K → Fin K → ℝ} {M : ℝ}
    (hρ_lim : Tendsto ρStar (nhdsWithin 0 (Ioi 0)) (nhds ρLim))
    (hLoss_bdd : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ∀ k l : Fin K, |hLoss ε k l| ≤ M)
    (hlax : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      ∑ k : Fin K, junctionComposedLaxTerm γ ε (ρStar ε k) (ρn k) (ρ0 k) (q0 k) = 0)
    (hloss : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      IsPressureLossJunction γ ε m (hLoss ε) (ρStar ε)) :
    IsLimitingJunctionLaxSolution γ ρ0 ρn ρLim :=
  isLimitingJunctionLaxSolution_of_tendsto_of_equalPressure hγ hm0 hmK hρn hLim_pos hρ_lim hlax
    (isEqualJunctionPressure_of_tendsto_pressureLoss_bdd hLim_pos hρ_lim hLoss_bdd hloss)

end JunctionLaxLimit

/-! ### 3. Additional Boundary Reconstructions at Pipe Intersections -/

section BoundaryStencils

/-- First-order junction interface reconstruction $\bm{U}_{N+1/2}^\pm = \bm{U}^*$ and
$\bm{U}_{1/2}^\pm = \bm{U}^*$: the Central-Upwind numerical flux evaluates directly to the exact
slow split flux $\widetilde{\bm{F}}(\bm{U}^*)$. -/
theorem centralUpwindFlux_junction_firstOrder {sPlus sMinus : ℝ} (hne : sMinus ≠ sPlus)
    (γ ε α a : ℝ) (uStar : Fin 2 → ℝ) :
    centralUpwindFlux sPlus sMinus uStar uStar (slowSplitFlux γ ε α a uStar)
      (slowSplitFlux γ ε α a uStar) = slowSplitFlux γ ε α a uStar :=
  centralUpwindFlux_self hne uStar (slowSplitFlux γ ε α a uStar)

/-- Left pipe-boundary flux-ratio stencil $\frac{1}{\Delta x}(\frac{\mathcal{R}_2}{\Psi_2} -
\frac{\mathcal{R}_1}{\Psi_0})$. -/
def leftBoundaryRatioDiff (dx r1 r2 psi0 psi2 : ℝ) : ℝ :=
  (r2 / psi2 - r1 / psi0) / dx

theorem leftBoundaryRatioDiff_def (dx r1 r2 psi0 psi2 : ℝ) :
    leftBoundaryRatioDiff dx r1 r2 psi0 psi2 = (r2 / psi2 - r1 / psi0) / dx := rfl

/-- Right pipe-boundary flux-ratio stencil $\frac{1}{\Delta x}(\frac{\mathcal{R}_N}{\Psi_{N+1}} -
\frac{\mathcal{R}_{N-1}}{\Psi_{N-1}})$. -/
def rightBoundaryRatioDiff (dx rNm1 rN psiNm1 psiNp1 : ℝ) : ℝ :=
  (rN / psiNp1 - rNm1 / psiNm1) / dx

theorem rightBoundaryRatioDiff_def (dx rNm1 rN psiNm1 psiNp1 : ℝ) :
    rightBoundaryRatioDiff dx rNm1 rN psiNm1 psiNp1 = (rN / psiNp1 - rNm1 / psiNm1) / dx := rfl

/-- When the ghost damping matches cell $1$ ($\Psi_0 = \Psi_1$), `leftBoundaryRatioDiff` coincides
with the one-sided `forwardDiff` at cell $1$. -/
theorem leftBoundaryRatioDiff_eq_forwardDiff (dx : ℝ) (r psi : ℤ → ℝ) (hpsi : psi 0 = psi 1) :
    leftBoundaryRatioDiff dx (r 1) (r 2) (psi 0) (psi 2) =
      forwardDiff dx (fun j ↦ r j / psi j) 1 := by
  rw [leftBoundaryRatioDiff_def, forwardDiff_def, hpsi, smul_eq_mul]
  norm_num; ring

/-- When the ghost damping matches cell $N$ ($\Psi_{N+1} = \Psi_N$), `rightBoundaryRatioDiff`
coincides with the one-sided `backwardDiff` at cell $N$. -/
theorem rightBoundaryRatioDiff_eq_backwardDiff (dx : ℝ) (r psi : ℤ → ℝ) (N : ℤ)
    (hpsi : psi (N + 1) = psi N) :
    rightBoundaryRatioDiff dx (r (N - 1)) (r N) (psi (N - 1)) (psi (N + 1)) =
      backwardDiff dx (fun j ↦ r j / psi j) N := by
  rw [rightBoundaryRatioDiff_def, backwardDiff_def, hpsi, smul_eq_mul]
  ring

/-- Under constant ghost extrapolation $\mathcal{R}_0 = \mathcal{R}_1$ and
$\mathcal{R}_{N+1} = \mathcal{R}_N$, `centralDiff` at cells $1$ and $N$ equals half of
`leftBoundaryRatioDiff` and `rightBoundaryRatioDiff`, respectively. -/
theorem centralDiff_boundary_eq_half_ratioDiff (dx : ℝ) (r psi : ℤ → ℝ) (N : ℤ)
    (hr0 : r 0 = r 1) (hrN : r (N + 1) = r N) :
    centralDiff dx (fun j ↦ r j / psi j) 1 =
        (1 / 2) * leftBoundaryRatioDiff dx (r 1) (r 2) (psi 0) (psi 2) ∧
      centralDiff dx (fun j ↦ r j / psi j) N =
        (1 / 2) * rightBoundaryRatioDiff dx (r (N - 1)) (r N) (psi (N - 1)) (psi (N + 1)) := by
  rw [centralDiff_def, centralDiff_def, leftBoundaryRatioDiff_def, rightBoundaryRatioDiff_def]
  simp only [smul_eq_mul]
  constructor
  · rw [show (1 + 1 : ℤ) = 2 by norm_num, show (1 - 1 : ℤ) = 0 by norm_num, hr0]; ring
  · rw [hrN]; ring

end BoundaryStencils

end ConservationLaw.PipeNetwork

end

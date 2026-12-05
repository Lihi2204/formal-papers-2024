module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.HamiltonianFields
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eccentric Fixed-Point Equations, Preliminary Existence, and Real Analyticity

This module formalizes the eccentric fixed-point setup of `arXiv:2405.14593v1`
(Sections 4.4–4.5 of `Averaged.tex`):

* `FCal`, `FCalPos`, `FCalNeg`: equilibrium equations `\mathcal{F}_\pm(y, \Gamma; L) = 0` and
  their equivalence (`rHAVFieldY_eq_zero_at_zero_pi`, `rHAVFieldX_zero_iff_FCalPos`,
  `rHAVFieldX_pi_iff_FCalNeg`) with equilibria `(0, y)` and `(\pi, y)` of `rHAVField`.
* `aEcc`, `bEcc`, `cEcc`, `GCal`: rescaled functions `\mathbf{a}`, `\mathbf{b}_\pm`,
  `\mathbf{c}_\pm`, `\mathcal{G}_\pm` and the exact scaling identity `FCal_scaling_eq`.
* `aEccDeriv`, `bEccDeriv`, `cEccDeriv`, `GCalDerivS`: `s`-derivatives and strict monotonicity on
  `[0, 1/2]` (`aEcc_strictMonoOn`, `bEccPos_strictMonoOn`, `bEccNeg_strictMonoOn`,
  `cEccPos_strictMonoOn`, `cEccNeg_strictMonoOn`, `GCal_strictMonoOn`).
* `hatYMin`, `sPosFun`, `sNegFun`: threshold `\hat y_{\min}` and unique real-analytic branches
  `s_\pm(\hat y; L)` solving `\mathcal{G}_\pm(s, \hat y; L) = 0`, proved real-analytic via
  `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`.
* `GammaEccPos`, `GammaEccNeg`, `existence_fixed_points_elliptic`: eccentric fixed-point curves
  `\Gamma_\pm(y; L) = y s_\pm(y / L; L)`, uniqueness on `(0, y / 2)`, negative `\Gamma`-derivative,
  and real analyticity.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Sections 4.4–4.5:
  - Fixed-point scaling (`\eqref{exprmathcalFfixedpoints}`, `\eqref{equivFG_averaged}`,
    `\eqref{expr:mathcalG}`).
  - Monotonicity and sign bounds (`\label{lem:bcposneg}`).
  - Preliminary existence and analyticity (`\label{def:ymin}`, `\label{lem:existencefixedpointsG}`,
    `\label{prop:existencefixedpointselliptic}`).
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real
open scoped ContDiff Topology

/-! ### Fixed-Point Equations `FCal` and `GCal` -/

/-- Fixed-point equation function `\mathcal{F}_{\mathrm{sgn}}(y, \Gamma; L)` whose zeros
determine `(0, y)` (`\mathrm{sgn} = 1`) and `(\pi, y)` (`\mathrm{sgn} = -1`) equilibria of the
$h$-averaged Delaunay vector field. -/
noncomputable def FCal (sgn y Γ L : ℝ) : ℝ :=
  B0 L y Γ + (alpha L) ^ 3 * B1 L y Γ +
    sgn * (alpha L) ^ 3 * (calB1 L y Γ / Real.sqrt (P1 y Γ))

/-- Fixed-point equation `\mathcal{F}_+(y, \Gamma; L)` for the `x = 0` family. -/
noncomputable def FCalPos (y Γ L : ℝ) : ℝ := FCal 1 y Γ L

/-- Fixed-point equation `\mathcal{F}_-(y, \Gamma; L)` for the `x = \pi` family. -/
noncomputable def FCalNeg (y Γ L : ℝ) : ℝ := FCal (-1) y Γ L

/-- At `x = 0` and `x = \pi`, the `y`-component of the $h$-averaged Delaunay vector field vanishes
identically. -/
theorem rHAVFieldY_eq_zero_at_zero_pi (L y Γ : ℝ) :
    rHAVFieldY L y Γ 0 = 0 ∧ rHAVFieldY L y Γ Real.pi = 0 := by
  simp [rHAVFieldY_def]

private lemma rHAVFieldX_eq_zero_iff_FCal {sgn L y Γ x : ℝ} (hL : 0 < L) (hy : 0 < y)
    (hp1 : 0 < P1 y Γ) (hcos : Real.cos x = sgn) :
    rHAVFieldX L y Γ x = 0 ↔ FCal sgn y Γ L = 0 := by
  have hs_pos : 0 < Real.sqrt (P1 y Γ) := Real.sqrt_pos.mpr hp1
  have hs_ne : Real.sqrt (P1 y Γ) ≠ 0 := hs_pos.ne'
  have hpref : -(rho0 / (256 * L ^ 4 * y ^ 6 * Real.sqrt (P1 y Γ))) ≠ 0 := by
    have := rho0_pos
    exact neg_ne_zero.mpr (by positivity)
  rw [rHAVFieldX_def, hcos, mul_eq_zero, or_iff_right hpref, calB0Alpha_def]
  have hid :
      Real.sqrt (P1 y Γ) * (B0 L y Γ + (alpha L) ^ 3 * B1 L y Γ) +
          (alpha L) ^ 3 * calB1 L y Γ * sgn =
        Real.sqrt (P1 y Γ) * FCal sgn y Γ L := by
    dsimp [FCal]
    field_simp [hs_ne]
  rw [hid, mul_eq_zero, or_iff_right hs_ne]

/-- At `x = 0`, vanishing of `rHAVFieldX` is equivalent to `FCalPos y Γ L = 0`. -/
theorem rHAVFieldX_zero_iff_FCalPos {L y Γ : ℝ} (hL : 0 < L) (hy : 0 < y)
    (hp1 : 0 < P1 y Γ) :
    rHAVFieldX L y Γ 0 = 0 ↔ FCalPos y Γ L = 0 :=
  rHAVFieldX_eq_zero_iff_FCal hL hy hp1 Real.cos_zero

/-- At `x = \pi`, vanishing of `rHAVFieldX` is equivalent to `FCalNeg y Γ L = 0`. -/
theorem rHAVFieldX_pi_iff_FCalNeg {L y Γ : ℝ} (hL : 0 < L) (hy : 0 < y)
    (hp1 : 0 < P1 y Γ) :
    rHAVFieldX L y Γ Real.pi = 0 ↔ FCalNeg y Γ L = 0 :=
  rHAVFieldX_eq_zero_iff_FCal hL hy hp1 Real.cos_pi

/-- Quadratic resonance polynomial `\mathbf{a}(s) = 5 s^2 + 8 s - 1`. -/
def aEcc (s : ℝ) : ℝ := 5 * s ^ 2 + 8 * s - 1

/-- Rescaled cubic coefficient `\mathbf{b}_{\mathrm{sgn}}(s)` in `\mathcal{G}_{\pm}`. -/
noncomputable def bEcc (sgn s : ℝ) : ℝ :=
  10 * U2_00 * s * (1 + s) +
    sgn * (20 * U2_10 * (3 + s) / (3 * Real.sqrt (3 - 2 * s - s ^ 2))) * s ^ 2

/-- Rescaled cubic coefficient `\mathbf{b}_+(s)` for the `x = 0` branch. -/
noncomputable def bEccPos (s : ℝ) : ℝ := bEcc 1 s

/-- Rescaled cubic coefficient `\mathbf{b}_-(s)` for the `x = \pi` branch. -/
noncomputable def bEccNeg (s : ℝ) : ℝ := bEcc (-1) s

/-- Rescaled quintic coefficient `\mathbf{c}_{\mathrm{sgn}}(s)` in `\mathcal{G}_{\pm}`. -/
noncomputable def cEcc (sgn s : ℝ) : ℝ :=
  8 * U2_00 * (3 * s - 1) +
    sgn * (20 * U2_10 * (3 + s) / (3 * Real.sqrt (3 - 2 * s - s ^ 2))) * (8 * s - 12)

/-- Rescaled quintic coefficient `\mathbf{c}_+(s)` for the `x = 0` branch. -/
noncomputable def cEccPos (s : ℝ) : ℝ := cEcc 1 s

/-- Rescaled quintic coefficient `\mathbf{c}_-(s)` for the `x = \pi` branch. -/
noncomputable def cEccNeg (s : ℝ) : ℝ := cEcc (-1) s

/-- Rescaled fixed-point equation function `\mathcal{G}_{\mathrm{sgn}}(s, \hat y; L)`. -/
noncomputable def GCal (sgn s yHat L : ℝ) : ℝ :=
  aEcc s + 2 * (alpha L) ^ 3 * L ^ 4 * rho * (bEcc sgn s * yHat ^ 3 + cEcc sgn s * yHat ^ 5)

/-- Rescaled fixed-point equation `\mathcal{G}_+(s, \hat y; L)` for `x = 0`. -/
noncomputable def GCalPos (s yHat L : ℝ) : ℝ := GCal 1 s yHat L

/-- Rescaled fixed-point equation `\mathcal{G}_-(s, \hat y; L)` for `x = \pi`. -/
noncomputable def GCalNeg (s yHat L : ℝ) : ℝ := GCal (-1) s yHat L

lemma GCal_eq_delta (sgn s yHat L : ℝ) :
    GCal sgn s yHat L = aEcc s + 2 * delta L * (bEcc sgn s * yHat ^ 3 + cEcc sgn s * yHat ^ 5) := by
  dsimp [GCal]; rw [delta_def]; ring

private lemma rad_pos_of_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 3 - 2 * s - s ^ 2 := by
  rw [show 3 - 2 * s - s ^ 2 = (1 - s) * (3 + s) by ring]
  exact mul_pos (by linarith [hs.2]) (by linarith [hs.1])

private lemma rad_pos_of_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < 3 - 2 * s - s ^ 2 :=
  rad_pos_of_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma P1_scaling_eq (L yHat s : ℝ) :
    P1 (L * yHat) (L * yHat * s) = (L * yHat) ^ 2 * (3 - 2 * s - s ^ 2) := by
  rw [P1_def]; ring

/-- Positivity of `P_1(y, \Gamma)` on the rescaled domain `0 < L`, `0 < \hat y`,
`0 < 3 - 2 s - s^2`. -/
lemma P1_scaling_pos {L yHat s : ℝ} (hL : 0 < L) (hy : 0 < yHat)
    (hs : 0 < 3 - 2 * s - s ^ 2) : 0 < P1 (L * yHat) (L * yHat * s) := by
  rw [P1_scaling_eq]; positivity

/-- Exact scaling identity relating `\mathcal{F}_{\mathrm{sgn}}` and `\mathcal{G}_{\mathrm{sgn}}`
whenever `0 < \hat y`, `0 < L`, and `0 < 3 - 2 s - s^2`. -/
theorem FCal_scaling_eq_of_pos {sgn s yHat L : ℝ} (hy : 0 < yHat) (hL : 0 < L)
    (hs : 0 < 3 - 2 * s - s ^ 2) :
    FCal sgn (L * yHat) (L * yHat * s) L = -6 * L ^ 3 * yHat ^ 2 * GCal sgn s yHat L := by
  have hLy : 0 < L * yHat := mul_pos hL hy
  have hsqrt_p1 :
      Real.sqrt (P1 (L * yHat) (L * yHat * s)) =
        (L * yHat) * Real.sqrt (3 - 2 * s - s ^ 2) := by
    rw [P1_scaling_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLy.le]
  have hs_ne : Real.sqrt (3 - 2 * s - s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hs
  dsimp [FCal, GCal, aEcc, bEcc, cEcc]
  rw [hsqrt_p1, B0_def, B1_def, calB1_def, P0_def, P0'_def, P1_def, P1'_def,
    Q0_def, Q0'_def, Q1_def, Q1'_def, d0_def, d1_def]
  field_simp [hL.ne', hy.ne', hs_ne]
  ring

/-- Exact scaling identity relating `\mathcal{F}_{\mathrm{sgn}}` and `\mathcal{G}_{\mathrm{sgn}}` on
`s \in [0, 1/2]`. -/
theorem FCal_scaling_eq {sgn s yHat L : ℝ} (hy : 0 < yHat) (hL : 0 < L)
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    FCal sgn (L * yHat) (L * yHat * s) L = -6 * L ^ 3 * yHat ^ 2 * GCal sgn s yHat L :=
  FCal_scaling_eq_of_pos hy hL (rad_pos_of_Icc hs)

/-- Equivalence of zeros `\mathcal{F}_{\mathrm{sgn}}(y, \Gamma; L) = 0` and
`\mathcal{G}_{\mathrm{sgn}}(\Gamma / y, y / L; L) = 0` for `0 < L`, `0 < y`, and
`\Gamma \in (0, y / 2)`. -/
theorem FCal_eq_zero_iff_GCal {sgn y Γ L : ℝ} (hL : 0 < L) (hy : 0 < y)
    (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) :
    FCal sgn y Γ L = 0 ↔ GCal sgn (Γ / y) (y / L) L = 0 := by
  have hyHat : 0 < y / L := div_pos hy hL
  have hs : Γ / y ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨(div_pos hΓ.1 hy).le, (div_le_iff₀ hy).mpr (by linarith [hΓ.2])⟩
  have h1 : L * (y / L) = y := mul_div_cancel₀ y hL.ne'
  have h2 : y * (Γ / y) = Γ := mul_div_cancel₀ Γ hy.ne'
  have hsc := FCal_scaling_eq (sgn := sgn) hyHat hL hs
  rw [h1, h2] at hsc
  have hpref : -6 * L ^ 3 * (y / L) ^ 2 ≠ 0 := by positivity
  rw [hsc, mul_eq_zero, or_iff_right hpref]

/-! ### Derivatives and Monotonicity (`lem:bcposneg`) -/

/-- Derivative `\partial_s \mathbf{a}(s) = 10 s + 8`. -/
def aEccDeriv (s : ℝ) : ℝ := 10 * s + 8

/-- Derivative `\partial_s \mathbf{b}_{\mathrm{sgn}}(s)` for `s \in (-3, 1)`. -/
noncomputable def bEccDeriv (sgn s : ℝ) : ℝ :=
  10 * U2_00 * (1 + 2 * s) +
    sgn * 20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
      (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))

/-- Derivative `\partial_s \mathbf{c}_{\mathrm{sgn}}(s)` for `s \in (-3, 1)`. -/
noncomputable def cEccDeriv (sgn s : ℝ) : ℝ :=
  24 * U2_00 -
    sgn * 20 * U2_10 * (8 * s ^ 2) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2))

/-- Partial derivative `\partial_s \mathcal{G}_{\mathrm{sgn}}(s, \hat y; L)` with respect to `s`. -/
noncomputable def GCalDerivS (sgn s yHat L : ℝ) : ℝ :=
  aEccDeriv s +
    2 * (alpha L) ^ 3 * L ^ 4 * rho * (bEccDeriv sgn s * yHat ^ 3 + cEccDeriv sgn s * yHat ^ 5)

lemma aEcc_hasDerivAt (s : ℝ) : HasDerivAt aEcc (aEccDeriv s) s := by
  have hd := (((hasDerivAt_pow 2 s).const_mul 5).fun_add ((hasDerivAt_id' s).const_mul 8)).sub_const
    (1 : ℝ)
  refine hd.congr_deriv ?_
  dsimp [aEccDeriv]; norm_num; ring

private lemma hasDerivAt_sqrt_three_sub {s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    HasDerivAt (fun t ↦ Real.sqrt (3 - 2 * t - t ^ 2))
      (-(1 + s) / Real.sqrt (3 - 2 * s - s ^ 2)) s := by
  have hinner : HasDerivAt (fun t : ℝ ↦ 3 - 2 * t - t ^ 2) (-2 - 2 * s) s := by
    have h := ((hasDerivAt_const s (3 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 2)).fun_sub
      (hasDerivAt_pow 2 s)
    refine h.congr_deriv ?_
    norm_num
  exact ((Real.hasStrictDerivAt_sqrt hs.ne').hasDerivAt.comp s hinner).congr_deriv (by ring)

lemma bEcc_hasDerivAt {sgn s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    HasDerivAt (bEcc sgn) (bEccDeriv sgn s) s := by
  set r := Real.sqrt (3 - 2 * s - s ^ 2)
  have hsq_ne : r ≠ 0 := Real.sqrt_ne_zero'.mpr hs
  have hr : r ^ 2 = 3 - 2 * s - s ^ 2 := Real.sq_sqrt hs.le
  have h1 : HasDerivAt (fun t : ℝ ↦ 10 * U2_00 * t * (1 + t)) (10 * U2_00 * (1 + 2 * s)) s :=
    (((hasDerivAt_id' s).const_mul (10 * U2_00)).fun_mul
      ((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s))).congr_deriv (by ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ (3 + t) * t ^ 2) (2 * s * (3 + s) + s ^ 2) s :=
    (((hasDerivAt_const s (3 : ℝ)).fun_add (hasDerivAt_id' s)).fun_mul
      (hasDerivAt_pow 2 s)).congr_deriv (by norm_num; ring)
  have hquot_id :
      ((2 * s * (3 + s) + s ^ 2) * r - (3 + s) * s ^ 2 * (-(1 + s) / r)) / r ^ 2 =
        2 * s * (9 - 4 * s ^ 2 - s ^ 3) / ((3 - 2 * s - s ^ 2) * r) := by
    rw [div_eq_div_iff (pow_ne_zero 2 hsq_ne) (mul_ne_zero hs.ne' hsq_ne)]
    have hnum_r : (2 * s * (3 + s) + s ^ 2) * r - (3 + s) * s ^ 2 * (-(1 + s) / r) =
        ((2 * s * (3 + s) + s ^ 2) * r ^ 2 + (3 + s) * s ^ 2 * (1 + s)) / r := by
      field_simp [hsq_ne]; ring
    rw [hnum_r, div_mul_eq_mul_div, div_eq_iff hsq_ne, hr]
    ring
  have hquot := (hnum.div (hasDerivAt_sqrt_three_sub hs) hsq_ne).congr_deriv hquot_id
  have heq : (fun t : ℝ ↦ sgn * (20 * U2_10 * (3 + t) / (3 * Real.sqrt (3 - 2 * t - t ^ 2))) *
        t ^ 2) =
      fun t ↦ (sgn * (20 * U2_10 / 3)) * ((3 + t) * t ^ 2 / Real.sqrt (3 - 2 * t - t ^ 2)) := by
    funext t; ring
  have h2 : HasDerivAt _ _ s := heq ▸ (hquot.const_mul (sgn * (20 * U2_10 / 3)))
  refine (h1.fun_add h2).congr_deriv ?_
  dsimp [bEccDeriv]
  field_simp [hs.ne', hsq_ne]
  ring

lemma cEcc_hasDerivAt {sgn s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    HasDerivAt (cEcc sgn) (cEccDeriv sgn s) s := by
  set r := Real.sqrt (3 - 2 * s - s ^ 2)
  have hsq_ne : r ≠ 0 := Real.sqrt_ne_zero'.mpr hs
  have hr : r ^ 2 = 3 - 2 * s - s ^ 2 := Real.sq_sqrt hs.le
  have hfac : (1 - s) * (3 + s) = 3 - 2 * s - s ^ 2 := by ring
  have h1s : 1 - s ≠ 0 := fun h ↦ by rw [h, zero_mul] at hfac; linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 8 * U2_00 * (3 * t - 1)) (24 * U2_00) s :=
    ((((hasDerivAt_id' s).const_mul 3).sub_const 1).const_mul (8 * U2_00)).congr_deriv (by ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ (3 + t) * (8 * t - 12)) ((8 * s - 12) + (3 + s) * 8) s :=
    (((hasDerivAt_const s (3 : ℝ)).fun_add (hasDerivAt_id' s)).fun_mul
      (((hasDerivAt_id' s).const_mul 8).sub_const 12)).congr_deriv (by ring)
  have hquot_id :
      ((8 * s - 12 + (3 + s) * 8) * r - (3 + s) * (8 * s - 12) * (-(1 + s) / r)) / r ^ 2 =
        -(8 * s ^ 2) / ((1 - s) * r) := by
    rw [div_eq_div_iff (pow_ne_zero 2 hsq_ne) (mul_ne_zero h1s hsq_ne)]
    have hnum_r : (8 * s - 12 + (3 + s) * 8) * r - (3 + s) * (8 * s - 12) * (-(1 + s) / r) =
        ((8 * s - 12 + (3 + s) * 8) * r ^ 2 + (3 + s) * (8 * s - 12) * (1 + s)) / r := by
      field_simp [hsq_ne]; ring
    rw [hnum_r, div_mul_eq_mul_div, div_eq_iff hsq_ne, hr]
    ring
  have hquot := (hnum.div (hasDerivAt_sqrt_three_sub hs) hsq_ne).congr_deriv hquot_id
  have heq : (fun t : ℝ ↦ sgn * (20 * U2_10 * (3 + t) / (3 * Real.sqrt (3 - 2 * t - t ^ 2))) *
        (8 * t - 12)) =
      fun t ↦ (sgn * (20 * U2_10 / 3)) *
        ((3 + t) * (8 * t - 12) / Real.sqrt (3 - 2 * t - t ^ 2)) := by
    funext t; ring
  have h2 : HasDerivAt _ _ s := heq ▸ (hquot.const_mul (sgn * (20 * U2_10 / 3)))
  refine (h1.fun_add h2).congr_deriv ?_
  dsimp [cEccDeriv]
  rw [show Real.sqrt (3 - 2 * s - s ^ 2) = r from rfl]
  field_simp [h1s, hsq_ne]
  ring

/-- Derivative of `\mathcal{G}_{\mathrm{sgn}}(s, \hat y; L)` with respect to `s` whenever
`0 < 3 - 2 s - s^2`. -/
theorem GCal_hasDerivAt_s {sgn s yHat L : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    HasDerivAt (fun t ↦ GCal sgn t yHat L) (GCalDerivS sgn s yHat L) s :=
  (aEcc_hasDerivAt s).fun_add
    ((((bEcc_hasDerivAt (sgn := sgn) hs).mul_const (yHat ^ 3)).fun_add
      ((cEcc_hasDerivAt (sgn := sgn) hs).mul_const (yHat ^ 5))).const_mul
      (2 * (alpha L) ^ 3 * L ^ 4 * rho))

private lemma bEccDeriv_poly_mono {s s₀ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀) (hs₀ : s₀ ≤ 1 / 2) :
    s * (9 - 4 * s ^ 2 - s ^ 3) ≤ s₀ * (9 - 4 * s₀ ^ 2 - s₀ ^ 3) := by
  have hs0' : 0 ≤ s₀ := hs0.trans hs
  have hfac : s₀ * (9 - 4 * s₀ ^ 2 - s₀ ^ 3) - s * (9 - 4 * s ^ 2 - s ^ 3) =
      (s₀ - s) * (9 - 4 * (s₀ ^ 2 + s₀ * s + s ^ 2) -
        (s₀ ^ 3 + s₀ ^ 2 * s + s₀ * s ^ 2 + s ^ 3)) := by ring
  have h1 : s₀ ^ 2 + s₀ * s + s ^ 2 ≤ 3 / 4 := by nlinarith
  have h2 : s₀ ^ 3 + s₀ ^ 2 * s + s₀ * s ^ 2 + s ^ 3 ≤ 1 / 2 := by
    have : s₀ ^ 2 ≤ 1 / 4 := by nlinarith
    have : s ^ 2 ≤ 1 / 4 := by nlinarith
    have : s₀ * s ≤ 1 / 4 := by nlinarith
    nlinarith
  have hdiff : 0 ≤ (s₀ - s) * (9 - 4 * (s₀ ^ 2 + s₀ * s + s ^ 2) -
      (s₀ ^ 3 + s₀ ^ 2 * s + s₀ * s ^ 2 + s ^ 3)) :=
    mul_nonneg (sub_nonneg.mpr hs) (by linarith)
  linarith [hfac, hdiff]

private lemma bEccDeriv_abs_le {s s₀ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀) (hs₀ : s₀ ≤ 1 / 2) :
    |20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
        (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))| ≤
      20 * U2_10 * (2 * s₀ * (9 - 4 * s₀ ^ 2 - s₀ ^ 3)) /
        (3 * (3 - 2 * s₀ - s₀ ^ 2) * Real.sqrt (3 - 2 * s₀ - s₀ ^ 2)) := by
  have hr₀ : 0 < 3 - 2 * s₀ - s₀ ^ 2 := rad_pos_of_Icc ⟨hs0.trans hs, hs₀⟩
  have hr_pos : 0 < 3 - 2 * s - s ^ 2 := rad_pos_of_Icc ⟨hs0, hs.trans hs₀⟩
  have hr : 3 - 2 * s₀ - s₀ ^ 2 ≤ 3 - 2 * s - s ^ 2 := by nlinarith
  have hsq : Real.sqrt (3 - 2 * s₀ - s₀ ^ 2) ≤ Real.sqrt (3 - 2 * s - s ^ 2) := Real.sqrt_le_sqrt hr
  have hden_pos : 0 < 3 * (3 - 2 * s₀ - s₀ ^ 2) * Real.sqrt (3 - 2 * s₀ - s₀ ^ 2) :=
    mul_pos (mul_pos (by norm_num) hr₀) (Real.sqrt_pos.mpr hr₀)
  have hden_le :
      3 * (3 - 2 * s₀ - s₀ ^ 2) * Real.sqrt (3 - 2 * s₀ - s₀ ^ 2) ≤
        3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2) := by
    have := hr_pos.le; gcongr
  have hnum_nonneg : 0 ≤ 20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) := by
    have := U2_10_pos; have : 0 ≤ 9 - 4 * s ^ 2 - s ^ 3 := by nlinarith [hs.trans hs₀]
    positivity
  have hnum_le :
      20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) ≤
        20 * U2_10 * (2 * s₀ * (9 - 4 * s₀ ^ 2 - s₀ ^ 3)) := by
    have := U2_10_pos; have := bEccDeriv_poly_mono hs0 hs hs₀; nlinarith
  rw [abs_of_nonneg (div_nonneg hnum_nonneg (hden_pos.le.trans hden_le))]
  exact div_le_div₀ (hnum_nonneg.trans hnum_le) hnum_le hden_pos hden_le

private lemma bEccDeriv_pos_aux {sgn s s₀ R₁ : ℝ} (hsgn : |sgn| ≤ 1) (hs0 : 0 ≤ s)
    (hs : s ≤ s₀) (hs₀ : s₀ ≤ 1 / 2) (hR₁ : 0 < R₁) (hsq : R₁ < Real.sqrt (3 - 2 * s₀ - s₀ ^ 2))
    (hlt : 20 * U2_10 * (2 * s₀ * (9 - 4 * s₀ ^ 2 - s₀ ^ 3)) /
        (3 * (3 - 2 * s₀ - s₀ ^ 2) * R₁) < 10 * U2_00 * (1 + 2 * s)) :
    0 < bEccDeriv sgn s := by
  have hr₀ : 0 < 3 - 2 * s₀ - s₀ ^ 2 := rad_pos_of_Icc ⟨hs0.trans hs, hs₀⟩
  have hden : 3 * (3 - 2 * s₀ - s₀ ^ 2) * R₁ <
      3 * (3 - 2 * s₀ - s₀ ^ 2) * Real.sqrt (3 - 2 * s₀ - s₀ ^ 2) := by gcongr
  have hdiv :
      20 * U2_10 * (2 * s₀ * (9 - 4 * s₀ ^ 2 - s₀ ^ 3)) /
        (3 * (3 - 2 * s₀ - s₀ ^ 2) * Real.sqrt (3 - 2 * s₀ - s₀ ^ 2)) ≤
      20 * U2_10 * (2 * s₀ * (9 - 4 * s₀ ^ 2 - s₀ ^ 3)) /
        (3 * (3 - 2 * s₀ - s₀ ^ 2) * R₁) := by
    have := U2_10_pos; have : 0 ≤ s₀ := hs0.trans hs
    have : 0 ≤ 9 - 4 * s₀ ^ 2 - s₀ ^ 3 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden.le
  have hbound :
      |sgn * 20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
          (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))| <
        10 * U2_00 * (1 + 2 * s) := by
    rw [show sgn * 20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
          (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2)) =
        sgn * (20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
          (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))) by ring, abs_mul]
    calc |sgn| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)
      _ = _ := one_mul _
      _ ≤ _ := bEccDeriv_abs_le hs0 hs hs₀
      _ ≤ _ := hdiv
      _ < _ := hlt
  dsimp [bEccDeriv]
  linarith [(abs_lt.mp hbound).1]

/-- Strict positivity of `\partial_s \mathbf{b}_{\mathrm{sgn}}(s)` on `[0, 1/2]` for
`|\mathrm{sgn}| \le 1`. -/
lemma bEccDeriv_pos {sgn s : ℝ} (hsgn : |sgn| ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < bEccDeriv sgn s := by
  have hU0 : U2_00 = 0.762646 := U2_00_def
  have hU1 : U2_10 = 0.547442 := U2_10_def
  rcases le_or_gt s (7 / 20 : ℝ) with hlo | hhi
  · refine bEccDeriv_pos_aux (R₁ := 1.475) hsgn hs.1 hlo (by norm_num) (by norm_num)
      (Real.lt_sqrt_of_sq_lt (by norm_num)) ?_
    have : 20 * U2_10 * (2 * (7 / 20 : ℝ) * (9 - 4 * (7 / 20 : ℝ) ^ 2 - (7 / 20 : ℝ) ^ 3)) /
        (3 * (3 - 2 * (7 / 20 : ℝ) - (7 / 20 : ℝ) ^ 2) * 1.475) < 10 * U2_00 := by
      norm_num [hU0, hU1]
    nlinarith [U2_00_pos, hs.1]
  · refine bEccDeriv_pos_aux (R₁ := 1.322) hsgn hs.1 hs.2 le_rfl (by norm_num)
      (Real.lt_sqrt_of_sq_lt (by norm_num)) ?_
    have : 20 * U2_10 * (2 * (1 / 2 : ℝ) * (9 - 4 * (1 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 3)) /
        (3 * (3 - 2 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) * 1.322) <
        10 * U2_00 * (1 + 2 * (7 / 20 : ℝ)) := by norm_num [hU0, hU1]
    nlinarith [U2_00_pos, hhi]

/-- Strict positivity of `\partial_s \mathbf{c}_{\mathrm{sgn}}(s)` on `[0, 1/2]` for
`|\mathrm{sgn}| \le 1`. -/
lemma cEccDeriv_pos {sgn s : ℝ} (hsgn : |sgn| ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < cEccDeriv sgn s := by
  have hU0 : U2_00 = 0.762646 := U2_00_def
  have hU1 : U2_10 = 0.547442 := U2_10_def
  have hr : (7 / 4 : ℝ) ≤ 3 - 2 * s - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsq : (1.32 : ℝ) < Real.sqrt (3 - 2 * s - s ^ 2) :=
    (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le (Real.sqrt_le_sqrt hr)
  have hden : 3 * (1 / 2 : ℝ) * 1.32 < 3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2) := by
    nlinarith [hs.2]
  have hnum : 20 * U2_10 * (8 * s ^ 2) ≤ 20 * U2_10 * 2 := by nlinarith [U2_10_pos, hs.1, hs.2]
  have hfn : 0 ≤ 20 * U2_10 * (8 * s ^ 2) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) :=
    div_nonneg (mul_nonneg (by norm_num [hU1]) (by positivity)) (by linarith)
  have hbound :
      |sgn * 20 * U2_10 * (8 * s ^ 2) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2))| <
        24 * U2_00 := by
    rw [show sgn * 20 * U2_10 * (8 * s ^ 2) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) =
        sgn * (20 * U2_10 * (8 * s ^ 2) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2))) by ring,
      abs_mul, abs_of_nonneg hfn]
    have h1 : 20 * U2_10 * (8 * s ^ 2) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) <
        20 * U2_10 * 2 / (3 * (1 / 2 : ℝ) * 1.32) :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans_lt
        (div_lt_div_of_pos_left (by norm_num [hU1]) (by norm_num) hden)
    have h2 : 20 * U2_10 * 2 / (3 * (1 / 2 : ℝ) * 1.32) < 24 * U2_00 := by norm_num [hU0, hU1]
    calc |sgn| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsgn hfn
      _ < 24 * U2_00 := by linarith
  dsimp [cEccDeriv]
  linarith [(abs_lt.mp hbound).2]

/-- Strict positivity of `\partial_s \mathcal{G}_{\mathrm{sgn}}(s, \hat y; L)` on `[0, 1/2]`
when `|\mathrm{sgn}| \le 1`, `0 < \hat y`, and `0 < L`. -/
theorem GCalDerivS_pos {sgn s yHat L : ℝ} (hsgn : |sgn| ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hy : 0 < yHat) (hL : 0 < L) :
    0 < GCalDerivS sgn s yHat L := by
  have ha : 0 < aEccDeriv s := by dsimp [aEccDeriv]; linarith [hs.1]
  have hb : 0 < bEccDeriv sgn s := bEccDeriv_pos hsgn hs
  have hc : 0 < cEccDeriv sgn s := cEccDeriv_pos hsgn hs
  have hal : 0 < alpha L := alpha_pos hL
  have hrho : 0 < rho := rho_pos
  dsimp [GCalDerivS]; positivity

/-- Strict monotonicity of `\mathbf{a}` on `[0, 1/2]`. -/
theorem aEcc_strictMonoOn : StrictMonoOn aEcc (Set.Icc (0 : ℝ) (1 / 2)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / 2))
    (fun s _ ↦ (aEcc_hasDerivAt s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (aEcc_hasDerivAt s).hasDerivWithinAt)
    (fun s hs ↦ by dsimp [aEccDeriv]; linarith [(interior_subset hs).1])

/-- Strict monotonicity of `\mathbf{b}_{\mathrm{sgn}}` on `[0, 1/2]` for `|\mathrm{sgn}| \le 1`. -/
lemma bEcc_strictMonoOn {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    StrictMonoOn (bEcc sgn) (Set.Icc (0 : ℝ) (1 / 2)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / 2))
    (fun _ hs ↦ (bEcc_hasDerivAt (rad_pos_of_Icc hs)).continuousAt.continuousWithinAt)
    (fun _ hs ↦ (bEcc_hasDerivAt (rad_pos_of_Icc (interior_subset hs))).hasDerivWithinAt)
    (fun _ hs ↦ bEccDeriv_pos hsgn (interior_subset hs))

/-- Strict monotonicity of `\mathbf{b}_+` on `[0, 1/2]`. -/
theorem bEccPos_strictMonoOn : StrictMonoOn bEccPos (Set.Icc (0 : ℝ) (1 / 2)) :=
  bEcc_strictMonoOn (by norm_num)

/-- Strict monotonicity of `\mathbf{b}_-` on `[0, 1/2]`. -/
theorem bEccNeg_strictMonoOn : StrictMonoOn bEccNeg (Set.Icc (0 : ℝ) (1 / 2)) :=
  bEcc_strictMonoOn (by norm_num)

/-- Strict monotonicity of `\mathbf{c}_{\mathrm{sgn}}` on `[0, 1/2]` for `|\mathrm{sgn}| \le 1`. -/
lemma cEcc_strictMonoOn {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    StrictMonoOn (cEcc sgn) (Set.Icc (0 : ℝ) (1 / 2)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / 2))
    (fun _ hs ↦ (cEcc_hasDerivAt (rad_pos_of_Icc hs)).continuousAt.continuousWithinAt)
    (fun _ hs ↦ (cEcc_hasDerivAt (rad_pos_of_Icc (interior_subset hs))).hasDerivWithinAt)
    (fun _ hs ↦ cEccDeriv_pos hsgn (interior_subset hs))

/-- Strict monotonicity of `\mathbf{c}_+` on `[0, 1/2]`. -/
theorem cEccPos_strictMonoOn : StrictMonoOn cEccPos (Set.Icc (0 : ℝ) (1 / 2)) :=
  cEcc_strictMonoOn (by norm_num)

/-- Strict monotonicity of `\mathbf{c}_-` on `[0, 1/2]`. -/
theorem cEccNeg_strictMonoOn : StrictMonoOn cEccNeg (Set.Icc (0 : ℝ) (1 / 2)) :=
  cEcc_strictMonoOn (by norm_num)

/-- Strict monotonicity of `s \mapsto \mathcal{G}_{\mathrm{sgn}}(s, \hat y; L)` on `[0, 1/2]` for
`|\mathrm{sgn}| \le 1`, `0 < \hat y`, and `0 < L`. -/
theorem GCal_strictMonoOn {sgn yHat L : ℝ} (hsgn : |sgn| ≤ 1) (hy : 0 < yHat) (hL : 0 < L) :
    StrictMonoOn (fun s ↦ GCal sgn s yHat L) (Set.Icc (0 : ℝ) (1 / 2)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / 2))
    (fun _ hs ↦ (GCal_hasDerivAt_s (rad_pos_of_Icc hs)).continuousAt.continuousWithinAt)
    (fun _ hs ↦ (GCal_hasDerivAt_s (rad_pos_of_Icc (interior_subset hs))).hasDerivWithinAt)
    (fun _ hs ↦ GCalDerivS_pos hsgn (interior_subset hs) hy hL)

lemma GCalPos_strictMonoOn {yHat L : ℝ} (hy : 0 < yHat) (hL : 0 < L) :
    StrictMonoOn (fun s ↦ GCalPos s yHat L) (Set.Icc (0 : ℝ) (1 / 2)) :=
  GCal_strictMonoOn (by norm_num) hy hL

lemma GCalNeg_strictMonoOn {yHat L : ℝ} (hy : 0 < yHat) (hL : 0 < L) :
    StrictMonoOn (fun s ↦ GCalNeg s yHat L) (Set.Icc (0 : ℝ) (1 / 2)) :=
  GCal_strictMonoOn (by norm_num) hy hL

/-- Vanishing of `\mathbf{a}` at the prograde resonance slope `m`. -/
theorem aEcc_mResonance : aEcc mResonance = 0 := mResonance_sq_eq

private lemma aEcc_sub_mResonance (s : ℝ) :
    aEcc s - aEcc mResonance = (s - mResonance) * (5 * s + 5 * mResonance + 8) := by
  dsimp [aEcc]; ring

/-- Negativity of `\mathbf{a}(s)` on `[0, m)`. -/
theorem aEcc_neg_of_lt {s : ℝ} (hs0 : 0 ≤ s) (hsm : s < mResonance) : aEcc s < 0 := by
  have h1 := aEcc_sub_mResonance s
  have h2 : (s - mResonance) * (5 * s + 5 * mResonance + 8) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hsm) (by linarith [hs0, mResonance_pos])
  linarith [aEcc_mResonance]

/-- Positivity of `\mathbf{a}(s)` for `s > m`. -/
theorem aEcc_pos_of_gt {s : ℝ} (hms : mResonance < s) : 0 < aEcc s := by
  have h1 := aEcc_sub_mResonance s
  have h2 : 0 < (s - mResonance) * (5 * s + 5 * mResonance + 8) :=
    mul_pos (sub_pos.mpr hms) (by linarith [mResonance_pos])
  linarith [aEcc_mResonance]

/-! ### Threshold `hatYMin`, Existence, Uniqueness, and Real Analyticity -/

/-- Critical normalized action threshold `\hat y_{\min} = \sqrt{-\mathbf{b}_+(m)/\mathbf{c}_+(m)}`.
-/
noncomputable def hatYMin : ℝ :=
  Real.sqrt (-(bEccPos mResonance) / (cEccPos mResonance))

private lemma factor20_interval {s s₁ s₂ r₁ r₂ R₁ R₂ : ℝ} (hs : s ∈ Set.Icc s₁ s₂)
    (hs₁ : 0 ≤ s₁) (hr₁ : r₁ < 3 - 2 * s₂ - s₂ ^ 2)
    (hr₂ : 3 - 2 * s₁ - s₁ ^ 2 < r₂) (hR₁ : R₁ ^ 2 < r₁) (hR₂ : r₂ < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) :
    20 * U2_10 * (3 + s₁) / (3 * R₂) <
        20 * U2_10 * (3 + s) / (3 * Real.sqrt (3 - 2 * s - s ^ 2)) ∧
      20 * U2_10 * (3 + s) / (3 * Real.sqrt (3 - 2 * s - s ^ 2)) <
        20 * U2_10 * (3 + s₂) / (3 * R₁) := by
  have hrad₁ : r₁ < 3 - 2 * s - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hrad₂ : 3 - 2 * s - s ^ 2 < r₂ := by nlinarith [hs.1, hs.2]
  have hsq₁ : R₁ < Real.sqrt (3 - 2 * s - s ^ 2) :=
    Real.lt_sqrt_of_sq_lt (hR₁.trans hrad₁)
  have hsq₂ : Real.sqrt (3 - 2 * s - s ^ 2) < R₂ :=
    (Real.sqrt_lt' hR₂0).mpr (hrad₂.trans hR₂)
  have := U2_10_pos
  have hs0 : 0 ≤ s := hs₁.trans hs.1
  have hs₂0 : 0 ≤ s₂ := hs0.trans hs.2
  have hsq_pos : 0 < Real.sqrt (3 - 2 * s - s ^ 2) := hR₁0.trans hsq₁
  have hnum1 : 0 < 20 * U2_10 * (3 + s₁) := by positivity
  have hnum2 : 0 < 20 * U2_10 * (3 + s₂) := by positivity
  refine ⟨?_, ?_⟩
  · have h3 : 3 * Real.sqrt (3 - 2 * s - s ^ 2) < 3 * R₂ := by linarith
    have h4 : 20 * U2_10 * (3 + s₁) ≤ 20 * U2_10 * (3 + s) := by nlinarith [hs.1]
    exact (div_lt_div_of_pos_left hnum1 (by positivity) h3).trans_le
      (div_le_div_of_nonneg_right h4 (by positivity))
  · have h3 : 3 * R₁ < 3 * Real.sqrt (3 - 2 * s - s ^ 2) := by linarith
    have h4 : 20 * U2_10 * (3 + s) ≤ 20 * U2_10 * (3 + s₂) := by nlinarith [hs.2]
    exact (div_le_div_of_nonneg_right h4 (by positivity)).trans_lt
      (div_lt_div_of_pos_left hnum2 (by positivity) h3)

private lemma bc_bounds_at {s s₁ s₂ r₁ r₂ R₁ R₂ : ℝ} (hs : s ∈ Set.Icc s₁ s₂) (hs₁ : 0 ≤ s₁)
    (hs₂ : s₂ ≤ 1 / 2) (hr₁ : r₁ < 3 - 2 * s₂ - s₂ ^ 2) (hr₂ : 3 - 2 * s₁ - s₁ ^ 2 < r₂)
    (hR₁ : R₁ ^ 2 < r₁) (hR₂ : r₂ < R₂ ^ 2) (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) :
    let F_lo := 20 * U2_10 * (3 + s₁) / (3 * R₂)
    let F_hi := 20 * U2_10 * (3 + s₂) / (3 * R₁)
    10 * U2_00 * s₁ * (1 + s₁) + F_lo * s₁ ^ 2 ≤ bEccPos s ∧
      bEccPos s ≤ 10 * U2_00 * s₂ * (1 + s₂) + F_hi * s₂ ^ 2 ∧
      8 * U2_00 * (3 * s₁ - 1) - F_hi * (12 - 8 * s₁) ≤ cEccPos s ∧
      cEccPos s ≤ 8 * U2_00 * (3 * s₂ - 1) - F_lo * (12 - 8 * s₂) ∧
      10 * U2_00 * s₁ * (1 + s₁) - F_hi * s₂ ^ 2 ≤ bEccNeg s ∧
      bEccNeg s ≤ 10 * U2_00 * s₂ * (1 + s₂) - F_lo * s₁ ^ 2 ∧
      8 * U2_00 * (3 * s₁ - 1) + F_lo * (12 - 8 * s₂) ≤ cEccNeg s ∧
      cEccNeg s ≤ 8 * U2_00 * (3 * s₂ - 1) + F_hi * (12 - 8 * s₁) := by
  intro F_lo F_hi
  obtain ⟨hF1, hF2⟩ := factor20_interval hs hs₁ hr₁ hr₂ hR₁ hR₂ hR₁0 hR₂0
  have hF_pos : 0 < F_lo := by dsimp [F_lo]; have := U2_10_pos; positivity
  have := U2_00_pos
  have hs0 : 0 ≤ s := hs₁.trans hs.1
  have h12 : 0 ≤ 12 - 8 * s₂ := by linarith
  have h12_1 : 12 - 8 * s₂ ≤ 12 - 8 * s := by linarith [hs.2]
  have h12_2 : 12 - 8 * s ≤ 12 - 8 * s₁ := by linarith [hs.1]
  have hs2_1 : s₁ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs₁ hs.1 2
  have hs2_2 : s ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hs0 hs.2 2
  have hp1 : 10 * U2_00 * s₁ * (1 + s₁) ≤ 10 * U2_00 * s * (1 + s) := by
    nlinarith [hs.1, U2_00_pos]
  have hp2 : 10 * U2_00 * s * (1 + s) ≤ 10 * U2_00 * s₂ * (1 + s₂) := by
    nlinarith [hs.2, U2_00_pos]
  have hc1 : 8 * U2_00 * (3 * s₁ - 1) ≤ 8 * U2_00 * (3 * s - 1) := by nlinarith [hs.1]
  have hc2 : 8 * U2_00 * (3 * s - 1) ≤ 8 * U2_00 * (3 * s₂ - 1) := by nlinarith [hs.2]
  set F := 20 * U2_10 * (3 + s) / (3 * Real.sqrt (3 - 2 * s - s ^ 2))
  have hbF1 : F_lo * s₁ ^ 2 ≤ F * s ^ 2 :=
    mul_le_mul hF1.le hs2_1 (sq_nonneg s₁) (hF_pos.le.trans hF1.le)
  have hbF2 : F * s ^ 2 ≤ F_hi * s₂ ^ 2 :=
    mul_le_mul hF2.le hs2_2 (sq_nonneg s) (hF_pos.le.trans hF1.le |>.trans hF2.le)
  have hcF1 : F_lo * (12 - 8 * s₂) ≤ F * (12 - 8 * s) :=
    mul_le_mul hF1.le h12_1 h12 (hF_pos.le.trans hF1.le)
  have hcF2 : F * (12 - 8 * s) ≤ F_hi * (12 - 8 * s₁) :=
    mul_le_mul hF2.le h12_2 (h12.trans h12_1) (hF_pos.le.trans hF1.le |>.trans hF2.le)
  have hbP : bEccPos s = 10 * U2_00 * s * (1 + s) + F * s ^ 2 := by dsimp [bEccPos, bEcc, F]; ring
  have hbN : bEccNeg s = 10 * U2_00 * s * (1 + s) - F * s ^ 2 := by dsimp [bEccNeg, bEcc, F]; ring
  have hcP : cEccPos s = 8 * U2_00 * (3 * s - 1) - F * (12 - 8 * s) := by
    dsimp [cEccPos, cEcc, F]; ring
  have hcN : cEccNeg s = 8 * U2_00 * (3 * s - 1) + F * (12 - 8 * s) := by
    dsimp [cEccNeg, cEcc, F]; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma bc_mResonance_bounds :
    1.08518 < bEccPos mResonance ∧ bEccPos mResonance < 1.08520 ∧
      -79.8347 < cEccPos mResonance ∧ cEccPos mResonance < -79.8340 ∧
      0 < bEccNeg mResonance ∧ 0 < cEccNeg mResonance := by
  have hm : mResonance ∈ Set.Icc (0.116515 : ℝ) 0.116516 :=
    ⟨mResonance_bounds.1.le, mResonance_bounds.2.le⟩
  have hbc := bc_bounds_at hm (by norm_num) (by norm_num) (r₁ := 2.75339) (r₂ := 2.75340)
    (R₁ := 1.65933) (R₂ := 1.65934) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hU0 : U2_00 = 0.762646 := U2_00_def
  have hU1 : U2_10 = 0.547442 := U2_10_def
  norm_num [hU0, hU1] at hbc
  exact ⟨by linarith [hbc.1], by linarith [hbc.2.1], by linarith [hbc.2.2.1],
    by linarith [hbc.2.2.2.1], by linarith [hbc.2.2.2.2.1], by linarith [hbc.2.2.2.2.2.2.1]⟩

/-- Quantitative enclosure `0.11658 < \hat y_{\min} < 0.11660`. -/
theorem hatYMin_bounds : 0.11658 < hatYMin ∧ hatYMin < 0.11660 := by
  obtain ⟨hb1, hb2, hc1, hc2, _⟩ := bc_mResonance_bounds
  have hneg_c1 : 79.8340 < -cEccPos mResonance := by linarith
  have hneg_c2 : -cEccPos mResonance < 79.8347 := by linarith
  have hdiv1 : (0.11658 : ℝ) ^ 2 < -(bEccPos mResonance) / cEccPos mResonance := by
    rw [show -(bEccPos mResonance) / cEccPos mResonance = bEccPos mResonance / (-cEccPos mResonance)
      by ring, lt_div_iff₀ (by linarith)]
    linarith [mul_lt_mul_of_pos_left hneg_c2 (by norm_num : (0 : ℝ) < 0.11658 ^ 2)]
  have hdiv2 : -(bEccPos mResonance) / cEccPos mResonance < (0.11660 : ℝ) ^ 2 := by
    rw [show -(bEccPos mResonance) / cEccPos mResonance = bEccPos mResonance / (-cEccPos mResonance)
      by ring, div_lt_iff₀ (by linarith)]
    linarith [mul_lt_mul_of_pos_left hneg_c1 (by norm_num : (0 : ℝ) < 0.11660 ^ 2)]
  dsimp [hatYMin]
  exact ⟨Real.lt_sqrt_of_sq_lt hdiv1, (Real.sqrt_lt' (by norm_num)).mpr hdiv2⟩

lemma hatYMin_pos : 0 < hatYMin := by linarith [hatYMin_bounds.1]

/-- The critical threshold `\hat y_{\min}` lies strictly below the collision threshold
`\hat y_{\mathrm{col}}`. -/
theorem hatYMin_lt_hatYCol : hatYMin < hatYCol := by
  linarith [hatYMin_bounds.2, hatYCol_bounds.1]

private lemma GCalPos_mResonance_factor (yHat L : ℝ) :
    GCalPos mResonance yHat L =
      2 * delta L * yHat ^ 3 * cEccPos mResonance * (yHat ^ 2 - hatYMin ^ 2) := by
  obtain ⟨hb1, _, _, hc2, _⟩ := bc_mResonance_bounds
  have hc_ne : cEccPos mResonance ≠ 0 := by linarith
  have hsq : hatYMin ^ 2 = -(bEccPos mResonance) / cEccPos mResonance :=
    Real.sq_sqrt (div_nonneg_of_nonpos (by linarith) (by linarith))
  have hb : bEccPos mResonance = -(cEccPos mResonance * hatYMin ^ 2) := by
    rw [hsq]; field_simp [hc_ne]
  have hG : GCalPos mResonance yHat L = GCal 1 mResonance yHat L := rfl
  rw [hG, GCal_eq_delta, aEcc_mResonance, zero_add]
  change 2 * delta L * (bEccPos mResonance * yHat ^ 3 + cEccPos mResonance * yHat ^ 5) = _
  rw [hb]; ring

/-- Exact vanishing `\mathcal{G}_+(m, \hat y_{\min}; L) = 0`. -/
theorem GCalPos_mResonance_hatYMin (L : ℝ) : GCalPos mResonance hatYMin L = 0 := by
  rw [GCalPos_mResonance_factor, sub_self, mul_zero]

private lemma GCalPos_mResonance_pos_of_lt {yHat L : ℝ} (hy0 : 0 < yHat) (hy : yHat < hatYMin)
    (hL : 0 < L) : 0 < GCalPos mResonance yHat L := by
  obtain ⟨_, _, _, hc2, _⟩ := bc_mResonance_bounds
  have hdel : 0 < delta L := delta_pos hL
  have hsq : yHat ^ 2 - hatYMin ^ 2 < 0 := by nlinarith [hatYMin_pos]
  rw [GCalPos_mResonance_factor]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (by linarith)) hsq

private lemma GCalPos_mResonance_neg_of_gt {yHat L : ℝ} (hy : hatYMin < yHat) (hL : 0 < L) :
    GCalPos mResonance yHat L < 0 := by
  obtain ⟨_, _, _, hc2, _⟩ := bc_mResonance_bounds
  have hdel : 0 < delta L := delta_pos hL
  have hy0 : 0 < yHat := hatYMin_pos.trans hy
  have hsq : 0 < yHat ^ 2 - hatYMin ^ 2 := by nlinarith [hatYMin_pos]
  rw [GCalPos_mResonance_factor]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) hsq

/-- Negativity `\mathcal{G}_+(0, \hat y; L) < 0` for `0 < \hat y` and `0 < L`. -/
theorem GCalPos_zero_neg {yHat L : ℝ} (hy : 0 < yHat) (hL : 0 < L) :
    GCalPos 0 yHat L < 0 := by
  have ha0 : aEcc 0 = -1 := by dsimp [aEcc]; ring
  have hb0 : bEccPos 0 = 0 := by dsimp [bEccPos, bEcc]; ring
  have hc0 : cEccPos 0 < 0 := by
    have hU0 := U2_00_pos
    have hU1 := U2_10_pos
    have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hterm : 0 < 20 * U2_10 * 3 / (3 * Real.sqrt 3) := by positivity
    dsimp [cEccPos, cEcc]
    rw [show (3 - 2 * (0 : ℝ) - 0 ^ 2) = 3 by norm_num,
      show 8 * U2_00 * (3 * (0 : ℝ) - 1) = -(8 * U2_00) by ring,
      show 1 * (20 * U2_10 * (3 + 0) / (3 * Real.sqrt 3)) * (8 * 0 - 12) =
        -(12 * (20 * U2_10 * 3 / (3 * Real.sqrt 3))) by ring]
    linarith
  have hterm : delta L * (cEccPos 0 * yHat ^ 5) < 0 :=
    mul_neg_of_pos_of_neg (delta_pos hL) (mul_neg_of_neg_of_pos hc0 (pow_pos hy 5))
  have hG : GCalPos 0 yHat L = GCal 1 0 yHat L := rfl
  rw [hG, GCal_eq_delta, ha0]
  change -1 + 2 * delta L * (bEccPos 0 * yHat ^ 3 + cEccPos 0 * yHat ^ 5) < 0
  rw [hb0, zero_mul, zero_add]
  linarith

/-- Positivity `\mathcal{G}_+(\frac{3}{2} m, \hat y; L) > 0` on `\hat y \in (0, 1/2]`,
`L \in (0, L_{\max}]`. -/
theorem GCalPos_three_halves_m_pos {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    0 < GCalPos (3 / 2 * mResonance) yHat L := by
  have hs : 3 / 2 * mResonance ∈ Set.Icc (0.1747725 : ℝ) 0.1747740 :=
    ⟨by linarith [mResonance_bounds.1], by linarith [mResonance_bounds.2]⟩
  have hbc := bc_bounds_at hs (by norm_num) (by norm_num) (r₁ := 2.61990) (r₂ := 2.61991)
    (R₁ := 1.61861) (R₂ := 1.61862) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hU0 : U2_00 = 0.762646 := U2_00_def
  have hU1 : U2_10 = 0.547442 := U2_10_def
  norm_num [hU0, hU1] at hbc
  have ha : 0.550907 < aEcc (3 / 2 * mResonance) := by
    dsimp [aEcc]; nlinarith [hs.1]
  set b := bEccPos (3 / 2 * mResonance)
  set c := cEccPos (3 / 2 * mResonance)
  obtain ⟨hdel_pos, hdel_max⟩ := delta_pos_and_le_deltaMax hL
  obtain ⟨_, hdel_ub⟩ := deltaMax_bounds
  have hmin : b / 8 + c / 32 ≤ b * yHat ^ 3 + c * yHat ^ 5 := by
    have hfac : b * yHat ^ 3 + c * yHat ^ 5 - (b / 8 + c / 32) =
        (yHat - 1 / 2) *
          (b * (yHat ^ 2 + yHat / 2 + 1 / 4) +
            c * (yHat ^ 4 + yHat ^ 3 / 2 + yHat ^ 2 / 4 + yHat / 8 + 1 / 16)) := by ring
    have hq1 : b * (yHat ^ 2 + yHat / 2 + 1 / 4) ≤ 1.784526 * (3 / 4) := by
      have : yHat ^ 2 + yHat / 2 + 1 / 4 ≤ 3 / 4 := by nlinarith [hy.1, hy.2]
      nlinarith [hbc.1, hbc.2.1]
    have hq2 : c * (yHat ^ 4 + yHat ^ 3 / 2 + yHat ^ 2 / 4 + yHat / 8 + 1 / 16) ≤
        -78.79392 * (1 / 16) := by
      have : 0 ≤ yHat ^ 4 + yHat ^ 3 / 2 + yHat ^ 2 / 4 + yHat / 8 := by positivity [hy.1.le]
      nlinarith [hbc.2.2.1, hbc.2.2.2.1]
    have hprod : 0 ≤ (yHat - 1 / 2) *
        (b * (yHat ^ 2 + yHat / 2 + 1 / 4) +
          c * (yHat ^ 4 + yHat ^ 3 / 2 + yHat ^ 2 / 4 + yHat / 8 + 1 / 16)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hy.2]) (by linarith)
    linarith [hfac, hprod]
  have hval_neg : b / 8 + c / 32 < 0 := by linarith [hbc.2.1, hbc.2.2.2.1]
  have h1 : delta L * (b / 8 + c / 32) ≤ delta L * (b * yHat ^ 3 + c * yHat ^ 5) :=
    mul_le_mul_of_nonneg_left hmin hdel_pos.le
  have h2 : 0.1198 * (b / 8 + c / 32) ≤ delta L * (b / 8 + c / 32) :=
    mul_le_mul_of_nonpos_right (hdel_max.trans hdel_ub.le) hval_neg.le
  have hG : GCalPos (3 / 2 * mResonance) yHat L = GCal 1 (3 / 2 * mResonance) yHat L := rfl
  rw [hG, GCal_eq_delta]
  change 0 < aEcc (3 / 2 * mResonance) + 2 * delta L * (b * yHat ^ 3 + c * yHat ^ 5)
  linarith [hbc.1, hbc.2.2.1]

/-- Negativity `\mathcal{G}_-(\frac{2}{5} m, \hat y; L) < 0` on `\hat y \in (0, 1/2]`,
`L \in (0, L_{\max}]`. -/
theorem GCalNeg_two_fifths_m_neg {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    GCalNeg (2 / 5 * mResonance) yHat L < 0 := by
  have hs : 2 / 5 * mResonance ∈ Set.Icc (0.0466060 : ℝ) 0.0466064 :=
    ⟨by linarith [mResonance_bounds.1], by linarith [mResonance_bounds.2]⟩
  have hbc := bc_bounds_at hs (by norm_num) (by norm_num) (r₁ := 2.90461) (r₂ := 2.90462)
    (R₁ := 1.70429) (R₂ := 1.70430) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hU0 : U2_00 = 0.762646 := U2_00_def
  have hU1 : U2_10 = 0.547442 := U2_10_def
  norm_num [hU0, hU1] at hbc
  have ha : aEcc (2 / 5 * mResonance) < -0.616288 := by dsimp [aEcc]; nlinarith [hs.1, hs.2]
  obtain ⟨hdel_pos, hdel_max⟩ := delta_pos_and_le_deltaMax hL
  obtain ⟨_, hdel_ub⟩ := deltaMax_bounds
  have hy3 : 0 ≤ yHat ^ 3 := pow_nonneg hy.1.le 3
  have hy5 : 0 ≤ yHat ^ 5 := pow_nonneg hy.1.le 5
  have hy_cube : yHat ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hy.1.le hy.2 3
  have hy_five : yHat ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ hy.1.le hy.2 5
  have h1 : bEccNeg (2 / 5 * mResonance) * yHat ^ 3 ≤ 0.357837 * (1 / 2 : ℝ) ^ 3 := by
    gcongr; linarith [hbc.2.2.2.2.2.1]
  have h2 : cEccNeg (2 / 5 * mResonance) * yHat ^ 5 ≤ 70.6085 * (1 / 2 : ℝ) ^ 5 := by
    gcongr; linarith [hbc.2.2.2.2.2.2.2]
  have hnonneg : 0 ≤ bEccNeg (2 / 5 * mResonance) * yHat ^ 3 +
      cEccNeg (2 / 5 * mResonance) * yHat ^ 5 :=
    add_nonneg (mul_nonneg (by linarith [hbc.2.2.2.2.1]) hy3)
      (mul_nonneg (by linarith [hbc.2.2.2.2.2.2.1]) hy5)
  have hbc_sum : bEccNeg (2 / 5 * mResonance) * yHat ^ 3 +
      cEccNeg (2 / 5 * mResonance) * yHat ^ 5 ≤ 0.357837 / 8 + 70.6085 / 32 := by linarith
  have hmul : delta L * (bEccNeg (2 / 5 * mResonance) * yHat ^ 3 +
      cEccNeg (2 / 5 * mResonance) * yHat ^ 5) ≤ 0.1198 * (0.357837 / 8 + 70.6085 / 32) :=
    mul_le_mul (hdel_max.trans hdel_ub.le) hbc_sum hnonneg (by norm_num)
  have hG : GCalNeg (2 / 5 * mResonance) yHat L = GCal (-1) (2 / 5 * mResonance) yHat L := rfl
  rw [hG, GCal_eq_delta]
  change aEcc (2 / 5 * mResonance) + 2 * delta L * (bEccNeg (2 / 5 * mResonance) * yHat ^ 3 +
    cEccNeg (2 / 5 * mResonance) * yHat ^ 5) < 0
  linarith

/-- Positivity `\mathcal{G}_-(m, \hat y; L) > 0` for `0 < \hat y` and `0 < L`. -/
theorem GCalNeg_mResonance_pos {yHat L : ℝ} (hy : 0 < yHat) (hL : 0 < L) :
    0 < GCalNeg mResonance yHat L := by
  obtain ⟨_, _, _, _, hb_pos, hc_pos⟩ := bc_mResonance_bounds
  have hdel : 0 < delta L := delta_pos hL
  have hG : GCalNeg mResonance yHat L = GCal (-1) mResonance yHat L := rfl
  rw [hG, GCal_eq_delta, aEcc_mResonance, zero_add]
  change 0 < 2 * delta L * (bEccNeg mResonance * yHat ^ 3 + cEccNeg mResonance * yHat ^ 5)
  positivity

/-- The unique branch `s_+(\hat y; L)` solving `\mathcal{G}_+(s, \hat y; L) = 0` on `[0, 1/2]`. -/
noncomputable def sPosFun (yHat L : ℝ) : ℝ :=
  Classical.epsilon (fun s ↦ s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalPos s yHat L = 0)

/-- The unique branch `s_-(\hat y; L)` solving `\mathcal{G}_-(s, \hat y; L) = 0` on `[0, 1/2]`. -/
noncomputable def sNegFun (yHat L : ℝ) : ℝ :=
  Classical.epsilon (fun s ↦ s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalNeg s yHat L = 0)

private lemma mResonance_three_halves_lt_half : 3 / 2 * mResonance < 1 / 2 := by
  linarith [mResonance_bounds.2]

private lemma exists_root_Ioo_of_signs {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ s ∈ Set.Ioo a b, f s = 0 := by
  have himg := intermediate_value_Icc hab hc (⟨ha.le, hb.le⟩ : (0 : ℝ) ∈ Set.Icc (f a) (f b))
  rcases himg with ⟨s, hs, hfs⟩
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hfs⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma sPosFun_exists {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    ∃ s ∈ Set.Ioo (0 : ℝ) (3 / 2 * mResonance), GCalPos s yHat L = 0 := by
  have hcont : ContinuousOn (fun s ↦ GCalPos s yHat L) (Set.Icc 0 (3 / 2 * mResonance)) :=
    fun s hs ↦ (GCal_hasDerivAt_s (rad_pos_of_Icc
      ⟨hs.1, hs.2.trans mResonance_three_halves_lt_half.le⟩)).continuousAt.continuousWithinAt
  exact exists_root_Ioo_of_signs (by linarith [mResonance_pos]) hcont (GCalPos_zero_neg hy.1 hL.1)
    (GCalPos_three_halves_m_pos hy hL)

private lemma sPosFun_spec {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    sPosFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalPos (sPosFun yHat L) yHat L = 0 := by
  obtain ⟨s, hs, hGs⟩ := sPosFun_exists hy hL
  exact Classical.epsilon_spec
    (⟨s, ⟨hs.1.le, hs.2.le.trans mResonance_three_halves_lt_half.le⟩, hGs⟩ :
      ∃ t, t ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalPos t yHat L = 0)

/-- Equation `\mathcal{G}_+(s_+(\hat y; L), \hat y; L) = 0`. -/
theorem GCalPos_sPosFun {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) : GCalPos (sPosFun yHat L) yHat L = 0 :=
  (sPosFun_spec hy hL).2

/-- Uniqueness of `s_+(\hat y; L)` in `[0, 1/2]` for `\hat y \in (0, 1/2]`,
`L \in (0, L_{\max}]`. -/
theorem sPosFun_eq_iff {s yHat L : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    GCalPos s yHat L = 0 ↔ s = sPosFun yHat L := by
  have hspec := sPosFun_spec hy hL
  exact ⟨fun hG ↦ (GCalPos_strictMonoOn hy.1 hL.1).injOn hs hspec.1 (hG.trans hspec.2.symm),
    by rintro rfl; exact hspec.2⟩

/-- Containment `s_+(\hat y; L) \in (0, \frac{3}{2} m)` on `\hat y \in (0, 1/2]`,
`L \in (0, L_{\max}]`. -/
theorem sPosFun_mem_Ioo {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    sPosFun yHat L ∈ Set.Ioo (0 : ℝ) (3 / 2 * mResonance) := by
  obtain ⟨s, hs, hGs⟩ := sPosFun_exists hy hL
  have hs' : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨hs.1.le, hs.2.le.trans mResonance_three_halves_lt_half.le⟩
  rwa [← (sPosFun_eq_iff hs' hy hL).mp hGs]

/-- Exact value `s_+(\hat y_{\min}; L) = m` for `L \in (0, L_{\max}]`. -/
theorem sPosFun_hatYMin {L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    sPosFun hatYMin L = mResonance := by
  have hy : hatYMin ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos, by linarith [hatYMin_bounds.2]⟩
  have hm : mResonance ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨mResonance_pos.le, by linarith [mResonance_bounds.2]⟩
  exact ((sPosFun_eq_iff hm hy hL).mp (GCalPos_mResonance_hatYMin L)).symm

/-- Containment `s_+(\hat y; L) \in (m, \frac{3}{2} m)` when `\hat y \in (\hat y_{\min}, 1/2]`. -/
theorem sPosFun_mem_Ioo_of_gt {yHat L : ℝ} (hy : yHat ∈ Set.Ioc hatYMin (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    sPosFun yHat L ∈ Set.Ioo mResonance (3 / 2 * mResonance) := by
  have hy' : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos.trans hy.1, hy.2⟩
  have hspec := sPosFun_spec hy' hL
  have hm_mem : mResonance ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨mResonance_pos.le, by linarith [mResonance_bounds.2]⟩
  have hGneg := GCalPos_mResonance_neg_of_gt hy.1 hL.1
  have hlt : mResonance < sPosFun yHat L := by
    by_contra hle; push Not at hle
    have := (GCalPos_strictMonoOn hy'.1 hL.1).monotoneOn hspec.1 hm_mem hle
    linarith [hspec.2]
  exact ⟨hlt, (sPosFun_mem_Ioo hy' hL).2⟩

/-- Containment `s_+(\hat y; L) \in (0, m)` when `\hat y \in (0, \hat y_{\min})`. -/
theorem sPosFun_mem_Ioo_of_lt {yHat L : ℝ} (hy : yHat ∈ Set.Ioo (0 : ℝ) hatYMin)
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    sPosFun yHat L ∈ Set.Ioo (0 : ℝ) mResonance := by
  have hy' : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hy.1, by linarith [hy.2, hatYMin_bounds.2]⟩
  have hspec := sPosFun_spec hy' hL
  have hm_mem : mResonance ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨mResonance_pos.le, by linarith [mResonance_bounds.2]⟩
  have hGpos := GCalPos_mResonance_pos_of_lt hy.1 hy.2 hL.1
  have hlt : sPosFun yHat L < mResonance := by
    by_contra hle; push Not at hle
    have := (GCalPos_strictMonoOn hy'.1 hL.1).monotoneOn hm_mem hspec.1 hle
    linarith [hspec.2]
  exact ⟨(sPosFun_mem_Ioo hy' hL).1, hlt⟩

private lemma sNegFun_exists {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    ∃ s ∈ Set.Ioo (2 / 5 * mResonance) mResonance, GCalNeg s yHat L = 0 := by
  have hcont : ContinuousOn (fun s ↦ GCalNeg s yHat L) (Set.Icc (2 / 5 * mResonance) mResonance) :=
    fun s hs ↦ (GCal_hasDerivAt_s (rad_pos_of_Icc
      ⟨by linarith [mResonance_pos, hs.1],
       by linarith [hs.2, mResonance_bounds.2]⟩)).continuousAt.continuousWithinAt
  exact exists_root_Ioo_of_signs (by linarith [mResonance_pos]) hcont
    (GCalNeg_two_fifths_m_neg hy hL) (GCalNeg_mResonance_pos hy.1 hL.1)

private lemma sNegFun_spec {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    sNegFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalNeg (sNegFun yHat L) yHat L = 0 := by
  obtain ⟨s, hs, hGs⟩ := sNegFun_exists hy hL
  exact Classical.epsilon_spec
    (⟨s, ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2, mResonance_bounds.2]⟩, hGs⟩ :
      ∃ t, t ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalNeg t yHat L = 0)

/-- Equation `\mathcal{G}_-(s_-(\hat y; L), \hat y; L) = 0`. -/
theorem GCalNeg_sNegFun {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) : GCalNeg (sNegFun yHat L) yHat L = 0 :=
  (sNegFun_spec hy hL).2

/-- Uniqueness of `s_-(\hat y; L)` in `[0, 1/2]` for `\hat y \in (0, 1/2]`,
`L \in (0, L_{\max}]`. -/
theorem sNegFun_eq_iff {s yHat L : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    GCalNeg s yHat L = 0 ↔ s = sNegFun yHat L := by
  have hspec := sNegFun_spec hy hL
  exact ⟨fun hG ↦ (GCalNeg_strictMonoOn hy.1 hL.1).injOn hs hspec.1 (hG.trans hspec.2.symm),
    by rintro rfl; exact hspec.2⟩

/-- Containment `s_-(\hat y; L) \in (\frac{2}{5} m, m)` on `\hat y \in (0, 1/2]`,
`L \in (0, L_{\max}]`. -/
theorem sNegFun_mem_Ioo {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    sNegFun yHat L ∈ Set.Ioo (2 / 5 * mResonance) mResonance := by
  obtain ⟨s, hs, hGs⟩ := sNegFun_exists hy hL
  have hs' : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2, mResonance_bounds.2]⟩
  rwa [← (sNegFun_eq_iff hs' hy hL).mp hGs]

private lemma contDiffOn_GCal_uncurry (sgn : ℝ) :
    ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ GCal sgn p.2 p.1.1 p.1.2)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  set S : Set ((ℝ × ℝ) × ℝ) := Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1
  have hfst : ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) S := contDiff_fst.fst.contDiffOn
  have hsnd1 : ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) S :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hs2 : ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ p.2) S := contDiff_snd.contDiffOn
  have hrad : ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ 3 - 2 * p.2 - p.2 ^ 2) S :=
    (contDiffOn_const.sub (contDiffOn_const.mul hs2)).sub (hs2.pow 2)
  have hsq : ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ Real.sqrt (3 - 2 * p.2 - p.2 ^ 2)) S :=
    hrad.sqrt fun p hp ↦ (rad_pos_of_Ioo hp.2).ne'
  have hquot : ContDiffOn ℝ ω
      (fun p : (ℝ × ℝ) × ℝ ↦ 20 * U2_10 * (3 + p.2) / (3 * Real.sqrt (3 - 2 * p.2 - p.2 ^ 2)))
      S :=
    (contDiffOn_const.mul (contDiffOn_const.add hs2)).div (contDiffOn_const.mul hsq)
      fun p hp ↦ mul_ne_zero three_ne_zero (Real.sqrt_ne_zero'.mpr (rad_pos_of_Ioo hp.2))
  have ha : ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ aEcc p.2) S := by
    dsimp [aEcc]
    exact ((contDiffOn_const.mul (hs2.pow 2)).add (contDiffOn_const.mul hs2)).sub contDiffOn_const
  have hb : ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ bEcc sgn p.2) S := by
    dsimp [bEcc]
    exact ((contDiffOn_const.mul hs2).mul (contDiffOn_const.add hs2)).add
      ((contDiffOn_const.mul hquot).mul (hs2.pow 2))
  have hc : ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ cEcc sgn p.2) S := by
    dsimp [cEcc]
    exact (contDiffOn_const.mul ((contDiffOn_const.mul hs2).sub contDiffOn_const)).add
      ((contDiffOn_const.mul hquot).mul ((contDiffOn_const.mul hs2).sub contDiffOn_const))
  have hal : ContDiffOn ℝ ω (fun p : (ℝ × ℝ) × ℝ ↦ alpha p.1.2) S := by
    simp_rw [alpha_def, aOfL_def]; exact ((hsnd1.pow 2).div_const _).div_const _
  dsimp [GCal]
  exact ha.add ((((contDiffOn_const.mul (hal.pow 3)).mul (hsnd1.pow 4)).mul contDiffOn_const).mul
    ((hb.mul (hfst.pow 3)).add (hc.mul (hfst.pow 5))))

private lemma implicit_contDiffAt_omega {sgn yHat₀ L₀ s₀ : ℝ} (hsgn : |sgn| ≤ 1)
    (hy₀ : 0 < yHat₀) (hL₀ : 0 < L₀) (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hG₀ : GCal sgn s₀ yHat₀ L₀ = 0) {f : ℝ → ℝ → ℝ}
    (hf : ∀ yHat L, 0 < yHat → 0 < L → ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      GCal sgn s yHat L = 0 → f yHat L = s) :
    ContDiffAt ℝ ω (Function.uncurry f) (yHat₀, L₀) := by
  set S : Set ((ℝ × ℝ) × ℝ) := Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1
  set G : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ GCal sgn p.2 p.1.1 p.1.2
  have hS : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hu : ((yHat₀, L₀), s₀) ∈ S := ⟨Set.mem_univ _, ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩⟩
  have hcd : ContDiffOn ℝ ω G S := contDiffOn_GCal_uncurry sgn
  have hcd_at : ContDiffAt ℝ ω G ((yHat₀, L₀), s₀) := hcd.contDiffAt (hS.mem_nhds hu)
  have hd_s : HasDerivAt (fun s ↦ G ((yHat₀, L₀), s)) (GCalDerivS sgn s₀ yHat₀ L₀) s₀ :=
    GCal_hasDerivAt_s (rad_pos_of_Icc ⟨hs₀.1.le, hs₀.2.le⟩)
  have hd₀_pos : 0 < GCalDerivS sgn s₀ yHat₀ L₀ :=
    GCalDerivS_pos hsgn ⟨hs₀.1.le, hs₀.2.le⟩ hy₀ hL₀
  have hcomp : HasFDerivAt (fun s : ℝ ↦ G ((yHat₀, L₀), s))
      (fderiv ℝ G ((yHat₀, L₀), s₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) s₀ :=
    (hcd_at.differentiableAt (by simp)).hasFDerivAt.comp s₀
      (hasFDerivAt_prodMk_right (yHat₀, L₀) s₀)
  have hder_eq : ∀ x : ℝ,
      (fderiv ℝ G ((yHat₀, L₀), s₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) x =
        GCalDerivS sgn s₀ yHat₀ L₀ * x := fun x ↦ by
    simpa [mul_comm] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L x) (hcomp.unique hd_s.hasFDerivAt)
  have hi :
      (fderiv ℝ G ((yHat₀, L₀), s₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨{ toFun := fun x ↦ GCalDerivS sgn s₀ yHat₀ L₀ * x
       invFun := fun x ↦ (GCalDerivS sgn s₀ yHat₀ L₀)⁻¹ * x
       map_add' := fun x y ↦ mul_add _ x y
       map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
       left_inv := fun x ↦ by simp [hd₀_pos.ne']
       right_inv := fun x ↦ by simp [hd₀_pos.ne']
       continuous_toFun := by fun_prop
       continuous_invFun := by fun_prop }, ContinuousLinearMap.ext fun x ↦ (hder_eq x).symm⟩
  let hn : (ω : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨U, hU, hp₀U, hψ⟩ := hcd.exists_isOpen_contDiffOn_implicitFunction hS hu hn hi
  set ψ := hcd_at.implicitFunction hn hi
  have hψ_at : ContDiffAt ℝ ω ψ (yHat₀, L₀) := hψ.contDiffAt (hU.mem_nhds hp₀U)
  have hev_s : ∀ᶠ p : ℝ × ℝ in 𝓝 (yHat₀, L₀), ψ p ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝 (ψ (yHat₀, L₀)) := by
      rw [show ψ (yHat₀, L₀) = s₀ from hcd_at.implicitFunction_apply_self hn hi]
      exact isOpen_Ioo.mem_nhds hs₀
    filter_upwards [hψ_at.continuousAt.eventually hmem] with p hp using ⟨hp.1.le, hp.2.le⟩
  have hev_eq : Function.uncurry f =ᶠ[𝓝 (yHat₀, L₀)] ψ := by
    filter_upwards [hcd_at.eventually_apply_implicitFunction hn hi,
      continuousAt_fst.eventually (lt_mem_nhds hy₀),
      continuousAt_snd.eventually (lt_mem_nhds hL₀), hev_s] with p hpG hpy hpL hps
    exact hf p.1 p.2 hpy hpL (ψ p) hps (by change G (p, ψ p) = 0; rw [hpG]; exact hG₀)
  exact hψ_at.congr_of_eventuallyEq hev_eq

private lemma exists_isOpen_contDiffOn_of_forall_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {D : Set E}
    (hD : ∀ x ∈ D, ContDiffAt ℝ ω f x) :
    ∃ U : Set E, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ ω f U :=
  ⟨{x | ContDiffAt ℝ ω f x}, isOpen_iff_mem_nhds.mpr fun _ hx ↦ hx.eventually (by simp), hD,
    fun _ hx ↦ hx.contDiffWithinAt⟩

/-- Real analyticity (`C^\omega`) of `s_+` at every `(\hat y, L) \in (0, 1/2] \times (0, L_{\max}]`.
-/
theorem sPosFun_contDiffAt_omega {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    ContDiffAt ℝ ω (Function.uncurry sPosFun) (yHat, L) := by
  have hs := sPosFun_mem_Ioo hy hL
  refine implicit_contDiffAt_omega (by norm_num) hy.1 hL.1
    ⟨hs.1, hs.2.trans mResonance_three_halves_lt_half⟩ (GCalPos_sPosFun hy hL)
    fun y' L' hy' hL' s hsm hGs ↦ ?_
  have hspec := Classical.epsilon_spec
    (⟨s, hsm, hGs⟩ : ∃ t, t ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalPos t y' L' = 0)
  exact (GCalPos_strictMonoOn hy' hL').injOn hspec.1 hsm (hspec.2.trans hGs.symm)

/-- Real analyticity (`C^\omega`) of `s_-` at every `(\hat y, L) \in (0, 1/2] \times (0, L_{\max}]`.
-/
theorem sNegFun_contDiffAt_omega {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    ContDiffAt ℝ ω (Function.uncurry sNegFun) (yHat, L) := by
  have hs := sNegFun_mem_Ioo hy hL
  refine implicit_contDiffAt_omega (by norm_num) hy.1 hL.1
    ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2, mResonance_bounds.2]⟩
    (GCalNeg_sNegFun hy hL) fun y' L' hy' hL' s hsm hGs ↦ ?_
  have hspec := Classical.epsilon_spec
    (⟨s, hsm, hGs⟩ : ∃ t, t ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalNeg t y' L' = 0)
  exact (GCalNeg_strictMonoOn hy' hL').injOn hspec.1 hsm (hspec.2.trans hGs.symm)

/-- Pointwise analyticity of `s_+` on `(0, 1/2] \times (0, L_{\max}]`. -/
theorem sPosFun_analyticAt {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) : AnalyticAt ℝ (Function.uncurry sPosFun) (yHat, L) :=
  (sPosFun_contDiffAt_omega hy hL).analyticAt

/-- Pointwise analyticity of `s_-` on `(0, 1/2] \times (0, L_{\max}]`. -/
theorem sNegFun_analyticAt {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) : AnalyticAt ℝ (Function.uncurry sNegFun) (yHat, L) :=
  (sNegFun_contDiffAt_omega hy hL).analyticAt

/-- Existence of an open neighborhood of `(0, 1/2] \times (0, L_{\max}]` on which `s_+` is
`C^\omega`. -/
theorem sPosFun_exists_isOpen_contDiffOn :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (0 : ℝ) LMax ⊆ U ∧
      ContDiffOn ℝ ω (Function.uncurry sPosFun) U :=
  exists_isOpen_contDiffOn_of_forall_contDiffAt fun _ hp ↦ sPosFun_contDiffAt_omega hp.1 hp.2

/-- Existence of an open neighborhood of `(0, 1/2] \times (0, L_{\max}]` on which `s_-` is
`C^\omega`. -/
theorem sNegFun_exists_isOpen_contDiffOn :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (0 : ℝ) LMax ⊆ U ∧
      ContDiffOn ℝ ω (Function.uncurry sNegFun) U :=
  exists_isOpen_contDiffOn_of_forall_contDiffAt fun _ hp ↦ sNegFun_contDiffAt_omega hp.1 hp.2

/-! ### Eccentric Fixed-Point Curves (`prop:existencefixedpointselliptic`) -/

/-- Eccentric fixed-point curve `\Gamma_+(y; L) = y s_+(y / L; L)` for `x = 0`. -/
noncomputable def GammaEccPos (y L : ℝ) : ℝ := y * sPosFun (y / L) L

/-- Eccentric fixed-point curve `\Gamma_-(y; L) = y s_-(y / L; L)` for `x = \pi`. -/
noncomputable def GammaEccNeg (y L : ℝ) : ℝ := y * sNegFun (y / L) L

/-- Equivalence between `L(a) \in (0, L_{\max}]` and `a \in (0, a_{\max}]`. -/
lemma LOfA_mem_Ioc_iff {a : ℝ} (ha : 0 < a) :
    LOfA a ∈ Set.Ioc (0 : ℝ) LMax ↔ a ∈ Set.Ioc (0 : ℝ) aMax := by
  rw [LOfA_def, LMax_def]
  constructor
  · rintro ⟨_, h2⟩
    have hsq : Real.sqrt (mu * a) ^ 2 ≤ Real.sqrt (mu * aMax) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (mul_pos mu_pos ha).le, Real.sq_sqrt (mul_pos mu_pos aMax_pos).le] at hsq
    exact ⟨ha, (mul_le_mul_iff_right₀ mu_pos).mp hsq⟩
  · rintro ⟨_, h2⟩
    exact ⟨Real.sqrt_pos.mpr (mul_pos mu_pos ha),
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 mu_pos.le)⟩

/-- Normalized ratio `\Gamma_+(y; L) / (m y) \in (1, 3/2)` on `L \hat y_{\min} < y \le L/2`. -/
theorem GammaEccPos_ratio_mem_Ioo {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (L * hatYMin) (L / 2)) :
    GammaEccPos y L / (mResonance * y) ∈ Set.Ioo (1 : ℝ) (3 / 2) := by
  have hyHat : y / L ∈ Set.Ioc hatYMin (1 / 2) :=
    ⟨(lt_div_iff₀ hL.1).mpr (by linarith [hy.1]), (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  have hy_pos : 0 < y := (mul_pos hL.1 hatYMin_pos).trans hy.1
  have hs := sPosFun_mem_Ioo_of_gt hyHat hL
  have hrat : GammaEccPos y L / (mResonance * y) = sPosFun (y / L) L / mResonance := by
    dsimp [GammaEccPos]; field_simp [hy_pos.ne', mResonance_pos.ne']
  rw [hrat]
  exact ⟨(one_lt_div mResonance_pos).mpr hs.1, (div_lt_iff₀ mResonance_pos).mpr hs.2⟩

/-- Normalized ratio `\Gamma_-(y; L) / (m y) \in (2/5, 1)` on `0 < y \le L/2`. -/
theorem GammaEccNeg_ratio_mem_Ioo {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    GammaEccNeg y L / (mResonance * y) ∈ Set.Ioo (2 / 5 : ℝ) 1 := by
  have hyHat : y / L ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  have hs := sNegFun_mem_Ioo hyHat hL
  have hrat : GammaEccNeg y L / (mResonance * y) = sNegFun (y / L) L / mResonance := by
    dsimp [GammaEccNeg]; field_simp [hy.1.ne', mResonance_pos.ne']
  rw [hrat]
  exact ⟨(lt_div_iff₀ mResonance_pos).mpr hs.1, (div_lt_one mResonance_pos).mpr hs.2⟩

/-- Domain membership `\Gamma_+(y; L) \in (0, y/2)` for `0 < y \le L/2`, `L \in (0, L_{\max}]`. -/
theorem GammaEccPos_mem_Ioo {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    GammaEccPos y L ∈ Set.Ioo (0 : ℝ) (y / 2) := by
  have hyHat : y / L ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  have hs := sPosFun_mem_Ioo hyHat hL
  dsimp [GammaEccPos]
  exact ⟨mul_pos hy.1 hs.1, by nlinarith [hs.2, mResonance_three_halves_lt_half, hy.1]⟩

/-- Domain membership `\Gamma_-(y; L) \in (0, y/2)` for `0 < y \le L/2`, `L \in (0, L_{\max}]`. -/
theorem GammaEccNeg_mem_Ioo {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    GammaEccNeg y L ∈ Set.Ioo (0 : ℝ) (y / 2) := by
  have hyHat : y / L ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  have hs := sNegFun_mem_Ioo hyHat hL
  dsimp [GammaEccNeg]
  have hs_lt : sNegFun (y / L) L < 1 / 2 := hs.2.trans (by linarith [mResonance_bounds.2])
  exact ⟨mul_pos hy.1 (by linarith [mResonance_pos, hs.1]), by nlinarith [hy.1]⟩

/-- Exact solution `\mathcal{F}_+(y, \Gamma_+(y; L); L) = 0`. -/
theorem FCalPos_GammaEccPos {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) : FCalPos y (GammaEccPos y L) L = 0 := by
  have hyHat : y / L ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  rw [FCalPos, FCal_eq_zero_iff_GCal hL.1 hy.1 (GammaEccPos_mem_Ioo hL hy)]
  have hdiv : GammaEccPos y L / y = sPosFun (y / L) L := by
    dsimp [GammaEccPos]; exact mul_div_cancel_left₀ _ hy.1.ne'
  rw [hdiv]; exact GCalPos_sPosFun hyHat hL

/-- Exact solution `\mathcal{F}_-(y, \Gamma_-(y; L); L) = 0`. -/
theorem FCalNeg_GammaEccNeg {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) : FCalNeg y (GammaEccNeg y L) L = 0 := by
  have hyHat : y / L ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  rw [FCalNeg, FCal_eq_zero_iff_GCal hL.1 hy.1 (GammaEccNeg_mem_Ioo hL hy)]
  have hdiv : GammaEccNeg y L / y = sNegFun (y / L) L := by
    dsimp [GammaEccNeg]; exact mul_div_cancel_left₀ _ hy.1.ne'
  rw [hdiv]; exact GCalNeg_sNegFun hyHat hL

/-- Uniqueness of `\Gamma_+(y; L)` as a solution of `\mathcal{F}_+(y, \Gamma; L) = 0` in
`\Gamma \in (0, y/2)`. -/
theorem FCalPos_eq_zero_iff {y Γ L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) :
    FCalPos y Γ L = 0 ↔ Γ = GammaEccPos y L := by
  have hyHat : y / L ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  have hs : Γ / y ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨(div_pos hΓ.1 hy.1).le, (div_le_iff₀ hy.1).mpr (by linarith [hΓ.2])⟩
  rw [FCalPos, FCal_eq_zero_iff_GCal hL.1 hy.1 hΓ]
  change GCalPos (Γ / y) (y / L) L = 0 ↔ Γ = y * sPosFun (y / L) L
  rw [sPosFun_eq_iff hs hyHat hL, div_eq_iff hy.1.ne', mul_comm]

/-- Uniqueness of `\Gamma_-(y; L)` as a solution of `\mathcal{F}_-(y, \Gamma; L) = 0` in
`\Gamma \in (0, y/2)`. -/
theorem FCalNeg_eq_zero_iff {y Γ L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) :
    FCalNeg y Γ L = 0 ↔ Γ = GammaEccNeg y L := by
  have hyHat : y / L ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  have hs : Γ / y ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨(div_pos hΓ.1 hy.1).le, (div_le_iff₀ hy.1).mpr (by linarith [hΓ.2])⟩
  rw [FCalNeg, FCal_eq_zero_iff_GCal hL.1 hy.1 hΓ]
  change GCalNeg (Γ / y) (y / L) L = 0 ↔ Γ = y * sNegFun (y / L) L
  rw [sNegFun_eq_iff hs hyHat hL, div_eq_iff hy.1.ne', mul_comm]

/-- Exact derivative of `\Gamma \mapsto \mathcal{F}_{\mathrm{sgn}}(y, \Gamma; L)` on `(0, y/2)`. -/
theorem FCal_hasDerivAt_Gamma {sgn y Γ L : ℝ} (hL : 0 < L) (hy : 0 < y)
    (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) :
    HasDerivAt (fun G ↦ FCal sgn y G L) (-6 * L * y * GCalDerivS sgn (Γ / y) (y / L) L) Γ := by
  have hev : ∀ᶠ G in 𝓝 Γ, FCal sgn y G L = -6 * L * y ^ 2 * GCal sgn (G / y) (y / L) L := by
    filter_upwards [isOpen_Ioo.mem_nhds hΓ] with G hG
    have hG_s : G / y ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨(div_pos hG.1 hy).le, (div_le_iff₀ hy).mpr (by linarith [hG.2])⟩
    have hsc := FCal_scaling_eq (sgn := sgn) (div_pos hy hL) hL hG_s
    have h1 : L * (y / L) = y := mul_div_cancel₀ y hL.ne'
    have h2 : y * (G / y) = G := mul_div_cancel₀ G hy.ne'
    have h3 : -6 * L ^ 3 * (y / L) ^ 2 = -6 * L * y ^ 2 := by field_simp [hL.ne']
    rw [h1, h2, h3] at hsc; exact hsc
  have hG_s : Γ / y ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨(div_pos hΓ.1 hy).le, (div_le_iff₀ hy).mpr (by linarith [hΓ.2])⟩
  have hdg := GCal_hasDerivAt_s (sgn := sgn) (yHat := y / L) (L := L) (rad_pos_of_Icc hG_s)
  have hdiv : HasDerivAt (fun G : ℝ ↦ G / y) (1 / y) Γ :=
    (hasDerivAt_id' Γ).div_const y |>.congr_deriv (by ring)
  refine ((hdg.comp Γ hdiv).const_mul (-6 * L * y ^ 2)).congr_of_eventuallyEq hev |>.congr_deriv ?_
  field_simp [hy.ne']

/-- Strictly negative derivative `\partial_\Gamma \mathcal{F}_{\mathrm{sgn}}(y, \Gamma; L) < 0` on
`\Gamma \in (0, y/2)` for `|\mathrm{sgn}| \le 1`. -/
theorem FCal_deriv_Gamma_neg {sgn y Γ L : ℝ} (hsgn : |sgn| ≤ 1) (hL : 0 < L) (hy : 0 < y)
    (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) :
    ∃ dF < 0, HasDerivAt (fun G ↦ FCal sgn y G L) dF Γ := by
  have hG_s : Γ / y ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨(div_pos hΓ.1 hy).le, (div_le_iff₀ hy).mpr (by linarith [hΓ.2])⟩
  have hpos : 0 < GCalDerivS sgn (Γ / y) (y / L) L := GCalDerivS_pos hsgn hG_s (div_pos hy hL) hL
  exact ⟨-6 * L * y * GCalDerivS sgn (Γ / y) (y / L) L, by nlinarith [mul_pos hL hy],
    FCal_hasDerivAt_Gamma hL hy hΓ⟩

private lemma GammaEcc_contDiffAt_omega {f : ℝ → ℝ → ℝ} {y L : ℝ} (hL : 0 < L)
    (hf : ContDiffAt ℝ ω (Function.uncurry f) (y / L, L)) :
    ContDiffAt ℝ ω (Function.uncurry fun y' L' ↦ y' * f (y' / L') L') (y, L) := by
  have hdiv : ContDiffAt ℝ ω (fun p : ℝ × ℝ ↦ (p.1 / p.2, p.2)) (y, L) :=
    (contDiffAt_fst.div contDiffAt_snd hL.ne').prodMk contDiffAt_snd
  have hcomp : ContDiffAt ℝ ω ((Function.uncurry f) ∘ fun p : ℝ × ℝ ↦ (p.1 / p.2, p.2)) (y, L) :=
    hf.comp (y, L) hdiv
  exact contDiffAt_fst.mul hcomp

/-- Real analyticity (`C^\omega`) of `\Gamma_+` at `(y, L)` with `0 < y \le L/2`,
`0 < L \le L_{\max}`. -/
theorem GammaEccPos_contDiffAt_omega {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    ContDiffAt ℝ ω (Function.uncurry GammaEccPos) (y, L) :=
  GammaEcc_contDiffAt_omega hL.1
    (sPosFun_contDiffAt_omega ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩ hL)

/-- Real analyticity (`C^\omega`) of `\Gamma_-` at `(y, L)` with `0 < y \le L/2`,
`0 < L \le L_{\max}`. -/
theorem GammaEccNeg_contDiffAt_omega {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    ContDiffAt ℝ ω (Function.uncurry GammaEccNeg) (y, L) :=
  GammaEcc_contDiffAt_omega hL.1
    (sNegFun_contDiffAt_omega ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩ hL)

/-- Pointwise analyticity of `\Gamma_+` on `0 < y \le L/2`, `0 < L \le L_{\max}`. -/
theorem GammaEccPos_analyticAt {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    AnalyticAt ℝ (Function.uncurry GammaEccPos) (y, L) :=
  (GammaEccPos_contDiffAt_omega hL hy).analyticAt

/-- Pointwise analyticity of `\Gamma_-` on `0 < y \le L/2`, `0 < L \le L_{\max}`. -/
theorem GammaEccNeg_analyticAt {y L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    AnalyticAt ℝ (Function.uncurry GammaEccNeg) (y, L) :=
  (GammaEccNeg_contDiffAt_omega hL hy).analyticAt

/-- Existence, uniqueness, monotonicity in `\Gamma`, and real analyticity of the eccentric
fixed-point branches `\Gamma_\pm(y; L)` for `0 < a \le a_{\max}` and `L \hat y_{\min} < y \le L/2`.
-/
theorem existence_fixed_points_elliptic {a y : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) aMax)
    (hy : y ∈ Set.Ioc (LOfA a * hatYMin) (LOfA a / 2)) :
    let L := LOfA a
    GammaEccPos y L / (mResonance * y) ∈ Set.Ioo (1 : ℝ) (3 / 2) ∧
      GammaEccNeg y L / (mResonance * y) ∈ Set.Ioo (2 / 5 : ℝ) 1 ∧
      FCalPos y (GammaEccPos y L) L = 0 ∧
      FCalNeg y (GammaEccNeg y L) L = 0 ∧
      (∀ Γ ∈ Set.Ioo (0 : ℝ) (y / 2), FCalPos y Γ L = 0 ↔ Γ = GammaEccPos y L) ∧
      (∀ Γ ∈ Set.Ioo (0 : ℝ) (y / 2), FCalNeg y Γ L = 0 ↔ Γ = GammaEccNeg y L) ∧
      (∀ Γ ∈ Set.Ioo (0 : ℝ) (y / 2), ∃ dFp < 0, HasDerivAt (fun G ↦ FCalPos y G L) dFp Γ) ∧
      (∀ Γ ∈ Set.Ioo (0 : ℝ) (y / 2), ∃ dFn < 0, HasDerivAt (fun G ↦ FCalNeg y G L) dFn Γ) ∧
      ContDiffAt ℝ ω (Function.uncurry GammaEccPos) (y, L) ∧
      ContDiffAt ℝ ω (Function.uncurry GammaEccNeg) (y, L) := by
  intro L
  have hL : L ∈ Set.Ioc (0 : ℝ) LMax := (LOfA_mem_Ioc_iff ha.1).mpr ha
  have hy' : y ∈ Set.Ioc (0 : ℝ) (L / 2) := ⟨(mul_pos hL.1 hatYMin_pos).trans hy.1, hy.2⟩
  exact ⟨GammaEccPos_ratio_mem_Ioo hL hy, GammaEccNeg_ratio_mem_Ioo hL hy',
    FCalPos_GammaEccPos hL hy', FCalNeg_GammaEccNeg hL hy',
    fun Γ hΓ ↦ FCalPos_eq_zero_iff hL hy' hΓ, fun Γ hΓ ↦ FCalNeg_eq_zero_iff hL hy' hΓ,
    fun Γ hΓ ↦ FCal_deriv_Gamma_neg (by norm_num) hL.1 hy'.1 hΓ,
    fun Γ hΓ ↦ FCal_deriv_Gamma_neg (by norm_num) hL.1 hy'.1 hΓ,
    GammaEccPos_contDiffAt_omega hL hy', GammaEccNeg_contDiffAt_omega hL hy'⟩

/-- Bundled statement of Lemma `\ref{lem:bcposneg}`: strict monotonicity of `\mathbf{a}`,
`\mathbf{b}_\pm`, `\mathbf{c}_\pm` on `[0, 1/2]`, positivity of `\partial_s \mathcal{G}_\pm`,
and sign of `\mathbf{a}` relative to `m`. -/
theorem lem_bcposneg :
    StrictMonoOn aEcc (Set.Icc (0 : ℝ) (1 / 2)) ∧
      StrictMonoOn bEccPos (Set.Icc (0 : ℝ) (1 / 2)) ∧
      StrictMonoOn bEccNeg (Set.Icc (0 : ℝ) (1 / 2)) ∧
      StrictMonoOn cEccPos (Set.Icc (0 : ℝ) (1 / 2)) ∧
      StrictMonoOn cEccNeg (Set.Icc (0 : ℝ) (1 / 2)) ∧
      (∀ {s yHat L : ℝ}, s ∈ Set.Icc (0 : ℝ) (1 / 2) → 0 < yHat → 0 < L →
        0 < GCalDerivS 1 s yHat L ∧ 0 < GCalDerivS (-1) s yHat L) ∧
      aEcc mResonance = 0 ∧
      (∀ {s : ℝ}, s ∈ Set.Ico (0 : ℝ) mResonance → aEcc s < 0) ∧
      (∀ {s : ℝ}, mResonance < s → 0 < aEcc s) :=
  ⟨aEcc_strictMonoOn, bEccPos_strictMonoOn, bEccNeg_strictMonoOn,
    cEccPos_strictMonoOn, cEccNeg_strictMonoOn,
    fun {_ _ _} hs hy hL ↦ ⟨GCalDerivS_pos (by norm_num) hs hy hL,
      GCalDerivS_pos (by norm_num) hs hy hL⟩,
    aEcc_mResonance, fun {_} hs ↦ aEcc_neg_of_lt hs.1 hs.2, fun {_} hs ↦ aEcc_pos_of_gt hs⟩

/-- Bundled statement of Lemma `\ref{lem:existencefixedpointsG}`: exact root at `\hat{y}_{\min}`,
existence, uniqueness, analyticity, and range bounds for `s_+(\hat{y}; L)` and `s_-(\hat{y}; L)`
on `\hat{y} \in (0, 1/2]` and `L \in (0, L_{\max}]`. -/
theorem lem_existencefixedpointsG {L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    GCalPos mResonance hatYMin L = 0 ∧
      (∀ yHat ∈ Set.Ioc (0 : ℝ) (1 / 2),
        sPosFun yHat L ∈ Set.Ioo (0 : ℝ) (3 / 2 * mResonance) ∧
          GCalPos (sPosFun yHat L) yHat L = 0 ∧
          (∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), GCalPos s yHat L = 0 ↔ s = sPosFun yHat L) ∧
          ContDiffAt ℝ ω (Function.uncurry sPosFun) (yHat, L) ∧
          AnalyticAt ℝ (Function.uncurry sPosFun) (yHat, L) ∧
          (hatYMin < yHat → sPosFun yHat L ∈ Set.Ioo mResonance (3 / 2 * mResonance)) ∧
          (yHat < hatYMin → sPosFun yHat L ∈ Set.Ioo (0 : ℝ) mResonance)) ∧
      (∀ yHat ∈ Set.Ioc (0 : ℝ) (1 / 2),
        sNegFun yHat L ∈ Set.Ioo (2 / 5 * mResonance) mResonance ∧
          GCalNeg (sNegFun yHat L) yHat L = 0 ∧
          (∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), GCalNeg s yHat L = 0 ↔ s = sNegFun yHat L) ∧
          ContDiffAt ℝ ω (Function.uncurry sNegFun) (yHat, L) ∧
          AnalyticAt ℝ (Function.uncurry sNegFun) (yHat, L)) := by
  refine ⟨GCalPos_mResonance_hatYMin L, fun yHat hy ↦ ?_, fun yHat hy ↦ ?_⟩
  · exact ⟨sPosFun_mem_Ioo hy hL, GCalPos_sPosFun hy hL, fun s hs ↦ sPosFun_eq_iff hs hy hL,
      sPosFun_contDiffAt_omega hy hL, sPosFun_analyticAt hy hL,
      fun hgt ↦ sPosFun_mem_Ioo_of_gt ⟨hgt, hy.2⟩ hL,
      fun hlt ↦ sPosFun_mem_Ioo_of_lt ⟨hy.1, hlt⟩ hL⟩
  · exact ⟨sNegFun_mem_Ioo hy hL, GCalNeg_sNegFun hy hL, fun s hs ↦ sNegFun_eq_iff hs hy hL,
      sNegFun_contDiffAt_omega hy hL, sNegFun_analyticAt hy hL⟩

/-! ### Equational `*_def` Lemmas -/

lemma FCal_def (sgn y Γ L : ℝ) :
    FCal sgn y Γ L =
      B0 L y Γ + (alpha L) ^ 3 * B1 L y Γ +
        sgn * (alpha L) ^ 3 * (calB1 L y Γ / Real.sqrt (P1 y Γ)) := rfl

lemma FCalPos_def (y Γ L : ℝ) : FCalPos y Γ L = FCal 1 y Γ L := rfl
lemma FCalNeg_def (y Γ L : ℝ) : FCalNeg y Γ L = FCal (-1) y Γ L := rfl
lemma aEcc_def (s : ℝ) : aEcc s = 5 * s ^ 2 + 8 * s - 1 := rfl

lemma bEcc_def (sgn s : ℝ) :
    bEcc sgn s =
      10 * U2_00 * s * (1 + s) +
        sgn * (20 * U2_10 * (3 + s) / (3 * Real.sqrt (3 - 2 * s - s ^ 2))) * s ^ 2 := rfl

lemma bEccPos_def (s : ℝ) : bEccPos s = bEcc 1 s := rfl
lemma bEccNeg_def (s : ℝ) : bEccNeg s = bEcc (-1) s := rfl

lemma cEcc_def (sgn s : ℝ) :
    cEcc sgn s =
      8 * U2_00 * (3 * s - 1) +
        sgn * (20 * U2_10 * (3 + s) / (3 * Real.sqrt (3 - 2 * s - s ^ 2))) * (8 * s - 12) := rfl

lemma cEccPos_def (s : ℝ) : cEccPos s = cEcc 1 s := rfl
lemma cEccNeg_def (s : ℝ) : cEccNeg s = cEcc (-1) s := rfl

lemma GCal_def (sgn s yHat L : ℝ) :
    GCal sgn s yHat L =
      aEcc s + 2 * (alpha L) ^ 3 * L ^ 4 * rho * (bEcc sgn s * yHat ^ 3 + cEcc sgn s * yHat ^ 5) :=
  rfl

lemma GCalPos_def (s yHat L : ℝ) : GCalPos s yHat L = GCal 1 s yHat L := rfl
lemma GCalNeg_def (s yHat L : ℝ) : GCalNeg s yHat L = GCal (-1) s yHat L := rfl
lemma aEccDeriv_def (s : ℝ) : aEccDeriv s = 10 * s + 8 := rfl

lemma bEccDeriv_def (sgn s : ℝ) :
    bEccDeriv sgn s =
      10 * U2_00 * (1 + 2 * s) +
        sgn * 20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
          (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2)) := rfl

lemma cEccDeriv_def (sgn s : ℝ) :
    cEccDeriv sgn s =
      24 * U2_00 -
        sgn * 20 * U2_10 * (8 * s ^ 2) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) := rfl

lemma GCalDerivS_def (sgn s yHat L : ℝ) :
    GCalDerivS sgn s yHat L =
      aEccDeriv s +
        2 * (alpha L) ^ 3 * L ^ 4 * rho *
          (bEccDeriv sgn s * yHat ^ 3 + cEccDeriv sgn s * yHat ^ 5) := rfl

lemma hatYMin_def : hatYMin = Real.sqrt (-(bEccPos mResonance) / (cEccPos mResonance)) := rfl

lemma sPosFun_def (yHat L : ℝ) :
    sPosFun yHat L =
      Classical.epsilon (fun s ↦ s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalPos s yHat L = 0) := rfl

lemma sNegFun_def (yHat L : ℝ) :
    sNegFun yHat L =
      Classical.epsilon (fun s ↦ s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ GCalNeg s yHat L = 0) := rfl

lemma GammaEccPos_def (y L : ℝ) : GammaEccPos y L = y * sPosFun (y / L) L := rfl
lemma GammaEccNeg_def (y L : ℝ) : GammaEccNeg y L = y * sNegFun (y / L) L := rfl

end Papers.arxiv_2405_14593

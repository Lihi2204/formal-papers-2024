module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_08653.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort

/-!
# Acrobot Constrained Dynamics, Global Flow, Nominal Energy, and Poincaré Crossings

Formalizes the proposed arctangent virtual nonholonomic constraint, reduced constrained vector
field and global flow on $\mathbb{S}^1 \times \mathbb{R}$, nominal pendulum energy conservation
at $I = 0$, Poincaré sections $\mathcal{P}_o$ and $\mathcal{P}_r$, discrete crossing energy
gain/loss predicates, and the rotation drift integral $S(r)$ from Sections 4 and 7 of
Moran-MacDonald, Maggiore, and Wang (`arXiv:2410.08653v1`).

## Main declarations

* `abs_mul_arctan_lt_of_le`, `acrobotConstraintF`, `acrobotGTrue`,
  `acrobotConstrainedFieldLift`, `acrobotConstrainedFieldLift_eq_fullField`:
  proposed arctangent VNHC (`eqn:acrobot-constraint`), actuated momentum $g(q_u, p_u)$, and
  reduced vector field (`eqn:acrobot-constrained-dynamics`).
* `existsUnique_acrobotSolLift`, `acrobotSolLift`, `acrobotSol`:
  global two-sided smooth flow $x(t, x_0)$ on $\mathbb{R} \times \mathbb{R}$ and
  $\mathbb{S}^1 \times \mathbb{R}$.
* `nominalEnergy`, `nominalEnergyLift`, `nominalEnergy_acrobotSol_I_zero`, `Rbar`,
  `energyLevel`, `energyLt`, `energyLe`, `energyGt`, `energyGe`, `energyBand`:
  nominal mechanical energy (`eqn:nominal-energy`), first-integral conservation when $I = 0$,
  critical separatrix energy $\bar{R} = 6 m g l$, and energy level/band sets (`eq:E_sets`).
* `poincareOsc`, `poincareRot`, `stateNorm`, `IsDiscreteCrossings`, `CrossingsGainEnergy`,
  `CrossingsLoseEnergy`, `IsOscillationOver`, `OscillationGainsEnergy`,
  `OscillationLosesEnergy`, `IsRotationOver`, `RotationGainsEnergy`, `RotationLosesEnergy`:
  Poincaré sections and discrete crossing energy gain/loss definitions (Section 4.1).
* `bIntegrand`, `SIntegral`: rotation drift integrand $b(r, \theta)$ and integral $S(r)$.

## Source correspondence

* `main.tex`:
  - `\label{eqn:acrobot-constraint}`, `\label{eqn:acrobot-constrained-dynamics}`:
    `acrobotConstraintF`, `acrobotGTrue`, `acrobotConstrainedFieldLift`, `acrobotSol`.
  - `\label{eqn:nominal-energy}`, `\label{eq:E_sets}`: `nominalEnergy`, `Rbar`, `energyLevel`,
    `energyLt`, `energyLe`, `energyGt`, `energyGe`, `energyBand`,
    `nominalEnergy_acrobotSol_I_zero`.
  - `\label{sec:energy-inject-diss}`: `poincareOsc`, `poincareRot`, `OscillationGainsEnergy`,
    `OscillationLosesEnergy`, `RotationGainsEnergy`, `RotationLosesEnergy`, `bIntegrand`,
    `SIntegral`.

## Formalization Notes

In `main.tex:761-764`, the unnumbered display for $g(q_u, p_u)$ omits a factor of $m l^2$ in
both terms relative to Theorem 3 (`eqn:g-qpu`), whereas the constrained dynamics in eq. (14)
(`eqn:acrobot-constrained-dynamics`) use the exact formula `acrobotGTrue` from `eqn:g-qpu`
(`acrobotConstrainedFieldLift_eq_fullField`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter MeasureTheory Metric Set
open scoped ContDiff Matrix Topology

local instance instConstrainedTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Proposed Arctangent VNHC and Constrained Vector Field -/

/-- When $0 < \bar{q}_a \le 2 Q_a / \pi$, the leg angle satisfies
$|\bar{q}_a \arctan(I p_u)| < Q_a$. -/
theorem abs_mul_arctan_lt_of_le (Qa qBar I p_u : ℝ) (hqBar_pos : 0 < qBar)
    (hqBar_le : qBar ≤ 2 * Qa / Real.pi) : |qBar * Real.arctan (I * p_u)| < Qa := by
  have h1 : |Real.arctan (I * p_u)| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  rw [abs_mul, abs_of_pos hqBar_pos]
  calc
    qBar * |Real.arctan (I * p_u)| < qBar * (Real.pi / 2) := mul_lt_mul_of_pos_left h1 hqBar_pos
    _ ≤ (2 * Qa / Real.pi) * (Real.pi / 2) := mul_le_mul_of_nonneg_right hqBar_le (by positivity)
    _ = Qa := by field_simp [Real.pi_ne_zero]

/-- Proposed acrobot VNHC angle function $f(p_u) = \bar{q}_a \arctan(I p_u)$
(`eqn:acrobot-constraint`). -/
noncomputable def acrobotConstraintF (qBar I p_u : ℝ) : ℝ :=
  qBar * Real.arctan (I * p_u)

theorem acrobotConstraintF_def :
    acrobotConstraintF = fun qBar I p_u ↦ qBar * Real.arctan (I * p_u) := by
  rfl

@[simp]
theorem acrobotConstraintF_apply (qBar I p_u : ℝ) :
    acrobotConstraintF qBar I p_u = qBar * Real.arctan (I * p_u) := by
  rfl

theorem abs_acrobotConstraintF_lt_pi {qBar : ℝ} (hqBar_pos : 0 < qBar) (hqBar_lt : qBar < 2)
    (I p_u : ℝ) : |acrobotConstraintF qBar I p_u| < Real.pi :=
  abs_mul_arctan_lt_of_le Real.pi qBar I p_u hqBar_pos
    (by rw [mul_div_cancel_right₀ 2 Real.pi_ne_zero]; exact hqBar_lt.le)

theorem contDiff_acrobotConstraintF (qBar I : ℝ) :
    ContDiff ℝ ∞ (acrobotConstraintF qBar I) := by
  have hid : ContDiff ℝ ∞ (fun p_u : ℝ ↦ I * p_u) := contDiff_const.mul contDiff_id
  exact contDiff_const.mul hid.arctan

/-- Exact constrained actuated momentum $p_a = g(q_u, p_u)$ determined by `eqn:g-qpu`. -/
noncomputable def acrobotGTrue (P : Acrobot) (qBar I q_u p_u : ℝ) : ℝ :=
  let q_a := acrobotConstraintF qBar I p_u
  let c_a := Real.cos q_a
  (1 + c_a) * p_u / (3 + 2 * c_a) -
    P.m ^ 2 * P.g * P.l ^ 3 * qBar * I * (2 - c_a ^ 2) *
      (2 * Real.sin q_u + Real.sin (q_u + q_a)) / ((3 + 2 * c_a) * (1 + I ^ 2 * p_u ^ 2))

theorem acrobotGTrue_def :
    acrobotGTrue = fun P qBar I q_u p_u ↦
      let q_a := acrobotConstraintF qBar I p_u
      let c_a := Real.cos q_a
      (1 + c_a) * p_u / (3 + 2 * c_a) -
        P.m ^ 2 * P.g * P.l ^ 3 * qBar * I * (2 - c_a ^ 2) *
          (2 * Real.sin q_u + Real.sin (q_u + q_a)) /
          ((3 + 2 * c_a) * (1 + I ^ 2 * p_u ^ 2)) := by
  rfl

@[simp]
theorem acrobotGTrue_apply (P : Acrobot) (qBar I q_u p_u : ℝ) :
    acrobotGTrue P qBar I q_u p_u =
      (let q_a := acrobotConstraintF qBar I p_u
      let c_a := Real.cos q_a
      (1 + c_a) * p_u / (3 + 2 * c_a) -
        P.m ^ 2 * P.g * P.l ^ 3 * qBar * I * (2 - c_a ^ 2) *
          (2 * Real.sin q_u + Real.sin (q_u + q_a)) /
          ((3 + 2 * c_a) * (1 + I ^ 2 * p_u ^ 2))) := by
  rfl

/-- Lifted constrained dynamics vector field $(\dot{q}_u, \dot{p}_u)$ on $\mathbb{R} \times
\mathbb{R}$ (`eqn:acrobot-constrained-dynamics`). -/
noncomputable def acrobotConstrainedFieldLift (P : Acrobot) (qBar I : ℝ)
    (x : ℝ × ℝ) : ℝ × ℝ :=
  let q_a := acrobotConstraintF qBar I x.2
  let c_a := Real.cos q_a
  let s_ua := 2 * Real.sin x.1 + Real.sin (x.1 + q_a)
  ( ((1 + I ^ 2 * x.2 ^ 2) * x.2 + P.m ^ 2 * P.g * P.l ^ 3 * qBar * I * s_ua * (1 + c_a)) /
      (P.m * P.l ^ 2 * (1 + I ^ 2 * x.2 ^ 2) * (3 + 2 * c_a)),
    -P.m * P.g * P.l * s_ua )

theorem acrobotConstrainedFieldLift_def :
    acrobotConstrainedFieldLift = fun P qBar I x ↦
      let q_a := acrobotConstraintF qBar I x.2
      let c_a := Real.cos q_a
      let s_ua := 2 * Real.sin x.1 + Real.sin (x.1 + q_a)
      ( ((1 + I ^ 2 * x.2 ^ 2) * x.2 + P.m ^ 2 * P.g * P.l ^ 3 * qBar * I * s_ua * (1 + c_a)) /
          (P.m * P.l ^ 2 * (1 + I ^ 2 * x.2 ^ 2) * (3 + 2 * c_a)),
        -P.m * P.g * P.l * s_ua ) := by
  rfl

@[simp]
theorem acrobotConstrainedFieldLift_apply (P : Acrobot) (qBar I : ℝ) (x : ℝ × ℝ) :
    acrobotConstrainedFieldLift P qBar I x =
      (let q_a := acrobotConstraintF qBar I x.2
      let c_a := Real.cos q_a
      let s_ua := 2 * Real.sin x.1 + Real.sin (x.1 + q_a)
      ( ((1 + I ^ 2 * x.2 ^ 2) * x.2 + P.m ^ 2 * P.g * P.l ^ 3 * qBar * I * s_ua * (1 + c_a)) /
          (P.m * P.l ^ 2 * (1 + I ^ 2 * x.2 ^ 2) * (3 + 2 * c_a)),
        -P.m * P.g * P.l * s_ua )) := by
  rfl

/-- Evaluating the full acrobot dynamics at $q_a = \bar{q}_a \arctan(I p_u)$ and
$p_a = \mathrm{acrobotGTrue}$ reproduces the reduced dynamics `acrobotConstrainedFieldLift`. -/
theorem acrobotConstrainedFieldLift_eq_fullField (P : Acrobot) (qBar I : ℝ) (x : ℝ × ℝ) :
    let q_a := acrobotConstraintF qBar I x.2
    let p : Fin 2 → ℝ := ![x.2, acrobotGTrue P qBar I x.1 x.2]
    (acrobotFullField P 0 (x.1, q_a) p).1.1 = (acrobotConstrainedFieldLift P qBar I x).1 ∧
      (acrobotFullField P 0 (x.1, q_a) p).2 0 = (acrobotConstrainedFieldLift P qBar I x).2 := by
  dsimp only
  rw [acrobotFullField_apply, acrobotConstrainedFieldLift_apply, acrobotGTrue_apply]
  dsimp only
  rw [acrobotInertiaInv_apply, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, angleCos_coe]
  have hm := P.hm.ne'; have hl := P.hl.ne'
  have hc3 : 3 + 2 * Real.cos (acrobotConstraintF qBar I x.2) ≠ 0 := by
    linarith [Real.neg_one_le_cos (acrobotConstraintF qBar I x.2)]
  have hi : 1 + I ^ 2 * x.2 ^ 2 ≠ 0 := by positivity
  have hd : 2 - Real.cos (acrobotConstraintF qBar I x.2) ^ 2 ≠ 0 := by
    linarith [Real.cos_sq_le_one (acrobotConstraintF qBar I x.2)]
  refine ⟨?_, trivial⟩
  field_simp [hm, hl, hc3, hi, hd]
  ring

theorem acrobotConstrainedFieldLift_I_zero (P : Acrobot) (qBar : ℝ) (x : ℝ × ℝ) :
    acrobotConstrainedFieldLift P qBar 0 x =
      (x.2 / (5 * P.m * P.l ^ 2), -3 * P.m * P.g * P.l * Real.sin x.1) := by
  simp only [acrobotConstrainedFieldLift_apply, acrobotConstraintF_apply, zero_mul,
    Real.arctan_zero, mul_zero, Real.cos_zero, add_zero, sq, one_mul, mul_one]
  ext <;> ring

theorem contDiff_acrobotConstrainedFieldLift (P : Acrobot) (qBar I : ℝ) :
    ContDiff ℝ ∞ (acrobotConstrainedFieldLift P qBar I) := by
  have hq : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ x.1) := contDiff_fst
  have hp : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ x.2) := contDiff_snd
  have hqa : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ acrobotConstraintF qBar I x.2) :=
    (contDiff_acrobotConstraintF qBar I).comp hp
  have hca : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ Real.cos (acrobotConstraintF qBar I x.2)) := hqa.cos
  have hsua : ContDiff ℝ ∞
      (fun x : ℝ × ℝ ↦ 2 * Real.sin x.1 + Real.sin (x.1 + acrobotConstraintF qBar I x.2)) :=
    ((contDiff_const (c := (2 : ℝ))).mul hq.sin).add ((hq.add hqa).sin)
  have hIp : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ 1 + I ^ 2 * x.2 ^ 2) :=
    (contDiff_const (c := (1 : ℝ))).add ((contDiff_const (c := I ^ 2)).mul (hp.pow 2))
  have hnum1 : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦
      (1 + I ^ 2 * x.2 ^ 2) * x.2 + P.m ^ 2 * P.g * P.l ^ 3 * qBar * I *
        (2 * Real.sin x.1 + Real.sin (x.1 + acrobotConstraintF qBar I x.2)) *
        (1 + Real.cos (acrobotConstraintF qBar I x.2))) :=
    (hIp.mul hp).add
      (((contDiff_const (c := P.m ^ 2 * P.g * P.l ^ 3 * qBar * I)).mul hsua).mul
        ((contDiff_const (c := (1 : ℝ))).add hca))
  have hden1 : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦
      P.m * P.l ^ 2 * (1 + I ^ 2 * x.2 ^ 2) *
        (3 + 2 * Real.cos (acrobotConstraintF qBar I x.2))) :=
    ((contDiff_const (c := P.m * P.l ^ 2)).mul hIp).mul
      ((contDiff_const (c := (3 : ℝ))).add ((contDiff_const (c := (2 : ℝ))).mul hca))
  have hden1_ne : ∀ x : ℝ × ℝ,
      P.m * P.l ^ 2 * (1 + I ^ 2 * x.2 ^ 2) *
        (3 + 2 * Real.cos (acrobotConstraintF qBar I x.2)) ≠ 0 := fun x ↦ by
    have hm := P.hm; have hl := P.hl
    have hcos : 1 ≤ 3 + 2 * Real.cos (acrobotConstraintF qBar I x.2) := by
      linarith [Real.neg_one_le_cos (acrobotConstraintF qBar I x.2)]
    positivity
  exact (hnum1.div hden1 hden1_ne).prodMk ((contDiff_const (c := -P.m * P.g * P.l)).mul hsua)

theorem acrobotConstrainedFieldLift_periodic_int (P : Acrobot) (qBar I : ℝ) (k : ℤ)
    (x : ℝ × ℝ) :
    acrobotConstrainedFieldLift P qBar I (x.1 + k * (2 * Real.pi), x.2) =
      acrobotConstrainedFieldLift P qBar I x := by
  simp only [acrobotConstrainedFieldLift_apply, Real.sin_add_int_mul_two_pi]
  have hadd : x.1 + k * (2 * Real.pi) + acrobotConstraintF qBar I x.2 =
      (x.1 + acrobotConstraintF qBar I x.2) + k * (2 * Real.pi) := by ring
  rw [hadd, Real.sin_add_int_mul_two_pi]

theorem acrobotConstrainedFieldLift_periodic (P : Acrobot) (qBar I : ℝ) (x : ℝ × ℝ) :
    acrobotConstrainedFieldLift P qBar I (x.1 + 2 * Real.pi, x.2) =
      acrobotConstrainedFieldLift P qBar I x := by
  simpa using acrobotConstrainedFieldLift_periodic_int P qBar I 1 x

/-! ### 2. Global Two-Sided Flow of the Constrained Dynamics -/

theorem norm_acrobotConstrainedFieldLift_le (P : Acrobot) (qBar I : ℝ) (x : ℝ × ℝ) :
    ‖acrobotConstrainedFieldLift P qBar I x‖ ≤
      (1 / (P.m * P.l ^ 2)) * ‖x‖ +
        max (6 * P.m * P.g * P.l * |qBar * I|) (3 * P.m * P.g * P.l) := by
  set q_a := acrobotConstraintF qBar I x.2
  set d₁ := P.m * P.l ^ 2
  set d₂ := 1 + I ^ 2 * x.2 ^ 2
  set d₃ := 3 + 2 * Real.cos q_a
  set s := 2 * Real.sin x.1 + Real.sin (x.1 + q_a)
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  have hd₁ : 0 < d₁ := by positivity
  have hd₂ : 1 ≤ d₂ := by linarith [sq_nonneg (I * x.2)]
  have hd₃ : 1 ≤ d₃ := by linarith [Real.neg_one_le_cos q_a]
  have hd₂_pos : 0 < d₂ := by linarith
  have hd₃_pos : 0 < d₃ := by linarith
  have hc : |1 + Real.cos q_a| ≤ 2 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_cos q_a], by linarith [Real.cos_le_one q_a]⟩
  have hs : |s| ≤ 3 := (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_sin_le_one x.1, Real.abs_sin_le_one (x.1 + q_a)]
  have hsplit : (acrobotConstrainedFieldLift P qBar I x).1 =
      x.2 / (d₁ * d₃) + (P.m * P.g * P.l * (qBar * I) * s * (1 + Real.cos q_a)) / (d₂ * d₃) := by
    rw [acrobotConstrainedFieldLift_apply]
    change ((1 + I ^ 2 * x.2 ^ 2) * x.2 + P.m ^ 2 * P.g * P.l ^ 3 * qBar * I * s *
        (1 + Real.cos q_a)) / (P.m * P.l ^ 2 * d₂ * d₃) =
      x.2 / ((P.m * P.l ^ 2) * d₃) +
        (P.m * P.g * P.l * (qBar * I) * s * (1 + Real.cos q_a)) / (d₂ * d₃)
    field_simp [hm.ne', hl.ne', hd₂_pos.ne', hd₃_pos.ne']
    ring
  have ha : |x.2 / (d₁ * d₃)| ≤ (1 / d₁) * ‖x‖ := by
    rw [abs_div, abs_of_pos (mul_pos hd₁ hd₃_pos)]
    have hx2 : |x.2| ≤ ‖x‖ := le_max_right |x.1| |x.2|
    calc
      |x.2| / (d₁ * d₃) ≤ |x.2| / (d₁ * 1) := by gcongr
      _ = (1 / d₁) * |x.2| := by ring
      _ ≤ (1 / d₁) * ‖x‖ := by gcongr
  have hb : |(P.m * P.g * P.l * (qBar * I) * s * (1 + Real.cos q_a)) / (d₂ * d₃)| ≤
      6 * P.m * P.g * P.l * |qBar * I| := by
    rw [abs_div, abs_of_pos (mul_pos hd₂_pos hd₃_pos)]
    have hnum : |P.m * P.g * P.l * (qBar * I) * s * (1 + Real.cos q_a)| ≤
        6 * P.m * P.g * P.l * |qBar * I| := by
      have hsc : |s * (1 + Real.cos q_a)| ≤ 6 := by
        rw [abs_mul]; linarith [mul_le_mul hs hc (abs_nonneg _) (by norm_num)]
      rw [show P.m * P.g * P.l * (qBar * I) * s * (1 + Real.cos q_a) =
        (P.m * P.g * P.l) * (qBar * I) * (s * (1 + Real.cos q_a)) by ring,
        abs_mul, abs_mul, abs_of_pos (by positivity)]
      nlinarith [mul_nonneg (by positivity : 0 ≤ P.m * P.g * P.l) (abs_nonneg (qBar * I))]
    have hd_ge : 1 ≤ d₂ * d₃ := by nlinarith
    exact (div_le_self (abs_nonneg _) hd_ge).trans hnum
  have hv1 : |(acrobotConstrainedFieldLift P qBar I x).1| ≤
      (1 / d₁) * ‖x‖ + 6 * P.m * P.g * P.l * |qBar * I| :=
    hsplit ▸ (abs_add_le _ _).trans (add_le_add ha hb)
  have hv2 : |(acrobotConstrainedFieldLift P qBar I x).2| ≤ 3 * P.m * P.g * P.l := by
    rw [acrobotConstrainedFieldLift_apply]
    change |-P.m * P.g * P.l * s| ≤ 3 * P.m * P.g * P.l
    have hmgl : 0 < P.m * P.g * P.l := by positivity
    rw [show -P.m * P.g * P.l * s = -(P.m * P.g * P.l) * s by ring,
      abs_mul, abs_neg, abs_of_pos hmgl]
    linarith [mul_le_mul_of_nonneg_left hs hmgl.le]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  refine ⟨hv1.trans (add_le_add_right (le_max_left _ _) _), ?_⟩
  linarith [le_max_right (6 * P.m * P.g * P.l * |qBar * I|) (3 * P.m * P.g * P.l),
    mul_nonneg (by positivity : 0 ≤ 1 / d₁) (norm_nonneg x)]

private theorem exists_globalForward_of_linearGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E] {v : E → E} (hv : ContDiff ℝ 1 v)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hbound : ∀ x : E, ‖v x‖ ≤ K * ‖x‖ + C) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (v (γ t)) t := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, _, _, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv.contDiffOn (mem_univ x₀)
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      let T : ℝ := sSup J
      have hlub : IsLUB J T := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hT_pos : 0 < T :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Ico 0 T ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have htrap : ∀ t ∈ Ico 0 T, γ t ∈ closedBall (0 : E) (gronwallBound ‖x₀‖ K C T) := by
        intro t ht
        have hIcc_sub : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hle := norm_le_gronwallBound_of_norm_deriv_right_le
          (fun s hs ↦ (hγ_sol s (hIcc_sub hs)).2.continuousAt.continuousWithinAt)
          (fun s hs ↦ (hγ_sol s (hIcc_sub (Ico_subset_Icc_self hs))).2.hasDerivWithinAt)
          (by rw [hγ0]) (fun s _ ↦ hbound (γ s)) t ⟨ht.1, le_rfl⟩
        rw [sub_zero] at hle
        exact mem_closedBall_zero_iff.mpr
          (hle.trans (gronwallBound_mono (norm_nonneg x₀) hC hK ht.2.le))
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
          (hescape hbdd _ (isCompact_closedBall 0 _) (subset_univ _))).exists
      exact ht_notK (htrap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, _⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, by linarith⟩
  exact ⟨γ, hγ0, fun t ht ↦ (hγ_sol t (hIci_sub ht)).2⟩

private theorem existsUnique_globalODESol_of_linearGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E] {v : E → E} (hv : ContDiff ℝ 1 v)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hbound : ∀ x : E, ‖v x‖ ≤ K * ‖x‖ + C) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := by
  obtain ⟨γp, hγp0, hγp_d⟩ := exists_globalForward_of_linearGrowth hv hK hC hbound x₀
  have hv_neg : ContDiff ℝ 1 (-v) := hv.neg
  obtain ⟨γn, hγn0, hγn_d⟩ := exists_globalForward_of_linearGrowth hv_neg hK hC
    (fun x ↦ by simpa only [Pi.neg_apply, norm_neg] using hbound x) x₀
  let γ : ℝ → E := fun t ↦ if 0 ≤ t then γp t else γn (-t)
  have hγ0 : γ 0 = x₀ := by simp [γ, hγp0]
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s ↦ γn (-s)) =ᶠ[𝓝 t] γ := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)).symm
      have hnt : 0 ≤ -t := by linarith
      have hd_neg : HasDerivAt (fun s ↦ γn (-s)) (v (γn (-t))) t := by
        simpa only [Function.comp_def, Pi.neg_apply, neg_one_smul, neg_neg] using
          HasDerivAt.scomp t (hγn_d (-t) hnt) (hasDerivAt_neg t)
      have hγt : γ t = γn (-t) := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)
      rw [hγt]
      exact hd_neg.congr_of_eventuallyEq hev.symm
    · have hright : HasDerivWithinAt γ (v (γ 0)) (Ici 0) 0 := by
        have h1 : HasDerivWithinAt γp (v (γp 0)) (Ici 0) 0 := (hγp_d 0 le_rfl).hasDerivWithinAt
        rw [hγp0, ← hγ0] at h1
        exact h1.congr (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h) (by simp [γ])
      have hleft : HasDerivWithinAt γ (v (γ 0)) (Iic 0) 0 := by
        have h1 : HasDerivAt (fun s ↦ γn (-s)) (v x₀) 0 := by
          simpa only [Function.comp_def, hγn0, Pi.neg_apply, neg_one_smul, neg_neg] using
            HasDerivAt.scomp_of_eq 0 (hγn_d 0 le_rfl) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
        rw [← hγ0] at h1
        have h1w : HasDerivWithinAt (fun s ↦ γn (-s)) (v (γ 0)) (Iic 0) 0 := h1.hasDerivWithinAt
        refine h1w.congr (fun s hs ↦ ?_) (by simp [γ, hγp0, hγn0])
        rcases eq_or_lt_of_le hs with rfl | hs_lt
        · simp [γ, hγp0, hγn0]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs_lt)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · have hev : γp =ᶠ[𝓝 t] γ := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hs.le h).symm
      have hγt : γ t = γp t := ite_eq_left_iff.mpr fun h ↦ absurd ht.le h
      rw [hγt]
      exact (hγp_d t ht.le).congr_of_eventuallyEq hev.symm
  refine ⟨γ, ⟨hγ0, hγ_d⟩, fun δ ⟨hδ0, hδ_d⟩ ↦ ?_⟩
  have hpos_eq : EqOn δ γ (Ici 0) :=
    ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv.contDiffOn
      (fun t _ ↦ ⟨mem_univ _, (hδ_d t).hasDerivWithinAt⟩)
      (fun t _ ↦ ⟨mem_univ _, (hγ_d t).hasDerivWithinAt⟩) (hδ0.trans hγ0.symm)
  have hneg_eq : EqOn (fun s ↦ δ (-s)) (fun s ↦ γ (-s)) (Ici 0) :=
    ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv_neg.contDiffOn
      (fun s _ ↦ ⟨mem_univ _, by
        simpa only [Function.comp_def, Pi.neg_apply, neg_one_smul] using
          (HasDerivAt.scomp s (hδ_d (-s)) (hasDerivAt_neg s)).hasDerivWithinAt⟩)
      (fun s _ ↦ ⟨mem_univ _, by
        simpa only [Function.comp_def, Pi.neg_apply, neg_one_smul] using
          (HasDerivAt.scomp s (hγ_d (-s)) (hasDerivAt_neg s)).hasDerivWithinAt⟩)
      (by simp [hδ0, hγ0])
  ext t
  rcases le_total 0 t with ht | ht
  · exact hpos_eq ht
  · simpa using hneg_eq (neg_nonneg.mpr ht)

theorem existsUnique_acrobotSolLift (P : Acrobot) (qBar I : ℝ) (x₀ : ℝ × ℝ) :
    ∃! γ : ℝ → ℝ × ℝ, γ 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt γ (acrobotConstrainedFieldLift P qBar I (γ t)) t := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  exact existsUnique_globalODESol_of_linearGrowth
    ((contDiff_acrobotConstrainedFieldLift P qBar I).of_le (by simp))
    (by positivity) (by positivity) (norm_acrobotConstrainedFieldLift_le P qBar I) x₀

/-- Global two-sided solution $x_{\mathrm{lift}}(t, x_0)$ of the lifted constrained dynamics on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def acrobotSolLift (P : Acrobot) (qBar I : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (existsUnique_acrobotSolLift P qBar I x₀).choose t

theorem acrobotSolLift_def (P : Acrobot) (qBar I : ℝ) (x₀ : ℝ × ℝ) :
    acrobotSolLift P qBar I x₀ = (existsUnique_acrobotSolLift P qBar I x₀).choose := by
  rfl

@[simp]
theorem acrobotSolLift_zero (P : Acrobot) (qBar I : ℝ) (x₀ : ℝ × ℝ) :
    acrobotSolLift P qBar I x₀ 0 = x₀ :=
  (existsUnique_acrobotSolLift P qBar I x₀).choose_spec.1.1

theorem acrobotSolLift_hasDerivAt (P : Acrobot) (qBar I : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (acrobotSolLift P qBar I x₀)
      (acrobotConstrainedFieldLift P qBar I (acrobotSolLift P qBar I x₀ t)) t :=
  (existsUnique_acrobotSolLift P qBar I x₀).choose_spec.1.2 t

@[continuity, fun_prop]
theorem continuous_acrobotSolLift (P : Acrobot) (qBar I : ℝ) (x₀ : ℝ × ℝ) :
    Continuous (acrobotSolLift P qBar I x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (acrobotSolLift_hasDerivAt P qBar I x₀ t).continuousAt

theorem acrobotSolLift_unique (P : Acrobot) (qBar I : ℝ) {x₀ : ℝ × ℝ} {δ : ℝ → ℝ × ℝ}
    (h0 : δ 0 = x₀)
    (hd : ∀ t : ℝ, HasDerivAt δ (acrobotConstrainedFieldLift P qBar I (δ t)) t) (t : ℝ) :
    δ t = acrobotSolLift P qBar I x₀ t :=
  congrFun ((existsUnique_acrobotSolLift P qBar I x₀).choose_spec.2 δ ⟨h0, hd⟩) t

theorem acrobotSolLift_add (P : Acrobot) (qBar I : ℝ) (x₀ : ℝ × ℝ) (t s : ℝ) :
    acrobotSolLift P qBar I x₀ (t + s) =
      acrobotSolLift P qBar I (acrobotSolLift P qBar I x₀ s) t := by
  refine acrobotSolLift_unique P qBar I (x₀ := acrobotSolLift P qBar I x₀ s)
    (δ := fun u ↦ acrobotSolLift P qBar I x₀ (u + s)) (by rw [zero_add]) (fun u ↦ ?_) t
  have hcomp := (acrobotSolLift_hasDerivAt P qBar I x₀ (u + s)).scomp u
    ((hasDerivAt_id' u).add_const s)
  simpa only [Function.comp_def, one_smul] using hcomp

theorem acrobotSolLift_shift_two_pi (P : Acrobot) (qBar I : ℝ) (k : ℤ) (x₀ : ℝ × ℝ) (t : ℝ) :
    acrobotSolLift P qBar I (x₀.1 + k * (2 * Real.pi), x₀.2) t =
      ((acrobotSolLift P qBar I x₀ t).1 + k * (2 * Real.pi),
        (acrobotSolLift P qBar I x₀ t).2) := by
  let δ : ℝ → ℝ × ℝ := fun s ↦
    ((acrobotSolLift P qBar I x₀ s).1 + k * (2 * Real.pi), (acrobotSolLift P qBar I x₀ s).2)
  refine (acrobotSolLift_unique P qBar I (δ := δ) (by simp [δ]) (fun s ↦ ?_) t).symm
  have hshift := (acrobotSolLift_hasDerivAt P qBar I x₀ s).add_const (k * (2 * Real.pi), (0 : ℝ))
  have hδ_eq : (fun u ↦ acrobotSolLift P qBar I x₀ u + (k * (2 * Real.pi), 0)) = δ := by
    ext u <;> simp [δ]
  rw [hδ_eq] at hshift
  simpa only [δ, acrobotConstrainedFieldLift_periodic_int] using hshift

/-- Global two-sided constrained flow $x(t, x_0)$ on `TorsoPhase = AddCircle (2 * Real.pi) × ℝ`. -/
noncomputable def acrobotSol (P : Acrobot) (qBar I : ℝ) (x₀ : TorsoPhase) (t : ℝ) :
    TorsoPhase :=
  liftToTorsoPhase (acrobotSolLift P qBar I (angleToReal x₀.1, x₀.2) t)

theorem acrobotSol_def :
    acrobotSol = fun P qBar I x₀ t ↦
      liftToTorsoPhase (acrobotSolLift P qBar I (angleToReal x₀.1, x₀.2) t) := by
  rfl

@[simp]
theorem acrobotSol_apply (P : Acrobot) (qBar I : ℝ) (x₀ : TorsoPhase) (t : ℝ) :
    acrobotSol P qBar I x₀ t =
      liftToTorsoPhase (acrobotSolLift P qBar I (angleToReal x₀.1, x₀.2) t) := by
  rfl

theorem acrobotSol_liftToTorsoPhase (P : Acrobot) (qBar I : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    acrobotSol P qBar I (liftToTorsoPhase x₀) t =
      liftToTorsoPhase (acrobotSolLift P qBar I x₀ t) := by
  simp only [acrobotSol_apply, liftToTorsoPhase_apply]
  have hcoe : (angleToReal (x₀.1 : AddCircle (2 * Real.pi)) : Real.Angle) =
      (x₀.1 : Real.Angle) := coe_angleToReal _
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
  have heq : (angleToReal (x₀.1 : AddCircle (2 * Real.pi)), x₀.2) =
      (x₀.1 + k * (2 * Real.pi), x₀.2) := by ext <;> [linarith; rfl]
  rw [heq, acrobotSolLift_shift_two_pi]
  ext
  · change ((_ + k * (2 * Real.pi) : ℝ) : Real.Angle) = _
    rw [Real.Angle.coe_add, Real.Angle.intCast_mul_eq_zsmul, Real.Angle.coe_two_pi, smul_zero,
      add_zero]
    rfl
  · rfl

theorem acrobotSol_zero (P : Acrobot) (qBar I : ℝ) (x₀ : TorsoPhase) :
    acrobotSol P qBar I x₀ 0 = x₀ := by
  simp [acrobotSol_apply, liftToTorsoPhase_apply]

theorem acrobotSol_add (P : Acrobot) (qBar I : ℝ) (x₀ : TorsoPhase) (t s : ℝ) :
    acrobotSol P qBar I x₀ (t + s) = acrobotSol P qBar I (acrobotSol P qBar I x₀ s) t := by
  rw [acrobotSol_apply, acrobotSolLift_add]
  have hs := acrobotSol_apply P qBar I x₀ s
  rw [hs, acrobotSol_liftToTorsoPhase]

@[continuity, fun_prop]
theorem continuous_acrobotSol (P : Acrobot) (qBar I : ℝ) (x₀ : TorsoPhase) :
    Continuous (acrobotSol P qBar I x₀) :=
  continuous_liftToTorsoPhase.comp (continuous_acrobotSolLift P qBar I _)

/-! ### 3. Nominal Energy, Conservation at $I = 0$, Poincaré Sections, and Crossings -/

/-- Nominal pendulum mechanical energy $E(q_u, p_u)$ (`eqn:nominal-energy`). -/
noncomputable def nominalEnergy (P : Acrobot) (x : TorsoPhase) : ℝ :=
  x.2 ^ 2 / (10 * P.m * P.l ^ 2) + 3 * P.m * P.g * P.l * (1 - angleCos x.1)

theorem nominalEnergy_def :
    nominalEnergy = fun P x ↦
      x.2 ^ 2 / (10 * P.m * P.l ^ 2) + 3 * P.m * P.g * P.l * (1 - angleCos x.1) := by
  rfl

@[simp]
theorem nominalEnergy_apply (P : Acrobot) (x : TorsoPhase) :
    nominalEnergy P x =
      x.2 ^ 2 / (10 * P.m * P.l ^ 2) + 3 * P.m * P.g * P.l * (1 - angleCos x.1) := by
  rfl

/-- Lifted nominal energy on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def nominalEnergyLift (P : Acrobot) (x : ℝ × ℝ) : ℝ :=
  x.2 ^ 2 / (10 * P.m * P.l ^ 2) + 3 * P.m * P.g * P.l * (1 - Real.cos x.1)

theorem nominalEnergyLift_def :
    nominalEnergyLift = fun P x ↦
      x.2 ^ 2 / (10 * P.m * P.l ^ 2) + 3 * P.m * P.g * P.l * (1 - Real.cos x.1) := by
  rfl

@[simp]
theorem nominalEnergyLift_apply (P : Acrobot) (x : ℝ × ℝ) :
    nominalEnergyLift P x =
      x.2 ^ 2 / (10 * P.m * P.l ^ 2) + 3 * P.m * P.g * P.l * (1 - Real.cos x.1) := by
  rfl

theorem nominalEnergy_liftToTorsoPhase (P : Acrobot) (x : ℝ × ℝ) :
    nominalEnergy P (liftToTorsoPhase x) = nominalEnergyLift P x := by
  simp

/-- At $I = 0$, $E(q_u, p_u)$ has zero time derivative along every solution of the constrained
dynamics (`main.tex:788`). -/
theorem hasDerivAt_nominalEnergyLift_I_zero (P : Acrobot) (qBar : ℝ) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (acrobotConstrainedFieldLift P qBar 0 (γ t)) t) :
    HasDerivAt (fun s ↦ nominalEnergyLift P (γ s)) 0 t := by
  rw [acrobotConstrainedFieldLift_I_zero] at hγ
  have hq : HasDerivAt (fun s ↦ (γ s).1) ((γ t).2 / (5 * P.m * P.l ^ 2)) t := hγ.fst
  have hp : HasDerivAt (fun s ↦ (γ s).2) (-3 * P.m * P.g * P.l * Real.sin (γ t).1) t := hγ.snd
  have h1 : HasDerivAt (fun s ↦ (γ s).2 ^ 2 / (10 * P.m * P.l ^ 2))
      ((2 * (γ t).2 * (-3 * P.m * P.g * P.l * Real.sin (γ t).1)) / (10 * P.m * P.l ^ 2)) t := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hp.pow 2).div_const (10 * P.m * P.l ^ 2)
  have h2 := ((hasDerivAt_const t (1 : ℝ)).sub hq.cos).const_mul (3 * P.m * P.g * P.l)
  have hm := P.hm.ne'; have hl := P.hl.ne'
  rw [nominalEnergyLift_def]
  refine (h1.add h2).congr_deriv ?_
  field_simp [hm, hl]
  ring

/-- The nominal mechanical energy $E(q_u, p_u)$ is a first integral of the constrained dynamics
when $I = 0$ (`main.tex:788`). -/
theorem nominalEnergy_acrobotSol_I_zero (P : Acrobot) (qBar : ℝ) (x₀ : TorsoPhase) (t : ℝ) :
    nominalEnergy P (acrobotSol P qBar 0 x₀ t) = nominalEnergy P x₀ := by
  rw [acrobotSol_apply, nominalEnergy_liftToTorsoPhase]
  let y₀ : ℝ × ℝ := (angleToReal x₀.1, x₀.2)
  have hconst :=
    is_const_of_deriv_eq_zero
      (fun s ↦ (hasDerivAt_nominalEnergyLift_I_zero P qBar
        (acrobotSolLift_hasDerivAt P qBar 0 y₀ s)).differentiableAt)
      (fun s ↦ (hasDerivAt_nominalEnergyLift_I_zero P qBar
        (acrobotSolLift_hasDerivAt P qBar 0 y₀ s)).deriv) t 0
  simpa [y₀, acrobotSolLift_zero, nominalEnergy_apply] using hconst

theorem nominalEnergy_nonneg (P : Acrobot) (x : TorsoPhase) :
    0 ≤ nominalEnergy P x := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  have h1c : 0 ≤ 1 - angleCos x.1 := by linarith [(abs_le.mp (abs_angleCos_le_one x.1)).2]
  rw [nominalEnergy_apply]; positivity

theorem nominalEnergy_eq_zero_iff (P : Acrobot) (x : TorsoPhase) :
    nominalEnergy P x = 0 ↔ x = (0, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  have h1c : 0 ≤ 1 - angleCos x.1 := by linarith [(abs_le.mp (abs_angleCos_le_one x.1)).2]
  have ht1 : 0 ≤ x.2 ^ 2 / (10 * P.m * P.l ^ 2) := by positivity
  have ht2 : 0 ≤ 3 * P.m * P.g * P.l * (1 - angleCos x.1) := by positivity
  rw [nominalEnergy_apply] at h
  have hz1 : x.2 ^ 2 / (10 * P.m * P.l ^ 2) = 0 := by linarith
  have hz2 : 3 * P.m * P.g * P.l * (1 - angleCos x.1) = 0 := by linarith
  have hp : x.2 = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hz1).resolve_right (by positivity))
  have hq : x.1 = 0 :=
    angleCos_eq_one_iff.mp (by linarith [(mul_eq_zero.mp hz2).resolve_left (by positivity)])
  exact Prod.ext hq hp

@[continuity, fun_prop]
theorem continuous_nominalEnergy (P : Acrobot) : Continuous (nominalEnergy P) := by
  simp only [nominalEnergy_def]
  exact ((continuous_snd.pow 2).div_const _).add
    (continuous_const.mul (continuous_const.sub (continuous_angleCos.comp continuous_fst)))

theorem contDiff_nominalEnergyLift (P : Acrobot) : ContDiff ℝ ∞ (nominalEnergyLift P) := by
  simp only [nominalEnergyLift_def]
  exact ((contDiff_snd.pow 2).div_const _).add
    (contDiff_const.mul (contDiff_const.sub contDiff_fst.cos))

/-- Critical separatrix energy $\bar{R} = E(\pi, 0) = 6 m g l$. -/
noncomputable def Rbar (P : Acrobot) : ℝ := 6 * P.m * P.g * P.l
theorem Rbar_def : Rbar = fun P ↦ 6 * P.m * P.g * P.l := by rfl
@[simp] theorem Rbar_apply (P : Acrobot) : Rbar P = 6 * P.m * P.g * P.l := by rfl
theorem Rbar_pos (P : Acrobot) : 0 < Rbar P := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg; rw [Rbar_apply]; positivity

theorem nominalEnergy_pi_zero (P : Acrobot) :
    nominalEnergy P ((Real.pi : AddCircle (2 * Real.pi)), 0) = Rbar P := by
  simp only [nominalEnergy_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, angleCos_pi, sub_neg_eq_add, zero_add, Rbar_apply]
  ring

/-- Energy level set $E_R = \{x \mid E(x) = R\}$ (`eq:E_sets`). -/
def energyLevel (P : Acrobot) (R : ℝ) : Set TorsoPhase := {x | nominalEnergy P x = R}
theorem energyLevel_def (P : Acrobot) (R : ℝ) :
    energyLevel P R = {x | nominalEnergy P x = R} := by rfl
@[simp] theorem mem_energyLevel_iff {P : Acrobot} {R : ℝ} {x : TorsoPhase} :
    x ∈ energyLevel P R ↔ nominalEnergy P x = R := by rfl

/-- Strict sublevel set $E_{< R}$ (`eq:E_sets`). -/
def energyLt (P : Acrobot) (R : ℝ) : Set TorsoPhase := {x | nominalEnergy P x < R}
theorem energyLt_def (P : Acrobot) (R : ℝ) :
    energyLt P R = {x | nominalEnergy P x < R} := by rfl
@[simp] theorem mem_energyLt_iff {P : Acrobot} {R : ℝ} {x : TorsoPhase} :
    x ∈ energyLt P R ↔ nominalEnergy P x < R := by rfl

/-- Sublevel set $E_{\le R}$ (`eq:E_sets`). -/
def energyLe (P : Acrobot) (R : ℝ) : Set TorsoPhase := {x | nominalEnergy P x ≤ R}
theorem energyLe_def (P : Acrobot) (R : ℝ) :
    energyLe P R = {x | nominalEnergy P x ≤ R} := by rfl
@[simp] theorem mem_energyLe_iff {P : Acrobot} {R : ℝ} {x : TorsoPhase} :
    x ∈ energyLe P R ↔ nominalEnergy P x ≤ R := by rfl

/-- Strict superlevel set $E_{> R}$ (`eq:E_sets`). -/
def energyGt (P : Acrobot) (R : ℝ) : Set TorsoPhase := {x | R < nominalEnergy P x}
theorem energyGt_def (P : Acrobot) (R : ℝ) :
    energyGt P R = {x | R < nominalEnergy P x} := by rfl
@[simp] theorem mem_energyGt_iff {P : Acrobot} {R : ℝ} {x : TorsoPhase} :
    x ∈ energyGt P R ↔ R < nominalEnergy P x := by rfl

/-- Superlevel set $E_{\ge R}$ (`eq:E_sets`). -/
def energyGe (P : Acrobot) (R : ℝ) : Set TorsoPhase := {x | R ≤ nominalEnergy P x}
theorem energyGe_def (P : Acrobot) (R : ℝ) :
    energyGe P R = {x | R ≤ nominalEnergy P x} := by rfl
@[simp] theorem mem_energyGe_iff {P : Acrobot} {R : ℝ} {x : TorsoPhase} :
    x ∈ energyGe P R ↔ R ≤ nominalEnergy P x := by rfl

/-- Compact energy band $E_{[R_1, R_2]}$ (`eq:E_sets`). -/
def energyBand (P : Acrobot) (R₁ R₂ : ℝ) : Set TorsoPhase :=
  {x | R₁ ≤ nominalEnergy P x ∧ nominalEnergy P x ≤ R₂}
theorem energyBand_def (P : Acrobot) (R₁ R₂ : ℝ) :
    energyBand P R₁ R₂ = {x | R₁ ≤ nominalEnergy P x ∧ nominalEnergy P x ≤ R₂} := by rfl
@[simp] theorem mem_energyBand_iff {P : Acrobot} {R₁ R₂ : ℝ} {x : TorsoPhase} :
    x ∈ energyBand P R₁ R₂ ↔ R₁ ≤ nominalEnergy P x ∧ nominalEnergy P x ≤ R₂ := by rfl

/-- Oscillation Poincaré section $\mathcal{P}_o = \{(q_u, p_u) \in E_{< \bar{R}} : q_u > 0,
p_u = 0\}$. -/
def poincareOsc (P : Acrobot) : Set TorsoPhase :=
  {x ∈ energyLt P (Rbar P) | 0 < angleToReal x.1 ∧ x.2 = 0}
theorem poincareOsc_def (P : Acrobot) :
    poincareOsc P = {x ∈ energyLt P (Rbar P) | 0 < angleToReal x.1 ∧ x.2 = 0} := by rfl
@[simp] theorem mem_poincareOsc_iff {P : Acrobot} {x : TorsoPhase} :
    x ∈ poincareOsc P ↔ nominalEnergy P x < Rbar P ∧ 0 < angleToReal x.1 ∧ x.2 = 0 := by rfl

theorem angleToReal_mem_Ioo_of_mem_poincareOsc {P : Acrobot} {x : TorsoPhase}
    (hx : x ∈ poincareOsc P) : angleToReal x.1 ∈ Ioo 0 Real.pi := by
  refine ⟨hx.2.1, lt_of_le_of_ne (angleToReal_mem_Ioc x.1).2 fun hpi ↦ ?_⟩
  have hpi' : x.1 = (Real.pi : AddCircle (2 * Real.pi)) :=
    angleToReal_inj.mp (hpi.trans angleToReal_pi.symm)
  have hxeq : x = ((Real.pi : AddCircle (2 * Real.pi)), 0) := Prod.ext hpi' hx.2.2
  have hlt : nominalEnergy P x < Rbar P := hx.1
  rw [hxeq, nominalEnergy_pi_zero] at hlt
  exact lt_irrefl _ hlt

/-- Rotation Poincaré section $\mathcal{P}_r = \{(q_u, p_u) \in E_{> \bar{R}} : q_u = 0\}$. -/
def poincareRot (P : Acrobot) : Set TorsoPhase :=
  {x ∈ energyGt P (Rbar P) | x.1 = 0}
theorem poincareRot_def (P : Acrobot) :
    poincareRot P = {x ∈ energyGt P (Rbar P) | x.1 = 0} := by rfl
@[simp] theorem mem_poincareRot_iff {P : Acrobot} {x : TorsoPhase} :
    x ∈ poincareRot P ↔ Rbar P < nominalEnergy P x ∧ x.1 = 0 := by rfl

theorem sq_momentum_gt_of_mem_poincareRot {P : Acrobot} {x : TorsoPhase}
    (hx : x ∈ poincareRot P) : 60 * P.m ^ 2 * P.g * P.l ^ 3 < x.2 ^ 2 := by
  have hm := P.hm; have hl := P.hl
  have hgt : Rbar P < nominalEnergy P x := hx.1
  rw [nominalEnergy_apply, hx.2, angleCos_zero, sub_self, mul_zero, add_zero, Rbar_apply,
    lt_div_iff₀ (by positivity)] at hgt
  linarith

/-- Euclidean state norm $\|x\| = \sqrt{q_u^2 + p_u^2}$ in $(-\pi, \pi] \times \mathbb{R}$. -/
noncomputable def stateNorm (x : TorsoPhase) : ℝ :=
  Real.sqrt (angleToReal x.1 ^ 2 + x.2 ^ 2)
theorem stateNorm_def :
    stateNorm = fun x : TorsoPhase ↦ Real.sqrt (angleToReal x.1 ^ 2 + x.2 ^ 2) := by rfl
@[simp] theorem stateNorm_apply (x : TorsoPhase) :
    stateNorm x = Real.sqrt (angleToReal x.1 ^ 2 + x.2 ^ 2) := by rfl

theorem stateNorm_of_mem_poincareOsc {P : Acrobot} {x : TorsoPhase}
    (hx : x ∈ poincareOsc P) : stateNorm x = angleToReal x.1 := by
  rw [stateNorm_apply, hx.2.2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx.2.1.le]

theorem stateNorm_of_mem_poincareRot {P : Acrobot} {x : TorsoPhase}
    (hx : x ∈ poincareRot P) : stateNorm x = |x.2| := by
  rw [stateNorm_apply, hx.2, angleToReal_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

theorem stateNorm_lt_iff_nominalEnergy_lt_of_poincareOsc {P : Acrobot}
    {x y : TorsoPhase} (hx : x ∈ poincareOsc P) (hy : y ∈ poincareOsc P) :
    stateNorm x < stateNorm y ↔ nominalEnergy P x < nominalEnergy P y := by
  rw [stateNorm_of_mem_poincareOsc hx, stateNorm_of_mem_poincareOsc hy]
  have hx_mem := angleToReal_mem_Ioo_of_mem_poincareOsc hx
  have hy_mem := angleToReal_mem_Ioo_of_mem_poincareOsc hy
  have hcos_lt :
      Real.cos (angleToReal y.1) < Real.cos (angleToReal x.1) ↔
        angleToReal x.1 < angleToReal y.1 := by
    have hanti := Real.strictAntiOn_cos
    refine ⟨fun h ↦ ?_, fun h ↦ hanti ⟨hx_mem.1.le, hx_mem.2.le⟩ ⟨hy_mem.1.le, hy_mem.2.le⟩ h⟩
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · rw [heq] at h; exact lt_irrefl _ h
    · exact h.not_gt (hanti ⟨hy_mem.1.le, hy_mem.2.le⟩ ⟨hx_mem.1.le, hx_mem.2.le⟩ hgt)
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  simp only [nominalEnergy_apply, hx.2.2, hy.2.2, zero_pow two_ne_zero, zero_div, zero_add,
    ← cos_angleToReal]
  rw [mul_lt_mul_iff_right₀ (by positivity), sub_lt_sub_iff_left, hcos_lt]

theorem stateNorm_lt_iff_nominalEnergy_lt_of_poincareRot {P : Acrobot}
    {x y : TorsoPhase} (hx : x ∈ poincareRot P) (hy : y ∈ poincareRot P) :
    stateNorm x < stateNorm y ↔ nominalEnergy P x < nominalEnergy P y := by
  rw [stateNorm_of_mem_poincareRot hx, stateNorm_of_mem_poincareRot hy]
  have hm := P.hm; have hl := P.hl
  simp only [nominalEnergy_apply, hx.2, hy.2, angleCos_zero, sub_self, mul_zero, add_zero]
  rw [div_lt_div_iff_of_pos_right (by positivity), ← sq_abs x.2, ← sq_abs y.2]
  exact (sq_lt_sq₀ (abs_nonneg x.2) (abs_nonneg y.2)).symm

/-- Discrete ordered crossing times
$\{t \in [0, \bar{t}] \mid x(t) \in \mathcal{P}_{\mathrm{sec}}\}$
($t^0 < t^1 < \cdots < t^{N - 1}$). -/
def IsDiscreteCrossings (Psec : Set TorsoPhase) (x : ℝ → TorsoPhase) (tBar : ℝ) : Prop :=
  ∃ (N : ℕ) (ts : Fin N → ℝ),
    StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧ range ts = {t ∈ Icc 0 tBar | x t ∈ Psec}

theorem isDiscreteCrossings_def (Psec : Set TorsoPhase) (x : ℝ → TorsoPhase) (tBar : ℝ) :
    IsDiscreteCrossings Psec x tBar =
      (∃ (N : ℕ) (ts : Fin N → ℝ), StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧
        range ts = {t ∈ Icc 0 tBar | x t ∈ Psec}) := by rfl

@[simp]
theorem isDiscreteCrossings_iff {Psec : Set TorsoPhase} {x : ℝ → TorsoPhase} {tBar : ℝ} :
    IsDiscreteCrossings Psec x tBar ↔
      ∃ (N : ℕ) (ts : Fin N → ℝ), StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧
        range ts = {t ∈ Icc 0 tBar | x t ∈ Psec} := by rfl

theorem isDiscreteCrossings_iff_finite {Psec : Set TorsoPhase} {x : ℝ → TorsoPhase}
    {tBar : ℝ} : IsDiscreteCrossings Psec x tBar ↔ ({t ∈ Icc 0 tBar | x t ∈ Psec}).Finite := by
  refine ⟨fun ⟨_, ts, _, _, hr⟩ ↦ hr ▸ finite_range ts, fun hfin ↦ ?_⟩
  let s : Finset ℝ := hfin.toFinset
  refine ⟨s.card, s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).strictMono,
    fun i ↦ (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem s rfl i)).1, ?_⟩
  rw [Finset.range_orderEmbOfFin]; ext t; exact hfin.mem_toFinset

theorem crossingTimes_unique {Psec : Set TorsoPhase} {x : ℝ → TorsoPhase}
    {tBar : ℝ} {N₁ N₂ : ℕ} {ts₁ : Fin N₁ → ℝ} {ts₂ : Fin N₂ → ℝ}
    (h1 : StrictMono ts₁) (hr1 : range ts₁ = {t ∈ Icc 0 tBar | x t ∈ Psec})
    (h2 : StrictMono ts₂) (hr2 : range ts₂ = {t ∈ Icc 0 tBar | x t ∈ Psec}) :
    ∃ hN : N₁ = N₂, ∀ i : Fin N₁, ts₁ i = ts₂ (Fin.cast hN i) := by
  have hfin : ({t ∈ Icc 0 tBar | x t ∈ Psec}).Finite := hr1 ▸ finite_range ts₁
  let s : Finset ℝ := hfin.toFinset
  have hcard : ∀ {N : ℕ} {ts : Fin N → ℝ}, StrictMono ts →
      range ts = {t ∈ Icc 0 tBar | x t ∈ Psec} → s.card = N := fun {N} {ts} hts hr ↦ by
    have hbij : range ts = (s : Set ℝ) := by rw [hr]; ext t; exact hfin.mem_toFinset.symm
    let f : Fin N → s := fun i ↦ ⟨ts i, by rw [← Finset.mem_coe, ← hbij]; exact ⟨i, rfl⟩⟩
    have hf : Function.Bijective f :=
      ⟨fun _ _ h ↦ hts.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rw [← Finset.mem_coe, ← hbij] at hy; rcases hy with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩
    simpa [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_of_bijective hf).symm
  have hc1 := hcard h1 hr1; have hc2 := hcard h2 hr2
  have he1 : ts₁ = s.orderEmbOfFin hc1 := Finset.orderEmbOfFin_unique hc1
    (fun i ↦ by rw [← Finset.mem_coe, hfin.coe_toFinset, ← hr1]; exact ⟨i, rfl⟩) h1
  have he2 : ts₂ = s.orderEmbOfFin hc2 := Finset.orderEmbOfFin_unique hc2
    (fun i ↦ by rw [← Finset.mem_coe, hfin.coe_toFinset, ← hr2]; exact ⟨i, rfl⟩) h2
  refine ⟨hc1.symm.trans hc2, fun i ↦ ?_⟩
  rw [he1, he2]
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := hc1) (h' := hc2)).mpr rfl

/-- `x` gains energy across discrete crossings of `Psec` over $[0, \bar{t}]$. -/
def CrossingsGainEnergy (Psec : Set TorsoPhase) (x : ℝ → TorsoPhase) (tBar : ℝ) : Prop :=
  ∃ (N : ℕ) (ts : Fin N → ℝ), StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧
    range ts = {t ∈ Icc 0 tBar | x t ∈ Psec} ∧ StrictMono (fun i ↦ stateNorm (x (ts i)))

theorem crossingsGainEnergy_iff_of_enum {Psec : Set TorsoPhase} {x : ℝ → TorsoPhase}
    {tBar : ℝ} {N : ℕ} {ts : Fin N → ℝ} (hts : StrictMono ts) (hmem : ∀ i, ts i ∈ Icc 0 tBar)
    (hr : range ts = {t ∈ Icc 0 tBar | x t ∈ Psec}) :
    CrossingsGainEnergy Psec x tBar ↔ StrictMono (fun i ↦ stateNorm (x (ts i))) := by
  refine ⟨fun ⟨N', ts', hts', _, hr', hinc⟩ ↦ ?_, fun h ↦ ⟨N, ts, hts, hmem, hr, h⟩⟩
  obtain ⟨hN, heq⟩ := crossingTimes_unique hts hr hts' hr'
  intro i j hij
  change stateNorm (x (ts i)) < stateNorm (x (ts j))
  rw [heq i, heq j]
  exact hinc (Fin.cast_strictMono hN hij)

/-- `x` loses energy across discrete crossings of `Psec` over $[0, \bar{t}]$. -/
def CrossingsLoseEnergy (Psec : Set TorsoPhase) (x : ℝ → TorsoPhase) (tBar : ℝ) : Prop :=
  ∃ (N : ℕ) (ts : Fin N → ℝ), StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧
    range ts = {t ∈ Icc 0 tBar | x t ∈ Psec} ∧ StrictAnti (fun i ↦ stateNorm (x (ts i)))

theorem crossingsLoseEnergy_iff_of_enum {Psec : Set TorsoPhase} {x : ℝ → TorsoPhase}
    {tBar : ℝ} {N : ℕ} {ts : Fin N → ℝ} (hts : StrictMono ts) (hmem : ∀ i, ts i ∈ Icc 0 tBar)
    (hr : range ts = {t ∈ Icc 0 tBar | x t ∈ Psec}) :
    CrossingsLoseEnergy Psec x tBar ↔ StrictAnti (fun i ↦ stateNorm (x (ts i))) := by
  refine ⟨fun ⟨N', ts', hts', _, hr', hdec⟩ ↦ ?_, fun h ↦ ⟨N, ts, hts, hmem, hr, h⟩⟩
  obtain ⟨hN, heq⟩ := crossingTimes_unique hts hr hts' hr'
  intro i j hij
  change stateNorm (x (ts j)) < stateNorm (x (ts i))
  rw [heq i, heq j]
  exact hdec (Fin.cast_strictMono hN hij)

/-- `x` is an oscillation over $[0, \bar{t}]$ if its crossings of $\mathcal{P}_o$ in $[0, \bar{t}]$
are discrete. -/
def IsOscillationOver (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) : Prop :=
  IsDiscreteCrossings (poincareOsc P) x tBar
theorem isOscillationOver_def (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) :
    IsOscillationOver P x tBar = IsDiscreteCrossings (poincareOsc P) x tBar := by rfl
@[simp] theorem isOscillationOver_iff {P : Acrobot} {x : ℝ → TorsoPhase} {tBar : ℝ} :
    IsOscillationOver P x tBar ↔ IsDiscreteCrossings (poincareOsc P) x tBar := by rfl

/-- Oscillation over $[0, \bar{t}]$ gaining energy ($\|x(t^i_o)\|$ strictly increasing). -/
def OscillationGainsEnergy (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) : Prop :=
  CrossingsGainEnergy (poincareOsc P) x tBar
theorem oscillationGainsEnergy_def (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) :
    OscillationGainsEnergy P x tBar = CrossingsGainEnergy (poincareOsc P) x tBar := by rfl
@[simp] theorem oscillationGainsEnergy_iff {P : Acrobot} {x : ℝ → TorsoPhase} {tBar : ℝ} :
    OscillationGainsEnergy P x tBar ↔
      ∃ (N : ℕ) (ts : Fin N → ℝ), StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧
        range ts = {t ∈ Icc 0 tBar | x t ∈ poincareOsc P} ∧
        StrictMono (fun i ↦ stateNorm (x (ts i))) := by rfl
theorem OscillationGainsEnergy.isOscillationOver {P : Acrobot} {x : ℝ → TorsoPhase}
    {tBar : ℝ} (h : OscillationGainsEnergy P x tBar) : IsOscillationOver P x tBar := by
  rcases h with ⟨N, ts, hts, hm, hr, _⟩; exact ⟨N, ts, hts, hm, hr⟩
theorem oscillationGainsEnergy_iff_of_enum {P : Acrobot} {x : ℝ → TorsoPhase}
    {tBar : ℝ} {N : ℕ} {ts : Fin N → ℝ} (hts : StrictMono ts) (hm : ∀ i, ts i ∈ Icc 0 tBar)
    (hr : range ts = {t ∈ Icc 0 tBar | x t ∈ poincareOsc P}) :
    OscillationGainsEnergy P x tBar ↔ StrictMono (fun i ↦ stateNorm (x (ts i))) :=
  crossingsGainEnergy_iff_of_enum hts hm hr

/-- Oscillation over $[0, \bar{t}]$ losing energy ($\|x(t^i_o)\|$ strictly decreasing). -/
def OscillationLosesEnergy (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) : Prop :=
  CrossingsLoseEnergy (poincareOsc P) x tBar
theorem oscillationLosesEnergy_def (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) :
    OscillationLosesEnergy P x tBar = CrossingsLoseEnergy (poincareOsc P) x tBar := by rfl
@[simp] theorem oscillationLosesEnergy_iff {P : Acrobot} {x : ℝ → TorsoPhase} {tBar : ℝ} :
    OscillationLosesEnergy P x tBar ↔
      ∃ (N : ℕ) (ts : Fin N → ℝ), StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧
        range ts = {t ∈ Icc 0 tBar | x t ∈ poincareOsc P} ∧
        StrictAnti (fun i ↦ stateNorm (x (ts i))) := by rfl
theorem OscillationLosesEnergy.isOscillationOver {P : Acrobot} {x : ℝ → TorsoPhase}
    {tBar : ℝ} (h : OscillationLosesEnergy P x tBar) : IsOscillationOver P x tBar := by
  rcases h with ⟨N, ts, hts, hm, hr, _⟩; exact ⟨N, ts, hts, hm, hr⟩
theorem oscillationLosesEnergy_iff_of_enum {P : Acrobot} {x : ℝ → TorsoPhase}
    {tBar : ℝ} {N : ℕ} {ts : Fin N → ℝ} (hts : StrictMono ts) (hm : ∀ i, ts i ∈ Icc 0 tBar)
    (hr : range ts = {t ∈ Icc 0 tBar | x t ∈ poincareOsc P}) :
    OscillationLosesEnergy P x tBar ↔ StrictAnti (fun i ↦ stateNorm (x (ts i))) :=
  crossingsLoseEnergy_iff_of_enum hts hm hr

/-- `x` is a rotation over $[0, \bar{t}]$ if its crossings of $\mathcal{P}_r$ in $[0, \bar{t}]$
are discrete. -/
def IsRotationOver (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) : Prop :=
  IsDiscreteCrossings (poincareRot P) x tBar
theorem isRotationOver_def (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) :
    IsRotationOver P x tBar = IsDiscreteCrossings (poincareRot P) x tBar := by rfl
@[simp] theorem isRotationOver_iff {P : Acrobot} {x : ℝ → TorsoPhase} {tBar : ℝ} :
    IsRotationOver P x tBar ↔ IsDiscreteCrossings (poincareRot P) x tBar := by rfl

/-- Rotation over $[0, \bar{t}]$ gaining energy ($\|x(t^i_r)\|$ strictly increasing). -/
def RotationGainsEnergy (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) : Prop :=
  CrossingsGainEnergy (poincareRot P) x tBar
theorem rotationGainsEnergy_def (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) :
    RotationGainsEnergy P x tBar = CrossingsGainEnergy (poincareRot P) x tBar := by rfl
@[simp] theorem rotationGainsEnergy_iff {P : Acrobot} {x : ℝ → TorsoPhase} {tBar : ℝ} :
    RotationGainsEnergy P x tBar ↔
      ∃ (N : ℕ) (ts : Fin N → ℝ), StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧
        range ts = {t ∈ Icc 0 tBar | x t ∈ poincareRot P} ∧
        StrictMono (fun i ↦ stateNorm (x (ts i))) := by rfl
theorem RotationGainsEnergy.isRotationOver {P : Acrobot} {x : ℝ → TorsoPhase}
    {tBar : ℝ} (h : RotationGainsEnergy P x tBar) : IsRotationOver P x tBar := by
  rcases h with ⟨N, ts, hts, hm, hr, _⟩; exact ⟨N, ts, hts, hm, hr⟩
theorem rotationGainsEnergy_iff_of_enum {P : Acrobot} {x : ℝ → TorsoPhase}
    {tBar : ℝ} {N : ℕ} {ts : Fin N → ℝ} (hts : StrictMono ts) (hm : ∀ i, ts i ∈ Icc 0 tBar)
    (hr : range ts = {t ∈ Icc 0 tBar | x t ∈ poincareRot P}) :
    RotationGainsEnergy P x tBar ↔ StrictMono (fun i ↦ stateNorm (x (ts i))) :=
  crossingsGainEnergy_iff_of_enum hts hm hr

/-- Rotation over $[0, \bar{t}]$ losing energy ($\|x(t^i_r)\|$ strictly decreasing). -/
def RotationLosesEnergy (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) : Prop :=
  CrossingsLoseEnergy (poincareRot P) x tBar
theorem rotationLosesEnergy_def (P : Acrobot) (x : ℝ → TorsoPhase) (tBar : ℝ) :
    RotationLosesEnergy P x tBar = CrossingsLoseEnergy (poincareRot P) x tBar := by rfl
@[simp] theorem rotationLosesEnergy_iff {P : Acrobot} {x : ℝ → TorsoPhase} {tBar : ℝ} :
    RotationLosesEnergy P x tBar ↔
      ∃ (N : ℕ) (ts : Fin N → ℝ), StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧
        range ts = {t ∈ Icc 0 tBar | x t ∈ poincareRot P} ∧
        StrictAnti (fun i ↦ stateNorm (x (ts i))) := by rfl
theorem RotationLosesEnergy.isRotationOver {P : Acrobot} {x : ℝ → TorsoPhase}
    {tBar : ℝ} (h : RotationLosesEnergy P x tBar) : IsRotationOver P x tBar := by
  rcases h with ⟨N, ts, hts, hm, hr, _⟩; exact ⟨N, ts, hts, hm, hr⟩
theorem rotationLosesEnergy_iff_of_enum {P : Acrobot} {x : ℝ → TorsoPhase}
    {tBar : ℝ} {N : ℕ} {ts : Fin N → ℝ} (hts : StrictMono ts) (hm : ∀ i, ts i ∈ Icc 0 tBar)
    (hr : range ts = {t ∈ Icc 0 tBar | x t ∈ poincareRot P}) :
    RotationLosesEnergy P x tBar ↔ StrictAnti (fun i ↦ stateNorm (x (ts i))) :=
  crossingsLoseEnergy_iff_of_enum hts hm hr

/-! ### 4. Rotation Energy-Gain Integrand and Integral -/

/-- Integrand $b(r, \theta)$ for the rotation energy-gain criterion (`main.tex:870`). -/
noncomputable def bIntegrand (P : Acrobot) (qBar r θ : ℝ) : ℝ :=
  let C := P.m ^ 2 * P.g * P.l ^ 3 * qBar
  (5 * C * ((C / qBar) * (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) -
    Real.cos θ * r ^ 2)) /
    (|r| * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)))

theorem bIntegrand_def :
    bIntegrand = fun P qBar r θ ↦
      let C := P.m ^ 2 * P.g * P.l ^ 3 * qBar
      (5 * C * ((C / qBar) * (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) -
        Real.cos θ * r ^ 2)) /
        (|r| * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ))) := by
  rfl

@[simp]
theorem bIntegrand_apply (P : Acrobot) (qBar r θ : ℝ) :
    bIntegrand P qBar r θ =
      (let C := P.m ^ 2 * P.g * P.l ^ 3 * qBar
      (5 * C * ((C / qBar) * (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) -
        Real.cos θ * r ^ 2)) /
        (|r| * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)))) := by
  rfl

theorem bIntegrand_eq_of_ne_zero (P : Acrobot) {qBar : ℝ} (hq : qBar ≠ 0) (r θ : ℝ) :
    bIntegrand P qBar r θ =
      (5 * (P.m ^ 2 * P.g * P.l ^ 3 * qBar) *
        ((P.m ^ 2 * P.g * P.l ^ 3) *
            (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) -
          Real.cos θ * r ^ 2)) /
        (|r| * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ))) := by
  simp only [bIntegrand_apply]
  have hC : P.m ^ 2 * P.g * P.l ^ 3 * qBar / qBar = P.m ^ 2 * P.g * P.l ^ 3 := by
    field_simp [hq]
  rw [hC]

/-- Rotation Poincaré drift integral $S(r) = \int_0^{2\pi} b(r, \theta)\, d\theta$
(`main.tex:879`). -/
noncomputable def SIntegral (P : Acrobot) (qBar r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), bIntegrand P qBar r θ

theorem SIntegral_def :
    SIntegral = fun P qBar r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), bIntegrand P qBar r θ := by
  rfl

@[simp]
theorem SIntegral_apply (P : Acrobot) (qBar r : ℝ) :
    SIntegral P qBar r = ∫ θ in (0 : ℝ)..(2 * Real.pi), bIntegrand P qBar r θ := by
  rfl

end Papers.arxiv_2410_08653

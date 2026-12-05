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

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.ConstrainedDynamics
public import Papers.arxiv_2410_08653.CylinderTransform
public import Papers.arxiv_2410_08653.OscillationIntegral
public import Papers.arxiv_2410_08653.GainLoseLemma

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Oscillation Coordinate Transformation and Theorem 4

Formalizes Section 7.2 (`eq:T1`, `eqn:theta-dot-nom-osc`, `eqn:theta-dot-limit`,
$\partial_I g|_{I=0} = L\,a(r,\theta)$) and Theorem 4 of
Moran-MacDonald, Maggiore, and Wang, *From gymnastics to virtual nonholonomic constraints: energy
injection, dissipation, and regulation for the acrobot* (`arXiv:2410.08653v1`).

## Main declarations

* `oscDomain`, `oscRadialLevel`, `oscR`: punctured subcritical energy domain
  $\mathcal{U} = E_{< \bar{R}} \setminus \{(0, 0)\}$ and radial level map
  $s(R) = \arccos(1 - R / (3 m g l))$.
* `oscForwardLift`, `oscForwardMap`, `oscInverseLift`, `oscInverseMap`, `oscChartDiffeo`:
  $C^\infty$ oscillation diffeomorphism
  $T : \mathcal{U} \xrightarrow{\sim} ]0, \pi[ \times \mathbb{S}^1$ (`eq:T1`), proved smooth
  across $p_u = 0$ ($\sin\theta = 0$) via the smooth division kernel `oscPhi` and the inverse
  function theorem (`ContDiffAt.to_localInverse`).
* `oscInverseJacDet`, `frOsc`, `fθOsc`, `transformsConstrainedDynamics_oscChartDiffeo`,
  `frOsc_zero`, `fθOsc_zero`, `fθOsc_zero_pos`, `fθOsc_zero_eq_paper`, `fθOsc_zero_at_zero`,
  `fθOsc_zero_at_pi`, `deriv_frOsc_div_fθOsc_zero`: transformed oscillation vector field,
  nominal angular velocity with removable-singularity limits, and exact first-order drift
  derivative $\partial_I (f_r / f_\theta)|_{I=0} = L\, a_{\mathrm{smooth}}(r, \theta)$.
* `acrobot_oscillations_energy`: Theorem 4.
* `acrobot_oscillations_energy_witness`: concrete joint non-vacuity witness on `unitAcrobot`,
  $\bar{q}_a = 1$, $[R_1, R_2] = [1, 2]$, and initial state $x_0 = (0, 4) \in E_{[1, 2]}$.

## Source correspondence

* `main.tex`:
  - `\label{eq:T1}` (`main.tex:1508-1539`): `oscDomain`, `oscForwardLift`, `oscInverseLift`,
    `oscChartDiffeo`, `oscChartDiffeo_energyLevel`.
  - `\label{eqn:theta-dot-nom-osc}`, `\label{eqn:theta-dot-limit}` (`main.tex:1542-1577`):
    `frOsc`, `fθOsc`, `frOsc_zero`, `fθOsc_zero`, `fθOsc_zero_eq_paper`, `fθOsc_zero_at_zero`,
    `fθOsc_zero_at_pi`, `deriv_frOsc_div_fθOsc_zero`.
  - `\label{thm:acrobot-oscillations}` (`main.tex:860-866`, `1586-1592`):
    `acrobot_oscillations_energy`, `acrobot_oscillations_energy_witness`.

## Formalization Notes

In `main.tex:1531`, the inverse momentum formula prints $\cos(r \cos(\theta) - \cos(r))$ instead
of $\cos(r \cos(\theta)) - \cos(r)$; `oscInverseLift` uses the exact identity
$\sin^2\theta \, \Phi(r, \cos\theta) = \cos(r \cos\theta) - \cos r$ (`sin_sq_mul_oscPhi_cos`).
All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

local instance instOTTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Oscillation Domain and Radial Level Function -/

/-- Punctured subcritical energy domain $\mathcal{U} = E_{< \bar{R}} \setminus \{(0, 0)\}$
(`main.tex:1508`). -/
def oscDomain (P : Acrobot) : TopologicalSpace.Opens TorsoPhase where
  carrier := {x : TorsoPhase | nominalEnergy P x < Rbar P ∧ x ≠ (0, 0)}
  is_open' := (isOpen_lt (continuous_nominalEnergy P) continuous_const).inter isOpen_ne

theorem oscDomain_def (P : Acrobot) :
    (oscDomain P : Set TorsoPhase) =
      {x : TorsoPhase | nominalEnergy P x < Rbar P ∧ x ≠ (0, 0)} := by
  rfl

@[simp]
theorem mem_oscDomain_iff {P : Acrobot} {x : TorsoPhase} :
    x ∈ oscDomain P ↔ nominalEnergy P x < Rbar P ∧ x ≠ (0, 0) :=
  Iff.rfl

theorem nominalEnergy_mem_Ioo_of_mem_oscDomain {P : Acrobot} {x : TorsoPhase}
    (hx : x ∈ oscDomain P) : nominalEnergy P x ∈ Ioo 0 (Rbar P) :=
  ⟨lt_of_le_of_ne (nominalEnergy_nonneg P x)
    (Ne.symm ((nominalEnergy_eq_zero_iff P x).not.mpr hx.2)), hx.1⟩

theorem energyBand_subset_oscDomain {P : Acrobot} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : R₂ < Rbar P) :
    energyBand P R₁ R₂ ⊆ (oscDomain P : Set TorsoPhase) := by
  intro x hx
  have hE := mem_energyBand_iff.mp hx
  refine ⟨lt_of_le_of_lt hE.2 hR₂, fun h0 ↦ ?_⟩
  have hE0 : nominalEnergy P x = 0 := (nominalEnergy_eq_zero_iff P x).mpr h0
  linarith [hE.1]

theorem angleToReal_mem_Ioo_of_mem_oscDomain {P : Acrobot} {x : TorsoPhase}
    (hx : x ∈ oscDomain P) : angleToReal x.1 ∈ Ioo (-Real.pi) Real.pi := by
  refine ⟨(angleToReal_mem_Ioc x.1).1, lt_of_le_of_ne (angleToReal_mem_Ioc x.1).2 fun hpi ↦ ?_⟩
  have hcos : angleCos x.1 = -1 := by rw [← cos_angleToReal, hpi, Real.cos_pi]
  have hm := P.hm; have hl := P.hl
  have hge : Rbar P ≤ nominalEnergy P x := by
    rw [nominalEnergy_apply, hcos, Rbar_apply]
    have hp : 0 ≤ x.2 ^ 2 / (10 * P.m * P.l ^ 2) := by positivity
    linarith
  exact not_lt_of_ge hge hx.1

/-- Monotone radial level map $s(R) = \arccos(1 - R / (3 m g l))$ (`main.tex:1535-1536`). -/
noncomputable def oscRadialLevel (P : Acrobot) (R : ℝ) : ℝ :=
  Real.arccos (1 - R / (3 * P.m * P.g * P.l))

theorem oscRadialLevel_def :
    oscRadialLevel = fun P R ↦ Real.arccos (1 - R / (3 * P.m * P.g * P.l)) := by
  rfl

@[simp]
theorem oscRadialLevel_apply (P : Acrobot) (R : ℝ) :
    oscRadialLevel P R = Real.arccos (1 - R / (3 * P.m * P.g * P.l)) := by
  rfl

theorem oscRadialLevel_arg_mem_Ioo {P : Acrobot} {R : ℝ} (hR : R ∈ Ioo 0 (Rbar P)) :
    1 - R / (3 * P.m * P.g * P.l) ∈ Ioo (-1) 1 := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have h3 : 0 < 3 * P.m * P.g * P.l := by positivity
  have hR2 : R < 6 * P.m * P.g * P.l := by simpa [Rbar_apply] using hR.2
  have hdiv_pos : 0 < R / (3 * P.m * P.g * P.l) := div_pos hR.1 h3
  have hdiv_lt : R / (3 * P.m * P.g * P.l) < 2 := (div_lt_iff₀ h3).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem oscRadialLevel_mem_Ioo {P : Acrobot} {R : ℝ} (hR : R ∈ Ioo 0 (Rbar P)) :
    oscRadialLevel P R ∈ Ioo 0 Real.pi := by
  have harg := oscRadialLevel_arg_mem_Ioo hR
  exact ⟨Real.arccos_pos.mpr harg.2, Real.arccos_lt_pi.mpr harg.1⟩

theorem monotone_oscRadialLevel (P : Acrobot) : Monotone (oscRadialLevel P) := by
  intro a b hab
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have h3 : 0 < 3 * P.m * P.g * P.l := by positivity
  refine Real.arccos_le_arccos ?_
  have hdiv : a / (3 * P.m * P.g * P.l) ≤ b / (3 * P.m * P.g * P.l) :=
    div_le_div_of_nonneg_right hab h3.le
  linarith

/-- Radial oscillation coordinate $r(q_u, p_u) = \arccos(\cos q_u - p_u^2 / (30 m^2 g l^3))$
(`eq:T1`). -/
noncomputable def oscR (P : Acrobot) (x : TorsoPhase) : ℝ :=
  Real.arccos (angleCos x.1 - x.2 ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3))

theorem oscR_def :
    oscR = fun P x ↦ Real.arccos (angleCos x.1 - x.2 ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3)) := by
  rfl

@[simp]
theorem oscR_apply (P : Acrobot) (x : TorsoPhase) :
    oscR P x = Real.arccos (angleCos x.1 - x.2 ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3)) := by
  rfl

theorem oscR_arg_eq (P : Acrobot) (x : TorsoPhase) :
    angleCos x.1 - x.2 ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3) =
      1 - nominalEnergy P x / (3 * P.m * P.g * P.l) := by
  have hm := P.hm.ne'; have hg := P.hg.ne'; have hl := P.hl.ne'
  rw [nominalEnergy_apply]
  field_simp [hm, hg, hl]
  ring

theorem oscR_eq_oscRadialLevel (P : Acrobot) (x : TorsoPhase) :
    oscR P x = oscRadialLevel P (nominalEnergy P x) := by
  rw [oscR_apply, oscRadialLevel_apply, oscR_arg_eq]

theorem oscR_mem_Ioo {P : Acrobot} {x : TorsoPhase} (hx : x ∈ oscDomain P) :
    oscR P x ∈ Ioo 0 Real.pi := by
  rw [oscR_eq_oscRadialLevel]
  exact oscRadialLevel_mem_Ioo (nominalEnergy_mem_Ioo_of_mem_oscDomain hx)

theorem abs_angleToReal_le_oscR {P : Acrobot} {x : TorsoPhase} (hx : x ∈ oscDomain P) :
    |angleToReal x.1| ≤ oscR P x := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have harg := oscRadialLevel_arg_mem_Ioo (nominalEnergy_mem_Ioo_of_mem_oscDomain hx)
  rw [← oscR_arg_eq] at harg
  have hr : oscR P x ∈ Ioo 0 Real.pi := oscR_mem_Ioo hx
  have hq : angleToReal x.1 ∈ Ioo (-Real.pi) Real.pi := angleToReal_mem_Ioo_of_mem_oscDomain hx
  have hq_abs : |angleToReal x.1| ∈ Icc 0 Real.pi :=
    ⟨abs_nonneg _, (abs_lt.mpr hq).le⟩
  have hcos_le : Real.cos (oscR P x) ≤ Real.cos |angleToReal x.1| := by
    rw [oscR_apply, Real.cos_arccos harg.1.le harg.2.le, Real.cos_abs, cos_angleToReal]
    have hp : 0 ≤ x.2 ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3) := by positivity
    linarith
  by_contra hlt
  have hgt : oscR P x < |angleToReal x.1| := not_le.mp hlt
  exact (not_lt_of_ge hcos_le)
    (Real.strictAntiOn_cos ⟨hr.1.le, hr.2.le⟩ hq_abs hgt)

/-! ### 2. Forward and Inverse Oscillation Charts (`eq:T1`) -/

private lemma sign_mul_abs_self (a : ℝ) : Real.sign a * |a| = a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma sign_mul_pos_right {a b : ℝ} (hb : 0 < b) : Real.sign (a * b) = Real.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb), Real.sign_of_neg ha]
  · simp
  · rw [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos ha]

private lemma sign_neg_real (a : ℝ) : Real.sign (-a) = -Real.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha, Real.sign_of_pos (neg_pos.mpr ha)]; ring
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg (neg_neg_of_pos ha)]

/-- Lifted forward oscillation chart $T : (q_u, p_u) \mapsto (r, \theta)$ (`eq:T1`,
`main.tex:1517-1520`). -/
noncomputable def oscForwardLift (P : Acrobot) (x : ℝ × ℝ) : ℝ × ℝ :=
  let r := Real.arccos (Real.cos x.1 - x.2 ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3))
  (r, Real.arctan2 (-Real.sign x.2 * Real.sqrt (1 - (x.1 / r) ^ 2)) (x.1 / r))

theorem oscForwardLift_def :
    oscForwardLift = fun P x ↦
      let r := Real.arccos (Real.cos x.1 - x.2 ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3))
      (r, Real.arctan2 (-Real.sign x.2 * Real.sqrt (1 - (x.1 / r) ^ 2)) (x.1 / r)) := by
  rfl

@[simp]
theorem oscForwardLift_apply (P : Acrobot) (x : ℝ × ℝ) :
    oscForwardLift P x =
      (let r := Real.arccos (Real.cos x.1 - x.2 ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3))
      (r, Real.arctan2 (-Real.sign x.2 * Real.sqrt (1 - (x.1 / r) ^ 2)) (x.1 / r))) := by
  rfl

/-- Smooth lifted inverse oscillation chart $T^{-1} : (r, \theta) \mapsto (q_u, p_u)$
using the division kernel `oscPhi` (`main.tex:1526-1532`, correcting the parenthesization typo in
`main.tex:1531`). -/
noncomputable def oscInverseLift (P : Acrobot) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1 * Real.cos y.2,
    -Real.sin y.2 * Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3 * oscPhi y.1 (Real.cos y.2)))

theorem oscInverseLift_def :
    oscInverseLift = fun P y ↦
      (y.1 * Real.cos y.2,
        -Real.sin y.2 * Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3 * oscPhi y.1 (Real.cos y.2))) := by
  rfl

@[simp]
theorem oscInverseLift_apply (P : Acrobot) (y : ℝ × ℝ) :
    oscInverseLift P y =
      (y.1 * Real.cos y.2,
        -Real.sin y.2 * Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3 * oscPhi y.1 (Real.cos y.2))) := by
  rfl

theorem oscInverseLift_congr_angle (P : Acrobot) (r : ℝ) {θ₁ θ₂ : ℝ}
    (hθ : (θ₁ : AddCircle (2 * Real.pi)) = (θ₂ : AddCircle (2 * Real.pi))) :
    oscInverseLift P (r, θ₁) = oscInverseLift P (r, θ₂) := by
  have hc : Real.cos θ₁ = Real.cos θ₂ := by
    rw [← angleCos_coe, hθ, angleCos_coe]
  have hs : Real.sin θ₁ = Real.sin θ₂ := by
    rw [← angleSin_coe, hθ, angleSin_coe]
  simp [oscInverseLift_apply, hc, hs]

theorem nominalEnergyLift_oscInverseLift (P : Acrobot) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    nominalEnergyLift P (oscInverseLift P (r, θ)) = 3 * P.m * P.g * P.l * (1 - Real.cos r) := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have hphi_nn : 0 ≤ 30 * P.m ^ 2 * P.g * P.l ^ 3 * oscPhi r (Real.cos θ) :=
    mul_nonneg (by positivity) (oscPhi_cos_pos hr θ).le
  rw [nominalEnergyLift_apply, oscInverseLift_apply]
  dsimp only
  have hsq : (-Real.sin θ *
      Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3 * oscPhi r (Real.cos θ))) ^ 2 =
      30 * P.m ^ 2 * P.g * P.l ^ 3 * (Real.cos (r * Real.cos θ) - Real.cos r) := by
    rw [mul_pow, neg_sq, Real.sq_sqrt hphi_nn, ← sin_sq_mul_oscPhi_cos]
    ring
  rw [hsq]
  field_simp [hm.ne', hl.ne']
  ring

theorem liftToTorsoPhase_oscInverseLift_mem_oscDomain (P : Acrobot) {r : ℝ}
    (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    liftToTorsoPhase (oscInverseLift P (r, θ)) ∈ oscDomain P := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have hE : nominalEnergy P (liftToTorsoPhase (oscInverseLift P (r, θ))) =
      3 * P.m * P.g * P.l * (1 - Real.cos r) := by
    rw [nominalEnergy_liftToTorsoPhase, nominalEnergyLift_oscInverseLift P hr θ]
  have hcos_gt : -1 < Real.cos r := by
    have := Real.strictAntiOn_cos ⟨hr.1.le, hr.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hr.2
    simpa [Real.cos_pi] using this
  have hcos_lt : Real.cos r < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
    simpa [Real.cos_zero] using this
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [hE, Rbar_apply]; nlinarith [mul_pos (mul_pos P.hm P.hg) P.hl]
  · have hE0 : nominalEnergy P (liftToTorsoPhase (oscInverseLift P (r, θ))) = 0 :=
      (nominalEnergy_eq_zero_iff P _).mpr h0
    rw [hE] at hE0
    nlinarith [mul_pos (mul_pos P.hm P.hg) P.hl]

/-- Forward oscillation chart $T : \mathcal{U} \to ]0, \pi[ \times \mathbb{S}^1$ (`eq:T1`). -/
noncomputable def oscForwardMap (P : Acrobot) (u : oscDomain P) :
    cylinderSet (0 : EReal) (Real.pi : EReal) :=
  ⟨liftToCylinder (oscForwardLift P (angleToReal u.1.1, u.1.2)), by
    rw [mem_cylinderSet_iff, liftToCylinder_apply, oscForwardLift_apply]
    dsimp only
    rw [mem_openRadialInterval_iff, ← EReal.coe_zero, EReal.coe_lt_coe_iff,
      EReal.coe_lt_coe_iff, cos_angleToReal]
    exact oscR_mem_Ioo u.2⟩

/-- Inverse oscillation chart $T^{-1} : ]0, \pi[ \times \mathbb{S}^1 \to \mathcal{U}$. -/
noncomputable def oscInverseMap (P : Acrobot)
    (v : cylinderSet (0 : EReal) (Real.pi : EReal)) : oscDomain P :=
  ⟨liftToTorsoPhase (oscInverseLift P (v.1.1, angleToReal v.1.2)), by
    have hv : v.1.1 ∈ Ioo 0 Real.pi := by
      have h := mem_openRadialInterval_iff.mp (mem_cylinderSet_iff.mp v.2)
      exact ⟨EReal.coe_lt_coe_iff.mp (by simpa using h.1), EReal.coe_lt_coe_iff.mp h.2⟩
    exact liftToTorsoPhase_oscInverseLift_mem_oscDomain P hv _⟩

theorem oscInverseMap_val_eq (P : Acrobot) {r : ℝ}
    (hr : r ∈ openRadialInterval (0 : EReal) (Real.pi : EReal)) (θ : ℝ) :
    (oscInverseMap P
      ⟨(r, (θ : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr⟩).1 =
      liftToTorsoPhase (oscInverseLift P (r, θ)) := by
  unfold oscInverseMap
  dsimp only
  rw [oscInverseLift_congr_angle P r (coe_angleToReal _)]

theorem oscInverseLift_oscForwardLift {P : Acrobot} {x : TorsoPhase} (hx : x ∈ oscDomain P) :
    oscInverseLift P (oscForwardLift P (angleToReal x.1, x.2)) = (angleToReal x.1, x.2) := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  set q := angleToReal x.1
  set p := x.2
  set K := 30 * P.m ^ 2 * P.g * P.l ^ 3
  have hK : 0 < K := by positivity
  set r := Real.arccos (Real.cos q - p ^ 2 / K)
  have hr_eq : r = oscR P x := by simp [r, q, p, K, oscR_apply]
  have hr : r ∈ Ioo 0 Real.pi := hr_eq ▸ oscR_mem_Ioo hx
  have hq_le : |q| ≤ r := hr_eq ▸ abs_angleToReal_le_oscR hx
  have hqr_sq : (q / r) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hr.1), ← sq_abs q]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hr.1]; exact hq_le)
  have harg := oscRadialLevel_arg_mem_Ioo (nominalEnergy_mem_Ioo_of_mem_oscDomain hx)
  rw [← oscR_arg_eq, ← cos_angleToReal] at harg
  have hcos_r : Real.cos r = Real.cos q - p ^ 2 / K :=
    Real.cos_arccos harg.1.le harg.2.le
  set s := -Real.sign p * Real.sqrt (1 - (q / r) ^ 2)
  set θ := Real.arctan2 s (q / r)
  have hnorm_sq : (q / r) ^ 2 + s ^ 2 = 1 := by
    by_cases hp : p = 0
    · have hcos_eq : Real.cos r = Real.cos |q| := by
        rw [hcos_r, hp, zero_pow two_ne_zero, zero_div, sub_zero, Real.cos_abs]
      have hq_abs_r : |q| = r := by
        have hq_mem : |q| ∈ Icc 0 Real.pi :=
          ⟨abs_nonneg _, (abs_lt.mpr (angleToReal_mem_Ioo_of_mem_oscDomain hx)).le⟩
        exact Real.strictAntiOn_cos.injOn hq_mem ⟨hr.1.le, hr.2.le⟩ hcos_eq.symm
      have h1 : (q / r) ^ 2 = 1 := by
        rw [div_pow, ← sq_abs q, hq_abs_r, div_self (sq_pos_of_pos hr.1).ne']
      simp [s, hp, h1]
    · have hsign_sq : Real.sign p ^ 2 = 1 := by
        rcases lt_or_gt_of_ne hp with h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      dsimp only [s]
      rw [mul_pow, neg_sq, hsign_sq, one_mul, Real.sq_sqrt (by linarith)]
      ring
  have hcos_θ : Real.cos θ = q / r := by
    have h := Real.norm_mul_cos_arctan2 s (q / r)
    rw [hnorm_sq, Real.sqrt_one, one_mul] at h
    exact h
  have hsin_θ : Real.sin θ = s := by
    have h := Real.norm_mul_sin_arctan2 s (q / r)
    rw [hnorm_sq, Real.sqrt_one, one_mul] at h
    exact h
  change (r * Real.cos θ, -Real.sin θ * Real.sqrt (K * oscPhi r (Real.cos θ))) = (q, p)
  refine Prod.ext ?_ ?_
  · rw [hcos_θ, mul_div_cancel₀ _ hr.1.ne']
  · rw [hsin_θ, hcos_θ]
    dsimp only [s]
    have hsub : (1 - (q / r) ^ 2) * oscPhi r (q / r) = p ^ 2 / K := by
      rw [sub_sq_mul_oscPhi_div hr.1.ne' q, hcos_r]; ring
    have hprod : Real.sqrt (1 - (q / r) ^ 2) * Real.sqrt (K * oscPhi r (q / r)) = |p| := by
      rw [← Real.sqrt_mul (by linarith),
        show (1 - (q / r) ^ 2) * (K * oscPhi r (q / r)) =
          K * ((1 - (q / r) ^ 2) * oscPhi r (q / r)) by ring,
        hsub, mul_div_cancel₀ _ hK.ne', Real.sqrt_sq_eq_abs]
    calc
      -(-Real.sign p * Real.sqrt (1 - (q / r) ^ 2)) * Real.sqrt (K * oscPhi r (q / r))
        = Real.sign p * (Real.sqrt (1 - (q / r) ^ 2) * Real.sqrt (K * oscPhi r (q / r))) := by ring
      _ = Real.sign p * |p| := by rw [hprod]
      _ = p := sign_mul_abs_self p

theorem oscForwardLift_oscInverseLift (P : Acrobot) {r θ : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    oscForwardLift P (oscInverseLift P (r, θ)) = (r, θ) := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  set K := 30 * P.m ^ 2 * P.g * P.l ^ 3
  have hK : 0 < K := by positivity
  have hphi_pos : 0 < oscPhi r (Real.cos θ) := oscPhi_cos_pos hr θ
  have hsqrt_pos : 0 < Real.sqrt (K * oscPhi r (Real.cos θ)) :=
    Real.sqrt_pos.mpr (mul_pos hK hphi_pos)
  set p := -Real.sin θ * Real.sqrt (K * oscPhi r (Real.cos θ))
  have hr_rec : Real.arccos (Real.cos (r * Real.cos θ) - p ^ 2 / K) = r := by
    have hp_sq : p ^ 2 / K = Real.cos (r * Real.cos θ) - Real.cos r := by
      dsimp only [p]
      rw [mul_pow, neg_sq, Real.sq_sqrt (mul_pos hK hphi_pos).le, ← sin_sq_mul_oscPhi_cos]
      field_simp [hK.ne']
    rw [hp_sq, sub_sub_cancel, Real.arccos_cos hr.1.le hr.2.le]
  rw [oscInverseLift_apply, oscForwardLift_apply]
  dsimp only
  change (Real.arccos (Real.cos (r * Real.cos θ) - p ^ 2 / K),
    Real.arctan2 (-Real.sign p *
      Real.sqrt (1 - (r * Real.cos θ / Real.arccos (Real.cos (r * Real.cos θ) - p ^ 2 / K)) ^ 2))
      (r * Real.cos θ / Real.arccos (Real.cos (r * Real.cos θ) - p ^ 2 / K))) = (r, θ)
  rw [hr_rec, mul_div_cancel_left₀ _ hr.1.ne', ← Real.sin_sq, Real.sqrt_sq_eq_abs]
  have hsign_p : -Real.sign p = Real.sign (Real.sin θ) := by
    dsimp only [p]
    rw [sign_mul_pos_right hsqrt_pos, sign_neg_real, neg_neg]
  rw [hsign_p, sign_mul_abs_self, Real.arctan2_sin_cos hθ]

theorem oscInverseMap_oscForwardMap (P : Acrobot) (u : oscDomain P) :
    oscInverseMap P (oscForwardMap P u) = u := by
  apply Subtype.ext
  have hu : u.1 ∈ oscDomain P := u.2
  have hθ_mem : (oscForwardLift P (angleToReal u.1.1, u.1.2)).2 ∈ Ioc (-Real.pi) Real.pi :=
    Real.arctan2_mem_Ioc _ _
  have hθ_eq : angleToReal ((oscForwardLift P (angleToReal u.1.1, u.1.2)).2 :
      AddCircle (2 * Real.pi)) = (oscForwardLift P (angleToReal u.1.1, u.1.2)).2 :=
    angleToReal_coe_eq_self_iff.mpr hθ_mem
  unfold oscInverseMap oscForwardMap
  dsimp only
  rw [liftToCylinder_apply, hθ_eq, Prod.mk.eta, oscInverseLift_oscForwardLift hu,
    liftToTorsoPhase_apply, coe_angleToReal]

theorem oscForwardMap_oscInverseMap (P : Acrobot)
    (v : cylinderSet (0 : EReal) (Real.pi : EReal)) :
    oscForwardMap P (oscInverseMap P v) = v := by
  apply Subtype.ext
  have hv : v.1.1 ∈ Ioo 0 Real.pi := by
    have h := mem_openRadialInterval_iff.mp (mem_cylinderSet_iff.mp v.2)
    exact ⟨EReal.coe_lt_coe_iff.mp (by simpa using h.1), EReal.coe_lt_coe_iff.mp h.2⟩
  set r := v.1.1
  set θ := angleToReal v.1.2
  have hq_mem : r * Real.cos θ ∈ Ioc (-Real.pi) Real.pi := by
    have habs : |r * Real.cos θ| < Real.pi := by
      rw [abs_mul, abs_of_pos hv.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hv.1.le (Real.abs_cos_le_one θ)) hv.2
    exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
  have hq_eq : angleToReal ((r * Real.cos θ : ℝ) : AddCircle (2 * Real.pi)) = r * Real.cos θ :=
    angleToReal_coe_eq_self_iff.mpr hq_mem
  have hq_eq' : angleToReal ((oscInverseLift P (r, θ)).1 : AddCircle (2 * Real.pi)) =
      (oscInverseLift P (r, θ)).1 := hq_eq
  unfold oscForwardMap oscInverseMap
  dsimp only
  rw [liftToTorsoPhase_apply, liftToCylinder_apply, hq_eq', Prod.mk.eta,
    oscForwardLift_oscInverseLift P hv (angleToReal_mem_Ioc v.1.2)]
  exact Prod.ext rfl (coe_angleToReal v.1.2)

/-! ### 3. $C^\infty$ Smoothness, Jacobian Determinant, and `oscChartDiffeo` -/

/-- Jacobian determinant of `oscInverseLift P` at $(r, \theta)$:
$- \sqrt{30 m^2 g l^3} \, r \sin r / (2 \sqrt{\Phi(r, \cos\theta)})$. -/
noncomputable def oscInverseJacDet (P : Acrobot) (r θ : ℝ) : ℝ :=
  -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) * r * Real.sin r /
    (2 * Real.sqrt (oscPhi r (Real.cos θ)))

theorem oscInverseJacDet_def :
    oscInverseJacDet = fun P r θ ↦
      -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) * r * Real.sin r /
        (2 * Real.sqrt (oscPhi r (Real.cos θ))) := by
  rfl

@[simp]
theorem oscInverseJacDet_apply (P : Acrobot) (r θ : ℝ) :
    oscInverseJacDet P r θ =
      -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) * r * Real.sin r /
        (2 * Real.sqrt (oscPhi r (Real.cos θ))) := by
  rfl

theorem oscInverseJacDet_ne_zero (P : Acrobot) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    oscInverseJacDet P r θ ≠ 0 := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have hsinr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hphi : 0 < oscPhi r (Real.cos θ) := oscPhi_cos_pos hr θ
  have hnum : 0 < Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) * r * Real.sin r := by
    have hr0 := hr.1; positivity
  have hden : 0 < 2 * Real.sqrt (oscPhi r (Real.cos θ)) := by positivity
  rw [oscInverseJacDet_apply]
  exact div_ne_zero (by linarith) hden.ne'

private noncomputable def oscJ11 (θ : ℝ) : ℝ := Real.cos θ

private noncomputable def oscJ12 (r θ : ℝ) : ℝ := -r * Real.sin θ

private noncomputable def oscJ21 (P : Acrobot) (r θ : ℝ) : ℝ :=
  -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
    (Real.sin θ * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r /
      (2 * Real.sqrt (oscPhi r (Real.cos θ))))

private noncomputable def oscJ22 (P : Acrobot) (r θ : ℝ) : ℝ :=
  -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
    (r * Real.sin (r * Real.cos θ) / (2 * Real.sqrt (oscPhi r (Real.cos θ))))

private lemma oscJ_det (P : Acrobot) (r θ : ℝ) :
    oscJ11 θ * oscJ22 P r θ - oscJ12 r θ * oscJ21 P r θ = oscInverseJacDet P r θ := by
  dsimp only [oscJ11, oscJ12, oscJ21, oscJ22, oscInverseJacDet]
  have hid := oscPhi_jacobian_identity r θ
  calc
    Real.cos θ * (-Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
          (r * Real.sin (r * Real.cos θ) / (2 * Real.sqrt (oscPhi r (Real.cos θ))))) -
        (-r * Real.sin θ) * (-Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
          (Real.sin θ * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r /
            (2 * Real.sqrt (oscPhi r (Real.cos θ)))))
      = -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
          (Real.cos θ * (r * Real.sin (r * Real.cos θ) /
              (2 * Real.sqrt (oscPhi r (Real.cos θ)))) +
            r * Real.sin θ * (Real.sin θ * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r /
              (2 * Real.sqrt (oscPhi r (Real.cos θ))))) := by ring
    _ = -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
          (r * Real.sin r / (2 * Real.sqrt (oscPhi r (Real.cos θ)))) := by rw [hid]
    _ = -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) * r * Real.sin r /
          (2 * Real.sqrt (oscPhi r (Real.cos θ))) := by ring

private lemma oscInverseLift_eq_sqrt_mul (P : Acrobot) (y : ℝ × ℝ) :
    oscInverseLift P y =
      (y.1 * Real.cos y.2,
        -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
          (Real.sin y.2 * Real.sqrt (oscPhi y.1 (Real.cos y.2)))) := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  rw [oscInverseLift_apply, Real.sqrt_mul (by positivity : 0 ≤ 30 * P.m ^ 2 * P.g * P.l ^ 3)]
  exact Prod.ext rfl (by ring)

theorem contDiffAt_oscInverseLift (P : Acrobot) {y : ℝ × ℝ} (hy : y.1 ∈ Ioo 0 Real.pi) :
    ContDiffAt ℝ ∞ (oscInverseLift P) y := by
  have heq : oscInverseLift P = fun z : ℝ × ℝ ↦
      (z.1 * Real.cos z.2,
        -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
          (Real.sin z.2 * Real.sqrt (oscPhi z.1 (Real.cos z.2)))) :=
    funext (oscInverseLift_eq_sqrt_mul P)
  rw [heq]
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ z.1 * Real.cos z.2) y :=
    contDiff_fst.contDiffAt.mul contDiff_snd.cos.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦
      -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
        (Real.sin z.2 * Real.sqrt (oscPhi z.1 (Real.cos z.2)))) y :=
    contDiffAt_const.mul (contDiff_snd.sin.contDiffAt.mul (contDiffAt_sqrt_oscPhi_cos hy))
  exact h1.prodMk h2

theorem contDiffOn_oscInverseLift (P : Acrobot) :
    ContDiffOn ℝ ∞ (oscInverseLift P) (Ioo 0 Real.pi ×ˢ univ) :=
  fun _ hy ↦ (contDiffAt_oscInverseLift P hy.1).contDiffWithinAt

private noncomputable def oscJacEquiv (P : Acrobot) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let a := oscJ11 θ
  let b := oscJ12 r θ
  let c := oscJ21 P r θ
  let d := oscJ22 P r θ
  let Δ := oscInverseJacDet P r θ
  have hdet : a * d - b * c = Δ := oscJ_det P r θ
  have hΔ : Δ ≠ 0 := oscInverseJacDet_ne_zero P hr θ
  { toFun := fun v ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
    invFun := fun w ↦ ((d * w.1 - b * w.2) / Δ, (-c * w.1 + a * w.2) / Δ)
    map_add' := fun u v ↦ Prod.ext (by simp; ring) (by simp; ring)
    map_smul' := fun t v ↦ Prod.ext (by simp; ring) (by simp; ring)
    left_inv := fun v ↦ Prod.ext
      (by field_simp [hΔ]; rw [← hdet]; ring)
      (by field_simp [hΔ]; rw [← hdet]; ring)
    right_inv := fun w ↦ Prod.ext
      (by field_simp [hΔ]; rw [← hdet]; ring)
      (by field_simp [hΔ]; rw [← hdet]; ring)
    continuous_toFun :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).prodMk
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    continuous_invFun :=
      (((continuous_const.mul continuous_fst).sub
          (continuous_const.mul continuous_snd)).div_const Δ).prodMk
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).div_const Δ) }

private lemma hasFDerivAt_oscInverseLift (P : Acrobot) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    HasFDerivAt (oscInverseLift P) (oscJacEquiv P hr θ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (r, θ) := by
  have hdiff : DifferentiableAt ℝ (oscInverseLift P) (r, θ) :=
    (contDiffAt_oscInverseLift P hr).differentiableAt (by simp)
  have hfd := hdiff.hasFDerivAt
  have h10 : fderiv ℝ (oscInverseLift P) (r, θ) (1, 0) = (oscJ11 θ, oscJ21 P r θ) := by
    have hcomp := HasFDerivAt.comp_hasDerivAt r hfd
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r θ))
    have hdir : HasDerivAt (fun r' ↦ oscInverseLift P (r', θ)) (oscJ11 θ, oscJ21 P r θ) r := by
      have heq : (fun r' ↦ oscInverseLift P (r', θ)) = fun r' ↦
          (r' * Real.cos θ,
            -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
              (Real.sin θ * Real.sqrt (oscPhi r' (Real.cos θ)))) :=
        funext fun r' ↦ oscInverseLift_eq_sqrt_mul P (r', θ)
      rw [heq]
      have hd1 : HasDerivAt (fun r' : ℝ ↦ r' * Real.cos θ) (oscJ11 θ) r := by
        simpa [oscJ11] using (hasDerivAt_id' r).mul_const (Real.cos θ)
      have hd2 := (hasDerivAt_sin_mul_sqrt_oscPhi_cos_left hr θ).const_mul
        (-Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3))
      exact HasDerivAt.prodMk hd1 hd2
    exact hcomp.unique hdir
  have h01 : fderiv ℝ (oscInverseLift P) (r, θ) (0, 1) = (oscJ12 r θ, oscJ22 P r θ) := by
    have hcomp := HasFDerivAt.comp_hasDerivAt θ hfd
      ((hasDerivAt_const θ r).prodMk (hasDerivAt_id' θ))
    have hdir : HasDerivAt (fun θ' ↦ oscInverseLift P (r, θ')) (oscJ12 r θ, oscJ22 P r θ) θ := by
      have heq : (fun θ' ↦ oscInverseLift P (r, θ')) = fun θ' ↦
          (r * Real.cos θ',
            -Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
              (Real.sin θ' * Real.sqrt (oscPhi r (Real.cos θ')))) :=
        funext fun θ' ↦ oscInverseLift_eq_sqrt_mul P (r, θ')
      rw [heq]
      have hd1 : HasDerivAt (fun θ' : ℝ ↦ r * Real.cos θ') (oscJ12 r θ) θ :=
        ((Real.hasDerivAt_cos θ).const_mul r).congr_deriv (by dsimp [oscJ12]; ring)
      have hd2 := (hasDerivAt_sin_mul_sqrt_oscPhi_cos hr θ).const_mul
        (-Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3))
      exact HasDerivAt.prodMk hd1 hd2
    exact hcomp.unique hdir
  have hL_eq :
      fderiv ℝ (oscInverseLift P) (r, θ) = (oscJacEquiv P hr θ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, h10, h01]
    exact Prod.ext (by dsimp [oscJacEquiv]; ring) (by dsimp [oscJacEquiv]; ring)
  exact hL_eq ▸ hfd

private lemma contMDiff_oscInverseMap (P : Acrobot) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (oscInverseMap P) := by
  intro v₀
  change ChartedSpace.LiftPropWithinAt
    (ContDiffWithinAtProp (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞) (oscInverseMap P) univ v₀
  rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
  change ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (Subtype.val ∘ oscInverseMap P) v₀
  have hv₀_r : v₀.1.1 ∈ Ioo 0 Real.pi := by
    have h := mem_openRadialInterval_iff.mp (mem_cylinderSet_iff.mp v₀.2)
    exact ⟨EReal.coe_lt_coe_iff.mp (by simpa using h.1), EReal.coe_lt_coe_iff.mp h.2⟩
  let sec : ℝ × AddCircle (2 * Real.pi) → ℝ × ℝ := fun v ↦ (v.1, extChartAt 𝓘(ℝ) v₀.1.2 v.2)
  have hmem : v₀.1.2 ∈ (chartAt ℝ v₀.1.2).source := mem_chart_source ℝ v₀.1.2
  have hsec_md : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ sec v₀.1 := by
    have hch : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (extChartAt 𝓘(ℝ) v₀.1.2) v₀.1.2 :=
      contMDiffAt_extChartAt' (n := ∞) hmem
    exact ContMDiffAt.prodMk_space contMDiffAt_fst (hch.comp v₀.1 contMDiffAt_snd)
  have hcomp_md : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      ((liftToTorsoPhase ∘ oscInverseLift P) ∘ sec ∘ Subtype.val) v₀ := by
    have hinv_md : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (oscInverseLift P) (sec v₀.1) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_oscInverseLift P hv₀_r)
    have h1 := contMDiff_liftToTorsoPhase.contMDiffAt.comp (sec v₀.1) hinv_md
    exact (h1.comp v₀.1 hsec_md).comp v₀ contMDiff_subtype_val.contMDiffAt
  refine hcomp_md.congr_of_eventuallyEq ?_
  have hopen : IsOpen {v : cylinderSet (0 : EReal) (Real.pi : EReal) |
      v.1.2 ∈ (chartAt ℝ v₀.1.2).source} :=
    (chartAt ℝ v₀.1.2).open_source.preimage (continuous_snd.comp continuous_subtype_val)
  filter_upwards [hopen.mem_nhds hmem] with v hv
  have hv_ext : v.1.2 ∈ (extChartAt 𝓘(ℝ) v₀.1.2).source := by simpa [extChartAt_source] using hv
  have hcoe : ((extChartAt 𝓘(ℝ) v₀.1.2 v.1.2 : ℝ) : AddCircle (2 * Real.pi)) = v.1.2 :=
    AddCircle.coe_extChartAt_apply v₀.1.2 hv_ext
  have hv_r : v.1.1 ∈ openRadialInterval (0 : EReal) (Real.pi : EReal) :=
    mem_cylinderSet_iff.mp v.2
  have heq_v : v = ⟨(v.1.1, ((extChartAt 𝓘(ℝ) v₀.1.2 v.1.2 : ℝ) : AddCircle (2 * Real.pi))),
      mem_cylinderSet_iff.mpr hv_r⟩ := Subtype.ext (Prod.ext rfl hcoe.symm)
  exact (congrArg (fun w ↦ (oscInverseMap P w).1) heq_v).trans (oscInverseMap_val_eq P hv_r _)

private lemma contMDiff_oscForwardMap (P : Acrobot) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (oscForwardMap P) := by
  intro u₀
  change ChartedSpace.LiftPropWithinAt
    (ContDiffWithinAtProp (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞) (oscForwardMap P) univ u₀
  rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
  change ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (Subtype.val ∘ oscForwardMap P) u₀
  set x₀ : ℝ × ℝ := (angleToReal u₀.1.1, u₀.1.2)
  set y₀ : ℝ × ℝ := oscForwardLift P x₀
  have hy₀_r : y₀.1 ∈ Ioo 0 Real.pi := by
    have h := mem_openRadialInterval_iff.mp (mem_cylinderSet_iff.mp (oscForwardMap P u₀).2)
    have h1 : (oscForwardMap P u₀).1.1 = y₀.1 := by
      unfold oscForwardMap; dsimp only; rw [liftToCylinder_apply]
    rw [← h1]
    exact ⟨EReal.coe_lt_coe_iff.mp (by simpa using h.1), EReal.coe_lt_coe_iff.mp h.2⟩
  have hinv_y₀ : oscInverseLift P y₀ = x₀ := oscInverseLift_oscForwardLift u₀.2
  have hcd : ContDiffAt ℝ ∞ (oscInverseLift P) y₀ := contDiffAt_oscInverseLift P hy₀_r
  have hfd : HasFDerivAt (oscInverseLift P)
      (oscJacEquiv P hy₀_r y₀.2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y₀ :=
    hasFDerivAt_oscInverseLift P hy₀_r y₀.2
  have hne0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  let H := hcd.toOpenPartialHomeomorph (oscInverseLift P) hfd hne0
  let g : ℝ × ℝ → ℝ × ℝ := hcd.localInverse hfd hne0
  have hg_cd : ContDiffAt ℝ ∞ g x₀ := hinv_y₀ ▸ hcd.to_localInverse hfd hne0
  have hg_at : g x₀ = y₀ := hinv_y₀ ▸ hcd.localInverse_apply_image hfd hne0
  have hx₀_tgt : x₀ ∈ H.target := hinv_y₀ ▸ hcd.image_mem_toOpenPartialHomeomorph_target hfd hne0
  have hg_right : ∀ x ∈ H.target, oscInverseLift P (g x) = x := fun x hx ↦ H.right_inv hx
  set c : ℝ := angleToReal u₀.1.1 - extChartAt 𝓘(ℝ) u₀.1.1 u₀.1.1
  have hmem_u₀ : u₀.1.1 ∈ (chartAt ℝ u₀.1.1).source := mem_chart_source ℝ u₀.1.1
  have hcoe_u₀ : ((extChartAt 𝓘(ℝ) u₀.1.1 u₀.1.1 : ℝ) : AddCircle (2 * Real.pi)) = u₀.1.1 :=
    AddCircle.coe_extChartAt_apply u₀.1.1 (by simp)
  have hc_coe : (c : AddCircle (2 * Real.pi)) = 0 := by
    dsimp only [c]
    rw [AddCircle.coe_sub, coe_angleToReal, hcoe_u₀, sub_self]
  let sec : TorsoPhase → ℝ × ℝ := fun x ↦ (extChartAt 𝓘(ℝ) u₀.1.1 x.1 + c, x.2)
  have hsec_at : sec u₀.1 = x₀ := Prod.ext (by dsimp [sec, c, x₀]; ring) rfl
  have hsec_md : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ sec u₀.1 := by
    have hch : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (extChartAt 𝓘(ℝ) u₀.1.1) u₀.1.1 :=
      contMDiffAt_extChartAt' (n := ∞) hmem_u₀
    have hadd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t + c) (extChartAt 𝓘(ℝ) u₀.1.1 u₀.1.1) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiff_id.add contDiff_const).contDiffAt
    have hfst : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun x : TorsoPhase ↦ extChartAt 𝓘(ℝ) u₀.1.1 x.1 + c) u₀.1 :=
      hadd.comp u₀.1 (hch.comp u₀.1 contMDiffAt_fst)
    exact ContMDiffAt.prodMk_space hfst contMDiffAt_snd
  have hcomp_md : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      ((liftToCylinder ∘ g) ∘ sec ∘ Subtype.val) u₀ := by
    have hg_md : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g (sec u₀.1) :=
      hsec_at.symm ▸ contMDiffAt_iff_contDiffAt.mpr hg_cd
    have h1 := contMDiff_liftToCylinder.contMDiffAt.comp (sec u₀.1) hg_md
    exact (h1.comp u₀.1 hsec_md).comp u₀ contMDiff_subtype_val.contMDiffAt
  refine hcomp_md.congr_of_eventuallyEq ?_
  have hsec_cont : ContinuousAt sec u₀.1 := hsec_md.continuousAt
  have hsec_sub : ContinuousAt (sec ∘ Subtype.val) u₀ :=
    hsec_cont.comp continuous_subtype_val.continuousAt
  have h1 : ∀ᶠ u : oscDomain P in 𝓝 u₀, u.1.1 ∈ (chartAt ℝ u₀.1.1).source :=
    ((chartAt ℝ u₀.1.1).open_source.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
      hmem_u₀
  have h2 : ∀ᶠ u : oscDomain P in 𝓝 u₀, sec u.1 ∈ H.target := by
    have hmem_tgt : H.target ∈ 𝓝 (sec u₀.1) := by
      rw [hsec_at]; exact H.open_target.mem_nhds hx₀_tgt
    exact hsec_sub.preimage_mem_nhds hmem_tgt
  have h3 : ∀ᶠ u : oscDomain P in 𝓝 u₀, (g (sec u.1)).1 ∈ Ioo 0 Real.pi := by
    have hg_cont : ContinuousAt g ((sec ∘ Subtype.val) u₀) := by
      change ContinuousAt g (sec u₀.1)
      rw [hsec_at]; exact hg_cd.continuousAt
    have hgc : ContinuousAt (fun u : oscDomain P ↦ (g (sec u.1)).1) u₀ :=
      (hg_cont.comp hsec_sub).fst
    exact hgc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa [hsec_at, hg_at] using hy₀_r))
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
  have hlift : liftToTorsoPhase (sec u.1) = u.1 := by
    rw [liftToTorsoPhase_apply]
    refine Prod.ext ?_ rfl
    dsimp only [sec]
    rw [AddCircle.coe_add, hc_coe, add_zero,
      AddCircle.coe_extChartAt_apply u₀.1.1 (by simpa [extChartAt_source] using hu1)]
  have hr_open : (g (sec u.1)).1 ∈ openRadialInterval (0 : EReal) (Real.pi : EReal) := by
    rw [mem_openRadialInterval_iff, ← EReal.coe_zero, EReal.coe_lt_coe_iff,
      EReal.coe_lt_coe_iff]
    exact hu3
  have hr_cyl : (liftToCylinder (g (sec u.1))).1 ∈
      openRadialInterval (0 : EReal) (Real.pi : EReal) := by
    rw [liftToCylinder_apply]; exact hr_open
  let v : cylinderSet (0 : EReal) (Real.pi : EReal) :=
    ⟨liftToCylinder (g (sec u.1)), mem_cylinderSet_iff.mpr hr_cyl⟩
  have hinv_v : oscInverseMap P v = u := by
    apply Subtype.ext
    have hv_eq : v = ⟨((g (sec u.1)).1, ((g (sec u.1)).2 : AddCircle (2 * Real.pi))),
        mem_cylinderSet_iff.mpr hr_open⟩ := Subtype.ext (liftToCylinder_apply _)
    rw [hv_eq, oscInverseMap_val_eq P hr_open, hg_right _ hu2, hlift]
  have hfwd := congrArg (fun w ↦ (oscForwardMap P w).1) hinv_v
  rw [oscForwardMap_oscInverseMap P v] at hfwd
  exact hfwd.symm

/-- $C^\infty$ oscillation coordinate diffeomorphism
$T : \mathcal{U} \xrightarrow{\sim} ]0, \pi[ \times \mathbb{S}^1$
(`eq:T1`, `main.tex:1508-1539`). -/
noncomputable def oscChartDiffeo (P : Acrobot) :
    oscDomain P ≃ₘ^∞⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯
      cylinderSet (0 : EReal) (Real.pi : EReal) where
  toFun := oscForwardMap P
  invFun := oscInverseMap P
  left_inv := oscInverseMap_oscForwardMap P
  right_inv := oscForwardMap_oscInverseMap P
  contMDiff_toFun := contMDiff_oscForwardMap P
  contMDiff_invFun := contMDiff_oscInverseMap P

@[simp]
theorem oscChartDiffeo_apply (P : Acrobot) (u : oscDomain P) :
    oscChartDiffeo P u = oscForwardMap P u := by
  rfl

@[simp]
theorem oscChartDiffeo_symm_apply (P : Acrobot)
    (v : cylinderSet (0 : EReal) (Real.pi : EReal)) :
    (oscChartDiffeo P).symm v = oscInverseMap P v := by
  rfl

theorem oscChartDiffeo_fst (P : Acrobot) (u : oscDomain P) :
    (oscChartDiffeo P u).1.1 = oscR P u.1 := by
  rw [oscChartDiffeo_apply]
  unfold oscForwardMap
  dsimp only
  rw [liftToCylinder_apply, oscForwardLift_apply]
  dsimp only
  rw [cos_angleToReal, oscR_apply]

/-- Level-set image identity $T(E_R) = \{(r, \theta) \in \mathcal{V} : r = s(R)\}$ for all
$R \in (0, \bar{R})$ (`main.tex:1534-1539`). -/
theorem oscChartDiffeo_energyLevel (P : Acrobot) {R : ℝ} (hR : R ∈ Ioo 0 (Rbar P)) :
    Subtype.val '' (oscChartDiffeo P '' {u : oscDomain P | (u : TorsoPhase) ∈ energyLevel P R}) =
      {v : ℝ × AddCircle (2 * Real.pi) |
        v ∈ (cylinderSet (0 : EReal) (Real.pi : EReal) : Set _) ∧ v.1 = oscRadialLevel P R} := by
  ext v
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨(oscChartDiffeo P u).2, ?_⟩
    rw [oscChartDiffeo_fst, oscR_eq_oscRadialLevel, mem_energyLevel_iff.mp hu]
  · rintro ⟨hv, hvr⟩
    let w : cylinderSet (0 : EReal) (Real.pi : EReal) := ⟨v, hv⟩
    let u : oscDomain P := (oscChartDiffeo P).symm w
    refine ⟨w, ⟨u, ?_, (oscChartDiffeo P).apply_symm_apply w⟩, rfl⟩
    have hE_mem := nominalEnergy_mem_Ioo_of_mem_oscDomain u.2
    have harg1 := oscRadialLevel_arg_mem_Ioo hE_mem
    have harg2 := oscRadialLevel_arg_mem_Ioo hR
    have hr_eq : oscRadialLevel P (nominalEnergy P u.1) = oscRadialLevel P R := by
      rw [← oscR_eq_oscRadialLevel, ← oscChartDiffeo_fst, (oscChartDiffeo P).apply_symm_apply]
      exact hvr
    have hcos_eq := congrArg Real.cos hr_eq
    rw [oscRadialLevel_apply, oscRadialLevel_apply,
      Real.cos_arccos harg1.1.le harg1.2.le, Real.cos_arccos harg2.1.le harg2.2.le] at hcos_eq
    have hm := P.hm; have hg := P.hg; have hl := P.hl
    have h3 : 0 < 3 * P.m * P.g * P.l := by positivity
    change u.1 ∈ energyLevel P R
    rw [mem_energyLevel_iff]
    exact (div_left_inj₀ h3.ne').mp (by linarith)

/-! ### 4. Transformed Oscillation Vector Field and Exact First-Order Drift -/

/-- Transformed radial vector field $f_r(r, \theta, I)$ in oscillation coordinates. -/
noncomputable def frOsc (P : Acrobot) (qBar r θ I : ℝ) : ℝ :=
  let v := acrobotConstrainedFieldLift P qBar I (oscInverseLift P (r, θ))
  (oscJ22 P r θ * v.1 - oscJ12 r θ * v.2) / oscInverseJacDet P r θ

/-- Transformed angular vector field $f_\theta(r, \theta, I)$ in oscillation coordinates. -/
noncomputable def fθOsc (P : Acrobot) (qBar r θ I : ℝ) : ℝ :=
  let v := acrobotConstrainedFieldLift P qBar I (oscInverseLift P (r, θ))
  (-oscJ21 P r θ * v.1 + oscJ11 θ * v.2) / oscInverseJacDet P r θ

theorem fderiv_oscInverseLift_oscField (P : Acrobot) (qBar : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    (θ I : ℝ) :
    fderiv ℝ (oscInverseLift P) (r, θ) (frOsc P qBar r θ I, fθOsc P qBar r θ I) =
      acrobotConstrainedFieldLift P qBar I (oscInverseLift P (r, θ)) := by
  rw [(hasFDerivAt_oscInverseLift P hr θ).fderiv]
  exact (oscJacEquiv P hr θ).apply_symm_apply
    (acrobotConstrainedFieldLift P qBar I (oscInverseLift P (r, θ)))

theorem transformsConstrainedDynamics_oscChartDiffeo (P : Acrobot) (qBar : ℝ) :
    TransformsConstrainedDynamics P qBar (oscDomain P) (0 : EReal) (Real.pi : EReal)
      (oscChartDiffeo P) (frOsc P qBar) (fθOsc P qBar) := by
  refine transformsConstrainedDynamics_of_symm_lift P qBar (oscDomain P) (0 : EReal)
    (Real.pi : EReal) (by simp) (oscChartDiffeo P) (frOsc P qBar) (fθOsc P qBar)
    (oscInverseLift P) ?_ ?_ ?_
  · intro r hr θ
    exact (oscInverseMap_val_eq P hr θ).symm
  · intro r hr θ
    have hr' : r ∈ Ioo 0 Real.pi := by
      rwa [show (0 : EReal) = ((0 : ℝ) : EReal) by rfl, openRadialInterval_coe_coe] at hr
    exact (contDiffAt_oscInverseLift P hr').differentiableAt (by simp)
  · intro r hr θ I
    have hr' : r ∈ Ioo 0 Real.pi := by
      rwa [show (0 : EReal) = ((0 : ℝ) : EReal) by rfl, openRadialInterval_coe_coe] at hr
    exact fderiv_oscInverseLift_oscField P qBar hr' θ I

/-- Nominal radial component vanishes identically: $f_r(r, \theta, 0) = 0$ (`main.tex:1545`). -/
theorem frOsc_zero (P : Acrobot) (qBar : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    frOsc P qBar r θ 0 = 0 := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have hK_nn : 0 ≤ 30 * P.m ^ 2 * P.g * P.l ^ 3 := by positivity
  have hphi_pos : 0 < oscPhi r (Real.cos θ) := oscPhi_cos_pos hr θ
  have hsqrt_phi : Real.sqrt (oscPhi r (Real.cos θ)) ≠ 0 := (Real.sqrt_pos.mpr hphi_pos).ne'
  rw [frOsc, acrobotConstrainedFieldLift_I_zero, oscInverseLift_eq_sqrt_mul]
  dsimp only [oscJ22, oscJ12]
  have hnum : (-Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
        (r * Real.sin (r * Real.cos θ) / (2 * Real.sqrt (oscPhi r (Real.cos θ))))) *
        (-Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
          (Real.sin θ * Real.sqrt (oscPhi r (Real.cos θ))) / (5 * P.m * P.l ^ 2)) -
      (-r * Real.sin θ) * (-3 * P.m * P.g * P.l * Real.sin (r * Real.cos θ)) = 0 := by
    have hKsq : Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) ^ 2 =
        30 * P.m ^ 2 * P.g * P.l ^ 3 := Real.sq_sqrt hK_nn
    field_simp [hsqrt_phi, hm.ne', hl.ne']
    rw [hKsq]
    ring
  rw [hnum, zero_div]

private lemma fθOsc_zero_num (P : Acrobot) (qBar : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    -oscJ21 P r θ * (acrobotConstrainedFieldLift P qBar 0 (oscInverseLift P (r, θ))).1 +
      oscJ11 θ * (acrobotConstrainedFieldLift P qBar 0 (oscInverseLift P (r, θ))).2 =
      -3 * P.m * P.g * P.l * Real.sin r := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have hK_nn : 0 ≤ 30 * P.m ^ 2 * P.g * P.l ^ 3 := by positivity
  have hKsq : Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) ^ 2 = 30 * P.m ^ 2 * P.g * P.l ^ 3 :=
    Real.sq_sqrt hK_nn
  have hsqrt_phi : Real.sqrt (oscPhi r (Real.cos θ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)).ne'
  have hrel : Real.sin θ ^ 2 * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r =
      Real.sin r - Real.cos θ * Real.sin (r * Real.cos θ) := by
    rw [Real.sin_sq]; exact one_sub_sq_mul_deriv_oscPhi_left r (Real.cos θ)
  rw [acrobotConstrainedFieldLift_I_zero, oscInverseLift_eq_sqrt_mul]
  dsimp only [oscJ21, oscJ11]
  have hstep : -(-Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
        (Real.sin θ * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r /
          (2 * Real.sqrt (oscPhi r (Real.cos θ))))) *
        (-Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) *
          (Real.sin θ * Real.sqrt (oscPhi r (Real.cos θ))) / (5 * P.m * P.l ^ 2)) =
      -3 * P.m * P.g * P.l * (Real.sin θ ^ 2 * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r) := by
    field_simp [hsqrt_phi, hm.ne', hl.ne']
    rw [hKsq]
    ring
  rw [hstep, hrel]
  ring

/-- Exact smooth nominal angular velocity
$f_\theta(r, \theta, 0) = \sqrt{6 g / (5 l)} \, \sqrt{\Phi(r, \cos\theta)} / r$
(`eqn:theta-dot-nom-osc`, `eqn:theta-dot-limit`). -/
theorem fθOsc_zero (P : Acrobot) (qBar : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    fθOsc P qBar r θ 0 =
      Real.sqrt (6 * P.g / (5 * P.l)) * Real.sqrt (oscPhi r (Real.cos θ)) / r := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl; have hr0 := hr.1
  have hsinr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hphi : 0 < oscPhi r (Real.cos θ) := oscPhi_cos_pos hr θ
  have hsqrt_phi : 0 < Real.sqrt (oscPhi r (Real.cos θ)) := Real.sqrt_pos.mpr hphi
  have hK_pos : 0 < Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) := by positivity
  unfold fθOsc
  dsimp only
  rw [fθOsc_zero_num P qBar hr θ, oscInverseJacDet_apply]
  have hratio : 6 * P.m * P.g * P.l / Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) =
      Real.sqrt (6 * P.g / (5 * P.l)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hm.ne', hg.ne', hl.ne']
    ring
  rw [← hratio]
  field_simp [hK_pos.ne', hr0.ne', hsinr.ne', hsqrt_phi.ne']
  ring

theorem fθOsc_zero_pos (P : Acrobot) (qBar : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    0 < fθOsc P qBar r θ 0 := by
  rw [fθOsc_zero P qBar hr θ]
  have hg := P.hg; have hl := P.hl; have hr0 := hr.1
  have hphi : 0 < oscPhi r (Real.cos θ) := oscPhi_cos_pos hr θ
  positivity

/-- Away from $\sin\theta = 0$, $f_\theta(r, \theta, 0)$ matches `eqn:theta-dot-nom-osc`. -/
theorem fθOsc_zero_eq_paper (P : Acrobot) (qBar : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) :
    fθOsc P qBar r θ 0 =
      Real.sqrt (6 * P.g / (5 * P.l)) *
        Real.sqrt ((Real.cos (r * Real.cos θ) - Real.cos r) / (r ^ 2 * Real.sin θ ^ 2)) := by
  rw [fθOsc_zero P qBar hr θ]
  have hdiv : (Real.cos (r * Real.cos θ) - Real.cos r) / (r ^ 2 * Real.sin θ ^ 2) =
      oscPhi r (Real.cos θ) / r ^ 2 := by
    rw [← sin_sq_mul_oscPhi_cos]
    field_simp [hr.1.ne', hθ]
  rw [hdiv, Real.sqrt_div (oscPhi_cos_pos hr θ).le, Real.sqrt_sq hr.1.le, mul_div_assoc]

/-- Removable-singularity value at $\theta = 0$ (`eqn:theta-dot-limit`). -/
theorem fθOsc_zero_at_zero (P : Acrobot) (qBar : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    fθOsc P qBar r 0 0 = Real.sqrt (6 * P.g * Real.sin r / (10 * P.l * r)) := by
  rw [fθOsc_zero P qBar hr 0, Real.cos_zero, oscPhi_one]
  have hg := P.hg; have hl := P.hl; have hr0 := hr.1
  have hsinr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp [hl.ne', hr0.ne']
  ring

/-- Removable-singularity value at $\theta = \pi$ (`eqn:theta-dot-limit`). -/
theorem fθOsc_zero_at_pi (P : Acrobot) (qBar : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    fθOsc P qBar r Real.pi 0 = Real.sqrt (6 * P.g * Real.sin r / (10 * P.l * r)) := by
  rw [fθOsc_zero P qBar hr Real.pi, Real.cos_pi, oscPhi_neg_one]
  have hg := P.hg; have hl := P.hl; have hr0 := hr.1
  have hsinr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp [hl.ne', hr0.ne']
  ring

private lemma hasDerivAt_acrobotField_I_zero (P : Acrobot) (qBar : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun I ↦ (acrobotConstrainedFieldLift P qBar I x).1)
        ((6 / 5 : ℝ) * P.m * P.g * P.l * qBar * Real.sin x.1) 0 ∧
      HasDerivAt (fun I ↦ (acrobotConstrainedFieldLift P qBar I x).2)
        (-P.m * P.g * P.l * qBar * x.2 * Real.cos x.1) 0 := by
  have hm := P.hm; have hl := P.hl
  have hqa : HasDerivAt (fun I : ℝ ↦ acrobotConstraintF qBar I x.2) (qBar * x.2) 0 := by
    have hmul : HasDerivAt (fun I : ℝ ↦ I * x.2) x.2 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const x.2
    have harctan : HasDerivAt (fun I : ℝ ↦ Real.arctan (I * x.2)) x.2 0 :=
      hmul.arctan.congr_deriv (by simp)
    have hfun : (fun I : ℝ ↦ acrobotConstraintF qBar I x.2) =
        fun I ↦ qBar * Real.arctan (I * x.2) :=
      funext fun I ↦ acrobotConstraintF_apply qBar I x.2
    rw [hfun]
    exact harctan.const_mul qBar
  have hca : HasDerivAt (fun I : ℝ ↦ Real.cos (acrobotConstraintF qBar I x.2)) 0 0 :=
    hqa.cos.congr_deriv (by simp [acrobotConstraintF_apply])
  have hsua : HasDerivAt
      (fun I : ℝ ↦ 2 * Real.sin x.1 + Real.sin (x.1 + acrobotConstraintF qBar I x.2))
      (Real.cos x.1 * (qBar * x.2)) 0 := by
    have hadd : HasDerivAt (fun I : ℝ ↦ x.1 + acrobotConstraintF qBar I x.2) (qBar * x.2) 0 :=
      hqa.const_add x.1
    have hsin : HasDerivAt (fun I : ℝ ↦ Real.sin (x.1 + acrobotConstraintF qBar I x.2))
        (Real.cos x.1 * (qBar * x.2)) 0 :=
      hadd.sin.congr_deriv (by simp [acrobotConstraintF_apply])
    exact (hasDerivAt_const (0 : ℝ) (2 * Real.sin x.1)).fun_add hsin |>.congr_deriv (by ring)
  have hIp : HasDerivAt (fun I : ℝ ↦ 1 + I ^ 2 * x.2 ^ 2) 0 0 := by
    have hsq : HasDerivAt (fun I : ℝ ↦ I ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      (hsq.fun_mul (hasDerivAt_const (0 : ℝ) (x.2 ^ 2)))).congr_deriv (by simp)
  have hprod_I : HasDerivAt (fun I : ℝ ↦ I *
      ((2 * Real.sin x.1 + Real.sin (x.1 + acrobotConstraintF qBar I x.2)) *
        (1 + Real.cos (acrobotConstraintF qBar I x.2)))) (6 * Real.sin x.1) 0 := by
    have hfac := hsua.fun_mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hca)
    have h1 := (hasDerivAt_id' (0 : ℝ)).fun_mul hfac
    refine h1.congr_deriv ?_
    simp [acrobotConstraintF_apply]
    ring
  have hnum : HasDerivAt (fun I : ℝ ↦
      (1 + I ^ 2 * x.2 ^ 2) * x.2 +
        P.m ^ 2 * P.g * P.l ^ 3 * qBar * I *
          (2 * Real.sin x.1 + Real.sin (x.1 + acrobotConstraintF qBar I x.2)) *
          (1 + Real.cos (acrobotConstraintF qBar I x.2)))
      (6 * P.m ^ 2 * P.g * P.l ^ 3 * qBar * Real.sin x.1) 0 := by
    have hterm2 : HasDerivAt (fun I : ℝ ↦
        P.m ^ 2 * P.g * P.l ^ 3 * qBar * I *
          (2 * Real.sin x.1 + Real.sin (x.1 + acrobotConstraintF qBar I x.2)) *
          (1 + Real.cos (acrobotConstraintF qBar I x.2)))
        (6 * P.m ^ 2 * P.g * P.l ^ 3 * qBar * Real.sin x.1) 0 :=
      (((hasDerivAt_const (0 : ℝ) (P.m ^ 2 * P.g * P.l ^ 3 * qBar)).fun_mul
        hprod_I).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_deriv
        (by ring)
    exact ((hIp.fun_mul (hasDerivAt_const (0 : ℝ) x.2)).fun_add hterm2).congr_deriv (by ring)
  have hden : HasDerivAt (fun I : ℝ ↦
      P.m * P.l ^ 2 * (1 + I ^ 2 * x.2 ^ 2) *
        (3 + 2 * Real.cos (acrobotConstraintF qBar I x.2))) 0 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) (P.m * P.l ^ 2)).fun_mul hIp).fun_mul
      ((hasDerivAt_const (0 : ℝ) (3 : ℝ)).fun_add
        ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_mul hca))
    exact h1.congr_deriv (by ring)
  have hden0 : P.m * P.l ^ 2 * (1 + (0 : ℝ) ^ 2 * x.2 ^ 2) *
      (3 + 2 * Real.cos (acrobotConstraintF qBar 0 x.2)) ≠ 0 := by
    simp only [acrobotConstraintF_apply, zero_mul, Real.arctan_zero, mul_zero, Real.cos_zero,
      zero_pow two_ne_zero, add_zero, mul_one]
    positivity
  refine ⟨?_, ?_⟩
  · simp_rw [acrobotConstrainedFieldLift_apply]
    refine (hnum.fun_div hden hden0).congr_deriv ?_
    simp only [acrobotConstraintF_apply, zero_mul, Real.arctan_zero, mul_zero, Real.cos_zero,
      zero_pow two_ne_zero, add_zero, mul_one]
    field_simp [hm.ne', hl.ne']
    ring
  · simp_rw [acrobotConstrainedFieldLift_apply]
    exact ((hasDerivAt_const (0 : ℝ) (-P.m * P.g * P.l)).fun_mul hsua).congr_deriv (by ring)

/-- Exact first-order drift derivative
$\partial_I (f_r(r, \theta, I) / f_\theta(r, \theta, I))\big|_{I=0} =
L \, a_{\mathrm{smooth}}(r, \theta)$ (`main.tex:1565-1577`). -/
theorem deriv_frOsc_div_fθOsc_zero (P : Acrobot) (qBar : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    (θ : ℝ) :
    deriv (fun I' ↦ frOsc P qBar r θ I' / fθOsc P qBar r θ I') 0 =
      oscConstantL P qBar * aIntegrandSmooth r θ := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have hsinr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hphi : 0 < oscPhi r (Real.cos θ) := oscPhi_cos_pos hr θ
  have hsqrt_phi : Real.sqrt (oscPhi r (Real.cos θ)) ≠ 0 := (Real.sqrt_pos.mpr hphi).ne'
  have hΔ : oscInverseJacDet P r θ ≠ 0 := oscInverseJacDet_ne_zero P hr θ
  obtain ⟨hd1, hd2⟩ := hasDerivAt_acrobotField_I_zero P qBar (oscInverseLift P (r, θ))
  have hfr_d : HasDerivAt (fun I' ↦ frOsc P qBar r θ I')
      ((oscJ22 P r θ * ((6 / 5 : ℝ) * P.m * P.g * P.l * qBar *
          Real.sin (oscInverseLift P (r, θ)).1) -
        oscJ12 r θ * (-P.m * P.g * P.l * qBar * (oscInverseLift P (r, θ)).2 *
          Real.cos (oscInverseLift P (r, θ)).1)) / oscInverseJacDet P r θ) 0 :=
    ((hd1.const_mul _).sub (hd2.const_mul _)).div_const _
  have hfθ_diff : DifferentiableAt ℝ (fun I' ↦ fθOsc P qBar r θ I') 0 :=
    (((hd1.differentiableAt.const_mul _).add
      (hd2.differentiableAt.const_mul _)).div_const _)
  have hdiv_d : HasDerivAt (fun I' ↦ frOsc P qBar r θ I' / fθOsc P qBar r θ I')
      (((oscJ22 P r θ * ((6 / 5 : ℝ) * P.m * P.g * P.l * qBar *
          Real.sin (oscInverseLift P (r, θ)).1) -
        oscJ12 r θ * (-P.m * P.g * P.l * qBar * (oscInverseLift P (r, θ)).2 *
          Real.cos (oscInverseLift P (r, θ)).1)) / oscInverseJacDet P r θ) /
        fθOsc P qBar r θ 0) 0 := by
    have hq := hfr_d.div hfθ_diff.hasDerivAt (fθOsc_zero_pos P qBar hr θ).ne'
    refine hq.congr_deriv ?_
    rw [frOsc_zero P qBar hr θ, zero_mul, sub_zero, sq, mul_div_mul_right _ _
      (fθOsc_zero_pos P qBar hr θ).ne']
  rw [hdiv_d.deriv]
  have hfθ0_eq : fθOsc P qBar r θ 0 = (-3 * P.m * P.g * P.l * Real.sin r) /
      oscInverseJacDet P r θ := by
    unfold fθOsc; dsimp only; rw [fθOsc_zero_num P qBar hr θ]
  rw [hfθ0_eq, div_div_div_cancel_right₀ hΔ, oscInverseLift_eq_sqrt_mul]
  dsimp only [oscJ22, oscJ12]
  rw [oscConstantL_apply, aIntegrandSmooth_apply]
  have hphi_sq : Real.sqrt (oscPhi r (Real.cos θ)) ^ 2 = oscPhi r (Real.cos θ) :=
    Real.sq_sqrt hphi.le
  have hsin_phi : Real.sin θ ^ 2 * oscPhi r (Real.cos θ) =
      Real.cos (r * Real.cos θ) - Real.cos r := sin_sq_mul_oscPhi_cos r θ
  have hsin_rq : Real.sin (r * Real.cos θ) ^ 2 = 1 - Real.cos (r * Real.cos θ) ^ 2 :=
    Real.sin_sq (r * Real.cos θ)
  field_simp [hsqrt_phi, hm.ne', hg.ne', hl.ne', hsinr.ne']
  rw [hphi_sq]
  have hrew : 2 * oscPhi r (Real.cos θ) * 5 * Real.sin θ ^ 2 =
      10 * (Real.sin θ ^ 2 * oscPhi r (Real.cos θ)) := by ring
  rw [hrew, hsin_phi, hsin_rq]
  ring

/-! ### 5. Theorem 4 and Joint Non-Vacuity Witness -/

/-- **Theorem 4** (`\label{thm:acrobot-oscillations}`, `main.tex:860-866`, `1503-1592`):
For any subcritical energy band $0 < R_1 < R_2 < \bar{R}$ and any $\bar{q}_a > 0$, there exists
$I^\star > 0$ such that every trajectory starting in $E_{[R_1, R_2]}$ reaches $E_{R_2}$ via an
energy-gaining oscillation when $I \in (0, I^\star]$ and reaches $E_{R_1}$ via an energy-losing
oscillation when $I \in [-I^\star, 0)$. -/
theorem acrobot_oscillations_energy (P : Acrobot) {qBar R₁ R₂ : ℝ}
    (hqBar : 0 < qBar) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hR₂ : R₂ < Rbar P) :
    ∃ IStar > 0,
      (∀ I ∈ Ioc 0 IStar, ∀ x₀ ∈ energyBand P R₁ R₂,
        ∃ tBar ≥ 0, acrobotSol P qBar I x₀ tBar ∈ energyLevel P R₂ ∧
          OscillationGainsEnergy P (acrobotSol P qBar I x₀) tBar) ∧
      (∀ I ∈ Ico (-IStar) 0, ∀ x₀ ∈ energyBand P R₁ R₂,
        ∃ tBar ≥ 0, acrobotSol P qBar I x₀ tBar ∈ energyLevel P R₁ ∧
          OscillationLosesEnergy P (acrobotSol P qBar I x₀) tBar) := by
  have hs_mem : ∀ R ∈ Icc R₁ R₂,
      oscRadialLevel P R ∈ openRadialInterval (0 : EReal) (Real.pi : EReal) := by
    intro R hR
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) by rfl, openRadialInterval_coe_coe]
    exact oscRadialLevel_mem_Ioo ⟨lt_of_lt_of_le hR₁ hR.1, lt_of_le_of_lt hR.2 hR₂⟩
  have hT_level : ∀ R ∈ Icc R₁ R₂,
      Subtype.val '' (oscChartDiffeo P '' {u : oscDomain P | (u : TorsoPhase) ∈ energyLevel P R}) =
        {v : ℝ × AddCircle (2 * Real.pi) |
          v ∈ (cylinderSet (0 : EReal) (Real.pi : EReal) : Set _) ∧ v.1 = oscRadialLevel P R} :=
    fun R hR ↦ oscChartDiffeo_energyLevel P ⟨lt_of_lt_of_le hR₁ hR.1, lt_of_le_of_lt hR.2 hR₂⟩
  have hfr0 : ∀ r ∈ openRadialInterval (0 : EReal) (Real.pi : EReal),
      ∀ θ : ℝ, frOsc P qBar r θ 0 = 0 := by
    intro r hr θ
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) by rfl, openRadialInterval_coe_coe] at hr
    exact frOsc_zero P qBar hr θ
  have hfθp : ∀ r ∈ openRadialInterval (0 : EReal) (Real.pi : EReal),
      ∀ θ : ℝ, 0 < fθOsc P qBar r θ 0 := by
    intro r hr θ
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) by rfl, openRadialInterval_coe_coe] at hr
    exact fθOsc_zero_pos P qBar hr θ
  have hDrift : ∀ r ∈ Icc (oscRadialLevel P R₁) (oscRadialLevel P R₂),
      0 < ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun I' ↦ frOsc P qBar r θ I' / fθOsc P qBar r θ I') 0 := by
    intro r hr
    have hr1 : oscRadialLevel P R₁ ∈ Ioo 0 Real.pi :=
      oscRadialLevel_mem_Ioo ⟨hR₁, hR₁₂.trans hR₂⟩
    have hr2 : oscRadialLevel P R₂ ∈ Ioo 0 Real.pi :=
      oscRadialLevel_mem_Ioo ⟨hR₁.trans hR₁₂, hR₂⟩
    have hr_ioo : r ∈ Ioo 0 Real.pi := ⟨lt_of_lt_of_le hr1.1 hr.1, lt_of_le_of_lt hr.2 hr2.2⟩
    have heq : (fun θ : ℝ ↦ deriv (fun I' ↦ frOsc P qBar r θ I' / fθOsc P qBar r θ I') 0) =
        fun θ : ℝ ↦ oscConstantL P qBar * aIntegrandSmooth r θ :=
      funext fun θ ↦ deriv_frOsc_div_fθOsc_zero P qBar hr_ioo θ
    rw [heq, intervalIntegral.integral_const_mul, ← integral_aIntegrand_eq_smooth hr_ioo]
    exact mul_oscillationDriftIntegral_pos P hqBar hr_ioo
  obtain ⟨IStar, hIStar, hGain, hLose⟩ := gain_lose_lemma P qBar R₁ R₂ hR₁ hR₁₂ (oscDomain P)
    (0 : EReal) (Real.pi : EReal) (by simp : (3 : ℕ∞ω) ≤ ∞) (oscChartDiffeo P) hs_mem
    ((monotone_oscRadialLevel P).monotoneOn _) hT_level
    (transformsConstrainedDynamics_oscChartDiffeo P qBar) hfr0 hfθp hDrift
  refine ⟨IStar, hIStar, ?_, ?_⟩
  · intro I hI x₀ hx₀
    obtain ⟨tBar, htBar, hLvl, hOsc, _⟩ :=
      hGain I hI ⟨x₀, energyBand_subset_oscDomain hR₁ hR₂ hx₀⟩ hx₀
    exact ⟨tBar, htBar, hLvl, hOsc hR₂⟩
  · intro I hI x₀ hx₀
    obtain ⟨tBar, htBar, hLvl, hOsc, _⟩ :=
      hLose I hI ⟨x₀, energyBand_subset_oscDomain hR₁ hR₂ hx₀⟩ hx₀
    exact ⟨tBar, htBar, hLvl, hOsc hR₂⟩

/-- Concrete joint non-vacuity witness for Theorem 4 (`acrobot_oscillations_energy`) on
`unitAcrobot` with $\bar{q}_a = 1$, energy band $[R_1, R_2] = [1, 2] \subset (0, \bar{R})$, and
explicit initial state $x_0 = (0, 4) \in E_{[1, 2]}$ ($E(x_0) = 8/5$). -/
theorem acrobot_oscillations_energy_witness :
    ((0, 4) : TorsoPhase) ∈ energyBand unitAcrobot 1 2 ∧
      ∃ IStar > 0,
        (∀ I ∈ Ioc 0 IStar, ∃ tBar ≥ 0,
          acrobotSol unitAcrobot 1 I (0, 4) tBar ∈ energyLevel unitAcrobot 2 ∧
          OscillationGainsEnergy unitAcrobot (acrobotSol unitAcrobot 1 I (0, 4)) tBar) ∧
        (∀ I ∈ Ico (-IStar) 0, ∃ tBar ≥ 0,
          acrobotSol unitAcrobot 1 I (0, 4) tBar ∈ energyLevel unitAcrobot 1 ∧
          OscillationLosesEnergy unitAcrobot (acrobotSol unitAcrobot 1 I (0, 4)) tBar) := by
  have hx₀ : ((0, 4) : TorsoPhase) ∈ energyBand unitAcrobot 1 2 := by
    rw [mem_energyBand_iff, nominalEnergy_apply, angleCos_zero]
    simp only [unitAcrobot_m, unitAcrobot_l, unitAcrobot_g]
    norm_num
  have hR₂ : (2 : ℝ) < Rbar unitAcrobot := by
    rw [Rbar_apply]
    simp only [unitAcrobot_m, unitAcrobot_l, unitAcrobot_g]
    norm_num
  obtain ⟨IStar, hIStar, hGain, hLose⟩ :=
    acrobot_oscillations_energy unitAcrobot (qBar := 1) (R₁ := 1) (R₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) hR₂
  exact ⟨hx₀, IStar, hIStar,
    fun I hI ↦ hGain I hI (0, 4) hx₀,
    fun I hI ↦ hLose I hI (0, 4) hx₀⟩

end Papers.arxiv_2410_08653

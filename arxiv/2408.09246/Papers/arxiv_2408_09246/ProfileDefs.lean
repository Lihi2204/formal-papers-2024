module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho, "Time
   Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint",
   arXiv:2408.09246v1, https://arxiv.org/abs/2408.09246v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09246.Defs

/-!
# Rate Profile and Implementation Definitions (arXiv:2408.09246v1)

Definitions for Section 2.4.3 (Time-Efficient Rate Profile), Section 2.5 (Rate Feedback Control
and Implementation, Algorithm 1), and Section 5 (Appendix: Derivation of Eq. 28) of Seungyeop Han,
Byeong-Un Jo, and Koki Ho, *Time Efficient Rate Feedback Tracking Controller with Slew Rate and
Control Constraint* (`arXiv:2408.09246v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09246

open Matrix Real
open scoped Quaternion

/-! ## Section 2.4.3: Trapezoidal and Modified Trapezoidal Rate Profiles -/

/-- Rate at the end of the first segment $\omega_1 = \frac{1}{2} \alpha_R \tau_1$, Eqs. (26) & (42)
(`AAStemplatev2_0_6.tex:305,568`). -/
def trapOmega1 (αR τ1 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * αR * τ1

/-- Unfolding lemma for `trapOmega1`, Eq. (26). -/
@[simp]
theorem trapOmega1_def (αR τ1 : ℝ) : trapOmega1 αR τ1 = (1 / 2 : ℝ) * αR * τ1 := by rfl

/-- Rate at the end of the second segment $\omega_2 = \omega_{R_{\max}} -
\frac{1}{2}\alpha_R \tau_3$, Eqs. (26) & (44) (`AAStemplatev2_0_6.tex:305,581`). -/
def trapOmega2 (αR τ3 ωRMaxVal : ℝ) : ℝ :=
  ωRMaxVal - (1 / 2 : ℝ) * αR * τ3

/-- Unfolding lemma for `trapOmega2`, Eq. (26). -/
@[simp]
theorem trapOmega2_def (αR τ3 ωRMaxVal : ℝ) :
    trapOmega2 αR τ3 ωRMaxVal = ωRMaxVal - (1 / 2 : ℝ) * αR * τ3 := by rfl

/-- Duration of the constant-acceleration plateau segment
$\tau_2 = (\omega_2 - \omega_1) / \alpha_R$, Eqs. (27) & (45)
(`AAStemplatev2_0_6.tex:308-311,585`). -/
def trapTau2 (αR τ1 τ3 ωRMaxVal : ℝ) : ℝ :=
  (trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR

/-- Unfolding lemma for `trapTau2`, Eq. (27). -/
@[simp]
theorem trapTau2_def (αR τ1 τ3 ωRMaxVal : ℝ) :
    trapTau2 αR τ1 τ3 ωRMaxVal = (trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR := by rfl

/-- Angle threshold at the end of the first segment $\theta_1 = \frac{1}{6}\alpha_R \tau_1^2$,
Eqs. (29) & (42) (`AAStemplatev2_0_6.tex:331,569`). -/
def trapTheta1 (αR τ1 : ℝ) : ℝ :=
  (1 / 6 : ℝ) * αR * τ1 ^ 2

/-- Unfolding lemma for `trapTheta1`, Eq. (29). -/
@[simp]
theorem trapTheta1_def (αR τ1 : ℝ) : trapTheta1 αR τ1 = (1 / 6 : ℝ) * αR * τ1 ^ 2 := by rfl

/-- Angle threshold at the end of the second segment
$\theta_2 = \theta_1 + \omega_1 \tau_2 + \frac{1}{2}\alpha_R \tau_2^2$, Eqs. (29) & (47)
(`AAStemplatev2_0_6.tex:331,597`). -/
def trapTheta2 (αR τ1 τ3 ωRMaxVal : ℝ) : ℝ :=
  let τ2 := trapTau2 αR τ1 τ3 ωRMaxVal
  trapTheta1 αR τ1 + trapOmega1 αR τ1 * τ2 + (1 / 2 : ℝ) * αR * τ2 ^ 2

/-- Unfolding lemma for `trapTheta2`, Eq. (29). -/
@[simp]
theorem trapTheta2_def (αR τ1 τ3 ωRMaxVal : ℝ) :
    trapTheta2 αR τ1 τ3 ωRMaxVal =
      trapTheta1 αR τ1 + trapOmega1 αR τ1 * trapTau2 αR τ1 τ3 ωRMaxVal +
        (1 / 2 : ℝ) * αR * trapTau2 αR τ1 τ3 ωRMaxVal ^ 2 := by rfl

/-- Angle threshold at the end of the third segment
$\theta_3 = \theta_2 + \omega_2 \tau_3 + \frac{1}{3}\alpha_R \tau_3^2$, Eqs. (29) & (52)
(`AAStemplatev2_0_6.tex:331,625-628`). -/
def trapTheta3 (αR τ1 τ3 ωRMaxVal : ℝ) : ℝ :=
  trapTheta2 αR τ1 τ3 ωRMaxVal + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2

/-- Unfolding lemma for `trapTheta3`, Eq. (29). -/
@[simp]
theorem trapTheta3_def (αR τ1 τ3 ωRMaxVal : ℝ) :
    trapTheta3 αR τ1 τ3 ωRMaxVal =
      trapTheta2 αR τ1 τ3 ωRMaxVal + trapOmega2 αR τ3 ωRMaxVal * τ3 +
        (1 / 3 : ℝ) * αR * τ3 ^ 2 := by rfl

/-- Depressed cubic coefficient $p = -\frac{6 \omega_{R_{\max}} \tau_3}{\alpha_R}$,
Eqs. (30), (34), and (53) (`AAStemplatev2_0_6.tex:335,360,633`). -/
def cubicP (αR τ3 ωRMaxVal : ℝ) : ℝ :=
  -(6 * ωRMaxVal * τ3) / αR

/-- Unfolding lemma for `cubicP`, Eq. (30). -/
@[simp]
theorem cubicP_def (αR τ3 ωRMaxVal : ℝ) :
    cubicP αR τ3 ωRMaxVal = -(6 * ωRMaxVal * τ3) / αR := by rfl

/-- Depressed cubic constant term
$q = \frac{6 \tau_3 (\theta_{\mathrm{end}} - \theta_e)}{\alpha_R}$,
Eqs. (30), (34), and (53) (`AAStemplatev2_0_6.tex:335,360,633`). -/
def cubicQ (αR τ3 θEnd θe : ℝ) : ℝ :=
  6 * τ3 * (θEnd - θe) / αR

/-- Unfolding lemma for `cubicQ`, Eq. (30). -/
@[simp]
theorem cubicQ_def (αR τ3 θEnd θe : ℝ) :
    cubicQ αR τ3 θEnd θe = 6 * τ3 * (θEnd - θe) / αR := by rfl

/-- Trigonometric root formula for $\tau$ in the depressed cubic $\tau^3 + p\tau + q = 0$,
Eqs. (28), (32), and (54) (`AAStemplatev2_0_6.tex:326,349,638`). -/
def trapezoidalCubicTau (p q : ℝ) : ℝ :=
  2 * Real.sqrt (-p / 3) *
    Real.cos ((1 / 3 : ℝ) * Real.arccos ((3 * q / (2 * p)) * Real.sqrt (-3 / p)) - 2 * Real.pi / 3)

/-- Unfolding lemma for `trapezoidalCubicTau`, Eq. (54). -/
@[simp]
theorem trapezoidalCubicTau_def (p q : ℝ) :
    trapezoidalCubicTau p q =
      2 * Real.sqrt (-p / 3) *
        Real.cos
          ((1 / 3 : ℝ) * Real.arccos ((3 * q / (2 * p)) * Real.sqrt (-3 / p)) -
            2 * Real.pi / 3) := by rfl

/-- Elapsed time $\tau = (6 \theta_e \tau_1 / \alpha_R)^{1/3}$ in the first segment,
Eqs. (28), (32), and (43) (`AAStemplatev2_0_6.tex:324,348,574`). -/
def seg1TauOfTheta (αR τ1 θe : ℝ) : ℝ :=
  (6 * θe * τ1 / αR) ^ (1 / 3 : ℝ)

/-- Unfolding lemma for `seg1TauOfTheta`, Eq. (43). -/
@[simp]
theorem seg1TauOfTheta_def (αR τ1 θe : ℝ) :
    seg1TauOfTheta αR τ1 θe = (6 * θe * τ1 / αR) ^ (1 / 3 : ℝ) := by rfl

/-- Elapsed time $\tau = \frac{-\omega_1 + \sqrt{\omega_1^2 + 2\alpha_R(\theta_e - \theta_1)}}
{\alpha_R}$ in the second segment, Eqs. (28) and (48) (`AAStemplatev2_0_6.tex:325,601`). -/
def seg2TauOfTheta (αR ω1 θ1 θe : ℝ) : ℝ :=
  (-ω1 + Real.sqrt (ω1 ^ 2 + 2 * αR * (θe - θ1))) / αR

/-- Unfolding lemma for `seg2TauOfTheta`, Eq. (48). -/
@[simp]
theorem seg2TauOfTheta_def (αR ω1 θ1 θe : ℝ) :
    seg2TauOfTheta αR ω1 θ1 θe = (-ω1 + Real.sqrt (ω1 ^ 2 + 2 * αR * (θe - θ1))) / αR := by rfl

/-- Trapezoidal regulating rate profile $\omega_R(\theta_e)$ when $\tau_2 > 0$, Eq. (28)
(parameterized by first-segment terminal velocity `ω1` so Eq. 35 can reuse it,
`AAStemplatev2_0_6.tex:322-336`). -/
def trapezoidalProfileWithOmega1 (αR τ1 τ3 ωRMaxVal ω1 θe : ℝ) : ℝ :=
  let ω2 := trapOmega2 αR τ3 ωRMaxVal
  let τ2 := (ω2 - ω1) / αR
  let θ1 := trapTheta1 αR τ1
  let θ2 := θ1 + ω1 * τ2 + (1 / 2 : ℝ) * αR * τ2 ^ 2
  let θ3 := θ2 + ω2 * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2
  if 0 ≤ θe ∧ θe < θ1 then
    let τ := seg1TauOfTheta αR τ1 θe
    (1 / 2 : ℝ) * (αR / τ1) * τ ^ 2
  else if θ1 ≤ θe ∧ θe < θ2 then
    let τ := seg2TauOfTheta αR ω1 θ1 θe
    ω1 + αR * τ
  else if θ2 ≤ θe ∧ θe < θ3 then
    let p := cubicP αR τ3 ωRMaxVal
    let q := cubicQ αR τ3 θ3 θe
    let τ := trapezoidalCubicTau p q
    ωRMaxVal - (1 / 2 : ℝ) * (αR / τ3) * τ ^ 2
  else
    ωRMaxVal

/-- Unfolding lemma for `trapezoidalProfileWithOmega1`. -/
theorem trapezoidalProfileWithOmega1_def (αR τ1 τ3 ωRMaxVal ω1 θe : ℝ) :
    trapezoidalProfileWithOmega1 αR τ1 τ3 ωRMaxVal ω1 θe =
      let ω2 := trapOmega2 αR τ3 ωRMaxVal
      let τ2 := (ω2 - ω1) / αR
      let θ1 := trapTheta1 αR τ1
      let θ2 := θ1 + ω1 * τ2 + (1 / 2 : ℝ) * αR * τ2 ^ 2
      let θ3 := θ2 + ω2 * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2
      if 0 ≤ θe ∧ θe < θ1 then
        (1 / 2 : ℝ) * (αR / τ1) * seg1TauOfTheta αR τ1 θe ^ 2
      else if θ1 ≤ θe ∧ θe < θ2 then
        ω1 + αR * seg2TauOfTheta αR ω1 θ1 θe
      else if θ2 ≤ θe ∧ θe < θ3 then
        ωRMaxVal - (1 / 2 : ℝ) * (αR / τ3) *
          trapezoidalCubicTau (cubicP αR τ3 ωRMaxVal) (cubicQ αR τ3 θ3 θe) ^ 2
      else
        ωRMaxVal := by rfl

/-- Standard 4-segment trapezoidal regulating rate profile $\omega_R(\theta_e)$ for $\tau_2 > 0$,
Eq. (28) (`\label{eq:wr_profile}`, `AAStemplatev2_0_6.tex:322-336`). -/
def trapezoidalProfilePos (αR τ1 τ3 ωRMaxVal θe : ℝ) : ℝ :=
  trapezoidalProfileWithOmega1 αR τ1 τ3 ωRMaxVal (trapOmega1 αR τ1) θe

/-- Unfolding lemma for `trapezoidalProfilePos`, Eq. (28). -/
@[simp]
theorem trapezoidalProfilePos_def (αR τ1 τ3 ωRMaxVal θe : ℝ) :
    trapezoidalProfilePos αR τ1 τ3 ωRMaxVal θe =
      trapezoidalProfileWithOmega1 αR τ1 τ3 ωRMaxVal (trapOmega1 αR τ1) θe := by rfl

/-- Reduced peak acceleration
$\alpha_{R'} = \sqrt{\frac{2\alpha_R \omega_{R_{\max}}}{\tau_1 + \tau_3}}$
when $\tau_2 < 0$, Eq. (31) (`AAStemplatev2_0_6.tex:340-344`). -/
def trapAlphaRPrime (αR τ1 τ3 ωRMaxVal : ℝ) : ℝ :=
  Real.sqrt (2 * αR * ωRMaxVal / (τ1 + τ3))

/-- Unfolding lemma for `trapAlphaRPrime`, Eq. (31). -/
@[simp]
theorem trapAlphaRPrime_def (αR τ1 τ3 ωRMaxVal : ℝ) :
    trapAlphaRPrime αR τ1 τ3 ωRMaxVal = Real.sqrt (2 * αR * ωRMaxVal / (τ1 + τ3)) := by rfl

/-- Scaled duration $\tau_{i'} = \frac{\alpha_{R'}}{\alpha_R}\tau_i$ for $i \in \{1, 3\}$ when
$\tau_2 < 0$, Eq. (31) (`AAStemplatev2_0_6.tex:340-344`). -/
def trapTauPrime (αR τ1 τ3 ωRMaxVal τi : ℝ) : ℝ :=
  (trapAlphaRPrime αR τ1 τ3 ωRMaxVal / αR) * τi

/-- Unfolding lemma for `trapTauPrime`, Eq. (31). -/
@[simp]
theorem trapTauPrime_def (αR τ1 τ3 ωRMaxVal τi : ℝ) :
    trapTauPrime αR τ1 τ3 ωRMaxVal τi = (trapAlphaRPrime αR τ1 τ3 ωRMaxVal / αR) * τi := by rfl

/-- Angle threshold $\theta_2 = \theta_1 + \omega_1 \tau_{3'} + \frac{1}{3}\alpha_{R'}\tau_{3'}^2$
for the $\tau_2 < 0$ profile, Eq. (33) (`AAStemplatev2_0_6.tex:353-357`). -/
def trapNegTheta2 (αR τ1 τ3 ωRMaxVal : ℝ) : ℝ :=
  let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
  let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
  let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
  trapTheta1 αRp τ1p + trapOmega1 αRp τ1p * τ3p + (1 / 3 : ℝ) * αRp * τ3p ^ 2

/-- Unfolding lemma for `trapNegTheta2`, Eq. (33). -/
@[simp]
theorem trapNegTheta2_def (αR τ1 τ3 ωRMaxVal : ℝ) :
    trapNegTheta2 αR τ1 τ3 ωRMaxVal =
      let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
      let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
      let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
      trapTheta1 αRp τ1p + trapOmega1 αRp τ1p * τ3p + (1 / 3 : ℝ) * αRp * τ3p ^ 2 := by rfl

/-- Trapezoidal regulating rate profile $\omega_R(\theta_e)$ when $\tau_2 < 0$, Eqs. (32)–(34)
(`AAStemplatev2_0_6.tex:339-362`). -/
def trapezoidalProfileNeg (αR τ1 τ3 ωRMaxVal θe : ℝ) : ℝ :=
  let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
  let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
  let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
  let θ1 := trapTheta1 αRp τ1p
  let θ2 := trapNegTheta2 αR τ1 τ3 ωRMaxVal
  if 0 ≤ θe ∧ θe < θ1 then
    let τ := seg1TauOfTheta αRp τ1p θe
    (1 / 2 : ℝ) * (αRp / τ1p) * τ ^ 2
  else if θ1 ≤ θe ∧ θe < θ2 then
    let p := cubicP αRp τ3p ωRMaxVal
    let q := cubicQ αRp τ3p θ2 θe
    let τ := trapezoidalCubicTau p q
    ωRMaxVal - (1 / 2 : ℝ) * (αRp / τ3p) * τ ^ 2
  else
    ωRMaxVal

/-- Unfolding lemma for `trapezoidalProfileNeg`, Eq. (32). -/
theorem trapezoidalProfileNeg_def (αR τ1 τ3 ωRMaxVal θe : ℝ) :
    trapezoidalProfileNeg αR τ1 τ3 ωRMaxVal θe =
      let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
      let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
      let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
      let θ1 := trapTheta1 αRp τ1p
      let θ2 := trapNegTheta2 αR τ1 τ3 ωRMaxVal
      if 0 ≤ θe ∧ θe < θ1 then
        (1 / 2 : ℝ) * (αRp / τ1p) * seg1TauOfTheta αRp τ1p θe ^ 2
      else if θ1 ≤ θe ∧ θe < θ2 then
        ωRMaxVal - (1 / 2 : ℝ) * (αRp / τ3p) *
          trapezoidalCubicTau (cubicP αRp τ3p ωRMaxVal) (cubicQ αRp τ3p θ2 θe) ^ 2
      else
        ωRMaxVal := by rfl

/-- Unified trapezoidal regulating rate profile $\omega_R(\theta_e)$ branching on the sign of
$\tau_2$, Eqs. (28) and (32) (`AAStemplatev2_0_6.tex:321-362`). -/
def trapezoidalProfile (αR τ1 τ3 ωRMaxVal θe : ℝ) : ℝ :=
  if 0 ≤ trapTau2 αR τ1 τ3 ωRMaxVal then
    trapezoidalProfilePos αR τ1 τ3 ωRMaxVal θe
  else
    trapezoidalProfileNeg αR τ1 τ3 ωRMaxVal θe

/-- Unfolding lemma for `trapezoidalProfile`. -/
theorem trapezoidalProfile_def (αR τ1 τ3 ωRMaxVal θe : ℝ) :
    trapezoidalProfile αR τ1 τ3 ωRMaxVal θe =
      if 0 ≤ trapTau2 αR τ1 τ3 ωRMaxVal then
        trapezoidalProfilePos αR τ1 τ3 ωRMaxVal θe
      else
        trapezoidalProfileNeg αR τ1 τ3 ωRMaxVal θe := by rfl

/-- Modified trapezoidal regulating rate profile $\omega_R(\theta_e)$, Eq. (35)
(`\label{eq:modified_profile}`, `AAStemplatev2_0_6.tex:376-386`). -/
def modifiedTrapezoidalProfile (αR τ1 τ3 ωRMaxVal θe : ℝ) : ℝ :=
  let θ1 := trapTheta1 αR τ1
  let k := Real.sqrt (αR / θ1)
  if 0 ≤ θe ∧ θe < θ1 then
    k * θe
  else
    trapezoidalProfileWithOmega1 αR τ1 τ3 ωRMaxVal (k * θ1) θe

/-- Unfolding lemma for `modifiedTrapezoidalProfile`, Eq. (35). -/
theorem modifiedTrapezoidalProfile_def (αR τ1 τ3 ωRMaxVal θe : ℝ) :
    modifiedTrapezoidalProfile αR τ1 τ3 ωRMaxVal θe =
      let θ1 := trapTheta1 αR τ1
      let k := Real.sqrt (αR / θ1)
      if 0 ≤ θe ∧ θe < θ1 then
        k * θe
      else
        trapezoidalProfileWithOmega1 αR τ1 τ3 ωRMaxVal (k * θ1) θe := by rfl

/-! ## Section 2.5: Rate Feedback Control and Implementation -/

/-- Time derivative of the regulating angular velocity vector $\dot{\boldsymbol{\omega}}_R$,
Eq. (36) (`\label{eq:wr_dot}`, `AAStemplatev2_0_6.tex:391-394`). -/
def regulatingRateVecDot (dωRdθe θeDot dωRdαR αRDot dωRdωMax ωRMaxDotVal ωR : ℝ)
    (eHat eHatDot : Vec3) : Vec3 :=
  (dωRdθe * θeDot + dωRdαR * αRDot + dωRdωMax * ωRMaxDotVal) • eHat + ωR • eHatDot

/-- Unfolding lemma for `regulatingRateVecDot`, Eq. (36). -/
@[simp]
theorem regulatingRateVecDot_def (dωRdθe θeDot dωRdαR αRDot dωRdωMax ωRMaxDotVal ωR : ℝ)
    (eHat eHatDot : Vec3) :
    regulatingRateVecDot dωRdθe θeDot dωRdαR αRDot dωRdωMax ωRMaxDotVal ωR eHat eHatDot =
      (dωRdθe * θeDot + dωRdαR * αRDot + dωRdωMax * ωRMaxDotVal) • eHat + ωR • eHatDot := by rfl

/-- Forward finite-difference approximation $\frac{f(x + \varepsilon) - f(x)}{\varepsilon}$,
Eq. (37) (`\label{eq:wr_partial}`, `AAStemplatev2_0_6.tex:395-399`). -/
def forwardDiff (f : ℝ → ℝ) (x ε : ℝ) : ℝ :=
  (f (x + ε) - f x) / ε

/-- Unfolding lemma for `forwardDiff`, Eq. (37). -/
@[simp]
theorem forwardDiff_def (f : ℝ → ℝ) (x ε : ℝ) :
    forwardDiff f x ε = (f (x + ε) - f x) / ε := by rfl

/-- Literal Eq. (38) expression for $\dot{\alpha}_R$ (`\label{eq:alpha_R_dot}`,
`AAStemplatev2_0_6.tex:401-409`). See `alphaRDotRepaired` and `README.md#formalization-notes` for
the
missing $(1 - \sigma)\dot{\alpha}_{\min}$ term and saturated-regime ($\theta_e > \eta$)
branch. -/
def alphaRDot (J : Matrix (Fin 3) (Fin 3) ℝ)
    (θe θeDot η γ αMin αMaxVal dNormSum : ℝ) (eHat eHatDot : Vec3) : ℝ :=
  let σ := linSat θe η
  let Je := J *ᵥ eHat
  (θeDot / η) * (αMaxVal - αMin) -
    (σ * αMaxVal / (vecNorm Je ^ 2)) * (Je ⬝ᵥ (J *ᵥ eHatDot)) -
    (σ * γ / vecNorm Je) * dNormSum

/-- Unfolding lemma for `alphaRDot`, Eq. (38). -/
@[simp]
theorem alphaRDot_def (J : Matrix (Fin 3) (Fin 3) ℝ)
    (θe θeDot η γ αMin αMaxVal dNormSum : ℝ) (eHat eHatDot : Vec3) :
    alphaRDot J θe θeDot η γ αMin αMaxVal dNormSum eHat eHatDot =
      let σ := linSat θe η
      let Je := J *ᵥ eHat
      (θeDot / η) * (αMaxVal - αMin) -
        (σ * αMaxVal / (vecNorm Je ^ 2)) * (Je ⬝ᵥ (J *ᵥ eHatDot)) -
        (σ * γ / vecNorm Je) * dNormSum := by rfl

/-- Repaired piecewise time derivative $\dot{\alpha}_R$ of Eq. (21) accounting for both the
time variation of $\alpha_{\min}(t)$ via `dNormSum` when $0 < \theta_e < \eta$ and
$\dot{\sigma} = 0$ when $\theta_e > \eta$ (`AAStemplatev2_0_6.tex:269-283,401-409`). -/
def alphaRDotRepaired {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (θe θeDot η γ αMin αMaxVal dNormSum : ℝ) (eHat eHatDot : Vec3) : ℝ :=
  let σ := linSat θe η
  let Je := J *ᵥ eHat
  let dσTerm := if θe < η then (θeDot / η) * (αMaxVal - αMin) else 0
  let dAlphaMinTerm := -(1 - σ) * (γ / lambdaMax hJ) * dNormSum
  dσTerm + dAlphaMinTerm -
    (σ * αMaxVal / (vecNorm Je ^ 2)) * (Je ⬝ᵥ (J *ᵥ eHatDot)) -
    (σ * γ / vecNorm Je) * dNormSum

/-- Unfolding lemma for `alphaRDotRepaired`. -/
theorem alphaRDotRepaired_def {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (θe θeDot η γ αMin αMaxVal dNormSum : ℝ) (eHat eHatDot : Vec3) :
    alphaRDotRepaired hJ θe θeDot η γ αMin αMaxVal dNormSum eHat eHatDot =
      let σ := linSat θe η
      let Je := J *ᵥ eHat
      let dσTerm := if θe < η then (θeDot / η) * (αMaxVal - αMin) else 0
      let dAlphaMinTerm := -(1 - σ) * (γ / lambdaMax hJ) * dNormSum
      dσTerm + dAlphaMinTerm -
        (σ * αMaxVal / (vecNorm Je ^ 2)) * (Je ⬝ᵥ (J *ᵥ eHatDot)) -
        (σ * γ / vecNorm Je) * dNormSum := by rfl

/-- Saturated command torque $\mathbf{u}_{\mathrm{cmd}}$, Eq. (39) (`\label{eq:control_trq}`,
`AAStemplatev2_0_6.tex:411-417`). -/
def torqueCommand (uMax : ℝ) (u : Vec3) : Vec3 :=
  if vecNorm u ≤ uMax then u else uMax • unitVec u

/-- Unfolding lemma for `torqueCommand`, Eq. (39). -/
theorem torqueCommand_def (uMax : ℝ) (u : Vec3) :
    torqueCommand uMax u = if vecNorm u ≤ uMax then u else uMax • unitVec u := by rfl

/-- Complete Torque Command Generation pipeline (Section 2.5, Algorithm 1,
`AAStemplatev2_0_6.tex:420-436`), using the repaired $\dot{\alpha}_R$ derivative. -/
def generateTorqueCommand
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (ωMax uMax dMax γ η β1 β2 ε dNormSum : ℝ)
    (profileFn : ℝ → ℝ → ℝ → ℝ)
    (qB qD : ℍ[ℝ]) (ωB ωD ωDDot : Vec3) : Vec3 :=
  let qe := errorQuat qD qB
  let ωe := errorRate ωD ωB
  let eHat := eigenAxis qe
  let θe := errorAngle qe
  let θeDot := errorAngleDot ωe eHat
  let eHatDot := eigenAxisDot qe (errorRatePerp ωe eHat)
  let αMaxVal := alphaMax J γ uMax ωDDot ωB eHat
  let αMinVal := alphaMin hJ γ uMax ωDDot ωB
  let αRVal := alphaR θe η αMinVal αMaxVal
  let αRDotVal := alphaRDotRepaired hJ θe θeDot η γ αMinVal αMaxVal dNormSum eHat eHatDot
  let ωRMaxVal := omegaRMax ωD eHat ωMax
  let ωRMaxDotVal := omegaRMaxDot ωD ωDDot eHat eHatDot ωMax
  let ωR := profileFn αRVal ωRMaxVal θe
  let dωRdθe := forwardDiff (fun x => profileFn αRVal ωRMaxVal x) θe ε
  let dωRdαR := forwardDiff (fun x => profileFn x ωRMaxVal θe) αRVal ε
  let dωRdωMax := forwardDiff (fun x => profileFn αRVal x θe) ωRMaxVal ε
  let ωRVec := regulatingRateVec ωR eHat
  let ωRVecDot :=
    regulatingRateVecDot dωRdθe θeDot dωRdαR αRDotVal dωRdωMax ωRMaxDotVal ωR eHat eHatDot
  let s := slidingSurface ωD ωRVec ωB
  let u := controlLaw J β1 β2 dMax ωDDot ωRVecDot ωB s
  torqueCommand uMax u

/-- Unfolding lemma for `generateTorqueCommand`, Algorithm 1. -/
theorem generateTorqueCommand_def
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (ωMax uMax dMax γ η β1 β2 ε dNormSum : ℝ)
    (profileFn : ℝ → ℝ → ℝ → ℝ)
    (qB qD : ℍ[ℝ]) (ωB ωD ωDDot : Vec3) :
    generateTorqueCommand hJ ωMax uMax dMax γ η β1 β2 ε dNormSum profileFn qB qD ωB ωD ωDDot =
      let qe := errorQuat qD qB
      let ωe := errorRate ωD ωB
      let eHat := eigenAxis qe
      let θe := errorAngle qe
      let θeDot := errorAngleDot ωe eHat
      let eHatDot := eigenAxisDot qe (errorRatePerp ωe eHat)
      let αMaxVal := alphaMax J γ uMax ωDDot ωB eHat
      let αMinVal := alphaMin hJ γ uMax ωDDot ωB
      let αRVal := alphaR θe η αMinVal αMaxVal
      let αRDotVal := alphaRDotRepaired hJ θe θeDot η γ αMinVal αMaxVal dNormSum eHat eHatDot
      let ωRMaxVal := omegaRMax ωD eHat ωMax
      let ωRMaxDotVal := omegaRMaxDot ωD ωDDot eHat eHatDot ωMax
      let ωR := profileFn αRVal ωRMaxVal θe
      let dωRdθe := forwardDiff (fun x => profileFn αRVal ωRMaxVal x) θe ε
      let dωRdαR := forwardDiff (fun x => profileFn x ωRMaxVal θe) αRVal ε
      let dωRdωMax := forwardDiff (fun x => profileFn αRVal x θe) ωRMaxVal ε
      let ωRVec := regulatingRateVec ωR eHat
      let ωRVecDot :=
        regulatingRateVecDot dωRdθe θeDot dωRdαR αRDotVal dωRdωMax ωRMaxDotVal ωR eHat eHatDot
      let s := slidingSurface ωD ωRVec ωB
      let u := controlLaw J β1 β2 dMax ωDDot ωRVecDot ωB s
      torqueCommand uMax u := by rfl

/-! ## Section 5 (Appendix): Time-Domain Segment Trajectories for Derivation of Eq. (28) -/

/-- First segment acceleration profile $\alpha(\tau) = \alpha_R \frac{\tau}{\tau_1}$, Eq. (41)
(`AAStemplatev2_0_6.tex:557-563`). -/
def seg1Alpha (αR τ1 τ : ℝ) : ℝ :=
  αR * (τ / τ1)

/-- Unfolding lemma for `seg1Alpha`, Eq. (41). -/
@[simp]
theorem seg1Alpha_def (αR τ1 τ : ℝ) : seg1Alpha αR τ1 τ = αR * (τ / τ1) := by rfl

/-- First segment velocity profile $\omega(\tau) = \alpha_R \frac{\tau^2}{2\tau_1}$, Eq. (41)
(`AAStemplatev2_0_6.tex:557-563`). -/
def seg1Omega (αR τ1 τ : ℝ) : ℝ :=
  αR * (τ ^ 2 / (2 * τ1))

/-- Unfolding lemma for `seg1Omega`, Eq. (41). -/
@[simp]
theorem seg1Omega_def (αR τ1 τ : ℝ) : seg1Omega αR τ1 τ = αR * (τ ^ 2 / (2 * τ1)) := by rfl

/-- First segment position profile $\theta(\tau) = \alpha_R \frac{\tau^3}{6\tau_1}$, Eq. (41)
(`AAStemplatev2_0_6.tex:557-563`). -/
def seg1Theta (αR τ1 τ : ℝ) : ℝ :=
  αR * (τ ^ 3 / (6 * τ1))

/-- Unfolding lemma for `seg1Theta`, Eq. (41). -/
@[simp]
theorem seg1Theta_def (αR τ1 τ : ℝ) : seg1Theta αR τ1 τ = αR * (τ ^ 3 / (6 * τ1)) := by rfl

/-- Second segment acceleration profile $\alpha(\tau) = \alpha_R$, Eq. (46)
(`AAStemplatev2_0_6.tex:588-594`). -/
def seg2Alpha (αR _τ : ℝ) : ℝ :=
  αR

/-- Unfolding lemma for `seg2Alpha`, Eq. (46). -/
@[simp]
theorem seg2Alpha_def (αR τ : ℝ) : seg2Alpha αR τ = αR := by rfl

/-- Second segment velocity profile $\omega(\tau) = \omega_1 + \alpha_R \tau$, Eq. (46)
(`AAStemplatev2_0_6.tex:588-594`). -/
def seg2Omega (αR ω1 τ : ℝ) : ℝ :=
  ω1 + αR * τ

/-- Unfolding lemma for `seg2Omega`, Eq. (46). -/
@[simp]
theorem seg2Omega_def (αR ω1 τ : ℝ) : seg2Omega αR ω1 τ = ω1 + αR * τ := by rfl

/-- Second segment position profile
$\theta(\tau) = \theta_1 + \omega_1 \tau + \frac{1}{2}\alpha_R \tau^2$, Eq. (46)
(`AAStemplatev2_0_6.tex:588-594`). -/
def seg2Theta (αR ω1 θ1 τ : ℝ) : ℝ :=
  θ1 + ω1 * τ + (1 / 2 : ℝ) * αR * τ ^ 2

/-- Unfolding lemma for `seg2Theta`, Eq. (46). -/
@[simp]
theorem seg2Theta_def (αR ω1 θ1 τ : ℝ) :
    seg2Theta αR ω1 θ1 τ = θ1 + ω1 * τ + (1 / 2 : ℝ) * αR * τ ^ 2 := by rfl

/-- Third segment backward-time acceleration profile $\alpha(\tau) = \alpha_R \frac{\tau}{\tau_3}$
where $\tau = t_3 - t$, Eq. (49) (`AAStemplatev2_0_6.tex:607-613`). -/
def seg3Alpha (αR τ3 τ : ℝ) : ℝ :=
  αR * (τ / τ3)

/-- Unfolding lemma for `seg3Alpha`, Eq. (49). -/
@[simp]
theorem seg3Alpha_def (αR τ3 τ : ℝ) : seg3Alpha αR τ3 τ = αR * (τ / τ3) := by rfl

/-- Third segment backward-time velocity profile
$\omega(\tau) = \omega_3 - \frac{\alpha_R}{2\tau_3}\tau^2$, Eq. (49)
(`AAStemplatev2_0_6.tex:607-613`). -/
def seg3Omega (αR τ3 ω3 τ : ℝ) : ℝ :=
  ω3 - (αR / (2 * τ3)) * τ ^ 2

/-- Unfolding lemma for `seg3Omega`, Eq. (49). -/
@[simp]
theorem seg3Omega_def (αR τ3 ω3 τ : ℝ) :
    seg3Omega αR τ3 ω3 τ = ω3 - (αR / (2 * τ3)) * τ ^ 2 := by rfl

/-- Third segment backward-time position profile
$\theta(\tau) = \theta_3 - \omega_3 \tau + \frac{\alpha_R}{6\tau_3}\tau^3$, Eq. (49)
(`AAStemplatev2_0_6.tex:607-613`). -/
def seg3Theta (αR τ3 ω3 θ3 τ : ℝ) : ℝ :=
  θ3 - ω3 * τ + (αR / (6 * τ3)) * τ ^ 3

/-- Unfolding lemma for `seg3Theta`, Eq. (49). -/
@[simp]
theorem seg3Theta_def (αR τ3 ω3 θ3 τ : ℝ) :
    seg3Theta αR τ3 ω3 θ3 τ = θ3 - ω3 * τ + (αR / (6 * τ3)) * τ ^ 3 := by rfl

/-- Fourth segment acceleration profile $\alpha(\tau) = 0$, Eq. (55)
(`AAStemplatev2_0_6.tex:642-648`). -/
def seg4Alpha (_τ : ℝ) : ℝ :=
  0

/-- Unfolding lemma for `seg4Alpha`, Eq. (55). -/
@[simp]
theorem seg4Alpha_def (τ : ℝ) : seg4Alpha τ = 0 := by rfl

/-- Fourth segment velocity profile $\omega(\tau) = \omega_3 = \omega_{R_{\max}}$, Eq. (55)
(`AAStemplatev2_0_6.tex:642-648`). -/
def seg4Omega (ωRMaxVal _τ : ℝ) : ℝ :=
  ωRMaxVal

/-- Unfolding lemma for `seg4Omega`, Eq. (55). -/
@[simp]
theorem seg4Omega_def (ωRMaxVal τ : ℝ) : seg4Omega ωRMaxVal τ = ωRMaxVal := by rfl

end Papers.arxiv_2408_09246

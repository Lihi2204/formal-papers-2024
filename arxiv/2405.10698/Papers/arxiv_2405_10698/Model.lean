module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v2),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Ratchet-Mediated Resetting: Model, Ratchet Potential, and ODE Utilities

This module defines the physical and dimensionless parameters, the periodic piecewise-linear
ratchet potential $V(x)$ on both $[0, L)$ and the circle `AddCircle L`, the dimensionless
reduction ($\sigma = \sqrt{D_0/r}$, $\tau = 1/r$, $\ell = L/\sigma$, $\kappa = h/D_0$,
$\delta = a/L$), and reusable calculus and maximum-principle lemmas for the Fokker-Planck and
mean first-passage time boundary-value problems.

## Main declarations

* `Papers.arxiv_2405_10698.diffLengthScale`, `meanResetWaitTime`, `rescaledLength`,
  `couplingStrength`, `asymmetryParam`: dimensionless reduction scales.
* `Papers.arxiv_2405_10698.lambda1Plus`, `lambda1Minus`, `lambda2Plus`, `lambda2Minus`:
  characteristic exponents $\lambda_{\pm}^{[1]} = \kappa \pm \delta\ell$ and
  $\lambda_{\pm}^{[2]} = \kappa \pm (1-\delta)\ell$.
* `Papers.arxiv_2405_10698.ratchetPotential`, `ratchetPotentialPeriodic`,
  `dimlessPotential`, `dimlessPotentialPeriodic`, `dimlessGrad`: periodic ratchet potential on
  $\mathbb{R}$ and `AddCircle L` and its piecewise-constant gradient.
* `Papers.arxiv_2405_10698.piecewise_ode_positivity_and_flux`: integrating-factor positivity
  and boundary-slope theorem for two-region piecewise linear ODEs with absorbing boundary
  conditions.

## Source correspondence

* Section II (`Sec:Model`), Eqs. `eq:ratchetpotential`, `eq:RatchetGradient_dimensionless`, and
  dimensionless scales in Section III (`Sec:ProbabilityDensities`) of `arXiv:2405.10698v2`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Dimensionful and dimensionless scales -/

/-- Typical diffusion length scale $\sigma = \sqrt{D_0 / r}$ between resetting events. -/
noncomputable def diffLengthScale (D₀ r : ℝ) : ℝ :=
  Real.sqrt (D₀ / r)

theorem diffLengthScale_def (D₀ r : ℝ) :
    diffLengthScale D₀ r = Real.sqrt (D₀ / r) := by rfl

theorem diffLengthScale_pos {D₀ r : ℝ} (hD : 0 < D₀) (hr : 0 < r) :
    0 < diffLengthScale D₀ r := by
  rw [diffLengthScale_def]
  exact Real.sqrt_pos.mpr (div_pos hD hr)

theorem diffLengthScale_sq {D₀ r : ℝ} (hD : 0 ≤ D₀) (hr : 0 < r) :
    diffLengthScale D₀ r ^ 2 = D₀ / r := by
  rw [diffLengthScale_def]
  exact Real.sq_sqrt (div_nonneg hD hr.le)

/-- Mean duration $\tau = 1 / r$ spent in the diffusion phase per cycle. -/
noncomputable def meanResetWaitTime (r : ℝ) : ℝ :=
  1 / r

theorem meanResetWaitTime_def (r : ℝ) : meanResetWaitTime r = 1 / r := by rfl

theorem meanResetWaitTime_pos {r : ℝ} (hr : 0 < r) : 0 < meanResetWaitTime r := by
  rw [meanResetWaitTime_def]
  exact one_div_pos.mpr hr

/-- Rescaled dimensionless domain length $\ell = L / \sigma$. -/
noncomputable def rescaledLength (L D₀ r : ℝ) : ℝ :=
  L / diffLengthScale D₀ r

theorem rescaledLength_def (L D₀ r : ℝ) :
    rescaledLength L D₀ r = L / diffLengthScale D₀ r := by rfl

theorem rescaledLength_pos {L D₀ r : ℝ} (hL : 0 < L) (hD : 0 < D₀) (hr : 0 < r) :
    0 < rescaledLength L D₀ r := by
  rw [rescaledLength_def]
  exact div_pos hL (diffLengthScale_pos hD hr)

/-- Dimensionless coupling strength $\kappa = h / D_0$. -/
noncomputable def couplingStrength (h D₀ : ℝ) : ℝ :=
  h / D₀

theorem couplingStrength_def (h D₀ : ℝ) : couplingStrength h D₀ = h / D₀ := by rfl

theorem couplingStrength_pos {h D₀ : ℝ} (hh : 0 < h) (hD : 0 < D₀) :
    0 < couplingStrength h D₀ := by
  rw [couplingStrength_def]
  exact div_pos hh hD

/-- Dimensionless ratchet asymmetry parameter $\delta = a / L$. -/
noncomputable def asymmetryParam (a L : ℝ) : ℝ :=
  a / L

theorem asymmetryParam_def (a L : ℝ) : asymmetryParam a L = a / L := by rfl

theorem asymmetryParam_mem_Ioo {a L : ℝ} (ha0 : 0 < a) (haL : a < L) :
    asymmetryParam a L ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [asymmetryParam_def]
  have hL : 0 < L := ha0.trans haL
  exact ⟨div_pos ha0 hL, (div_lt_one hL).mpr haL⟩

/-- Characteristic exponent $\lambda_+^{[1]} = \kappa + \delta\ell$. -/
def lambda1Plus (ℓ κ δ : ℝ) : ℝ :=
  κ + δ * ℓ

theorem lambda1Plus_def (ℓ κ δ : ℝ) : lambda1Plus ℓ κ δ = κ + δ * ℓ := by rfl

/-- Characteristic exponent $\lambda_-^{[1]} = \kappa - \delta\ell$. -/
def lambda1Minus (ℓ κ δ : ℝ) : ℝ :=
  κ - δ * ℓ

theorem lambda1Minus_def (ℓ κ δ : ℝ) : lambda1Minus ℓ κ δ = κ - δ * ℓ := by rfl

/-- Characteristic exponent $\lambda_+^{[2]} = \kappa + (1 - \delta)\ell$. -/
def lambda2Plus (ℓ κ δ : ℝ) : ℝ :=
  κ + (1 - δ) * ℓ

theorem lambda2Plus_def (ℓ κ δ : ℝ) : lambda2Plus ℓ κ δ = κ + (1 - δ) * ℓ := by rfl

/-- Characteristic exponent $\lambda_-^{[2]} = \kappa - (1 - \delta)\ell$. -/
def lambda2Minus (ℓ κ δ : ℝ) : ℝ :=
  κ - (1 - δ) * ℓ

theorem lambda2Minus_def (ℓ κ δ : ℝ) : lambda2Minus ℓ κ δ = κ - (1 - δ) * ℓ := by rfl

theorem lambda1Plus_pos {ℓ κ δ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) :
    0 < lambda1Plus ℓ κ δ := by
  rw [lambda1Plus_def]
  positivity

theorem lambda2Plus_pos {ℓ κ δ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ1 : δ < 1) :
    0 < lambda2Plus ℓ κ δ := by
  rw [lambda2Plus_def]
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
  positivity

/-! ### Periodic piecewise-linear ratchet potential -/

/-- Fundamental-domain profile on $[0, L]$ of the asymmetric ratchet potential $V(x)$ of
height $h$, apex $a \in (0, L)$, and period $L$. -/
noncomputable def ratchetPotentialBase (h a L x : ℝ) : ℝ :=
  if x < a then (h / a) * x else (h / (L - a)) * (L - x)

theorem ratchetPotentialBase_apply (h a L x : ℝ) :
    ratchetPotentialBase h a L x =
      if x < a then (h / a) * x else (h / (L - a)) * (L - x) := by rfl

@[simp]
theorem ratchetPotentialBase_zero {h a L : ℝ} (ha : 0 < a) :
    ratchetPotentialBase h a L 0 = 0 := by
  simp [ratchetPotentialBase_apply, ha]

@[simp]
theorem ratchetPotentialBase_period {h a L : ℝ} (haL : a < L) :
    ratchetPotentialBase h a L L = 0 := by
  simp [ratchetPotentialBase_apply, not_lt.mpr haL.le]

theorem ratchetPotentialBase_apex {h a L : ℝ} (haL : a < L) :
    ratchetPotentialBase h a L a = h := by
  have h1 : L - a ≠ 0 := sub_ne_zero.mpr haL.ne'
  simp [ratchetPotentialBase_apply, h1]

theorem continuousOn_ratchetPotentialBase {h a L : ℝ} (ha0 : 0 < a) (haL : a < L) :
    ContinuousOn (ratchetPotentialBase h a L) (Set.Icc 0 L) := by
  intro x hx
  have ha_ne : a ≠ 0 := ha0.ne'
  have hLa_ne : L - a ≠ 0 := sub_ne_zero.mpr haL.ne'
  have h_left : ContinuousOn (fun y ↦ (h / a) * y) (Set.Icc 0 a) :=
    (continuous_const.mul continuous_id).continuousOn
  have h_right : ContinuousOn (fun y ↦ (h / (L - a)) * (L - y)) (Set.Icc a L) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  have h_eq_left : Set.EqOn (ratchetPotentialBase h a L) (fun y ↦ (h / a) * y) (Set.Icc 0 a) := by
    intro y hy
    rw [ratchetPotentialBase_apply]
    split_ifs with hya
    · rfl
    · have hya_eq : y = a := le_antisymm hy.2 (not_lt.mp hya)
      rw [hya_eq]
      field_simp [ha_ne, hLa_ne]
  have h_eq_right :
      Set.EqOn (ratchetPotentialBase h a L) (fun y ↦ (h / (L - a)) * (L - y)) (Set.Icc a L) := by
    intro y hy
    rw [ratchetPotentialBase_apply]
    split_ifs with hya
    · exfalso; exact (not_lt.mpr hy.1) hya
    · rfl
  have h_left' : ContinuousOn (ratchetPotentialBase h a L) (Set.Icc 0 a) :=
    h_left.congr h_eq_left
  have h_right' : ContinuousOn (ratchetPotentialBase h a L) (Set.Icc a L) :=
    h_right.congr h_eq_right
  have h_glue : ContinuousOn (ratchetPotentialBase h a L) (Set.Icc 0 a ∪ Set.Icc a L) :=
    h_left'.union_of_isClosed h_right' isClosed_Icc isClosed_Icc
  have h_sub : Set.Icc 0 L ⊆ Set.Icc 0 a ∪ Set.Icc a L := by
    intro y hy
    rcases le_or_gt y a with hya | hay
    · exact Or.inl ⟨hy.1, hya⟩
    · exact Or.inr ⟨hay.le, hy.2⟩
  exact (h_glue.mono h_sub) x hx

/-- Periodic ratchet potential as a continuous function on the circle `AddCircle L`. -/
noncomputable def ratchetPotentialPeriodic (h a L : ℝ) : AddCircle L → ℝ :=
  if hL : 0 < L then
    have : Fact (0 < L) := ⟨hL⟩
    AddCircle.liftIco L 0 (ratchetPotentialBase h a L)
  else 0

theorem ratchetPotentialPeriodic_def {h a L : ℝ} (hL : 0 < L) :
    have : Fact (0 < L) := ⟨hL⟩
    ratchetPotentialPeriodic h a L = AddCircle.liftIco L 0 (ratchetPotentialBase h a L) := by
  simp only [ratchetPotentialPeriodic, hL, ↓reduceDIte]

theorem continuous_ratchetPotentialPeriodic {h a L : ℝ} (ha0 : 0 < a) (haL : a < L) :
    Continuous (ratchetPotentialPeriodic h a L) := by
  have hL : 0 < L := ha0.trans haL
  have : Fact (0 < L) := ⟨hL⟩
  rw [ratchetPotentialPeriodic_def hL]
  refine AddCircle.liftIco_zero_continuous (p := L) ?_
    (continuousOn_ratchetPotentialBase ha0 haL)
  rw [ratchetPotentialBase_zero ha0, ratchetPotentialBase_period haL]

/-- Periodic extension to $\mathbb{R}$ of the ratchet potential $V(x)$ on `AddCircle L`. -/
noncomputable def ratchetPotential (h a L x : ℝ) : ℝ :=
  ratchetPotentialPeriodic h a L (x : AddCircle L)

theorem ratchetPotential_def (h a L : ℝ) :
    ratchetPotential h a L = fun x : ℝ ↦ ratchetPotentialPeriodic h a L (x : AddCircle L) := by
  rfl

theorem ratchetPotential_periodic (h a L : ℝ) :
    Function.Periodic (ratchetPotential h a L) L := by
  intro x
  simp [ratchetPotential_def]

theorem ratchetPotential_eq_base {h a L x : ℝ} (hx : x ∈ Set.Ico 0 L) :
    ratchetPotential h a L x = ratchetPotentialBase h a L x := by
  have hL : 0 < L := hx.1.trans_lt hx.2
  have : Fact (0 < L) := ⟨hL⟩
  rw [ratchetPotential_def, ratchetPotentialPeriodic_def hL]
  exact AddCircle.liftIco_zero_coe_apply hx

theorem continuous_ratchetPotential {h a L : ℝ} (ha0 : 0 < a) (haL : a < L) :
    Continuous (ratchetPotential h a L) :=
  (continuous_ratchetPotentialPeriodic ha0 haL).comp (AddCircle.continuous_mk' L)

theorem ratchetPotential_zero {h a L : ℝ} (ha0 : 0 < a) (haL : a < L) :
    ratchetPotential h a L 0 = 0 := by
  rw [ratchetPotential_eq_base ⟨le_rfl, ha0.trans haL⟩, ratchetPotentialBase_zero ha0]

theorem ratchetPotential_period {h a L : ℝ} (ha0 : 0 < a) (haL : a < L) :
    ratchetPotential h a L L = 0 := by
  have hper : ratchetPotential h a L (0 + L) = ratchetPotential h a L 0 :=
    ratchetPotential_periodic h a L 0
  rw [zero_add] at hper
  rw [hper]
  exact ratchetPotential_zero ha0 haL

theorem ratchetPotential_apex {h a L : ℝ} (ha0 : 0 < a) (haL : a < L) :
    ratchetPotential h a L a = h := by
  rw [ratchetPotential_eq_base ⟨ha0.le, haL⟩, ratchetPotentialBase_apex haL]

theorem ratchetPotentialBase_nonneg {h a L x : ℝ}
    (hh : 0 ≤ h) (ha0 : 0 < a) (haL : a < L) (hx : x ∈ Set.Icc 0 L) :
    0 ≤ ratchetPotentialBase h a L x := by
  rw [ratchetPotentialBase_apply]
  split_ifs with hxa
  · exact mul_nonneg (div_nonneg hh ha0.le) hx.1
  · exact mul_nonneg (div_nonneg hh (sub_nonneg.mpr haL.le)) (sub_nonneg.mpr hx.2)

theorem ratchetPotential_nonneg {h a L x : ℝ}
    (hh : 0 ≤ h) (ha0 : 0 < a) (haL : a < L) (hx : x ∈ Set.Icc 0 L) :
    0 ≤ ratchetPotential h a L x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxL
  · rw [ratchetPotential_period ha0 haL]
  · rw [ratchetPotential_eq_base ⟨hx.1, hxL⟩]
    exact ratchetPotentialBase_nonneg hh ha0 haL hx

theorem hasDerivAt_ratchetPotential_left {h a L x : ℝ} (hx0 : 0 < x) (hxa : x < a) (haL : a < L) :
    HasDerivAt (ratchetPotential h a L) (h / a) x := by
  have h_nhds : Set.Ioo 0 a ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨hx0, hxa⟩
  have h_eq : ∀ y ∈ Set.Ioo 0 a, ratchetPotential h a L y = (h / a) * y := by
    intro y hy
    rw [ratchetPotential_eq_base ⟨hy.1.le, hy.2.trans haL⟩, ratchetPotentialBase_apply]
    split_ifs with hya
    · rfl
    · exfalso; exact hya hy.2
  have hd : HasDerivAt (fun y ↦ (h / a) * y) (h / a) x := by
    simpa using (hasDerivAt_id x).const_mul (h / a)
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem h_nhds h_eq)

theorem hasDerivAt_ratchetPotential_right {h a L x : ℝ} (ha0 : 0 < a) (hax : a < x) (hxL : x < L) :
    HasDerivAt (ratchetPotential h a L) (-h / (L - a)) x := by
  have h_nhds : Set.Ioo a L ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨hax, hxL⟩
  have h_eq : ∀ y ∈ Set.Ioo a L, ratchetPotential h a L y = (h / (L - a)) * (L - y) := by
    intro y hy
    rw [ratchetPotential_eq_base ⟨(ha0.trans hy.1).le, hy.2⟩, ratchetPotentialBase_apply]
    split_ifs with hya
    · exfalso; exact (not_lt.mpr hy.1.le) hya
    · rfl
  have hd : HasDerivAt (fun y ↦ (h / (L - a)) * (L - y)) (-h / (L - a)) x := by
    have h1 : HasDerivAt (fun y ↦ L - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub L
    convert h1.const_mul (h / (L - a)) using 1
    ring
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem h_nhds h_eq)

/-- Dimensionless ratchet potential $\tilde{V}(\tilde{x})$ on period $\ell$. -/
noncomputable def dimlessPotential (κ ℓ δ x : ℝ) : ℝ :=
  ratchetPotential κ (δ * ℓ) ℓ x

theorem dimlessPotential_def (κ ℓ δ : ℝ) :
    dimlessPotential κ ℓ δ = ratchetPotential κ (δ * ℓ) ℓ := by rfl

/-- Dimensionless potential on `AddCircle ℓ`. -/
noncomputable def dimlessPotentialPeriodic (κ ℓ δ : ℝ) : AddCircle ℓ → ℝ :=
  ratchetPotentialPeriodic κ (δ * ℓ) ℓ

theorem dimlessPotentialPeriodic_def (κ ℓ δ : ℝ) :
    dimlessPotentialPeriodic κ ℓ δ = ratchetPotentialPeriodic κ (δ * ℓ) ℓ := by rfl

/-- Region-1 dimensionless gradient $\tilde{V}'^{[1]} = \kappa / (\delta \ell)$. -/
noncomputable def dimlessGrad1 (κ ℓ δ : ℝ) : ℝ :=
  κ / (δ * ℓ)

theorem dimlessGrad1_def (κ ℓ δ : ℝ) : dimlessGrad1 κ ℓ δ = κ / (δ * ℓ) := by rfl

/-- Region-2 dimensionless gradient $\tilde{V}'^{[2]} = -\kappa / ((1 - \delta) \ell)$. -/
noncomputable def dimlessGrad2 (κ ℓ δ : ℝ) : ℝ :=
  -κ / ((1 - δ) * ℓ)

theorem dimlessGrad2_def (κ ℓ δ : ℝ) : dimlessGrad2 κ ℓ δ = -κ / ((1 - δ) * ℓ) := by rfl

/-- Piecewise-constant dimensionless gradient $\tilde{V}'(\tilde{x})$ on $[0, \ell)$. -/
noncomputable def dimlessGrad (κ ℓ δ x : ℝ) : ℝ :=
  if x < δ * ℓ then dimlessGrad1 κ ℓ δ else dimlessGrad2 κ ℓ δ

theorem dimlessGrad_apply (κ ℓ δ x : ℝ) :
    dimlessGrad κ ℓ δ x = if x < δ * ℓ then dimlessGrad1 κ ℓ δ else dimlessGrad2 κ ℓ δ := by rfl

theorem dimlessGrad1_pos {ℓ κ δ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) :
    0 < dimlessGrad1 κ ℓ δ := by
  rw [dimlessGrad1_def]
  positivity

theorem dimlessGrad2_neg {ℓ κ δ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ1 : δ < 1) :
    dimlessGrad2 κ ℓ δ < 0 := by
  rw [dimlessGrad2_def, neg_div]
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
  exact neg_lt_zero.mpr (by positivity)

theorem dimlessGrad1_sub_dimlessGrad2 {ℓ κ δ : ℝ}
    (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    dimlessGrad1 κ ℓ δ - dimlessGrad2 κ ℓ δ = κ / (ℓ * δ * (1 - δ)) := by
  rw [dimlessGrad1_def, dimlessGrad2_def]
  field_simp
  ring

theorem dimlessPotential_eq_left {κ ℓ δ x : ℝ}
    (hℓ : 0 < ℓ) (hδ1 : δ < 1) (hx0 : 0 ≤ x) (hx1 : x < δ * ℓ) :
    dimlessPotential κ ℓ δ x = dimlessGrad1 κ ℓ δ * x := by
  have hxℓ : x < ℓ := hx1.trans (mul_lt_of_lt_one_left hℓ hδ1)
  rw [dimlessPotential_def, ratchetPotential_eq_base ⟨hx0, hxℓ⟩, ratchetPotentialBase_apply,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx1)), dimlessGrad1_def]

theorem dimlessPotential_eq_right {κ ℓ δ x : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx1 : δ * ℓ ≤ x) (hx2 : x ≤ ℓ) :
    dimlessPotential κ ℓ δ x = -dimlessGrad2 κ ℓ δ * (ℓ - x) := by
  have h_apex0 : 0 < δ * ℓ := mul_pos hδ0 hℓ
  have h_apexL : δ * ℓ < ℓ := mul_lt_of_lt_one_left hℓ hδ1
  rcases eq_or_lt_of_le hx2 with rfl | hxL
  · rw [dimlessPotential_def, ratchetPotential_period h_apex0 h_apexL]
    ring
  · rw [dimlessPotential_def, ratchetPotential_eq_base ⟨h_apex0.le.trans hx1, hxL⟩,
      ratchetPotentialBase_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hx1) h)),
      dimlessGrad2_def]
    have hsub : ℓ - δ * ℓ = (1 - δ) * ℓ := by ring
    rw [hsub]
    ring

theorem dimlessPotential_scaling {h a L D₀ r x : ℝ}
    (hD : 0 < D₀) (hr : 0 < r) (ha0 : 0 < a) (haL : a < L) (hx : x ∈ Set.Ico 0 L) :
    ratchetPotential h a L x =
      D₀ * dimlessPotential (couplingStrength h D₀) (rescaledLength L D₀ r)
        (asymmetryParam a L) (x / diffLengthScale D₀ r) := by
  have hσ : 0 < diffLengthScale D₀ r := diffLengthScale_pos hD hr
  have hL : 0 < L := ha0.trans haL
  have hℓ : 0 < rescaledLength L D₀ r := rescaledLength_pos hL hD hr
  have hx' : x / diffLengthScale D₀ r ∈ Set.Ico 0 (rescaledLength L D₀ r) :=
    ⟨div_nonneg hx.1 hσ.le, div_lt_div_of_pos_right hx.2 hσ⟩
  rw [ratchetPotential_eq_base hx, dimlessPotential_def, ratchetPotential_eq_base hx']
  rw [ratchetPotentialBase_apply, ratchetPotentialBase_apply]
  have h_apex : asymmetryParam a L * rescaledLength L D₀ r = a / diffLengthScale D₀ r := by
    rw [asymmetryParam_def, rescaledLength_def]
    field_simp
  rw [h_apex]
  have h_cmp : x / diffLengthScale D₀ r < a / diffLengthScale D₀ r ↔ x < a :=
    div_lt_div_iff_of_pos_right hσ
  by_cases hxa : x < a
  · have hxa' : x / diffLengthScale D₀ r < a / diffLengthScale D₀ r := h_cmp.mpr hxa
    simp only [hxa, ↓reduceIte, hxa', couplingStrength_def]
    field_simp
  · have hxa' : ¬ x / diffLengthScale D₀ r < a / diffLengthScale D₀ r := by
      rw [h_cmp]
      exact hxa
    simp only [hxa, ↓reduceIte, hxa', couplingStrength_def, rescaledLength_def]
    field_simp

theorem dimlessPotential_reflect {κ ℓ δ x : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : x ∈ Set.Icc 0 ℓ) :
    dimlessPotential κ ℓ (1 - δ) (ℓ - x) = dimlessPotential κ ℓ δ x := by
  rcases lt_trichotomy x (δ * ℓ) with hx_lt | rfl | hx_gt
  · have h_ge : (1 - δ) * ℓ ≤ ℓ - x := by linarith
    rw [dimlessPotential_eq_right hℓ (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0) h_ge
      (by linarith [hx.1]), dimlessPotential_eq_left hℓ hδ1 hx.1 hx_lt]
    rw [dimlessGrad2_def, dimlessGrad1_def]
    have h1 : (1 - (1 - δ)) * ℓ = δ * ℓ := by ring
    rw [h1]
    ring
  · have h_eq : (1 - δ) * ℓ = ℓ - δ * ℓ := by ring
    rw [← h_eq, dimlessPotential_def, ratchetPotential_apex (mul_pos (sub_pos.mpr hδ1) hℓ)
      (mul_lt_of_lt_one_left hℓ (sub_lt_self 1 hδ0)),
      dimlessPotential_def, ratchetPotential_apex (mul_pos hδ0 hℓ)
      (mul_lt_of_lt_one_left hℓ hδ1)]
  · have h_lt : ℓ - x < (1 - δ) * ℓ := by linarith
    rw [dimlessPotential_eq_left hℓ (sub_lt_self 1 hδ0)
      (by linarith [hx.2]) h_lt, dimlessPotential_eq_right hℓ hδ0 hδ1 hx_gt.le hx.2]
    rw [dimlessGrad1_def, dimlessGrad2_def]
    ring

/-! ### Reusable calculus and integrating-factor ODE lemmas -/

theorem hasDerivAt_exp_mul_deriv {u' : ℝ → ℝ} {c q x : ℝ}
    (hu' : HasDerivAt u' (-c * u' x - q) x) :
    HasDerivAt (fun t ↦ Real.exp (c * t) * u' t) (-Real.exp (c * x) * q) x := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (c * t)) (Real.exp (c * x) * c) x := by
    simpa using (hasDerivAt_id x |>.const_mul c).exp
  convert hexp.mul hu' using 1
  ring

theorem strictAntiOn_of_integrating_factor {u' q : ℝ → ℝ} {c a b : ℝ}
    (hc : ContinuousOn (fun x ↦ Real.exp (c * x) * u' x) (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt u' (-c * u' x - q x) x)
    (hq : ∀ x ∈ Set.Ioo a b, 0 < q x) :
    StrictAntiOn (fun x ↦ Real.exp (c * x) * u' x) (Set.Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) hc ?_
  intro x hx
  rw [interior_Icc] at hx
  have hexp : HasDerivAt (fun t ↦ Real.exp (c * t)) (Real.exp (c * x) * c) x := by
    simpa using (hasDerivAt_id x |>.const_mul c).exp
  have hprod :
      HasDerivAt (fun t ↦ Real.exp (c * t) * u' t) (-Real.exp (c * x) * q x) x := by
    convert hexp.mul (hd x hx) using 1
    ring
  rw [hprod.deriv]
  have hpos : 0 < Real.exp (c * x) * q x := mul_pos (Real.exp_pos _) (hq x hx)
  linarith

private theorem deriv_neg_on_right_of_mvt_nonpos {u u' : ℝ → ℝ} {c a b x₀ : ℝ}
    (ha : a < x₀)
    (h_anti : StrictAntiOn (fun x ↦ Real.exp (c * x) * u' x) (Set.Icc a b))
    (h_cont : ContinuousOn u (Set.Icc a x₀))
    (h_deriv : ∀ x ∈ Set.Ioo a x₀, HasDerivAt u (u' x) x)
    (hu_a : u a = 0) (hu_x₀ : u x₀ ≤ 0) :
    ∀ x ∈ Set.Icc x₀ b, u' x < 0 := by
  obtain ⟨ξ, hξ, h_mvt⟩ := exists_hasDerivAt_eq_slope u u' ha h_cont h_deriv
  have hu'_ξ : u' ξ ≤ 0 := by
    have h_div : (u x₀ - u a) / (x₀ - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hu_a, hu_x₀]) (sub_pos.mpr ha).le
    linarith
  have h_weighted_ξ : Real.exp (c * ξ) * u' ξ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hu'_ξ
  intro x hx
  have hξ_mem : ξ ∈ Set.Icc a b := ⟨hξ.1.le, (hξ.2.le.trans hx.1).trans hx.2⟩
  have hx_mem : x ∈ Set.Icc a b := ⟨ha.le.trans hx.1, hx.2⟩
  have h_lt : Real.exp (c * x) * u' x < Real.exp (c * ξ) * u' ξ :=
    h_anti hξ_mem hx_mem (hξ.2.trans_le hx.1)
  by_contra h_ge
  push Not at h_ge
  linarith [mul_nonneg (Real.exp_pos (c * x)).le h_ge]

private theorem deriv_pos_on_left_of_mvt_nonpos {u u' : ℝ → ℝ} {c a b x₀ : ℝ}
    (hb : x₀ < b)
    (h_anti : StrictAntiOn (fun x ↦ Real.exp (c * x) * u' x) (Set.Icc a b))
    (h_cont : ContinuousOn u (Set.Icc x₀ b))
    (h_deriv : ∀ x ∈ Set.Ioo x₀ b, HasDerivAt u (u' x) x)
    (hu_b : u b = 0) (hu_x₀ : u x₀ ≤ 0) :
    ∀ x ∈ Set.Icc a x₀, 0 < u' x := by
  obtain ⟨ξ, hξ, h_mvt⟩ := exists_hasDerivAt_eq_slope u u' hb h_cont h_deriv
  have hu'_ξ : 0 ≤ u' ξ := by
    have h_div : 0 ≤ (u b - u x₀) / (b - x₀) :=
      div_nonneg (by linarith [hu_b, hu_x₀]) (sub_pos.mpr hb).le
    linarith
  have h_weighted_ξ : 0 ≤ Real.exp (c * ξ) * u' ξ :=
    mul_nonneg (Real.exp_pos _).le hu'_ξ
  intro x hx
  have hξ_mem : ξ ∈ Set.Icc a b := ⟨(hx.1.trans hx.2).trans hξ.1.le, hξ.2.le⟩
  have hx_mem : x ∈ Set.Icc a b := ⟨hx.1, hx.2.trans hb.le⟩
  have h_lt : Real.exp (c * ξ) * u' ξ < Real.exp (c * x) * u' x :=
    h_anti hx_mem hξ_mem (hx.2.trans_lt hξ.1)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (c * x))).mp (h_weighted_ξ.trans_lt h_lt)

/-- Integrating-factor positivity and boundary-flux lemma for a two-region steady linear
advection-diffusion ODE `u'' + c_i u' = -q` with absorbing endpoints `u(0) = u(L) = 0`,
continuity at the apex `m ∈ (0, L)`, and jump condition `u₁'(m) - u₂'(m) ≥ -K u(m)` (`K ≥ 0`).
Proves `0 < u` on `(0, L)`, `0 < u₁'(0)`, and `u₂'(L) < 0`. -/
theorem piecewise_ode_positivity_and_flux
    {u₁ u₂ u₁' u₂' q : ℝ → ℝ} {c₁ c₂ m L K : ℝ}
    (hm0 : 0 < m) (hmL : m < L) (hK : 0 ≤ K)
    (hu₁_cont : ContinuousOn u₁ (Set.Icc 0 m))
    (hu₂_cont : ContinuousOn u₂ (Set.Icc m L))
    (hu₁'_cont : ContinuousOn u₁' (Set.Icc 0 m))
    (hu₂'_cont : ContinuousOn u₂' (Set.Icc m L))
    (hu₁_d : ∀ x ∈ Set.Ioo 0 m, HasDerivAt u₁ (u₁' x) x)
    (hu₂_d : ∀ x ∈ Set.Ioo m L, HasDerivAt u₂ (u₂' x) x)
    (hu₁''_d : ∀ x ∈ Set.Ioo 0 m, HasDerivAt u₁' (-c₁ * u₁' x - q x) x)
    (hu₂''_d : ∀ x ∈ Set.Ioo m L, HasDerivAt u₂' (-c₂ * u₂' x - q x) x)
    (hq1 : ∀ x ∈ Set.Ioo 0 m, 0 < q x)
    (hq2 : ∀ x ∈ Set.Ioo m L, 0 < q x)
    (hbc0 : u₁ 0 = 0) (hbcL : u₂ L = 0) (hcont_m : u₁ m = u₂ m)
    (hjump_m : -(K * u₁ m) ≤ u₁' m - u₂' m) :
    (∀ x ∈ Set.Ioo 0 m, 0 < u₁ x) ∧
    (∀ x ∈ Set.Icc m L, x < L → 0 < u₂ x) ∧
    0 < u₁' 0 ∧ u₂' L < 0 := by
  have h_anti1 : StrictAntiOn (fun x ↦ Real.exp (c₁ * x) * u₁' x) (Set.Icc 0 m) :=
    strictAntiOn_of_integrating_factor
      ((continuous_const.mul continuous_id).continuousOn.rexp.mul hu₁'_cont) hu₁''_d hq1
  have h_anti2 : StrictAntiOn (fun x ↦ Real.exp (c₂ * x) * u₂' x) (Set.Icc m L) :=
    strictAntiOn_of_integrating_factor
      ((continuous_const.mul continuous_id).continuousOn.rexp.mul hu₂'_cont) hu₂''_d hq2
  have hm_pos : 0 < u₁ m := by
    by_contra hm_le
    push Not at hm_le
    obtain ⟨ξ₁, hξ₁, h_mvt1⟩ := exists_hasDerivAt_eq_slope u₁ u₁' hm0 hu₁_cont hu₁_d
    have hu₁'_ξ : u₁' ξ₁ ≤ 0 := by
      have h_div : (u₁ m - u₁ 0) / (m - 0) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hbc0, hm_le]) (sub_pos.mpr hm0).le
      linarith
    have hm1_neg : u₁' m < 0 := by
      have h_lt : Real.exp (c₁ * m) * u₁' m < Real.exp (c₁ * ξ₁) * u₁' ξ₁ :=
        h_anti1 ⟨hξ₁.1.le, hξ₁.2.le⟩ ⟨hm0.le, le_rfl⟩ hξ₁.2
      have h_le : Real.exp (c₁ * ξ₁) * u₁' ξ₁ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hu₁'_ξ
      by_contra h_ge
      push Not at h_ge
      linarith [mul_nonneg (Real.exp_pos (c₁ * m)).le h_ge]
    obtain ⟨ξ₂, hξ₂, h_mvt2⟩ := exists_hasDerivAt_eq_slope u₂ u₂' hmL hu₂_cont hu₂_d
    have hu₂'_ξ : 0 ≤ u₂' ξ₂ := by
      have h_div : 0 ≤ (u₂ L - u₂ m) / (L - m) :=
        div_nonneg (by linarith [hbcL, hcont_m, hm_le]) (sub_pos.mpr hmL).le
      linarith
    have hm2_pos : 0 < u₂' m := by
      have h_lt : Real.exp (c₂ * ξ₂) * u₂' ξ₂ < Real.exp (c₂ * m) * u₂' m :=
        h_anti2 ⟨le_rfl, hmL.le⟩ ⟨hξ₂.1.le, hξ₂.2.le⟩ hξ₂.1
      have h_le : 0 ≤ Real.exp (c₂ * ξ₂) * u₂' ξ₂ :=
        mul_nonneg (Real.exp_pos _).le hu₂'_ξ
      exact (mul_pos_iff_of_pos_left (Real.exp_pos (c₂ * m))).mp (h_le.trans_lt h_lt)
    have hKu : 0 ≤ -(K * u₁ m) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hK hm_le)
    linarith
  have hu₁_pos : ∀ x ∈ Set.Ioo 0 m, 0 < u₁ x := by
    intro x hx
    by_contra hx_le
    push Not at hx_le
    have h_neg := deriv_neg_on_right_of_mvt_nonpos hx.1 h_anti1
      (hu₁_cont.mono (Set.Icc_subset_Icc_right hx.2.le))
      (fun t ht ↦ hu₁_d t ⟨ht.1, ht.2.trans hx.2⟩) hbc0 hx_le
    obtain ⟨η, hη, h_mvt⟩ := exists_hasDerivAt_eq_slope u₁ u₁' hx.2
      (hu₁_cont.mono (Set.Icc_subset_Icc_left hx.1.le))
      (fun t ht ↦ hu₁_d t ⟨hx.1.trans ht.1, ht.2⟩)
    have h_eta_neg : u₁' η < 0 := h_neg η ⟨hη.1.le, hη.2.le⟩
    have h_slope : (u₁ m - u₁ x) / (m - x) > 0 :=
      div_pos (by linarith) (sub_pos.mpr hx.2)
    linarith
  have hu₂_pos_Ioo : ∀ x ∈ Set.Ioo m L, 0 < u₂ x := by
    intro x hx
    by_contra hx_le
    push Not at hx_le
    have h_pos := deriv_pos_on_left_of_mvt_nonpos hx.2 h_anti2
      (hu₂_cont.mono (Set.Icc_subset_Icc_left hx.1.le))
      (fun t ht ↦ hu₂_d t ⟨hx.1.trans ht.1, ht.2⟩) hbcL hx_le
    obtain ⟨η, hη, h_mvt⟩ := exists_hasDerivAt_eq_slope u₂ u₂' hx.1
      (hu₂_cont.mono (Set.Icc_subset_Icc_right hx.2.le))
      (fun t ht ↦ hu₂_d t ⟨ht.1, ht.2.trans hx.2⟩)
    have h_eta_pos : 0 < u₂' η := h_pos η ⟨hη.1.le, hη.2.le⟩
    have h_slope : (u₂ x - u₂ m) / (x - m) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx.1)
    linarith
  have hu₂_pos : ∀ x ∈ Set.Icc m L, x < L → 0 < u₂ x := by
    intro x hx hxL
    rcases eq_or_lt_of_le hx.1 with rfl | hmx
    · linarith
    · exact hu₂_pos_Ioo x ⟨hmx, hxL⟩
  have h0_pos : 0 < u₁' 0 := by
    by_contra h0_le
    push Not at h0_le
    have h_w0 : Real.exp (c₁ * 0) * u₁' 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h0_le
    have h_neg : ∀ t ∈ Set.Ioo 0 m, u₁' t < 0 := by
      intro t ht
      have h_lt := h_anti1 ⟨le_rfl, hm0.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
      by_contra h_ge
      push Not at h_ge
      linarith [mul_nonneg (Real.exp_pos (c₁ * t)).le h_ge]
    obtain ⟨η, hη, h_mvt⟩ := exists_hasDerivAt_eq_slope u₁ u₁' hm0 hu₁_cont hu₁_d
    have h_eta_neg := h_neg η hη
    have h_slope : (u₁ m - u₁ 0) / (m - 0) > 0 := div_pos (by linarith) (sub_pos.mpr hm0)
    linarith
  have hL_neg : u₂' L < 0 := by
    by_contra hL_ge
    push Not at hL_ge
    have h_wL : 0 ≤ Real.exp (c₂ * L) * u₂' L :=
      mul_nonneg (Real.exp_pos _).le hL_ge
    have h_pos : ∀ t ∈ Set.Ioo m L, 0 < u₂' t := by
      intro t ht
      have h_lt := h_anti2 ⟨ht.1.le, ht.2.le⟩ ⟨hmL.le, le_rfl⟩ ht.2
      exact (mul_pos_iff_of_pos_left (Real.exp_pos (c₂ * t))).mp (h_wL.trans_lt h_lt)
    obtain ⟨η, hη, h_mvt⟩ := exists_hasDerivAt_eq_slope u₂ u₂' hmL hu₂_cont hu₂_d
    have h_eta_pos := h_pos η hη
    have h_slope : (u₂ L - u₂ m) / (L - m) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hmL)
    linarith
  exact ⟨hu₁_pos, hu₂_pos, h0_pos, hL_neg⟩

end

end Papers.arxiv_2405_10698

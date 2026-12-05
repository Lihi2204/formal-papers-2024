module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cosmological Barotropic Fluid System, Transition Line, and Normalized Variables

This module formalizes the physical setup, parameter-space geometry, phase-transition curve,
and expansion-normalized fluid variables for cosmological barotropic perfect fluids on flat
power-law FLRW spacetimes from `arXiv:2405.03431v1`, proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_03431.barotropicPressure` and
  `Papers.arxiv_2405_03431.barotropicSoundSpeed`: linear barotropic equation of state $p = K\rho$
  and sound speed $c_S = \sqrt{K}$, covering dust ($K = 0$) and radiation ($K = 1/3$).
- `Papers.arxiv_2405_03431.powerLawScaleFactor`: power-law FLRW scale factor $a(t) = t^\alpha$
  with first and second derivatives and the kinematic trichotomy between static ($\alpha = 0$),
  decelerated ($0 < \alpha < 1$), linear ($\alpha = 1$), and accelerated ($1 < \alpha$) expansion.
- `Papers.arxiv_2405_03431.IsDeceleratedFluidParam`,
  `Papers.arxiv_2405_03431.criticalSoundSpeedSq`,
  `Papers.arxiv_2405_03431.criticalExpansionRate`,
  `Papers.arxiv_2405_03431.burgersThresholdSq`,
  `Papers.arxiv_2405_03431.IsInStableFluidRegion`,
  `Papers.arxiv_2405_03431.IsInUnstableFluidRegion`, and
  `Papers.arxiv_2405_03431.IsInCouplingInstabilityRegion`: decelerated parameter space
  $(0, 1) \times [0, 1/3]$, critical transition curve $K_{\mathrm{crit}}(\alpha) = 1 - 2/(3\alpha)$,
  four-way algebraic stability equivalence, phase transition on $(2/3, 1)$, dust versus positive
  sound-speed discontinuity on $(1/2, 2/3]$, and the coupling-induced shock region.
- `Papers.arxiv_2405_03431.IsLorentzNormalizedVel`,
  `Papers.arxiv_2405_03431.expansionNormVel`, and
  `Papers.arxiv_2405_03431.expansionNormLogRho`: unit timelike normalization, normalized
  variables $(v, L)$, subluminality $|v| < 1$, bijective reconstruction, and quiet-fluid formulas.

## Source correspondence

- `\label{Euler}` and `\label{eos}`: barotropic equation of state $p = K\rho$, $c_S = \sqrt{K}$,
  and homogeneous FLRW continuity relation for quiet fluids.
- `\label{spacetimemetric}` and `\label{expansionrate}`: scale factor $a(t) = t^\alpha$ and
  kinematic expansion regimes.
- `\label{transitionline}` and `\label{fig:n2}`: critical curve
  $K_{\mathrm{crit}}(\alpha) = 1 - 2/(3\alpha)$ and all six primary parameter-space observations.
- Section II variable normalization: Lorentz normalization of $(u^0, u^1)$ and $(v, L)$.

## Source observations

- In the introductory summary list (`arXiv:2405.03431v1`), bullet 2 states informally that all
  barotropic fluids are unstable when $\alpha < 2/3$, whereas bullet 5 and Section IV clarify that
  on $K = 0$ with $1/2 < \alpha \le 2/3$, pressureless dust ($c_S = 0$) is stable ($2\alpha > 1$)
  while every fluid with $0 < K \le 1/3$ satisfies $K > K_{\mathrm{crit}}(\alpha)$ and lies in
  `IsInUnstableFluidRegion`; bullet 4 also writes "sufficiently small relative to the expansion
  rate" as a prose slip for "sufficiently large relative to the expansion rate".
-/

public section

noncomputable section

namespace Papers.arxiv_2405_03431

/-! ### Barotropic Equation of State and Speed of Sound -/

/-- Linear barotropic equation of state $p = K\rho$ with barotropic parameter $K$. -/
def barotropicPressure (K ρ : ℝ) : ℝ := K * ρ

theorem barotropicPressure_def : barotropicPressure = fun K ρ ↦ K * ρ := by rfl

@[simp, grind =]
theorem barotropicPressure_apply (K ρ : ℝ) : barotropicPressure K ρ = K * ρ := by rfl

/-- Speed of sound $c_S = \sqrt{K}$ of a linear barotropic fluid with parameter $K$. -/
def barotropicSoundSpeed (K : ℝ) : ℝ := Real.sqrt K

theorem barotropicSoundSpeed_def : barotropicSoundSpeed = fun K ↦ Real.sqrt K := by rfl

@[simp, grind =]
theorem barotropicSoundSpeed_apply (K : ℝ) : barotropicSoundSpeed K = Real.sqrt K := by rfl

/-- The barotropic sound speed $\sqrt{K}$ is nonnegative. -/
theorem barotropicSoundSpeed_nonneg (K : ℝ) : 0 ≤ barotropicSoundSpeed K := by
  simp [Real.sqrt_nonneg]

/-- For $K > 0$, the barotropic sound speed $\sqrt{K}$ is strictly positive. -/
theorem barotropicSoundSpeed_pos {K : ℝ} (hK : 0 < K) : 0 < barotropicSoundSpeed K := by
  simpa using Real.sqrt_pos.mpr hK

/-- For $K \ge 0$, the squared barotropic sound speed equals $K$. -/
theorem sq_barotropicSoundSpeed {K : ℝ} (hK : 0 ≤ K) : barotropicSoundSpeed K ^ 2 = K := by
  simpa using Real.sq_sqrt hK

/-- Pressureless dust ($K = 0$) has identically vanishing pressure. -/
theorem barotropicPressure_dust (ρ : ℝ) : barotropicPressure 0 ρ = 0 := by simp

/-- Pressureless dust ($K = 0$) has vanishing speed of sound. -/
theorem barotropicSoundSpeed_dust : barotropicSoundSpeed 0 = 0 := by simp

/-- A radiation fluid ($K = 1/3$) has pressure $p = \rho / 3$. -/
theorem barotropicPressure_radiation (ρ : ℝ) : barotropicPressure (1 / 3) ρ = ρ / 3 := by
  simp [div_eq_inv_mul]

/-- A radiation fluid ($K = 1/3$) has squared sound speed $c_S^2 = 1/3$. -/
theorem sq_barotropicSoundSpeed_radiation : barotropicSoundSpeed (1 / 3) ^ 2 = 1 / 3 :=
  sq_barotropicSoundSpeed (by norm_num)

/-- For $0 \le K \le 1/3$ and $\rho \ge 0$, fluid pressure is nonnegative and bounded by radiation
pressure. -/
theorem barotropicPressure_bounds {K ρ : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1 / 3) (hρ : 0 ≤ ρ) :
    0 ≤ barotropicPressure K ρ ∧ barotropicPressure K ρ ≤ barotropicPressure (1 / 3) ρ := by
  simp only [barotropicPressure_apply]
  exact ⟨mul_nonneg hK₀ hρ, mul_le_mul_of_nonneg_right hK₁ hρ⟩

/-- The derivative of barotropic pressure $p(\rho) = K\rho$ with respect to $\rho$ equals $K$. -/
theorem hasDerivAt_barotropicPressure (K ρ : ℝ) : HasDerivAt (barotropicPressure K) K ρ := by
  rw [barotropicPressure_def]
  simpa using (hasDerivAt_id ρ).const_mul K

/-- For $K \ge 0$, $\frac{dp}{d\rho} = c_S^2$. -/
theorem deriv_barotropicPressure_eq_sq_soundSpeed {K : ℝ} (hK : 0 ≤ K) (ρ : ℝ) :
    deriv (barotropicPressure K) ρ = barotropicSoundSpeed K ^ 2 := by
  rw [(hasDerivAt_barotropicPressure K ρ).deriv, sq_barotropicSoundSpeed hK]

/-! ### Power-Law Scale Factor and Kinematic Expansion Regimes -/

/-- Power-law cosmological scale factor $a(t) = t^\alpha$ with expansion exponent $\alpha$. -/
def powerLawScaleFactor (α t : ℝ) : ℝ := t ^ α

theorem powerLawScaleFactor_def : powerLawScaleFactor = fun α t ↦ t ^ α := by rfl

@[simp, grind =]
theorem powerLawScaleFactor_apply (α t : ℝ) : powerLawScaleFactor α t = t ^ α := by rfl

/-- For positive cosmological time $t > 0$, the power-law scale factor $t^\alpha$ is positive. -/
theorem powerLawScaleFactor_pos (α : ℝ) {t : ℝ} (ht : 0 < t) : 0 < powerLawScaleFactor α t :=
  Real.rpow_pos_of_pos ht α

theorem powerLawScaleFactor_one_right (α : ℝ) : powerLawScaleFactor α 1 = 1 := by simp

theorem powerLawScaleFactor_zero_left (t : ℝ) : powerLawScaleFactor 0 t = 1 := by simp

/-- During a radiation-dominated FLRW phase ($\alpha = 1/2$), $a(t) = \sqrt{t}$ for $t \ge 0$. -/
theorem powerLawScaleFactor_radiation_eq_sqrt {t : ℝ} (_ht : 0 ≤ t) :
    powerLawScaleFactor (1 / 2) t = Real.sqrt t := by
  rw [powerLawScaleFactor_apply, Real.sqrt_eq_rpow]

/-- First time derivative $\dot a(t) = \alpha t^{\alpha - 1}$ of $a(t) = t^\alpha$ for $t > 0$. -/
theorem hasDerivAt_powerLawScaleFactor (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (powerLawScaleFactor α) (α * t ^ (α - 1)) t := by
  rw [powerLawScaleFactor_def]
  exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')

/-- Explicit formula for $\dot a(t)$ at $t > 0$. -/
theorem deriv_powerLawScaleFactor (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (powerLawScaleFactor α) t = α * t ^ (α - 1) :=
  (hasDerivAt_powerLawScaleFactor α ht).deriv

/-- Second time derivative $\ddot a(t) = \alpha(\alpha - 1) t^{\alpha - 2}$ for $t > 0$. -/
theorem hasDerivAt_deriv_powerLawScaleFactor (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (powerLawScaleFactor α)) (α * (α - 1) * t ^ (α - 2)) t := by
  have h_inner : HasDerivAt (fun s : ℝ ↦ α * s ^ (α - 1)) (α * ((α - 1) * t ^ (α - 2))) t := by
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (α - 1)) ((α - 1) * t ^ (α - 1 - 1)) t :=
      Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht.ne')
    have heq : α - 1 - 1 = α - 2 := by ring
    rw [heq] at hrpow
    exact hrpow.const_mul α
  have h_ev : (fun s : ℝ ↦ α * s ^ (α - 1)) =ᶠ[nhds t] deriv (powerLawScaleFactor α) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (deriv_powerLawScaleFactor α hs).symm
  rw [mul_assoc]
  exact h_inner.congr_of_eventuallyEq h_ev.symm

/-- Explicit formula for $\ddot a(t)$ at $t > 0$. -/
theorem second_deriv_powerLawScaleFactor (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (powerLawScaleFactor α)) t = α * (α - 1) * t ^ (α - 2) :=
  (hasDerivAt_deriv_powerLawScaleFactor α ht).deriv

/-- In the absence of expansion ($\alpha = 0$), the scale factor has $\dot a(t) = 0$. -/
theorem static_expansion_deriv_zero (t : ℝ) : deriv (powerLawScaleFactor 0) t = 0 := by
  have h : powerLawScaleFactor 0 = fun _ ↦ (1 : ℝ) := by ext s; simp
  rw [h, deriv_const]

/-- In the decelerated regime $0 < \alpha < 1$, $\dot a(t) > 0$ and $\ddot a(t) < 0$ for $t > 0$. -/
theorem decelerated_expansion_deriv_pos_and_second_deriv_neg {α t : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (ht : 0 < t) :
    0 < deriv (powerLawScaleFactor α) t ∧ deriv (deriv (powerLawScaleFactor α)) t < 0 := by
  rw [deriv_powerLawScaleFactor α ht, second_deriv_powerLawScaleFactor α ht]
  refine ⟨mul_pos hα₀ (Real.rpow_pos_of_pos ht (α - 1)), ?_⟩
  have hneg : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα₀ (sub_neg.mpr hα₁)
  exact mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos ht (α - 2))

/-- For linear expansion ($\alpha = 1$), $\ddot a(t) = 0$ for all $t > 0$. -/
theorem linear_expansion_second_deriv_zero {t : ℝ} (ht : 0 < t) :
    deriv (deriv (powerLawScaleFactor 1)) t = 0 := by
  rw [second_deriv_powerLawScaleFactor 1 ht]; ring

/-- In the accelerated expansion regime $\alpha > 1$, $\ddot a(t) > 0$ for all $t > 0$. -/
theorem accelerated_expansion_second_deriv_pos {α t : ℝ} (hα : 1 < α) (ht : 0 < t) :
    0 < deriv (deriv (powerLawScaleFactor α)) t := by
  rw [second_deriv_powerLawScaleFactor α ht]
  exact mul_pos (mul_pos (by linarith) (sub_pos.mpr hα)) (Real.rpow_pos_of_pos ht (α - 2))

/-! ### Decelerated Fluid Parameter Space, Critical Curve, and Primary Observations -/

/-- Admissible parameter space $\{(\alpha, K) \mid 0 < \alpha < 1,\; 0 \le K \le 1/3\}$ of
decelerated power-law expansion rates and barotropic sound speeds between dust and radiation. -/
def IsDeceleratedFluidParam (α K : ℝ) : Prop := 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ K ≤ 1 / 3

theorem isDeceleratedFluidParam_def :
    IsDeceleratedFluidParam = fun α K ↦ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ K ≤ 1 / 3 := by rfl

@[simp, grind =]
theorem isDeceleratedFluidParam_iff (α K : ℝ) :
    IsDeceleratedFluidParam α K ↔ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ K ≤ 1 / 3 := by rfl

/-- Critical squared speed of sound $K_{\mathrm{crit}}(\alpha) = 1 - \frac{2}{3\alpha}$ separating
the stable and unstable regions in the decelerated $(\alpha, K)$-parameter space. -/
def criticalSoundSpeedSq (α : ℝ) : ℝ := 1 - 2 / (3 * α)

theorem criticalSoundSpeedSq_def : criticalSoundSpeedSq = fun α ↦ 1 - 2 / (3 * α) := by rfl

@[simp, grind =]
theorem criticalSoundSpeedSq_apply (α : ℝ) : criticalSoundSpeedSq α = 1 - 2 / (3 * α) := by rfl

/-- Critical expansion exponent $\alpha_{\mathrm{crit}}(K) = \frac{2}{3(1 - K)}$ inverse to the
transition curve $K_{\mathrm{crit}}(\alpha)$. -/
def criticalExpansionRate (K : ℝ) : ℝ := 2 / (3 * (1 - K))

theorem criticalExpansionRate_def : criticalExpansionRate = fun K ↦ 2 / (3 * (1 - K)) := by rfl

@[simp, grind =]
theorem criticalExpansionRate_apply (K : ℝ) : criticalExpansionRate K = 2 / (3 * (1 - K)) := by rfl

/-- Upper squared sound-speed threshold $K_{\mathrm{B}}(\alpha) = \frac{2}{3} - \frac{1}{3\alpha}$
that would govern stabilization if density-gradient coupling were negligible. -/
def burgersThresholdSq (α : ℝ) : ℝ := 2 / 3 - 1 / (3 * α)

theorem burgersThresholdSq_def : burgersThresholdSq = fun α ↦ 2 / 3 - 1 / (3 * α) := by rfl

@[simp, grind =]
theorem burgersThresholdSq_apply (α : ℝ) : burgersThresholdSq α = 2 / 3 - 1 / (3 * α) := by rfl

/-- Stable fluid region below the critical curve: $0 < \alpha < 1$, $0 \le K \le 1/3$, and
$K < K_{\mathrm{crit}}(\alpha)$. -/
def IsInStableFluidRegion (α K : ℝ) : Prop :=
  IsDeceleratedFluidParam α K ∧ K < criticalSoundSpeedSq α

theorem isInStableFluidRegion_def :
    IsInStableFluidRegion = fun α K ↦ IsDeceleratedFluidParam α K ∧ K < criticalSoundSpeedSq α := by
  rfl

@[simp, grind =]
theorem isInStableFluidRegion_iff (α K : ℝ) :
    IsInStableFluidRegion α K ↔ IsDeceleratedFluidParam α K ∧ K < criticalSoundSpeedSq α := by rfl

/-- Unstable fluid region on or above the critical curve: $0 < \alpha < 1$, $0 \le K \le 1/3$, and
$K_{\mathrm{crit}}(\alpha) \le K$. -/
def IsInUnstableFluidRegion (α K : ℝ) : Prop :=
  IsDeceleratedFluidParam α K ∧ criticalSoundSpeedSq α ≤ K

theorem isInUnstableFluidRegion_def :
    IsInUnstableFluidRegion =
      fun α K ↦ IsDeceleratedFluidParam α K ∧ criticalSoundSpeedSq α ≤ K := by rfl

@[simp, grind =]
theorem isInUnstableFluidRegion_iff (α K : ℝ) :
    IsInUnstableFluidRegion α K ↔ IsDeceleratedFluidParam α K ∧ criticalSoundSpeedSq α ≤ K := by
  rfl

/-- Subregion $1 - \frac{2}{3\alpha} < K < \frac{2}{3} - \frac{1}{3\alpha}$ within the decelerated
parameter space in which shock formation is driven by fluid-density coupling. -/
def IsInCouplingInstabilityRegion (α K : ℝ) : Prop :=
  IsDeceleratedFluidParam α K ∧ criticalSoundSpeedSq α < K ∧ K < burgersThresholdSq α

theorem isInCouplingInstabilityRegion_def :
    IsInCouplingInstabilityRegion =
      fun α K ↦ IsDeceleratedFluidParam α K ∧
        criticalSoundSpeedSq α < K ∧ K < burgersThresholdSq α := by rfl

@[simp, grind =]
theorem isInCouplingInstabilityRegion_iff (α K : ℝ) :
    IsInCouplingInstabilityRegion α K ↔
      IsDeceleratedFluidParam α K ∧ criticalSoundSpeedSq α < K ∧ K < burgersThresholdSq α := by rfl

/-- Every admissible decelerated pair $(\alpha, K)$ lies either in the stable or unstable region. -/
theorem isDeceleratedFluidParam_iff_stable_or_unstable (α K : ℝ) :
    IsDeceleratedFluidParam α K ↔ IsInStableFluidRegion α K ∨ IsInUnstableFluidRegion α K := by
  simp only [isInStableFluidRegion_iff, isInUnstableFluidRegion_iff]
  refine ⟨fun h ↦ (lt_or_ge K (criticalSoundSpeedSq α)).imp (⟨h, ·⟩) (⟨h, ·⟩), ?_⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

/-- The stable and unstable fluid regions are mutually disjoint. -/
theorem not_isInStableFluidRegion_and_isInUnstableFluidRegion (α K : ℝ) :
    ¬ (IsInStableFluidRegion α K ∧ IsInUnstableFluidRegion α K) := by
  rintro ⟨⟨_, hlt⟩, ⟨_, hge⟩⟩
  exact not_lt_of_ge hge hlt

/-- For $\alpha > 0$, $K < 1 - \frac{2}{3\alpha}$ is equivalent to $(1 - K)\alpha > \frac{2}{3}$. -/
theorem lt_criticalSoundSpeedSq_iff {α K : ℝ} (hα : 0 < α) :
    K < criticalSoundSpeedSq α ↔ 2 / 3 < (1 - K) * α := by
  rw [criticalSoundSpeedSq_apply]
  have h3α : 0 < 3 * α := by positivity
  constructor <;> intro h
  · have hmul : 2 < (1 - K) * (3 * α) := (div_lt_iff₀ h3α).mp (by linarith)
    linarith
  · have hdiv : 2 / (3 * α) < 1 - K := (div_lt_iff₀ h3α).mpr (by linarith)
    linarith

/-- Equivalence between $(1 - K)\alpha > \frac{2}{3}$ and $\alpha(1 - 3K) > 2(1 - \alpha)$. -/
theorem two_div_three_lt_one_sub_mul_iff (α K : ℝ) :
    2 / 3 < (1 - K) * α ↔ 2 * (1 - α) < α * (1 - 3 * K) := by
  constructor <;> intro h <;> linarith

/-- For $\alpha > 0$ and $K < 1$, $K < K_{\mathrm{crit}}(\alpha)$ is equivalent to
$\alpha > \alpha_{\mathrm{crit}}(K)$. -/
theorem lt_criticalSoundSpeedSq_iff_criticalExpansionRate_lt {α K : ℝ} (hα : 0 < α) (hK : K < 1) :
    K < criticalSoundSpeedSq α ↔ criticalExpansionRate K < α := by
  rw [lt_criticalSoundSpeedSq_iff hα, criticalExpansionRate_apply]
  have h31K : 0 < 3 * (1 - K) := mul_pos (by norm_num) (sub_pos.mpr hK)
  constructor <;> intro h
  · exact (div_lt_iff₀ h31K).mpr (by linarith)
  · have hmul : 2 < α * (3 * (1 - K)) := (div_lt_iff₀ h31K).mp h
    linarith

/-- Inverse identity $\alpha_{\mathrm{crit}}(K_{\mathrm{crit}}(\alpha)) = \alpha$ for
$\alpha \ne 0$. -/
theorem criticalExpansionRate_criticalSoundSpeedSq {α : ℝ} (hα : α ≠ 0) :
    criticalExpansionRate (criticalSoundSpeedSq α) = α := by
  rw [criticalSoundSpeedSq_apply, criticalExpansionRate_apply]; field_simp; ring

/-- Inverse identity $K_{\mathrm{crit}}(\alpha_{\mathrm{crit}}(K)) = K$ for $K \ne 1$. -/
theorem criticalSoundSpeedSq_criticalExpansionRate {K : ℝ} (hK : K ≠ 1) :
    criticalSoundSpeedSq (criticalExpansionRate K) = K := by
  rw [criticalExpansionRate_apply, criticalSoundSpeedSq_apply]
  have : 1 - K ≠ 0 := sub_ne_zero.mpr hK.symm
  field_simp; ring

/-- Four-way characterization of the stable fluid region via $K < K_{\mathrm{crit}}(\alpha)$,
$(1 - K)\alpha > 2/3$, $\alpha(1 - 3K) > 2(1 - \alpha)$, and
$\alpha > \alpha_{\mathrm{crit}}(K)$. -/
theorem isInStableFluidRegion_char_equiv (α K : ℝ) :
    (IsInStableFluidRegion α K ↔ IsDeceleratedFluidParam α K ∧ 2 / 3 < (1 - K) * α) ∧
      (IsInStableFluidRegion α K ↔
        IsDeceleratedFluidParam α K ∧ 2 * (1 - α) < α * (1 - 3 * K)) ∧
      (IsInStableFluidRegion α K ↔
        IsDeceleratedFluidParam α K ∧ criticalExpansionRate K < α) := by
  simp only [isInStableFluidRegion_iff]
  refine ⟨and_congr_right fun h ↦ lt_criticalSoundSpeedSq_iff h.1,
    and_congr_right fun h ↦
      (lt_criticalSoundSpeedSq_iff h.1).trans (two_div_three_lt_one_sub_mul_iff α K),
    and_congr_right fun h ↦
      lt_criticalSoundSpeedSq_iff_criticalExpansionRate_lt h.1 (by linarith [h.2.2.2])⟩

/-- For $0 < \alpha \le 2/3$, $K_{\mathrm{crit}}(\alpha) \le 0$, so every admissible pair lies in
`IsInUnstableFluidRegion`. -/
theorem isInUnstableFluidRegion_of_alpha_le_two_thirds {α K : ℝ} (h : IsDeceleratedFluidParam α K)
    (hα : α ≤ 2 / 3) : IsInUnstableFluidRegion α K := by
  refine ⟨h, ?_⟩
  rw [criticalSoundSpeedSq_apply]
  have h1 : 1 ≤ 2 / (3 * α) := (one_le_div (by linarith [h.1])).mpr (by linarith)
  linarith [h.2.2.1]

/-- For $0 < \alpha < 2/3$, every admissible pair $(\alpha, K)$ lies in
`IsInUnstableFluidRegion`. -/
theorem isInUnstableFluidRegion_of_alpha_lt_two_thirds {α K : ℝ} (h : IsDeceleratedFluidParam α K)
    (hα : α < 2 / 3) : IsInUnstableFluidRegion α K :=
  isInUnstableFluidRegion_of_alpha_le_two_thirds h hα.le

/-- No pair $(\alpha, K)$ with $\alpha \le 2/3$ belongs to the stable fluid region. -/
theorem not_isInStableFluidRegion_of_alpha_le_two_thirds {α K : ℝ} (hα : α ≤ 2 / 3) :
    ¬ IsInStableFluidRegion α K := fun hS ↦
  not_isInStableFluidRegion_and_isInUnstableFluidRegion α K
    ⟨hS, isInUnstableFluidRegion_of_alpha_le_two_thirds hS.1 hα⟩

/-- Radiation ($K = 1/3$) lies in the unstable region for every decelerated rate
$0 < \alpha < 1$. -/
theorem isInUnstableFluidRegion_radiation {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsInUnstableFluidRegion α (1 / 3) := by
  refine ⟨⟨hα₀, hα₁, by norm_num, le_rfl⟩, ?_⟩
  rw [criticalSoundSpeedSq_apply]
  have hgt : 2 / 3 < 2 / (3 * α) :=
    (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
  linarith

/-- The critical curve $K_{\mathrm{crit}}(\alpha) = 1 - \frac{2}{3\alpha}$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_criticalSoundSpeedSq_Ioi :
    StrictMonoOn criticalSoundSpeedSq (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  simp only [Set.mem_Ioi] at hα₁ hα₂
  rw [criticalSoundSpeedSq_apply, criticalSoundSpeedSq_apply]
  have hdiv : 2 / (3 * α₂) < 2 / (3 * α₁) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  linarith

/-- Endpoint values $K_{\mathrm{crit}}(2/3) = 0$ and $K_{\mathrm{crit}}(1) = 1/3$. -/
theorem criticalSoundSpeedSq_endpoints :
    criticalSoundSpeedSq (2 / 3) = 0 ∧ criticalSoundSpeedSq 1 = 1 / 3 := by
  simp only [criticalSoundSpeedSq_apply]; constructor <;> norm_num

/-- For $\alpha \in (2/3, 1)$, $K_{\mathrm{crit}}(\alpha)$ lies strictly between $0$ and $1/3$. -/
theorem criticalSoundSpeedSq_mem_Ioo_of_two_thirds_lt {α : ℝ} (hα₀ : 2 / 3 < α) (hα₁ : α < 1) :
    criticalSoundSpeedSq α ∈ Set.Ioo 0 (1 / 3) := by
  have hend := criticalSoundSpeedSq_endpoints
  have hmem : α ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  refine ⟨?_, ?_⟩
  · rw [← hend.1]
    exact strictMonoOn_criticalSoundSpeedSq_Ioi (Set.mem_Ioi.mpr (by norm_num)) hmem hα₀
  · rw [← hend.2]
    exact strictMonoOn_criticalSoundSpeedSq_Ioi hmem (Set.mem_Ioi.mpr (by norm_num)) hα₁

/-- Phase transition across $K_{\mathrm{crit}}(\alpha) \in (0, 1/3)$ for $\alpha \in (2/3, 1)$. -/
theorem phase_transition_at_criticalSoundSpeedSq {α : ℝ} (hα₀ : 2 / 3 < α) (hα₁ : α < 1) :
    criticalSoundSpeedSq α ∈ Set.Ioo 0 (1 / 3) ∧
      (∀ K : ℝ, 0 ≤ K → K ≤ 1 / 3 →
        (IsInStableFluidRegion α K ↔ K < criticalSoundSpeedSq α) ∧
          (IsInUnstableFluidRegion α K ↔ criticalSoundSpeedSq α ≤ K)) := by
  refine ⟨criticalSoundSpeedSq_mem_Ioo_of_two_thirds_lt hα₀ hα₁, fun K hK₀ hK₁ ↦ ?_⟩
  have hparam : IsDeceleratedFluidParam α K := ⟨by linarith, hα₁, hK₀, hK₁⟩
  rw [isInStableFluidRegion_iff, isInUnstableFluidRegion_iff]
  exact ⟨and_iff_right hparam, and_iff_right hparam⟩

/-- Every decelerated epoch $\alpha \in (0, 1)$ admits subradiative fluids $0 < K < 1/3$ in
`IsInUnstableFluidRegion`. -/
theorem exists_unstable_fluid_for_every_decelerated_epoch {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ K : ℝ, 0 < K ∧ K < 1 / 3 ∧ IsInUnstableFluidRegion α K := by
  have hcrit_lt : criticalSoundSpeedSq α < 1 / 3 := by
    rw [← criticalSoundSpeedSq_endpoints.2]
    exact strictMonoOn_criticalSoundSpeedSq_Ioi (Set.mem_Ioi.mpr hα₀)
      (Set.mem_Ioi.mpr (by norm_num)) hα₁
  let m := max 0 (criticalSoundSpeedSq α)
  have hm_lt : m < 1 / 3 := max_lt (by norm_num) hcrit_lt
  have hm_nonneg : 0 ≤ m := le_max_left 0 _
  have hm_crit : criticalSoundSpeedSq α ≤ m := le_max_right 0 _
  exact ⟨(m + 1 / 3) / 2, by linarith, by linarith,
    ⟨hα₀, hα₁, by linarith, by linarith⟩, by linarith⟩

/-- In the intermediate regime $1/2 < \alpha \le 2/3$, the dust exponent satisfies $2\alpha > 1$
with zero sound speed while $(\alpha, 0)$ lies outside `IsInStableFluidRegion` and fluids with
arbitrarily small positive sound speed lie strictly above $K_{\mathrm{crit}}(\alpha)$. -/
theorem dust_vs_positive_soundSpeed_intermediate_epoch {α : ℝ} (hα₀ : 1 / 2 < α)
    (hα₁ : α ≤ 2 / 3) :
    (1 < 2 * α ∧ barotropicSoundSpeed 0 = 0 ∧ ¬ IsInStableFluidRegion α 0) ∧
      (∀ K : ℝ, 0 < K → K ≤ 1 / 3 →
        criticalSoundSpeedSq α < K ∧ IsInUnstableFluidRegion α K) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : ℝ, 0 < K ∧ K ≤ 1 / 3 ∧ barotropicSoundSpeed K < ε ∧ IsInUnstableFluidRegion α K) := by
  have hcrit_nonpos : criticalSoundSpeedSq α ≤ 0 := by
    rw [criticalSoundSpeedSq_apply]
    have h1 : 1 ≤ 2 / (3 * α) := (one_le_div (by linarith)).mpr (by linarith)
    linarith
  refine ⟨⟨by linarith, barotropicSoundSpeed_dust,
      not_isInStableFluidRegion_of_alpha_le_two_thirds hα₁⟩,
    fun K hK₀ hK₁ ↦ ⟨lt_of_le_of_lt hcrit_nonpos hK₀,
      ⟨by linarith, by linarith, hK₀.le, hK₁⟩, by linarith⟩, ?_⟩
  intro ε hε
  let K := min (1 / 3) ((ε / 2) ^ 2)
  have hK_pos : 0 < K := lt_min (by norm_num) (by positivity)
  have hK_le_third : K ≤ 1 / 3 := min_le_left _ _
  have hcs_lt : barotropicSoundSpeed K < ε := by
    rw [barotropicSoundSpeed_apply]
    have hle : Real.sqrt K ≤ ε / 2 :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  exact ⟨K, hK_pos, hK_le_third, hcs_lt,
    ⟨by linarith, by linarith, hK_pos.le, hK_le_third⟩, by linarith⟩

/-- Width identity $K_{\mathrm{B}}(\alpha) - K_{\mathrm{crit}}(\alpha) = \frac{1 - \alpha}{3\alpha}$
for $\alpha \ne 0$. -/
theorem burgersThresholdSq_sub_criticalSoundSpeedSq {α : ℝ} (hα : α ≠ 0) :
    burgersThresholdSq α - criticalSoundSpeedSq α = (1 - α) / (3 * α) := by
  rw [burgersThresholdSq_apply, criticalSoundSpeedSq_apply]; field_simp; ring

/-- Throughout $0 < \alpha < 1$, $1 - \frac{2}{3\alpha} < \frac{2}{3} - \frac{1}{3\alpha}$. -/
theorem criticalSoundSpeedSq_lt_burgersThresholdSq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    criticalSoundSpeedSq α < burgersThresholdSq α := by
  have hsub := burgersThresholdSq_sub_criticalSoundSpeedSq hα₀.ne'
  have hpos : 0 < (1 - α) / (3 * α) := div_pos (sub_pos.mpr hα₁) (by positivity)
  linarith

/-- Every point in the coupling-induced shock region belongs to the unstable fluid region. -/
theorem isInUnstableFluidRegion_of_isInCouplingInstabilityRegion {α K : ℝ}
    (h : IsInCouplingInstabilityRegion α K) : IsInUnstableFluidRegion α K :=
  ⟨h.1, h.2.1.le⟩

/-- For $3/5 \le \alpha < 1$, the midpoint between $K_{\mathrm{crit}}(\alpha)$ and
$K_{\mathrm{B}}(\alpha)$ lies inside `IsInCouplingInstabilityRegion`. -/
theorem midpoint_mem_couplingInstabilityRegion {α : ℝ} (hα₀ : 3 / 5 ≤ α) (hα₁ : α < 1) :
    IsInCouplingInstabilityRegion α ((criticalSoundSpeedSq α + burgersThresholdSq α) / 2) := by
  have hpos : 0 < α := by linarith
  have hlt := criticalSoundSpeedSq_lt_burgersThresholdSq hpos hα₁
  have hmid_nonneg : 0 ≤ (criticalSoundSpeedSq α + burgersThresholdSq α) / 2 := by
    rw [criticalSoundSpeedSq_apply, burgersThresholdSq_apply]
    have hsum : 2 / (3 * α) + 1 / (3 * α) = 3 / (3 * α) := by ring
    have hle : 3 / (3 * α) ≤ 5 / 3 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have hburg_lt : burgersThresholdSq α < 1 / 3 := by
    rw [burgersThresholdSq_apply]
    have hgt : 1 / 3 < 1 / (3 * α) :=
      (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
    linarith
  exact ⟨⟨hpos, hα₁, hmid_nonneg, by linarith⟩, by linarith, by linarith⟩

/-! ### Lorentz Velocity Normalization and Expansion-Normalized Variables -/

/-- Future-directed unit timelike normalization $u^0 > 0$ and
$-(u^0)^2 + t^{2\alpha}(u^1)^2 = -1$ of $u^\mu = (u^0, u^1, 0, 0)$ on
$-dt^2 + t^{2\alpha}\delta_{ij}dx^idx^j$. -/
def IsLorentzNormalizedVel (α t u0 u1 : ℝ) : Prop :=
  0 < u0 ∧ -(u0 ^ 2) + t ^ (2 * α) * u1 ^ 2 = -1

theorem isLorentzNormalizedVel_def :
    IsLorentzNormalizedVel = fun α t u0 u1 ↦ 0 < u0 ∧ -(u0 ^ 2) + t ^ (2 * α) * u1 ^ 2 = -1 := by
  rfl

@[simp, grind =]
theorem isLorentzNormalizedVel_iff (α t u0 u1 : ℝ) :
    IsLorentzNormalizedVel α t u0 u1 ↔ 0 < u0 ∧ -(u0 ^ 2) + t ^ (2 * α) * u1 ^ 2 = -1 := by rfl

/-- Expansion-normalized spatial fluid velocity $v := t^\alpha \frac{u^1}{u^0}$. -/
def expansionNormVel (α t u0 u1 : ℝ) : ℝ := t ^ α * (u1 / u0)

theorem expansionNormVel_def : expansionNormVel = fun α t u0 u1 ↦ t ^ α * (u1 / u0) := by rfl

@[simp, grind =]
theorem expansionNormVel_apply (α t u0 u1 : ℝ) :
    expansionNormVel α t u0 u1 = t ^ α * (u1 / u0) := by rfl

/-- Expansion-normalized logarithmic energy density $L := \log(t^{3\alpha(1 + K)}\rho)$. -/
def expansionNormLogRho (α K t ρ : ℝ) : ℝ := Real.log (t ^ (3 * α * (1 + K)) * ρ)

theorem expansionNormLogRho_def :
    expansionNormLogRho = fun α K t ρ ↦ Real.log (t ^ (3 * α * (1 + K)) * ρ) := by rfl

@[simp, grind =]
theorem expansionNormLogRho_apply (α K t ρ : ℝ) :
    expansionNormLogRho α K t ρ = Real.log (t ^ (3 * α * (1 + K)) * ρ) := by rfl

private lemma sq_rpow_eq_rpow_two_mul (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (t ^ α) ^ 2 = t ^ (2 * α) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; ring_nf

/-- Lorentz factor identity $1 - v^2 = \frac{1}{(u^0)^2}$ for a unit timelike velocity at
$t > 0$. -/
theorem one_sub_sq_expansionNormVel {α t u0 u1 : ℝ} (ht : 0 < t)
    (h : IsLorentzNormalizedVel α t u0 u1) :
    1 - expansionNormVel α t u0 u1 ^ 2 = 1 / u0 ^ 2 := by
  rcases h with ⟨hu0, hnorm⟩
  rw [expansionNormVel_apply, mul_pow, sq_rpow_eq_rpow_two_mul α ht.le, div_pow]
  have htu1 : t ^ (2 * α) * u1 ^ 2 = u0 ^ 2 - 1 := by linarith
  have hu0_sq_ne : u0 ^ 2 ≠ 0 := pow_ne_zero 2 hu0.ne'
  rw [← mul_div_assoc, htu1]; field_simp; ring

/-- Subluminality $v^2 < 1$ of the expansion-normalized fluid velocity. -/
theorem sq_expansionNormVel_lt_one {α t u0 u1 : ℝ} (ht : 0 < t)
    (h : IsLorentzNormalizedVel α t u0 u1) : expansionNormVel α t u0 u1 ^ 2 < 1 := by
  have hsub := one_sub_sq_expansionNormVel ht h
  have hpos : 0 < 1 / u0 ^ 2 := by have hu0 := h.1; positivity
  linarith

/-- Strict subluminality $|v| < 1$ of the expansion-normalized fluid velocity. -/
theorem abs_expansionNormVel_lt_one {α t u0 u1 : ℝ} (ht : 0 < t)
    (h : IsLorentzNormalizedVel α t u0 u1) : |expansionNormVel α t u0 u1| < 1 := by
  have hsq := sq_expansionNormVel_lt_one ht h
  rw [abs_lt]; constructor <;> nlinarith

/-- Positivity $1 - Kv^2 > 0$ of the acoustic denominator whenever $K \le 1$ and $t > 0$. -/
theorem one_sub_mul_sq_expansionNormVel_pos {α K t u0 u1 : ℝ} (ht : 0 < t) (hK : K ≤ 1)
    (h : IsLorentzNormalizedVel α t u0 u1) : 0 < 1 - K * expansionNormVel α t u0 u1 ^ 2 := by
  have hv_lt := sq_expansionNormVel_lt_one ht h
  have hmul : K * expansionNormVel α t u0 u1 ^ 2 ≤ 1 * expansionNormVel α t u0 u1 ^ 2 :=
    mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  linarith

/-- Reconstruction $u^0 = (1 - v^2)^{-1/2}$ from the expansion-normalized velocity $v$. -/
theorem u0_eq_inv_sqrt_one_sub_sq_expansionNormVel {α t u0 u1 : ℝ} (ht : 0 < t)
    (h : IsLorentzNormalizedVel α t u0 u1) :
    u0 = (Real.sqrt (1 - expansionNormVel α t u0 u1 ^ 2))⁻¹ := by
  rw [one_sub_sq_expansionNormVel ht h, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq h.1.le, one_div, inv_inv]

/-- Reconstruction $u^1 = t^{-\alpha} v (1 - v^2)^{-1/2}$ from the normalized velocity $v$. -/
theorem u1_eq_of_expansionNormVel {α t u0 u1 : ℝ} (ht : 0 < t)
    (h : IsLorentzNormalizedVel α t u0 u1) :
    u1 = t ^ (-α) * expansionNormVel α t u0 u1 *
      (Real.sqrt (1 - expansionNormVel α t u0 u1 ^ 2))⁻¹ := by
  rw [← u0_eq_inv_sqrt_one_sub_sq_expansionNormVel ht h, expansionNormVel_apply]
  have h_rpow : t ^ (-α) * t ^ α = 1 := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  calc
    u1 = (t ^ (-α) * t ^ α) * (u1 / u0 * u0) := by
      rw [h_rpow, one_mul, div_mul_cancel₀ u1 h.1.ne']
    _ = t ^ (-α) * (t ^ α * (u1 / u0)) * u0 := by ring

/-- Reconstruction $\rho = t^{-3\alpha(1 + K)} e^L$ from $L$ for $t > 0$ and $\rho > 0$. -/
theorem rho_eq_of_expansionNormLogRho {α K t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ρ = t ^ (-(3 * α * (1 + K))) * Real.exp (expansionNormLogRho α K t ρ) := by
  rw [expansionNormLogRho_apply, Real.exp_log (mul_pos (Real.rpow_pos_of_pos ht _) hρ),
    ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Forward Lorentz reconstruction: for $|v| < 1$ and $t > 0$, $(u^0, u^1) =
((1 - v^2)^{-1/2}, t^{-\alpha} v (1 - v^2)^{-1/2})$ is Lorentz-normalized with
`expansionNormVel` equal to $v$. -/
theorem isLorentzNormalizedVel_of_abs_lt_one (α : ℝ) {t v : ℝ} (ht : 0 < t) (hv : |v| < 1) :
    IsLorentzNormalizedVel α t ((1 - v ^ 2) ^ (-(1 / 2 : ℝ)))
        (t ^ (-α) * v * (1 - v ^ 2) ^ (-(1 / 2 : ℝ))) ∧
      expansionNormVel α t ((1 - v ^ 2) ^ (-(1 / 2 : ℝ)))
        (t ^ (-α) * v * (1 - v ^ 2) ^ (-(1 / 2 : ℝ))) = v := by
  rw [abs_lt] at hv
  have h1mv_pos : 0 < 1 - v ^ 2 := sub_pos.mpr (by nlinarith [hv.1, hv.2])
  set u0 : ℝ := (1 - v ^ 2) ^ (-(1 / 2 : ℝ))
  have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos h1mv_pos _
  have hu0_sq : u0 ^ 2 = (1 - v ^ 2)⁻¹ := by
    dsimp [u0]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1mv_pos.le]; norm_num [Real.rpow_neg_one]
  have ht_cancel : t ^ (2 * α) * (t ^ (-α)) ^ 2 = 1 := by
    rw [sq_rpow_eq_rpow_two_mul (-α) ht.le, ← Real.rpow_add ht]; ring_nf; exact Real.rpow_zero t
  refine ⟨⟨hu0_pos, ?_⟩, ?_⟩
  · have hu1_sq : t ^ (2 * α) * (t ^ (-α) * v * u0) ^ 2 = v ^ 2 * (1 - v ^ 2)⁻¹ := by
      calc
        t ^ (2 * α) * (t ^ (-α) * v * u0) ^ 2
            = (t ^ (2 * α) * (t ^ (-α)) ^ 2) * v ^ 2 * u0 ^ 2 := by ring
        _ = v ^ 2 * (1 - v ^ 2)⁻¹ := by rw [ht_cancel, one_mul, hu0_sq]
    rw [hu0_sq, hu1_sq]; have := h1mv_pos.ne'; field_simp; ring
  · rw [expansionNormVel_apply, mul_div_cancel_right₀ _ hu0_pos.ne', ← mul_assoc,
      ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]

/-- The quiet fluid velocity $u^\mu = (\partial_t)^\mu = (1, 0, 0, 0)$ satisfies
`IsLorentzNormalizedVel`. -/
theorem isLorentzNormalizedVel_quiet (α t : ℝ) : IsLorentzNormalizedVel α t 1 0 := by simp

/-- The normalized velocity $v$ vanishes identically on a quiet fluid $(u^0, u^1) = (1, 0)$. -/
theorem expansionNormVel_quiet (α t : ℝ) : expansionNormVel α t 1 0 = 0 := by simp

/-- On the unit quiet FLRW background density $\rho(t) = t^{-3\alpha(1 + K)}$ for $t > 0$,
$L = 0$. -/
theorem expansionNormLogRho_quiet (α K : ℝ) {t : ℝ} (ht : 0 < t) :
    expansionNormLogRho α K t (t ^ (-(3 * α * (1 + K)))) = 0 := by
  rw [expansionNormLogRho_apply, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, Real.log_one]

/-- Quiet-fluid background density $\rho_{\mathrm{quiet}}(t) = \rho_0 t^{-3\alpha(1 + K)}$ solving
the homogeneous FLRW continuity ODE $\dot\rho + 3\frac{\dot a}{a}(\rho + p) = 0$ for $t > 0$, on
which $L = \log \rho_0$ is constant. -/
theorem quiet_fluid_continuity_and_logRho (α K ρ₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ρ₀ * s ^ (-(3 * α * (1 + K))))
        (-(3 * deriv (powerLawScaleFactor α) t / powerLawScaleFactor α t) *
          (ρ₀ * t ^ (-(3 * α * (1 + K))) +
            barotropicPressure K (ρ₀ * t ^ (-(3 * α * (1 + K)))))) t ∧
      expansionNormLogRho α K t (ρ₀ * t ^ (-(3 * α * (1 + K)))) = Real.log ρ₀ := by
  refine ⟨?_, ?_⟩
  · have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (-(3 * α * (1 + K))))
        (-(3 * α * (1 + K)) * t ^ (-(3 * α * (1 + K)) - 1)) t :=
      Real.hasDerivAt_rpow_const (p := -(3 * α * (1 + K))) (Or.inl ht.ne')
    refine (hrpow.const_mul ρ₀).congr_deriv ?_
    rw [deriv_powerLawScaleFactor α ht, powerLawScaleFactor_apply, barotropicPressure_apply]
    have h_hubble : 3 * (α * t ^ (α - 1)) / t ^ α = 3 * α * t ^ (-1 : ℝ) := by
      have hsub : t ^ (α - 1) / t ^ α = t ^ (-1 : ℝ) := by rw [← Real.rpow_sub ht]; ring_nf
      rw [show 3 * (α * t ^ (α - 1)) / t ^ α = 3 * α * (t ^ (α - 1) / t ^ α) by ring, hsub]
    have hexp : t ^ (-1 : ℝ) * t ^ (-(3 * α * (1 + K))) = t ^ (-(3 * α * (1 + K)) - 1) := by
      rw [← Real.rpow_add ht]; ring_nf
    rw [h_hubble, ← hexp]; ring
  · rw [expansionNormLogRho_apply, show t ^ (3 * α * (1 + K)) * (ρ₀ * t ^ (-(3 * α * (1 + K)))) =
      ρ₀ * (t ^ (3 * α * (1 + K)) * t ^ (-(3 * α * (1 + K)))) by ring,
      ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]

end Papers.arxiv_2405_03431

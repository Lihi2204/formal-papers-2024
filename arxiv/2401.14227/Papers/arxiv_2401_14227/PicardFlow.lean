module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrina Agaoglou, Michal Feckan, Michal
   Pospisil, Vassilis M. Rothos, Alexander F. Vakakis, "Periodically Forced Nonlinear
   Oscillatory Acoustic Vacuum", arXiv:2401.14227 (v1), https://arxiv.org/abs/2401.14227v1, DOI:
   https://doi.org/10.3390/axioms7040069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14227/README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2401_14227.Defs
public import Papers.arxiv_2401_14227.UnperturbedFlow
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Comoving Action-Angle Picard Flow and Bifurcation Map

Constructs the smooth parametric solution family `γ` and three-component bifurcation map `Φ` for
the comoving action-angle ODE of `arXiv:2401.14227v1` on `s ∈ [0, 1]` (corresponding to
`τ = s * forcingPeriod P`) under standard Lean axioms.

At the unperturbed resonant orbit (`ε = 0`), the Picard residual has a nilpotent-perturbation
linearization `I - N` with `N² = 0`, whose explicit continuous linear inverse is `I + N`. Applying
the smooth Banach-space implicit function theorem yields a `C²` parametric family of comoving
action-angle paths and the reduced bifurcation map `Φ`, together with:
* exact evaluation of `γ` and `Φ` at `ε = 0` in terms of `aaDrift`, `melnikovBar1`, and
  `melnikovBar2`,
* periodic-orbit reconstruction for `twoModeVectorField` whenever `Φ p = 0`, and
* uniform proximity bounds on `ℝ` against the unperturbed resonant orbit `unpertOrbit`.

## Main declarations

* `aaStateDomain`, `aaPertI`, `aaPertPhi`, `aaPertRho`, `aaDrift`, `comovingField`:
  open action-angle state domain and comoving ODE vector field.
* `picardRes`, `contDiffOn_picardRes`, `picardRes_base`, `isInvertible_fderiv_picardRes_path`:
  Picard integral residual, `C^∞` regularity on continuous paths, and invertible path derivative.
* `picard_sol_zero_eps`, `bifurcationMap_zero_eps`:
  exact unperturbed solution and Melnikov evaluation at `ε = 0`.
* `exists_periodic_twoMode_of_picard_and_bifurcation_zero`:
  reconstruction of a global `2π / P`-periodic solution of `twoModeVectorField` from a zero of `Φ`.
* `exists_paramFlow_and_bifurcationMap`:
  unified smooth parametric flow `γ` and bifurcation map `Φ` around any resonant base point.
* `exists_norm_periodic_sub_unpertOrbit_lt`, `exists_norm_unpertOrbit_sub_lt`:
  uniform proximity bounds over all `τ : ℝ`.

## Source correspondence

* `P7.tex` (`arXiv:2401.14227v1`), Section 4 (Melnikov reduction
  and persistence of periodic orbits for `eq.29`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14227

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

/-! ### Comoving Action-Angle State Domain and Vector Field -/

/-- Open action-angle state domain `{(I, ψ, ρ) | I ∈ (0, 1) ∧ 0 < ρ}`. -/
def aaStateDomain : Set (ℝ × ℝ × ℝ) :=
  {y | y.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < y.2.2}

theorem aaStateDomain_def :
    aaStateDomain = {y : ℝ × ℝ × ℝ | y.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < y.2.2} := by rfl

@[simp]
theorem mem_aaStateDomain {y : ℝ × ℝ × ℝ} :
    y ∈ aaStateDomain ↔ y.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < y.2.2 := by rfl

/-- The action-angle state domain `aaStateDomain` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_aaStateDomain : IsOpen aaStateDomain :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioi.preimage (continuous_snd.comp continuous_snd))

/-- Perturbation term in the rescaled action `I`-equation on `s ∈ [0, 1]`. -/
def aaPertI (k : ℕ) (P μ₁ μ₂ β₁ s : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  let τ := s * forcingPeriod P
  let φ := 2 * Real.pi * s + y.2.1
  let θ := aaTheta y.1 φ
  let Δ := aaDelta y.1 φ
  forcingPeriod P * y.2.2⁻¹ *
    (dFirstIntegral_dTheta θ Δ * g1 k P μ₁ μ₂ β₁ θ Δ τ +
      dFirstIntegral_dDelta θ Δ * g2 k P μ₁ μ₂ β₁ θ Δ τ)

theorem aaPertI_def (k : ℕ) (P μ₁ μ₂ β₁ s : ℝ) (y : ℝ × ℝ × ℝ) :
    aaPertI k P μ₁ μ₂ β₁ s y =
      forcingPeriod P * y.2.2⁻¹ *
        (dFirstIntegral_dTheta (aaTheta y.1 (2 * Real.pi * s + y.2.1))
            (aaDelta y.1 (2 * Real.pi * s + y.2.1)) *
          g1 k P μ₁ μ₂ β₁ (aaTheta y.1 (2 * Real.pi * s + y.2.1))
            (aaDelta y.1 (2 * Real.pi * s + y.2.1)) (s * forcingPeriod P) +
        dFirstIntegral_dDelta (aaTheta y.1 (2 * Real.pi * s + y.2.1))
            (aaDelta y.1 (2 * Real.pi * s + y.2.1)) *
          g2 k P μ₁ μ₂ β₁ (aaTheta y.1 (2 * Real.pi * s + y.2.1))
            (aaDelta y.1 (2 * Real.pi * s + y.2.1)) (s * forcingPeriod P)) := by rfl

/-- Perturbation term in the rescaled comoving angle `ψ`-equation on `s ∈ [0, 1]`. -/
def aaPertPhi (k : ℕ) (P μ₁ μ₂ β₁ s : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  let τ := s * forcingPeriod P
  let φ := 2 * Real.pi * s + y.2.1
  let θ := aaTheta y.1 φ
  let Δ := aaDelta y.1 φ
  forcingPeriod P * y.2.2⁻¹ *
    (dPhi_dTheta y.1 φ * g1 k P μ₁ μ₂ β₁ θ Δ τ +
      dPhi_dDelta y.1 φ * g2 k P μ₁ μ₂ β₁ θ Δ τ)

theorem aaPertPhi_def (k : ℕ) (P μ₁ μ₂ β₁ s : ℝ) (y : ℝ × ℝ × ℝ) :
    aaPertPhi k P μ₁ μ₂ β₁ s y =
      forcingPeriod P * y.2.2⁻¹ *
        (dPhi_dTheta y.1 (2 * Real.pi * s + y.2.1) *
          g1 k P μ₁ μ₂ β₁ (aaTheta y.1 (2 * Real.pi * s + y.2.1))
            (aaDelta y.1 (2 * Real.pi * s + y.2.1)) (s * forcingPeriod P) +
        dPhi_dDelta y.1 (2 * Real.pi * s + y.2.1) *
          g2 k P μ₁ μ₂ β₁ (aaTheta y.1 (2 * Real.pi * s + y.2.1))
            (aaDelta y.1 (2 * Real.pi * s + y.2.1)) (s * forcingPeriod P)) := by rfl

/-- Perturbation term in the rescaled amplitude `ρ`-equation on `s ∈ [0, 1]`. -/
def aaPertRho (k : ℕ) (P μ₁ μ₂ β₁ s : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  let τ := s * forcingPeriod P
  let φ := 2 * Real.pi * s + y.2.1
  let θ := aaTheta y.1 φ
  let Δ := aaDelta y.1 φ
  forcingPeriod P * g3 k P μ₁ μ₂ β₁ θ Δ τ

theorem aaPertRho_def (k : ℕ) (P μ₁ μ₂ β₁ s : ℝ) (y : ℝ × ℝ × ℝ) :
    aaPertRho k P μ₁ μ₂ β₁ s y =
      forcingPeriod P *
        g3 k P μ₁ μ₂ β₁ (aaTheta y.1 (2 * Real.pi * s + y.2.1))
          (aaDelta y.1 (2 * Real.pi * s + y.2.1)) (s * forcingPeriod P) := by rfl

/-- Unperturbed comoving angle drift `T * (I ρ² / (4 k³ P³) - P)` on `s ∈ [0, 1]`. -/
def aaDrift (k : ℕ) (P : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  forcingPeriod P * (y.1 * y.2.2 ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) - P)

theorem aaDrift_def (k : ℕ) (P : ℝ) (y : ℝ × ℝ × ℝ) :
    aaDrift k P y =
      forcingPeriod P * (y.1 * y.2.2 ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) - P) := by rfl

/-- The comoving angle drift vanishes along the resonant manifold `I = resonantK k P ρ`. -/
theorem aaDrift_resonantK {k : ℕ} {P ρ : ℝ} (hk : 0 < k) (hP : 0 < P) (hρ : ρ ≠ 0) (ψ : ℝ) :
    aaDrift k P (resonantK k P ρ, ψ, ρ) = 0 := by
  rw [aaDrift_def, resonantK_def]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hterm : 4 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 2 * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) = P := by
    field_simp [hk0, hP.ne', hρ]
  rw [hterm, sub_self, mul_zero]

/-- Right-hand side of the comoving action-angle ODE for `p = ((ε, μ₁, μ₂), (I₀, β₁, ρ₀))` and
state `y = (I, ψ, ρ)`. -/
def comovingField (k : ℕ) (P s : ℝ) (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))
    (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1.1 * aaPertI k P p.1.2.1 p.1.2.2 p.2.2.1 s y,
   aaDrift k P y + p.1.1 * aaPertPhi k P p.1.2.1 p.1.2.2 p.2.2.1 s y,
   p.1.1 * aaPertRho k P p.1.2.1 p.1.2.2 p.2.2.1 s y)

theorem comovingField_def (k : ℕ) (P s : ℝ) (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))
    (y : ℝ × ℝ × ℝ) :
    comovingField k P s p y =
      (p.1.1 * aaPertI k P p.1.2.1 p.1.2.2 p.2.2.1 s y,
       aaDrift k P y + p.1.1 * aaPertPhi k P p.1.2.1 p.1.2.2 p.2.2.1 s y,
       p.1.1 * aaPertRho k P p.1.2.1 p.1.2.2 p.2.2.1 s y) := by rfl

/-- At `ε = 0`, the comoving vector field reduces to the autonomous pure-drift field
`(0, aaDrift k P y, 0)`. -/
theorem comovingField_zero_eps (k : ℕ) (P s : ℝ) {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hε : p.1.1 = 0) (y : ℝ × ℝ × ℝ) :
    comovingField k P s p y = (0, aaDrift k P y, 0) := by
  simp [comovingField_def, hε]

/-! ### Smoothness of the Comoving Action-Angle Vector Field -/

private abbrev Param := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)
private abbrev State := ℝ × ℝ × ℝ
private abbrev FullInput := ℝ × Param × State

private def fullDomain : Set FullInput := {z | z.2.2 ∈ aaStateDomain}

private lemma isOpen_fullDomain : IsOpen fullDomain :=
  isOpen_aaStateDomain.preimage (continuous_snd.comp continuous_snd)

private lemma cd_s (z : FullInput) : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.1) z :=
  contDiffAt_fst

private lemma cd_ε (z : FullInput) : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.2.1.1.1) z :=
  contDiffAt_fst.comp z (contDiffAt_fst.comp z (contDiffAt_fst.comp z contDiffAt_snd))

private lemma cd_μ₁ (z : FullInput) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.2.1.1.2.1) z :=
  contDiffAt_fst.comp z (contDiffAt_snd.comp z (contDiffAt_fst.comp z
    (contDiffAt_fst.comp z contDiffAt_snd)))

private lemma cd_μ₂ (z : FullInput) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.2.1.1.2.2) z :=
  contDiffAt_snd.comp z (contDiffAt_snd.comp z (contDiffAt_fst.comp z
    (contDiffAt_fst.comp z contDiffAt_snd)))

private lemma cd_β₁ (z : FullInput) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.2.1.2.2.1) z :=
  contDiffAt_fst.comp z (contDiffAt_snd.comp z (contDiffAt_snd.comp z
    (contDiffAt_fst.comp z contDiffAt_snd)))

private lemma cd_I (z : FullInput) : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.2.2.1) z :=
  contDiffAt_fst.comp z (contDiffAt_snd.comp z contDiffAt_snd)

private lemma cd_ψ (z : FullInput) : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.2.2.2.1) z :=
  contDiffAt_fst.comp z (contDiffAt_snd.comp z (contDiffAt_snd.comp z contDiffAt_snd))

private lemma cd_ρ (z : FullInput) : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.2.2.2.2) z :=
  contDiffAt_snd.comp z (contDiffAt_snd.comp z (contDiffAt_snd.comp z contDiffAt_snd))

private lemma cd_φ (z : FullInput) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ 2 * Real.pi * w.1 + w.2.2.2.1) z :=
  (contDiffAt_const.mul (cd_s z)).add (cd_ψ z)

private lemma cd_τ (P : ℝ) (z : FullInput) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.1 * forcingPeriod P) z :=
  (cd_s z).mul contDiffAt_const

private lemma contDiffAt_aaTheta_full {z : FullInput} (hz : z.2.2 ∈ aaStateDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ aaTheta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))
      z :=
  (contDiffOn_aaTheta.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz.1, mem_univ _⟩)).comp
    z ((cd_I z).prodMk (cd_φ z))

private lemma contDiffAt_aaDelta_full {z : FullInput} (hz : z.2.2 ∈ aaStateDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ aaDelta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))
      z :=
  (contDiffOn_aaDelta.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz.1, mem_univ _⟩)).comp
    z ((cd_I z).prodMk (cd_φ z))

private lemma cd_cosP (P : ℝ) (z : FullInput) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ Real.cos (P * (w.1 * forcingPeriod P))) z :=
  Real.contDiff_cos.contDiffAt.comp z ((contDiffAt_const (c := P)).mul (cd_τ P z))

private lemma cd_arg1 (k : ℕ) (P : ℝ) (z : FullInput) :
    ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦ (k : ℝ) * P * (w.1 * forcingPeriod P) + w.2.1.2.2.1) z :=
  ((contDiffAt_const (c := (k : ℝ) * P)).mul (cd_τ P z)).add (cd_β₁ z)

private lemma cd_arg2 (k : ℕ) (P : ℝ) {z : FullInput} (hz : z.2.2 ∈ aaStateDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦
        (k : ℝ) * P * (w.1 * forcingPeriod P) +
          aaDelta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1) + w.2.1.2.2.1) z :=
  (((contDiffAt_const (c := (k : ℝ) * P)).mul (cd_τ P z)).add
    (contDiffAt_aaDelta_full hz)).add (cd_β₁ z)

private lemma contDiffAt_g1_full (k : ℕ) (P : ℝ) {z : FullInput} (hz : z.2.2 ∈ aaStateDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦
        g1 k P w.2.1.1.2.1 w.2.1.1.2.2 w.2.1.2.2.1
          (aaTheta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))
          (aaDelta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))
          (w.1 * forcingPeriod P)) z := by
  have hθ := contDiffAt_aaTheta_full hz
  have hg11 := (((Real.contDiff_cos.contDiffAt.comp z hθ).neg).mul (cd_cosP P z)).mul
    (Real.contDiff_cos.contDiffAt.comp z (cd_arg1 k P z))
  have hg12 := ((Real.contDiff_sin.contDiffAt.comp z hθ).mul (cd_cosP P z)).mul
    (Real.contDiff_cos.contDiffAt.comp z (cd_arg2 k P hz))
  simp only [g1_def, g11_def, g12_def]
  exact ((cd_μ₁ z).mul hg11).add ((cd_μ₂ z).mul hg12)

private lemma contDiffAt_g2_full (k : ℕ) (P : ℝ) {z : FullInput} (hz : z.2.2 ∈ aaStateDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦
        g2 k P w.2.1.1.2.1 w.2.1.1.2.2 w.2.1.2.2.1
          (aaTheta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))
          (aaDelta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))
          (w.1 * forcingPeriod P)) z := by
  have hθ := contDiffAt_aaTheta_full hz
  have hdiv1 := (cd_cosP P z).div (Real.contDiff_sin.contDiffAt.comp z hθ)
    (sin_aaTheta_pos hz.1 _).ne'
  have hdiv2 := (cd_cosP P z).div (Real.contDiff_cos.contDiffAt.comp z hθ)
    (cos_aaTheta_pos hz.1 _).ne'
  have hg21 := hdiv1.neg.mul (Real.contDiff_sin.contDiffAt.comp z (cd_arg1 k P z))
  have hg22 := hdiv2.mul (Real.contDiff_sin.contDiffAt.comp z (cd_arg2 k P hz))
  simp only [g2_def, g21_def, g22_def]
  exact ((cd_μ₁ z).mul hg21).add ((cd_μ₂ z).mul hg22)

private lemma contDiffAt_g3_full (k : ℕ) (P : ℝ) {z : FullInput} (hz : z.2.2 ∈ aaStateDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦
        g3 k P w.2.1.1.2.1 w.2.1.1.2.2 w.2.1.2.2.1
          (aaTheta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))
          (aaDelta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))
          (w.1 * forcingPeriod P)) z := by
  have hθ := contDiffAt_aaTheta_full hz
  have hg31 := (((Real.contDiff_sin.contDiffAt.comp z hθ).neg).mul (cd_cosP P z)).mul
    (Real.contDiff_cos.contDiffAt.comp z (cd_arg1 k P z))
  have hg32 := (((Real.contDiff_cos.contDiffAt.comp z hθ).neg).mul (cd_cosP P z)).mul
    (Real.contDiff_cos.contDiffAt.comp z (cd_arg2 k P hz))
  simp only [g3_def, g31_def, g32_def]
  exact ((cd_μ₁ z).mul hg31).add ((cd_μ₂ z).mul hg32)

/-- Real-analyticity of `aaPertI` on the open action-angle domain. -/
theorem contDiffOn_aaPertI (k : ℕ) (P : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞ω)
      (fun z : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) ↦
        aaPertI k P z.2.1.1.2.1 z.2.1.1.2.2 z.2.1.2.2.1 z.1 z.2.2)
      {z | z.2.2 ∈ aaStateDomain} := by
  intro z hz
  have hθ := contDiffAt_aaTheta_full hz
  have hΔ := contDiffAt_aaDelta_full hz
  have hρinv : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.2.2.2.2⁻¹) z :=
    (cd_ρ z).inv hz.2.ne'
  have hd1 : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦
        2 * Real.cos (2 * aaTheta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1)) *
          Real.sin (aaDelta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))) z :=
    (contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp z (contDiffAt_const.mul hθ))).mul
      (Real.contDiff_sin.contDiffAt.comp z hΔ)
  have hd2 : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦
        Real.sin (2 * aaTheta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1)) *
          Real.cos (aaDelta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1))) z :=
    (Real.contDiff_sin.contDiffAt.comp z (contDiffAt_const.mul hθ)).mul
      (Real.contDiff_cos.contDiffAt.comp z hΔ)
  have hfull : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦ aaPertI k P w.2.1.1.2.1 w.2.1.1.2.2 w.2.1.2.2.1 w.1 w.2.2) z := by
    simpa only [aaPertI_def, dFirstIntegral_dTheta_def, dFirstIntegral_dDelta_def] using
      (contDiffAt_const.mul hρinv).mul
        ((hd1.mul (contDiffAt_g1_full k P hz)).add (hd2.mul (contDiffAt_g2_full k P hz)))
  exact hfull.contDiffWithinAt

/-- Real-analyticity of `aaPertPhi` on the open action-angle domain. -/
theorem contDiffOn_aaPertPhi (k : ℕ) (P : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞ω)
      (fun z : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) ↦
        aaPertPhi k P z.2.1.1.2.1 z.2.1.1.2.2 z.2.1.2.2.1 z.1 z.2.2)
      {z | z.2.2 ∈ aaStateDomain} := by
  intro z hz
  have h1sq_pos : 0 < 1 - z.2.2.1 ^ 2 := by nlinarith [hz.1.1, hz.1.2]
  have hs_pos : 0 < Real.sqrt (1 - z.2.2.1 ^ 2) := Real.sqrt_pos.mpr h1sq_pos
  have hD2_pos : 0 < z.2.2.1 ^ 2 + (1 - z.2.2.1 ^ 2) *
      Real.sin (2 * Real.pi * z.1 + z.2.2.2.1) ^ 2 := by
    have h1 : 0 < z.2.2.1 ^ 2 := sq_pos_of_pos hz.1.1
    have h2 : 0 ≤ Real.sin (2 * Real.pi * z.1 + z.2.2.2.1) ^ 2 := sq_nonneg _
    nlinarith
  have hD_pos : 0 < Real.sqrt (z.2.2.1 ^ 2 + (1 - z.2.2.1 ^ 2) *
      Real.sin (2 * Real.pi * z.1 + z.2.2.2.1) ^ 2) := Real.sqrt_pos.mpr hD2_pos
  have hρinv : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ w.2.2.2.2⁻¹) z :=
    (cd_ρ z).inv hz.2.ne'
  have hs : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ Real.sqrt (1 - w.2.2.1 ^ 2)) z :=
    (Real.contDiffAt_sqrt h1sq_pos.ne').comp z (contDiffAt_const.sub ((cd_I z).pow 2))
  have hsinφ := Real.contDiff_sin.contDiffAt.comp z (cd_φ z)
  have hcosφ := Real.contDiff_cos.contDiffAt.comp z (cd_φ z)
  have hD : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦
        Real.sqrt (w.2.2.1 ^ 2 + (1 - w.2.2.1 ^ 2) *
          Real.sin (2 * Real.pi * w.1 + w.2.2.2.1) ^ 2)) z :=
    (Real.contDiffAt_sqrt hD2_pos.ne').comp z
      (((cd_I z).pow 2).add ((contDiffAt_const.sub ((cd_I z).pow 2)).mul (hsinφ.pow 2)))
  have hd1_raw : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦ 2 * Real.sin (2 * Real.pi * w.1 + w.2.2.2.1) /
        (Real.sqrt (1 - w.2.2.1 ^ 2) *
          Real.sqrt (w.2.2.1 ^ 2 + (1 - w.2.2.1 ^ 2) *
            Real.sin (2 * Real.pi * w.1 + w.2.2.2.1) ^ 2))) z :=
    (contDiffAt_const.mul hsinφ).div (hs.mul hD) (mul_ne_zero hs_pos.ne' hD_pos.ne')
  have hd1 : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦ dPhi_dTheta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1)) z := by
    simpa only [dPhi_dTheta_def] using hd1_raw
  have hd2_raw : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦ w.2.2.1 * Real.cos (2 * Real.pi * w.1 + w.2.2.2.1) /
        Real.sqrt (1 - w.2.2.1 ^ 2)) z :=
    ((cd_I z).mul hcosφ).div hs hs_pos.ne'
  have hd2 : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦ dPhi_dDelta w.2.2.1 (2 * Real.pi * w.1 + w.2.2.2.1)) z := by
    simpa only [dPhi_dDelta_def] using hd2_raw
  have hfull : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦ aaPertPhi k P w.2.1.1.2.1 w.2.1.1.2.2 w.2.1.2.2.1 w.1 w.2.2) z := by
    simpa only [aaPertPhi_def] using
      (contDiffAt_const.mul hρinv).mul
        ((hd1.mul (contDiffAt_g1_full k P hz)).add (hd2.mul (contDiffAt_g2_full k P hz)))
  exact hfull.contDiffWithinAt

/-- Real-analyticity of `aaPertRho` on the open action-angle domain. -/
theorem contDiffOn_aaPertRho (k : ℕ) (P : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞ω)
      (fun z : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) ↦
        aaPertRho k P z.2.1.1.2.1 z.2.1.1.2.2 z.2.1.2.2.1 z.1 z.2.2)
      {z | z.2.2 ∈ aaStateDomain} := by
  intro z hz
  have hfull : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦ aaPertRho k P w.2.1.1.2.1 w.2.1.1.2.2 w.2.1.2.2.1 w.1 w.2.2) z := by
    simpa only [aaPertRho_def] using contDiffAt_const.mul (contDiffAt_g3_full k P hz)
  exact hfull.contDiffWithinAt

/-- Real-analyticity of `comovingField k P` on the open action-angle state domain. -/
theorem contDiffOn_comovingField (k : ℕ) (P : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞ω)
      (fun z : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) ↦
        comovingField k P z.1 z.2.1 z.2.2)
      {z | z.2.2 ∈ aaStateDomain} := by
  intro z hz
  have hdrift : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun w : FullInput ↦ aaDrift k P w.2.2) z := by
    simpa only [aaDrift_def] using
      contDiffAt_const.mul ((((cd_I z).mul ((cd_ρ z).pow 2)).div_const _).sub contDiffAt_const)
  have hpI := (contDiffOn_aaPertI k P).contDiffAt (isOpen_fullDomain.mem_nhds hz)
  have hpPhi := (contDiffOn_aaPertPhi k P).contDiffAt (isOpen_fullDomain.mem_nhds hz)
  have hpRho := (contDiffOn_aaPertRho k P).contDiffAt (isOpen_fullDomain.mem_nhds hz)
  have hfull : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun w : FullInput ↦ comovingField k P w.1 w.2.1 w.2.2) z := by
    simpa only [comovingField_def] using
      ((cd_ε z).mul hpI).prodMk ((hdrift.add ((cd_ε z).mul hpPhi)).prodMk ((cd_ε z).mul hpRho))
  exact hfull.contDiffWithinAt

/-! ### Picard Residual and Nilpotent Linearization -/

private def initStateCLM : Param →L[ℝ] State :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((0 : Param →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))))

@[simp]
private theorem initStateCLM_apply (p : Param) : initStateCLM p = (p.2.1, 0, p.2.2.2) := rfl

private def timePath : C(Icc (0 : ℝ) 1, FullInput) :=
  ⟨fun s ↦ ((s : ℝ), (0 : Param), (0 : State)),
    continuous_subtype_val.prodMk (continuous_const.prodMk continuous_const)⟩

private def paramPathCLM : Param × C(Icc (0 : ℝ) 1, State) →L[ℝ] C(Icc (0 : ℝ) 1, FullInput) :=
  (ContinuousLinearMap.inr ℝ ℝ (Param × State)).compLeftContinuous ℝ _ |>.comp <|
    (((ContinuousLinearMap.inl ℝ Param State).compLeftContinuous ℝ _).comp
      (ContinuousLinearMap.const ℝ _)).coprod
        ((ContinuousLinearMap.inr ℝ Param State).compLeftContinuous ℝ _)

private def picardInput (pq : Param × C(Icc (0 : ℝ) 1, State)) : C(Icc (0 : ℝ) 1, FullInput) :=
  timePath + paramPathCLM pq

@[simp]
private theorem picardInput_apply (pq : Param × C(Icc (0 : ℝ) 1, State)) (s : Icc (0 : ℝ) 1) :
    picardInput pq s = ((s : ℝ), pq.1, pq.2 s) := by
  simp [picardInput, timePath, paramPathCLM]

private lemma contDiff_picardInput : ContDiff ℝ (⊤ : ℕ∞ω) picardInput :=
  contDiff_const.add paramPathCLM.contDiff

/-- Picard integral residual for the comoving action-angle ODE on `s ∈ [0, 1]`. -/
def picardRes (k : ℕ) (P : ℝ)
    (pq : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ)) :
    C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ) :=
  pq.2 - ContinuousMap.const _ (pq.1.2.1, 0, pq.1.2.2.2) -
    ContinuousMap.unitIntervalIntegral
      (ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ comovingField k P (s : ℝ) pq.1 (pq.2 s)) 0)

theorem picardRes_def (k : ℕ) (P : ℝ)
    (pq : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ)) :
    picardRes k P pq =
      pq.2 - ContinuousMap.const _ (pq.1.2.1, 0, pq.1.2.2.2) -
        ContinuousMap.unitIntervalIntegral
          (ContinuousMap.mkD
            (fun s : Icc (0 : ℝ) 1 ↦ comovingField k P (s : ℝ) pq.1 (pq.2 s)) 0) := by rfl

/-- The set of parameter-path pairs staying in `aaStateDomain` is open. -/
theorem isOpen_picardDomain :
    IsOpen {pq : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ) |
      ∀ s, pq.2 s ∈ aaStateDomain} := by
  rw [isOpen_iff_mem_nhds]
  intro pq hpq
  have hnear := continuous_snd.continuousAt.eventually
    (ContinuousMap.eventually_mapsTo isCompact_univ isOpen_aaStateDomain
      (fun s _ ↦ hpq s))
  filter_upwards [hnear] with pq' hpq' s
  exact hpq' (mem_univ s)

private lemma picardRes_eq_zero_iff (k : ℕ) (P : ℝ) (p : Param) (q : C(Icc (0 : ℝ) 1, State))
    (hq : ∀ s, q s ∈ aaStateDomain) :
    picardRes k P (p, q) = 0 ↔ ∀ s : Icc (0 : ℝ) 1,
      q s = (p.2.1, 0, p.2.2.2) +
        ∫ r in (0 : ℝ)..(s : ℝ), comovingField k P r p (q (projIcc 0 1 zero_le_one r)) := by
  have hcomp_cont : Continuous (fun s : Icc (0 : ℝ) 1 ↦ comovingField k P (s : ℝ) p (q s)) := by
    have hc := (contDiffOn_comovingField k P).continuousOn.comp_continuous
      (picardInput (p, q)).continuous (fun s ↦ by
        change (picardInput (p, q) s).2.2 ∈ aaStateDomain
        simpa only [picardInput_apply] using hq s)
    simpa only [Function.comp_def, picardInput_apply] using hc
  have hmk : ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ comovingField k P (s : ℝ) p (q s)) 0 =
      ⟨fun s ↦ comovingField k P (s : ℝ) p (q s), hcomp_cont⟩ :=
    ContinuousMap.mkD_of_continuous hcomp_cont
  rw [picardRes_def, hmk, sub_sub, sub_eq_zero, ContinuousMap.ext_iff]
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply,
    ContinuousMap.unitIntervalIntegral_apply, ContinuousMap.coe_mk]
  constructor <;> intro h s <;>
    · rw [h s]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le s.2.1] at hr
      simp only [projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans s.2.2⟩]

/-- Smoothness (`C^∞`, hence `C²`) of `picardRes k P` on paths staying in `aaStateDomain`. -/
theorem contDiffOn_picardRes (k : ℕ) (P : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (picardRes k P)
      {pq : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ) |
        ∀ s, pq.2 s ∈ aaStateDomain} := by
  intro pq hpq
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun z : FullInput ↦ comovingField k P z.1 z.2.1 z.2.2) fullDomain :=
    (contDiffOn_comovingField k P).of_le le_top
  have hcomp : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun pq' : Param × C(Icc (0 : ℝ) 1, State) ↦
        ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ comovingField k P (s : ℝ) pq'.1 (pq'.2 s)) 0)
      pq := by
    have hmem : ∀ s : Icc (0 : ℝ) 1, picardInput pq s ∈ fullDomain := fun s ↦ by
      change (picardInput pq s).2.2 ∈ aaStateDomain
      simpa only [picardInput_apply] using hpq s
    have h1 := (ContinuousMap.contDiffAt_mkD_comp (⊤ : ℕ∞) isOpen_fullDomain hf
      (g := picardInput pq) hmem 0).comp pq (contDiff_picardInput.of_le le_top).contDiffAt
    convert h1 using 1
    funext pq'
    congr 1
    funext s
    simp only [picardInput_apply]
  have hinit : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun pq' : Param × C(Icc (0 : ℝ) 1, State) ↦
        ContinuousMap.const (Icc (0 : ℝ) 1) (pq'.1.2.1, (0 : ℝ), pq'.1.2.2.2)) pq := by
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
        (((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp initStateCLM) ∘ Prod.fst) pq :=
      (((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp initStateCLM).contDiff.of_le
        le_top).contDiffAt.comp pq contDiffAt_fst
    exact h1
  have hI : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (ContinuousMap.unitIntervalIntegral : C(Icc (0 : ℝ) 1, State) → C(Icc (0 : ℝ) 1, State)) :=
    (ContinuousLinearMap.contDiff _).of_le le_top
  have hfull : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (picardRes k P) pq := by
    have hsub := (contDiffAt_snd.sub hinit).sub (hI.comp_contDiffAt pq hcomp)
    have hfun : picardRes k P =
        fun x : Param × C(Icc (0 : ℝ) 1, State) ↦
          x.2 - ContinuousMap.const (Icc (0 : ℝ) 1) (x.1.2.1, (0 : ℝ), x.1.2.2.2) -
            (ContinuousMap.unitIntervalIntegral ∘ fun pq' : Param × C(Icc (0 : ℝ) 1, State) ↦
              ContinuousMap.mkD
                (fun s : Icc (0 : ℝ) 1 ↦ comovingField k P (s : ℝ) pq'.1 (pq'.2 s)) 0) x := by
      funext x; exact picardRes_def k P x
    rw [hfun]
    exact hsub
  exact hfull.contDiffWithinAt

/-- The Picard residual vanishes at the unperturbed resonant constant orbit. -/
theorem picardRes_base {k : ℕ} {P : ℝ} (μ₁₀ μ₂₀ β₁₀ : ℝ) {ρ₀ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ₀ : rhoThreshold k P < ρ₀) :
    picardRes k P (((0, μ₁₀, μ₂₀), (resonantK k P ρ₀, β₁₀, ρ₀)),
      ContinuousMap.const _ (resonantK k P ρ₀, 0, ρ₀)) = 0 := by
  have hρ_pos : 0 < ρ₀ := (rhoThreshold_pos hk hP).trans hρ₀
  rw [picardRes_eq_zero_iff k P _ _ (fun _ ↦ ⟨resonantK_mem_Ioo hk hP hρ₀, hρ_pos⟩)]
  intro s
  have hzero : ∀ r : ℝ, comovingField k P r ((0, μ₁₀, μ₂₀), (resonantK k P ρ₀, β₁₀, ρ₀))
      (resonantK k P ρ₀, 0, ρ₀) = 0 := fun r ↦ by
    rw [comovingField_zero_eps k P r rfl, aaDrift_resonantK hk hP hρ_pos.ne' 0]
    rfl
  simp [hzero]

private def driftVec (k : ℕ) (P : ℝ) (y : State) : State := (0, aaDrift k P y, 0)

private def driftLin (k : ℕ) (P ρ₀ : ℝ) : State →L[ℝ] State :=
  let c₁ := forcingPeriod P * ρ₀ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)
  let c₃ := forcingPeriod P * resonantK k P ρ₀ * (2 * ρ₀) / (4 * (k : ℝ) ^ 3 * P ^ 3)
  (0 : State →L[ℝ] ℝ).prod
    ((c₁ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      c₃ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      (0 : State →L[ℝ] ℝ))

@[simp]
private theorem driftLin_apply (k : ℕ) (P ρ₀ : ℝ) (v : State) :
    driftLin k P ρ₀ v =
      (0,
       forcingPeriod P * ρ₀ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) * v.1 +
         forcingPeriod P * resonantK k P ρ₀ * (2 * ρ₀) / (4 * (k : ℝ) ^ 3 * P ^ 3) * v.2.2,
       0) := rfl

private lemma hasFDerivAt_driftVec (k : ℕ) (P ρ₀ : ℝ) :
    HasFDerivAt (driftVec k P) (driftLin k P ρ₀) (resonantK k P ρ₀, 0, ρ₀) := by
  let y₀ : State := (resonantK k P ρ₀, 0, ρ₀)
  have h1 : HasFDerivAt (fun y : State ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) y₀ :=
    hasFDerivAt_fst
  have h3 : HasFDerivAt (fun y : State ↦ y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) y₀ :=
    hasFDerivAt_snd.comp y₀ hasFDerivAt_snd
  have hcomp := (((h1.mul (h3.pow 2)).mul_const (4 * (k : ℝ) ^ 3 * P ^ 3)⁻¹).sub_const
    P).const_mul (forcingPeriod P)
  have hdrift : HasFDerivAt (aaDrift k P)
      ((forcingPeriod P * ρ₀ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) •
          ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (forcingPeriod P * resonantK k P ρ₀ * (2 * ρ₀) / (4 * (k : ℝ) ^ 3 * P ^ 3)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) y₀ := by
    have hcomp' : HasFDerivAt (aaDrift k P) _ y₀ := hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [aaDrift_def]; simp only [Pi.mul_apply, div_eq_mul_inv])
    refine hcomp'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Nat.reduceSub, pow_one, div_eq_mul_inv, y₀]
    ring
  have h0 : HasFDerivAt (fun _ : State ↦ (0 : ℝ)) (0 : State →L[ℝ] ℝ) y₀ := hasFDerivAt_const 0 y₀
  exact h0.prodMk (hdrift.prodMk h0)

private lemma contDiff_driftVec (k : ℕ) (P : ℝ) : ContDiff ℝ 1 (driftVec k P) := by
  have hI : ContDiff ℝ 1 (fun y : State ↦ y.1) := contDiff_fst
  have hρ : ContDiff ℝ 1 (fun y : State ↦ y.2.2) := contDiff_snd.comp contDiff_snd
  have hmul : ContDiff ℝ 1 (fun y : State ↦ y.1 * y.2.2 ^ 2) := hI.mul (hρ.pow 2)
  have hd : ContDiff ℝ 1 (aaDrift k P) := by
    have hfun : aaDrift k P =
        fun y : State ↦ forcingPeriod P * (y.1 * y.2.2 ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) - P) := by
      funext y; exact aaDrift_def k P y
    rw [hfun]
    exact contDiff_const.mul ((hmul.div_const _).sub contDiff_const)
  exact contDiff_const.prodMk (hd.prodMk contDiff_const)

private lemma nilpotent_driftOp (k : ℕ) (P ρ₀ : ℝ) :
    let N : C(Icc (0 : ℝ) 1, State) →L[ℝ] C(Icc (0 : ℝ) 1, State) :=
      ContinuousMap.unitIntervalIntegral.comp ((driftLin k P ρ₀).compLeftContinuous ℝ _)
    N.comp N = 0 := by
  intro N
  refine ContinuousLinearMap.ext fun h ↦ ContinuousMap.ext fun s ↦ ?_
  change ContinuousMap.unitIntervalIntegral
    (((driftLin k P ρ₀).compLeftContinuous ℝ _) (N h)) s = 0
  have hzero_comp : ((driftLin k P ρ₀).compLeftContinuous ℝ _) (N h) = 0 := by
    refine ContinuousMap.ext fun t ↦ ?_
    have hint : IntervalIntegrable
        (fun r : ℝ ↦ driftLin k P ρ₀ (h (projIcc 0 1 zero_le_one r))) volume 0 (t : ℝ) :=
      ((driftLin k P ρ₀).continuous.comp
        (h.continuous.comp continuous_projIcc)).intervalIntegrable _ _
    have hNt : N h t =
        ∫ r in (0 : ℝ)..(t : ℝ), driftLin k P ρ₀ (h (projIcc 0 1 zero_le_one r)) := by
      change ContinuousMap.unitIntervalIntegral
        (((driftLin k P ρ₀).compLeftContinuous ℝ _) h) t = _
      rw [ContinuousMap.unitIntervalIntegral_apply]
      rfl
    have h1 : (N h t).1 = 0 := by
      have hfst := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).intervalIntegral_comp_comm hint
      rw [hNt]
      change ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
        (∫ r in (0 : ℝ)..(t : ℝ), driftLin k P ρ₀ (h (projIcc 0 1 zero_le_one r))) = 0
      rw [← hfst]
      simp
    have h3 : (N h t).2.2 = 0 := by
      have hsnd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).intervalIntegral_comp_comm hint
      rw [hNt]
      change ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (∫ r in (0 : ℝ)..(t : ℝ), driftLin k P ρ₀ (h (projIcc 0 1 zero_le_one r))) = 0
      rw [← hsnd]
      simp
    change driftLin k P ρ₀ (N h t) = 0
    rw [driftLin_apply, h1, h3]
    simp only [mul_zero, add_zero]
    rfl
  rw [hzero_comp, map_zero, ContinuousMap.zero_apply]

/-- Invertibility of the path Fréchet derivative of `picardRes k P` at the resonant base orbit. -/
theorem isInvertible_fderiv_picardRes_path {k : ℕ} {P : ℝ} (μ₁₀ μ₂₀ β₁₀ : ℝ) {ρ₀ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ₀ : rhoThreshold k P < ρ₀) :
    let p₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := ((0, μ₁₀, μ₂₀), (resonantK k P ρ₀, β₁₀, ρ₀))
    let q₀ : C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ) := ContinuousMap.const _ (resonantK k P ρ₀, 0, ρ₀)
    (fderiv ℝ (picardRes k P) (p₀, q₀) ∘L
      ContinuousLinearMap.inr ℝ ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))
        C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ)).IsInvertible := by
  intro p₀ q₀
  have hρ_pos : 0 < ρ₀ := (rhoThreshold_pos hk hP).trans hρ₀
  have hmem : ∀ s : Icc (0 : ℝ) 1, q₀ s ∈ aaStateDomain := fun _ ↦
    ⟨resonantK_mem_Ioo hk hP hρ₀, hρ_pos⟩
  have hR_diff : DifferentiableAt ℝ (picardRes k P) (p₀, q₀) :=
    ((contDiffOn_picardRes k P).contDiffAt (isOpen_picardDomain.mem_nhds hmem)).differentiableAt
      (by simp)
  let N : C(Icc (0 : ℝ) 1, State) →L[ℝ] C(Icc (0 : ℝ) 1, State) :=
    ContinuousMap.unitIntervalIntegral.comp ((driftLin k P ρ₀).compLeftContinuous ℝ _)
  have hpost : HasFDerivAt
      (fun q : C(Icc (0 : ℝ) 1, State) ↦
        ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ driftVec k P (q s)) 0)
      ((driftLin k P ρ₀).compLeftContinuous ℝ _) q₀ := by
    have h1 := ContinuousMap.hasFDerivAt_of_eventually_apply_eq (K := Icc (0 : ℝ) 1)
      (𝕜 := ℝ) isOpen_univ (contDiff_driftVec k P).contDiffOn (g := q₀)
      (Θ := fun q : C(Icc (0 : ℝ) 1, State) ↦
        ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ driftVec k P (q s)) 0)
      (fun _ ↦ mem_univ _)
      (Eventually.of_forall fun q s ↦
        ContinuousMap.mkD_apply_of_continuous
          ((contDiff_driftVec k P).continuous.comp q.continuous))
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ContinuousMap.ext fun s ↦ ?_
    rw [ContinuousMap.applyContinuousLinearMap_apply]
    change fderiv ℝ (driftVec k P) (resonantK k P ρ₀, 0, ρ₀) (h s) = driftLin k P ρ₀ (h s)
    rw [(hasFDerivAt_driftVec k P ρ₀).fderiv]
  have hpartial : HasFDerivAt (fun q : C(Icc (0 : ℝ) 1, State) ↦ picardRes k P (p₀, q))
      (ContinuousLinearMap.id ℝ _ - N) q₀ := by
    have heq : (fun q : C(Icc (0 : ℝ) 1, State) ↦ picardRes k P (p₀, q)) =
        fun q ↦ q - ContinuousMap.const _ (resonantK k P ρ₀, 0, ρ₀) -
          ContinuousMap.unitIntervalIntegral
            (ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ driftVec k P (q s)) 0) := by
      funext q; rw [picardRes_def]; congr 2; congr 1; funext s
      exact comovingField_zero_eps k P (s : ℝ) rfl (q s)
    rw [heq]
    exact ((hasFDerivAt_id q₀).sub_const _).sub
      ((ContinuousMap.unitIntervalIntegral (E := State)).hasFDerivAt.comp q₀ hpost)
  have hcomp_eq : fderiv ℝ (picardRes k P) (p₀, q₀) ∘L
      ContinuousLinearMap.inr ℝ Param C(Icc (0 : ℝ) 1, State) =
      ContinuousLinearMap.id ℝ _ - N :=
    (hR_diff.hasFDerivAt.comp q₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) p₀ q₀)).unique hpartial
  rw [hcomp_eq]
  have hN2 : N.comp N = 0 := nilpotent_driftOp k P ρ₀
  let L : C(Icc (0 : ℝ) 1, State) ≃L[ℝ] C(Icc (0 : ℝ) 1, State) :=
    ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.id ℝ _ - N)
      (ContinuousLinearMap.id ℝ _ + N)
      (fun h ↦ by have hNN : N (N h) = 0 := DFunLike.congr_fun hN2 h; simp [hNN])
      (fun h ↦ by have hNN : N (N h) = 0 := DFunLike.congr_fun hN2 h; simp [hNN])
  exact ⟨L, rfl⟩

/-! ### Exact Unperturbed Evaluation at `ε = 0` -/

/-- Exact unperturbed solution of the comoving Picard equation when `ε = 0`. -/
theorem picard_sol_zero_eps {k : ℕ} {P : ℝ} {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    {q : C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ)} (hε : p.1.1 = 0)
    (hpicard : ∀ s : Icc (0 : ℝ) 1,
      q s = (p.2.1, 0, p.2.2.2) +
        ∫ r in (0 : ℝ)..(s : ℝ), comovingField k P r p (q (projIcc 0 1 zero_le_one r))) :
    ∀ s : Icc (0 : ℝ) 1,
      q s = (p.2.1, (s : ℝ) * aaDrift k P (p.2.1, 0, p.2.2.2), p.2.2.2) := by
  have hint (s : Icc (0 : ℝ) 1) : IntervalIntegrable
      (fun r : ℝ ↦ comovingField k P r p (q (projIcc 0 1 zero_le_one r))) volume 0 (s : ℝ) := by
    have heq : (fun r : ℝ ↦ comovingField k P r p (q (projIcc 0 1 zero_le_one r))) =
        fun r : ℝ ↦ driftVec k P (q (projIcc 0 1 zero_le_one r)) := by
      funext r; exact comovingField_zero_eps k P r hε _
    rw [heq]
    exact ((contDiff_driftVec k P).continuous.comp
      (q.continuous.comp continuous_projIcc)).intervalIntegrable _ _
  have h1 (s : Icc (0 : ℝ) 1) : (q s).1 = p.2.1 := by
    have h := congrArg Prod.fst (hpicard s)
    have hfst := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).intervalIntegral_comp_comm (hint s)
    have h0 : ∀ r : ℝ, (comovingField k P r p (q (projIcc 0 1 zero_le_one r))).1 = 0 := fun r ↦ by
      rw [comovingField_zero_eps k P r hε]
    change (q s).1 = p.2.1 + ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      (∫ r in (0 : ℝ)..(s : ℝ), comovingField k P r p (q (projIcc 0 1 zero_le_one r))) at h
    rw [← hfst] at h
    simp only [ContinuousLinearMap.coe_fst', h0, intervalIntegral.integral_zero, add_zero] at h
    exact h
  have h3 (s : Icc (0 : ℝ) 1) : (q s).2.2 = p.2.2.2 := by
    have h := congrArg (fun v : State ↦ v.2.2) (hpicard s)
    have hsnd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).intervalIntegral_comp_comm (hint s)
    have h0 : ∀ r : ℝ, (comovingField k P r p (q (projIcc 0 1 zero_le_one r))).2.2 = 0 :=
      fun r ↦ by rw [comovingField_zero_eps k P r hε]
    change (q s).2.2 = p.2.2.2 + ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (∫ r in (0 : ℝ)..(s : ℝ), comovingField k P r p (q (projIcc 0 1 zero_le_one r))) at h
    rw [← hsnd] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', h0,
      intervalIntegral.integral_zero, add_zero] at h
    exact h
  intro s
  have h2 : (q s).2.1 = (s : ℝ) * aaDrift k P (p.2.1, 0, p.2.2.2) := by
    have h := congrArg (fun v : State ↦ v.2.1) (hpicard s)
    have hmid := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).intervalIntegral_comp_comm (hint s)
    have hd : ∀ r : ℝ, (comovingField k P r p (q (projIcc 0 1 zero_le_one r))).2.1 =
        aaDrift k P (p.2.1, 0, p.2.2.2) := fun r ↦ by
      rw [comovingField_zero_eps k P r hε]
      simp only [aaDrift_def, h1, h3]
    change (q s).2.1 = 0 + ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (∫ r in (0 : ℝ)..(s : ℝ), comovingField k P r p (q (projIcc 0 1 zero_le_one r))) at h
    rw [← hmid] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', hd, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, zero_add] at h
    exact h
  exact Prod.ext (h1 s) (Prod.ext h2 (h3 s))

/-- Exact Melnikov evaluation of the bifurcation map components at `ε = 0` on the resonant
manifold `I₀ = resonantK k P ρ₀`. -/
theorem bifurcationMap_zero_eps {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P)
    {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {q : C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ)}
    (hε : p.1.1 = 0)
    (hpicard : ∀ s : Icc (0 : ℝ) 1,
      q s = (p.2.1, 0, p.2.2.2) +
        ∫ r in (0 : ℝ)..(s : ℝ), comovingField k P r p (q (projIcc 0 1 zero_le_one r))) :
    (q ⟨1, right_mem_Icc.2 zero_le_one⟩).2.1 = aaDrift k P (p.2.1, 0, p.2.2.2) ∧
    (p.2.1 = resonantK k P p.2.2.2 → rhoThreshold k P < p.2.2.2 →
      (∫ r in (0 : ℝ)..1,
          aaPertI k P p.1.2.1 p.1.2.2 p.2.2.1 r (q (projIcc 0 1 zero_le_one r))) =
        p.2.2.2⁻¹ * melnikovBar1 k P p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2 ∧
      (∫ r in (0 : ℝ)..1,
          aaPertRho k P p.1.2.1 p.1.2.2 p.2.2.1 r (q (projIcc 0 1 zero_le_one r))) =
        melnikovBar2 k P p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2) := by
  have hq := picard_sol_zero_eps hε hpicard
  refine ⟨by simpa using congrArg (fun v : State ↦ v.2.1) (hq ⟨1, right_mem_Icc.2 zero_le_one⟩),
    fun hI₀ hρ ↦ ?_⟩
  have hρ_pos : 0 < p.2.2.2 := (rhoThreshold_pos hk hP).trans hρ
  have hT_pos : 0 < forcingPeriod P := forcingPeriod_pos hP
  have hq_const : ∀ s : Icc (0 : ℝ) 1, q s = (resonantK k P p.2.2.2, 0, p.2.2.2) := fun s ↦ by
    rw [hq s, hI₀, aaDrift_resonantK hk hP hρ_pos.ne' 0, mul_zero]
  have h2pi (r : ℝ) : 2 * Real.pi * r = P * (r * forcingPeriod P) := by
    rw [forcingPeriod_def]; field_simp [hP.ne']
  constructor
  · have hrew : (fun r : ℝ ↦ aaPertI k P p.1.2.1 p.1.2.2 p.2.2.1 r
        (q (projIcc 0 1 zero_le_one r))) =
        fun r : ℝ ↦ p.2.2.2⁻¹ * (forcingPeriod P *
          (dFirstIntegral_dTheta (unpertTheta k P p.2.2.2 (r * forcingPeriod P))
              (unpertDelta k P p.2.2.2 (r * forcingPeriod P)) *
            g1 k P p.1.2.1 p.1.2.2 p.2.2.1 (unpertTheta k P p.2.2.2 (r * forcingPeriod P))
              (unpertDelta k P p.2.2.2 (r * forcingPeriod P)) (r * forcingPeriod P) +
          dFirstIntegral_dDelta (unpertTheta k P p.2.2.2 (r * forcingPeriod P))
              (unpertDelta k P p.2.2.2 (r * forcingPeriod P)) *
            g2 k P p.1.2.1 p.1.2.2 p.2.2.1 (unpertTheta k P p.2.2.2 (r * forcingPeriod P))
              (unpertDelta k P p.2.2.2 (r * forcingPeriod P)) (r * forcingPeriod P))) := by
      funext r
      rw [hq_const, aaPertI_def, add_zero, h2pi r]
      simp only [unpertTheta_def, unpertDelta_def]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      melnikovBar1_def]
    congr 1
    have hsub := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := forcingPeriod P)
      (f := fun τ ↦
        dFirstIntegral_dTheta (unpertTheta k P p.2.2.2 τ) (unpertDelta k P p.2.2.2 τ) *
          g1 k P p.1.2.1 p.1.2.2 p.2.2.1 (unpertTheta k P p.2.2.2 τ)
            (unpertDelta k P p.2.2.2 τ) τ +
        dFirstIntegral_dDelta (unpertTheta k P p.2.2.2 τ) (unpertDelta k P p.2.2.2 τ) *
          g2 k P p.1.2.1 p.1.2.2 p.2.2.1 (unpertTheta k P p.2.2.2 τ)
            (unpertDelta k P p.2.2.2 τ) τ)
      hT_pos.ne'
    simpa [smul_eq_mul, mul_inv_cancel_left₀ hT_pos.ne'] using congrArg (forcingPeriod P * ·) hsub
  · have hrew : (fun r : ℝ ↦ aaPertRho k P p.1.2.1 p.1.2.2 p.2.2.1 r
        (q (projIcc 0 1 zero_le_one r))) =
        fun r : ℝ ↦ forcingPeriod P *
          g3 k P p.1.2.1 p.1.2.2 p.2.2.1 (unpertTheta k P p.2.2.2 (r * forcingPeriod P))
            (unpertDelta k P p.2.2.2 (r * forcingPeriod P)) (r * forcingPeriod P) := by
      funext r
      rw [hq_const, aaPertRho_def, add_zero, h2pi r]
      simp only [unpertTheta_def, unpertDelta_def]
    rw [hrew, intervalIntegral.integral_const_mul, melnikovBar2_def]
    have hsub := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := forcingPeriod P)
      (f := fun τ ↦
        g3 k P p.1.2.1 p.1.2.2 p.2.2.1 (unpertTheta k P p.2.2.2 τ)
          (unpertDelta k P p.2.2.2 τ) τ)
      hT_pos.ne'
    simpa [smul_eq_mul, mul_inv_cancel_left₀ hT_pos.ne'] using congrArg (forcingPeriod P * ·) hsub

/-! ### Periodic-Orbit Reconstruction from a Zero of the Bifurcation Map -/

/-- Whenever a comoving Picard solution `q` staying in `aaStateDomain` satisfies the three
bifurcation equations, it pushes forward to a global `2π / P`-periodic solution of
`twoModeVectorField`. -/
theorem exists_periodic_twoMode_of_picard_and_bifurcation_zero {k : ℕ} {P : ℝ}
    (hP : 0 < P) {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {q : C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ)}
    (hdom : ∀ s : Icc (0 : ℝ) 1, q s ∈ aaStateDomain)
    (hpicard : ∀ s : Icc (0 : ℝ) 1,
      q s = (p.2.1, 0, p.2.2.2) +
        ∫ r in (0 : ℝ)..(s : ℝ), comovingField k P r p (q (projIcc 0 1 zero_le_one r)))
    (hψ1 : (q ⟨1, right_mem_Icc.2 zero_le_one⟩).2.1 = 0)
    (hI1 : ∫ r in (0 : ℝ)..1,
      aaPertI k P p.1.2.1 p.1.2.2 p.2.2.1 r (q (projIcc 0 1 zero_le_one r)) = 0)
    (hρ1 : ∫ r in (0 : ℝ)..1,
      aaPertRho k P p.1.2.1 p.1.2.2 p.2.2.1 r (q (projIcc 0 1 zero_le_one r)) = 0) :
    ∃ x : ℝ → ℝ × ℝ × ℝ,
      ODE.IsNonautPeriodicODESol (forcingPeriod P)
        (twoModeVectorField k P p.1.2.1 p.1.2.2 p.2.2.1 p.1.1) x ∧
      (∀ τ (hτ : τ ∈ Icc (0 : ℝ) (forcingPeriod P)),
        let s : Icc (0 : ℝ) 1 := ⟨τ / forcingPeriod P,
          ⟨div_nonneg hτ.1 (forcingPeriod_pos hP).le,
           (div_le_one (forcingPeriod_pos hP)).2 hτ.2⟩⟩
        let y := q s
        x τ = (aaTheta y.1 (P * τ + y.2.1), aaDelta y.1 (P * τ + y.2.1), y.2.2)) ∧
      x 0 = (aaTheta p.2.1 0, Real.pi / 2, p.2.2.2) := by
  have hT_pos : 0 < forcingPeriod P := forcingPeriod_pos hP
  let yExt : ℝ → State := fun s ↦ q (projIcc 0 1 zero_le_one s)
  let g : ℝ → State := fun r ↦ comovingField k P r p (yExt r)
  have hg_cont : Continuous g :=
    (contDiffOn_comovingField k P).continuousOn.comp_continuous
      (continuous_id.prodMk (continuous_const.prodMk (q.continuous.comp continuous_projIcc)))
      (fun r ↦ hdom _)
  have hY_eq : EqOn yExt (fun s ↦ (p.2.1, 0, p.2.2.2) + ∫ r in (0 : ℝ)..s, g r)
      (Icc (0 : ℝ) 1) := fun s hs ↦ by
    dsimp only [yExt, g]; rw [projIcc_of_mem zero_le_one hs]; exact hpicard ⟨s, hs⟩
  have hyExt_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt yExt (g s) (Icc (0 : ℝ) 1) s :=
    fun s hs ↦
      ((hg_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add _).hasDerivWithinAt.congr
        (fun r hr ↦ hY_eq hr) (hY_eq hs)
  let I_t : ℝ → ℝ := fun τ ↦ (yExt (τ / forcingPeriod P)).1
  let ψ_t : ℝ → ℝ := fun τ ↦ (yExt (τ / forcingPeriod P)).2.1
  let φ_t : ℝ → ℝ := fun τ ↦ P * τ + ψ_t τ
  let ρ_t : ℝ → ℝ := fun τ ↦ (yExt (τ / forcingPeriod P)).2.2
  let x₀ : ℝ → State := fun τ ↦ (aaTheta (I_t τ) (φ_t τ), aaDelta (I_t τ) (φ_t τ), ρ_t τ)
  have hmaps : MapsTo (fun τ : ℝ ↦ τ / forcingPeriod P) (Icc 0 (forcingPeriod P)) (Icc 0 1) :=
    fun τ hτ ↦ ⟨div_nonneg hτ.1 hT_pos.le, (div_le_one hT_pos).2 hτ.2⟩
  have hx₀_sol : ODE.IsNonautODESolOn
      (twoModeVectorField k P p.1.2.1 p.1.2.2 p.2.2.1 p.1.1) x₀
      (Icc 0 (forcingPeriod P)) := by
    intro τ hτ
    have hdiv : HasDerivWithinAt (fun u : ℝ ↦ u / forcingPeriod P) (forcingPeriod P)⁻¹
        (Icc 0 (forcingPeriod P)) τ := by
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_id τ).div_const (forcingPeriod P)).hasDerivWithinAt
    have hy_comp : HasDerivWithinAt (fun u : ℝ ↦ yExt (u / forcingPeriod P))
        ((forcingPeriod P)⁻¹ • g (τ / forcingPeriod P)) (Icc 0 (forcingPeriod P)) τ := by
      simpa only [Function.comp_def] using
        (hyExt_deriv (τ / forcingPeriod P) (hmaps hτ)).scomp τ hdiv hmaps
    have hτ_eq : (τ / forcingPeriod P) * forcingPeriod P = τ := div_mul_cancel₀ τ hT_pos.ne'
    have hφ_eq : 2 * Real.pi * (τ / forcingPeriod P) + ψ_t τ = φ_t τ := by
      dsimp only [φ_t]
      have h1 : 2 * Real.pi * (τ / forcingPeriod P) = P * τ := by
        rw [forcingPeriod_def]; field_simp [hP.ne']
      linarith
    have hρ0 : (yExt (τ / forcingPeriod P)).2.2 ≠ 0 := (hdom _).2.ne'
    have hI_d : HasDerivWithinAt I_t
        (p.1.1 * (ρ_t τ)⁻¹ *
          (dFirstIntegral_dTheta (aaTheta (I_t τ) (φ_t τ)) (aaDelta (I_t τ) (φ_t τ)) *
              g1 k P p.1.2.1 p.1.2.2 p.2.2.1 (aaTheta (I_t τ) (φ_t τ))
                (aaDelta (I_t τ) (φ_t τ)) τ +
            dFirstIntegral_dDelta (aaTheta (I_t τ) (φ_t τ)) (aaDelta (I_t τ) (φ_t τ)) *
              g2 k P p.1.2.1 p.1.2.2 p.2.2.1 (aaTheta (I_t τ) (φ_t τ))
                (aaDelta (I_t τ) (φ_t τ)) τ))
        (Icc 0 (forcingPeriod P)) τ := by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
        (p := yExt (τ / forcingPeriod P))).comp_hasDerivWithinAt τ hy_comp
      refine hd.congr_deriv ?_
      change (forcingPeriod P)⁻¹ * (comovingField k P (τ / forcingPeriod P) p
        (yExt (τ / forcingPeriod P))).1 = _
      rw [comovingField_def, aaPertI_def]
      dsimp only [I_t, ψ_t, ρ_t] at hφ_eq ⊢
      rw [hτ_eq, hφ_eq]
      field_simp [hT_pos.ne']
    have hψ_d : HasDerivWithinAt ψ_t
        ((forcingPeriod P)⁻¹ * (g (τ / forcingPeriod P)).2.1) (Icc 0 (forcingPeriod P)) τ := by
      have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
        (p := yExt (τ / forcingPeriod P))).comp_hasDerivWithinAt τ hy_comp
      exact (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := (yExt (τ / forcingPeriod P)).2)).comp_hasDerivWithinAt τ h2
    have hφ_d : HasDerivWithinAt φ_t
        (I_t τ * (ρ_t τ) ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) +
          p.1.1 * (ρ_t τ)⁻¹ *
            (dPhi_dTheta (I_t τ) (φ_t τ) *
                g1 k P p.1.2.1 p.1.2.2 p.2.2.1 (aaTheta (I_t τ) (φ_t τ))
                  (aaDelta (I_t τ) (φ_t τ)) τ +
              dPhi_dDelta (I_t τ) (φ_t τ) *
                g2 k P p.1.2.1 p.1.2.2 p.2.2.1 (aaTheta (I_t τ) (φ_t τ))
                  (aaDelta (I_t τ) (φ_t τ)) τ))
        (Icc 0 (forcingPeriod P)) τ := by
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ P * u) P (Icc 0 (forcingPeriod P)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul P).hasDerivWithinAt
      refine (hlin.add hψ_d).congr_deriv ?_
      change P + (forcingPeriod P)⁻¹ * (comovingField k P (τ / forcingPeriod P) p
        (yExt (τ / forcingPeriod P))).2.1 = _
      rw [comovingField_def, aaDrift_def, aaPertPhi_def]
      dsimp only [I_t, ψ_t, ρ_t] at hφ_eq ⊢
      rw [hτ_eq, hφ_eq]
      field_simp [hT_pos.ne', hρ0]
      ring
    have hρ_d : HasDerivWithinAt ρ_t
        (p.1.1 * g3 k P p.1.2.1 p.1.2.2 p.2.2.1 (aaTheta (I_t τ) (φ_t τ))
          (aaDelta (I_t τ) (φ_t τ)) τ)
        (Icc 0 (forcingPeriod P)) τ := by
      have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
        (p := yExt (τ / forcingPeriod P))).comp_hasDerivWithinAt τ hy_comp
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := (yExt (τ / forcingPeriod P)).2)).comp_hasDerivWithinAt τ h2
      refine hd.congr_deriv ?_
      change (forcingPeriod P)⁻¹ * (comovingField k P (τ / forcingPeriod P) p
        (yExt (τ / forcingPeriod P))).2.2 = _
      rw [comovingField_def, aaPertRho_def]
      dsimp only [I_t, ψ_t, ρ_t] at hφ_eq ⊢
      rw [hτ_eq, hφ_eq]
      field_simp [hT_pos.ne']
    exact hasDerivWithinAt_twoMode_of_aa (hdom _).1 hI_d hφ_d hρ_d
  have hq0 : q ⟨0, left_mem_Icc.2 zero_le_one⟩ = (p.2.1, 0, p.2.2.2) := by
    simpa using hpicard ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hq1_1 : (q ⟨1, right_mem_Icc.2 zero_le_one⟩).1 = p.2.1 := by
    have h := congrArg Prod.fst (hpicard ⟨1, right_mem_Icc.2 zero_le_one⟩)
    have hfst := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (μ := volume) 0 1)
    have hrew : (fun r : ℝ ↦ (comovingField k P r p (q (projIcc 0 1 zero_le_one r))).1) =
        fun r : ℝ ↦ p.1.1 * aaPertI k P p.1.2.1 p.1.2.2 p.2.2.1 r
          (q (projIcc 0 1 zero_le_one r)) := by funext r; rw [comovingField_def]
    change (q ⟨1, right_mem_Icc.2 zero_le_one⟩).1 = p.2.1 + ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      (∫ r in (0 : ℝ)..1, comovingField k P r p (q (projIcc 0 1 zero_le_one r))) at h
    rw [← hfst] at h
    simp only [ContinuousLinearMap.coe_fst'] at h
    rw [hrew, intervalIntegral.integral_const_mul, hI1, mul_zero, add_zero] at h
    exact h
  have hq1_3 : (q ⟨1, right_mem_Icc.2 zero_le_one⟩).2.2 = p.2.2.2 := by
    have h := congrArg (fun v : State ↦ v.2.2) (hpicard ⟨1, right_mem_Icc.2 zero_le_one⟩)
    have hsnd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (μ := volume) 0 1)
    have hrew : (fun r : ℝ ↦ (comovingField k P r p (q (projIcc 0 1 zero_le_one r))).2.2) =
        fun r : ℝ ↦ p.1.1 * aaPertRho k P p.1.2.1 p.1.2.2 p.2.2.1 r
          (q (projIcc 0 1 zero_le_one r)) := by funext r; rw [comovingField_def]
    change (q ⟨1, right_mem_Icc.2 zero_le_one⟩).2.2 =
      p.2.2.2 + ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (∫ r in (0 : ℝ)..1, comovingField k P r p (q (projIcc 0 1 zero_le_one r))) at h
    rw [← hsnd] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h
    rw [hrew, intervalIntegral.integral_const_mul, hρ1, mul_zero, add_zero] at h
    exact h
  have hx₀_0 : x₀ 0 = (aaTheta p.2.1 0, Real.pi / 2, p.2.2.2) := by
    dsimp only [x₀, I_t, φ_t, ψ_t, ρ_t, yExt]
    rw [zero_div, projIcc_left, hq0, mul_zero, add_zero, aaDelta_def, Real.sin_zero, mul_zero,
      Real.arctan_zero, add_zero]
  have hx₀_eq : x₀ (0 + forcingPeriod P) = x₀ 0 := by
    rw [zero_add]
    dsimp only [x₀, I_t, φ_t, ψ_t, ρ_t, yExt]
    rw [div_self hT_pos.ne', zero_div, projIcc_right, projIcc_left, hq0, hq1_1, hψ1, hq1_3]
    have hPT : P * forcingPeriod P + 0 = (P * 0 + 0) + 2 * Real.pi := by
      rw [forcingPeriod_def]; field_simp [hP.ne']; ring
    rw [hPT, aaTheta_add_two_pi, aaDelta_add_two_pi]
  obtain ⟨x, hx_per, hx_eqOn, -⟩ := ODE.exists_isNonautPeriodicODESol_of_eq_endpoint
    (t₀ := 0) (K := univ) hT_pos
    (twoModeVectorField_periodic k hP.ne' p.1.2.1 p.1.2.2 p.2.2.1 p.1.1)
    (fun _ _ ↦ mem_univ _) (by simpa only [zero_add] using hx₀_sol) hx₀_eq
  refine ⟨x, hx_per, ?_, ?_⟩
  · intro τ hτ
    have hxτ := hx_eqOn (by simpa only [zero_add] using hτ)
    dsimp only [x₀, I_t, φ_t, ψ_t, ρ_t, yExt] at hxτ
    simpa only [projIcc_of_mem zero_le_one (hmaps hτ)] using hxτ
  · rw [hx_eqOn (by simpa only [zero_add] using left_mem_Icc.2 hT_pos.le), hx₀_0]

/-! ### Unified Parametric Flow and Bifurcation Map -/

private def evalOneCLM : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f ⟨1, right_mem_Icc.2 zero_le_one⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        f.norm_coe_le_norm ⟨1, right_mem_Icc.2 zero_le_one⟩)

@[simp]
private theorem evalOneCLM_apply (f : C(Icc (0 : ℝ) 1, ℝ)) :
    evalOneCLM f = f ⟨1, right_mem_Icc.2 zero_le_one⟩ := rfl

private def evalOneMidCLM : C(Icc (0 : ℝ) 1, State) →L[ℝ] ℝ :=
  evalOneCLM.comp
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).compLeftContinuous ℝ _)

@[simp]
private theorem evalOneMidCLM_apply (q : C(Icc (0 : ℝ) 1, State)) :
    evalOneMidCLM q = (q ⟨1, right_mem_Icc.2 zero_le_one⟩).2.1 := rfl

private lemma contDiffAt_evalOne_unitInt_mkD {f : FullInput → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞ω) f fullDomain) {γ : Param → C(Icc (0 : ℝ) 1, State)} {p : Param}
    (hγ : ContDiffAt ℝ (2 : ℕ∞ω) γ p) (hdom : ∀ s : Icc (0 : ℝ) 1, γ p s ∈ aaStateDomain) :
    ContDiffAt ℝ (2 : ℕ∞ω)
      (fun p' : Param ↦ evalOneCLM (ContinuousMap.unitIntervalIntegral
        (ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ f ((s : ℝ), p', γ p' s)) 0))) p := by
  have hpair : ContDiffAt ℝ (2 : ℕ∞ω) (fun p' : Param ↦ picardInput (p', γ p')) p :=
    (contDiff_picardInput.of_le le_top).contDiffAt.comp p (contDiffAt_id.prodMk hγ)
  have hmem : ∀ s : Icc (0 : ℝ) 1, picardInput (p, γ p) s ∈ fullDomain := fun s ↦ by
    change (picardInput (p, γ p) s).2.2 ∈ aaStateDomain
    simpa only [picardInput_apply] using hdom s
  have hmk := (ContinuousMap.contDiffAt_mkD_comp (2 : ℕ∞) isOpen_fullDomain (hf.of_le le_top)
    (g := picardInput (p, γ p)) hmem 0).comp p hpair
  have hlin : ContDiff ℝ (2 : ℕ∞ω) (evalOneCLM.comp ContinuousMap.unitIntervalIntegral) :=
    ContinuousLinearMap.contDiff _
  have hcomp := hlin.comp_contDiffAt p hmk
  convert hcomp using 1
  funext p'
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  congr 2
  congr 1
  funext s
  simp only [picardInput_apply]

private lemma evalOne_unitInt_mkD_eq {f : FullInput → ℝ} (hf : ContinuousOn f fullDomain)
    {p : Param} {q : C(Icc (0 : ℝ) 1, State)} (hdom : ∀ s : Icc (0 : ℝ) 1, q s ∈ aaStateDomain) :
    evalOneCLM (ContinuousMap.unitIntervalIntegral
      (ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ f ((s : ℝ), p, q s)) 0)) =
      ∫ r in (0 : ℝ)..1, f (r, p, q (projIcc 0 1 zero_le_one r)) := by
  have hcont : Continuous (fun s : Icc (0 : ℝ) 1 ↦ f ((s : ℝ), p, q s)) := by
    have hc := hf.comp_continuous (picardInput (p, q)).continuous (fun s ↦ by
      change (picardInput (p, q) s).2.2 ∈ aaStateDomain
      simpa only [picardInput_apply] using hdom s)
    simpa only [Function.comp_def, picardInput_apply] using hc
  rw [ContinuousMap.mkD_of_continuous hcont, evalOneCLM_apply,
    ContinuousMap.unitIntervalIntegral_apply]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le zero_le_one] at hr
  simp only [ContinuousMap.coe_mk, projIcc_of_mem zero_le_one hr]

/-- Unified smooth parametric action-angle flow `γ` and three-component bifurcation map `Φ`
around a resonant base point `p₀ = ((0, μ₁₀, μ₂₀), (resonantK k P ρ₀, β₁₀, ρ₀))`. -/
theorem exists_paramFlow_and_bifurcationMap {k : ℕ} {P : ℝ} (μ₁₀ μ₂₀ β₁₀ : ℝ) {ρ₀ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ₀ : rhoThreshold k P < ρ₀) :
    let p₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := ((0, μ₁₀, μ₂₀), (resonantK k P ρ₀, β₁₀, ρ₀))
    let q₀ : C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ) := ContinuousMap.const _ (resonantK k P ρ₀, 0, ρ₀)
    ∃ (γ : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) → C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ))
      (Φ : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) → ℝ × ℝ × ℝ)
      (U : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
      IsOpen U ∧ p₀ ∈ U ∧
      ContDiffOn ℝ (2 : ℕ∞ω) γ U ∧
      ContDiffOn ℝ (2 : ℕ∞ω) Φ U ∧
      γ p₀ = q₀ ∧
      (∀ p ∈ U,
        (∀ s : Icc (0 : ℝ) 1, γ p s ∈ aaStateDomain) ∧
        (∀ s : Icc (0 : ℝ) 1,
          γ p s = (p.2.1, 0, p.2.2.2) +
            ∫ r in (0 : ℝ)..(s : ℝ), comovingField k P r p (γ p (projIcc 0 1 zero_le_one r))) ∧
        Φ p = ((γ p ⟨1, right_mem_Icc.2 zero_le_one⟩).2.1,
          ∫ r in (0 : ℝ)..1,
            aaPertI k P p.1.2.1 p.1.2.2 p.2.2.1 r (γ p (projIcc 0 1 zero_le_one r)),
          ∫ r in (0 : ℝ)..1,
            aaPertRho k P p.1.2.1 p.1.2.2 p.2.2.1 r (γ p (projIcc 0 1 zero_le_one r)))) ∧
      (∀ p ∈ U, p.1.1 = 0 →
        (∀ s : Icc (0 : ℝ) 1,
          γ p s = (p.2.1, (s : ℝ) * aaDrift k P (p.2.1, 0, p.2.2.2), p.2.2.2)) ∧
        (Φ p).1 = aaDrift k P (p.2.1, 0, p.2.2.2) ∧
        (p.2.1 = resonantK k P p.2.2.2 → rhoThreshold k P < p.2.2.2 →
          (Φ p).2.1 = p.2.2.2⁻¹ * melnikovBar1 k P p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2 ∧
          (Φ p).2.2 = melnikovBar2 k P p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2)) ∧
      (∀ p ∈ U, Φ p = 0 →
        ∃ x : ℝ → ℝ × ℝ × ℝ,
          ODE.IsNonautPeriodicODESol (forcingPeriod P)
            (twoModeVectorField k P p.1.2.1 p.1.2.2 p.2.2.1 p.1.1) x ∧
          (∀ τ (hτ : τ ∈ Icc (0 : ℝ) (forcingPeriod P)),
            let s : Icc (0 : ℝ) 1 := ⟨τ / forcingPeriod P,
              ⟨div_nonneg hτ.1 (forcingPeriod_pos hP).le,
               (div_le_one (forcingPeriod_pos hP)).2 hτ.2⟩⟩
            let y := γ p s
            x τ = (aaTheta y.1 (P * τ + y.2.1), aaDelta y.1 (P * τ + y.2.1), y.2.2)) ∧
          x 0 = (aaTheta p.2.1 0, Real.pi / 2, p.2.2.2)) := by
  intro p₀ q₀
  have hρ_pos : 0 < ρ₀ := (rhoThreshold_pos hk hP).trans hρ₀
  let S : Set (Param × C(Icc (0 : ℝ) 1, State)) := {pq | ∀ s, pq.2 s ∈ aaStateDomain}
  have hS : IsOpen S := isOpen_picardDomain
  have hu : (p₀, q₀) ∈ S := fun _ ↦ ⟨resonantK_mem_Ioo hk hP hρ₀, hρ_pos⟩
  have hRglobal : ContDiffOn ℝ (2 : ℕ∞ω) (picardRes k P) S :=
    (contDiffOn_picardRes k P).of_le (by simp)
  have hR : ContDiffAt ℝ (2 : ℕ∞ω) (picardRes k P) (p₀, q₀) :=
    hRglobal.contDiffAt (hS.mem_nhds hu)
  have hn : (2 : ℕ∞ω) ≠ 0 := by simp
  have hinv := isInvertible_fderiv_picardRes_path μ₁₀ μ₂₀ β₁₀ hk hP hρ₀
  let γ : Param → C(Icc (0 : ℝ) 1, State) := hR.implicitFunction hn hinv
  have hRbase : picardRes k P (p₀, q₀) = 0 := picardRes_base μ₁₀ μ₂₀ β₁₀ hk hP hρ₀
  have hγeq : ∀ᶠ p in 𝓝 p₀, picardRes k P (p, γ p) = 0 := by
    filter_upwards [hR.eventually_apply_implicitFunction hn hinv] with p hp
    rw [hp, hRbase]
  obtain ⟨U₁, hU₁, hp₀U₁, hγU₁⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hRglobal hS hu hn hinv
  have hγat : ContDiffAt ℝ (2 : ℕ∞ω) γ p₀ := hγU₁.contDiffAt (hU₁.mem_nhds hp₀U₁)
  have hγbase : γ p₀ = q₀ := hR.implicitFunction_apply_self hn hinv
  have hpaths : ∀ᶠ p in 𝓝 p₀, (p, γ p) ∈ S :=
    (continuousAt_id.prodMk hγat.continuousAt).eventually
      (hS.mem_nhds (by simpa only [hγbase, id_eq] using hu))
  obtain ⟨V, hVsub, hV, hp₀V⟩ := mem_nhds_iff.mp (hγeq.and hpaths)
  let U : Set Param := U₁ ∩ V
  have hU : IsOpen U := hU₁.inter hV
  have hp₀U : p₀ ∈ U := ⟨hp₀U₁, hp₀V⟩
  have hγU : ContDiffOn ℝ (2 : ℕ∞ω) γ U := hγU₁.mono inter_subset_left
  let fI : FullInput → ℝ := fun z ↦ aaPertI k P z.2.1.1.2.1 z.2.1.1.2.2 z.2.1.2.2.1 z.1 z.2.2
  let fR : FullInput → ℝ := fun z ↦ aaPertRho k P z.2.1.1.2.1 z.2.1.1.2.2 z.2.1.2.2.1 z.1 z.2.2
  let Φ₁ : Param → ℝ := fun p ↦ evalOneMidCLM (γ p)
  let Φ₂ : Param → ℝ := fun p ↦
    evalOneCLM (ContinuousMap.unitIntervalIntegral
      (ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ fI ((s : ℝ), p, γ p s)) 0))
  let Φ₃ : Param → ℝ := fun p ↦
    evalOneCLM (ContinuousMap.unitIntervalIntegral
      (ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ fR ((s : ℝ), p, γ p s)) 0))
  let Φ : Param → ℝ × ℝ × ℝ := fun p ↦ (Φ₁ p, Φ₂ p, Φ₃ p)
  have hΦ_smooth : ContDiffOn ℝ (2 : ℕ∞ω) Φ U := fun p hp ↦ by
    have hγp : ContDiffAt ℝ (2 : ℕ∞ω) γ p := hγU.contDiffAt (hU.mem_nhds hp)
    have hdom_p : ∀ s : Icc (0 : ℝ) 1, γ p s ∈ aaStateDomain := (hVsub hp.2).2
    have h1 : ContDiffAt ℝ (2 : ℕ∞ω) Φ₁ p := evalOneMidCLM.contDiff.contDiffAt.comp p hγp
    have h2 : ContDiffAt ℝ (2 : ℕ∞ω) Φ₂ p :=
      contDiffAt_evalOne_unitInt_mkD (contDiffOn_aaPertI k P) hγp hdom_p
    have h3 : ContDiffAt ℝ (2 : ℕ∞ω) Φ₃ p :=
      contDiffAt_evalOne_unitInt_mkD (contDiffOn_aaPertRho k P) hγp hdom_p
    exact (h1.prodMk (h2.prodMk h3)).contDiffWithinAt
  have hΦ_eval : ∀ p ∈ U,
      (∀ s : Icc (0 : ℝ) 1, γ p s ∈ aaStateDomain) ∧
      (∀ s : Icc (0 : ℝ) 1,
        γ p s = (p.2.1, 0, p.2.2.2) +
          ∫ r in (0 : ℝ)..(s : ℝ), comovingField k P r p (γ p (projIcc 0 1 zero_le_one r))) ∧
      Φ p = ((γ p ⟨1, right_mem_Icc.2 zero_le_one⟩).2.1,
        ∫ r in (0 : ℝ)..1,
          aaPertI k P p.1.2.1 p.1.2.2 p.2.2.1 r (γ p (projIcc 0 1 zero_le_one r)),
        ∫ r in (0 : ℝ)..1,
          aaPertRho k P p.1.2.1 p.1.2.2 p.2.2.1 r (γ p (projIcc 0 1 zero_le_one r))) := by
    intro p hp
    have hdom_p : ∀ s : Icc (0 : ℝ) 1, γ p s ∈ aaStateDomain := (hVsub hp.2).2
    have hpic_p := (picardRes_eq_zero_iff k P p (γ p) hdom_p).mp (hVsub hp.2).1
    have h2 := evalOne_unitInt_mkD_eq (p := p) (contDiffOn_aaPertI k P).continuousOn hdom_p
    have h3 := evalOne_unitInt_mkD_eq (p := p) (contDiffOn_aaPertRho k P).continuousOn hdom_p
    exact ⟨hdom_p, hpic_p, Prod.ext rfl (Prod.ext h2 h3)⟩
  refine ⟨γ, Φ, U, hU, hp₀U, hγU, hΦ_smooth, hγbase, hΦ_eval, ?_, ?_⟩
  · intro p hp hε
    obtain ⟨-, hpic, hΦp⟩ := hΦ_eval p hp
    have hbm := bifurcationMap_zero_eps hk hP hε hpic
    exact ⟨picard_sol_zero_eps hε hpic, by rw [hΦp]; exact hbm.1,
      fun hI₀ hρ ↦ by rw [hΦp]; exact hbm.2 hI₀ hρ⟩
  · intro p hp hΦ0
    obtain ⟨hdom, hpic, hΦp⟩ := hΦ_eval p hp
    rw [hΦ0] at hΦp
    exact exists_periodic_twoMode_of_picard_and_bifurcation_zero hP hdom hpic
      (congrArg Prod.fst hΦp).symm (congrArg (fun v : State ↦ v.2.1) hΦp).symm
      (congrArg (fun v : State ↦ v.2.2) hΦp).symm

/-! ### Uniform Proximity Bounds Against the Unperturbed Resonant Orbit -/

private def aaToTwoMode (z : ℝ × State) : State :=
  (aaTheta z.2.1 (2 * Real.pi * z.1 + z.2.2.1),
   aaDelta z.2.1 (2 * Real.pi * z.1 + z.2.2.1),
   z.2.2.2)

private lemma continuousOn_aaToTwoMode :
    ContinuousOn aaToTwoMode {z : ℝ × State | z.2 ∈ aaStateDomain} := by
  intro z hz
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have harg : Continuous (fun w : ℝ × State ↦ (w.2.1, 2 * Real.pi * w.1 + w.2.2.1)) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_const.mul continuous_fst).add
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hθ : ContinuousAt (fun w : ℝ × State ↦ aaTheta w.2.1 (2 * Real.pi * w.1 + w.2.2.1)) z :=
    (contDiffOn_aaTheta.continuousOn.continuousAt (hopen.mem_nhds ⟨hz.1, mem_univ _⟩)).comp
      harg.continuousAt
  have hΔ : ContinuousAt (fun w : ℝ × State ↦ aaDelta w.2.1 (2 * Real.pi * w.1 + w.2.2.1)) z :=
    (contDiffOn_aaDelta.continuousOn.continuousAt (hopen.mem_nhds ⟨hz.1, mem_univ _⟩)).comp
      harg.continuousAt
  have hρ : ContinuousAt (fun w : ℝ × State ↦ w.2.2.2) z :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
  exact (hθ.prodMk (hΔ.prodMk hρ)).continuousWithinAt

/-- Uniform proximity of a `2π / P`-periodic orbit reconstructed from a comoving action-angle path
`q` close in `C([0, 1], ℝ³)` to the resonant base constant path. -/
theorem exists_norm_periodic_sub_unpertOrbit_lt {k : ℕ} {P ρ₀ δ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ₀ : rhoThreshold k P < ρ₀) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (q : C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ)) (x : ℝ → ℝ × ℝ × ℝ),
        ‖q - ContinuousMap.const _ (resonantK k P ρ₀, 0, ρ₀)‖ < η →
        Function.Periodic x (forcingPeriod P) →
        (∀ τ (hτ : τ ∈ Icc (0 : ℝ) (forcingPeriod P)),
          let s : Icc (0 : ℝ) 1 := ⟨τ / forcingPeriod P,
            ⟨div_nonneg hτ.1 (forcingPeriod_pos hP).le,
             (div_le_one (forcingPeriod_pos hP)).2 hτ.2⟩⟩
          let y := q s
          x τ = (aaTheta y.1 (P * τ + y.2.1), aaDelta y.1 (P * τ + y.2.1), y.2.2)) →
        ∀ τ : ℝ, ‖x τ - unpertOrbit k P ρ₀ τ‖ < δ := by
  have hT_pos : 0 < forcingPeriod P := forcingPeriod_pos hP
  have hρ_pos : 0 < ρ₀ := (rhoThreshold_pos hk hP).trans hρ₀
  let yBase : State := (resonantK k P ρ₀, 0, ρ₀)
  let q₀ : C(Icc (0 : ℝ) 1, State) := ContinuousMap.const _ yBase
  have hopen : IsOpen {z : ℝ × State | z.2 ∈ aaStateDomain} :=
    isOpen_aaStateDomain.preimage continuous_snd
  let lift : C(Icc (0 : ℝ) 1, State) → C(Icc (0 : ℝ) 1, ℝ × State) :=
    fun q ↦ ⟨fun s ↦ ((s : ℝ), q s), continuous_subtype_val.prodMk q.continuous⟩
  have hlift_cont : Continuous lift := by
    have hclm : lift = fun q ↦
        (⟨fun s : Icc (0 : ℝ) 1 ↦ ((s : ℝ), (0 : State)),
          continuous_subtype_val.prodMk continuous_const⟩ : C(Icc (0 : ℝ) 1, ℝ × State)) +
        ((ContinuousLinearMap.inr ℝ ℝ State).compLeftContinuous ℝ _) q := by
      funext q; ext s <;> simp [lift]
    rw [hclm]
    exact continuous_const.add
      ((ContinuousLinearMap.inr ℝ ℝ State).compLeftContinuous ℝ _).continuous
  let G : C(Icc (0 : ℝ) 1, State) → C(Icc (0 : ℝ) 1, State) :=
    fun q ↦ ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ aaToTwoMode (lift q s)) 0
  have hq₀_dom : ∀ s : Icc (0 : ℝ) 1, lift q₀ s ∈ {z : ℝ × State | z.2 ∈ aaStateDomain} :=
    fun _ ↦ ⟨resonantK_mem_Ioo hk hP hρ₀, hρ_pos⟩
  have hG_cont : ContinuousAt G q₀ :=
    ((ContinuousMap.contDiffAt_mkD_comp (𝕜 := ℝ) (0 : ℕ∞) hopen
      (contDiffOn_zero.2 continuousOn_aaToTwoMode) hq₀_dom 0).continuousAt).comp
      hlift_cont.continuousAt
  rw [Metric.continuousAt_iff] at hG_cont
  obtain ⟨η, hη, hη_spec⟩ := hG_cont δ hδ
  have hdom_nhds : ∀ᶠ q in 𝓝 q₀, ∀ s : Icc (0 : ℝ) 1, q s ∈ aaStateDomain := by
    filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ isOpen_aaStateDomain
      (f := q₀) (fun _ _ ↦ ⟨resonantK_mem_Ioo hk hP hρ₀, hρ_pos⟩)] with q hq s
    exact hq (mem_univ s)
  obtain ⟨η', hη', hη'_spec⟩ := Metric.eventually_nhds_iff_ball.mp hdom_nhds
  refine ⟨min η η', lt_min hη hη', fun q x hq_lt hx_per hx_eq τ ↦ ?_⟩
  have hq_dist : dist q q₀ < η := by
    simpa only [dist_eq_norm] using hq_lt.trans_le (min_le_left η η')
  have hq_dom : ∀ s : Icc (0 : ℝ) 1, q s ∈ aaStateDomain :=
    hη'_spec q (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hq_lt.trans_le (min_le_right η η'))
  have hG_lt : ‖G q - G q₀‖ < δ := by simpa only [dist_eq_norm] using hη_spec hq_dist
  have hGq_cont : Continuous (fun s : Icc (0 : ℝ) 1 ↦ aaToTwoMode (lift q s)) :=
    continuousOn_aaToTwoMode.comp_continuous (lift q).continuous (fun s ↦ hq_dom s)
  have hGq₀_cont : Continuous (fun s : Icc (0 : ℝ) 1 ↦ aaToTwoMode (lift q₀ s)) :=
    continuousOn_aaToTwoMode.comp_continuous (lift q₀).continuous hq₀_dom
  have hunpert_per : Function.Periodic (unpertOrbit k P ρ₀) (forcingPeriod P) :=
    (unpertOrbit_isNonautPeriodicODESol 0 0 0 hk hP hρ₀).1
  let m : ℤ := ⌊τ / forcingPeriod P⌋
  let τ₀ : ℝ := τ - (m : ℝ) * forcingPeriod P
  have hτ₀_mem : τ₀ ∈ Icc (0 : ℝ) (forcingPeriod P) := by
    have hfl : (m : ℝ) ≤ τ / forcingPeriod P := Int.floor_le _
    have hlt : τ / forcingPeriod P < (m : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hT_pos] at hfl
    rw [div_lt_iff₀ hT_pos] at hlt
    exact ⟨by linarith, by linarith⟩
  have hx_shift : x τ = x τ₀ := by
    simpa only [τ₀, sub_add_cancel] using hx_per.int_mul m τ₀
  have hu_shift : unpertOrbit k P ρ₀ τ = unpertOrbit k P ρ₀ τ₀ := by
    simpa only [τ₀, sub_add_cancel] using hunpert_per.int_mul m τ₀
  rw [hx_shift, hu_shift]
  let s : Icc (0 : ℝ) 1 := ⟨τ₀ / forcingPeriod P,
    ⟨div_nonneg hτ₀_mem.1 hT_pos.le, (div_le_one hT_pos).2 hτ₀_mem.2⟩⟩
  have h2pi : 2 * Real.pi * (s : ℝ) = P * τ₀ := by
    change 2 * Real.pi * (τ₀ / forcingPeriod P) = P * τ₀
    rw [forcingPeriod_def]; field_simp [hP.ne']
  have hGq_val : G q s = x τ₀ := by
    dsimp only [G]
    rw [ContinuousMap.mkD_apply_of_continuous hGq_cont, hx_eq τ₀ hτ₀_mem]
    simp only [aaToTwoMode, lift, ContinuousMap.coe_mk, h2pi, s]
  have hGq₀_val : G q₀ s = unpertOrbit k P ρ₀ τ₀ := by
    dsimp only [G]
    rw [ContinuousMap.mkD_apply_of_continuous hGq₀_cont]
    simp only [aaToTwoMode, lift, q₀, yBase, ContinuousMap.coe_mk, ContinuousMap.const_apply,
      h2pi, add_zero, unpertOrbit_def, unpertTheta_def, unpertDelta_def]
  rw [← hGq_val, ← hGq₀_val]
  exact ((G q - G q₀).norm_coe_le_norm s).trans_lt hG_lt

/-- Uniform continuity of the unperturbed resonant orbit family `ρ ↦ unpertOrbit k P ρ` over all
`τ : ℝ`. -/
theorem exists_norm_unpertOrbit_sub_lt {k : ℕ} {P ρ₀ δ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ₀ : rhoThreshold k P < ρ₀) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, |ρ - ρ₀| < η → ∀ τ : ℝ, ‖unpertOrbit k P ρ τ - unpertOrbit k P ρ₀ τ‖ < δ := by
  have hρ_pos : 0 < ρ₀ := (rhoThreshold_pos hk hP).trans hρ₀
  obtain ⟨η₁, hη₁, hprox⟩ := exists_norm_periodic_sub_unpertOrbit_lt hk hP hρ₀ hδ
  have hcont : ContinuousAt (fun ρ : ℝ ↦ (resonantK k P ρ, (0 : ℝ), ρ)) ρ₀ := by
    have hK : ContinuousAt (resonantK k P) ρ₀ := by
      have heq : resonantK k P = fun ρ ↦ 4 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 2 := by
        ext ρ; exact resonantK_def k P ρ
      rw [heq]
      exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hρ_pos.ne')
    exact hK.prodMk (continuousAt_const.prodMk continuousAt_id)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η₂, hη₂, hη₂_spec⟩ := hcont η₁ hη₁
  refine ⟨min η₂ (ρ₀ - rhoThreshold k P), lt_min hη₂ (sub_pos.2 hρ₀), fun ρ hρ τ ↦ ?_⟩
  have hρ_gt : rhoThreshold k P < ρ := by
    have hlt := (abs_lt.1 (hρ.trans_le (min_le_right _ _))).1
    linarith
  have hdist : ‖(resonantK k P ρ, (0 : ℝ), ρ) - (resonantK k P ρ₀, 0, ρ₀)‖ < η₁ := by
    simpa only [dist_eq_norm] using
      hη₂_spec (by simpa only [Real.dist_eq] using hρ.trans_le (min_le_left _ _))
  have hnorm_const :
      ‖ContinuousMap.const (Icc (0 : ℝ) 1) (resonantK k P ρ, (0 : ℝ), ρ) -
        ContinuousMap.const (Icc (0 : ℝ) 1) (resonantK k P ρ₀, 0, ρ₀)‖ < η₁ :=
    ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ ↦ le_rfl).trans_lt hdist
  exact hprox (ContinuousMap.const _ (resonantK k P ρ, 0, ρ)) (unpertOrbit k P ρ) hnorm_const
    (unpertOrbit_isNonautPeriodicODESol 0 0 0 hk hP hρ_gt).1
    (fun t _ ↦ by
      simp only [ContinuousMap.const_apply, add_zero, unpertOrbit_def, unpertTheta_def,
        unpertDelta_def])
    τ

end Papers.arxiv_2401_14227

end

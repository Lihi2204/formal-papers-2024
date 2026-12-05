module

/- Source paper attribution (adapted work):
   Adapted from Christian Offen (https://arxiv.org/abs/2407.07642); copyright (c) 2024 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2407_07642/README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, "Machine learning of discrete field theories with guaranteed convergence and
uncertainty quantification", arXiv:2407.07642, https://arxiv.org/abs/2407.07642.
Original paper copyright (c) 2024 Christian Offen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2407_07642/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discrete Lagrangian Densities, Euler–Lagrange Operators, and Normalisation

This module formalizes discrete variational calculus for field theories on temporal-spatial
meshes: three-point, four-point, and two-point (temporal) discrete Lagrangian densities, their
seven-point, nine-point, and three-point stencils, partial gradients, discrete Euler–Lagrange
(`DEL`) operators, discrete conjugate momenta (`Mm⁺`, `Mm⁻`), discrete action stationarity on
periodic meshes, temporal reduction `L_{d,Δx}`, gauge equivalence, discrete divergences
(null-Lagrangians), alternative Lagrangians, and gauge-normalisation theorems.

## Main declarations

* Stencils and projections: `FieldVec`, `TwoPtDomain`, `ThreePtDomain`, `FourPtDomain`,
  `TemporalStencil`, `SevenPtStencil`, `NinePtStencil`, `prMinusTemp`, `prPlusTemp`,
  `pr7Pt1`, `pr7Pt2`, `pr7Pt3`, `pr9Pt1`, `pr9Pt2`, `pr9Pt3`, `pr9Pt4`,
  `embed3To4`, `nineToSeven`.
* Partial gradients and dual extractors: `grad2Pt1`, `grad2Pt2`, `grad3Pt1`, `grad3Pt2`,
  `grad3Pt3`, `grad4Pt1`, `grad4Pt2`, `grad4Pt3`, `grad4Pt4`,
  `dualToGrad2Pt1`, `dualToGrad2Pt2`, `dualToGrad3Pt1`, `dualToGrad3Pt2`, `dualToGrad3Pt3`.
* Discrete Euler–Lagrange operators and momenta: `delTemporal`, `del3Pt`, `del4Pt`,
  `mmPlus4Pt`, `mmMinus4Pt`, `mmPlus3Pt`, `mmMinus3Pt`, momentum-matching identities, and
  embedding compatibility (`del4Pt_embed3To4`, `mmPlus4Pt_embed3To4`, `mmMinus4Pt_embed3To4`).
* Periodic discrete action and temporal reduction: `discreteAction3Pt`, `discreteAction4Pt`,
  `meshStencil7`, `meshStencil9`, `gradient_discreteAction3Pt`, `gradient_discreteAction4Pt`,
  `temporalLagrangian4Pt`, `gradient_temporalLagrangian4Pt_second`,
  `neg_gradient_temporalLagrangian4Pt_first`.
* Ambiguity and normalisation: `IsGaugeEquiv3Pt`, `IsGaugeEquiv4Pt`, `IsAlternativeLagrangian3Pt`,
  `IsAlternativeLagrangian4Pt`, `discreteDiv3Pt`, `discreteDiv4Pt`,
  `del3Pt_discreteDiv3Pt`, `del4Pt_discreteDiv4Pt`,
  `exists_gaugeEquiv_normalise4Pt_mmMinus`, `exists_gaugeEquiv_normalise4Pt_mmPlus`,
  `exists_gaugeEquiv_normalise3Pt_mmMinus`, `exists_gaugeEquiv_normalise3Pt_mmPlus`,
  `exists_gaugeEquiv_normalise3Pt_at`, and non-vacuity witnesses for `d = 2`.

## Source correspondence

* `Introduction.tex`: `eq:SdExample`, `eq:7PtStencil`, `eq:9PtStencil`.
* `review_Lagrangian_dynamics.tex`: `eq:7PtDEL`, `eq:9PtDEL`, `eq:DELGeneral`,
  `eq:GaugeEqDefDEL`, `eq:MmDef`, `eq:LdDX`, `prop:normaliseLd` and its `Mm⁺` remark.
* `Experiment_DiscreteWave.tex`: `eq:DELLdx`.
* `ConvergenceAnalysis.tex`: projections `pr_1, pr_2, pr_3` and single-point normalisation
  remark for `eq:NormalisationThmLd3Pt`.
* `Appendix.tex`: `pr_-, pr_+` for `thm:ConvergenceThmLdTemporal`.

## Formalization Notes

* In `review_Lagrangian_dynamics.tex` (lines 112 and 137), the displayed nine-point stencil tuple
  omits `u⁺₊` and `u⁻₋`; line 30 of `review_Lagrangian_dynamics.tex` and line 46 of
  `ml_method.tex` give all nine components `(u, u⁺, u₊, u⁺₊, u⁻, u⁻₊, u₋, u⁺₋, u⁻₋)`.
* In the proof of `prop:normaliseLd` (`review_Lagrangian_dynamics.tex` line 148), `(p_b^\circ -
  p_b)(u^+ - u)` is written without an inner product; here `inner ℝ (p₀ - p_b) (u⁺ - u)` is used.
-/

@[expose] public section

namespace Papers.arxiv_2407_07642

open InnerProductSpace

/-! ### Carriers, Stencils, and Projections -/

/-- A `d`-dimensional Euclidean field value `ℝ^d` equipped with its standard inner product. -/
abbrev FieldVec (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Domain of a two-point (temporal) discrete Lagrangian density `L_d(u, u⁺)`. -/
abbrev TwoPtDomain (d : ℕ) := FieldVec d × FieldVec d
/-- Domain of a three-point discrete Lagrangian density `L_d(u, u⁺, u₊)`. -/
abbrev ThreePtDomain (d : ℕ) := FieldVec d × FieldVec d × FieldVec d
/-- Domain of a four-point discrete Lagrangian density `L_d(u, u⁺, u₊, u⁺₊)`. -/
abbrev FourPtDomain (d : ℕ) := FieldVec d × FieldVec d × FieldVec d × FieldVec d
/-- Temporal three-point stencil `(u⁻, u, u⁺)` indexed by `0: u⁻, 1: u, 2: u⁺`. -/
abbrev TemporalStencil (d : ℕ) := Fin 3 → FieldVec d
/-- Seven-point stencil `(u, u⁺, u₊, u⁻, u⁻₊, u₋, u⁺₋)` for a three-point Lagrangian. -/
abbrev SevenPtStencil (d : ℕ) := Fin 7 → FieldVec d
/-- Nine-point stencil `(u, u⁺, u₊, u⁺₊, u⁻, u⁻₊, u₋, u⁺₋, u⁻₋)` for a four-point Lagrangian. -/
abbrev NinePtStencil (d : ℕ) := Fin 9 → FieldVec d

section Projections
variable {d : ℕ}

/-- Projection `pr₋(u⁻, u, u⁺) = (u⁻, u)` from a temporal stencil. -/
def prMinusTemp (s : TemporalStencil d) : TwoPtDomain d := (s 0, s 1)
/-- Projection `pr₊(u⁻, u, u⁺) = (u, u^+)` from a temporal stencil. -/
def prPlusTemp (s : TemporalStencil d) : TwoPtDomain d := (s 1, s 2)
theorem prMinusTemp_def (s : TemporalStencil d) : prMinusTemp s = (s 0, s 1) := rfl
theorem prPlusTemp_def (s : TemporalStencil d) : prPlusTemp s = (s 1, s 2) := rfl
@[simp, grind =] theorem prMinusTemp_fst (s : TemporalStencil d) : (prMinusTemp s).1 = s 0 := rfl
@[simp, grind =] theorem prMinusTemp_snd (s : TemporalStencil d) : (prMinusTemp s).2 = s 1 := rfl
@[simp, grind =] theorem prPlusTemp_fst (s : TemporalStencil d) : (prPlusTemp s).1 = s 1 := rfl
@[simp, grind =] theorem prPlusTemp_snd (s : TemporalStencil d) : (prPlusTemp s).2 = s 2 := rfl
/-- Continuity of `prMinusTemp`. -/
@[fun_prop] theorem continuous_prMinusTemp : Continuous (prMinusTemp (d := d)) :=
  (continuous_apply 0).prodMk (continuous_apply 1)
/-- Continuity of `prPlusTemp`. -/
@[fun_prop] theorem continuous_prPlusTemp : Continuous (prPlusTemp (d := d)) :=
  (continuous_apply 1).prodMk (continuous_apply 2)

/-- Projection `pr₁(s) = (u, u⁺, u₊)` from a seven-point stencil. -/
def pr7Pt1 (s : SevenPtStencil d) : ThreePtDomain d := (s 0, s 1, s 2)
/-- Projection `pr₂(s) = (u⁻, u, u⁻₊)` from a seven-point stencil. -/
def pr7Pt2 (s : SevenPtStencil d) : ThreePtDomain d := (s 3, s 0, s 4)
/-- Projection `pr₃(s) = (u₋, u⁺₋, u)` from a seven-point stencil. -/
def pr7Pt3 (s : SevenPtStencil d) : ThreePtDomain d := (s 5, s 6, s 0)
theorem pr7Pt1_def (s : SevenPtStencil d) : pr7Pt1 s = (s 0, s 1, s 2) := rfl
theorem pr7Pt2_def (s : SevenPtStencil d) : pr7Pt2 s = (s 3, s 0, s 4) := rfl
theorem pr7Pt3_def (s : SevenPtStencil d) : pr7Pt3 s = (s 5, s 6, s 0) := rfl
@[simp, grind =] theorem pr7Pt1_fst (s : SevenPtStencil d) : (pr7Pt1 s).1 = s 0 := rfl
@[simp, grind =] theorem pr7Pt1_snd_fst (s : SevenPtStencil d) : (pr7Pt1 s).2.1 = s 1 := rfl
@[simp, grind =] theorem pr7Pt1_snd_snd (s : SevenPtStencil d) : (pr7Pt1 s).2.2 = s 2 := rfl
@[simp, grind =] theorem pr7Pt2_fst (s : SevenPtStencil d) : (pr7Pt2 s).1 = s 3 := rfl
@[simp, grind =] theorem pr7Pt2_snd_fst (s : SevenPtStencil d) : (pr7Pt2 s).2.1 = s 0 := rfl
@[simp, grind =] theorem pr7Pt2_snd_snd (s : SevenPtStencil d) : (pr7Pt2 s).2.2 = s 4 := rfl
@[simp, grind =] theorem pr7Pt3_fst (s : SevenPtStencil d) : (pr7Pt3 s).1 = s 5 := rfl
@[simp, grind =] theorem pr7Pt3_snd_fst (s : SevenPtStencil d) : (pr7Pt3 s).2.1 = s 6 := rfl
@[simp, grind =] theorem pr7Pt3_snd_snd (s : SevenPtStencil d) : (pr7Pt3 s).2.2 = s 0 := rfl
/-- Continuity of `pr7Pt1`. -/
@[fun_prop] theorem continuous_pr7Pt1 : Continuous (pr7Pt1 (d := d)) :=
  (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
/-- Continuity of `pr7Pt2`. -/
@[fun_prop] theorem continuous_pr7Pt2 : Continuous (pr7Pt2 (d := d)) :=
  (continuous_apply 3).prodMk ((continuous_apply 0).prodMk (continuous_apply 4))
/-- Continuity of `pr7Pt3`. -/
@[fun_prop] theorem continuous_pr7Pt3 : Continuous (pr7Pt3 (d := d)) :=
  (continuous_apply 5).prodMk ((continuous_apply 6).prodMk (continuous_apply 0))

/-- Projection `pr₁(s) = (u, u⁺, u₊, u⁺₊)` from a nine-point stencil. -/
def pr9Pt1 (s : NinePtStencil d) : FourPtDomain d := (s 0, s 1, s 2, s 3)
/-- Projection `pr₂(s) = (u⁻, u, u⁻₊, u₊)` from a nine-point stencil. -/
def pr9Pt2 (s : NinePtStencil d) : FourPtDomain d := (s 4, s 0, s 5, s 2)
/-- Projection `pr₃(s) = (u₋, u⁺₋, u, u⁺)` from a nine-point stencil. -/
def pr9Pt3 (s : NinePtStencil d) : FourPtDomain d := (s 6, s 7, s 0, s 1)
/-- Projection `pr₄(s) = (u⁻₋, u₋, u⁻, u)` from a nine-point stencil. -/
def pr9Pt4 (s : NinePtStencil d) : FourPtDomain d := (s 8, s 6, s 4, s 0)
theorem pr9Pt1_def (s : NinePtStencil d) : pr9Pt1 s = (s 0, s 1, s 2, s 3) := rfl
theorem pr9Pt2_def (s : NinePtStencil d) : pr9Pt2 s = (s 4, s 0, s 5, s 2) := rfl
theorem pr9Pt3_def (s : NinePtStencil d) : pr9Pt3 s = (s 6, s 7, s 0, s 1) := rfl
theorem pr9Pt4_def (s : NinePtStencil d) : pr9Pt4 s = (s 8, s 6, s 4, s 0) := rfl
@[simp, grind =] theorem pr9Pt1_fst (s : NinePtStencil d) : (pr9Pt1 s).1 = s 0 := rfl
@[simp, grind =] theorem pr9Pt1_snd_fst (s : NinePtStencil d) : (pr9Pt1 s).2.1 = s 1 := rfl
@[simp, grind =] theorem pr9Pt1_snd_snd_fst (s : NinePtStencil d) : (pr9Pt1 s).2.2.1 = s 2 := rfl
@[simp, grind =] theorem pr9Pt1_snd_snd_snd (s : NinePtStencil d) : (pr9Pt1 s).2.2.2 = s 3 := rfl
@[simp, grind =] theorem pr9Pt2_fst (s : NinePtStencil d) : (pr9Pt2 s).1 = s 4 := rfl
@[simp, grind =] theorem pr9Pt2_snd_fst (s : NinePtStencil d) : (pr9Pt2 s).2.1 = s 0 := rfl
@[simp, grind =] theorem pr9Pt2_snd_snd_fst (s : NinePtStencil d) : (pr9Pt2 s).2.2.1 = s 5 := rfl
@[simp, grind =] theorem pr9Pt2_snd_snd_snd (s : NinePtStencil d) : (pr9Pt2 s).2.2.2 = s 2 := rfl
@[simp, grind =] theorem pr9Pt3_fst (s : NinePtStencil d) : (pr9Pt3 s).1 = s 6 := rfl
@[simp, grind =] theorem pr9Pt3_snd_fst (s : NinePtStencil d) : (pr9Pt3 s).2.1 = s 7 := rfl
@[simp, grind =] theorem pr9Pt3_snd_snd_fst (s : NinePtStencil d) : (pr9Pt3 s).2.2.1 = s 0 := rfl
@[simp, grind =] theorem pr9Pt3_snd_snd_snd (s : NinePtStencil d) : (pr9Pt3 s).2.2.2 = s 1 := rfl
@[simp, grind =] theorem pr9Pt4_fst (s : NinePtStencil d) : (pr9Pt4 s).1 = s 8 := rfl
@[simp, grind =] theorem pr9Pt4_snd_fst (s : NinePtStencil d) : (pr9Pt4 s).2.1 = s 6 := rfl
@[simp, grind =] theorem pr9Pt4_snd_snd_fst (s : NinePtStencil d) : (pr9Pt4 s).2.2.1 = s 4 := rfl
@[simp, grind =] theorem pr9Pt4_snd_snd_snd (s : NinePtStencil d) : (pr9Pt4 s).2.2.2 = s 0 := rfl
/-- Continuity of `pr9Pt1`. -/
@[fun_prop] theorem continuous_pr9Pt1 : Continuous (pr9Pt1 (d := d)) :=
  (continuous_apply 0).prodMk ((continuous_apply 1).prodMk
    ((continuous_apply 2).prodMk (continuous_apply 3)))
/-- Continuity of `pr9Pt2`. -/
@[fun_prop] theorem continuous_pr9Pt2 : Continuous (pr9Pt2 (d := d)) :=
  (continuous_apply 4).prodMk ((continuous_apply 0).prodMk
    ((continuous_apply 5).prodMk (continuous_apply 2)))
/-- Continuity of `pr9Pt3`. -/
@[fun_prop] theorem continuous_pr9Pt3 : Continuous (pr9Pt3 (d := d)) :=
  (continuous_apply 6).prodMk ((continuous_apply 7).prodMk
    ((continuous_apply 0).prodMk (continuous_apply 1)))
/-- Continuity of `pr9Pt4`. -/
@[fun_prop] theorem continuous_pr9Pt4 : Continuous (pr9Pt4 (d := d)) :=
  (continuous_apply 8).prodMk ((continuous_apply 6).prodMk
    ((continuous_apply 4).prodMk (continuous_apply 0)))

/-- Embed a three-point discrete Lagrangian into a four-point discrete Lagrangian with trivial
dependence on the fourth argument `u⁺₊`. -/
def embed3To4 (L : ThreePtDomain d → ℝ) : FourPtDomain d → ℝ := fun p ↦ L (p.1, p.2.1, p.2.2.1)
theorem embed3To4_def (L : ThreePtDomain d → ℝ) (p : FourPtDomain d) :
    embed3To4 L p = L (p.1, p.2.1, p.2.2.1) := rfl
@[simp, grind =] theorem embed3To4_apply (L : ThreePtDomain d → ℝ) (a b c e : FieldVec d) :
    embed3To4 L (a, b, c, e) = L (a, b, c) := rfl
/-- Forget the diagonal corner values `u⁺₊` (index 3) and `u⁻₋` (index 8) of a nine-point stencil
to obtain the corresponding seven-point stencil `(u, u⁺, u₊, u⁻, u⁻₊, u₋, u⁺₋)`. -/
def nineToSeven (s : NinePtStencil d) : SevenPtStencil d := ![s 0, s 1, s 2, s 4, s 5, s 6, s 7]
theorem nineToSeven_def (s : NinePtStencil d) :
    nineToSeven s = ![s 0, s 1, s 2, s 4, s 5, s 6, s 7] := rfl
@[simp, grind =] theorem nineToSeven_0 (s : NinePtStencil d) : nineToSeven s 0 = s 0 := rfl
@[simp, grind =] theorem nineToSeven_1 (s : NinePtStencil d) : nineToSeven s 1 = s 1 := rfl
@[simp, grind =] theorem nineToSeven_2 (s : NinePtStencil d) : nineToSeven s 2 = s 2 := rfl
@[simp, grind =] theorem nineToSeven_3 (s : NinePtStencil d) : nineToSeven s 3 = s 4 := rfl
@[simp, grind =] theorem nineToSeven_4 (s : NinePtStencil d) : nineToSeven s 4 = s 5 := rfl
@[simp, grind =] theorem nineToSeven_5 (s : NinePtStencil d) : nineToSeven s 5 = s 6 := rfl
@[simp, grind =] theorem nineToSeven_6 (s : NinePtStencil d) : nineToSeven s 6 = s 7 := rfl
/-- Continuity of `nineToSeven`. -/
@[fun_prop] theorem continuous_nineToSeven : Continuous (nineToSeven (d := d)) := by
  refine continuous_pi fun i ↦ ?_; fin_cases i <;> exact continuous_apply _

end Projections

/-! ### Partial Gradients and Continuous-Dual Extraction Maps -/

section PartialGradients
variable {d : ℕ}

/-- First partial gradient `∇₁ L` of a two-point discrete Lagrangian `L(a, b)`. -/
noncomputable def grad2Pt1 (L : TwoPtDomain d → ℝ) (p : TwoPtDomain d) : FieldVec d :=
  gradient (fun x ↦ L (x, p.2)) p.1
/-- Second partial gradient `∇₂ L` of a two-point discrete Lagrangian `L(a, b)`. -/
noncomputable def grad2Pt2 (L : TwoPtDomain d → ℝ) (p : TwoPtDomain d) : FieldVec d :=
  gradient (fun x ↦ L (p.1, x)) p.2
/-- First partial gradient `∇₁ L` of a three-point discrete Lagrangian `L(a, b, c)`. -/
noncomputable def grad3Pt1 (L : ThreePtDomain d → ℝ) (p : ThreePtDomain d) : FieldVec d :=
  gradient (fun x ↦ L (x, p.2.1, p.2.2)) p.1
/-- Second partial gradient `∇₂ L` of a three-point discrete Lagrangian `L(a, b, c)`. -/
noncomputable def grad3Pt2 (L : ThreePtDomain d → ℝ) (p : ThreePtDomain d) : FieldVec d :=
  gradient (fun x ↦ L (p.1, x, p.2.2)) p.2.1
/-- Third partial gradient `∇₃ L` of a three-point discrete Lagrangian `L(a, b, c)`. -/
noncomputable def grad3Pt3 (L : ThreePtDomain d → ℝ) (p : ThreePtDomain d) : FieldVec d :=
  gradient (fun x ↦ L (p.1, p.2.1, x)) p.2.2
/-- First partial gradient `∇₁ L` of a four-point discrete Lagrangian `L(a, b, c, e)`. -/
noncomputable def grad4Pt1 (L : FourPtDomain d → ℝ) (p : FourPtDomain d) : FieldVec d :=
  gradient (fun x ↦ L (x, p.2.1, p.2.2.1, p.2.2.2)) p.1
/-- Second partial gradient `∇₂ L` of a four-point discrete Lagrangian `L(a, b, c, e)`. -/
noncomputable def grad4Pt2 (L : FourPtDomain d → ℝ) (p : FourPtDomain d) : FieldVec d :=
  gradient (fun x ↦ L (p.1, x, p.2.2.1, p.2.2.2)) p.2.1
/-- Third partial gradient `∇₃ L` of a four-point discrete Lagrangian `L(a, b, c, e)`. -/
noncomputable def grad4Pt3 (L : FourPtDomain d → ℝ) (p : FourPtDomain d) : FieldVec d :=
  gradient (fun x ↦ L (p.1, p.2.1, x, p.2.2.2)) p.2.2.1
/-- Fourth partial gradient `∇₄ L` of a four-point discrete Lagrangian `L(a, b, c, e)`. -/
noncomputable def grad4Pt4 (L : FourPtDomain d → ℝ) (p : FourPtDomain d) : FieldVec d :=
  gradient (fun x ↦ L (p.1, p.2.1, p.2.2.1, x)) p.2.2.2

theorem grad2Pt1_def (L : TwoPtDomain d → ℝ) (p : TwoPtDomain d) :
    grad2Pt1 L p = gradient (fun x ↦ L (x, p.2)) p.1 := rfl
theorem grad2Pt2_def (L : TwoPtDomain d → ℝ) (p : TwoPtDomain d) :
    grad2Pt2 L p = gradient (fun x ↦ L (p.1, x)) p.2 := rfl
theorem grad3Pt1_def (L : ThreePtDomain d → ℝ) (p : ThreePtDomain d) :
    grad3Pt1 L p = gradient (fun x ↦ L (x, p.2.1, p.2.2)) p.1 := rfl
theorem grad3Pt2_def (L : ThreePtDomain d → ℝ) (p : ThreePtDomain d) :
    grad3Pt2 L p = gradient (fun x ↦ L (p.1, x, p.2.2)) p.2.1 := rfl
theorem grad3Pt3_def (L : ThreePtDomain d → ℝ) (p : ThreePtDomain d) :
    grad3Pt3 L p = gradient (fun x ↦ L (p.1, p.2.1, x)) p.2.2 := rfl
theorem grad4Pt1_def (L : FourPtDomain d → ℝ) (p : FourPtDomain d) :
    grad4Pt1 L p = gradient (fun x ↦ L (x, p.2.1, p.2.2.1, p.2.2.2)) p.1 := rfl
theorem grad4Pt2_def (L : FourPtDomain d → ℝ) (p : FourPtDomain d) :
    grad4Pt2 L p = gradient (fun x ↦ L (p.1, x, p.2.2.1, p.2.2.2)) p.2.1 := rfl
theorem grad4Pt3_def (L : FourPtDomain d → ℝ) (p : FourPtDomain d) :
    grad4Pt3 L p = gradient (fun x ↦ L (p.1, p.2.1, x, p.2.2.2)) p.2.2.1 := rfl
theorem grad4Pt4_def (L : FourPtDomain d → ℝ) (p : FourPtDomain d) :
    grad4Pt4 L p = gradient (fun x ↦ L (p.1, p.2.1, p.2.2.1, x)) p.2.2.2 := rfl

/-- Canonical first-factor inclusion `v ↦ (v, 0)` into `TwoPtDomain d`. -/
def inl2 (d : ℕ) : FieldVec d →L[ℝ] TwoPtDomain d :=
  ContinuousLinearMap.inl ℝ (FieldVec d) (FieldVec d)
/-- Canonical second-factor inclusion `v ↦ (0, v)` into `TwoPtDomain d`. -/
def inr2 (d : ℕ) : FieldVec d →L[ℝ] TwoPtDomain d :=
  ContinuousLinearMap.inr ℝ (FieldVec d) (FieldVec d)
/-- Canonical first-factor inclusion `v ↦ (v, 0, 0)` into `ThreePtDomain d`. -/
def inj3Pt1 (d : ℕ) : FieldVec d →L[ℝ] ThreePtDomain d :=
  ContinuousLinearMap.inl ℝ (FieldVec d) (FieldVec d × FieldVec d)
/-- Canonical second-factor inclusion `v ↦ (0, v, 0)` into `ThreePtDomain d`. -/
def inj3Pt2 (d : ℕ) : FieldVec d →L[ℝ] ThreePtDomain d :=
  (ContinuousLinearMap.inr ℝ (FieldVec d) (FieldVec d × FieldVec d)).comp (inl2 d)
/-- Canonical third-factor inclusion `v ↦ (0, 0, v)` into `ThreePtDomain d`. -/
def inj3Pt3 (d : ℕ) : FieldVec d →L[ℝ] ThreePtDomain d :=
  (ContinuousLinearMap.inr ℝ (FieldVec d) (FieldVec d × FieldVec d)).comp (inr2 d)

private def inj4Pt1 (d : ℕ) : FieldVec d →L[ℝ] FourPtDomain d :=
  ContinuousLinearMap.inl ℝ (FieldVec d) (ThreePtDomain d)
private def inj4Pt2 (d : ℕ) : FieldVec d →L[ℝ] FourPtDomain d :=
  (ContinuousLinearMap.inr ℝ (FieldVec d) (ThreePtDomain d)).comp (inj3Pt1 d)
private def inj4Pt3 (d : ℕ) : FieldVec d →L[ℝ] FourPtDomain d :=
  (ContinuousLinearMap.inr ℝ (FieldVec d) (ThreePtDomain d)).comp (inj3Pt2 d)
private def inj4Pt4 (d : ℕ) : FieldVec d →L[ℝ] FourPtDomain d :=
  (ContinuousLinearMap.inr ℝ (FieldVec d) (ThreePtDomain d)).comp (inj3Pt3 d)

/-- Extract the component gradient associated with a linear embedding `ι : FieldVec d →L[ℝ] E`
from any continuous linear functional on `E`. -/
noncomputable def dualToGradOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : FieldVec d →L[ℝ] E) : StrongDual ℝ E →L[ℝ] FieldVec d :=
  ((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (FieldVec d) E ℝ).flip ι)

private lemma norm_dualToGradOf_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : FieldVec d →L[ℝ] E) (hι : ∀ v, ‖ι v‖ ≤ ‖v‖) : ‖dualToGradOf ι‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  simp only [dualToGradOf, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.norm_map, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun v ↦
    (φ.le_opNorm (ι v)).trans (mul_le_mul_of_nonneg_left (hι v) (norm_nonneg φ))

private lemma norm_le_of_dual_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : StrongDual ℝ E →L[ℝ] FieldVec d) (hT : ‖T‖ ≤ 1) (φ : StrongDual ℝ E) :
    ‖T φ‖ ≤ ‖φ‖ := (T.le_opNorm φ).trans (mul_le_of_le_one_left (norm_nonneg φ) hT)

/-- Continuous linear extraction of the first partial gradient on `TwoPtDomain d`. -/
noncomputable def dualToGrad2Pt1 (d : ℕ) : StrongDual ℝ (TwoPtDomain d) →L[ℝ] FieldVec d :=
  dualToGradOf (inl2 d)
/-- Continuous linear extraction of the second partial gradient on `TwoPtDomain d`. -/
noncomputable def dualToGrad2Pt2 (d : ℕ) : StrongDual ℝ (TwoPtDomain d) →L[ℝ] FieldVec d :=
  dualToGradOf (inr2 d)
/-- Continuous linear extraction of the first partial gradient on `ThreePtDomain d`. -/
noncomputable def dualToGrad3Pt1 (d : ℕ) : StrongDual ℝ (ThreePtDomain d) →L[ℝ] FieldVec d :=
  dualToGradOf (inj3Pt1 d)
/-- Continuous linear extraction of the second partial gradient on `ThreePtDomain d`. -/
noncomputable def dualToGrad3Pt2 (d : ℕ) : StrongDual ℝ (ThreePtDomain d) →L[ℝ] FieldVec d :=
  dualToGradOf (inj3Pt2 d)
/-- Continuous linear extraction of the third partial gradient on `ThreePtDomain d`. -/
noncomputable def dualToGrad3Pt3 (d : ℕ) : StrongDual ℝ (ThreePtDomain d) →L[ℝ] FieldVec d :=
  dualToGradOf (inj3Pt3 d)

@[simp, grind =] theorem inner_dualToGrad2Pt1 (φ : StrongDual ℝ (TwoPtDomain d)) (v : FieldVec d) :
    inner ℝ (dualToGrad2Pt1 d φ) v = φ (v, 0) := by simp [dualToGrad2Pt1, dualToGradOf, inl2]
@[simp, grind =] theorem inner_dualToGrad2Pt2 (φ : StrongDual ℝ (TwoPtDomain d)) (v : FieldVec d) :
    inner ℝ (dualToGrad2Pt2 d φ) v = φ (0, v) := by simp [dualToGrad2Pt2, dualToGradOf, inr2]
@[simp, grind =] theorem inner_dualToGrad3Pt1 (φ : StrongDual ℝ (ThreePtDomain d))
    (v : FieldVec d) : inner ℝ (dualToGrad3Pt1 d φ) v = φ (v, 0, 0) := by
  simp [dualToGrad3Pt1, dualToGradOf, inj3Pt1]; rfl
@[simp, grind =] theorem inner_dualToGrad3Pt2 (φ : StrongDual ℝ (ThreePtDomain d))
    (v : FieldVec d) : inner ℝ (dualToGrad3Pt2 d φ) v = φ (0, v, 0) := by
  simp [dualToGrad3Pt2, dualToGradOf, inj3Pt2, inl2]
@[simp, grind =] theorem inner_dualToGrad3Pt3 (φ : StrongDual ℝ (ThreePtDomain d))
    (v : FieldVec d) : inner ℝ (dualToGrad3Pt3 d φ) v = φ (0, 0, v) := by
  simp [dualToGrad3Pt3, dualToGradOf, inj3Pt3, inr2]

/-- Operator norm bound `‖dualToGrad2Pt1 d‖ ≤ 1`. -/
theorem norm_dualToGrad2Pt1_le : ‖dualToGrad2Pt1 d‖ ≤ 1 :=
  norm_dualToGradOf_le (inl2 d) fun v ↦ by simp [inl2, Prod.norm_def]
/-- Operator norm bound `‖dualToGrad2Pt2 d‖ ≤ 1`. -/
theorem norm_dualToGrad2Pt2_le : ‖dualToGrad2Pt2 d‖ ≤ 1 :=
  norm_dualToGradOf_le (inr2 d) fun v ↦ by simp [inr2, Prod.norm_def]
/-- Operator norm bound `‖dualToGrad3Pt1 d‖ ≤ 1`. -/
theorem norm_dualToGrad3Pt1_le : ‖dualToGrad3Pt1 d‖ ≤ 1 :=
  norm_dualToGradOf_le (inj3Pt1 d) fun v ↦ by simp [inj3Pt1, Prod.norm_def]
/-- Operator norm bound `‖dualToGrad3Pt2 d‖ ≤ 1`. -/
theorem norm_dualToGrad3Pt2_le : ‖dualToGrad3Pt2 d‖ ≤ 1 :=
  norm_dualToGradOf_le (inj3Pt2 d) fun v ↦ by simp [inj3Pt2, inl2, Prod.norm_def]
/-- Operator norm bound `‖dualToGrad3Pt3 d‖ ≤ 1`. -/
theorem norm_dualToGrad3Pt3_le : ‖dualToGrad3Pt3 d‖ ≤ 1 :=
  norm_dualToGradOf_le (inj3Pt3 d) fun v ↦ by simp [inj3Pt3, inr2, Prod.norm_def]

private lemma hasFDerivAt_comp_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {p : E} {a : FieldVec d} {s : FieldVec d → E} {ι : FieldVec d →L[ℝ] E}
    (hL : DifferentiableAt ℝ L p) (hs_eq : s a = p) (hs : HasFDerivAt s ι a) :
    HasFDerivAt (fun x ↦ L (s x)) ((fderiv ℝ L p).comp ι) a := by
  have h1 : HasFDerivAt L (fderiv ℝ L p) (s a) := by rw [hs_eq]; exact hL.hasFDerivAt
  exact h1.comp a hs

private lemma gradient_comp_slice_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {p : E} {a : FieldVec d} {s : FieldVec d → E} {ι : FieldVec d →L[ℝ] E}
    (hL : DifferentiableAt ℝ L p) (hs_eq : s a = p) (hs : HasFDerivAt s ι a) :
    gradient (fun x ↦ L (s x)) a = (toDual ℝ (FieldVec d)).symm ((fderiv ℝ L p).comp ι) := by
  rw [gradient, (hasFDerivAt_comp_slice hL hs_eq hs).fderiv]

private lemma inner_gradient_comp_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {p : E} {a : FieldVec d} {s : FieldVec d → E} {ι : FieldVec d →L[ℝ] E}
    (hL : DifferentiableAt ℝ L p) (hs_eq : s a = p) (hs : HasFDerivAt s ι a) (v : FieldVec d) :
    inner ℝ (gradient (fun x ↦ L (s x)) a) v = fderiv ℝ L p (ι v) := by
  rw [gradient_comp_slice_eq hL hs_eq hs, toDual_symm_apply, ContinuousLinearMap.comp_apply]

private lemma hasFDerivAt_slice1_2 (p : TwoPtDomain d) :
    HasFDerivAt (fun x ↦ (x, p.2)) (inl2 d) p.1 :=
  (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
private lemma hasFDerivAt_slice2_2 (p : TwoPtDomain d) :
    HasFDerivAt (fun x ↦ (p.1, x)) (inr2 d) p.2 :=
  (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
private lemma hasFDerivAt_slice1_3 (p : ThreePtDomain d) :
    HasFDerivAt (fun x ↦ (x, p.2.1, p.2.2)) (inj3Pt1 d) p.1 :=
  (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const (p.2.1, p.2.2) p.1)
private lemma hasFDerivAt_slice2_3 (p : ThreePtDomain d) :
    HasFDerivAt (fun x ↦ (p.1, x, p.2.2)) (inj3Pt2 d) p.2.1 := by
  convert (hasFDerivAt_const p.1 p.2.1).prodMk (hasFDerivAt_slice1_2 p.2) using 1
  ext v <;> simp [inj3Pt2, inl2]
private lemma hasFDerivAt_slice3_3 (p : ThreePtDomain d) :
    HasFDerivAt (fun x ↦ (p.1, p.2.1, x)) (inj3Pt3 d) p.2.2 := by
  convert (hasFDerivAt_const p.1 p.2.2).prodMk (hasFDerivAt_slice2_2 p.2) using 1
  ext v <;> simp [inj3Pt3, inr2]
private lemma hasFDerivAt_slice1_4 (p : FourPtDomain d) :
    HasFDerivAt (fun x ↦ (x, p.2.1, p.2.2.1, p.2.2.2)) (inj4Pt1 d) p.1 :=
  (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const (p.2.1, p.2.2.1, p.2.2.2) p.1)
private lemma hasFDerivAt_slice2_4 (p : FourPtDomain d) :
    HasFDerivAt (fun x ↦ (p.1, x, p.2.2.1, p.2.2.2)) (inj4Pt2 d) p.2.1 := by
  convert (hasFDerivAt_const p.1 p.2.1).prodMk (hasFDerivAt_slice1_3 p.2) using 1
  ext v <;> simp [inj4Pt2, inj3Pt1]
private lemma hasFDerivAt_slice3_4 (p : FourPtDomain d) :
    HasFDerivAt (fun x ↦ (p.1, p.2.1, x, p.2.2.2)) (inj4Pt3 d) p.2.2.1 := by
  convert (hasFDerivAt_const p.1 p.2.2.1).prodMk (hasFDerivAt_slice2_3 p.2) using 1
  ext v <;> simp [inj4Pt3, inj3Pt2, inl2]
private lemma hasFDerivAt_slice4_4 (p : FourPtDomain d) :
    HasFDerivAt (fun x ↦ (p.1, p.2.1, p.2.2.1, x)) (inj4Pt4 d) p.2.2.2 := by
  convert (hasFDerivAt_const p.1 p.2.2.2).prodMk (hasFDerivAt_slice3_3 p.2) using 1
  ext v <;> simp [inj4Pt4, inj3Pt3, inr2]

private lemma gradient_add_at {f g : FieldVec d → ℝ} {x : FieldVec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x := by
  simp only [gradient, fderiv_fun_add hf hg, map_add]
private lemma gradient_sub_at {f g : FieldVec d → ℝ} {x : FieldVec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x := by
  simp only [gradient, fderiv_fun_sub hf hg, map_sub]
private lemma gradient_smul_at {f : FieldVec d → ℝ} {x : FieldVec d} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) : gradient (fun y ↦ c * f y) x = c • gradient f x := by
  rw [gradient, gradient, show (fun y ↦ c * f y) = fun y ↦ c • f y from rfl,
    fderiv_fun_const_smul hf, map_smul]
private lemma gradient_const_zero (c : ℝ) (x : FieldVec d) :
    gradient (fun _ : FieldVec d ↦ c) x = 0 := gradient_fun_const x c
private lemma slice_grad_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : E → ℝ} {p : E} {a : FieldVec d} {s : FieldVec d → E} {ι : FieldVec d →L[ℝ] E}
    (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) (hs_eq : s a = p)
    (hs : HasFDerivAt s ι a) :
    gradient (fun x ↦ L₁ (s x) + L₂ (s x)) a =
      gradient (fun x ↦ L₁ (s x)) a + gradient (fun x ↦ L₂ (s x)) a :=
  gradient_add_at (hasFDerivAt_comp_slice h₁ hs_eq hs).differentiableAt
    (hasFDerivAt_comp_slice h₂ hs_eq hs).differentiableAt
private lemma slice_grad_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : E → ℝ} {p : E} {a : FieldVec d} {s : FieldVec d → E} {ι : FieldVec d →L[ℝ] E}
    (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) (hs_eq : s a = p)
    (hs : HasFDerivAt s ι a) :
    gradient (fun x ↦ L₁ (s x) - L₂ (s x)) a =
      gradient (fun x ↦ L₁ (s x)) a - gradient (fun x ↦ L₂ (s x)) a :=
  gradient_sub_at (hasFDerivAt_comp_slice h₁ hs_eq hs).differentiableAt
    (hasFDerivAt_comp_slice h₂ hs_eq hs).differentiableAt
private lemma slice_grad_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {p : E} {a : FieldVec d} {s : FieldVec d → E} {ι : FieldVec d →L[ℝ] E}
    (c : ℝ) (hL : DifferentiableAt ℝ L p) (hs_eq : s a = p) (hs : HasFDerivAt s ι a) :
    gradient (fun x ↦ c * L (s x)) a = c • gradient (fun x ↦ L (s x)) a :=
  gradient_smul_at c (hasFDerivAt_comp_slice hL hs_eq hs).differentiableAt
private lemma slice_grad_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {p : E} {a : FieldVec d} {s : FieldVec d → E} {ι : FieldVec d →L[ℝ] E}
    (c : ℝ) (hL : DifferentiableAt ℝ L p) (hs_eq : s a = p) (hs : HasFDerivAt s ι a) :
    gradient (fun x ↦ L (s x) * c) a = c • gradient (fun x ↦ L (s x)) a := by
  simpa [mul_comm] using slice_grad_smul c hL hs_eq hs

section TwoPtAPI
variable {L L₁ L₂ : TwoPtDomain d → ℝ} {p : TwoPtDomain d}

/-- `dualToGrad2Pt1` applied to `fderiv ℝ L p` recovers `grad2Pt1 L p`. -/
theorem dualToGrad2Pt1_fderiv (hL : DifferentiableAt ℝ L p) :
    dualToGrad2Pt1 d (fderiv ℝ L p) = grad2Pt1 L p :=
  (gradient_comp_slice_eq hL rfl (hasFDerivAt_slice1_2 p)).symm
/-- `dualToGrad2Pt2` applied to `fderiv ℝ L p` recovers `grad2Pt2 L p`. -/
theorem dualToGrad2Pt2_fderiv (hL : DifferentiableAt ℝ L p) :
    dualToGrad2Pt2 d (fderiv ℝ L p) = grad2Pt2 L p :=
  (gradient_comp_slice_eq hL rfl (hasFDerivAt_slice2_2 p)).symm
theorem inner_grad2Pt1 (hL : DifferentiableAt ℝ L p) (v : FieldVec d) :
    inner ℝ (grad2Pt1 L p) v = fderiv ℝ L p (v, 0) :=
  inner_gradient_comp_slice hL rfl (hasFDerivAt_slice1_2 p) v
theorem inner_grad2Pt2 (hL : DifferentiableAt ℝ L p) (v : FieldVec d) :
    inner ℝ (grad2Pt2 L p) v = fderiv ℝ L p (0, v) :=
  inner_gradient_comp_slice hL rfl (hasFDerivAt_slice2_2 p) v
theorem norm_grad2Pt1_le (hL : DifferentiableAt ℝ L p) : ‖grad2Pt1 L p‖ ≤ ‖fderiv ℝ L p‖ := by
  rw [← dualToGrad2Pt1_fderiv hL]; exact norm_le_of_dual_le_one _ norm_dualToGrad2Pt1_le _
theorem norm_grad2Pt2_le (hL : DifferentiableAt ℝ L p) : ‖grad2Pt2 L p‖ ≤ ‖fderiv ℝ L p‖ := by
  rw [← dualToGrad2Pt2_fderiv hL]; exact norm_le_of_dual_le_one _ norm_dualToGrad2Pt2_le _
theorem grad2Pt1_add (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad2Pt1 (fun q ↦ L₁ q + L₂ q) p = grad2Pt1 L₁ p + grad2Pt1 L₂ p :=
  slice_grad_add h₁ h₂ rfl (hasFDerivAt_slice1_2 p)
theorem grad2Pt2_add (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad2Pt2 (fun q ↦ L₁ q + L₂ q) p = grad2Pt2 L₁ p + grad2Pt2 L₂ p :=
  slice_grad_add h₁ h₂ rfl (hasFDerivAt_slice2_2 p)
theorem grad2Pt1_sub (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad2Pt1 (fun q ↦ L₁ q - L₂ q) p = grad2Pt1 L₁ p - grad2Pt1 L₂ p :=
  slice_grad_sub h₁ h₂ rfl (hasFDerivAt_slice1_2 p)
theorem grad2Pt2_sub (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad2Pt2 (fun q ↦ L₁ q - L₂ q) p = grad2Pt2 L₁ p - grad2Pt2 L₂ p :=
  slice_grad_sub h₁ h₂ rfl (hasFDerivAt_slice2_2 p)
theorem grad2Pt1_smul (c : ℝ) (hL : DifferentiableAt ℝ L p) :
    grad2Pt1 (fun q ↦ c * L q) p = c • grad2Pt1 L p :=
  slice_grad_smul c hL rfl (hasFDerivAt_slice1_2 p)
theorem grad2Pt2_smul (c : ℝ) (hL : DifferentiableAt ℝ L p) :
    grad2Pt2 (fun q ↦ c * L q) p = c • grad2Pt2 L p :=
  slice_grad_smul c hL rfl (hasFDerivAt_slice2_2 p)
@[simp] theorem grad2Pt1_const (c : ℝ) (p : TwoPtDomain d) : grad2Pt1 (fun _ ↦ c) p = 0 :=
  gradient_const_zero c p.1
@[simp] theorem grad2Pt2_const (c : ℝ) (p : TwoPtDomain d) : grad2Pt2 (fun _ ↦ c) p = 0 :=
  gradient_const_zero c p.2
end TwoPtAPI

section ThreePtAPI
variable {L L₁ L₂ : ThreePtDomain d → ℝ} {p : ThreePtDomain d}

/-- `dualToGrad3Pt1` applied to `fderiv ℝ L p` recovers `grad3Pt1 L p`. -/
theorem dualToGrad3Pt1_fderiv (hL : DifferentiableAt ℝ L p) :
    dualToGrad3Pt1 d (fderiv ℝ L p) = grad3Pt1 L p :=
  (gradient_comp_slice_eq hL rfl (hasFDerivAt_slice1_3 p)).symm
/-- `dualToGrad3Pt2` applied to `fderiv ℝ L p` recovers `grad3Pt2 L p`. -/
theorem dualToGrad3Pt2_fderiv (hL : DifferentiableAt ℝ L p) :
    dualToGrad3Pt2 d (fderiv ℝ L p) = grad3Pt2 L p :=
  (gradient_comp_slice_eq hL rfl (hasFDerivAt_slice2_3 p)).symm
/-- `dualToGrad3Pt3` applied to `fderiv ℝ L p` recovers `grad3Pt3 L p`. -/
theorem dualToGrad3Pt3_fderiv (hL : DifferentiableAt ℝ L p) :
    dualToGrad3Pt3 d (fderiv ℝ L p) = grad3Pt3 L p :=
  (gradient_comp_slice_eq hL rfl (hasFDerivAt_slice3_3 p)).symm
theorem inner_grad3Pt1 (hL : DifferentiableAt ℝ L p) (v : FieldVec d) :
    inner ℝ (grad3Pt1 L p) v = fderiv ℝ L p (v, 0, 0) :=
  inner_gradient_comp_slice hL rfl (hasFDerivAt_slice1_3 p) v
theorem inner_grad3Pt2 (hL : DifferentiableAt ℝ L p) (v : FieldVec d) :
    inner ℝ (grad3Pt2 L p) v = fderiv ℝ L p (0, v, 0) :=
  inner_gradient_comp_slice hL rfl (hasFDerivAt_slice2_3 p) v
theorem inner_grad3Pt3 (hL : DifferentiableAt ℝ L p) (v : FieldVec d) :
    inner ℝ (grad3Pt3 L p) v = fderiv ℝ L p (0, 0, v) :=
  inner_gradient_comp_slice hL rfl (hasFDerivAt_slice3_3 p) v
theorem norm_grad3Pt1_le (hL : DifferentiableAt ℝ L p) : ‖grad3Pt1 L p‖ ≤ ‖fderiv ℝ L p‖ := by
  rw [← dualToGrad3Pt1_fderiv hL]; exact norm_le_of_dual_le_one _ norm_dualToGrad3Pt1_le _
theorem norm_grad3Pt2_le (hL : DifferentiableAt ℝ L p) : ‖grad3Pt2 L p‖ ≤ ‖fderiv ℝ L p‖ := by
  rw [← dualToGrad3Pt2_fderiv hL]; exact norm_le_of_dual_le_one _ norm_dualToGrad3Pt2_le _
theorem norm_grad3Pt3_le (hL : DifferentiableAt ℝ L p) : ‖grad3Pt3 L p‖ ≤ ‖fderiv ℝ L p‖ := by
  rw [← dualToGrad3Pt3_fderiv hL]; exact norm_le_of_dual_le_one _ norm_dualToGrad3Pt3_le _
theorem grad3Pt1_add (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad3Pt1 (fun q ↦ L₁ q + L₂ q) p = grad3Pt1 L₁ p + grad3Pt1 L₂ p :=
  slice_grad_add h₁ h₂ rfl (hasFDerivAt_slice1_3 p)
theorem grad3Pt2_add (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad3Pt2 (fun q ↦ L₁ q + L₂ q) p = grad3Pt2 L₁ p + grad3Pt2 L₂ p :=
  slice_grad_add h₁ h₂ rfl (hasFDerivAt_slice2_3 p)
theorem grad3Pt3_add (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad3Pt3 (fun q ↦ L₁ q + L₂ q) p = grad3Pt3 L₁ p + grad3Pt3 L₂ p :=
  slice_grad_add h₁ h₂ rfl (hasFDerivAt_slice3_3 p)
theorem grad3Pt1_sub (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad3Pt1 (fun q ↦ L₁ q - L₂ q) p = grad3Pt1 L₁ p - grad3Pt1 L₂ p :=
  slice_grad_sub h₁ h₂ rfl (hasFDerivAt_slice1_3 p)
theorem grad3Pt2_sub (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad3Pt2 (fun q ↦ L₁ q - L₂ q) p = grad3Pt2 L₁ p - grad3Pt2 L₂ p :=
  slice_grad_sub h₁ h₂ rfl (hasFDerivAt_slice2_3 p)
theorem grad3Pt3_sub (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad3Pt3 (fun q ↦ L₁ q - L₂ q) p = grad3Pt3 L₁ p - grad3Pt3 L₂ p :=
  slice_grad_sub h₁ h₂ rfl (hasFDerivAt_slice3_3 p)
theorem grad3Pt1_smul (c : ℝ) (hL : DifferentiableAt ℝ L p) :
    grad3Pt1 (fun q ↦ c * L q) p = c • grad3Pt1 L p :=
  slice_grad_smul c hL rfl (hasFDerivAt_slice1_3 p)
theorem grad3Pt2_smul (c : ℝ) (hL : DifferentiableAt ℝ L p) :
    grad3Pt2 (fun q ↦ c * L q) p = c • grad3Pt2 L p :=
  slice_grad_smul c hL rfl (hasFDerivAt_slice2_3 p)
theorem grad3Pt3_smul (c : ℝ) (hL : DifferentiableAt ℝ L p) :
    grad3Pt3 (fun q ↦ c * L q) p = c • grad3Pt3 L p :=
  slice_grad_smul c hL rfl (hasFDerivAt_slice3_3 p)
@[simp] theorem grad3Pt1_const (c : ℝ) (p : ThreePtDomain d) : grad3Pt1 (fun _ ↦ c) p = 0 :=
  gradient_const_zero c p.1
@[simp] theorem grad3Pt2_const (c : ℝ) (p : ThreePtDomain d) : grad3Pt2 (fun _ ↦ c) p = 0 :=
  gradient_const_zero c p.2.1
@[simp] theorem grad3Pt3_const (c : ℝ) (p : ThreePtDomain d) : grad3Pt3 (fun _ ↦ c) p = 0 :=
  gradient_const_zero c p.2.2
end ThreePtAPI

section FourPtAPI
variable {L L₁ L₂ : FourPtDomain d → ℝ} {p : FourPtDomain d}

private lemma norm_grad_slice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {p : E} {a : FieldVec d} {s : FieldVec d → E} {ι : FieldVec d →L[ℝ] E}
    (hL : DifferentiableAt ℝ L p) (hs_eq : s a = p) (hs : HasFDerivAt s ι a)
    (hι : ∀ v, ‖ι v‖ ≤ ‖v‖) : ‖gradient (fun x ↦ L (s x)) a‖ ≤ ‖fderiv ℝ L p‖ := by
  rw [gradient_comp_slice_eq hL hs_eq hs]
  exact norm_le_of_dual_le_one (dualToGradOf ι) (norm_dualToGradOf_le ι hι) _

theorem inner_grad4Pt1 (hL : DifferentiableAt ℝ L p) (v : FieldVec d) :
    inner ℝ (grad4Pt1 L p) v = fderiv ℝ L p (v, 0, 0, 0) :=
  inner_gradient_comp_slice hL rfl (hasFDerivAt_slice1_4 p) v
theorem inner_grad4Pt2 (hL : DifferentiableAt ℝ L p) (v : FieldVec d) :
    inner ℝ (grad4Pt2 L p) v = fderiv ℝ L p (0, v, 0, 0) :=
  inner_gradient_comp_slice hL rfl (hasFDerivAt_slice2_4 p) v
theorem inner_grad4Pt3 (hL : DifferentiableAt ℝ L p) (v : FieldVec d) :
    inner ℝ (grad4Pt3 L p) v = fderiv ℝ L p (0, 0, v, 0) :=
  inner_gradient_comp_slice hL rfl (hasFDerivAt_slice3_4 p) v
theorem inner_grad4Pt4 (hL : DifferentiableAt ℝ L p) (v : FieldVec d) :
    inner ℝ (grad4Pt4 L p) v = fderiv ℝ L p (0, 0, 0, v) :=
  inner_gradient_comp_slice hL rfl (hasFDerivAt_slice4_4 p) v
theorem norm_grad4Pt1_le (hL : DifferentiableAt ℝ L p) : ‖grad4Pt1 L p‖ ≤ ‖fderiv ℝ L p‖ :=
  norm_grad_slice_le hL rfl (hasFDerivAt_slice1_4 p) fun v ↦ by simp [inj4Pt1, Prod.norm_def]
theorem norm_grad4Pt2_le (hL : DifferentiableAt ℝ L p) : ‖grad4Pt2 L p‖ ≤ ‖fderiv ℝ L p‖ :=
  norm_grad_slice_le hL rfl (hasFDerivAt_slice2_4 p) fun v ↦ by
    simp [inj4Pt2, inj3Pt1, Prod.norm_def]
theorem norm_grad4Pt3_le (hL : DifferentiableAt ℝ L p) : ‖grad4Pt3 L p‖ ≤ ‖fderiv ℝ L p‖ :=
  norm_grad_slice_le hL rfl (hasFDerivAt_slice3_4 p) fun v ↦ by
    simp [inj4Pt3, inj3Pt2, inl2, Prod.norm_def]
theorem norm_grad4Pt4_le (hL : DifferentiableAt ℝ L p) : ‖grad4Pt4 L p‖ ≤ ‖fderiv ℝ L p‖ :=
  norm_grad_slice_le hL rfl (hasFDerivAt_slice4_4 p) fun v ↦ by
    simp [inj4Pt4, inj3Pt3, inr2, Prod.norm_def]
theorem grad4Pt1_add (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad4Pt1 (fun q ↦ L₁ q + L₂ q) p = grad4Pt1 L₁ p + grad4Pt1 L₂ p :=
  slice_grad_add h₁ h₂ rfl (hasFDerivAt_slice1_4 p)
theorem grad4Pt2_add (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad4Pt2 (fun q ↦ L₁ q + L₂ q) p = grad4Pt2 L₁ p + grad4Pt2 L₂ p :=
  slice_grad_add h₁ h₂ rfl (hasFDerivAt_slice2_4 p)
theorem grad4Pt3_add (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad4Pt3 (fun q ↦ L₁ q + L₂ q) p = grad4Pt3 L₁ p + grad4Pt3 L₂ p :=
  slice_grad_add h₁ h₂ rfl (hasFDerivAt_slice3_4 p)
theorem grad4Pt4_add (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad4Pt4 (fun q ↦ L₁ q + L₂ q) p = grad4Pt4 L₁ p + grad4Pt4 L₂ p :=
  slice_grad_add h₁ h₂ rfl (hasFDerivAt_slice4_4 p)
theorem grad4Pt1_sub (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad4Pt1 (fun q ↦ L₁ q - L₂ q) p = grad4Pt1 L₁ p - grad4Pt1 L₂ p :=
  slice_grad_sub h₁ h₂ rfl (hasFDerivAt_slice1_4 p)
theorem grad4Pt2_sub (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad4Pt2 (fun q ↦ L₁ q - L₂ q) p = grad4Pt2 L₁ p - grad4Pt2 L₂ p :=
  slice_grad_sub h₁ h₂ rfl (hasFDerivAt_slice2_4 p)
theorem grad4Pt3_sub (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad4Pt3 (fun q ↦ L₁ q - L₂ q) p = grad4Pt3 L₁ p - grad4Pt3 L₂ p :=
  slice_grad_sub h₁ h₂ rfl (hasFDerivAt_slice3_4 p)
theorem grad4Pt4_sub (h₁ : DifferentiableAt ℝ L₁ p) (h₂ : DifferentiableAt ℝ L₂ p) :
    grad4Pt4 (fun q ↦ L₁ q - L₂ q) p = grad4Pt4 L₁ p - grad4Pt4 L₂ p :=
  slice_grad_sub h₁ h₂ rfl (hasFDerivAt_slice4_4 p)
theorem grad4Pt1_smul (c : ℝ) (hL : DifferentiableAt ℝ L p) :
    grad4Pt1 (fun q ↦ c * L q) p = c • grad4Pt1 L p :=
  slice_grad_smul c hL rfl (hasFDerivAt_slice1_4 p)
theorem grad4Pt2_smul (c : ℝ) (hL : DifferentiableAt ℝ L p) :
    grad4Pt2 (fun q ↦ c * L q) p = c • grad4Pt2 L p :=
  slice_grad_smul c hL rfl (hasFDerivAt_slice2_4 p)
theorem grad4Pt3_smul (c : ℝ) (hL : DifferentiableAt ℝ L p) :
    grad4Pt3 (fun q ↦ c * L q) p = c • grad4Pt3 L p :=
  slice_grad_smul c hL rfl (hasFDerivAt_slice3_4 p)
theorem grad4Pt4_smul (c : ℝ) (hL : DifferentiableAt ℝ L p) :
    grad4Pt4 (fun q ↦ c * L q) p = c • grad4Pt4 L p :=
  slice_grad_smul c hL rfl (hasFDerivAt_slice4_4 p)
@[simp] theorem grad4Pt1_const (c : ℝ) (p : FourPtDomain d) : grad4Pt1 (fun _ ↦ c) p = 0 :=
  gradient_const_zero c p.1
@[simp] theorem grad4Pt2_const (c : ℝ) (p : FourPtDomain d) : grad4Pt2 (fun _ ↦ c) p = 0 :=
  gradient_const_zero c p.2.1
@[simp] theorem grad4Pt3_const (c : ℝ) (p : FourPtDomain d) : grad4Pt3 (fun _ ↦ c) p = 0 :=
  gradient_const_zero c p.2.2.1
@[simp] theorem grad4Pt4_const (c : ℝ) (p : FourPtDomain d) : grad4Pt4 (fun _ ↦ c) p = 0 :=
  gradient_const_zero c p.2.2.2
@[simp, grind =] theorem grad4Pt1_embed3To4 (L : ThreePtDomain d → ℝ) (p : FourPtDomain d) :
    grad4Pt1 (embed3To4 L) p = grad3Pt1 L (p.1, p.2.1, p.2.2.1) := rfl
@[simp, grind =] theorem grad4Pt2_embed3To4 (L : ThreePtDomain d → ℝ) (p : FourPtDomain d) :
    grad4Pt2 (embed3To4 L) p = grad3Pt2 L (p.1, p.2.1, p.2.2.1) := rfl
@[simp, grind =] theorem grad4Pt3_embed3To4 (L : ThreePtDomain d → ℝ) (p : FourPtDomain d) :
    grad4Pt3 (embed3To4 L) p = grad3Pt3 L (p.1, p.2.1, p.2.2.1) := rfl
@[simp, grind =] theorem grad4Pt4_embed3To4 (L : ThreePtDomain d → ℝ) (p : FourPtDomain d) :
    grad4Pt4 (embed3To4 L) p = 0 := gradient_const_zero (L (p.1, p.2.1, p.2.2.1)) p.2.2.2
end FourPtAPI

end PartialGradients

/-! ### Discrete Euler–Lagrange Operators and Conjugate Momenta -/

section DELAndMomenta
variable {d : ℕ}

/-- Discrete Euler–Lagrange operator for a two-point (temporal) discrete Lagrangian:
`DEL(L)(u⁻, u, u⁺) = ∇₂ L(u⁻, u) + ∇₁ L(u, u⁺)`. -/
noncomputable def delTemporal (L : TwoPtDomain d → ℝ) (s : TemporalStencil d) : FieldVec d :=
  grad2Pt2 L (prMinusTemp s) + grad2Pt1 L (prPlusTemp s)
/-- Discrete Euler–Lagrange operator for a three-point discrete Lagrangian on a seven-point
stencil: `DEL(L)(s) = ∇₁ L(u, u⁺, u₊) + ∇₂ L(u⁻, u, u⁻₊) + ∇₃ L(u₋, u⁺₋, u)`. -/
noncomputable def del3Pt (L : ThreePtDomain d → ℝ) (s : SevenPtStencil d) : FieldVec d :=
  grad3Pt1 L (pr7Pt1 s) + grad3Pt2 L (pr7Pt2 s) + grad3Pt3 L (pr7Pt3 s)
/-- Discrete Euler–Lagrange operator for a four-point discrete Lagrangian on a nine-point stencil:
`DEL(L)(s) = ∇₁ L(pr₁ s) + ∇₂ L(pr₂ s) + ∇₃ L(pr₃ s) + ∇₄ L(pr₄ s)`. -/
noncomputable def del4Pt (L : FourPtDomain d → ℝ) (s : NinePtStencil d) : FieldVec d :=
  grad4Pt1 L (pr9Pt1 s) + grad4Pt2 L (pr9Pt2 s) +
    grad4Pt3 L (pr9Pt3 s) + grad4Pt4 L (pr9Pt4 s)
/-- Forward discrete conjugate momentum `Mm⁺(L)(s) = ∇₂ L(pr₂ s) + ∇₄ L(pr₄ s)` for a four-point
discrete Lagrangian. -/
noncomputable def mmPlus4Pt (L : FourPtDomain d → ℝ) (s : NinePtStencil d) : FieldVec d :=
  grad4Pt2 L (pr9Pt2 s) + grad4Pt4 L (pr9Pt4 s)
/-- Backward discrete conjugate momentum `Mm⁻(L)(s) = -∇₁ L(pr₁ s) - ∇₃ L(pr₃ s)` for a four-point
discrete Lagrangian. -/
noncomputable def mmMinus4Pt (L : FourPtDomain d → ℝ) (s : NinePtStencil d) : FieldVec d :=
  -grad4Pt1 L (pr9Pt1 s) - grad4Pt3 L (pr9Pt3 s)
/-- Forward discrete conjugate momentum `Mm⁺(L)(s) = ∇₂ L(pr₂ s)` for a three-point discrete
Lagrangian. -/
noncomputable def mmPlus3Pt (L : ThreePtDomain d → ℝ) (s : SevenPtStencil d) : FieldVec d :=
  grad3Pt2 L (pr7Pt2 s)
/-- Backward discrete conjugate momentum `Mm⁻(L)(s) = -∇₁ L(pr₁ s) - ∇₃ L(pr₃ s)` for a
three-point discrete Lagrangian. -/
noncomputable def mmMinus3Pt (L : ThreePtDomain d → ℝ) (s : SevenPtStencil d) : FieldVec d :=
  -grad3Pt1 L (pr7Pt1 s) - grad3Pt3 L (pr7Pt3 s)

theorem delTemporal_def (L : TwoPtDomain d → ℝ) (s : TemporalStencil d) :
    delTemporal L s = grad2Pt2 L (prMinusTemp s) + grad2Pt1 L (prPlusTemp s) := rfl
theorem del3Pt_def (L : ThreePtDomain d → ℝ) (s : SevenPtStencil d) :
    del3Pt L s = grad3Pt1 L (pr7Pt1 s) + grad3Pt2 L (pr7Pt2 s) + grad3Pt3 L (pr7Pt3 s) := rfl
theorem del4Pt_def (L : FourPtDomain d → ℝ) (s : NinePtStencil d) :
    del4Pt L s = grad4Pt1 L (pr9Pt1 s) + grad4Pt2 L (pr9Pt2 s) +
      grad4Pt3 L (pr9Pt3 s) + grad4Pt4 L (pr9Pt4 s) := rfl
theorem mmPlus4Pt_def (L : FourPtDomain d → ℝ) (s : NinePtStencil d) :
    mmPlus4Pt L s = grad4Pt2 L (pr9Pt2 s) + grad4Pt4 L (pr9Pt4 s) := rfl
theorem mmMinus4Pt_def (L : FourPtDomain d → ℝ) (s : NinePtStencil d) :
    mmMinus4Pt L s = -grad4Pt1 L (pr9Pt1 s) - grad4Pt3 L (pr9Pt3 s) := rfl
theorem mmPlus3Pt_def (L : ThreePtDomain d → ℝ) (s : SevenPtStencil d) :
    mmPlus3Pt L s = grad3Pt2 L (pr7Pt2 s) := rfl
theorem mmMinus3Pt_def (L : ThreePtDomain d → ℝ) (s : SevenPtStencil d) :
    mmMinus3Pt L s = -grad3Pt1 L (pr7Pt1 s) - grad3Pt3 L (pr7Pt3 s) := rfl

/-- Momentum matching identity for four-point discrete Lagrangians:
`DEL(L)(s) = Mm⁺(L)(s) - Mm⁻(L)(s)`. -/
theorem del4Pt_eq_mmPlus4Pt_sub_mmMinus4Pt (L : FourPtDomain d → ℝ) (s : NinePtStencil d) :
    del4Pt L s = mmPlus4Pt L s - mmMinus4Pt L s := by
  simp only [del4Pt_def, mmPlus4Pt_def, mmMinus4Pt_def]; abel
/-- Momentum matching identity for three-point discrete Lagrangians:
`DEL(L)(s) = Mm⁺(L)(s) - Mm⁻(L)(s)`. -/
theorem del3Pt_eq_mmPlus3Pt_sub_mmMinus3Pt (L : ThreePtDomain d → ℝ) (s : SevenPtStencil d) :
    del3Pt L s = mmPlus3Pt L s - mmMinus3Pt L s := by
  simp only [del3Pt_def, mmPlus3Pt_def, mmMinus3Pt_def]; abel

/-- Embedding a three-point Lagrangian into a four-point Lagrangian preserves `DEL`. -/
@[simp, grind =] theorem del4Pt_embed3To4 (L : ThreePtDomain d → ℝ) (s : NinePtStencil d) :
    del4Pt (embed3To4 L) s = del3Pt L (nineToSeven s) := by
  simp [del4Pt_def, del3Pt_def, pr9Pt1_def, pr9Pt2_def, pr9Pt3_def, pr9Pt4_def,
    pr7Pt1_def, pr7Pt2_def, pr7Pt3_def]
/-- Embedding a three-point Lagrangian into a four-point Lagrangian preserves `Mm⁺`. -/
@[simp, grind =] theorem mmPlus4Pt_embed3To4 (L : ThreePtDomain d → ℝ) (s : NinePtStencil d) :
    mmPlus4Pt (embed3To4 L) s = mmPlus3Pt L (nineToSeven s) := by
  simp [mmPlus4Pt_def, mmPlus3Pt_def, pr9Pt2_def, pr9Pt4_def, pr7Pt2_def]
/-- Embedding a three-point Lagrangian into a four-point Lagrangian preserves `Mm⁻`. -/
@[simp, grind =] theorem mmMinus4Pt_embed3To4 (L : ThreePtDomain d → ℝ) (s : NinePtStencil d) :
    mmMinus4Pt (embed3To4 L) s = mmMinus3Pt L (nineToSeven s) := by
  simp [mmMinus4Pt_def, mmMinus3Pt_def, pr9Pt1_def, pr9Pt3_def, pr7Pt1_def, pr7Pt3_def]

section DELLinearity
variable {L L₁ L₂ : TwoPtDomain d → ℝ} {s : TemporalStencil d}
theorem delTemporal_add (h₁ : Differentiable ℝ L₁) (h₂ : Differentiable ℝ L₂) :
    delTemporal (fun q ↦ L₁ q + L₂ q) s = delTemporal L₁ s + delTemporal L₂ s := by
  simp only [delTemporal_def, grad2Pt1_add (h₁ _) (h₂ _), grad2Pt2_add (h₁ _) (h₂ _)]; abel
theorem delTemporal_smul (c : ℝ) (hL : Differentiable ℝ L) :
    delTemporal (fun q ↦ c * L q) s = c • delTemporal L s := by
  simp only [delTemporal_def, grad2Pt1_smul c (hL _), grad2Pt2_smul c (hL _), smul_add]
@[simp] theorem delTemporal_const (c : ℝ) (s : TemporalStencil d) :
    delTemporal (fun _ ↦ c) s = 0 := by simp [delTemporal_def]
end DELLinearity

section DEL3Linearity
variable {L L₁ L₂ : ThreePtDomain d → ℝ} {s : SevenPtStencil d}
theorem del3Pt_add (h₁ : Differentiable ℝ L₁) (h₂ : Differentiable ℝ L₂) :
    del3Pt (fun q ↦ L₁ q + L₂ q) s = del3Pt L₁ s + del3Pt L₂ s := by
  simp only [del3Pt_def, grad3Pt1_add (h₁ _) (h₂ _), grad3Pt2_add (h₁ _) (h₂ _),
    grad3Pt3_add (h₁ _) (h₂ _)]; abel
theorem del3Pt_sub (h₁ : Differentiable ℝ L₁) (h₂ : Differentiable ℝ L₂) :
    del3Pt (fun q ↦ L₁ q - L₂ q) s = del3Pt L₁ s - del3Pt L₂ s := by
  simp only [del3Pt_def, grad3Pt1_sub (h₁ _) (h₂ _), grad3Pt2_sub (h₁ _) (h₂ _),
    grad3Pt3_sub (h₁ _) (h₂ _)]; abel
theorem del3Pt_smul (c : ℝ) (hL : Differentiable ℝ L) :
    del3Pt (fun q ↦ c * L q) s = c • del3Pt L s := by
  simp only [del3Pt_def, grad3Pt1_smul c (hL _), grad3Pt2_smul c (hL _),
    grad3Pt3_smul c (hL _), smul_add]
@[simp] theorem del3Pt_const (c : ℝ) (s : SevenPtStencil d) :
    del3Pt (fun _ ↦ c) s = 0 := by simp [del3Pt_def]
end DEL3Linearity

section DEL4Linearity
variable {L L₁ L₂ : FourPtDomain d → ℝ} {s : NinePtStencil d}
theorem del4Pt_add (h₁ : Differentiable ℝ L₁) (h₂ : Differentiable ℝ L₂) :
    del4Pt (fun q ↦ L₁ q + L₂ q) s = del4Pt L₁ s + del4Pt L₂ s := by
  simp only [del4Pt_def, grad4Pt1_add (h₁ _) (h₂ _), grad4Pt2_add (h₁ _) (h₂ _),
    grad4Pt3_add (h₁ _) (h₂ _), grad4Pt4_add (h₁ _) (h₂ _)]; abel
theorem del4Pt_sub (h₁ : Differentiable ℝ L₁) (h₂ : Differentiable ℝ L₂) :
    del4Pt (fun q ↦ L₁ q - L₂ q) s = del4Pt L₁ s - del4Pt L₂ s := by
  simp only [del4Pt_def, grad4Pt1_sub (h₁ _) (h₂ _), grad4Pt2_sub (h₁ _) (h₂ _),
    grad4Pt3_sub (h₁ _) (h₂ _), grad4Pt4_sub (h₁ _) (h₂ _)]; abel
theorem del4Pt_smul (c : ℝ) (hL : Differentiable ℝ L) :
    del4Pt (fun q ↦ c * L q) s = c • del4Pt L s := by
  simp only [del4Pt_def, grad4Pt1_smul c (hL _), grad4Pt2_smul c (hL _),
    grad4Pt3_smul c (hL _), grad4Pt4_smul c (hL _), smul_add]
@[simp] theorem del4Pt_const (c : ℝ) (s : NinePtStencil d) :
    del4Pt (fun _ ↦ c) s = 0 := by simp [del4Pt_def]
end DEL4Linearity

end DELAndMomenta

/-! ### Discrete Action on Periodic Meshes and Temporal Reduction -/

section PeriodicAction
variable {d : ℕ}

/-- Seven-point stencil extracted from a periodic 2D discrete field
`u : ZMod Nt × ZMod Nx → FieldVec d` at grid node `(i, j)`. -/
def meshStencil7 {Nt Nx : ℕ} (u : ZMod Nt × ZMod Nx → FieldVec d)
    (i : ZMod Nt) (j : ZMod Nx) : SevenPtStencil d :=
  ![u (i, j), u (i + 1, j), u (i, j + 1),
    u (i - 1, j), u (i - 1, j + 1), u (i, j - 1), u (i + 1, j - 1)]

/-- Nine-point stencil extracted from a periodic 2D discrete field
`u : ZMod Nt × ZMod Nx → FieldVec d` at grid node `(i, j)`. -/
def meshStencil9 {Nt Nx : ℕ} (u : ZMod Nt × ZMod Nx → FieldVec d)
    (i : ZMod Nt) (j : ZMod Nx) : NinePtStencil d :=
  ![u (i, j), u (i + 1, j), u (i, j + 1), u (i + 1, j + 1),
    u (i - 1, j), u (i - 1, j + 1), u (i, j - 1), u (i + 1, j - 1), u (i - 1, j - 1)]

/-- Discrete action `S_Δ(u) = ∑_{i,j} L_d(u^i_j, u^{i+1}_j, u^i_{j+1}) Δt Δx` on a periodic
`Nt × Nx` mesh for a three-point discrete Lagrangian (Eq. `eq:SdExample`). -/
def discreteAction3Pt {Nt Nx : ℕ} [NeZero Nt] [NeZero Nx]
    (L : ThreePtDomain d → ℝ) (dt dx : ℝ) (u : ZMod Nt × ZMod Nx → FieldVec d) : ℝ :=
  ∑ p : ZMod Nt × ZMod Nx, L (u (p.1, p.2), u (p.1 + 1, p.2), u (p.1, p.2 + 1)) * (dt * dx)

/-- Discrete action `S_Δ(u) = ∑_{i,j} L_d(u^i_j, u^{i+1}_j, u^i_{j+1}, u^{i+1}_{j+1}) Δt Δx`
on a periodic `Nt × Nx` mesh for a four-point discrete Lagrangian. -/
def discreteAction4Pt {Nt Nx : ℕ} [NeZero Nt] [NeZero Nx]
    (L : FourPtDomain d → ℝ) (dt dx : ℝ) (u : ZMod Nt × ZMod Nx → FieldVec d) : ℝ :=
  ∑ p : ZMod Nt × ZMod Nx,
    L (u (p.1, p.2), u (p.1 + 1, p.2), u (p.1, p.2 + 1), u (p.1 + 1, p.2 + 1)) * (dt * dx)

theorem discreteAction3Pt_def {Nt Nx : ℕ} [NeZero Nt] [NeZero Nx]
    (L : ThreePtDomain d → ℝ) (dt dx : ℝ) (u : ZMod Nt × ZMod Nx → FieldVec d) :
    discreteAction3Pt L dt dx u = ∑ p : ZMod Nt × ZMod Nx,
      L (u (p.1, p.2), u (p.1 + 1, p.2), u (p.1, p.2 + 1)) * (dt * dx) := rfl
theorem discreteAction4Pt_def {Nt Nx : ℕ} [NeZero Nt] [NeZero Nx]
    (L : FourPtDomain d → ℝ) (dt dx : ℝ) (u : ZMod Nt × ZMod Nx → FieldVec d) :
    discreteAction4Pt L dt dx u = ∑ p : ZMod Nt × ZMod Nx,
      L (u (p.1, p.2), u (p.1 + 1, p.2), u (p.1, p.2 + 1), u (p.1 + 1, p.2 + 1)) * (dt * dx) := rfl

private lemma zmod_one_ne_zero {N : ℕ} (hN : 3 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  intro h; have hval := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one] at hval; exact one_ne_zero hval
private lemma add_one_ne_self_zmod {N : ℕ} (hN : 3 ≤ N) (a : ZMod N) : a + 1 ≠ a :=
  fun h ↦ zmod_one_ne_zero hN (by simpa using congrArg (· - a) h)
private lemma sub_one_ne_self_zmod {N : ℕ} (hN : 3 ≤ N) (a : ZMod N) : a - 1 ≠ a :=
  fun h ↦ add_one_ne_self_zmod hN a (eq_add_of_sub_eq h).symm

private lemma gradient_finset_sum {ι : Type*} (s : Finset ι) (f : ι → FieldVec d → ℝ)
    (x : FieldVec d) (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    gradient (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, gradient (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradient_fun_const]
  | insert a s ha ih =>
    have hs_diff : ∀ k ∈ s, DifferentiableAt ℝ (f k) x :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert ha]
    rw [gradient_add_at (hf a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hs_diff),
      ih hs_diff]

private lemma differentiable_update_apply {α : Type*} [DecidableEq α]
    (u : α → FieldVec d) (p q : α) : Differentiable ℝ (fun x ↦ Function.update u p x q) := by
  by_cases hq : q = p
  · subst hq; simp
  · simp only [Function.update_of_ne hq]; exact differentiable_const _

private lemma gradient_fintype_support_sum {ι : Type*} [Fintype ι]
    (term : ι → FieldVec d → ℝ) (x₀ : FieldVec d) (S : Finset ι)
    (hdiff : ∀ k, Differentiable ℝ (term k))
    (hconst : ∀ k, k ∉ S → ∃ c, term k = fun _ ↦ c) :
    gradient (fun x ↦ ∑ k : ι, term k x) x₀ = ∑ k ∈ S, gradient (term k) x₀ := by
  classical
  rw [gradient_finset_sum Finset.univ term x₀ fun k _ ↦ (hdiff k) x₀,
    ← Finset.sum_subset (Finset.subset_univ S)]
  intro k _ hk; rcases hconst k hk with ⟨c, hc⟩; rw [hc, gradient_const_zero]

private lemma zmod_fst_ne {Nt Nx : ℕ} {a i : ZMod Nt} {b j : ZMod Nx} (h : a ≠ i) :
    (a, b) ≠ (i, j) := fun eq ↦ h (Prod.mk.inj eq).1
private lemma zmod_snd_ne {Nt Nx : ℕ} {a i : ZMod Nt} {b j : ZMod Nx} (h : b ≠ j) :
    (a, b) ≠ (i, j) := fun eq ↦ h (Prod.mk.inj eq).2

/-- On a periodic `Nt × Nx` mesh with `Nt ≥ 3` and `Nx ≥ 3`, the gradient of the three-point
discrete action `S_Δ` with respect to `u (i, j)` equals `(Δt * Δx) • del3Pt L (meshStencil7 u i j)`
(Eq. `eq:7PtStencil`). -/
theorem gradient_discreteAction3Pt {Nt Nx : ℕ} [NeZero Nt] [NeZero Nx]
    (hNt : 3 ≤ Nt) (hNx : 3 ≤ Nx) {L : ThreePtDomain d → ℝ} (hL : Differentiable ℝ L) (dt dx : ℝ)
    (u : ZMod Nt × ZMod Nx → FieldVec d) (i : ZMod Nt) (j : ZMod Nx) :
    gradient (fun x ↦ discreteAction3Pt L dt dx (Function.update u (i, j) x)) (u (i, j)) =
      (dt * dx) • del3Pt L (meshStencil7 u i j) := by
  classical
  let term : (ZMod Nt × ZMod Nx) → FieldVec d → ℝ := fun p x ↦
    L (Function.update u (i, j) x (p.1, p.2), Function.update u (i, j) x (p.1 + 1, p.2),
       Function.update u (i, j) x (p.1, p.2 + 1)) * (dt * dx)
  have hsum := gradient_fintype_support_sum term (u (i, j)) {(i, j), (i - 1, j), (i, j - 1)}
    (fun p ↦ (hL.comp ((differentiable_update_apply u (i, j) _).prodMk
      ((differentiable_update_apply u (i, j) _).prodMk
        (differentiable_update_apply u (i, j) _)))).fun_mul (differentiable_const _))
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact ⟨_, funext fun x ↦ by
        dsimp only [term]
        rw [Function.update_of_ne hp.1,
          Function.update_of_ne (fun h ↦ hp.2.1 (Prod.ext (eq_sub_of_add_eq (Prod.mk.inj h).1)
            (Prod.mk.inj h).2)),
          Function.update_of_ne (fun h ↦ hp.2.2 (Prod.ext (Prod.mk.inj h).1
            (eq_sub_of_add_eq (Prod.mk.inj h).2)))]⟩)
  change gradient (fun x ↦ ∑ p : ZMod Nt × ZMod Nx, term p x) (u (i, j)) = _
  have htp := add_one_ne_self_zmod hNt i; have htm := sub_one_ne_self_zmod hNt i
  have hxp := add_one_ne_self_zmod hNx j; have hxm := sub_one_ne_self_zmod hNx j
  rw [hsum, Finset.sum_insert (by simp [(zmod_fst_ne htm).symm, (zmod_snd_ne hxm).symm]),
    Finset.sum_insert (by simp [zmod_fst_ne htm]), Finset.sum_singleton]
  have hf0 : term (i, j) = fun x ↦ L (x, u (i + 1, j), u (i, j + 1)) * (dt * dx) :=
    funext fun x ↦ by dsimp only [term]; rw [Function.update_self,
      Function.update_of_ne (zmod_fst_ne htp), Function.update_of_ne (zmod_snd_ne hxp)]
  have hf1 : term (i - 1, j) = fun x ↦ L (u (i - 1, j), x, u (i - 1, j + 1)) * (dt * dx) :=
    funext fun x ↦ by dsimp only [term]; rw [sub_add_cancel, Function.update_self,
      Function.update_of_ne (zmod_fst_ne htm), Function.update_of_ne (zmod_fst_ne htm)]
  have hf2 : term (i, j - 1) = fun x ↦ L (u (i, j - 1), u (i + 1, j - 1), x) * (dt * dx) :=
    funext fun x ↦ by dsimp only [term]; rw [sub_add_cancel, Function.update_self,
      Function.update_of_ne (zmod_snd_ne hxm), Function.update_of_ne (zmod_fst_ne htp)]
  have hg0 := slice_grad_mul_right (dt * dx) (hL _) rfl
    (hasFDerivAt_slice1_3 (u (i, j), u (i + 1, j), u (i, j + 1)))
  have hg1 := slice_grad_mul_right (dt * dx) (hL _) rfl
    (hasFDerivAt_slice2_3 (u (i - 1, j), u (i, j), u (i - 1, j + 1)))
  have hg2 := slice_grad_mul_right (dt * dx) (hL _) rfl
    (hasFDerivAt_slice3_3 (u (i, j - 1), u (i + 1, j - 1), u (i, j)))
  rw [hf0, hf1, hf2, hg0, hg1, hg2, del3Pt_def, smul_add, smul_add]; abel

/-- On a periodic `Nt × Nx` mesh with `Nt ≥ 3` and `Nx ≥ 3`, the gradient of the four-point
discrete action `S_Δ` with respect to `u (i, j)` equals `(Δt * Δx) • del4Pt L (meshStencil9 u i j)`
(Eq. `eq:9PtStencil`). -/
theorem gradient_discreteAction4Pt {Nt Nx : ℕ} [NeZero Nt] [NeZero Nx]
    (hNt : 3 ≤ Nt) (hNx : 3 ≤ Nx) {L : FourPtDomain d → ℝ} (hL : Differentiable ℝ L) (dt dx : ℝ)
    (u : ZMod Nt × ZMod Nx → FieldVec d) (i : ZMod Nt) (j : ZMod Nx) :
    gradient (fun x ↦ discreteAction4Pt L dt dx (Function.update u (i, j) x)) (u (i, j)) =
      (dt * dx) • del4Pt L (meshStencil9 u i j) := by
  classical
  let term : (ZMod Nt × ZMod Nx) → FieldVec d → ℝ := fun p x ↦
    L (Function.update u (i, j) x (p.1, p.2), Function.update u (i, j) x (p.1 + 1, p.2),
       Function.update u (i, j) x (p.1, p.2 + 1),
       Function.update u (i, j) x (p.1 + 1, p.2 + 1)) * (dt * dx)
  have hsum := gradient_fintype_support_sum term (u (i, j))
    {(i, j), (i - 1, j), (i, j - 1), (i - 1, j - 1)}
    (fun p ↦ (hL.comp ((differentiable_update_apply u (i, j) _).prodMk
      ((differentiable_update_apply u (i, j) _).prodMk
        ((differentiable_update_apply u (i, j) _).prodMk
          (differentiable_update_apply u (i, j) _))))).fun_mul (differentiable_const _))
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact ⟨_, funext fun x ↦ by
        dsimp only [term]
        rw [Function.update_of_ne hp.1,
          Function.update_of_ne (fun h ↦ hp.2.1 (Prod.ext (eq_sub_of_add_eq (Prod.mk.inj h).1)
            (Prod.mk.inj h).2)),
          Function.update_of_ne (fun h ↦ hp.2.2.1 (Prod.ext (Prod.mk.inj h).1
            (eq_sub_of_add_eq (Prod.mk.inj h).2))),
          Function.update_of_ne (fun h ↦ hp.2.2.2 (Prod.ext (eq_sub_of_add_eq (Prod.mk.inj h).1)
            (eq_sub_of_add_eq (Prod.mk.inj h).2)))]⟩)
  change gradient (fun x ↦ ∑ p : ZMod Nt × ZMod Nx, term p x) (u (i, j)) = _
  have htp := add_one_ne_self_zmod hNt i; have htm := sub_one_ne_self_zmod hNt i
  have hxp := add_one_ne_self_zmod hNx j; have hxm := sub_one_ne_self_zmod hNx j
  rw [hsum,
    Finset.sum_insert (by simp [(zmod_fst_ne htm).symm, (zmod_snd_ne hxm).symm]),
    Finset.sum_insert (by simp [zmod_fst_ne htm, (zmod_snd_ne hxm).symm]),
    Finset.sum_insert (by simp [(zmod_fst_ne htm).symm]), Finset.sum_singleton]
  have hf0 : term (i, j) = fun x ↦
      L (x, u (i + 1, j), u (i, j + 1), u (i + 1, j + 1)) * (dt * dx) := funext fun x ↦ by
    dsimp only [term]; rw [Function.update_self, Function.update_of_ne (zmod_fst_ne htp),
      Function.update_of_ne (zmod_snd_ne hxp), Function.update_of_ne (zmod_fst_ne htp)]
  have hf1 : term (i - 1, j) = fun x ↦
      L (u (i - 1, j), x, u (i - 1, j + 1), u (i, j + 1)) * (dt * dx) := funext fun x ↦ by
    dsimp only [term]; rw [sub_add_cancel, Function.update_self,
      Function.update_of_ne (zmod_fst_ne htm), Function.update_of_ne (zmod_fst_ne htm),
      Function.update_of_ne (zmod_snd_ne hxp)]
  have hf2 : term (i, j - 1) = fun x ↦
      L (u (i, j - 1), u (i + 1, j - 1), x, u (i + 1, j)) * (dt * dx) := funext fun x ↦ by
    dsimp only [term]; rw [sub_add_cancel, Function.update_self,
      Function.update_of_ne (zmod_snd_ne hxm), Function.update_of_ne (zmod_fst_ne htp),
      Function.update_of_ne (zmod_fst_ne htp)]
  have hf3 : term (i - 1, j - 1) = fun x ↦
      L (u (i - 1, j - 1), u (i, j - 1), u (i - 1, j), x) * (dt * dx) := funext fun x ↦ by
    dsimp only [term]; rw [sub_add_cancel, sub_add_cancel, Function.update_self,
      Function.update_of_ne (zmod_fst_ne htm), Function.update_of_ne (zmod_snd_ne hxm),
      Function.update_of_ne (zmod_fst_ne htm)]
  have hg0 := slice_grad_mul_right (dt * dx) (hL _) rfl
    (hasFDerivAt_slice1_4 (u (i, j), u (i + 1, j), u (i, j + 1), u (i + 1, j + 1)))
  have hg1 := slice_grad_mul_right (dt * dx) (hL _) rfl
    (hasFDerivAt_slice2_4 (u (i - 1, j), u (i, j), u (i - 1, j + 1), u (i, j + 1)))
  have hg2 := slice_grad_mul_right (dt * dx) (hL _) rfl
    (hasFDerivAt_slice3_4 (u (i, j - 1), u (i + 1, j - 1), u (i, j), u (i + 1, j)))
  have hg3 := slice_grad_mul_right (dt * dx) (hL _) rfl
    (hasFDerivAt_slice4_4 (u (i - 1, j - 1), u (i, j - 1), u (i - 1, j), u (i, j)))
  rw [hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3, del4Pt_def, smul_add, smul_add, smul_add]; abel

/-- Temporally reduced Lagrangian `L_{d,Δx}(U, V) = ∑_j L_d(U_j, V_j, U_{j+1}, V_{j+1})` on a
periodic spatial slice `ZMod Nx → FieldVec d` (Eq. `eq:LdDX`). -/
def temporalLagrangian4Pt {Nx : ℕ} [NeZero Nx]
    (L : FourPtDomain d → ℝ) (U V : ZMod Nx → FieldVec d) : ℝ :=
  ∑ j : ZMod Nx, L (U j, V j, U (j + 1), V (j + 1))

theorem temporalLagrangian4Pt_def {Nx : ℕ} [NeZero Nx]
    (L : FourPtDomain d → ℝ) (U V : ZMod Nx → FieldVec d) :
    temporalLagrangian4Pt L U V = ∑ j : ZMod Nx, L (U j, V j, U (j + 1), V (j + 1)) := rfl

private lemma gradient_zmod_update_pair_sum {Nx : ℕ} [NeZero Nx] (hNx : 3 ≤ Nx)
    (G : (ZMod Nx → FieldVec d) → ZMod Nx → FieldVec d → ℝ)
    (W : ZMod Nx → FieldVec d) (j : ZMod Nx)
    (hdiff : ∀ k, Differentiable ℝ (fun x ↦ G (Function.update W j x) k x))
    (hconst : ∀ k, k ≠ j → k ≠ j - 1 →
      ∀ x, G (Function.update W j x) k x = G W k (W j)) :
    gradient (fun x ↦ ∑ k : ZMod Nx, G (Function.update W j x) k x) (W j) =
      gradient (fun x ↦ G (Function.update W j x) j x) (W j) +
        gradient (fun x ↦ G (Function.update W j x) (j - 1) x) (W j) := by
  classical
  let term : ZMod Nx → FieldVec d → ℝ := fun k x ↦ G (Function.update W j x) k x
  have hjne : j ≠ j - 1 := (sub_one_ne_self_zmod hNx j).symm
  rw [gradient_fintype_support_sum term (W j) {j, j - 1} hdiff fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨G W k (W j), funext fun x ↦ hconst k hk.1 hk.2 x⟩,
    Finset.sum_insert (by simp [hjne]), Finset.sum_singleton]

/-- The `j`-th component of the forward discrete conjugate momentum
`P_+^i = ∇_{U^i} L_{d,Δx}(U^{i-1}, U^i)` equals `mmPlus4Pt L (meshStencil9 u i j)`. -/
theorem gradient_temporalLagrangian4Pt_second {Nt Nx : ℕ} [NeZero Nx]
    (hNx : 3 ≤ Nx) {L : FourPtDomain d → ℝ} (hL : Differentiable ℝ L)
    (u : ZMod Nt × ZMod Nx → FieldVec d) (i : ZMod Nt) (j : ZMod Nx) :
    gradient (fun x ↦ temporalLagrangian4Pt L (fun k ↦ u (i - 1, k))
      (Function.update (fun k ↦ u (i, k)) j x)) (u (i, j)) = mmPlus4Pt L (meshStencil9 u i j) := by
  classical
  let U : ZMod Nx → FieldVec d := fun k ↦ u (i - 1, k)
  let V : ZMod Nx → FieldVec d := fun k ↦ u (i, k)
  let G : (ZMod Nx → FieldVec d) → ZMod Nx → FieldVec d → ℝ :=
    fun W k _ ↦ L (U k, W k, U (k + 1), W (k + 1))
  have hsum := gradient_zmod_update_pair_sum hNx G V j
    (fun k ↦ hL.comp ((differentiable_const _).prodMk ((differentiable_update_apply V j k).prodMk
      ((differentiable_const _).prodMk (differentiable_update_apply V j (k + 1))))))
    (fun k hk0 hk1 x ↦ by
      have hne1 : k + 1 ≠ j := fun h ↦ hk1 (eq_sub_of_add_eq h)
      simp only [G, Function.update_of_ne hk0, Function.update_of_ne hne1])
  have hj : (fun x ↦ G (Function.update V j x) j x) =
      fun x ↦ L (U j, x, U (j + 1), V (j + 1)) := funext fun x ↦ by
    dsimp only [G]; rw [Function.update_self, Function.update_of_ne (add_one_ne_self_zmod hNx j)]
  have hjm1 : (fun x ↦ G (Function.update V j x) (j - 1) x) =
      fun x ↦ L (U (j - 1), V (j - 1), U j, x) := funext fun x ↦ by
    dsimp only [G]
    rw [sub_add_cancel, Function.update_self, Function.update_of_ne (sub_one_ne_self_zmod hNx j)]
  change gradient (fun x ↦ ∑ k : ZMod Nx, G (Function.update V j x) k x) (V j) = _
  rw [hsum, hj, hjm1]; rfl

/-- The `j`-th component of the backward discrete conjugate momentum
`P_-^i = -∇_{U^i} L_{d,Δx}(U^i, U^{i+1})` equals `mmMinus4Pt L (meshStencil9 u i j)`. -/
theorem neg_gradient_temporalLagrangian4Pt_first {Nt Nx : ℕ} [NeZero Nx]
    (hNx : 3 ≤ Nx) {L : FourPtDomain d → ℝ} (hL : Differentiable ℝ L)
    (u : ZMod Nt × ZMod Nx → FieldVec d) (i : ZMod Nt) (j : ZMod Nx) :
    -gradient (fun x ↦ temporalLagrangian4Pt L (Function.update (fun k ↦ u (i, k)) j x)
      (fun k ↦ u (i + 1, k))) (u (i, j)) = mmMinus4Pt L (meshStencil9 u i j) := by
  classical
  let U : ZMod Nx → FieldVec d := fun k ↦ u (i, k)
  let V : ZMod Nx → FieldVec d := fun k ↦ u (i + 1, k)
  let G : (ZMod Nx → FieldVec d) → ZMod Nx → FieldVec d → ℝ :=
    fun W k _ ↦ L (W k, V k, W (k + 1), V (k + 1))
  have hsum := gradient_zmod_update_pair_sum hNx G U j
    (fun k ↦ hL.comp ((differentiable_update_apply U j k).prodMk ((differentiable_const _).prodMk
      ((differentiable_update_apply U j (k + 1)).prodMk (differentiable_const _)))))
    (fun k hk0 hk1 x ↦ by
      have hne1 : k + 1 ≠ j := fun h ↦ hk1 (eq_sub_of_add_eq h)
      simp only [G, Function.update_of_ne hk0, Function.update_of_ne hne1])
  have hj : (fun x ↦ G (Function.update U j x) j x) =
      fun x ↦ L (x, V j, U (j + 1), V (j + 1)) := funext fun x ↦ by
    dsimp only [G]; rw [Function.update_self, Function.update_of_ne (add_one_ne_self_zmod hNx j)]
  have hjm1 : (fun x ↦ G (Function.update U j x) (j - 1) x) =
      fun x ↦ L (U (j - 1), V (j - 1), x, V j) := funext fun x ↦ by
    dsimp only [G]
    rw [sub_add_cancel, Function.update_self, Function.update_of_ne (sub_one_ne_self_zmod hNx j)]
  change -gradient (fun x ↦ ∑ k : ZMod Nx, G (Function.update U j x) k x) (U j) = _
  rw [hsum, hj, hjm1, neg_add, ← sub_eq_add_neg]; rfl

end PeriodicAction

/-! ### Gauge Equivalence, Discrete Divergences, Alternative Lagrangians, and Normalisation -/

section GaugeAndNormalisation
variable {d : ℕ}

/-- Two three-point discrete Lagrangian densities `L` and `L'` are gauge-equivalent if their
discrete Euler–Lagrange operators agree up to a nonzero scalar multiple `ρ ≠ 0`. -/
def IsGaugeEquiv3Pt (L L' : ThreePtDomain d → ℝ) : Prop :=
  ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ s : SevenPtStencil d, del3Pt L s = ρ • del3Pt L' s
/-- Two four-point discrete Lagrangian densities `L` and `L'` are gauge-equivalent if their
discrete Euler–Lagrange operators agree up to a nonzero scalar multiple `ρ ≠ 0`. -/
def IsGaugeEquiv4Pt (L L' : FourPtDomain d → ℝ) : Prop :=
  ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ s : NinePtStencil d, del4Pt L s = ρ • del4Pt L' s
/-- `L'` is an alternative three-point discrete Lagrangian density to `L` if both define the
exact same set of solutions to `DEL = 0`. -/
def IsAlternativeLagrangian3Pt (L L' : ThreePtDomain d → ℝ) : Prop :=
  ∀ s : SevenPtStencil d, del3Pt L s = 0 ↔ del3Pt L' s = 0
/-- `L'` is an alternative four-point discrete Lagrangian density to `L` if both define the
exact same set of solutions to `DEL = 0`. -/
def IsAlternativeLagrangian4Pt (L L' : FourPtDomain d → ℝ) : Prop :=
  ∀ s : NinePtStencil d, del4Pt L s = 0 ↔ del4Pt L' s = 0

@[simp, grind =] theorem isGaugeEquiv3Pt_iff (L L' : ThreePtDomain d → ℝ) :
    IsGaugeEquiv3Pt L L' ↔
      ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ s : SevenPtStencil d, del3Pt L s = ρ • del3Pt L' s := Iff.rfl
@[simp, grind =] theorem isGaugeEquiv4Pt_iff (L L' : FourPtDomain d → ℝ) :
    IsGaugeEquiv4Pt L L' ↔
      ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ s : NinePtStencil d, del4Pt L s = ρ • del4Pt L' s := Iff.rfl
@[simp, grind =] theorem isAlternativeLagrangian3Pt_iff (L L' : ThreePtDomain d → ℝ) :
    IsAlternativeLagrangian3Pt L L' ↔
      ∀ s : SevenPtStencil d, del3Pt L s = 0 ↔ del3Pt L' s = 0 := Iff.rfl
@[simp, grind =] theorem isAlternativeLagrangian4Pt_iff (L L' : FourPtDomain d → ℝ) :
    IsAlternativeLagrangian4Pt L L' ↔
      ∀ s : NinePtStencil d, del4Pt L s = 0 ↔ del4Pt L' s = 0 := Iff.rfl

section GaugeEquivOrder
variable {L L' L₁ L₂ L₃ : ThreePtDomain d → ℝ} {M M' M₁ M₂ M₃ : FourPtDomain d → ℝ}
/-- Gauge-equivalent three-point Lagrangians are alternative Lagrangians to each other. -/
theorem IsGaugeEquiv3Pt.isAlternativeLagrangian3Pt (h : IsGaugeEquiv3Pt L L') :
    IsAlternativeLagrangian3Pt L L' := by
  rcases h with ⟨ρ, hρ, hdel⟩; intro s; rw [hdel s, smul_eq_zero, or_iff_right hρ]
/-- Gauge-equivalent four-point Lagrangians are alternative Lagrangians to each other. -/
theorem IsGaugeEquiv4Pt.isAlternativeLagrangian4Pt (h : IsGaugeEquiv4Pt M M') :
    IsAlternativeLagrangian4Pt M M' := by
  rcases h with ⟨ρ, hρ, hdel⟩; intro s; rw [hdel s, smul_eq_zero, or_iff_right hρ]
theorem isGaugeEquiv3Pt_refl (L : ThreePtDomain d → ℝ) : IsGaugeEquiv3Pt L L :=
  ⟨1, one_ne_zero, fun s ↦ by simp⟩
theorem IsGaugeEquiv3Pt.symm (h : IsGaugeEquiv3Pt L L') : IsGaugeEquiv3Pt L' L := by
  rcases h with ⟨ρ, hρ, hdel⟩
  exact ⟨ρ⁻¹, inv_ne_zero hρ, fun s ↦ by rw [hdel s, inv_smul_smul₀ hρ]⟩
theorem IsGaugeEquiv3Pt.trans (h₁₂ : IsGaugeEquiv3Pt L₁ L₂) (h₂₃ : IsGaugeEquiv3Pt L₂ L₃) :
    IsGaugeEquiv3Pt L₁ L₃ := by
  rcases h₁₂ with ⟨ρ₁, hρ₁, hdel₁⟩; rcases h₂₃ with ⟨ρ₂, hρ₂, hdel₂⟩
  exact ⟨ρ₁ * ρ₂, mul_ne_zero hρ₁ hρ₂, fun s ↦ by rw [hdel₁ s, hdel₂ s, mul_smul]⟩
theorem isGaugeEquiv4Pt_refl (M : FourPtDomain d → ℝ) : IsGaugeEquiv4Pt M M :=
  ⟨1, one_ne_zero, fun s ↦ by simp⟩
theorem IsGaugeEquiv4Pt.symm (h : IsGaugeEquiv4Pt M M') : IsGaugeEquiv4Pt M' M := by
  rcases h with ⟨ρ, hρ, hdel⟩
  exact ⟨ρ⁻¹, inv_ne_zero hρ, fun s ↦ by rw [hdel s, inv_smul_smul₀ hρ]⟩
theorem IsGaugeEquiv4Pt.trans (h₁₂ : IsGaugeEquiv4Pt M₁ M₂) (h₂₃ : IsGaugeEquiv4Pt M₂ M₃) :
    IsGaugeEquiv4Pt M₁ M₃ := by
  rcases h₁₂ with ⟨ρ₁, hρ₁, hdel₁⟩; rcases h₂₃ with ⟨ρ₂, hρ₂, hdel₂⟩
  exact ⟨ρ₁ * ρ₂, mul_ne_zero hρ₁ hρ₂, fun s ↦ by rw [hdel₁ s, hdel₂ s, mul_smul]⟩
end GaugeEquivOrder

/-- Discrete divergence for three-point Lagrangians:
`div_t F(a, b, c) = F₁(a) - F₁(b) + F₂(a) - F₂(c) + F₃(b) - F₃(c)`. -/
def discreteDiv3Pt (F₁ F₂ F₃ : FieldVec d → ℝ) (p : ThreePtDomain d) : ℝ :=
  F₁ p.1 - F₁ p.2.1 + F₂ p.1 - F₂ p.2.2 + F₃ p.2.1 - F₃ p.2.2

/-- Discrete divergence for four-point Lagrangians:
`div_t F(a, b, c, e) = (F₁(a) - F₁(b)) + (F₂(a) - F₂(c)) + (F₃(a) - F₃(e)) +
(F₄(b) - F₄(c)) + (F₅(b) - F₅(e)) + (F₆(c) - F₆(e))`. -/
def discreteDiv4Pt (F₁ F₂ F₃ F₄ F₅ F₆ : FieldVec d → ℝ) (p : FourPtDomain d) : ℝ :=
  (F₁ p.1 - F₁ p.2.1) + (F₂ p.1 - F₂ p.2.2.1) + (F₃ p.1 - F₃ p.2.2.2) +
    (F₄ p.2.1 - F₄ p.2.2.1) + (F₅ p.2.1 - F₅ p.2.2.2) + (F₆ p.2.2.1 - F₆ p.2.2.2)

theorem discreteDiv3Pt_def (F₁ F₂ F₃ : FieldVec d → ℝ) (p : ThreePtDomain d) :
    discreteDiv3Pt F₁ F₂ F₃ p =
      F₁ p.1 - F₁ p.2.1 + F₂ p.1 - F₂ p.2.2 + F₃ p.2.1 - F₃ p.2.2 := rfl
theorem discreteDiv4Pt_def (F₁ F₂ F₃ F₄ F₅ F₆ : FieldVec d → ℝ) (p : FourPtDomain d) :
    discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆ p =
      (F₁ p.1 - F₁ p.2.1) + (F₂ p.1 - F₂ p.2.2.1) + (F₃ p.1 - F₃ p.2.2.2) +
        (F₄ p.2.1 - F₄ p.2.2.1) + (F₅ p.2.1 - F₅ p.2.2.2) + (F₆ p.2.2.1 - F₆ p.2.2.2) := rfl
@[simp, grind =] theorem discreteDiv3Pt_apply (F₁ F₂ F₃ : FieldVec d → ℝ) (a b c : FieldVec d) :
    discreteDiv3Pt F₁ F₂ F₃ (a, b, c) = F₁ a - F₁ b + F₂ a - F₂ c + F₃ b - F₃ c := rfl
@[simp, grind =] theorem discreteDiv4Pt_apply (F₁ F₂ F₃ F₄ F₅ F₆ : FieldVec d → ℝ)
    (a b c e : FieldVec d) : discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆ (a, b, c, e) =
      (F₁ a - F₁ b) + (F₂ a - F₂ c) + (F₃ a - F₃ e) +
        (F₄ b - F₄ c) + (F₅ b - F₅ e) + (F₆ c - F₆ e) := rfl

/-- Differentiability of `discreteDiv3Pt` when `F₁, F₂, F₃` are differentiable. -/
theorem differentiable_discreteDiv3Pt {F₁ F₂ F₃ : FieldVec d → ℝ}
    (h₁ : Differentiable ℝ F₁) (h₂ : Differentiable ℝ F₂) (h₃ : Differentiable ℝ F₃) :
    Differentiable ℝ (discreteDiv3Pt F₁ F₂ F₃) := by
  have hp2 : Differentiable ℝ (fun p : ThreePtDomain d ↦ p.2.1) :=
    differentiable_fst.comp differentiable_snd
  have hp3 : Differentiable ℝ (fun p : ThreePtDomain d ↦ p.2.2) :=
    differentiable_snd.comp differentiable_snd
  exact (((((h₁.comp differentiable_fst).sub (h₁.comp hp2)).add
    (h₂.comp differentiable_fst)).sub (h₂.comp hp3)).add (h₃.comp hp2)).sub (h₃.comp hp3)

/-- Differentiability of `discreteDiv4Pt` when `F₁, ..., F₆` are differentiable. -/
theorem differentiable_discreteDiv4Pt {F₁ F₂ F₃ F₄ F₅ F₆ : FieldVec d → ℝ}
    (h₁ : Differentiable ℝ F₁) (h₂ : Differentiable ℝ F₂) (h₃ : Differentiable ℝ F₃)
    (h₄ : Differentiable ℝ F₄) (h₅ : Differentiable ℝ F₅) (h₆ : Differentiable ℝ F₆) :
    Differentiable ℝ (discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆) := by
  have hp2 : Differentiable ℝ (fun p : FourPtDomain d ↦ p.2.1) :=
    differentiable_fst.comp differentiable_snd
  have hp3 : Differentiable ℝ (fun p : FourPtDomain d ↦ p.2.2.1) :=
    differentiable_fst.comp (differentiable_snd.comp differentiable_snd)
  have hp4 : Differentiable ℝ (fun p : FourPtDomain d ↦ p.2.2.2) :=
    differentiable_snd.comp (differentiable_snd.comp differentiable_snd)
  exact (((((h₁.comp differentiable_fst).sub (h₁.comp hp2)).add
    ((h₂.comp differentiable_fst).sub (h₂.comp hp3))).add
      ((h₃.comp differentiable_fst).sub (h₃.comp hp4))).add
        ((h₄.comp hp2).sub (h₄.comp hp3))).add ((h₅.comp hp2).sub (h₅.comp hp4)) |>.add
          ((h₆.comp hp3).sub (h₆.comp hp4))

private lemma gradient_add_const {f : FieldVec d → ℝ} (c : ℝ) (x : FieldVec d) :
    gradient (fun y ↦ f y + c) x = gradient f x := by simp only [gradient, fderiv_add_const]
private lemma gradient_const_sub {f : FieldVec d → ℝ} (c : ℝ) (x : FieldVec d) :
    gradient (fun y ↦ c - f y) x = -gradient f x := by
  simp only [gradient, fderiv_const_sub, map_neg]

section DivGrads
variable {F₁ F₂ F₃ F₄ F₅ F₆ : FieldVec d → ℝ}

theorem grad3Pt1_discreteDiv3Pt (h₁ : Differentiable ℝ F₁) (h₂ : Differentiable ℝ F₂)
    (p : ThreePtDomain d) :
    grad3Pt1 (discreteDiv3Pt F₁ F₂ F₃) p = gradient F₁ p.1 + gradient F₂ p.1 := by
  have heq : (fun x ↦ discreteDiv3Pt F₁ F₂ F₃ (x, p.2.1, p.2.2)) = fun x ↦ (F₁ x + F₂ x) +
      (-F₁ p.2.1 - F₂ p.2.2 + F₃ p.2.1 - F₃ p.2.2) :=
    funext fun x ↦ by simp only [discreteDiv3Pt_apply]; ring
  rw [grad3Pt1_def, heq, gradient_add_const, gradient_add_at (h₁ p.1) (h₂ p.1)]
theorem grad3Pt2_discreteDiv3Pt (h₁ : Differentiable ℝ F₁) (h₃ : Differentiable ℝ F₃)
    (p : ThreePtDomain d) :
    grad3Pt2 (discreteDiv3Pt F₁ F₂ F₃) p = -gradient F₁ p.2.1 + gradient F₃ p.2.1 := by
  have heq : (fun x ↦ discreteDiv3Pt F₁ F₂ F₃ (p.1, x, p.2.2)) = fun x ↦ (F₃ x - F₁ x) +
      (F₁ p.1 + F₂ p.1 - F₂ p.2.2 - F₃ p.2.2) :=
    funext fun x ↦ by simp only [discreteDiv3Pt_apply]; ring
  rw [grad3Pt2_def, heq, gradient_add_const, gradient_sub_at (h₃ p.2.1) (h₁ p.2.1)]; abel
theorem grad3Pt3_discreteDiv3Pt (h₂ : Differentiable ℝ F₂) (h₃ : Differentiable ℝ F₃)
    (p : ThreePtDomain d) :
    grad3Pt3 (discreteDiv3Pt F₁ F₂ F₃) p = -gradient F₂ p.2.2 - gradient F₃ p.2.2 := by
  have heq : (fun x ↦ discreteDiv3Pt F₁ F₂ F₃ (p.1, p.2.1, x)) = fun x ↦
      (F₁ p.1 - F₁ p.2.1 + F₂ p.1 + F₃ p.2.1) - (F₂ x + F₃ x) :=
    funext fun x ↦ by simp only [discreteDiv3Pt_apply]; ring
  rw [grad3Pt3_def, heq, gradient_const_sub, gradient_add_at (h₂ p.2.2) (h₃ p.2.2)]; abel

/-- Every differentiable three-point discrete divergence is a null-Lagrangian (`del3Pt = 0`). -/
theorem del3Pt_discreteDiv3Pt (h₁ : Differentiable ℝ F₁) (h₂ : Differentiable ℝ F₂)
    (h₃ : Differentiable ℝ F₃) (s : SevenPtStencil d) : del3Pt (discreteDiv3Pt F₁ F₂ F₃) s = 0 := by
  rw [del3Pt_def, grad3Pt1_discreteDiv3Pt h₁ h₂, grad3Pt2_discreteDiv3Pt h₁ h₃,
    grad3Pt3_discreteDiv3Pt h₂ h₃]
  simp only [pr7Pt1_fst, pr7Pt2_snd_fst, pr7Pt3_snd_snd]; abel

theorem grad4Pt1_discreteDiv4Pt (h₁ : Differentiable ℝ F₁) (h₂ : Differentiable ℝ F₂)
    (h₃ : Differentiable ℝ F₃) (p : FourPtDomain d) :
    grad4Pt1 (discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆) p =
      gradient F₁ p.1 + gradient F₂ p.1 + gradient F₃ p.1 := by
  have heq : (fun x ↦ discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆ (x, p.2.1, p.2.2.1, p.2.2.2)) = fun x ↦
      ((fun y ↦ F₁ y + F₂ y) x + F₃ x) + (-F₁ p.2.1 - F₂ p.2.2.1 - F₃ p.2.2.2 +
        (F₄ p.2.1 - F₄ p.2.2.1) + (F₅ p.2.1 - F₅ p.2.2.2) + (F₆ p.2.2.1 - F₆ p.2.2.2)) :=
    funext fun x ↦ by simp only [discreteDiv4Pt_apply]; ring
  rw [grad4Pt1_def, heq, gradient_add_const,
    gradient_add_at ((h₁ p.1).fun_add (h₂ p.1)) (h₃ p.1), gradient_add_at (h₁ p.1) (h₂ p.1)]
theorem grad4Pt2_discreteDiv4Pt (h₁ : Differentiable ℝ F₁) (h₄ : Differentiable ℝ F₄)
    (h₅ : Differentiable ℝ F₅) (p : FourPtDomain d) :
    grad4Pt2 (discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆) p =
      -gradient F₁ p.2.1 + gradient F₄ p.2.1 + gradient F₅ p.2.1 := by
  have heq : (fun x ↦ discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆ (p.1, x, p.2.2.1, p.2.2.2)) = fun x ↦
      ((fun y ↦ F₄ y + F₅ y) x - F₁ x) + (F₁ p.1 + (F₂ p.1 - F₂ p.2.2.1) +
        (F₃ p.1 - F₃ p.2.2.2) - F₄ p.2.2.1 - F₅ p.2.2.2 + (F₆ p.2.2.1 - F₆ p.2.2.2)) :=
    funext fun x ↦ by simp only [discreteDiv4Pt_apply]; ring
  rw [grad4Pt2_def, heq, gradient_add_const,
    gradient_sub_at ((h₄ p.2.1).fun_add (h₅ p.2.1)) (h₁ p.2.1),
    gradient_add_at (h₄ p.2.1) (h₅ p.2.1)]; abel
theorem grad4Pt3_discreteDiv4Pt (h₂ : Differentiable ℝ F₂) (h₄ : Differentiable ℝ F₄)
    (h₆ : Differentiable ℝ F₆) (p : FourPtDomain d) :
    grad4Pt3 (discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆) p =
      -gradient F₂ p.2.2.1 - gradient F₄ p.2.2.1 + gradient F₆ p.2.2.1 := by
  have heq : (fun x ↦ discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆ (p.1, p.2.1, x, p.2.2.2)) = fun x ↦
      (F₆ x - (fun y ↦ F₂ y + F₄ y) x) + ((F₁ p.1 - F₁ p.2.1) + F₂ p.1 + (F₃ p.1 - F₃ p.2.2.2) +
        F₄ p.2.1 + (F₅ p.2.1 - F₅ p.2.2.2) - F₆ p.2.2.2) :=
    funext fun x ↦ by simp only [discreteDiv4Pt_apply]; ring
  rw [grad4Pt3_def, heq, gradient_add_const,
    gradient_sub_at (h₆ p.2.2.1) ((h₂ p.2.2.1).fun_add (h₄ p.2.2.1)),
    gradient_add_at (h₂ p.2.2.1) (h₄ p.2.2.1)]; abel
theorem grad4Pt4_discreteDiv4Pt (h₃ : Differentiable ℝ F₃) (h₅ : Differentiable ℝ F₅)
    (h₆ : Differentiable ℝ F₆) (p : FourPtDomain d) :
    grad4Pt4 (discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆) p =
      -gradient F₃ p.2.2.2 - gradient F₅ p.2.2.2 - gradient F₆ p.2.2.2 := by
  have heq : (fun x ↦ discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆ (p.1, p.2.1, p.2.2.1, x)) = fun x ↦
      ((F₁ p.1 - F₁ p.2.1) + (F₂ p.1 - F₂ p.2.2.1) + F₃ p.1 + (F₄ p.2.1 - F₄ p.2.2.1) +
        F₅ p.2.1 + F₆ p.2.2.1) - ((fun y ↦ F₃ y + F₅ y) x + F₆ x) :=
    funext fun x ↦ by simp only [discreteDiv4Pt_apply]; ring
  rw [grad4Pt4_def, heq, gradient_const_sub,
    gradient_add_at ((h₃ p.2.2.2).fun_add (h₅ p.2.2.2)) (h₆ p.2.2.2),
    gradient_add_at (h₃ p.2.2.2) (h₅ p.2.2.2)]; abel

/-- Every differentiable four-point discrete divergence is a null-Lagrangian (`del4Pt = 0`). -/
theorem del4Pt_discreteDiv4Pt (h₁ : Differentiable ℝ F₁) (h₂ : Differentiable ℝ F₂)
    (h₃ : Differentiable ℝ F₃) (h₄ : Differentiable ℝ F₄) (h₅ : Differentiable ℝ F₅)
    (h₆ : Differentiable ℝ F₆) (s : NinePtStencil d) :
    del4Pt (discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆) s = 0 := by
  rw [del4Pt_def, grad4Pt1_discreteDiv4Pt h₁ h₂ h₃, grad4Pt2_discreteDiv4Pt h₁ h₄ h₅,
    grad4Pt3_discreteDiv4Pt h₂ h₄ h₆, grad4Pt4_discreteDiv4Pt h₃ h₅ h₆]
  simp only [pr9Pt1_fst, pr9Pt2_snd_fst, pr9Pt3_snd_snd_fst, pr9Pt4_snd_snd_snd]; abel
end DivGrads

/-- Rescaling a three-point discrete Lagrangian by `ρ ≠ 0`, adding a constant `c`, and adding a
differentiable discrete divergence yields a gauge-equivalent Lagrangian. -/
theorem isGaugeEquiv3Pt_scale_add_div_add_const {L : ThreePtDomain d → ℝ}
    (hL : Differentiable ℝ L) {ρ : ℝ} (hρ : ρ ≠ 0) (c : ℝ) {F₁ F₂ F₃ : FieldVec d → ℝ}
    (h₁ : Differentiable ℝ F₁) (h₂ : Differentiable ℝ F₂) (h₃ : Differentiable ℝ F₃) :
    IsGaugeEquiv3Pt (fun p ↦ ρ * L p + discreteDiv3Pt F₁ F₂ F₃ p + c) L := by
  refine ⟨ρ, hρ, fun s ↦ ?_⟩
  have hdiv := differentiable_discreteDiv3Pt h₁ h₂ h₃
  have hscale : Differentiable ℝ (fun p ↦ ρ * L p) := hL.const_smul ρ
  rw [del3Pt_add (hscale.fun_add hdiv) (differentiable_const c), del3Pt_const, add_zero,
    del3Pt_add hscale hdiv, del3Pt_discreteDiv3Pt h₁ h₂ h₃, add_zero, del3Pt_smul ρ hL]

/-- Rescaling a four-point discrete Lagrangian by `ρ ≠ 0`, adding a constant `c`, and adding a
differentiable discrete divergence yields a gauge-equivalent Lagrangian. -/
theorem isGaugeEquiv4Pt_scale_add_div_add_const {L : FourPtDomain d → ℝ}
    (hL : Differentiable ℝ L) {ρ : ℝ} (hρ : ρ ≠ 0) (c : ℝ) {F₁ F₂ F₃ F₄ F₅ F₆ : FieldVec d → ℝ}
    (h₁ : Differentiable ℝ F₁) (h₂ : Differentiable ℝ F₂) (h₃ : Differentiable ℝ F₃)
    (h₄ : Differentiable ℝ F₄) (h₅ : Differentiable ℝ F₅) (h₆ : Differentiable ℝ F₆) :
    IsGaugeEquiv4Pt (fun p ↦ ρ * L p + discreteDiv4Pt F₁ F₂ F₃ F₄ F₅ F₆ p + c) L := by
  refine ⟨ρ, hρ, fun s ↦ ?_⟩
  have hdiv := differentiable_discreteDiv4Pt h₁ h₂ h₃ h₄ h₅ h₆
  have hscale : Differentiable ℝ (fun p ↦ ρ * L p) := hL.const_smul ρ
  rw [del4Pt_add (hscale.fun_add hdiv) (differentiable_const c), del4Pt_const, add_zero,
    del4Pt_add hscale hdiv, del4Pt_discreteDiv4Pt h₁ h₂ h₃ h₄ h₅ h₆, add_zero, del4Pt_smul ρ hL]

private lemma gradient_inner_left (w x : FieldVec d) :
    gradient (fun y : FieldVec d ↦ inner ℝ w y) x = w := by
  have h : HasGradientAt (fun y : FieldVec d ↦ inner ℝ w y) w x := by
    rw [hasGradientAt_iff_hasFDerivAt]; exact (toDual ℝ (FieldVec d) w).hasFDerivAt
  exact h.gradient
private lemma differentiable_inner_left (w : FieldVec d) :
    Differentiable ℝ (fun y : FieldVec d ↦ inner ℝ w y) := (toDual ℝ (FieldVec d) w).differentiable

private lemma gaugeShift4Pt_props {L₀ : FourPtDomain d → ℝ} (hL₀ : Differentiable ℝ L₀)
    (w : FieldVec d) (c : ℝ) :
    let L : FourPtDomain d → ℝ := fun p ↦ L₀ p + discreteDiv4Pt (fun x ↦ inner ℝ w x)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) p + c
    Differentiable ℝ L ∧ IsGaugeEquiv4Pt L L₀ ∧ (∀ p, grad4Pt1 L p = grad4Pt1 L₀ p + w) ∧
      (∀ p, grad4Pt2 L p = grad4Pt2 L₀ p - w) ∧ (∀ p, grad4Pt3 L p = grad4Pt3 L₀ p) ∧
      (∀ p, grad4Pt4 L p = grad4Pt4 L₀ p) := by
  let F₁ : FieldVec d → ℝ := fun x ↦ inner ℝ w x
  let zF : FieldVec d → ℝ := fun _ ↦ 0
  let D : FourPtDomain d → ℝ := discreteDiv4Pt F₁ zF zF zF zF zF
  have hF₁ := differentiable_inner_left w; have h0 : Differentiable ℝ zF := differentiable_const 0
  have hD := differentiable_discreteDiv4Pt hF₁ h0 h0 h0 h0 h0; have hLD := hL₀.fun_add hD
  refine ⟨hLD.fun_add (differentiable_const c),
    by simpa [D, F₁, zF] using
      isGaugeEquiv4Pt_scale_add_div_add_const hL₀ one_ne_zero c hF₁ h0 h0 h0 h0 h0,
    fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [grad4Pt1_add (hLD p) (differentiable_const c p), grad4Pt1_const, add_zero,
      grad4Pt1_add (hL₀ p) (hD p), grad4Pt1_discreteDiv4Pt hF₁ h0 h0]
    simp only [zF, gradient_inner_left, gradient_const_zero, add_zero]
  · rw [grad4Pt2_add (hLD p) (differentiable_const c p), grad4Pt2_const, add_zero,
      grad4Pt2_add (hL₀ p) (hD p), grad4Pt2_discreteDiv4Pt hF₁ h0 h0]
    simp only [zF, gradient_inner_left, gradient_const_zero, add_zero]; abel
  · rw [grad4Pt3_add (hLD p) (differentiable_const c p), grad4Pt3_const, add_zero,
      grad4Pt3_add (hL₀ p) (hD p), grad4Pt3_discreteDiv4Pt h0 h0 h0]
    simp only [zF, gradient_const_zero, neg_zero, sub_zero, add_zero]
  · rw [grad4Pt4_add (hLD p) (differentiable_const c p), grad4Pt4_const, add_zero,
      grad4Pt4_add (hL₀ p) (hD p), grad4Pt4_discreteDiv4Pt h0 h0 h0]
    simp only [zF, gradient_const_zero, neg_zero, sub_zero, add_zero]

private lemma gaugeShift3Pt_props {L₀ : ThreePtDomain d → ℝ} (hL₀ : Differentiable ℝ L₀)
    (w : FieldVec d) (c : ℝ) :
    let L : ThreePtDomain d → ℝ := fun p ↦
      L₀ p + discreteDiv3Pt (fun x ↦ inner ℝ w x) (fun _ ↦ 0) (fun _ ↦ 0) p + c
    Differentiable ℝ L ∧ IsGaugeEquiv3Pt L L₀ ∧ (∀ p, grad3Pt1 L p = grad3Pt1 L₀ p + w) ∧
      (∀ p, grad3Pt2 L p = grad3Pt2 L₀ p - w) ∧ (∀ p, grad3Pt3 L p = grad3Pt3 L₀ p) := by
  let F₁ : FieldVec d → ℝ := fun x ↦ inner ℝ w x
  let zF : FieldVec d → ℝ := fun _ ↦ 0
  let D : ThreePtDomain d → ℝ := discreteDiv3Pt F₁ zF zF
  have hF₁ := differentiable_inner_left w; have h0 : Differentiable ℝ zF := differentiable_const 0
  have hD := differentiable_discreteDiv3Pt hF₁ h0 h0; have hLD := hL₀.fun_add hD
  refine ⟨hLD.fun_add (differentiable_const c),
    by simpa [D, F₁, zF] using isGaugeEquiv3Pt_scale_add_div_add_const hL₀ one_ne_zero c hF₁ h0 h0,
    fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [grad3Pt1_add (hLD p) (differentiable_const c p), grad3Pt1_const, add_zero,
      grad3Pt1_add (hL₀ p) (hD p), grad3Pt1_discreteDiv3Pt hF₁ h0]
    simp only [zF, gradient_inner_left, gradient_const_zero, add_zero]
  · rw [grad3Pt2_add (hLD p) (differentiable_const c p), grad3Pt2_const, add_zero,
      grad3Pt2_add (hL₀ p) (hD p), grad3Pt2_discreteDiv3Pt hF₁ h0]
    simp only [zF, gradient_inner_left, gradient_const_zero, add_zero]; abel
  · rw [grad3Pt3_add (hLD p) (differentiable_const c p), grad3Pt3_const, add_zero,
      grad3Pt3_add (hL₀ p) (hD p), grad3Pt3_discreteDiv3Pt h0 h0]
    simp only [zF, gradient_const_zero, neg_zero, sub_zero, add_zero]

/-- Gauge normalisation for four-point discrete Lagrangians (`prop:normaliseLd`): for any
differentiable `L₀`, stencil `s_b`, scalar `c_b`, and momentum `p_b`, there exists a
differentiable gauge-equivalent four-point Lagrangian `L` satisfying `L (pr9Pt1 s_b) = c_b` and
`mmMinus4Pt L s_b = p_b`. -/
theorem exists_gaugeEquiv_normalise4Pt_mmMinus {L₀ : FourPtDomain d → ℝ}
    (hL₀ : Differentiable ℝ L₀) (s_b : NinePtStencil d) (c_b : ℝ) (p_b : FieldVec d) :
    ∃ L : FourPtDomain d → ℝ, Differentiable ℝ L ∧ IsGaugeEquiv4Pt L L₀ ∧
      L (pr9Pt1 s_b) = c_b ∧ mmMinus4Pt L s_b = p_b := by
  let w := mmMinus4Pt L₀ s_b - p_b
  obtain ⟨hL, hgauge, hg1, _, hg3, _⟩ :=
    gaugeShift4Pt_props hL₀ w (c_b - L₀ (pr9Pt1 s_b) + inner ℝ w (s_b 1 - s_b 0))
  exact ⟨_, hL, hgauge,
    by simp only [discreteDiv4Pt_apply, pr9Pt1_def, sub_zero, add_zero, inner_sub_right]; ring,
    by rw [mmMinus4Pt_def, hg1, hg3]; simp only [w, mmMinus4Pt_def]; abel⟩

/-- Gauge normalisation for four-point discrete Lagrangians with `Mm⁺` (Remark after
`prop:normaliseLd`). -/
theorem exists_gaugeEquiv_normalise4Pt_mmPlus {L₀ : FourPtDomain d → ℝ}
    (hL₀ : Differentiable ℝ L₀) (s_b : NinePtStencil d) (c_b : ℝ) (p_b : FieldVec d) :
    ∃ L : FourPtDomain d → ℝ, Differentiable ℝ L ∧ IsGaugeEquiv4Pt L L₀ ∧
      L (pr9Pt1 s_b) = c_b ∧ mmPlus4Pt L s_b = p_b := by
  let w := mmPlus4Pt L₀ s_b - p_b
  obtain ⟨hL, hgauge, _, hg2, _, hg4⟩ :=
    gaugeShift4Pt_props hL₀ w (c_b - L₀ (pr9Pt1 s_b) + inner ℝ w (s_b 1 - s_b 0))
  exact ⟨_, hL, hgauge,
    by simp only [discreteDiv4Pt_apply, pr9Pt1_def, sub_zero, add_zero, inner_sub_right]; ring,
    by rw [mmPlus4Pt_def, hg2, hg4]; simp only [w, mmPlus4Pt_def]; abel⟩

/-- Gauge normalisation for three-point discrete Lagrangians with `Mm⁻`. -/
theorem exists_gaugeEquiv_normalise3Pt_mmMinus {L₀ : ThreePtDomain d → ℝ}
    (hL₀ : Differentiable ℝ L₀) (s_b : SevenPtStencil d) (c_b : ℝ) (p_b : FieldVec d) :
    ∃ L : ThreePtDomain d → ℝ, Differentiable ℝ L ∧ IsGaugeEquiv3Pt L L₀ ∧
      L (pr7Pt1 s_b) = c_b ∧ mmMinus3Pt L s_b = p_b := by
  let w := mmMinus3Pt L₀ s_b - p_b
  obtain ⟨hL, hgauge, hg1, _, hg3⟩ :=
    gaugeShift3Pt_props hL₀ w (c_b - L₀ (pr7Pt1 s_b) + inner ℝ w (s_b 1 - s_b 0))
  exact ⟨_, hL, hgauge,
    by simp only [discreteDiv3Pt_apply, pr7Pt1_def, sub_zero, add_zero, inner_sub_right]; ring,
    by rw [mmMinus3Pt_def, hg1, hg3]; simp only [w, mmMinus3Pt_def]; abel⟩

/-- Gauge normalisation for three-point discrete Lagrangians with `Mm⁺`. -/
theorem exists_gaugeEquiv_normalise3Pt_mmPlus {L₀ : ThreePtDomain d → ℝ}
    (hL₀ : Differentiable ℝ L₀) (s_b : SevenPtStencil d) (c_b : ℝ) (p_b : FieldVec d) :
    ∃ L : ThreePtDomain d → ℝ, Differentiable ℝ L ∧ IsGaugeEquiv3Pt L L₀ ∧
      L (pr7Pt1 s_b) = c_b ∧ mmPlus3Pt L s_b = p_b := by
  let w := mmPlus3Pt L₀ s_b - p_b
  obtain ⟨hL, hgauge, _, hg2, _⟩ :=
    gaugeShift3Pt_props hL₀ w (c_b - L₀ (pr7Pt1 s_b) + inner ℝ w (s_b 1 - s_b 0))
  exact ⟨_, hL, hgauge,
    by simp only [discreteDiv3Pt_apply, pr7Pt1_def, sub_zero, add_zero, inner_sub_right]; ring,
    by rw [mmPlus3Pt_def, hg2]; simp only [w, mmPlus3Pt_def]; abel⟩

/-- Single-point gauge normalisation for three-point discrete Lagrangians (Remark 1 of
`ConvergenceAnalysis.tex` for `eq:NormalisationThmLd3Pt`): for any differentiable `L₀`, point
`u_b : ThreePtDomain d`, scalar `r_b`, and vector `p_b`, there exists a differentiable
gauge-equivalent three-point Lagrangian `L` satisfying `L u_b = r_b` and `grad3Pt2 L u_b = p_b`. -/
theorem exists_gaugeEquiv_normalise3Pt_at {L₀ : ThreePtDomain d → ℝ}
    (hL₀ : Differentiable ℝ L₀) (u_b : ThreePtDomain d) (r_b : ℝ) (p_b : FieldVec d) :
    ∃ L : ThreePtDomain d → ℝ, Differentiable ℝ L ∧ IsGaugeEquiv3Pt L L₀ ∧
      L u_b = r_b ∧ grad3Pt2 L u_b = p_b := by
  let w := grad3Pt2 L₀ u_b - p_b
  obtain ⟨hL, hgauge, _, hg2, _⟩ :=
    gaugeShift3Pt_props hL₀ w (r_b - L₀ u_b + inner ℝ w (u_b.2.1 - u_b.1))
  exact ⟨_, hL, hgauge,
    by simp only [discreteDiv3Pt_def, sub_zero, add_zero, inner_sub_right]; ring,
    by rw [hg2]; simp only [w]; abel⟩
end GaugeAndNormalisation

/-! ### Non-Vacuity Witnesses (`d = 2`) -/

section NonVacuity
/-- Concrete quadratic three-point discrete Lagrangian in `d = 2` (isotropic discrete wave
Lagrangian with unit mesh spacing): `L(u, u⁺, u₊) = ½‖u⁺ - u‖² - ½‖u₊ - u‖² - ½‖u‖²`. -/
noncomputable def quadraticWave3Pt (p : ThreePtDomain 2) : ℝ :=
  (1 / 2 : ℝ) * ‖p.2.1 - p.1‖ ^ 2 - (1 / 2 : ℝ) * ‖p.2.2 - p.1‖ ^ 2 - (1 / 2 : ℝ) * ‖p.1‖ ^ 2
theorem quadraticWave3Pt_def (p : ThreePtDomain 2) :
    quadraticWave3Pt p = (1 / 2 : ℝ) * ‖p.2.1 - p.1‖ ^ 2 -
      (1 / 2 : ℝ) * ‖p.2.2 - p.1‖ ^ 2 - (1 / 2 : ℝ) * ‖p.1‖ ^ 2 := rfl
private lemma differentiable_norm_sq_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → FieldVec 2} (hf : Differentiable ℝ f) : Differentiable ℝ (fun x ↦ ‖f x‖ ^ 2) := by
  have heq : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ inner ℝ (f x) (f x) :=
    funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
  rw [heq]; exact Differentiable.inner ℝ hf hf

/-- `quadraticWave3Pt` is everywhere Fréchet differentiable. -/
theorem differentiable_quadraticWave3Pt : Differentiable ℝ quadraticWave3Pt := by
  have hp2 : Differentiable ℝ (fun p : ThreePtDomain 2 ↦ p.2.1) :=
    differentiable_fst.comp differentiable_snd
  have hp3 : Differentiable ℝ (fun p : ThreePtDomain 2 ↦ p.2.2) :=
    differentiable_snd.comp differentiable_snd
  exact (((differentiable_norm_sq_fun (hp2.fun_sub differentiable_fst)).const_smul
    (1 / 2 : ℝ)).fun_sub ((differentiable_norm_sq_fun (hp3.fun_sub differentiable_fst)).const_smul
      (1 / 2 : ℝ))).fun_sub ((differentiable_norm_sq_fun differentiable_fst).const_smul (1 / 2 : ℝ))

/-- Non-vacuity witness for three-point normalisation (`d = 2`): `quadraticWave3Pt` admits a
distinct, gauge-equivalent normalised three-point Lagrangian with prescribed value `1` and nonzero
conjugate momentum `(1, 1)` at the zero stencil. -/
theorem nonvacuity_quadraticWave_normalise :
    let e : FieldVec 2 := WithLp.toLp 2 ![1, 1]
    ∃ L : ThreePtDomain 2 → ℝ, Differentiable ℝ L ∧ IsGaugeEquiv3Pt L quadraticWave3Pt ∧
      L ≠ quadraticWave3Pt ∧ L (0, 0, 0) = 1 ∧ mmMinus3Pt L 0 = e := by
  obtain ⟨L, hL, hgauge, hval, hmm⟩ := exists_gaugeEquiv_normalise3Pt_mmMinus
    differentiable_quadraticWave3Pt (0 : SevenPtStencil 2) 1 (WithLp.toLp 2 ![1, 1])
  refine ⟨L, hL, hgauge, fun hEq ↦ ?_, by simpa [pr7Pt1_def] using hval, hmm⟩
  have h0 : L (0, 0, 0) = 0 := by rw [hEq]; simp [quadraticWave3Pt_def]
  have h1 : L (0, 0, 0) = 1 := by simpa [pr7Pt1_def] using hval
  linarith

/-- Non-vacuity witness for four-point normalisation (`d = 2`): the embedded quadratic wave
Lagrangian admits a distinct, gauge-equivalent four-point Lagrangian with prescribed value `1`
and nonzero `Mm⁻` at the zero nine-point stencil. -/
theorem nonvacuity_fourPt_normalise :
    let e : FieldVec 2 := WithLp.toLp 2 ![1, 1]
    ∃ L : FourPtDomain 2 → ℝ, Differentiable ℝ L ∧ IsGaugeEquiv4Pt L (embed3To4 quadraticWave3Pt) ∧
      L ≠ embed3To4 quadraticWave3Pt ∧ L (0, 0, 0, 0) = 1 ∧ mmMinus4Pt L 0 = e := by
  have hEmb : Differentiable ℝ (embed3To4 quadraticWave3Pt) :=
    differentiable_quadraticWave3Pt.comp (differentiable_fst.prodMk
      ((differentiable_fst.comp differentiable_snd).prodMk
        (differentiable_fst.comp (differentiable_snd.comp differentiable_snd))))
  obtain ⟨L, hL, hgauge, hval, hmm⟩ := exists_gaugeEquiv_normalise4Pt_mmMinus
    hEmb (0 : NinePtStencil 2) 1 (WithLp.toLp 2 ![1, 1])
  refine ⟨L, hL, hgauge, fun hEq ↦ ?_, by simpa [pr9Pt1_def] using hval, hmm⟩
  have h0 : L (0, 0, 0, 0) = 0 := by rw [hEq]; simp [quadraticWave3Pt_def]
  have h1 : L (0, 0, 0, 0) = 1 := by simpa [pr9Pt1_def] using hval
  linarith

end NonVacuity
end Papers.arxiv_2407_07642
end

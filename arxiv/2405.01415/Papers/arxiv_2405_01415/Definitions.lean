module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Kucharski, "Dimension-free estimates
   for positivity-preserving Riesz transforms related to Schr\"odinger operators with certain
   potentials", arXiv:2405.01415, https://arxiv.org/abs/2405.01415 (DOI:
   https://doi.org/10.4064/sm250507-8-1, Studia Mathematica). Original paper copyright (c)
   2026 Maciej Kucharski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanStayBall
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Definitions of Coordinate Schrödinger Potentials, Semigroups, and Riesz Transforms

This module formalizes the core definitions from Sections 1–2 of Maciej Kucharski,
*Dimension-free estimates for positivity-preserving Riesz transforms related to Schrödinger
operators with certain potentials* (`arXiv:2405.01415`), using Euclidean space
`EuclideanSpace ℝ (Fin d)` and the canonical Wiener spaces `piGluedWienerMeasure (Fin d)` and
`stdWienerInfinitePi`:

1. **Coordinate-separable potentials (`\label{eq:V}`, `\label{eq:VmM}`)**: `IsCoordPotential`,
   `totalPotential`, and the 1D coordinate slice `coordPotentialVal`.
2. **Feynman–Kac semigroups (`\label{eq:feynman-kac2}`, `\label{eq:feynman-kac3}`)**:
   `schrodingerSemigroup` (`e^{-tL}`), `schrodingerSemigroup1D` (`e^{-tL_i}`), joint measurability,
   Wiener-space law-invariance (`schrodingerSemigroup1D_eq_of_isBrownianReal`,
   `schrodingerSemigroup_eq_of_isIndepBrownian`), nonnegativity, monotonicity, `t`-antitonicity on
   constant `1`, and `L^\infty` positivity reduction.
3. **Positivity-preserving Riesz transform and adjoint (`\label{eq:RV}`, `\label{eq:RV2}`,
   `\label{eq:L1def}`)**: `rieszTransform` and `adjointRieszPotential`.
4. **Harmonic oscillator witness**: `harmonicOscillatorPotential` on `ℝ³` (`α = 2`, `m = M = 1`).

## Main declarations

* `Papers.«arxiv-2405.01415».totalPotential`,
  `Papers.«arxiv-2405.01415».IsCoordPotential`,
  `Papers.«arxiv-2405.01415».coordPotentialVal`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup1D`,
  `Papers.«arxiv-2405.01415».rieszTransform`,
  `Papers.«arxiv-2405.01415».adjointRieszPotential`,
  `Papers.«arxiv-2405.01415».adjointRieszPotential_one_eq`.
* `Papers.«arxiv-2405.01415».measurable_intervalIntegral_left`,
  `Papers.«arxiv-2405.01415».intervalIntegrable_along_continuousPath`,
  `Papers.«arxiv-2405.01415».measurable_pathIntegral_prod`,
  `Papers.«arxiv-2405.01415».measurable_totalPathIntegral_prod`,
  `Papers.«arxiv-2405.01415».measurable_schrodingerSemigroup1D_integrand`,
  `Papers.«arxiv-2405.01415».measurable_schrodingerSemigroup_integrand`.
* `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_eq_of_isBrownianReal`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_eq_of_isIndepBrownian`,
  `Papers.«arxiv-2405.01415».map_displaced_piGluedWienerProcess_absolutelyContinuous`.
* `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_nonneg`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_nonneg`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_mono`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_mono`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_one_le_one`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_one_le_one`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_one_antitone`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_one_antitone`,
  `Papers.«arxiv-2405.01415».abs_schrodingerSemigroup_le_eLpNorm_mul`.
* `Papers.«arxiv-2405.01415».harmonicOscillatorPotential`,
  `Papers.«arxiv-2405.01415».harmonicOscillator_isCoordPotential`,
  `Papers.«arxiv-2405.01415».totalPotential_harmonicOscillator`.

## Source correspondence

* `schrodinger_dimfree5.tex`:
  `\label{eq:RV}`, `\label{eq:V}`, `\label{eq:VmM}`, `\label{eq:feynman-kac2}`,
  `\label{eq:feynman-kac3}`, `\label{eq:RV2}`, `\label{eq:L1def}`, and the harmonic oscillator
  example (Section 1, lines 133–134).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_01415

section Potentials

variable {d : ℕ}

/-- Total coordinate-separable potential `V(x) = ∑ i, V_i(x)` on `EuclideanSpace ℝ (Fin d)`
(`\label{eq:V}`). -/
def totalPotential (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, Vᵢ i x

/-- Definitional unfolding of `totalPotential`. -/
theorem totalPotential_def (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    totalPotential Vᵢ x = ∑ i : Fin d, Vᵢ i x := rfl

/-- Pointwise evaluation of `totalPotential`. -/
@[simp, grind =]
theorem totalPotential_apply (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    totalPotential Vᵢ x = ∑ i : Fin d, Vᵢ i x := rfl

/-- Predicate expressing that `Vᵢ` satisfies the coordinate-separable power-growth assumptions
of `\label{eq:V}`–`\label{eq:VmM}`: each `Vᵢ i` is Borel measurable, depends only on the `i`-th
coordinate `x i`, and satisfies `m * |x i| ^ α ≤ Vᵢ i x ≤ M * |x i| ^ α`. -/
def IsCoordPotential (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (m M α : ℝ) : Prop :=
  (∀ i : Fin d, Measurable (Vᵢ i)) ∧
    (∀ i : Fin d, ∀ x y : EuclideanSpace ℝ (Fin d), x i = y i → Vᵢ i x = Vᵢ i y) ∧
    (∀ i : Fin d, ∀ x : EuclideanSpace ℝ (Fin d),
      m * |x i| ^ α ≤ Vᵢ i x ∧ Vᵢ i x ≤ M * |x i| ^ α)

/-- Definitional unfolding of `IsCoordPotential`. -/
theorem isCoordPotential_def (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (m M α : ℝ) :
    IsCoordPotential Vᵢ m M α =
      ((∀ i : Fin d, Measurable (Vᵢ i)) ∧
        (∀ i : Fin d, ∀ x y : EuclideanSpace ℝ (Fin d), x i = y i → Vᵢ i x = Vᵢ i y) ∧
        (∀ i : Fin d, ∀ x : EuclideanSpace ℝ (Fin d),
          m * |x i| ^ α ≤ Vᵢ i x ∧ Vᵢ i x ≤ M * |x i| ^ α)) := rfl

/-- Characterization equivalence for `IsCoordPotential`. -/
@[simp, grind =]
theorem isCoordPotential_iff {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} :
    IsCoordPotential Vᵢ m M α ↔
      (∀ i : Fin d, Measurable (Vᵢ i)) ∧
        (∀ i : Fin d, ∀ x y : EuclideanSpace ℝ (Fin d), x i = y i → Vᵢ i x = Vᵢ i y) ∧
        (∀ i : Fin d, ∀ x : EuclideanSpace ℝ (Fin d),
          m * |x i| ^ α ≤ Vᵢ i x ∧ Vᵢ i x ≤ M * |x i| ^ α) := Iff.rfl

/-- One-dimensional potential slice `r ↦ Vᵢ i (EuclideanSpace.single i r)`. -/
def coordPotentialVal (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (r : ℝ) : ℝ :=
  Vᵢ i (EuclideanSpace.single i r)

/-- Definitional unfolding of `coordPotentialVal`. -/
theorem coordPotentialVal_def (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (r : ℝ) :
    coordPotentialVal Vᵢ i r = Vᵢ i (EuclideanSpace.single i r) := rfl

namespace IsCoordPotential

variable {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}

/-- Each component potential `Vᵢ i` is Borel measurable. -/
theorem measurable (hV : IsCoordPotential Vᵢ m M α) (i : Fin d) : Measurable (Vᵢ i) := hV.1 i

/-- Total potential `totalPotential Vᵢ` is Borel measurable. -/
theorem measurable_totalPotential (hV : IsCoordPotential Vᵢ m M α) :
    Measurable (totalPotential Vᵢ) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ hV.measurable i

/-- Component `Vᵢ i` depends only on the `i`-th coordinate. -/
theorem coord_eq (hV : IsCoordPotential Vᵢ m M α) (i : Fin d)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x i = y i) : Vᵢ i x = Vᵢ i y :=
  hV.2.1 i x y hxy

/-- Recover `Vᵢ i x` from the 1D slice `coordPotentialVal Vᵢ i (x i)`. -/
theorem eq_coordPotentialVal (hV : IsCoordPotential Vᵢ m M α) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Vᵢ i x = coordPotentialVal Vᵢ i (x i) :=
  hV.coord_eq i (by simp [EuclideanSpace.single])

/-- Measurability of the 1D slice `coordPotentialVal Vᵢ i`. -/
theorem measurable_coordPotentialVal (hV : IsCoordPotential Vᵢ m M α) (i : Fin d) :
    Measurable (coordPotentialVal Vᵢ i) := by
  have hsingle : Continuous (fun r : ℝ ↦ EuclideanSpace.single i r) := by
    change Continuous (fun r : ℝ ↦ WithLp.toLp 2 (Pi.single (M := fun _ : Fin d ↦ ℝ) i r))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_single (A := fun _ : Fin d ↦ ℝ) i)
  exact (hV.measurable i).comp hsingle.measurable

/-- Lower power bound `m * |x i| ^ α ≤ Vᵢ i x`. -/
theorem lower_bound (hV : IsCoordPotential Vᵢ m M α) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : m * |x i| ^ α ≤ Vᵢ i x :=
  (hV.2.2 i x).1

/-- Upper power bound `Vᵢ i x ≤ M * |x i| ^ α`. -/
theorem upper_bound (hV : IsCoordPotential Vᵢ m M α) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : Vᵢ i x ≤ M * |x i| ^ α :=
  (hV.2.2 i x).2

/-- 1D lower bound `m * |r| ^ α ≤ coordPotentialVal Vᵢ i r`. -/
theorem coordPotentialVal_lower (hV : IsCoordPotential Vᵢ m M α) (i : Fin d) (r : ℝ) :
    m * |r| ^ α ≤ coordPotentialVal Vᵢ i r := by
  simpa [coordPotentialVal, EuclideanSpace.single, PiLp.single_apply] using
    hV.lower_bound i (EuclideanSpace.single i r)

/-- 1D upper bound `coordPotentialVal Vᵢ i r ≤ M * |r| ^ α`. -/
theorem coordPotentialVal_upper (hV : IsCoordPotential Vᵢ m M α) (i : Fin d) (r : ℝ) :
    coordPotentialVal Vᵢ i r ≤ M * |r| ^ α := by
  simpa [coordPotentialVal, EuclideanSpace.single, PiLp.single_apply] using
    hV.upper_bound i (EuclideanSpace.single i r)

/-- Nonnegativity of each component `Vᵢ i` whenever `0 ≤ m`. -/
theorem nonneg (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ Vᵢ i x :=
  le_trans (mul_nonneg hm (Real.rpow_nonneg (abs_nonneg (x i)) α)) (hV.lower_bound i x)

/-- Nonnegativity of `coordPotentialVal Vᵢ i r` whenever `0 ≤ m`. -/
theorem coordPotentialVal_nonneg (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (i : Fin d)
    (r : ℝ) : 0 ≤ coordPotentialVal Vᵢ i r :=
  hV.nonneg hm i _

/-- Nonnegativity of `totalPotential Vᵢ x` whenever `0 ≤ m`. -/
theorem totalPotential_nonneg (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ totalPotential Vᵢ x :=
  Finset.sum_nonneg fun i _ ↦ hV.nonneg hm i x

end IsCoordPotential

end Potentials

section SemigroupDefinitions

/-- Joint `(t, ω) ↦ gluedWienerProcess t ω` measurability. -/
theorem measurable_uncurry_gluedWienerProcess :
    Measurable (Function.uncurry fun (t : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) ↦
      gluedWienerProcess t ω) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω ↦ continuous_gluedWienerProcess ω)
    (fun t ↦ measurable_gluedWienerProcess t)

/-- Joint `(t, ω) ↦ piGluedWienerProcess (Fin d) i t ω` measurability for each coordinate `i`. -/
theorem measurable_uncurry_piGluedWienerProcess (d : ℕ) (i : Fin d) :
    Measurable (Function.uncurry fun (t : ℝ≥0) (ω : Fin d → ℕ → C(unitInterval, ℝ)) ↦
      piGluedWienerProcess (Fin d) i t ω) := by
  have hfun : (Function.uncurry fun (t : ℝ≥0) (ω : Fin d → ℕ → C(unitInterval, ℝ)) ↦
      piGluedWienerProcess (Fin d) i t ω) =
      fun p ↦ gluedWienerProcess p.1 (p.2 i) := by
    ext p
    exact piGluedWienerProcess_apply (Fin d) i p.1 p.2
  rw [hfun]
  exact measurable_uncurry_gluedWienerProcess.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Multidimensional Feynman–Kac Schrödinger semigroup `e^{-tL} f(x)` (`\label{eq:feynman-kac2}`)
defined on `EuclideanSpace ℝ (Fin d)` using canonical `d`-dimensional Brownian motion
`piGluedWienerProcess (Fin d)` under `piGluedWienerMeasure (Fin d)`. -/
def schrodingerSemigroup {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
    totalPotential Vᵢ
      (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
    f (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)
      ∂piGluedWienerMeasure (Fin d)

/-- Definitional unfolding of `schrodingerSemigroup`. -/
theorem schrodingerSemigroup_def {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t f x =
      ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        f (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)
          ∂piGluedWienerMeasure (Fin d) := rfl

/-- One-dimensional coordinate Feynman–Kac semigroup `e^{-tL_i} f(x)` (`\label{eq:feynman-kac3}`)
using canonical 1D Brownian motion `gluedWienerProcess` under `stdWienerInfinitePi`. -/
def schrodingerSemigroup1D {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
    coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
    EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω)
      ∂stdWienerInfinitePi

/-- Definitional unfolding of `schrodingerSemigroup1D`. -/
theorem schrodingerSemigroup1D_def {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup1D Vᵢ i t f x =
      ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω)
          ∂stdWienerInfinitePi := rfl

/-- Positivity-preserving Riesz transform `R_V^a f(x) = V(x)^a L^{-a} f(x)`
(`\label{eq:RV}`, `\label{eq:RV2}`). -/
def rieszTransform {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (totalPotential Vᵢ x ^ a / Real.Gamma a) *
    ∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t f x * t ^ (a - 1)

/-- Definitional unfolding of `rieszTransform`. -/
theorem rieszTransform_def {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszTransform Vᵢ a f x =
      (totalPotential Vᵢ x ^ a / Real.Gamma a) *
        ∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t f x * t ^ (a - 1) := rfl

/-- Formal adjoint Riesz potential `L^{-a}(V^a f)(x)` (`\label{eq:L1def}` / Sec. 5). -/
def adjointRieszPotential {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.Gamma a)⁻¹ *
    ∫ t in Set.Ioi (0 : ℝ),
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a * f y) x * t ^ (a - 1)

/-- Definitional unfolding of `adjointRieszPotential`. -/
theorem adjointRieszPotential_def {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointRieszPotential Vᵢ a f x =
      (Real.Gamma a)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a * f y) x *
            t ^ (a - 1) := rfl

/-- Specializing `adjointRieszPotential` at `f = 1` recovers `\label{eq:L1def}`:
`L^{-a}(V^a)(x) = Γ(a)⁻¹ ∫₀^∞ e^{-tL}(V^a)(x) t^{a - 1} dt`. -/
theorem adjointRieszPotential_one_eq {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointRieszPotential Vᵢ a (fun _ ↦ 1) x =
      (Real.Gamma a)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1) := by
  simp [adjointRieszPotential_def]

end SemigroupDefinitions

section MeasurabilityAndIntegrability

variable {d : ℕ}

/-- Measurability of a parameter-dependent interval integral `x ↦ ∫ s in a..b, f s x` whenever
`(s, x) ↦ f s x` is jointly measurable into `ℝ`. -/
theorem measurable_intervalIntegral_left {α : Type*} [MeasurableSpace α]
    {f : ℝ → α → ℝ} (hf : Measurable (Function.uncurry f)) (a b : ℝ) :
    Measurable (fun x : α ↦ ∫ s in a..b, f s x) := by
  have heq : (fun x : α ↦ ∫ s in a..b, f s x) =
      fun x : α ↦ (∫ s in Ioc a b, f s x) - ∫ s in Ioc b a, f s x := rfl
  rw [heq]
  have h1 : StronglyMeasurable (fun x : α ↦ ∫ s in Ioc a b, f s x) := by
    simpa only [Function.uncurry] using
      hf.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc a b))
  have h2 : StronglyMeasurable (fun x : α ↦ ∫ s in Ioc b a, f s x) := by
    simpa only [Function.uncurry] using
      hf.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc b a))
  exact (h1.sub h2).measurable

/-- Interval integrability of `s ↦ g (x + B s.toNNReal)` for any Borel measurable `g` bounded
above by `M * |r| ^ α` along any continuous path `B : ℝ≥0 → ℝ`. -/
theorem intervalIntegrable_along_continuousPath {g : ℝ → ℝ} (hg : Measurable g)
    {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hg_nn : ∀ r, 0 ≤ g r) (hg_bd : ∀ r, g r ≤ M * |r| ^ α)
    {B : ℝ≥0 → ℝ} (hB : Continuous B) (x a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ g (x + B s.toNNReal)) volume a b := by
  have hcont : Continuous fun s : ℝ ↦ x + B s.toNNReal :=
    continuous_const.add (hB.comp continuous_real_toNNReal)
  have hcont_abs : Continuous fun s : ℝ ↦ |x + B s.toNNReal| := continuous_abs.comp hcont
  obtain ⟨R, hR⟩ :=
    (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hcont_abs.continuousOn
  have hbound : ∀ s ∈ uIcc a b, ‖g (x + B s.toNNReal)‖ ≤ M * (max R 0) ^ α := by
    intro s hs
    have hRs : |x + B s.toNNReal| ≤ max R 0 := by
      simpa only [Real.norm_eq_abs, abs_abs] using (hR s hs).trans (le_max_left _ _)
    rw [Real.norm_of_nonneg (hg_nn _)]
    exact (hg_bd _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hRs hα.le) hM)
  refine (intervalIntegrable_const (c := M * (max R 0) ^ α)).mono_fun'
    (hg.comp hcont.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  exact hbound s (uIoc_subset_uIcc hs)

/-- Nonnegativity of the Feynman–Kac path integral `∫ s in 0..t, g (x + B s.toNNReal)` for `0 ≤ t`
and nonnegative `g`. -/
theorem pathIntegral_nonneg {g : ℝ → ℝ} (hg_nn : ∀ r, 0 ≤ g r) (B : ℝ≥0 → ℝ)
    {x t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ s in (0 : ℝ)..t, g (x + B s.toNNReal) :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ hg_nn _

/-- Joint measurability of `p ↦ ∫ s in 0..t, g (p.1 + gluedWienerProcess s.toNNReal p.2)` on
`ℝ × (ℕ → C(unitInterval, ℝ))`. -/
theorem measurable_pathIntegral_prod {g : ℝ → ℝ} (hg : Measurable g) (t : ℝ) :
    Measurable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      ∫ s in (0 : ℝ)..t, g (p.1 + gluedWienerProcess s.toNNReal p.2)) := by
  have hm_joint : Measurable (fun q : ℝ × (ℝ × (ℕ → C(unitInterval, ℝ))) ↦
      g (q.2.1 + gluedWienerProcess q.1.toNNReal q.2.2)) := by
    refine hg.comp (Measurable.add (measurable_fst.comp measurable_snd) ?_)
    exact measurable_uncurry_gluedWienerProcess.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  exact measurable_intervalIntegral_left
    (f := fun s (p : ℝ × (ℕ → C(unitInterval, ℝ))) ↦
      g (p.1 + gluedWienerProcess s.toNNReal p.2))
    hm_joint 0 t

/-- Joint measurability in `(x, ω)` of the `d`-dimensional coordinate path integral
`∫ s in 0..t, totalPotential Vᵢ (x + W_s(ω))` on `EuclideanSpace ℝ (Fin d) × _`. -/
theorem measurable_totalPathIntegral_prod {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (t : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
      ∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + piGluedWienerProcess (Fin d) i s.toNNReal p.2)) := by
  have hm_joint :
      Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ))) ↦
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
          q.2.1 i + piGluedWienerProcess (Fin d) i q.1.toNNReal q.2.2)) := by
    refine hV.measurable_totalPotential.comp ?_
    refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp ?_
    refine Measurable.of_eval fun i ↦ ?_
    refine ((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_fst.comp measurable_snd)).add ?_
    have hfun :
        (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ))) ↦
          piGluedWienerProcess (Fin d) i q.1.toNNReal q.2.2) =
        fun q ↦ gluedWienerProcess q.1.toNNReal (q.2.2 i) := by
      ext q; exact piGluedWienerProcess_apply (Fin d) i q.1.toNNReal q.2.2
    rw [hfun]
    exact measurable_uncurry_gluedWienerProcess.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  exact measurable_intervalIntegral_left
    (f := fun s (p : EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ))) ↦
      totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
        p.1 i + piGluedWienerProcess (Fin d) i s.toNNReal p.2))
    hm_joint 0 t

/-- Measurability of `(x, ω) ↦ coordUpdateSlice f x i (x i + gluedWienerProcess t ω)`. -/
theorem measurable_coordUpdateSlice_prod {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (i : Fin d) (t : ℝ≥0) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → C(unitInterval, ℝ)) ↦
      EuclideanSpace.coordUpdateSlice f p.1 i (p.1 i + gluedWienerProcess t p.2)) := by
  classical
  have hfun : (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → C(unitInterval, ℝ)) ↦
      EuclideanSpace.coordUpdateSlice f p.1 i (p.1 i + gluedWienerProcess t p.2)) =
      fun p ↦ f (WithLp.toLp 2 fun j : Fin d ↦
        if j = i then p.1 i + gluedWienerProcess t p.2 else p.1 j) := by
    ext p
    simp only [EuclideanSpace.coordUpdateSlice_def]
    congr 2; ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hfun]
  refine hf.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp ?_)
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : j = i
  · simp only [hj, ite_true]
    exact ((EuclideanSpace.proj i).continuous.measurable.comp measurable_fst).add
      ((measurable_gluedWienerProcess t).comp measurable_snd)
  · simp only [hj, ite_false]
    exact (EuclideanSpace.proj j).continuous.measurable.comp measurable_fst

/-- Joint measurability of `(x, ω) ↦ schrodingerSemigroup1D` integrand for measurable `f`. -/
theorem measurable_schrodingerSemigroup1D_integrand {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (i : Fin d) (t : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → C(unitInterval, ℝ)) ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (p.1 i + gluedWienerProcess s.toNNReal p.2))) *
      EuclideanSpace.coordUpdateSlice f p.1 i (p.1 i + gluedWienerProcess t.toNNReal p.2)) := by
  have hm_int : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → C(unitInterval, ℝ)) ↦
      ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i (p.1 i + gluedWienerProcess s.toNNReal p.2)) :=
    (measurable_pathIntegral_prod (hV.measurable_coordPotentialVal i) t).comp
      (((EuclideanSpace.proj i).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  exact (Real.continuous_exp.measurable.comp hm_int.neg).mul
    (measurable_coordUpdateSlice_prod hf i t.toNNReal)

/-- Joint measurability of `(x, ω) ↦ schrodingerSemigroup` integrand for measurable `f`. -/
theorem measurable_schrodingerSemigroup_integrand {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (t : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + piGluedWienerProcess (Fin d) i s.toNNReal p.2))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + piGluedWienerProcess (Fin d) i t.toNNReal p.2)) := by
  have hm_exp : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + piGluedWienerProcess (Fin d) i s.toNNReal p.2)))) :=
    Real.continuous_exp.measurable.comp (measurable_totalPathIntegral_prod hV t).neg
  have hm_f : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
      f (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + piGluedWienerProcess (Fin d) i t.toNNReal p.2)) := by
    refine hf.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp ?_)
    refine Measurable.of_eval fun i ↦ ?_
    refine ((EuclideanSpace.proj i).continuous.measurable.comp measurable_fst).add ?_
    have hfun : (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ)) ↦
        piGluedWienerProcess (Fin d) i t.toNNReal p.2) =
        fun p ↦ gluedWienerProcess t.toNNReal (p.2 i) := by
      ext p; exact piGluedWienerProcess_apply (Fin d) i t.toNNReal p.2
    rw [hfun]
    exact (measurable_gluedWienerProcess t.toNNReal).comp
      ((measurable_pi_apply i).comp measurable_snd)
  exact hm_exp.mul hm_f

end MeasurabilityAndIntegrability

section LawInvarianceAndAbsoluteContinuity

private lemma map_continuousRestrict_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmB : ∀ t, Measurable (B t)) (T : ℝ) :
    let R₁ : Ω → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω ↦
      ⟨fun s ↦ B s.1.toNNReal ω,
        (hcont ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    let R₂ : (ℕ → C(unitInterval, ℝ)) → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω ↦
      ⟨fun s ↦ gluedWienerProcess s.1.toNNReal ω,
        (continuous_gluedWienerProcess ω).comp
          (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    P.map R₁ = stdWienerInfinitePi.map R₂ := by
  classical
  intro R₁ R₂
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmR₁ : Measurable R₁ :=
    (ContinuousMap.measurable_iff_eval_of_dense
      (dense_univ : Dense (Set.univ : Set (Icc 0 T)))).mpr
      fun s _ ↦ hmB s.1.toNNReal
  have hmR₂ : Measurable R₂ :=
    (ContinuousMap.measurable_iff_eval_of_dense
      (dense_univ : Dense (Set.univ : Set (Icc 0 T)))).mpr
      fun s _ ↦ measurable_gluedWienerProcess s.1.toNNReal
  have : IsProbabilityMeasure (P.map R₁) :=
    ⟨by rw [Measure.map_apply hmR₁ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun J ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset J) hmR₁,
    Measure.map_map (ContinuousMap.measurable_evalFinset J) hmR₂]
  let I : Finset ℝ≥0 := J.image (fun s : Set.Icc (0 : ℝ) T ↦ s.1.toNNReal)
  let ψ : (I → ℝ) → (J → ℝ) := fun y s ↦ y ⟨s.1.1.toNNReal, Finset.mem_image_of_mem _ s.2⟩
  have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hm_r₁ : Measurable (fun ω ↦ I.restrict fun u ↦ B u ω) :=
    (Finset.measurable_restrict I).comp (Measurable.of_eval hmB)
  have hm_r₂ : Measurable (fun ω ↦ I.restrict fun u ↦ gluedWienerProcess u ω) :=
    (Finset.measurable_restrict I).comp
      (Measurable.of_eval fun u ↦ measurable_gluedWienerProcess u)
  have hc1 : ContinuousMap.evalFinset J ∘ R₁ = ψ ∘ (fun ω ↦ I.restrict fun u ↦ B u ω) := by
    ext ω s; simp [ContinuousMap.evalFinset_apply, ψ, R₁]
  have hc2 : ContinuousMap.evalFinset J ∘ R₂ =
      ψ ∘ (fun ω ↦ I.restrict fun u ↦ gluedWienerProcess u ω) := by
    ext ω s; simp [ContinuousMap.evalFinset_apply, ψ, R₂]
  rw [hc1, hc2, ← Measure.map_map hψ hm_r₁, ← Measure.map_map hψ hm_r₂,
    (hB.hasLaw I).map_eq, (isPreBrownianReal_gluedWienerProcess.hasLaw I).map_eq]

/-- **Law-invariance of `schrodingerSemigroup1D`**: evaluating `e^{-tL_i} f(x)` along any 1D
continuous Brownian motion `(Ω, P, B)` with measurable marginals gives `schrodingerSemigroup1D`. -/
theorem schrodingerSemigroup1D_eq_of_isBrownianReal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hcont : ∀ ω, Continuous (B · ω)) (hmB : ∀ t, Measurable (B t))
    (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (i : Fin d) {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + B s.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice f x i (x i + B t.toNNReal ω) ∂P =
      schrodingerSemigroup1D Vᵢ i t f x := by
  classical
  let T : ℝ := max t 1
  have h0T : (0 : ℝ) ≤ T := le_trans zero_le_one (le_max_right _ _)
  have htT : t ≤ T := le_max_left _ _
  let R₁ : Ω → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω ↦
    ⟨fun s ↦ B s.1.toNNReal ω,
      (hcont ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  let R₂ : (ℕ → C(unitInterval, ℝ)) → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω ↦
    ⟨fun s ↦ gluedWienerProcess s.1.toNNReal ω,
      (continuous_gluedWienerProcess ω).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  have hmR₁ : Measurable R₁ :=
    (ContinuousMap.measurable_iff_eval_of_dense
      (dense_univ : Dense (Set.univ : Set (Icc 0 T)))).mpr
      fun s _ ↦ hmB s.1.toNNReal
  have hmR₂ : Measurable R₂ :=
    (ContinuousMap.measurable_iff_eval_of_dense
      (dense_univ : Dense (Set.univ : Set (Icc 0 T)))).mpr
      fun s _ ↦ measurable_gluedWienerProcess s.1.toNNReal
  have hlaw_eq : P.map R₁ = stdWienerInfinitePi.map R₂ :=
    map_continuousRestrict_eq hB.toIsPreBrownianReal hcont hmB T
  have hcont_evalProj : Continuous (fun q : ℝ × C(Set.Icc (0 : ℝ) T, ℝ) ↦
      q.2 (Set.projIcc 0 T h0T q.1)) :=
    ContinuousEval.continuous_eval.comp (Continuous.prodMk continuous_snd
      ((continuous_projIcc (a := (0 : ℝ)) (b := T) (h := h0T)).comp continuous_fst))
  let tPt : Set.Icc (0 : ℝ) T := ⟨t, ht, htT⟩
  have hm_slice : Measurable (fun y : ℝ ↦ EuclideanSpace.coordUpdateSlice f x i y) := by
    have hfun : (fun y : ℝ ↦ EuclideanSpace.coordUpdateSlice f x i y) =
        fun y ↦ f (WithLp.toLp 2 fun j : Fin d ↦ if j = i then y else x j) := by
      ext y; simp only [EuclideanSpace.coordUpdateSlice_def]; congr 2; ext j
      by_cases hj : j = i <;> simp [hj]
    rw [hfun]
    refine hf.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp ?_)
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j = i
    · simp only [hj, ite_true]; exact measurable_id
    · simp [hj]
  let G : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ := fun γ ↦
    Real.exp (-(∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i (x i + γ (Set.projIcc 0 T h0T s)))) *
      EuclideanSpace.coordUpdateSlice f x i (x i + γ tPt)
  have hm_ev_joint : Measurable (Function.uncurry fun (s : ℝ) (γ : C(Set.Icc (0 : ℝ) T, ℝ)) ↦
      coordPotentialVal Vᵢ i (x i + γ (Set.projIcc 0 T h0T s))) :=
    (hV.measurable_coordPotentialVal i).comp (measurable_const.add hcont_evalProj.measurable)
  have hmG : Measurable G :=
    (Real.continuous_exp.measurable.comp (measurable_intervalIntegral_left hm_ev_joint 0 t).neg).mul
      (hm_slice.comp (measurable_const.add (ContinuousMap.measurable_eval tPt)))
  have h1 : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + B s.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice f x i (x i + B t.toNNReal ω)) = fun ω ↦ G (R₁ ω) := by
    ext ω
    have heq_int : (∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i (x i + B s.toNNReal ω)) =
        ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i (x i + R₁ ω (Set.projIcc 0 T h0T s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hsK : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
      simp [R₁, Set.projIcc_of_mem h0T hsK]
    simp [G, heq_int, R₁, tPt]
  have h2 : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω)) =
      fun ω ↦ G (R₂ ω) := by
    ext ω
    have heq_int : (∫ s in (0 : ℝ)..t,
          coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) =
        ∫ s in (0 : ℝ)..t, coordPotentialVal Vᵢ i (x i + R₂ ω (Set.projIcc 0 T h0T s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hsK : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
      simp [R₂, Set.projIcc_of_mem h0T hsK]
    simp [G, heq_int, R₂, tPt]
  rw [schrodingerSemigroup1D_def, h1, h2,
    ← integral_map hmR₁.aemeasurable hmG.aestronglyMeasurable,
    ← integral_map hmR₂.aemeasurable hmG.aestronglyMeasurable, hlaw_eq]

private lemma iIndepFun_continuousRestrict {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (hcont : ∀ i ω, Continuous (W i · ω)) (T : ℝ) :
    let K := Set.Icc (0 : ℝ) T
    let R : Ω → Fin d → C(K, ℝ) := fun ω i ↦
      ⟨fun s ↦ W i s.1.toNNReal ω,
        (hcont i ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    iIndepFun (fun i ω ↦ R ω i) P := by
  intro K R
  let U : Set K := Set.univ
  have hBorel : (ContinuousMap.measurableSpace : MeasurableSpace C(K, ℝ)) =
      MeasurableSpace.comap (fun γ : C(K, ℝ) ↦ U.domRestrict γ) MeasurableSpace.pi :=
    ContinuousMap.measurableSpace_eq_comap_domRestrict_of_dense dense_univ
  have hind := hW.iIndepFun.comp
    (fun (_ : Fin d) (path : ℝ≥0 → ℝ) (s : U) ↦ path s.1.1.toNNReal)
    (fun _ ↦ Measurable.of_eval fun s ↦ measurable_pi_apply s.1.1.toNNReal)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hex : ∀ i : Fin d, ∃ t : Set (U → ℝ),
      (i ∈ S → MeasurableSet t ∧
        sets i = (fun γ : C(K, ℝ) ↦ U.domRestrict γ) ⁻¹' t) := fun i ↦ by
    by_cases hi : i ∈ S
    · have hsi : MeasurableSet[MeasurableSpace.comap
          (fun γ : C(K, ℝ) ↦ U.domRestrict γ) MeasurableSpace.pi] (sets i) := by
        rw [← hBorel]; exact hsets i hi
      rw [MeasurableSpace.measurableSet_comap] at hsi
      obtain ⟨t, ht1, ht2⟩ := hsi
      exact ⟨t, fun _ ↦ ⟨ht1, ht2.symm⟩⟩
    · exact ⟨∅, fun h ↦ (hi h).elim⟩
  choose t ht using hex
  have hpre (i : Fin d) (hi : i ∈ S) :
      (fun ω ↦ R ω i) ⁻¹' sets i =
        (fun ω (s : U) ↦ W i s.1.1.toNNReal ω) ⁻¹' t i := by
    rw [(ht i hi).2]; ext ω; rfl
  rw [Set.iInter₂_congr hpre]
  calc P (⋂ i ∈ S, (fun ω s ↦ W i s.1.1.toNNReal ω) ⁻¹' t i)
      = ∏ i ∈ S, P ((fun ω s ↦ W i s.1.1.toNNReal ω) ⁻¹' t i) :=
          hind S (fun i hi ↦ (ht i hi).1)
    _ = ∏ i ∈ S, P ((fun ω ↦ R ω i) ⁻¹' sets i) :=
        Finset.prod_congr rfl fun i hi ↦ congrArg P (hpre i hi).symm

/-- **Law-invariance of `schrodingerSemigroup`**: evaluating `e^{-tL} f(x)` along any
independent `d`-dimensional Brownian motion `(Ω, P, W)` with continuous sample paths and
measurable marginals recovers `schrodingerSemigroup`. -/
theorem schrodingerSemigroup_eq_of_isIndepBrownian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (hcont : ∀ i ω, Continuous (W i · ω)) (hmW : ∀ i t, Measurable (W i t))
    (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ x i + W i s.toNNReal ω))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + W i t.toNNReal ω) ∂P =
      schrodingerSemigroup Vᵢ t f x := by
  classical
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  let T : ℝ := max t 1
  have h0T : (0 : ℝ) ≤ T := le_trans zero_le_one (le_max_right _ _)
  have htT : t ≤ T := le_max_left _ _
  let K := Set.Icc (0 : ℝ) T
  let R₁ : Ω → Fin d → C(K, ℝ) := fun ω i ↦
    ⟨fun s ↦ W i s.1.toNNReal ω,
      (hcont i ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  let R₂ : (Fin d → ℕ → C(unitInterval, ℝ)) → Fin d → C(K, ℝ) := fun ω i ↦
    ⟨fun s ↦ piGluedWienerProcess (Fin d) i s.1.toNNReal ω, by
      have hfun : (fun s : K ↦ piGluedWienerProcess (Fin d) i s.1.toNNReal ω) =
          fun s ↦ gluedWienerProcess s.1.toNNReal (ω i) :=
        funext fun _ ↦ piGluedWienerProcess_apply _ _ _ _
      rw [hfun]
      exact (continuous_gluedWienerProcess (ω i)).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  have hmR₁i (i : Fin d) : Measurable (fun ω ↦ R₁ ω i) :=
    (ContinuousMap.measurable_iff_eval_of_dense (dense_univ : Dense (Set.univ : Set K))).mpr
      fun s _ ↦ hmW i s.1.toNNReal
  have hmR₂i (i : Fin d) : Measurable (fun ω ↦ R₂ ω i) :=
    (ContinuousMap.measurable_iff_eval_of_dense (dense_univ : Dense (Set.univ : Set K))).mpr
      fun s _ ↦ by
        change Measurable (fun z : Fin d → ℕ → C(unitInterval, ℝ) ↦
          piGluedWienerProcess (Fin d) i s.1.toNNReal z)
        have hfun : (fun z : Fin d → ℕ → C(unitInterval, ℝ) ↦
            piGluedWienerProcess (Fin d) i s.1.toNNReal z) =
            fun z ↦ gluedWienerProcess s.1.toNNReal (z i) :=
          funext fun _ ↦ piGluedWienerProcess_apply _ _ _ _
        rw [hfun]
        exact (measurable_gluedWienerProcess s.1.toNNReal).comp (measurable_pi_apply i)
  have hmR₁ : Measurable R₁ := Measurable.of_eval hmR₁i
  have hmR₂ : Measurable R₂ := Measurable.of_eval hmR₂i
  have hlaw_eq : P.map R₁ = (piGluedWienerMeasure (Fin d)).map R₂ := by
    have hlaw₁ : HasLaw R₁ (Measure.pi fun i : Fin d ↦ P.map (fun ω ↦ R₁ ω i)) P :=
      iIndepFun.hasLaw_pi (fun i ↦ ⟨(hmR₁i i).aemeasurable, rfl⟩)
        (iIndepFun_continuousRestrict hW.toIsIndepPreBrownian hcont T)
    have hG := isIndepBrownian_piGluedWienerProcess (Fin d)
    have hGcont : ∀ i ω, Continuous (piGluedWienerProcess (Fin d) i · ω) := fun i ω ↦ by
      have hfun : (fun s : ℝ≥0 ↦ piGluedWienerProcess (Fin d) i s ω) =
          fun s ↦ gluedWienerProcess s (ω i) :=
        funext fun _ ↦ piGluedWienerProcess_apply _ _ _ _
      rw [hfun]; exact continuous_gluedWienerProcess (ω i)
    have hlaw₂ : HasLaw R₂
        (Measure.pi fun i : Fin d ↦ (piGluedWienerMeasure (Fin d)).map (fun ω ↦ R₂ ω i))
        (piGluedWienerMeasure (Fin d)) :=
      iIndepFun.hasLaw_pi (fun i ↦ ⟨(hmR₂i i).aemeasurable, rfl⟩)
        (iIndepFun_continuousRestrict hG.toIsIndepPreBrownian hGcont T)
    rw [hlaw₁.map_eq, hlaw₂.map_eq]
    congr 1; funext i
    have hcoord₁ : P.map (fun ω ↦ R₁ ω i) = stdWienerInfinitePi.map
        (fun ω ↦ ⟨fun s : K ↦ gluedWienerProcess s.1.toNNReal ω,
          (continuous_gluedWienerProcess ω).comp
            (continuous_real_toNNReal.comp continuous_subtype_val)⟩) :=
      map_continuousRestrict_eq (hW.toIsIndepPreBrownian.coord i) (hcont i) (hmW i) T
    have hcoord₂ : (piGluedWienerMeasure (Fin d)).map (fun ω ↦ R₂ ω i) =
        stdWienerInfinitePi.map (fun ω ↦ ⟨fun s : K ↦ gluedWienerProcess s.1.toNNReal ω,
          (continuous_gluedWienerProcess ω).comp
            (continuous_real_toNNReal.comp continuous_subtype_val)⟩) := by
      let R₀ : (ℕ → C(unitInterval, ℝ)) → C(K, ℝ) := fun ω ↦
        ⟨fun s : K ↦ gluedWienerProcess s.1.toNNReal ω,
          (continuous_gluedWienerProcess ω).comp
            (continuous_real_toNNReal.comp continuous_subtype_val)⟩
      have hmR₀ : Measurable R₀ :=
        (ContinuousMap.measurable_iff_eval_of_dense (dense_univ : Dense (Set.univ : Set K))).mpr
          fun s _ ↦ measurable_gluedWienerProcess s.1.toNNReal
      have hfun : (fun ω ↦ R₂ ω i) = R₀ ∘ Function.eval i := by
        ext ω s; exact piGluedWienerProcess_apply _ _ _ _
      have hmp : MeasurePreserving (Function.eval i)
          (piGluedWienerMeasure (Fin d)) stdWienerInfinitePi := by
        rw [piGluedWienerMeasure_def]; exact measurePreserving_eval _ i
      rw [hfun, ← Measure.map_map hmR₀ (measurable_pi_apply i), hmp.map_eq]
    exact hcoord₁.trans hcoord₂.symm
  have hcont_evalProj : Continuous (fun q : ℝ × C(K, ℝ) ↦ q.2 (Set.projIcc 0 T h0T q.1)) :=
    ContinuousEval.continuous_eval.comp (Continuous.prodMk continuous_snd
      ((continuous_projIcc (a := (0 : ℝ)) (b := T) (h := h0T)).comp continuous_fst))
  let tPt : K := ⟨t, ht, htT⟩
  let G : (Fin d → C(K, ℝ)) → ℝ := fun γ ↦
    Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
      (WithLp.toLp 2 fun i : Fin d ↦ x i + γ i (Set.projIcc 0 T h0T s)))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + γ i tPt)
  have hm_ev_joint : Measurable (Function.uncurry fun (s : ℝ) (γ : Fin d → C(K, ℝ)) ↦
      totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ x i + γ i (Set.projIcc 0 T h0T s))) := by
    refine hV.measurable_totalPotential.comp
      ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp ?_)
    refine Measurable.of_eval fun i ↦ measurable_const.add ?_
    exact hcont_evalProj.measurable.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hm_end : Measurable (fun γ : Fin d → C(K, ℝ) ↦
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + γ i tPt)) :=
    hf.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
      (Measurable.of_eval fun i ↦
        measurable_const.add ((ContinuousMap.measurable_eval tPt).comp (measurable_pi_apply i))))
  have hmG : Measurable G :=
    (Real.continuous_exp.measurable.comp (measurable_intervalIntegral_left hm_ev_joint 0 t).neg).mul
      hm_end
  have h1 : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ x i + W i s.toNNReal ω))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + W i t.toNNReal ω)) = fun ω ↦ G (R₁ ω) := by
    ext ω
    have heq_int : (∫ s in (0 : ℝ)..t,
          totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ x i + W i s.toNNReal ω)) =
        ∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + R₁ ω i (Set.projIcc 0 T h0T s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hsK : s ∈ K := ⟨hs.1, hs.2.trans htT⟩
      congr 2; ext i; simp [R₁, Set.projIcc_of_mem h0T hsK]
    have heq_end : f (WithLp.toLp 2 fun i : Fin d ↦ x i + W i t.toNNReal ω) =
        f (WithLp.toLp 2 fun i : Fin d ↦ x i + R₁ ω i tPt) := by
      congr 2
    simp only [G, heq_int, heq_end]
  have h2 : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)) =
      fun ω ↦ G (R₂ ω) := by
    ext ω
    have heq_int : (∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)) =
        ∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + R₂ ω i (Set.projIcc 0 T h0T s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hsK : s ∈ K := ⟨hs.1, hs.2.trans htT⟩
      congr 2; ext i; simp [R₂, Set.projIcc_of_mem h0T hsK]
    have heq_end : f (WithLp.toLp 2 fun i : Fin d ↦
          x i + piGluedWienerProcess (Fin d) i t.toNNReal ω) =
        f (WithLp.toLp 2 fun i : Fin d ↦ x i + R₂ ω i tPt) := by
      congr 2
    simp only [G, heq_int, heq_end]
  rw [schrodingerSemigroup_def, h1, h2,
    ← integral_map hmR₁.aemeasurable hmG.aestronglyMeasurable,
    ← integral_map hmR₂.aemeasurable hmG.aestronglyMeasurable, hlaw_eq]

private lemma pi_gaussianReal_absolutelyContinuous (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) ≪ (volume : Measure (Fin d → ℝ)) := by
  induction d with
  | zero =>
    rw [MeasureTheory.volume_pi]
    exact Measure.AbsolutelyContinuous.mk fun s hs hν ↦ by
      by_cases hs0 : s.Nonempty
      · obtain ⟨x, hx⟩ := hs0
        have heq : s = univ := Set.eq_univ_of_forall fun y ↦ (Subsingleton.elim y x) ▸ hx
        subst heq
        simp at hν
      · rw [Set.not_nonempty_iff_eq_empty.mp hs0, measure_empty]
  | succ d ih =>
    have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ gaussianReal 0 v) 0
    have hmp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hprod : ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v)) ≪
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))) :=
      (gaussianReal_absolutelyContinuous 0 hv).prod ih
    have hmap := hprod.map e.symm.measurable
    rw [MeasureTheory.volume_pi]
    have hL : (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal 0 v) =
        ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v)).map e.symm := by
      calc (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal 0 v)
          = ((Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal 0 v).map e).map e.symm := by
            rw [Measure.map_map e.symm.measurable e.measurable]; simp [e]
        _ = _ := by rw [hmp1.map_eq]
    have hR : (Measure.pi fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) =
        ((volume : Measure ℝ).prod
          (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))).map e.symm := by
      calc (Measure.pi fun _ : Fin (d + 1) ↦ (volume : Measure ℝ))
          = ((Measure.pi fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)).map e).map e.symm := by
            rw [Measure.map_map e.symm.measurable e.measurable]; simp [e]
        _ = _ := by rw [hmp2.map_eq]
    rw [hL, hR]
    exact hmap

/-- For every `x ∈ ℝ^d` and `t > 0`, the distribution of `x + W_t` under
`piGluedWienerMeasure (Fin d)` is absolutely continuous with respect to Lebesgue measure `volume`
on `EuclideanSpace ℝ (Fin d)`. -/
theorem map_displaced_piGluedWienerProcess_absolutelyContinuous {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    (piGluedWienerMeasure (Fin d)).map
      (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have ht_nn : t.toNNReal ≠ 0 := by
    intro h
    have : ((t.toNNReal : ℝ≥0) : ℝ) = 0 := by rw [h]; rfl
    rw [Real.coe_toNNReal _ ht.le] at this
    linarith
  have hpi : (piGluedWienerMeasure (Fin d)).map
      (fun ω i ↦ piGluedWienerProcess (Fin d) i t.toNNReal ω) =
      Measure.pi (fun _ : Fin d ↦ gaussianReal 0 t.toNNReal) := by
    have hW := isIndepPreBrownian_piGluedWienerProcess (Fin d)
    exact (iIndepFun.hasLaw_pi (fun i ↦ (hW.coord i).hasLaw_eval t.toNNReal)
      (hW.iIndepFun_eval t.toNNReal)).map_eq
  have hm_pi : Measurable (fun ω (i : Fin d) ↦ piGluedWienerProcess (Fin d) i t.toNNReal ω) :=
    Measurable.of_eval fun i ↦ by
      have hfun : (fun ω ↦ piGluedWienerProcess (Fin d) i t.toNNReal ω) =
          fun ω ↦ gluedWienerProcess t.toNNReal (ω i) :=
        funext fun _ ↦ piGluedWienerProcess_apply _ _ _ _
      rw [hfun]
      exact (measurable_gluedWienerProcess t.toNNReal).comp (measurable_pi_apply i)
  have hm_shift : Measurable (fun y : Fin d → ℝ ↦ WithLp.toLp 2 (fun i ↦ x i + y i)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i))
  have hcomp :
      (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω) =
      (fun y : Fin d → ℝ ↦ WithLp.toLp 2 (fun i ↦ x i + y i)) ∘
        (fun ω i ↦ piGluedWienerProcess (Fin d) i t.toNNReal ω) := rfl
  rw [hcomp, ← Measure.map_map hm_shift hm_pi, hpi]
  have h1 : (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 t.toNNReal)).map
      (fun y : Fin d → ℝ ↦ WithLp.toLp 2 fun i ↦ x i + y i) =
      ((Measure.pi (fun _ : Fin d ↦ gaussianReal 0 t.toNNReal)).map (WithLp.toLp 2)).map
        (fun z : EuclideanSpace ℝ (Fin d) ↦ z + x) := by
    rw [Measure.map_map (measurable_id'.add_const x) (PiLp.continuous_toLp 2 _).measurable]
    congr 1; ext y i; simp [add_comm]
  rw [h1]
  have h2 : (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 t.toNNReal)).map (WithLp.toLp 2) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq]
    exact (pi_gaussianReal_absolutelyContinuous d ht_nn).map (PiLp.continuous_toLp 2 _).measurable
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ z + x) volume volume :=
    measurePreserving_add_right volume x
  rw [← hmp.map_eq]
  exact h2.map (measurable_id'.add_const x)

end LawInvarianceAndAbsoluteContinuity

section SemigroupProperties

variable {d : ℕ}

/-- Positivity-preserving property of `schrodingerSemigroup1D`: `0 ≤ f → 0 ≤ e^{-tL_i} f x`. -/
theorem schrodingerSemigroup1D_nonneg (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (t : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ schrodingerSemigroup1D Vᵢ i t f x := by
  rw [schrodingerSemigroup1D_def]
  exact integral_nonneg fun ω ↦ mul_nonneg (Real.exp_pos _).le (hf _)

/-- Positivity-preserving property of `schrodingerSemigroup`: `0 ≤ f → 0 ≤ e^{-tL} f x`. -/
theorem schrodingerSemigroup_nonneg (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ schrodingerSemigroup Vᵢ t f x := by
  rw [schrodingerSemigroup_def]
  exact integral_nonneg fun ω ↦ mul_nonneg (Real.exp_pos _).le (hf _)

/-- Monotonicity of `schrodingerSemigroup1D` in `f` (under `Integrable` upper bound). -/
theorem schrodingerSemigroup1D_mono {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (i : Fin d) (t : ℝ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ y, f y ≤ g y) (x : EuclideanSpace ℝ (Fin d))
    (hif : Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice f x i (x i + gluedWienerProcess t.toNNReal ω))
      stdWienerInfinitePi)
    (hig : Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
      EuclideanSpace.coordUpdateSlice g x i (x i + gluedWienerProcess t.toNNReal ω))
      stdWienerInfinitePi) :
    schrodingerSemigroup1D Vᵢ i t f x ≤ schrodingerSemigroup1D Vᵢ i t g x := by
  rw [schrodingerSemigroup1D_def, schrodingerSemigroup1D_def]
  exact integral_mono hif hig fun ω ↦ mul_le_mul_of_nonneg_left (hfg _) (Real.exp_pos _).le

/-- Monotonicity of `schrodingerSemigroup` in `f`. -/
theorem schrodingerSemigroup_mono {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (t : ℝ) {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : ∀ y, f y ≤ g y)
    (x : EuclideanSpace ℝ (Fin d))
    (hif : Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω))
      (piGluedWienerMeasure (Fin d)))
    (hig : Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      g (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω))
      (piGluedWienerMeasure (Fin d))) :
    schrodingerSemigroup Vᵢ t f x ≤ schrodingerSemigroup Vᵢ t g x := by
  rw [schrodingerSemigroup_def, schrodingerSemigroup_def]
  exact integral_mono hif hig fun ω ↦ mul_le_mul_of_nonneg_left (hfg _) (Real.exp_pos _).le

/-- Sub-Markovianity of `e^{-tL_i}(1)`: `e^{-tL_i}(1)(x) ≤ 1` for `0 ≤ m`, `0 ≤ t`. -/
theorem schrodingerSemigroup1D_one_le_one {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (i : Fin d)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ 1 := by
  rw [schrodingerSemigroup1D_def]
  have hle : ∀ ω,
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice (fun _ ↦ 1) x i
          (x i + gluedWienerProcess t.toNNReal ω) ≤ 1 := fun ω ↦ by
    simp only [EuclideanSpace.coordUpdateSlice_def, mul_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm i) (gluedWienerProcess · ω) ht))
  have hint_const : Integrable (fun _ : ℕ → C(unitInterval, ℝ) ↦ (1 : ℝ)) stdWienerInfinitePi :=
    integrable_const 1
  have hm_int := (measurable_schrodingerSemigroup1D_integrand hV i t
    (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) measurable_const).comp
    ((measurable_const : Measurable (fun _ ↦ x)).prodMk measurable_id)
  have hint : Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice (fun _ ↦ 1) x i
          (x i + gluedWienerProcess t.toNNReal ω)) stdWienerInfinitePi := by
    refine Integrable.mono' hint_const hm_int.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hω := hle ω
    simp only [EuclideanSpace.coordUpdateSlice_def, mul_one] at hω ⊢
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hω
  simpa using integral_mono hint hint_const hle

/-- Sub-Markovianity of `e^{-tL}(1)`: `e^{-tL}(1)(x) ≤ 1` for `0 ≤ m`, `0 ≤ t`. -/
theorem schrodingerSemigroup_one_le_one {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x ≤ 1 := by
  rw [schrodingerSemigroup_def]
  have hle : ∀ ω,
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        1 ≤ 1 := fun ω ↦ by
    rw [mul_one, Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg ht fun _ _ ↦ hV.totalPotential_nonneg hm _
  have hint_const : Integrable (fun _ : Fin d → ℕ → C(unitInterval, ℝ) ↦ (1 : ℝ))
      (piGluedWienerMeasure (Fin d)) := integrable_const 1
  have hm_int := (measurable_schrodingerSemigroup_integrand hV t
    (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) measurable_const).comp
    ((measurable_const : Measurable (fun _ ↦ x)).prodMk measurable_id)
  have hint : Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        1) (piGluedWienerMeasure (Fin d)) := by
    refine Integrable.mono' hint_const hm_int.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le zero_le_one)]
    exact hle ω
  simpa using integral_mono hint hint_const hle

/-- Antitonicity of `t ↦ e^{-tL_i}(1)(x)` for `0 ≤ t₁ ≤ t₂` when `0 ≤ m`, `0 < α`, `0 ≤ M`. -/
theorem schrodingerSemigroup1D_one_antitone {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (i : Fin d) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup1D Vᵢ i t₂ (fun _ ↦ 1) x ≤
      schrodingerSemigroup1D Vᵢ i t₁ (fun _ ↦ 1) x := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  rw [schrodingerSemigroup1D_def, schrodingerSemigroup1D_def]
  have hle : ∀ ω,
      Real.exp (-(∫ s in (0 : ℝ)..t₂,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice (fun _ ↦ 1) x i
          (x i + gluedWienerProcess t₂.toNNReal ω) ≤
      Real.exp (-(∫ s in (0 : ℝ)..t₁,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice (fun _ ↦ 1) x i
          (x i + gluedWienerProcess t₁.toNNReal ω) := fun ω ↦ by
    simp only [EuclideanSpace.coordUpdateSlice_def, mul_one]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hint1 : IntervalIntegrable
        (fun s ↦ coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) volume 0 t₁ :=
      intervalIntegrable_along_continuousPath (hV.measurable_coordPotentialVal i) hM hα
        (hV.coordPotentialVal_nonneg hm i) (hV.coordPotentialVal_upper i)
        (continuous_gluedWienerProcess ω) (x i) 0 t₁
    have hint2 : IntervalIntegrable
        (fun s ↦ coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)) volume t₁ t₂ :=
      intervalIntegrable_along_continuousPath (hV.measurable_coordPotentialVal i) hM hα
        (hV.coordPotentialVal_nonneg hm i) (hV.coordPotentialVal_upper i)
        (continuous_gluedWienerProcess ω) (x i) t₁ t₂
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hnonneg : 0 ≤ ∫ s in t₁..t₂,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω) :=
      intervalIntegral.integral_nonneg ht₁₂ fun _ _ ↦ hV.coordPotentialVal_nonneg hm i _
    linarith
  have hm_int (t : ℝ) := (measurable_schrodingerSemigroup1D_integrand hV i t
    (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) measurable_const).comp
    ((measurable_const : Measurable (fun _ ↦ x)).prodMk measurable_id)
  have hint_t (t : ℝ) (ht : 0 ≤ t) : Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t,
        coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω))) *
        EuclideanSpace.coordUpdateSlice (fun _ ↦ 1) x i
          (x i + gluedWienerProcess t.toNNReal ω)) stdWienerInfinitePi := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hm_int t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [EuclideanSpace.coordUpdateSlice_def, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm i) (gluedWienerProcess · ω) ht))
  exact integral_mono (hint_t t₂ ht₂) (hint_t t₁ ht₁) hle

/-- Antitonicity of `t ↦ e^{-tL}(1)(x)` for `0 ≤ t₁ ≤ t₂` when `0 ≤ m`, `0 < α`, `0 ≤ M`. -/
theorem schrodingerSemigroup_one_antitone {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t₂ (fun _ ↦ 1) x ≤
      schrodingerSemigroup Vᵢ t₁ (fun _ ↦ 1) x := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  rw [schrodingerSemigroup_def, schrodingerSemigroup_def]
  have hle : ∀ ω,
      Real.exp (-(∫ s in (0 : ℝ)..t₂, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) * 1 ≤
      Real.exp (-(∫ s in (0 : ℝ)..t₁, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        1 := by
    intro ω
    simp only [mul_one, Real.exp_le_exp, neg_le_neg_iff]
    have hcoord_int (a b : ℝ) (i : Fin d) : IntervalIntegrable
        (fun s ↦ coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))
        volume a b := by
      have hfun : (fun s : ℝ ↦
            coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)) =
          fun s ↦ coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal (ω i)) := by
        ext s; rw [piGluedWienerProcess_apply]
      rw [hfun]
      exact intervalIntegrable_along_continuousPath (hV.measurable_coordPotentialVal i) hM hα
        (hV.coordPotentialVal_nonneg hm i) (hV.coordPotentialVal_upper i)
        (continuous_gluedWienerProcess (ω i)) (x i) a b
    have htot_int (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))
        volume a b := by
      have hfun : (fun s : ℝ ↦ totalPotential Vᵢ
            (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)) =
          fun s ↦ ∑ i : Fin d,
            coordPotentialVal Vᵢ i (x i + piGluedWienerProcess (Fin d) i s.toNNReal ω) := by
        ext s; simp only [totalPotential_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact hV.eq_coordPotentialVal i _
      rw [hfun]
      convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hcoord_int a b i
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (htot_int 0 t₁) (htot_int t₁ t₂)]
    have hnonneg : 0 ≤ ∫ s in t₁..t₂, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω) :=
      intervalIntegral.integral_nonneg ht₁₂ fun _ _ ↦ hV.totalPotential_nonneg hm _
    linarith
  have hm_int (t : ℝ) := (measurable_schrodingerSemigroup_integrand hV t
    (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) measurable_const).comp
    ((measurable_const : Measurable (fun _ ↦ x)).prodMk measurable_id)
  have hint_t (t : ℝ) (ht : 0 ≤ t) : Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        1) (piGluedWienerMeasure (Fin d)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hm_int t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg ht fun _ _ ↦ hV.totalPotential_nonneg hm _
  exact integral_mono (hint_t t₂ ht₂) (hint_t t₁ ht₁) hle

/-- Integrability of the integrand of `schrodingerSemigroup Vᵢ t 1 x` for `0 ≤ m`, `0 ≤ t`. -/
theorem integrable_schrodingerSemigroup_one {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) * 1)
      (piGluedWienerMeasure (Fin d)) := by
  have hm_int := (measurable_schrodingerSemigroup_integrand hV t
    (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) measurable_const).comp
    ((measurable_const : Measurable (fun _ ↦ x)).prodMk measurable_id)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm_int.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg ht fun _ _ ↦ hV.totalPotential_nonneg hm _

/-- **Positivity reduction on $L^\infty(\mathbb{R}^d)$** (Section 2, line 251):
for any $f \in L^\infty(\mathbb{R}^d)$ and $t > 0$,
$|e^{-tL} f(x)| \le \Vert f \Vert_{L^\infty} e^{-tL}(\mathbf{1})(x)$. -/
theorem abs_schrodingerSemigroup_le_eLpNorm_mul {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m)
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f ⊤ volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    |schrodingerSemigroup Vᵢ t f x| ≤
      (eLpNorm f ⊤ volume).toReal * schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x := by
  have hae_vol : ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
      |f y| ≤ (eLpNorm f ⊤ volume).toReal := by
    have htop : eLpNorm f ⊤ volume = eLpNormEssSup f volume :=
      eLpNorm_exponent_top hf.aestronglyMeasurable
    have hne : eLpNorm f ⊤ volume ≠ ⊤ := hf.eLpNorm_lt_top.ne
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
    rw [← htop] at hy
    have hle : ‖f y‖ₑ ≤ eLpNorm f ⊤ volume := hy
    have hto := ENNReal.toReal_mono hne hle
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hto
  let X : (Fin d → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω
  have hX_meas : Measurable X := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp ?_
    refine Measurable.of_eval fun i ↦ measurable_const.add ?_
    change Measurable (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
      piGluedWienerProcess (Fin d) i t.toNNReal ω)
    have hfun : (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
        piGluedWienerProcess (Fin d) i t.toNNReal ω) =
        fun ω ↦ gluedWienerProcess t.toNNReal (ω i) :=
      funext fun _ ↦ piGluedWienerProcess_apply _ _ _ _
    rw [hfun]
    exact (measurable_gluedWienerProcess t.toNNReal).comp (measurable_pi_apply i)
  have hAC := map_displaced_piGluedWienerProcess_absolutelyContinuous x ht
  have hae_map : ∀ᵐ y ∂((piGluedWienerMeasure (Fin d)).map X),
      |f y| ≤ (eLpNorm f ⊤ volume).toReal := hAC.ae_le hae_vol
  have hae_P : ∀ᵐ ω ∂(piGluedWienerMeasure (Fin d)),
      |f (X ω)| ≤ (eLpNorm f ⊤ volume).toReal :=
    ae_of_ae_map hX_meas.aemeasurable hae_map
  have hfg_ae : (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        f (X ω)) =ᵐ[piGluedWienerMeasure (Fin d)]
      fun ω ↦
        Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
          (hf.aestronglyMeasurable.mk f) (X ω) := by
    have hf_mk_vol : f =ᵐ[volume] hf.aestronglyMeasurable.mk f := hf.aestronglyMeasurable.ae_eq_mk
    have hf_mk_P := ae_of_ae_map hX_meas.aemeasurable (hAC.ae_le hf_mk_vol)
    filter_upwards [hf_mk_P] with ω hω
    rw [hω]
  have hm_exp : Measurable (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
      (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)))) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_totalPathIntegral_prod hV t).comp (measurable_const.prodMk measurable_id)).neg)
  have hm_mk : AEStronglyMeasurable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        (hf.aestronglyMeasurable.mk f) (X ω)) (piGluedWienerMeasure (Fin d)) :=
    hm_exp.aestronglyMeasurable.mul
      ((hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp hX_meas).aestronglyMeasurable)
  have hm_lhs : AEStronglyMeasurable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        f (X ω)) (piGluedWienerMeasure (Fin d)) :=
    hm_mk.congr hfg_ae.symm
  have hbd_ae : ∀ᵐ ω ∂(piGluedWienerMeasure (Fin d)),
      ‖Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        f (X ω)‖ ≤
      (eLpNorm f ⊤ volume).toReal *
        (Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
          1) := by
    filter_upwards [hae_P] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one,
      mul_comm (eLpNorm f ⊤ volume).toReal]
    exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
  have hint_rhs := (integrable_schrodingerSemigroup_one hV hm ht.le x).const_mul
    (eLpNorm f ⊤ volume).toReal
  have hnorm_le := integral_mono_ae ((hint_rhs).mono' hm_lhs hbd_ae).norm hint_rhs hbd_ae
  calc |schrodingerSemigroup Vᵢ t f x|
      = ‖schrodingerSemigroup Vᵢ t f x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
          f (X ω)‖ ∂piGluedWienerMeasure (Fin d) := by
        rw [schrodingerSemigroup_def]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (eLpNorm f ⊤ volume).toReal *
          (Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
            (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
            1) ∂piGluedWienerMeasure (Fin d) := hnorm_le
    _ = (eLpNorm f ⊤ volume).toReal * schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x := by
        rw [integral_const_mul, schrodingerSemigroup_def]

end SemigroupProperties

section IntendedDomainWitness

/-- Concrete intended-domain witness: the coordinate harmonic oscillator potentials
`V_i(x) = x_i^2` satisfy `IsCoordPotential` with `m = 1`, `M = 1`, `α = 2` and
`totalPotential V x = ‖x‖ ^ 2`. -/
def harmonicOscillatorPotential (d : ℕ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (x i) ^ 2

/-- Definitional unfolding of `harmonicOscillatorPotential`. -/
theorem harmonicOscillatorPotential_def (d : ℕ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    harmonicOscillatorPotential d i x = (x i) ^ 2 := rfl

/-- The harmonic oscillator satisfies `IsCoordPotential` with `m = 1`, `M = 1`, `α = 2`. -/
theorem harmonicOscillator_isCoordPotential (d : ℕ) :
    IsCoordPotential (harmonicOscillatorPotential d) 1 1 2 := by
  refine ⟨fun i ↦ ((EuclideanSpace.proj i).continuous.pow 2).measurable,
    fun i x y hxy ↦ by simp [harmonicOscillatorPotential_def, hxy],
    fun i x ↦ ?_⟩
  simp only [harmonicOscillatorPotential_def, one_mul, Real.rpow_two, sq_abs]
  exact ⟨le_rfl, le_rfl⟩

/-- The total harmonic oscillator potential equals `‖x‖ ^ 2`. -/
theorem totalPotential_harmonicOscillator (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    totalPotential (harmonicOscillatorPotential d) x = ‖x‖ ^ 2 := by
  rw [totalPotential_apply, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [harmonicOscillatorPotential_def, Real.norm_eq_abs, sq_abs]

end IntendedDomainWitness

end Papers.arxiv_2405_01415

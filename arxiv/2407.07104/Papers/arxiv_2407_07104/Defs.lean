module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu De, Uday Chand De, "Pseudo
   generalized Ricci-recurrent spacetimes and modified gravity", arXiv:2407.07104 (v1),
   https://arxiv.org/abs/2407.07104, DOI: https://doi.org/10.1142/S0217732324500627. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.RobertsonWalker.Ricci
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Definitions for Pseudo Generalized Ricci-Recurrent Spacetimes and Modified Gravity

Core mathematical definitions and APIs for Krishnendu De and Uday Chand De,
*Pseudo generalized Ricci-recurrent spacetimes and modified gravity* (`arXiv:2407.07104v1`),
expressed on canonical `Mathlib`, `TauCeti`, and `PaperLib` smooth pseudo-Riemannian
carriers (`ContMDiffNondegenerateMetric`, `IsLorentzianMetric`, `grwWarpedMetric`).

## Main declarations

- One-form lowering and unit timelike 1-forms: `lowerVectorField`, `outerSquareBilin`,
  `IsUnitTimelikeForm`.
- Perfect fluid spacetimes, energy-momentum tensor, Einstein field equations, and fluid epochs:
  `IsPerfectFluidSpacetime`, `perfectFluidEMT`, `SatisfiesEinsteinFieldEq`,
  `IsStiffFluid`, `IsDarkEnergy`, `IsDustFluid`, `IsRadiationFluid`.
- Pseudo generalized Ricci-recurrent manifolds and spacetimes ($P(GR_n)$, $P(GR_4)$):
  `IsStructureTensor`, `SatisfiesRicciRecurrenceEq`, `IsPseudoGenRicciRecurrent`,
  `IsPseudoGenRicciRecurrentSpacetime`.
- Pseudo quasi-Einstein (PQE) spacetimes and torse-forming / Ricci-eigenvector 1-forms:
  `HasPQERicciForm`, `IsPseudoQuasiEinstein`, `IsTorseFormingUnitTimelikeForm`,
  `IsRicciEigenvectorForm`.
- Modified gravity (`f(R, T^2) = R + T^2` and `f(R^*)`), energy conditions, and Model A:
  `bilinSquareNorm`, `ricciSquared`, `ricciContractSq`, `perfectFluidThetaTensor`,
  `SatisfiesFRT2LinearFieldEq`, `SatisfiesFRicSqFieldEq`,
  `SatisfiesNEC`, `SatisfiesSEC`, `SatisfiesDEC`, `SatisfiesWEC`,
  `modelAF`, `modelASigma`, `modelAP`.

## Source correspondence

`Pseudo_generalized_2.tex` (`arXiv:2407.07104v1`):
- Eqs `\eqref{1.1}`–`\eqref{1.3}`: `IsPerfectFluidSpacetime`, `perfectFluidEMT`,
  `SatisfiesEinsteinFieldEq`, `IsStiffFluid`, `IsDarkEnergy`, `IsDustFluid`, `IsRadiationFluid`.
- Eqs `\eqref{1.7}`–`\eqref{1.8}`: `IsStructureTensor`, `SatisfiesRicciRecurrenceEq`,
  `IsPseudoGenRicciRecurrent`, `IsPseudoGenRicciRecurrentSpacetime`.
- Def 3.1 (`\eqref{3.1}`): `HasPQERicciForm`, `IsPseudoQuasiEinstein`.
- Eqs `\eqref{4.1}`–`\eqref{4.2}`: `IsTorseFormingUnitTimelikeForm`, `IsRicciEigenvectorForm`.
- Eqs `\eqref{e1}`, `\eqref{e3}`–`\eqref{e5}`: `bilinSquareNorm`, `perfectFluidThetaTensor`,
  `SatisfiesFRT2LinearFieldEq`.
- Eqs `\eqref{e5.2}`–`\eqref{e5.3}` and Energy Conditions: `ricciSquared`, `ricciContractSq`,
  `SatisfiesFRicSqFieldEq`, `SatisfiesNEC`, `SatisfiesSEC`, `SatisfiesDEC`, `SatisfiesWEC`.
- Subsection A (`\eqref{5.11}`–`\eqref{5.12}`): `modelAF`, `modelASigma`, `modelAP`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2407_07104

/-! ### 1. One-Form Lowering, Tensor Products, and Unit Timelike Forms -/

section TensorForms

section BaseLower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Metric-lowered `1`-form `v ↦ g_x(U_x, v)` associated to a tangent vector field `U`. -/
def lowerVectorField (U : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  g x (U x)

/-- Propositional unfolding of `lowerVectorField`. -/
lemma lowerVectorField_def (U : Π x : M, TangentSpace I x) (x : M) :
    lowerVectorField g U x = g x (U x) := by rfl

/-- Pointwise evaluation of `lowerVectorField`. -/
@[simp, grind =]
lemma lowerVectorField_apply (U : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    lowerVectorField g U x v = g x (U x) v := by rfl

end BaseLower

section OuterSquare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Symmetric rank-`1` bilinear form `(a, b) ↦ η_x(a) η_x(b)` induced by a `1`-form `η`. -/
def outerSquareBilin (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (η x).toLinearMap.smulRight (η x).toLinearMap

/-- Propositional unfolding of `outerSquareBilin`. -/
lemma outerSquareBilin_def (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    outerSquareBilin η x = (η x).toLinearMap.smulRight (η x).toLinearMap := by rfl

/-- Pointwise evaluation of `outerSquareBilin`. -/
@[simp, grind =]
lemma outerSquareBilin_apply (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M)
    (a b : TangentSpace I x) :
    outerSquareBilin η x a b = η x a * η x b := by
  simp [outerSquareBilin_def]

/-- Symmetry of `outerSquareBilin`. -/
lemma outerSquareBilin_isSymm (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    (outerSquareBilin η x).IsSymm :=
  ⟨fun a b ↦ by simp [mul_comm]⟩

end OuterSquare

section FiniteDimForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Musical `g.sharp` recovers `U` from `lowerVectorField g U`. -/
@[simp, grind =]
theorem sharp_lowerVectorField (U : Π x : M, TangentSpace I x) (x : M) :
    g.sharp x (lowerVectorField g U x) = U x := by
  symm
  rw [g.eq_sharp_iff]
  intro w
  simp [lowerVectorField_apply, g.apply_comm]

/-- Smoothness of `lowerVectorField g U` when `U` is a smooth tangent vector field. -/
theorem contMDiff_lowerVectorField [T2Space M] {U : Π x : M, TangentSpace I x}
    (hU : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, U x⟩ : TangentBundle I M))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (lowerVectorField g U x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace I) (W := Bundle.Trivial M ℝ) (lowerVectorField g U)).2 ?_
  intro W hW x
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  simpa only [lowerVectorField_apply] using
    (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hU x) (hW x))).2

/-- Metric trace of `u ⊗ u` equals `g(u♯, u♯)`. -/
@[simp, grind =]
theorem metricTrace_outerSquareBilin (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (outerSquareBilin η x) =
      g x (g.sharp x (η x)) (g.sharp x (η x)) := by
  rw [outerSquareBilin_def, LinearMap.BilinForm.metricTrace_smulRight,
    ← g.sharp_eq_metricSharp x]
  have hs := g.apply_sharp_apply x (η x) (g.sharp x (η x))
  simpa only [ContinuousLinearMap.coe_coe] using hs.symm

/-- A `1`-form `u` is **unit timelike** with respect to `g` if `g(u♯, u♯) = -1` everywhere,
matching `u_k u^k = -1` in signature `(-, +, +, +)`. -/
def IsUnitTimelikeForm (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x : M, g x (g.sharp x (u x)) (g.sharp x (u x)) = -1

/-- Propositional unfolding of `IsUnitTimelikeForm`. -/
lemma isUnitTimelikeForm_def (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsUnitTimelikeForm g u ↔ ∀ x : M, g x (g.sharp x (u x)) (g.sharp x (u x)) = -1 :=
  Iff.rfl

/-- Characterization of `IsUnitTimelikeForm`. -/
@[simp, grind =]
lemma isUnitTimelikeForm_iff (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsUnitTimelikeForm g u ↔ ∀ x : M, g x (g.sharp x (u x)) (g.sharp x (u x)) = -1 :=
  Iff.rfl

/-- Contracting a unit timelike `1`-form with its raised vector yields `-1`. -/
theorem IsUnitTimelikeForm.apply_sharp_self {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} (hu : IsUnitTimelikeForm g u) (x : M) :
    u x (g.sharp x (u x)) = -1 := by
  have hs := g.apply_sharp_apply x (u x) (g.sharp x (u x))
  simp only [ContinuousLinearMap.coe_coe] at hs
  rw [← hs, hu x]

/-- Every unit timelike `1`-form is nowhere-vanishing. -/
theorem IsUnitTimelikeForm.ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} (hu : IsUnitTimelikeForm g u) (x : M) :
    u x ≠ 0 := by
  intro h0
  have h1 := hu.apply_sharp_self x
  rw [h0, _root_.zero_apply] at h1
  norm_num at h1

/-- The metric-raised vector of a unit timelike `1`-form is nowhere-vanishing. -/
theorem IsUnitTimelikeForm.sharp_ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} (hu : IsUnitTimelikeForm g u) (x : M) :
    g.sharp x (u x) ≠ 0 := by
  intro h0
  have h1 := hu x
  rw [h0, map_zero] at h1
  simp at h1

end FiniteDimForms

end TensorForms

/-! ### 2. Perfect Fluid Spacetimes, Energy-Momentum Tensor, and Einstein Equations -/

section PerfectFluidEMT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Perfect fluid energy-momentum tensor** `T_{lk} = (σ + p) u_l u_k + p g_{lk}` (eq `(1.2)`).
-/
def perfectFluidEMT (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) (σ p : M → ℝ) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (σ x + p x) • outerSquareBilin u x + p x • (g x).toBilinForm

/-- Propositional unfolding of `perfectFluidEMT`. -/
lemma perfectFluidEMT_def (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) (σ p : M → ℝ) (x : M) :
    perfectFluidEMT g u σ p x =
      (σ x + p x) • outerSquareBilin u x + p x • (g x).toBilinForm := by rfl

/-- Pointwise evaluation of `perfectFluidEMT`. -/
@[simp, grind =]
lemma perfectFluidEMT_apply (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) (σ p : M → ℝ) (x : M)
    (a b : TangentSpace I x) :
    perfectFluidEMT g u σ p x a b = (σ x + p x) * (u x a * u x b) + p x * g x a b := by
  simp [perfectFluidEMT_def]

/-- Symmetry of `perfectFluidEMT`. -/
lemma perfectFluidEMT_isSymm (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) (σ p : M → ℝ) (x : M) :
    (perfectFluidEMT g u σ p x).IsSymm :=
  ⟨fun a b ↦ by simp [mul_comm, g.apply_comm]⟩

end PerfectFluidEMT

section PerfectFluid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A Lorentzian manifold `(M, g)` is a **perfect fluid spacetime (PFS)** with velocity `1`-form
`u` and scalar coefficients `(α, β)` (eq `(1.1)`) when `u` is unit timelike, `α` and `β` do not
vanish simultaneously, and `Ric = α g + β u ⊗ u`. -/
def IsPerfectFluidSpacetime [T2Space M] (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (α β : M → ℝ) : Prop :=
  IsUnitTimelikeForm g u ∧ (∀ x : M, α x ≠ 0 ∨ β x ≠ 0) ∧
    ∀ (x : M) (a b : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x a b = α x * g x a b + β x * (u x a * u x b)

/-- Propositional unfolding of `IsPerfectFluidSpacetime`. -/
lemma isPerfectFluidSpacetime_def [T2Space M] (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (α β : M → ℝ) :
    IsPerfectFluidSpacetime g u α β ↔
      IsUnitTimelikeForm g u ∧ (∀ x : M, α x ≠ 0 ∨ β x ≠ 0) ∧
        ∀ (x : M) (a b : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x a b = α x * g x a b + β x * (u x a * u x b) :=
  Iff.rfl

/-- Characterization of `IsPerfectFluidSpacetime`. -/
@[simp, grind =]
lemma isPerfectFluidSpacetime_iff [T2Space M] (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (α β : M → ℝ) :
    IsPerfectFluidSpacetime g u α β ↔
      IsUnitTimelikeForm g u ∧ (∀ x : M, α x ≠ 0 ∨ β x ≠ 0) ∧
        ∀ (x : M) (a b : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x a b = α x * g x a b + β x * (u x a * u x b) :=
  Iff.rfl

/-- Pointwise Ricci tensor equation of a perfect fluid spacetime. -/
theorem IsPerfectFluidSpacetime.ricciTensor_eq [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ} {α β : M → ℝ}
    (hpfs : IsPerfectFluidSpacetime g u α β) (x : M) (a b : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x a b = α x * g x a b + β x * (u x a * u x b) :=
  hpfs.2.2 x a b

/-- Metric trace of `perfectFluidEMT` in dimension `4` for a unit timelike `1`-form `u`:
`tr_g(T) = 3 p - σ`. -/
theorem metricTrace_perfectFluidEMT {u : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hu : IsUnitTimelikeForm g u) (σ p : M → ℝ)
    (hdim : Module.finrank ℝ E = 4) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (perfectFluidEMT g u σ p x) =
      3 * p x - σ x := by
  rw [perfectFluidEMT_def, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    metricTrace_outerSquareBilin, hu x, LinearMap.BilinForm.metricTrace_self,
    TauCeti.finrank_tangentSpace, hdim]
  ring

/-- **Einstein's field equations** without cosmological constant:
`κ T_{lk} - R_{lk} + (R / 2) g_{lk} = 0` (eq `(1.3)`). -/
def SatisfiesEinsteinFieldEq [T2Space M]
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (κ : ℝ) : Prop :=
  ∀ (x : M) (a b : TangentSpace I x),
    κ * T x a b - g.leviCivitaConnection.ricciTensor x a b +
      (g.scalarCurvature g.leviCivitaConnection x / 2) * g x a b = 0

/-- Propositional unfolding of `SatisfiesEinsteinFieldEq`. -/
lemma satisfiesEinsteinFieldEq_def [T2Space M]
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (κ : ℝ) :
    SatisfiesEinsteinFieldEq g T κ ↔
      ∀ (x : M) (a b : TangentSpace I x),
        κ * T x a b - g.leviCivitaConnection.ricciTensor x a b +
          (g.scalarCurvature g.leviCivitaConnection x / 2) * g x a b = 0 :=
  Iff.rfl

/-- Characterization of `SatisfiesEinsteinFieldEq`. -/
@[simp, grind =]
lemma satisfiesEinsteinFieldEq_iff [T2Space M]
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (κ : ℝ) :
    SatisfiesEinsteinFieldEq g T κ ↔
      ∀ (x : M) (a b : TangentSpace I x),
        κ * T x a b - g.leviCivitaConnection.ricciTensor x a b +
          (g.scalarCurvature g.leviCivitaConnection x / 2) * g x a b = 0 :=
  Iff.rfl

end PerfectFluid

section FluidEquationsOfState

variable {M : Type*}

/-- Stiff matter fluid epoch (`σ = p`). -/
def IsStiffFluid (σ p : M → ℝ) : Prop := ∀ x : M, σ x = p x

/-- Dark energy epoch (`σ + p = 0`). -/
def IsDarkEnergy (σ p : M → ℝ) : Prop := ∀ x : M, σ x + p x = 0

/-- Dust matter fluid (`p = 0`). -/
def IsDustFluid (p : M → ℝ) : Prop := ∀ x : M, p x = 0

/-- Radiation era (`σ = 3 p`). -/
def IsRadiationFluid (σ p : M → ℝ) : Prop := ∀ x : M, σ x = 3 * p x

/-- Characterization of `IsStiffFluid`. -/
@[simp, grind =]
lemma isStiffFluid_iff (σ p : M → ℝ) : IsStiffFluid σ p ↔ ∀ x : M, σ x = p x := Iff.rfl

/-- Characterization of `IsDarkEnergy`. -/
@[simp, grind =]
lemma isDarkEnergy_iff (σ p : M → ℝ) : IsDarkEnergy σ p ↔ ∀ x : M, σ x + p x = 0 := Iff.rfl

/-- Characterization of `IsDustFluid`. -/
@[simp, grind =]
lemma isDustFluid_iff (p : M → ℝ) : IsDustFluid p ↔ ∀ x : M, p x = 0 := Iff.rfl

/-- Characterization of `IsRadiationFluid`. -/
@[simp, grind =]
lemma isRadiationFluid_iff (σ p : M → ℝ) :
    IsRadiationFluid σ p ↔ ∀ x : M, σ x = 3 * p x := Iff.rfl

end FluidEquationsOfState

/-! ### 3. Pseudo Generalized Ricci-Recurrent Manifolds and PQE Spacetimes -/

section PseudoGenRicciRecurrent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Conditions `(1.8)` for a `(0, 2)` structure tensor `D` relative to `(g, u)`:
symmetry `D_{lk} = D_{kl}`, tracelessness `g^{lk} D_{lk} = 0`, and orthogonality
`D_{lk} u^k = 0`. -/
def IsStructureTensor (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  (∀ (x : M) (a b : TangentSpace I x), D x a b = D x b a) ∧
    (∀ x : M, (g x).toBilinForm.metricTrace (g.nondegenerate x) (D x) = 0) ∧
    (∀ (x : M) (a : TangentSpace I x), D x a (g.sharp x (u x)) = 0)

/-- Propositional unfolding of `IsStructureTensor`. -/
lemma isStructureTensor_def (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsStructureTensor g u D ↔
      (∀ (x : M) (a b : TangentSpace I x), D x a b = D x b a) ∧
        (∀ x : M, (g x).toBilinForm.metricTrace (g.nondegenerate x) (D x) = 0) ∧
        (∀ (x : M) (a : TangentSpace I x), D x a (g.sharp x (u x)) = 0) :=
  Iff.rfl

/-- Characterization of `IsStructureTensor`. -/
@[simp, grind =]
lemma isStructureTensor_iff (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsStructureTensor g u D ↔
      (∀ (x : M) (a b : TangentSpace I x), D x a b = D x b a) ∧
        (∀ x : M, (g x).toBilinForm.metricTrace (g.nondegenerate x) (D x) = 0) ∧
        (∀ (x : M) (a : TangentSpace I x), D x a (g.sharp x (u x)) = 0) :=
  Iff.rfl

/-- Symmetry of a structure tensor. -/
lemma IsStructureTensor.comm {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hD : IsStructureTensor g u D) (x : M) (a b : TangentSpace I x) :
    D x a b = D x b a :=
  hD.1 x a b

/-- Metric trace-freeness of a structure tensor. -/
lemma IsStructureTensor.metricTrace_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hD : IsStructureTensor g u D) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (D x) = 0 :=
  hD.2.1 x

/-- Right contraction of a structure tensor with `u♯` vanishes. -/
lemma IsStructureTensor.apply_sharp_right
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hD : IsStructureTensor g u D) (x : M) (a : TangentSpace I x) :
    D x a (g.sharp x (u x)) = 0 :=
  hD.2.2 x a

/-- Left contraction of a structure tensor with `u♯` vanishes. -/
lemma IsStructureTensor.apply_sharp_left
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hD : IsStructureTensor g u D) (x : M) (b : TangentSpace I x) :
    D x (g.sharp x (u x)) b = 0 := by
  rw [hD.comm, hD.apply_sharp_right]

/-- The **pseudo generalized Ricci-recurrent differential identity** `(1.7)`:
`(∇_i Ric)_{lk} = u_i Ric_{lk} + v_i g_{lk} + w_i D_{lk}` (recall `derivRicciTensor x l k i`
places the differentiation direction `i` last). -/
def SatisfiesRicciRecurrenceEq [T2Space M]
    (u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ (x : M) (l k i : TangentSpace I x),
    g.leviCivitaConnection.derivRicciTensor x l k i =
      u x i * g.leviCivitaConnection.ricciTensor x l k +
        v x i * g x l k +
        w x i * D x l k

/-- Propositional unfolding of `SatisfiesRicciRecurrenceEq`. -/
lemma satisfiesRicciRecurrenceEq_def [T2Space M]
    (u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    SatisfiesRicciRecurrenceEq g u v w D ↔
      ∀ (x : M) (l k i : TangentSpace I x),
        g.leviCivitaConnection.derivRicciTensor x l k i =
          u x i * g.leviCivitaConnection.ricciTensor x l k +
            v x i * g x l k +
            w x i * D x l k :=
  Iff.rfl

/-- Characterization of `SatisfiesRicciRecurrenceEq`. -/
@[simp, grind =]
lemma satisfiesRicciRecurrenceEq_iff [T2Space M]
    (u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    SatisfiesRicciRecurrenceEq g u v w D ↔
      ∀ (x : M) (l k i : TangentSpace I x),
        g.leviCivitaConnection.derivRicciTensor x l k i =
          u x i * g.leviCivitaConnection.ricciTensor x l k +
            v x i * g x l k +
            w x i * D x l k :=
  Iff.rfl

/-- **Pseudo generalized Ricci-recurrent manifold $P(GR_n)$** (eqs `(1.7)`–`(1.8)`):
`u, v, w` are nowhere-vanishing `1`-forms, `D` satisfies `(1.8)`, and `∇Ric` satisfies `(1.7)`. -/
def IsPseudoGenRicciRecurrent [T2Space M]
    (u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  (∀ x : M, u x ≠ 0) ∧ (∀ x : M, v x ≠ 0) ∧ (∀ x : M, w x ≠ 0) ∧
    IsStructureTensor g u D ∧ SatisfiesRicciRecurrenceEq g u v w D

/-- Propositional unfolding of `IsPseudoGenRicciRecurrent`. -/
lemma isPseudoGenRicciRecurrent_def [T2Space M]
    (u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsPseudoGenRicciRecurrent g u v w D ↔
      (∀ x : M, u x ≠ 0) ∧ (∀ x : M, v x ≠ 0) ∧ (∀ x : M, w x ≠ 0) ∧
        IsStructureTensor g u D ∧ SatisfiesRicciRecurrenceEq g u v w D :=
  Iff.rfl

/-- Characterization of `IsPseudoGenRicciRecurrent`. -/
@[simp, grind =]
lemma isPseudoGenRicciRecurrent_iff [T2Space M]
    (u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsPseudoGenRicciRecurrent g u v w D ↔
      (∀ x : M, u x ≠ 0) ∧ (∀ x : M, v x ≠ 0) ∧ (∀ x : M, w x ≠ 0) ∧
        IsStructureTensor g u D ∧ SatisfiesRicciRecurrenceEq g u v w D :=
  Iff.rfl

/-- **$P(GR_4)$ spacetime**: a `4`-dimensional Lorentzian manifold (`IsLorentzianMetric 3 g`)
satisfying `IsPseudoGenRicciRecurrent g u v w D` with `u` unit timelike. -/
def IsPseudoGenRicciRecurrentSpacetime [T2Space M]
    (u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  Module.finrank ℝ E = 4 ∧ IsLorentzianMetric 3 g ∧ IsUnitTimelikeForm g u ∧
    IsPseudoGenRicciRecurrent g u v w D

/-- Propositional unfolding of `IsPseudoGenRicciRecurrentSpacetime`. -/
lemma isPseudoGenRicciRecurrentSpacetime_def [T2Space M]
    (u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsPseudoGenRicciRecurrentSpacetime g u v w D ↔
      Module.finrank ℝ E = 4 ∧ IsLorentzianMetric 3 g ∧ IsUnitTimelikeForm g u ∧
        IsPseudoGenRicciRecurrent g u v w D :=
  Iff.rfl

/-- Characterization of `IsPseudoGenRicciRecurrentSpacetime`. -/
@[simp, grind =]
lemma isPseudoGenRicciRecurrentSpacetime_iff [T2Space M]
    (u v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsPseudoGenRicciRecurrentSpacetime g u v w D ↔
      Module.finrank ℝ E = 4 ∧ IsLorentzianMetric 3 g ∧ IsUnitTimelikeForm g u ∧
        IsPseudoGenRicciRecurrent g u v w D :=
  Iff.rfl

/-- Algebraic **pseudo quasi-Einstein (PQE) Ricci decomposition** `(3.1)`:
`Ric = α₁ g + α₂ (u ⊗ u) + α₃ D` for a unit timelike `1`-form `u` and structure tensor `D`. -/
def HasPQERicciForm [T2Space M] (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (α₁ α₂ α₃ : M → ℝ) : Prop :=
  IsUnitTimelikeForm g u ∧ IsStructureTensor g u D ∧
    ∀ (x : M) (a b : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x a b =
        α₁ x * g x a b + α₂ x * (u x a * u x b) + α₃ x * D x a b

/-- Characterization of `HasPQERicciForm`. -/
@[simp, grind =]
lemma hasPQERicciForm_iff [T2Space M] (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (α₁ α₂ α₃ : M → ℝ) :
    HasPQERicciForm g u D α₁ α₂ α₃ ↔
      IsUnitTimelikeForm g u ∧ IsStructureTensor g u D ∧
        ∀ (x : M) (a b : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x a b =
            α₁ x * g x a b + α₂ x * (u x a * u x b) + α₃ x * D x a b :=
  Iff.rfl

/-- **Pseudo quasi-Einstein (PQE) spacetime** (Definition 3.1, eq `(3.1)`):
`Ric = α₁ g + α₂ (u ⊗ u) + α₃ D` with smooth nowhere-vanishing scalar functions `α₁, α₂, α₃`. -/
def IsPseudoQuasiEinstein [T2Space M] (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (α₁ α₂ α₃ : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ α₁ ∧ ContMDiff I 𝓘(ℝ) ∞ α₂ ∧ ContMDiff I 𝓘(ℝ) ∞ α₃ ∧
    (∀ x : M, α₁ x ≠ 0) ∧ (∀ x : M, α₂ x ≠ 0) ∧ (∀ x : M, α₃ x ≠ 0) ∧
    HasPQERicciForm g u D α₁ α₂ α₃

/-- Characterization of `IsPseudoQuasiEinstein`. -/
@[simp, grind =]
lemma isPseudoQuasiEinstein_iff [T2Space M] (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (α₁ α₂ α₃ : M → ℝ) :
    IsPseudoQuasiEinstein g u D α₁ α₂ α₃ ↔
      ContMDiff I 𝓘(ℝ) ∞ α₁ ∧ ContMDiff I 𝓘(ℝ) ∞ α₂ ∧ ContMDiff I 𝓘(ℝ) ∞ α₃ ∧
        (∀ x : M, α₁ x ≠ 0) ∧ (∀ x : M, α₂ x ≠ 0) ∧ (∀ x : M, α₃ x ≠ 0) ∧
        HasPQERicciForm g u D α₁ α₂ α₃ :=
  Iff.rfl

/-- Smooth unit timelike **torse-forming `1`-form** condition `(4.1)`:
`∇_k u_i = φ (g_{ki} + u_k u_i)`. -/
def IsTorseFormingUnitTimelikeForm (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (φ : M → ℝ) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (u x)) ∧
    IsUnitTimelikeForm g u ∧
    ∀ (x : M) (k i : TangentSpace I x),
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) u x k i =
        φ x * (g x k i + u x k * u x i)

/-- Characterization of `IsTorseFormingUnitTimelikeForm`. -/
@[simp, grind =]
lemma isTorseFormingUnitTimelikeForm_iff (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (φ : M → ℝ) :
    IsTorseFormingUnitTimelikeForm g u φ ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (u x)) ∧
        IsUnitTimelikeForm g u ∧
        ∀ (x : M) (k i : TangentSpace I x),
          g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) u x k i =
            φ x * (g x k i + u x k * u x i) :=
  Iff.rfl

/-- **Ricci eigenvector `1`-form** condition `(4.2)`:
`Ric_{ij} u^j = θ u_i`. -/
def IsRicciEigenvectorForm [T2Space M] (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (θ : M → ℝ) : Prop :=
  ∀ (x : M) (i : TangentSpace I x),
    g.leviCivitaConnection.ricciTensor x i (g.sharp x (u x)) = θ x * u x i

/-- Characterization of `IsRicciEigenvectorForm`. -/
@[simp, grind =]
lemma isRicciEigenvectorForm_iff [T2Space M] (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (θ : M → ℝ) :
    IsRicciEigenvectorForm g u θ ↔
      ∀ (x : M) (i : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x i (g.sharp x (u x)) = θ x * u x i :=
  Iff.rfl

end PseudoGenRicciRecurrent

/-! ### 4. Modified Gravity (`f(R, T^2)` and `f(R^*)`), Energy Conditions, and Model A -/

section ModifiedGravity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Full quadratic metric contraction `B_{ij} B^{ij}` of a symmetric `(0, 2)` tensor `B` at `x`,
defined basis-independently as `tr((g♯ B)^2)`. -/
def bilinSquareNorm (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((g x).toBilinForm.metricOp (g.nondegenerate x) B ^ 2)

/-- Propositional unfolding of `bilinSquareNorm`. -/
lemma bilinSquareNorm_def (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    bilinSquareNorm g x B =
      LinearMap.trace ℝ (TangentSpace I x)
        ((g x).toBilinForm.metricOp (g.nondegenerate x) B ^ 2) := by
  rfl

/-- Dual-basis formula for `bilinSquareNorm` on any symmetric bilinear form `B`:
`bilinSquareNorm g x B = ∑ i, ∑ j, B (b i) (d j) * B (d i) (b j)`. -/
theorem bilinSquareNorm_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    {B : LinearMap.BilinForm ℝ (TangentSpace I x)} (hB : B.IsSymm) :
    bilinSquareNorm g x B =
      ∑ i, ∑ j,
        B (b i) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) *
          B ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b j) := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let L := (g x).toBilinForm.metricOp (g.nondegenerate x) B
  have hexp (u : TangentSpace I x) : L u = ∑ j, B u (d j) • b j := by
    conv_lhs => rw [← b.sum_repr (L u)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : b.repr (L u) j = g x (d j) (L u) := by
      conv_rhs => rw [← b.sum_repr (L u)]
      simp only [map_sum, map_smul, smul_eq_mul]
      have hd (k : ι) : g x (d j) (b k) = if j = k then 1 else 0 := by
        simpa only [ContinuousLinearMap.toBilinForm_apply, eq_comm] using
          (g x).toBilinForm.apply_dualBasis_left (g.nondegenerate x) b j k
      simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hj, g.apply_comm x (d j),
      show g x (L u) (d j) = B u (d j) from
        LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x) B u (d j)]
  rw [bilinSquareNorm_def, sq, ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm
      (g.nondegenerate x),
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change g x (L (L (b i))) (d i) = _
  rw [show g x (L (L (b i))) (d i) = B (L (b i)) (d i) from
      LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x) B _ _,
    hexp (b i), map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [d, map_smul, LinearMap.smul_apply, smul_eq_mul, hB.eq (b j) (d i)]

/-- The **Ricci-tensor-squared scalar** `R^* = R_{jk} R^{jk}` (eq `(e5.2)`). -/
def ricciSquared [T2Space M] (x : M) : ℝ :=
  bilinSquareNorm g x (g.leviCivitaConnection.ricciTensor x)

/-- Propositional unfolding of `ricciSquared`. -/
lemma ricciSquared_def [T2Space M] (x : M) :
    ricciSquared g x = bilinSquareNorm g x (g.leviCivitaConnection.ricciTensor x) := by rfl

/-- The squared-Ricci `(0, 2)` contraction `R^h_j R_{kh}` appearing in `(e5.3)`. -/
def ricciContractSq [T2Space M] (x : M) (a b : TangentSpace I x) : ℝ :=
  g.leviCivitaConnection.ricciTensor x (g.ricciOp g.leviCivitaConnection x a) b

/-- Propositional unfolding of `ricciContractSq`. -/
lemma ricciContractSq_def [T2Space M] (x : M) (a b : TangentSpace I x) :
    ricciContractSq g x a b =
      g.leviCivitaConnection.ricciTensor x (g.ricciOp g.leviCivitaConnection x a) b := by
  rfl

end ModifiedGravity

section ThetaTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The perfect-fluid variation tensor `Θ_{jk} = -(4 p σ + 3 p^2 + σ^2) u_j u_k` (eq `(e3)`). -/
def perfectFluidThetaTensor (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) (σ p : M → ℝ) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  -(4 * p x * σ x + 3 * p x ^ 2 + σ x ^ 2) • outerSquareBilin u x

/-- Pointwise evaluation of `perfectFluidThetaTensor`. -/
@[simp, grind =]
lemma perfectFluidThetaTensor_apply (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (σ p : M → ℝ) (x : M) (a b : TangentSpace I x) :
    perfectFluidThetaTensor u σ p x a b =
      -(4 * p x * σ x + 3 * p x ^ 2 + σ x ^ 2) * (u x a * u x b) := by
  simp [perfectFluidThetaTensor]

end ThetaTensor

section ModifiedGravityFieldEq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Field equation `(e1)` of `f(R, T^2) = R + T^2` gravity `(e4)` with perfect fluid matter
`(1.2)` and `(e3)`: `Ric_{jk} + Θ_{jk} = T_{jk} + (1 / 2) (Scal + T^2) g_{jk}`. -/
def SatisfiesFRT2LinearFieldEq [T2Space M]
    (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) (σ p : M → ℝ) : Prop :=
  ∀ (x : M) (a b : TangentSpace I x),
    g.leviCivitaConnection.ricciTensor x a b + perfectFluidThetaTensor u σ p x a b =
      perfectFluidEMT g u σ p x a b +
        ((g.scalarCurvature g.leviCivitaConnection x +
          bilinSquareNorm g x (perfectFluidEMT g u σ p x)) / 2) * g x a b

/-- Characterization of `SatisfiesFRT2LinearFieldEq`. -/
@[simp, grind =]
lemma satisfiesFRT2LinearFieldEq_iff [T2Space M]
    (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) (σ p : M → ℝ) :
    SatisfiesFRT2LinearFieldEq g u σ p ↔
      ∀ (x : M) (a b : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x a b + perfectFluidThetaTensor u σ p x a b =
          perfectFluidEMT g u σ p x a b +
            ((g.scalarCurvature g.leviCivitaConnection x +
              bilinSquareNorm g x (perfectFluidEMT g u σ p x)) / 2) * g x a b :=
  Iff.rfl

/-- Field equation `(e5.3)` of `f(R^*)` Ricci-tensor-squared gravity:
`Ric_{jk} + 2 f'(R^*) R^h_j R_{kh} - (1 / 2) (Scal + f(R^*)) g_{jk} = κ T_{jk}`. -/
def SatisfiesFRicSqFieldEq [T2Space M]
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (f : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ (x : M) (a b : TangentSpace I x),
    g.leviCivitaConnection.ricciTensor x a b +
        2 * deriv f (ricciSquared g x) * ricciContractSq g x a b -
        ((g.scalarCurvature g.leviCivitaConnection x + f (ricciSquared g x)) / 2) * g x a b =
      κ * T x a b

/-- Characterization of `SatisfiesFRicSqFieldEq`. -/
@[simp, grind =]
lemma satisfiesFRicSqFieldEq_iff [T2Space M]
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (f : ℝ → ℝ) (κ : ℝ) :
    SatisfiesFRicSqFieldEq g T f κ ↔
      ∀ (x : M) (a b : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x a b +
            2 * deriv f (ricciSquared g x) * ricciContractSq g x a b -
            ((g.scalarCurvature g.leviCivitaConnection x + f (ricciSquared g x)) / 2) * g x a b =
          κ * T x a b :=
  Iff.rfl

end ModifiedGravityFieldEq

section EnergyConditionsAndModelA

/-- Null Energy Condition (`NEC`): `0 ≤ σ + p`. -/
def SatisfiesNEC (σ p : ℝ) : Prop := 0 ≤ σ + p

/-- Strong Energy Condition (`SEC`): `0 ≤ σ + p` and `0 ≤ σ + 3 p`. -/
def SatisfiesSEC (σ p : ℝ) : Prop := 0 ≤ σ + p ∧ 0 ≤ σ + 3 * p

/-- Dominant Energy Condition (`DEC`): `0 ≤ σ + p`, `0 ≤ σ - p`, and `0 ≤ σ`. -/
def SatisfiesDEC (σ p : ℝ) : Prop := 0 ≤ σ + p ∧ 0 ≤ σ - p ∧ 0 ≤ σ

/-- Weak Energy Condition (`WEC`): `0 ≤ σ + p` and `0 ≤ σ`. -/
def SatisfiesWEC (σ p : ℝ) : Prop := 0 ≤ σ + p ∧ 0 ≤ σ

@[simp, grind =] lemma satisfiesNEC_iff (σ p : ℝ) : SatisfiesNEC σ p ↔ 0 ≤ σ + p := Iff.rfl
@[simp, grind =] lemma satisfiesSEC_iff (σ p : ℝ) :
    SatisfiesSEC σ p ↔ 0 ≤ σ + p ∧ 0 ≤ σ + 3 * p := Iff.rfl
@[simp, grind =] lemma satisfiesDEC_iff (σ p : ℝ) :
    SatisfiesDEC σ p ↔ 0 ≤ σ + p ∧ 0 ≤ σ - p ∧ 0 ≤ σ := Iff.rfl
@[simp, grind =] lemma satisfiesWEC_iff (σ p : ℝ) :
    SatisfiesWEC σ p ↔ 0 ≤ σ + p ∧ 0 ≤ σ := Iff.rfl

/-- Modified gravity Model A function `f(r) = ln r - exp(-r)` from Section 6.A. -/
def modelAF (r : ℝ) : ℝ := Real.log r - Real.exp (-r)

/-- Propositional unfolding of `modelAF`. -/
lemma modelAF_def (r : ℝ) : modelAF r = Real.log r - Real.exp (-r) := by rfl

/-- Derivative of `modelAF` at any `r ≠ 0`: `f'(r) = r⁻¹ + exp(-r)`. -/
theorem hasDerivAt_modelAF {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt modelAF (r⁻¹ + Real.exp (-r)) r := by
  have hlog : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-r)) r := by
    simpa using (hasDerivAt_neg r).exp
  convert hlog.fun_sub hexp using 1
  · rfl
  · ring

/-- Value of `deriv modelAF r` at any `r ≠ 0`. -/
@[simp, grind =]
theorem deriv_modelAF {r : ℝ} (hr : r ≠ 0) :
    deriv modelAF r = r⁻¹ + Real.exp (-r) :=
  (hasDerivAt_modelAF hr).deriv

/-- Energy density expression `(5.11)` of Model A in `(κ, θ, R)`. -/
def modelASigma (κ θ R : ℝ) : ℝ :=
  let r := 12 * θ ^ 2 - 6 * θ * R + R ^ 2
  (3 * θ - R / 2 - 2 * (3 * θ - R) ^ 2 / r + Real.log r / 2 -
    (1 / 2 + 2 * (3 * θ - R) ^ 2) * Real.exp (-r)) / κ

/-- Isotropic pressure expression `(5.12)` of Model A in `(κ, θ, R)`. -/
def modelAP (κ θ R : ℝ) : ℝ :=
  let r := 12 * θ ^ 2 - 6 * θ * R + R ^ 2
  (θ - R / 2 + 2 * θ ^ 2 / r - Real.log r / 2 +
    (1 / 2 + 2 * θ ^ 2) * Real.exp (-r)) / κ

/-- Propositional unfolding of `modelASigma`. -/
lemma modelASigma_def (κ θ R : ℝ) :
    modelASigma κ θ R =
      let r := 12 * θ ^ 2 - 6 * θ * R + R ^ 2
      (3 * θ - R / 2 - 2 * (3 * θ - R) ^ 2 / r + Real.log r / 2 -
        (1 / 2 + 2 * (3 * θ - R) ^ 2) * Real.exp (-r)) / κ := by
  rfl

/-- Propositional unfolding of `modelAP`. -/
lemma modelAP_def (κ θ R : ℝ) :
    modelAP κ θ R =
      let r := 12 * θ ^ 2 - 6 * θ * R + R ^ 2
      (θ - R / 2 + 2 * θ ^ 2 / r - Real.log r / 2 +
        (1 / 2 + 2 * θ ^ 2) * Real.exp (-r)) / κ := by
  rfl

end EnergyConditionsAndModelA

end Papers.arxiv_2407_07104

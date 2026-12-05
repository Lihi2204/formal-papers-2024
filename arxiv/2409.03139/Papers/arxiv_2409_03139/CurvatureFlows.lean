module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Ginder, Karel Svadlenka, Takuma
   Muramatsu, "Approximation and application of minimizing movements for surface PDE",
   arXiv:2409.03139 (v1), https://arxiv.org/abs/2409.03139v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.ColatitudeChart
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion

/-!
# Intrinsic Surface Curvature Flows, Multiphase Interface Junctions, and Meridian Networks

Intrinsic surface mean curvature flow (Surface MCF) and surface hyperbolic mean curvature flow
(Surface HMCF) for simple closed curves on `[0, T)` on boundaryless `C²` Riemannian surfaces,
unordered-pair multiphase interface junction sets, multiphase Surface HMCF with endpoint junction
continuity, the first-step forward-Euler normal displacement rule, and explicit two-phase and
three-phase spherical meridian networks on `(S², 𝓡 2)`, verified under standard Lean axioms.

## Main declarations

- `IsUnitNormalField`, `outwardGeodesicCurvature`, `SolvesSurfaceMCF`, `SolvesSurfaceHMCF`: unit
  normal fields, outward signed geodesic curvature, and classical finite-horizon Surface MCF and
  Surface HMCF predicates for simple closed curves.
- `interfaceUnion`, `otherInterfaces`, `connectedInterfaces`, `interfaceJunctions`,
  `mem_interfaceJunctions_iff`, `twoPhase_interfaceJunctions_eq_empty`,
  `ambientNormalEulerStep`, `ambientNormalEulerStep_eq_iff_of_ne_zero`: symmetric-safe multiphase
  interface network topology, empty two-phase junctions, and first-step junction coincidence.
- `SolvesMultiphaseSurfaceHMCF`, `endpoint_mem_interfaceJunctions_of_eq`: multiphase intrinsic
  Surface HMCF solution predicate with endpoint junction continuity across connected interfaces.
- `acceleration_sphere_eq_of_hasDerivAt`, `northPole`, `southPole`, `northPole_ne_southPole`,
  `meridianCurve`, `meridianUnitNormal`, `meridianArc`, `threePhaseMeridianAngle`,
  `threePhaseMeridianInterfaces`, `interfaceJunctions_threePhaseMeridianInterfaces_zero_one`,
  `solvesMultiphaseSurfaceHMCF_threePhaseMeridian`: round-sphere covariant acceleration criterion
  and concrete three-phase geodesic meridian lune network on `(S², 𝓡 2)` with triple junctions
  `{northPole, southPole}`.

## Source correspondence

All declarations correspond to `arXiv:2409.03139v1` (`main.tex`):
- Surface MCF and Surface HMCF `\label{surface_MCF}`, `\label{surface_HMCF}` (`main.tex:964-985`).
- Multiphase interface junctions, multiphase Surface HMCF `\label{shmcf_eq}`, and first-step
  normal displacement (`main.tex:2334-2362`).

## Formalization Notes

- In `\label{surface_HMCF}` (`arXiv:2409.03139v1`, `main.tex:978`), `γ^S_t(0, s) = v_0 ν^S(t, s)`
  leaves `t` unbound; `SolvesSurfaceHMCF` evaluates `ν` at `t = 0` (`v₀ s • ν 0 s`), matching
  `\eqref{shmcf_eq}` (`main.tex:2352`).
- In `main.tex:2340-2345`, `\mathcal{F}_{ij} = \Gamma - \Gamma_{ij}` and `\Sigma_{\Gamma_{ij}}`
  denote distinct pairwise interfaces other than the unordered interface `{i, j}`;
  `otherInterfaces` excludes `k = l`, `(i, j)`, and `(j, i)` so `Γ j i ∉ otherInterfaces Γ i j`.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_03139

open Bundle CovariantDerivative Filter Metric Set
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Intrinsic surface MCF and surface HMCF on a Riemannian surface -/

/-- A tangent field `ν` along `γ : ℝ → M` is a unit normal field if `‖ν s‖ = 1` and `ν s` is
orthogonal to `curveVelocity I γ s` for all `s`. -/
def IsUnitNormalField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (γ : ℝ → M) (ν : ∀ s, TangentSpace I (γ s)) : Prop :=
  ∀ s, ‖ν s‖ = 1 ∧ ⟪ν s, TauCeti.Manifold.curveVelocity I γ s⟫_ℝ = 0

/-- Defining formula for `IsUnitNormalField`. -/
theorem isUnitNormalField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (γ : ℝ → M) (ν : ∀ s, TangentSpace I (γ s)) :
    IsUnitNormalField I γ ν ↔
      ∀ s, ‖ν s‖ = 1 ∧ ⟪ν s, TauCeti.Manifold.curveVelocity I γ s⟫_ℝ = 0 := by rfl

section SurfaceCurvatureFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Outward-normal signed geodesic curvature `κ^S` of `γ` relative to `ν`: positive when `γ` bends
inward (`-ν`), so `-κ^S • ν = geodesicCurvature γ ν • ν`. -/
def outwardGeodesicCurvature (γ : ℝ → M) (ν : ∀ s, TangentSpace I (γ s)) (s : ℝ) : ℝ :=
  -TauCeti.Manifold.geodesicCurvature γ ν s

/-- Defining formula for `outwardGeodesicCurvature`. -/
theorem outwardGeodesicCurvature_def (γ : ℝ → M) (ν : ∀ s, TangentSpace I (γ s)) (s : ℝ) :
    outwardGeodesicCurvature I γ ν s = -TauCeti.Manifold.geodesicCurvature γ ν s := by rfl

/-- `outwardGeodesicCurvature` relative to `ν` equals `geodesicCurvature` relative to `-ν`. -/
theorem outwardGeodesicCurvature_eq_geodesicCurvature_neg (γ : ℝ → M)
    (ν : ∀ s, TangentSpace I (γ s)) (s : ℝ) :
    outwardGeodesicCurvature I γ ν s = TauCeti.Manifold.geodesicCurvature γ (-ν) s := by
  rw [outwardGeodesicCurvature_def, TauCeti.Manifold.geodesicCurvature_neg]

/-- Normal curvature vector identity `-κ^S • ν = geodesicCurvature γ ν • ν`. -/
theorem neg_outwardGeodesicCurvature_smul (γ : ℝ → M) (ν : ∀ s, TangentSpace I (γ s)) (s : ℝ) :
    -outwardGeodesicCurvature I γ ν s • ν s = TauCeti.Manifold.geodesicCurvature γ ν s • ν s := by
  rw [outwardGeodesicCurvature_def, neg_neg]

/-- Classical solution predicate on `[0, T)` for intrinsic surface mean curvature flow
`γ_t = -κ^S ν` of an `L`-periodic simple regular `C²` closed curve family `γ` with outward unit
normal `ν` and initial curve `γ₀`. -/
def SolvesSurfaceMCF (T L : ℝ) (γ₀ : ℝ → M) (γ : ℝ → ℝ → M)
    (ν : ∀ t s, TangentSpace I (γ t s)) : Prop :=
  0 < T ∧ 0 < L ∧ (∀ t ∈ Set.Ico 0 T, ∀ s, γ t (s + L) = γ t s) ∧
    (∀ t ∈ Set.Ico 0 T, Set.InjOn (γ t) (Set.Ico 0 L)) ∧
    (∀ t ∈ Set.Ico 0 T, ContMDiff 𝓘(ℝ) I 2 (γ t)) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ s, TauCeti.Manifold.curveVelocity I (γ t) s ≠ 0) ∧
    (∀ t ∈ Set.Ico 0 T, IsUnitNormalField I (γ t) (ν t)) ∧ (∀ s, γ 0 s = γ₀ s) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ s, MDifferentiableAt 𝓘(ℝ) I (fun r ↦ γ r s) t ∧
      TauCeti.Manifold.curveVelocity I (fun r ↦ γ r s) t =
        -outwardGeodesicCurvature I (γ t) (ν t) s • ν t s

/-- Defining formula for `SolvesSurfaceMCF`. -/
theorem solvesSurfaceMCF_def (T L : ℝ) (γ₀ : ℝ → M) (γ : ℝ → ℝ → M)
    (ν : ∀ t s, TangentSpace I (γ t s)) :
    SolvesSurfaceMCF I T L γ₀ γ ν ↔
      0 < T ∧ 0 < L ∧ (∀ t ∈ Set.Ico 0 T, ∀ s, γ t (s + L) = γ t s) ∧
        (∀ t ∈ Set.Ico 0 T, Set.InjOn (γ t) (Set.Ico 0 L)) ∧
        (∀ t ∈ Set.Ico 0 T, ContMDiff 𝓘(ℝ) I 2 (γ t)) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ s, TauCeti.Manifold.curveVelocity I (γ t) s ≠ 0) ∧
        (∀ t ∈ Set.Ico 0 T, IsUnitNormalField I (γ t) (ν t)) ∧ (∀ s, γ 0 s = γ₀ s) ∧
        ∀ t ∈ Set.Ioo 0 T, ∀ s, MDifferentiableAt 𝓘(ℝ) I (fun r ↦ γ r s) t ∧
          TauCeti.Manifold.curveVelocity I (fun r ↦ γ r s) t =
            -outwardGeodesicCurvature I (γ t) (ν t) s • ν t s := by rfl

/-- Classical solution predicate on `[0, T)` for intrinsic surface hyperbolic mean curvature flow
`D_t γ_t = -κ^S ν` of an `L`-periodic simple regular `C²` closed curve family `γ` with outward
unit normal `ν`, initial curve `γ₀`, and initial normal speed `v₀` at `t = 0`. -/
def SolvesSurfaceHMCF (T L : ℝ) (γ₀ : ℝ → M) (v₀ : ℝ → ℝ) (γ : ℝ → ℝ → M)
    (ν : ∀ t s, TangentSpace I (γ t s)) : Prop :=
  0 < T ∧ 0 < L ∧ (∀ t ∈ Set.Ico 0 T, ∀ s, γ t (s + L) = γ t s) ∧
    (∀ t ∈ Set.Ico 0 T, Set.InjOn (γ t) (Set.Ico 0 L)) ∧
    (∀ t ∈ Set.Ico 0 T, ContMDiff 𝓘(ℝ) I 2 (γ t)) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ s, TauCeti.Manifold.curveVelocity I (γ t) s ≠ 0) ∧
    (∀ t ∈ Set.Ico 0 T, IsUnitNormalField I (γ t) (ν t)) ∧ (∀ s, γ 0 s = γ₀ s) ∧
    (∀ s, MDifferentiableAt 𝓘(ℝ) I (fun r ↦ γ r s) 0 ∧
      TauCeti.Manifold.curveVelocity I (fun r ↦ γ r s) 0 = v₀ s • ν 0 s) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ s, ContMDiffAt 𝓘(ℝ) I 2 (fun r ↦ γ r s) t ∧
      acceleration (leviCivitaConnection I M) (fun r ↦ γ r s) t =
        -outwardGeodesicCurvature I (γ t) (ν t) s • ν t s

/-- Defining formula for `SolvesSurfaceHMCF`. -/
theorem solvesSurfaceHMCF_def (T L : ℝ) (γ₀ : ℝ → M) (v₀ : ℝ → ℝ) (γ : ℝ → ℝ → M)
    (ν : ∀ t s, TangentSpace I (γ t s)) :
    SolvesSurfaceHMCF I T L γ₀ v₀ γ ν ↔
      0 < T ∧ 0 < L ∧ (∀ t ∈ Set.Ico 0 T, ∀ s, γ t (s + L) = γ t s) ∧
        (∀ t ∈ Set.Ico 0 T, Set.InjOn (γ t) (Set.Ico 0 L)) ∧
        (∀ t ∈ Set.Ico 0 T, ContMDiff 𝓘(ℝ) I 2 (γ t)) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ s, TauCeti.Manifold.curveVelocity I (γ t) s ≠ 0) ∧
        (∀ t ∈ Set.Ico 0 T, IsUnitNormalField I (γ t) (ν t)) ∧ (∀ s, γ 0 s = γ₀ s) ∧
        (∀ s, MDifferentiableAt 𝓘(ℝ) I (fun r ↦ γ r s) 0 ∧
          TauCeti.Manifold.curveVelocity I (fun r ↦ γ r s) 0 = v₀ s • ν 0 s) ∧
        ∀ t ∈ Set.Ioo 0 T, ∀ s, ContMDiffAt 𝓘(ℝ) I 2 (fun r ↦ γ r s) t ∧
          acceleration (leviCivitaConnection I M) (fun r ↦ γ r s) t =
            -outwardGeodesicCurvature I (γ t) (ν t) s • ν t s := by rfl

/-- Classical solution predicate on `[0, T) × [a, b]` for multiphase intrinsic surface hyperbolic
mean curvature flow with endpoint junction continuity across distinct connected interfaces. -/
def SolvesMultiphaseSurfaceHMCF {ι : Type*} (T a b : ℝ)
    (Γ₀ : ι → ι → ℝ → M) (V₀ : ι → ι → ℝ → ℝ) (Γ : ι → ι → ℝ → ℝ → M)
    (n : ∀ i j t s, TangentSpace I (Γ i j t s)) : Prop :=
  0 < T ∧ a < b ∧ ∀ i j : ι, i ≠ j →
    (∀ t ∈ Set.Ico 0 T, ContMDiff 𝓘(ℝ) I 2 (Γ i j t)) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ s ∈ Set.Icc a b, TauCeti.Manifold.curveVelocity I (Γ i j t) s ≠ 0) ∧
    (∀ t ∈ Set.Ico 0 T, IsUnitNormalField I (Γ i j t) (n i j t)) ∧
    (∀ s ∈ Set.Icc a b, Γ i j 0 s = Γ₀ i j s) ∧
    (∀ s ∈ Set.Icc a b, MDifferentiableAt 𝓘(ℝ) I (fun r ↦ Γ i j r s) 0 ∧
      TauCeti.Manifold.curveVelocity I (fun r ↦ Γ i j r s) 0 = V₀ i j s • n i j 0 s) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ s ∈ Set.Ioo a b, ContMDiffAt 𝓘(ℝ) I 2 (fun r ↦ Γ i j r s) t ∧
      acceleration (leviCivitaConnection I M) (fun r ↦ Γ i j r s) t =
        -outwardGeodesicCurvature I (Γ i j t) (n i j t) s • n i j t s) ∧
    ∀ k l : ι, k ≠ l → (k, l) ≠ (i, j) → (k, l) ≠ (j, i) →
      ∀ s ∈ ({a, b} : Set ℝ), ∀ s' ∈ ({a, b} : Set ℝ),
        Γ₀ i j s = Γ₀ k l s' → ∀ t ∈ Set.Ico 0 T, Γ i j t s = Γ k l t s'

/-- Defining formula for `SolvesMultiphaseSurfaceHMCF`. -/
theorem solvesMultiphaseSurfaceHMCF_def {ι : Type*} (T a b : ℝ)
    (Γ₀ : ι → ι → ℝ → M) (V₀ : ι → ι → ℝ → ℝ) (Γ : ι → ι → ℝ → ℝ → M)
    (n : ∀ i j t s, TangentSpace I (Γ i j t s)) :
    SolvesMultiphaseSurfaceHMCF I T a b Γ₀ V₀ Γ n ↔
      0 < T ∧ a < b ∧ ∀ i j : ι, i ≠ j →
        (∀ t ∈ Set.Ico 0 T, ContMDiff 𝓘(ℝ) I 2 (Γ i j t)) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ s ∈ Set.Icc a b,
          TauCeti.Manifold.curveVelocity I (Γ i j t) s ≠ 0) ∧
        (∀ t ∈ Set.Ico 0 T, IsUnitNormalField I (Γ i j t) (n i j t)) ∧
        (∀ s ∈ Set.Icc a b, Γ i j 0 s = Γ₀ i j s) ∧
        (∀ s ∈ Set.Icc a b, MDifferentiableAt 𝓘(ℝ) I (fun r ↦ Γ i j r s) 0 ∧
          TauCeti.Manifold.curveVelocity I (fun r ↦ Γ i j r s) 0 = V₀ i j s • n i j 0 s) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ s ∈ Set.Ioo a b, ContMDiffAt 𝓘(ℝ) I 2 (fun r ↦ Γ i j r s) t ∧
          acceleration (leviCivitaConnection I M) (fun r ↦ Γ i j r s) t =
            -outwardGeodesicCurvature I (Γ i j t) (n i j t) s • n i j t s) ∧
        ∀ k l : ι, k ≠ l → (k, l) ≠ (i, j) → (k, l) ≠ (j, i) →
          ∀ s ∈ ({a, b} : Set ℝ), ∀ s' ∈ ({a, b} : Set ℝ),
            Γ₀ i j s = Γ₀ k l s' → ∀ t ∈ Set.Ico 0 T, Γ i j t s = Γ k l t s' := by rfl

end SurfaceCurvatureFlow

/-! ### Multiphase interface networks, junction sets, and initial velocity step -/

section MultiphaseJunctions

/-- Union of all distinct-phase interfaces `Γ i j` (`j ≠ i`) in a multiphase partition. -/
def interfaceUnion {ι S : Type*} (Γ : ι → ι → Set S) : Set S := ⋃ (i : ι) (j ≠ i), Γ i j

/-- Defining formula for `interfaceUnion`. -/
theorem interfaceUnion_def {ι S : Type*} (Γ : ι → ι → Set S) :
    interfaceUnion Γ = ⋃ (i : ι) (j ≠ i), Γ i j := by rfl

/-- `p ∈ interfaceUnion Γ` iff `p ∈ Γ i j` for some distinct phases `i ≠ j`. -/
theorem mem_interfaceUnion_iff {ι S : Type*} {Γ : ι → ι → Set S} {p : S} :
    p ∈ interfaceUnion Γ ↔ ∃ i j : ι, i ≠ j ∧ p ∈ Γ i j := by
  simp only [interfaceUnion_def, mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, j, hji, hp⟩ ↦ ⟨i, j, hji.symm, hp⟩, fun ⟨i, j, hij, hp⟩ ↦ ⟨i, j, hij.symm, hp⟩⟩

/-- Family of distinct-phase interfaces `Γ k l` (`k ≠ l`) whose unordered phase pair `{k, l}`
differs from `{i, j}`. -/
def otherInterfaces {ι S : Type*} (Γ : ι → ι → Set S) (i j : ι) : Set (Set S) :=
  {C : Set S | ∃ k l : ι, k ≠ l ∧ (k, l) ≠ (i, j) ∧ (k, l) ≠ (j, i) ∧ C = Γ k l}

/-- Defining formula for `otherInterfaces`. -/
theorem otherInterfaces_def {ι S : Type*} (Γ : ι → ι → Set S) (i j : ι) :
    otherInterfaces Γ i j =
      {C : Set S | ∃ k l : ι, k ≠ l ∧ (k, l) ≠ (i, j) ∧ (k, l) ≠ (j, i) ∧ C = Γ k l} := by rfl

/-- Family of interfaces `C ∈ otherInterfaces Γ i j` intersecting `Γ i j` nontrivially. -/
def connectedInterfaces {ι S : Type*} (Γ : ι → ι → Set S) (i j : ι) : Set (Set S) :=
  {C ∈ otherInterfaces Γ i j | (Γ i j ∩ C).Nonempty}

/-- Defining formula for `connectedInterfaces`. -/
theorem connectedInterfaces_def {ι S : Type*} (Γ : ι → ι → Set S) (i j : ι) :
    connectedInterfaces Γ i j = {C ∈ otherInterfaces Γ i j | (Γ i j ∩ C).Nonempty} := by rfl

/-- Junction locus `Γ i j ∩ ⋃₀ connectedInterfaces Γ i j` where `Γ i j` meets a distinct
unordered-pair interface. -/
def interfaceJunctions {ι S : Type*} (Γ : ι → ι → Set S) (i j : ι) : Set S :=
  Γ i j ∩ ⋃₀ connectedInterfaces Γ i j

/-- Defining formula for `interfaceJunctions`. -/
theorem interfaceJunctions_def {ι S : Type*} (Γ : ι → ι → Set S) (i j : ι) :
    interfaceJunctions Γ i j = Γ i j ∩ ⋃₀ connectedInterfaces Γ i j := by rfl

/-- `p ∈ interfaceJunctions Γ i j` iff `p ∈ Γ i j` and `p ∈ Γ k l` for some distinct phases
`k ≠ l` with `(k, l) ≠ (i, j)` and `(k, l) ≠ (j, i)`. -/
theorem mem_interfaceJunctions_iff {ι S : Type*} {Γ : ι → ι → Set S} {i j : ι} {p : S} :
    p ∈ interfaceJunctions Γ i j ↔
      p ∈ Γ i j ∧ ∃ k l : ι, k ≠ l ∧ (k, l) ≠ (i, j) ∧ (k, l) ≠ (j, i) ∧ p ∈ Γ k l := by
  simp only [interfaceJunctions_def, connectedInterfaces_def, otherInterfaces_def, mem_inter_iff,
    mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨hp, C, ⟨⟨k, l, hkl, h1, h2, hC⟩, _⟩, hpC⟩ ↦ ⟨hp, k, l, hkl, h1, h2, hC ▸ hpC⟩,
    fun ⟨hp, k, l, hkl, h1, h2, hpkl⟩ ↦
      ⟨hp, Γ k l, ⟨⟨k, l, hkl, h1, h2, rfl⟩, ⟨p, hp, hpkl⟩⟩, hpkl⟩⟩

/-- Shared endpoints `Γ₀ i j s = Γ₀ k l s'` (`s, s' ∈ {a, b}`, `a ≤ b`) between distinct unordered
phase pairs belong to `interfaceJunctions (fun p q ↦ Γ₀ p q '' Set.Icc a b) i j`. -/
theorem endpoint_mem_interfaceJunctions_of_eq {ι S : Type*} {a b : ℝ} (hab : a ≤ b)
    (Γ₀ : ι → ι → ℝ → S) {i j k l : ι} (hkl : k ≠ l) (h1 : (k, l) ≠ (i, j))
    (h2 : (k, l) ≠ (j, i)) {s s' : ℝ} (hs : s ∈ ({a, b} : Set ℝ))
    (hs' : s' ∈ ({a, b} : Set ℝ)) (heq : Γ₀ i j s = Γ₀ k l s') :
    Γ₀ i j s ∈ interfaceJunctions (fun p q ↦ Γ₀ p q '' Set.Icc a b) i j := by
  have hmem : ∀ r ∈ ({a, b} : Set ℝ), r ∈ Set.Icc a b := by
    rintro r (rfl | rfl); exacts [⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩]
  rw [mem_interfaceJunctions_iff]
  exact ⟨⟨s, hmem s hs, rfl⟩, k, l, hkl, h1, h2, ⟨s', hmem s' hs', heq.symm⟩⟩

/-- In any two-phase partition (`ι = Fin 2`) and `i ≠ j`, `otherInterfaces Γ i j = ∅`,
`connectedInterfaces Γ i j = ∅`, and `interfaceJunctions Γ i j = ∅` (including symmetric `Γ`). -/
theorem twoPhase_interfaceJunctions_eq_empty {S : Type*} (Γ : Fin 2 → Fin 2 → Set S)
    {i j : Fin 2} (hij : i ≠ j) :
    otherInterfaces Γ i j = ∅ ∧ connectedInterfaces Γ i j = ∅ ∧ interfaceJunctions Γ i j = ∅ := by
  have hother : otherInterfaces Γ i j = ∅ := by
    ext C
    simp only [otherInterfaces_def, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro k l hkl h1 h2 _
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  have hconn : connectedInterfaces Γ i j = ∅ := by simp [connectedInterfaces_def, hother]
  exact ⟨hother, hconn, by simp [interfaceJunctions_def, hconn]⟩

/-- Specialization of `twoPhase_interfaceJunctions_eq_empty` to phases `(0, 1)` in `Fin 2`. -/
theorem interfaceJunctions_fin_two_zero_one {S : Type*} (Γ : Fin 2 → Fin 2 → Set S) :
    otherInterfaces Γ 0 1 = ∅ ∧ connectedInterfaces Γ 0 1 = ∅ ∧ interfaceJunctions Γ 0 1 = ∅ :=
  twoPhase_interfaceJunctions_eq_empty Γ (by decide)

/-- First-step ambient forward-Euler normal displacement `x + (h * V₀) • n₀` at `t = h`. -/
def ambientNormalEulerStep {F : Type*} [AddCommGroup F] [Module ℝ F]
    (h V₀ : ℝ) (x n₀ : F) : F := x + (h * V₀) • n₀

/-- Defining formula for `ambientNormalEulerStep`. -/
theorem ambientNormalEulerStep_def {F : Type*} [AddCommGroup F] [Module ℝ F]
    (h V₀ : ℝ) (x n₀ : F) : ambientNormalEulerStep h V₀ x n₀ = x + (h * V₀) • n₀ := by rfl

/-- For `h ≠ 0`, two interfaces sharing a junction `x` at `t = 0` remain coincident at `x` after
`ambientNormalEulerStep` iff their initial normal velocities `V₁ • n₁` and `V₂ • n₂` agree. -/
theorem ambientNormalEulerStep_eq_iff_of_ne_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    {h : ℝ} (hh : h ≠ 0) (V₁ V₂ : ℝ) (x n₁ n₂ : F) :
    ambientNormalEulerStep h V₁ x n₁ = ambientNormalEulerStep h V₂ x n₂ ↔
      V₁ • n₁ = V₂ • n₂ := by
  simp only [ambientNormalEulerStep_def, add_right_inj, mul_smul]
  refine ⟨fun heq ↦ ?_, fun heq ↦ congrArg (h • ·) heq⟩
  have h1 := congrArg (h⁻¹ • ·) heq; rwa [inv_smul_smul₀ hh, inv_smul_smul₀ hh] at h1

end MultiphaseJunctions

/-! ### Round-sphere acceleration and three-phase geodesic meridian networks on `(S², 𝓡 2)` -/

section ThreePhaseMeridianNetwork

private lemma inner_toLp_eq_dotProduct (u v : Fin 3 → ℝ) :
    ⟪(WithLp.toLp 2 u : ℝ³), WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]; exact dotProduct_comm v u

private lemma norm_toLp_eq_sqrt_dotProduct (u : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 u : ℝ³)‖ = Real.sqrt (u ⬝ᵥ u) := by
  rw [norm_eq_sqrt_real_inner, inner_toLp_eq_dotProduct]

private lemma hasDerivAt_toLp {u : ℝ → Fin 3 → ℝ} {u' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun r ↦ (WithLp.toLp 2 (u r) : ℝ³)) (WithLp.toLp 2 u') t :=
  (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm :
    (Fin 3 → ℝ) →L[ℝ] ℝ³).hasFDerivAt.comp_hasDerivAt t hu)

private lemma mem_sphere_toLp_colatUnitRadial (θ φ : ℝ) :
    (WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) : ℝ³) ∈ 𝕊² := by
  rw [mem_sphere_zero_iff_norm, norm_toLp_eq_sqrt_dotProduct,
    Geometry.Sphere.colatUnitRadial_dot_self, Real.sqrt_one]

/-- Tangential-projection criterion for Levi-Civita covariant acceleration of a `C²` curve on
`(S², 𝓡 2)`: if the ambient velocity derivative splits as `dι(v) + c • γ(t)`, then
`acceleration (leviCivitaConnection (𝓡 2) S²) γ t = v`. -/
theorem acceleration_sphere_eq_of_hasDerivAt {γ : ℝ → 𝕊²} {t c : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡 2) 2 γ t) {v : TangentSpace (𝓡 2) (γ t)}
    (ha : HasDerivAt (fun r ↦ mvfderiv (𝓡 2) ((↑) : 𝕊² → ℝ³) (γ r)
        (TauCeti.Manifold.curveVelocity (𝓡 2) γ r))
      (mvfderiv (𝓡 2) ((↑) : 𝕊² → ℝ³) (γ t) v + c • (γ t : ℝ³)) t) :
    acceleration (leviCivitaConnection (𝓡 2) 𝕊²) γ t = v := by
  obtain ⟨u, hu, hγu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hγ
  have hcoord := TauCeti.Manifold.differentiableAt_sectionCoord_curveVelocity (I := 𝓡 2)
    (E := EuclideanSpace ℝ (Fin 2)) (γ := γ) (hγu.mono interior_subset) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hu)
  rw [acceleration_def]; apply ext_inner_right ℝ; intro w
  rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_alongCurve_eq_inner
    contMDiff_coe_sphere.contMDiffAt TauCeti.inner_tangentSpace_sphere
    (hγ.mdifferentiableAt two_ne_zero) hcoord ha, inner_add_left, real_inner_smul_left,
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero,
    ← TauCeti.inner_tangentSpace_sphere]

/-- North Pole `(0, 0, 1)` on the unit sphere `S² ⊆ ℝ³`. -/
def northPole : 𝕊² := ⟨WithLp.toLp 2 ![0, 0, 1], by simp [norm_toLp_eq_sqrt_dotProduct]⟩

/-- Ambient coordinate formula for `northPole`. -/
theorem northPole_def : (northPole : ℝ³) = WithLp.toLp 2 ![0, 0, 1] := by rfl

/-- South Pole `(0, 0, -1)` on the unit sphere `S² ⊆ ℝ³`. -/
def southPole : 𝕊² := ⟨WithLp.toLp 2 ![0, 0, -1], by simp [norm_toLp_eq_sqrt_dotProduct]⟩

/-- Ambient coordinate formula for `southPole`. -/
theorem southPole_def : (southPole : ℝ³) = WithLp.toLp 2 ![0, 0, -1] := by rfl

/-- The North and South Poles of `S²` are distinct points. -/
theorem northPole_ne_southPole : northPole ≠ southPole := by
  intro h; have h2 := congrArg (fun p : 𝕊² ↦ (p : ℝ³) 2) h
  norm_num [northPole_def, southPole_def] at h2

/-- Unit-speed great-circle meridian curve `θ ↦ e_r(θ, φ₀)` on `S²` at fixed azimuth `φ₀`. -/
def meridianCurve (φ₀ θ : ℝ) : 𝕊² :=
  ⟨WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ₀), mem_sphere_toLp_colatUnitRadial θ φ₀⟩

/-- Ambient coordinate formula for `meridianCurve`. -/
theorem meridianCurve_def (φ₀ θ : ℝ) :
    (meridianCurve φ₀ θ : ℝ³) = WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ₀) := by rfl

/-- Coercion of `meridianCurve φ₀ θ` to ambient Euclidean `ℝ³`. -/
@[simp] theorem coe_meridianCurve (φ₀ θ : ℝ) :
    (meridianCurve φ₀ θ : ℝ³) = WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ₀) := by rfl

/-- Every meridian curve starts at `northPole` at `θ = 0`. -/
@[simp] theorem meridianCurve_zero (φ₀ : ℝ) : meridianCurve φ₀ 0 = northPole := by
  ext i; fin_cases i <;> simp [northPole_def, Geometry.Sphere.colatUnitRadial_def]

/-- Every meridian curve reaches `southPole` at `θ = π`. -/
@[simp] theorem meridianCurve_pi (φ₀ : ℝ) : meridianCurve φ₀ Real.pi = southPole := by
  ext i; fin_cases i <;> simp [southPole_def, Geometry.Sphere.colatUnitRadial_def]

/-- Every meridian curve `meridianCurve φ₀` is `C^k` smooth on `(S², 𝓡 2)` for all `k : ℕ∞ω`. -/
theorem contMDiff_meridianCurve {k : ℕ∞ω} (φ₀ : ℝ) :
    ContMDiff 𝓘(ℝ) (𝓡 2) k (meridianCurve φ₀) := by
  have heq : (fun θ ↦ (WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ₀) : ℝ³)) =
      fun θ ↦ Real.sin θ • (WithLp.toLp 2 ![Real.cos φ₀, Real.sin φ₀, 0] : ℝ³) +
        Real.cos θ • (WithLp.toLp 2 ![0, 0, 1] : ℝ³) := by
    ext θ i; fin_cases i <;> simp [Geometry.Sphere.colatUnitRadial_def]
  have hamb : ContDiff ℝ k
      (fun θ ↦ (WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ₀) : ℝ³)) := by
    rw [heq]
    exact (Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
  exact hamb.contMDiff.codRestrict_sphere (fun θ ↦ mem_sphere_toLp_colatUnitRadial θ φ₀)

/-- Ambient pushforward of the velocity of `meridianCurve φ₀` at `θ` is `e_θ(θ, φ₀)`. -/
theorem mvfderiv_curveVelocity_meridianCurve (φ₀ θ : ℝ) :
    mvfderiv (𝓡 2) ((↑) : 𝕊² → ℝ³) (meridianCurve φ₀ θ)
        (TauCeti.Manifold.curveVelocity (𝓡 2) (meridianCurve φ₀) θ) =
      WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta θ φ₀) := by
  have hγ := (contMDiff_meridianCurve (k := 1) φ₀).mdifferentiable one_ne_zero θ
  have hd : HasDerivAt (fun θ' ↦ (meridianCurve φ₀ θ' : ℝ³))
      (WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta θ φ₀)) θ :=
    hasDerivAt_toLp (Geometry.Sphere.hasDerivAt_colatUnitRadial_theta θ φ₀)
  exact (TauCeti.Manifold.hasDerivAt_comp_curve
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)).unique hd

/-- Every meridian curve `meridianCurve φ₀` is everywhere regular (`curveVelocity ≠ 0`). -/
theorem curveVelocity_meridianCurve_ne_zero (φ₀ θ : ℝ) :
    TauCeti.Manifold.curveVelocity (𝓡 2) (meridianCurve φ₀) θ ≠ 0 := by
  rw [← norm_ne_zero_iff, TauCeti.norm_tangentSpace_sphere, mvfderiv_curveVelocity_meridianCurve,
    norm_toLp_eq_sqrt_dotProduct, Geometry.Sphere.colatUnitTheta_dot_self, Real.sqrt_one]
  exact one_ne_zero

/-- Azimuthal unit normal field `e_φ(φ₀)` along `meridianCurve φ₀` on `(S², 𝓡 2)`. -/
def meridianUnitNormal (φ₀ θ : ℝ) : TangentSpace (𝓡 2) (meridianCurve φ₀ θ) :=
  (TauCeti.sphereTangentEquiv (meridianCurve φ₀ θ)).symm
    ⟨WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi φ₀),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by rw [coe_meridianCurve, inner_toLp_eq_dotProduct,
          Geometry.Sphere.colatUnitRadial_dot_colatUnitPhi])⟩

/-- Defining formula for `meridianUnitNormal`. -/
theorem meridianUnitNormal_def (φ₀ θ : ℝ) :
    meridianUnitNormal φ₀ θ =
      (TauCeti.sphereTangentEquiv (meridianCurve φ₀ θ)).symm
        ⟨WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi φ₀),
          Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
            (by rw [coe_meridianCurve, PiLp.inner_apply]
                simpa [dotProduct] using
                  Geometry.Sphere.colatUnitPhi_dot_colatUnitRadial θ φ₀)⟩ := by rfl

/-- Ambient pushforward of `meridianUnitNormal φ₀ θ` under the sphere inclusion is `e_φ(φ₀)`. -/
theorem mvfderiv_meridianUnitNormal (φ₀ θ : ℝ) :
    mvfderiv (𝓡 2) ((↑) : 𝕊² → ℝ³) (meridianCurve φ₀ θ) (meridianUnitNormal φ₀ θ) =
      WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi φ₀) := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
    meridianUnitNormal_def, LinearIsometryEquiv.apply_symm_apply]

/-- `meridianUnitNormal φ₀` is a unit normal field along `meridianCurve φ₀`. -/
theorem isUnitNormalField_meridianUnitNormal (φ₀ : ℝ) :
    IsUnitNormalField (𝓡 2) (meridianCurve φ₀) (meridianUnitNormal φ₀) := fun θ ↦
  ⟨by rw [TauCeti.norm_tangentSpace_sphere, mvfderiv_meridianUnitNormal,
      norm_toLp_eq_sqrt_dotProduct, Geometry.Sphere.colatUnitPhi_dot_self, Real.sqrt_one],
    by rw [TauCeti.inner_tangentSpace_sphere, mvfderiv_meridianUnitNormal,
      mvfderiv_curveVelocity_meridianCurve, inner_toLp_eq_dotProduct,
      Geometry.Sphere.colatUnitPhi_dot_colatUnitTheta]⟩

/-- Every meridian curve `meridianCurve φ₀` is a geodesic on `(S², 𝓡 2)` (`acceleration = 0`). -/
theorem acceleration_meridianCurve (φ₀ θ : ℝ) :
    acceleration (leviCivitaConnection (𝓡 2) 𝕊²) (meridianCurve φ₀) θ = 0 := by
  refine acceleration_sphere_eq_of_hasDerivAt (c := -1)
    (contMDiff_meridianCurve (k := 2) φ₀).contMDiffAt ?_
  have hvel : (fun r ↦ mvfderiv (𝓡 2) ((↑) : 𝕊² → ℝ³) (meridianCurve φ₀ r)
        (TauCeti.Manifold.curveVelocity (𝓡 2) (meridianCurve φ₀) r)) =
      fun r ↦ (WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta r φ₀) : ℝ³) :=
    funext fun r ↦ mvfderiv_curveVelocity_meridianCurve φ₀ r
  rw [hvel, map_zero, zero_add, neg_one_smul, coe_meridianCurve, ← WithLp.toLp_neg]
  exact hasDerivAt_toLp (Geometry.Sphere.hasDerivAt_colatUnitTheta_theta θ φ₀)

/-- Every meridian curve has zero outward geodesic curvature on `(S², 𝓡 2)`. -/
@[simp] theorem outwardGeodesicCurvature_meridianCurve (φ₀ θ : ℝ) :
    outwardGeodesicCurvature (𝓡 2) (meridianCurve φ₀) (meridianUnitNormal φ₀) θ = 0 := by
  rw [outwardGeodesicCurvature_def, TauCeti.Manifold.geodesicCurvature_def,
    acceleration_meridianCurve, inner_zero_left, zero_div, neg_zero]

/-- Closed semicircle meridian arc `meridianCurve φ₀ '' [0, π]` joining `northPole` and
`southPole` on `S²`. -/
def meridianArc (φ₀ : ℝ) : Set 𝕊² := meridianCurve φ₀ '' Set.Icc 0 Real.pi

/-- Defining formula for `meridianArc`. -/
theorem meridianArc_def (φ₀ : ℝ) :
    meridianArc φ₀ = meridianCurve φ₀ '' Set.Icc 0 Real.pi := by rfl

/-- Two meridian arcs with `sin φ₁ ≠ sin φ₂` intersect strictly at `{northPole, southPole}`. -/
theorem meridianArc_inter_eq_poles_of_sin_ne {φ₁ φ₂ : ℝ} (hsin : Real.sin φ₁ ≠ Real.sin φ₂) :
    meridianArc φ₁ ∩ meridianArc φ₂ = {northPole, southPole} := by
  ext p
  simp only [meridianArc_def, mem_inter_iff, mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨θ₁, hθ₁, rfl⟩, ⟨θ₂, hθ₂, heq⟩⟩
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      simpa [Geometry.Sphere.colatUnitRadial_def] using
        (congrArg (fun q : 𝕊² ↦ (q : ℝ³) 2) heq).symm
    have hθ_eq : θ₁ = θ₂ := Real.injOn_cos hθ₁ hθ₂ hcos
    subst hθ_eq
    rcases eq_or_lt_of_le hθ₁.1 with rfl | hθ_pos
    · exact Or.inl (meridianCurve_zero φ₁)
    · rcases eq_or_lt_of_le hθ₁.2 with rfl | hθ_lt
      · exact Or.inr (meridianCurve_pi φ₁)
      · exfalso
        have hsin_pos : Real.sin θ₁ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
        have h1 := congrArg (fun q : 𝕊² ↦ (q : ℝ³) 1) heq
        simp only [coe_meridianCurve, WithLp.ofLp_toLp, Geometry.Sphere.colatUnitRadial_def,
          Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        exact hsin (mul_left_cancel₀ hsin_pos h1.symm)
  · rintro (rfl | rfl)
    · exact ⟨⟨0, ⟨le_rfl, Real.pi_pos.le⟩, meridianCurve_zero φ₁⟩,
        ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, meridianCurve_zero φ₂⟩⟩
    · exact ⟨⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, meridianCurve_pi φ₁⟩,
        ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, meridianCurve_pi φ₂⟩⟩

/-- Symmetric assignment of the three `120°`-separated meridian azimuths `0`, `2π / 3`, `4π / 3`
to unordered phase pairs `{i, j}` in `Fin 3`. -/
def threePhaseMeridianAngle (i j : Fin 3) : ℝ :=
  ![0, 2 * Real.pi / 3, 4 * Real.pi / 3] (i + j + 2)

/-- Defining formula for `threePhaseMeridianAngle`. -/
theorem threePhaseMeridianAngle_def (i j : Fin 3) :
    threePhaseMeridianAngle i j = ![0, 2 * Real.pi / 3, 4 * Real.pi / 3] (i + j + 2) := by rfl

/-- Symmetry of `threePhaseMeridianAngle` with respect to phase indices. -/
theorem threePhaseMeridianAngle_comm (i j : Fin 3) :
    threePhaseMeridianAngle i j = threePhaseMeridianAngle j i := by
  rw [threePhaseMeridianAngle_def, threePhaseMeridianAngle_def, add_comm i j]

private lemma sin_threePhaseMeridianAngle_ne {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
    (h1 : (k, l) ≠ (i, j)) (h2 : (k, l) ≠ (j, i)) :
    Real.sin (threePhaseMeridianAngle i j) ≠ Real.sin (threePhaseMeridianAngle k l) := by
  have hs0 : Real.sin 0 = 0 := Real.sin_zero
  have hs1 : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs2 : Real.sin (4 * Real.pi / 3) < 0 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hdistinct : ∀ a b : Fin 3, a ≠ b →
      Real.sin (![0, 2 * Real.pi / 3, 4 * Real.pi / 3] a) ≠
        Real.sin (![0, 2 * Real.pi / 3, 4 * Real.pi / 3] b) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all <;> linarith
  apply hdistinct
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

/-- Symmetric three-phase spherical meridian lune interface family on `S²` (`∅` on the diagonal
and `meridianArc (threePhaseMeridianAngle i j)` for `i ≠ j`). -/
def threePhaseMeridianInterfaces (i j : Fin 3) : Set 𝕊² :=
  if i = j then ∅ else meridianArc (threePhaseMeridianAngle i j)

/-- Defining formula for `threePhaseMeridianInterfaces`. -/
theorem threePhaseMeridianInterfaces_def (i j : Fin 3) :
    threePhaseMeridianInterfaces i j =
      if i = j then ∅ else meridianArc (threePhaseMeridianAngle i j) := by rfl

/-- Symmetry of `threePhaseMeridianInterfaces` (`Γ i j = Γ j i`). -/
theorem threePhaseMeridianInterfaces_comm (i j : Fin 3) :
    threePhaseMeridianInterfaces i j = threePhaseMeridianInterfaces j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [threePhaseMeridianInterfaces_def, hij, hji, threePhaseMeridianAngle_comm]

/-- For every distinct phase pair `i ≠ j` in `Fin 3`, the junction set of the symmetric
three-phase spherical meridian lune network equals `{northPole, southPole}`. -/
theorem interfaceJunctions_threePhaseMeridianInterfaces {i j : Fin 3} (hij : i ≠ j) :
    interfaceJunctions threePhaseMeridianInterfaces i j = {northPole, southPole} := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  ext p; rw [mem_interfaceJunctions_iff]
  constructor
  · rintro ⟨hpij, a, b, hab, h1, h2, hpab⟩
    simp only [threePhaseMeridianInterfaces_def, hij, hab, ↓reduceIte] at hpij hpab
    exact meridianArc_inter_eq_poles_of_sin_ne
      (sin_threePhaseMeridianAngle_ne hij hab h1 h2) ▸ ⟨hpij, hpab⟩
  · intro hp
    have h1 : (i, k) ≠ (i, j) := fun h ↦ hk2 (Prod.mk.inj h).2
    have h2 : (i, k) ≠ (j, i) := fun h ↦ hij (Prod.mk.inj h).1
    have hinter := meridianArc_inter_eq_poles_of_sin_ne
      (sin_threePhaseMeridianAngle_ne hij hk1.symm h1 h2)
    have hmem : p ∈ meridianArc (threePhaseMeridianAngle i j) ∩
        meridianArc (threePhaseMeridianAngle i k) := hinter.symm ▸ hp
    refine ⟨?_, i, k, hk1.symm, h1, h2, ?_⟩
    · simp only [threePhaseMeridianInterfaces_def, hij, ↓reduceIte]; exact hmem.1
    · simp only [threePhaseMeridianInterfaces_def, hk1.symm, ↓reduceIte]; exact hmem.2

/-- Explicit triple-junction evaluation `interfaceJunctions threePhaseMeridianInterfaces 0 1 =
{northPole, southPole}` for the symmetric three-phase meridian lune network on `S²`. -/
theorem interfaceJunctions_threePhaseMeridianInterfaces_zero_one :
    interfaceJunctions threePhaseMeridianInterfaces 0 1 = {northPole, southPole} :=
  interfaceJunctions_threePhaseMeridianInterfaces (by decide)

/-- Stationary three-phase geodesic meridian network on `(S², 𝓡 2)`: satisfies
`SolvesMultiphaseSurfaceHMCF` on `[0, T) × [0, π]` with zero initial velocity and realizes the
nonempty two-point triple-junction locus `{northPole, southPole}` on every interface `i ≠ j`. -/
theorem solvesMultiphaseSurfaceHMCF_threePhaseMeridian {T : ℝ} (hT : 0 < T) :
    let Γ₀ : Fin 3 → Fin 3 → ℝ → 𝕊² := fun i j ↦ meridianCurve (threePhaseMeridianAngle i j)
    SolvesMultiphaseSurfaceHMCF (𝓡 2) T 0 Real.pi Γ₀ 0
      (fun i j _ ↦ Γ₀ i j)
      (fun i j _ ↦ meridianUnitNormal (threePhaseMeridianAngle i j)) ∧
      ∀ i j : Fin 3, i ≠ j →
        interfaceJunctions (fun p q ↦ Γ₀ p q '' Set.Icc 0 Real.pi) i j =
          {northPole, southPole} := by
  intro Γ₀
  refine ⟨⟨hT, Real.pi_pos, fun i j _ ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · refine ⟨fun _ _ ↦ contMDiff_meridianCurve _,
      fun _ _ s _ ↦ curveVelocity_meridianCurve_ne_zero _ s,
      fun _ _ ↦ isUnitNormalField_meridianUnitNormal _, fun _ _ ↦ rfl,
      fun _ _ ↦ ⟨mdifferentiableAt_const, by simp⟩,
      fun _ _ _ _ ↦ ⟨contMDiffAt_const, by simp [Γ₀]⟩, fun _ _ _ _ _ _ _ _ _ h0 _ _ ↦ h0⟩
  · ext p
    rw [mem_interfaceJunctions_iff, ← interfaceJunctions_threePhaseMeridianInterfaces hij,
      mem_interfaceJunctions_iff]
    simp only [threePhaseMeridianInterfaces_def, hij, ↓reduceIte, meridianArc_def, Γ₀]
    exact ⟨fun ⟨hp, k, l, hkl, h1, h2, hpkl⟩ ↦
        ⟨hp, k, l, hkl, h1, h2, by simpa only [hkl, ↓reduceIte] using hpkl⟩,
      fun ⟨hp, k, l, hkl, h1, h2, hpkl⟩ ↦
        ⟨hp, k, l, hkl, h1, h2, by simpa only [hkl, ↓reduceIte] using hpkl⟩⟩

end ThreePhaseMeridianNetwork

end Papers.arxiv_2409_03139

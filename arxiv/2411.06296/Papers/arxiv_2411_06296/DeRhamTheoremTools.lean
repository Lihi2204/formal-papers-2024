module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Petrov, "The Essence of de Rham
   Cohomology", arXiv:2411.06296, https://arxiv.org/abs/2411.06296. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.DeRham.Comparison
public import PaperLib.Geometry.Manifold.DeRham.SmoothSingularComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains

import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.Limit
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# De Rham's Theorem: Tools and Gluing Lemmas

This module formalizes Subsections 5.1–5.2 and the proof building blocks of Section 5.4
(`sections/3-de_rham_theorem.tex`) of Alice Petrov, *The Essence of de Rham Cohomology*
(`arXiv:2411.06296`), using canonical manifold, de Rham cohomology, and smooth singular cohomology
carriers from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Main declarations

* **Lemma 5.1**: `lemma_5_1_smooth_singular_chain_quasiIso`,
  `lemma_5_1_smooth_singular_cochain_quasiIso`, `lemma_5_1_smooth_singular_homology_iso`,
  `lemma_5_1_smooth_singular_cohomology_iso`.
* **Lemma 5.2 & de Rham map**: `stokes_for_simplex`, `lemma_5_2_d_comp_integrationCochain`,
  `lemma_5_2_stokes_for_chains`, `stokes_closed_kills_boundaries`, `stokes_exact_kills_cycles`,
  `stokes_mextDeriv_kills_cycles`, `integrationCochain_closed_eq_of_sub_eq_boundary`,
  `deRhamHomomorphism`, `deRhamHomomorphism_kronecker_smoothCycle`.
* **Lemma 5.3**: `integral_pullback_simplex`, `lemma_5_3_a_naturality`,
  `deRhamHomomorphism_comp_map`, `lemma_5_3_b_mayer_vietoris`.
* **Section 5.4 building blocks**: `IsDeRhamManifold`, `IsDeRhamOpen`, `IsDeRhamCover`,
  `IsDeRhamBasis`, `isDeRhamManifold_of_isEmpty`, `isDeRhamOpen_bot`,
  `isDeRhamManifold_of_diffeomorph`, `isDeRhamOpen_of_diffeomorph`, `isDeRhamOpen_top_iff`,
  `lemma_5_5_disjoint_union_de_rham`, `isDeRhamOpen_iSup_disjoint`, `isDeRhamOpen_of_convex`,
  `lemma_5_6_convex_open_de_rham`, `isDeRhamManifold_of_union`, `isDeRhamOpen_sup`.

## Source correspondence

- `sections/3-de_rham_theorem.tex`: Subsection 5.1 (lines 12–41),
  Subsection 5.2 (lines 42–148), and Subsection 5.4 (lines 158–263).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06296

open CategoryTheory Limits Set Function Topology TopologicalSpace Simplicial Opposite
open TauCeti Manifold.DeRham
open scoped Manifold ContDiff

universe w v u

/-! ### Subsection 5.1: Smooth Singular Homology (Lemma 5.1) -/

section SmoothSingular

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- **Lemma 5.1 (Chain Inclusion Quasi-Isomorphism)**: inclusion of smooth singular chains into
continuous singular chains is a quasi-isomorphism. -/
theorem lemma_5_1_smooth_singular_chain_quasiIso
    [HasExactColimitsOfShape (Discrete (ULift.{w} ℕ)) C] (R : C) (M : Type w) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) :=
  quasiIso_smoothSingularChainInclusion I R M

/-- **Lemma 5.1 (Cochain Restriction Quasi-Isomorphism)**: restriction of continuous singular
cochains to smooth singular cochains is a quasi-isomorphism. -/
theorem lemma_5_1_smooth_singular_cochain_quasiIso (R : C) (k : Type*) [Ring k] [Linear k C]
    (A : C) (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I M).ι) :=
  quasiIso_smoothSingularCochainRestriction I R k A M

/-- **Lemma 5.1 (Singular and Smooth Singular Homology)**: `ι : C_n^∞(M) ↪ C_n(M)` induces an
isomorphism `H_n^∞(M; R) ≅ H_n(M; R)` in every degree `n`. -/
def lemma_5_1_smooth_singular_homology_iso [HasExactColimitsOfShape (Discrete (ULift.{w} ℕ)) C]
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (R : C) (n : ℕ) :
    (((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).homology n) ≅
      ((AlgebraicTopology.singularHomologyFunctor.{w} C n).obj R).obj (TopCat.of M) :=
  smoothSingularHomologyIso I M R n

@[simp] theorem lemma_5_1_smooth_singular_homology_iso_hom
    [HasExactColimitsOfShape (Discrete (ULift.{w} ℕ)) C] (M : Type w) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (R : C) (n : ℕ) :
    (lemma_5_1_smooth_singular_homology_iso I M R n).hom = HomologicalComplex.homologyMap
      (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) n :=
  smoothSingularHomologyIso_hom I M R n

/-- **Lemma 5.1 (Singular and Smooth Singular Cohomology)**: restriction induces an isomorphism
`H^n(M; A) ≅ H_∞^n(M; A)` in every degree `n`. -/
def lemma_5_1_smooth_singular_cohomology_iso (M : Type w) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (R : C) (k : Type*) [Ring k]
    [Linear k C] (A : C) (n : ℕ) :
    (TopCat.of M).singularCohomology R k A n ≅
      (((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).linearYonedaObj k A).homology
        n :=
  smoothSingularCohomologyIso I M R k A n

@[simp] theorem lemma_5_1_smooth_singular_cohomology_iso_hom (M : Type w) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (R : C) (k : Type*)
    [Ring k] [Linear k C] (A : C) (n : ℕ) :
    (lemma_5_1_smooth_singular_cohomology_iso I M R k A n).hom = HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I M).ι) n :=
  smoothSingularCohomologyIso_hom I M R k A n

end SmoothSingular

/-! ### Subsection 5.2: Stokes' Theorem, the De Rham Homomorphism, and Naturality -/

section StokesAndDeRhamMap

section Stokes

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Stokes' Theorem for a Smooth Simplex**: `∫_σ dφ = ∫_{∂σ} φ`. -/
theorem stokes_for_simplex {p : ℕ} (σ : SmoothSimplex I M (p + 1))
    {φ : RoughForm I M F p} (hφ : IsSmoothForm I 1 φ) :
    σ.integral (mextDeriv φ) = ∑ i : Fin (p + 2), (-1 : ℝ) ^ (i : ℕ) •
      SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).δ i σ) φ :=
  σ.integral_mextDeriv hφ

/-- **Lemma 5.2 (Stokes' Theorem for Chains, Cochain Identity)**: `∂^* (∫_- φ) = ∫_- dφ`. -/
theorem lemma_5_2_d_comp_integrationCochain {p : ℕ} {φ : RoughForm I M F p}
    (hφ : IsSmoothForm I 1 φ) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d (p + 1) p ≫
      integrationCochain φ = integrationCochain (mextDeriv φ) :=
  d_comp_integrationCochain hφ

/-- **Lemma 5.2 (Stokes' Theorem for Chains)**: for a smooth `(p + 1)`-chain `c` and smooth
`p`-form `φ`, `∫_{∂c} φ = ∫_c dφ`. -/
theorem lemma_5_2_stokes_for_chains {p : ℕ}
    (c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (p + 1))
    (φ : SmoothForm I M ℝ p) :
    (integrationCochain φ.1).hom ((((smoothSingularSubcomplex I M : SSet).chainComplex
        (ModuleCat.of ℝ ℝ)).d (p + 1) p).hom c) = (integrationCochain (mextDeriv φ.1)).hom c :=
  congrArg (fun f ↦ f.hom c) (d_comp_integrationCochain (φ.isSmoothForm.of_le (by simp)))

/-- If `φ` is a closed `(p + 1)`-form and `c = ∂b`, then `∫_c φ = 0`. -/
theorem stokes_closed_kills_boundaries {p : ℕ} (φ : closedForms I M (p + 1))
    {b : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (p + 2)}
    {c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (p + 1)}
    (hc : (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d
      (p + 2) (p + 1)).hom b = c) : (integrationCochain φ.1.1).hom c = 0 := by
  subst hc; exact congrArg (fun f ↦ f.hom b) <| d_comp_integrationCochain_eq_zero (I := I) (M := M)
    (p := p + 1) (φ.1.isSmoothForm.of_le (by simp)) ((mem_closedForms I φ.1).mp φ.2)

/-- Homologous smooth `(p + 1)`-chains have equal integrals against any closed `(p + 1)`-form. -/
theorem integrationCochain_closed_eq_of_sub_eq_boundary {p : ℕ} (φ : closedForms I M (p + 1))
    {c₁ c₂ : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (p + 1)}
    {b : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (p + 2)}
    (hdiff : (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d
      (p + 2) (p + 1)).hom b = c₁ - c₂) :
    (integrationCochain φ.1.1).hom c₁ = (integrationCochain φ.1.1).hom c₂ := by
  rw [← sub_eq_zero, ← map_sub]; exact stokes_closed_kills_boundaries φ hdiff

/-- An exact form `φ ∈ B^k(M)` integrates to `0` on every smooth `k`-cycle `c`. -/
theorem stokes_exact_kills_cycles {k : ℕ} {φ : SmoothForm I M ℝ k} (hφ : φ ∈ exactForms I M k)
    {c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X k}
    (hc : (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d
      k (k - 1)).hom c = 0) : (integrationCochain φ.1).hom c = 0 := by
  cases k with
  | zero => rw [exactForms_zero, Submodule.mem_bot] at hφ; subst hφ; simp [integrationCochain_zero]
  | succ p =>
    rw [exactForms_succ, LinearMap.mem_range] at hφ; obtain ⟨η, rfl⟩ := hφ; rw [mextDerivₗ_apply]
    exact integrationCochain_mextDeriv_apply_eq_zero (η.isSmoothForm.of_le (by simp)) hc

/-- Every exterior derivative `dη` integrates to `0` over any smooth `(p + 1)`-cycle `c`. -/
theorem stokes_mextDeriv_kills_cycles {p : ℕ} (η : SmoothForm I M ℝ p)
    {c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (p + 1)}
    (hc : (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d
      (p + 1) p).hom c = 0) : (integrationCochain (mextDeriv η.1)).hom c = 0 :=
  integrationCochain_mextDeriv_apply_eq_zero (η.isSmoothForm.of_le (by simp)) hc

end Stokes

section UCT

/-- **Universal Coefficient Theorem over `ℝ`**: the Kronecker evaluation map
`H^k(M; ℝ) ≃ₗ[ℝ] Hom_ℝ(H_k(M; ℝ), ℝ)` is an `ℝ`-linear isomorphism (`3-de_rham_theorem.tex:69`). -/
def singularCohomologyRealEquivDualHomology (M : Type) [TopologicalSpace M] (k : ℕ) :
    (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k ≃ₗ[ℝ]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of M) ⟶ ModuleCat.of ℝ ℝ) :=
  (TopCat.of M).singularKroneckerEquivOfProjectiveHomology
    (R := ModuleCat.of ℝ ℝ) (M := ModuleCat.of ℝ ℝ) k

/-- Unapplied definitional equation for `singularCohomologyRealEquivDualHomology`. -/
theorem singularCohomologyRealEquivDualHomology_def (M : Type) [TopologicalSpace M] (k : ℕ) :
    singularCohomologyRealEquivDualHomology M k =
      (TopCat.of M).singularKroneckerEquivOfProjectiveHomology
        (R := ModuleCat.of ℝ ℝ) (M := ModuleCat.of ℝ ℝ) k := by
  dsimp only [singularCohomologyRealEquivDualHomology]

@[simp] theorem singularCohomologyRealEquivDualHomology_apply (M : Type) [TopologicalSpace M]
    (k : ℕ)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k) :
    singularCohomologyRealEquivDualHomology M k α =
      (TopCat.of M).singularKronecker (R := ModuleCat.of ℝ ℝ) (M := ModuleCat.of ℝ ℝ) ℝ k α :=
  (TopCat.of M).singularKroneckerEquivOfProjectiveHomology_apply
    (R := ModuleCat.of ℝ ℝ) (M := ModuleCat.of ℝ ℝ) k α

end UCT

section DeRhamHom

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The de Rham homomorphism** `I : H^k_dR(M) →ₗ[ℝ] H^k(M; ℝ)`. -/
def deRhamHomomorphism (k : ℕ) :
    deRhamCohomology I M k →ₗ[ℝ]
      (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k :=
  deRhamSingularMap I (M := M) k

theorem deRhamHomomorphism_def (k : ℕ) :
    deRhamHomomorphism I M k = deRhamSingularMap I (M := M) k := by dsimp only [deRhamHomomorphism]

@[simp] theorem deRhamHomomorphism_apply (k : ℕ) (c : deRhamCohomology I M k) :
    deRhamHomomorphism I M k c = deRhamSingularMap I (M := M) k c := by rw [deRhamHomomorphism_def]

theorem deRhamHomomorphism_apply_mk (k : ℕ) (φ : closedForms I M k) :
    deRhamHomomorphism I M k (deRhamCohomology.mk I k φ) =
      (smoothSingularCohomologyIso (I := I) M (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k).inv
        (TauCeti.deRhamCohomology.integration I M k (deRhamCohomology.mk I k φ)) :=
  deRhamSingularMap_apply I k (deRhamCohomology.mk I k φ)

/-- **Kronecker Pairing Formula**: pairing `deRhamHomomorphism I M k [φ]` with the singular
homology class of a smooth `k`-cycle `c` evaluates `∫_c φ`. -/
theorem deRhamHomomorphism_kronecker_smoothCycle (k : ℕ) (φ : closedForms I M k)
    (c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).cycles k) :
    ((TopCat.of M).singularKronecker (R := ModuleCat.of ℝ ℝ) (M := ModuleCat.of ℝ ℝ) ℝ k
      (deRhamHomomorphism I M k (deRhamCohomology.mk I k φ))).hom
      ((smoothSingularHomologyIso I M (ModuleCat.of ℝ ℝ) k).hom.hom
        (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).homologyπ k c)) =
      (integrationCochain φ.1.1).hom
        (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).iCycles k c) := by
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let X' := (smoothSingularSubcomplex I M : SSet).chainComplex R₀
  let ιC := SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R₀
  let z := deRhamCohomology.integration I M k (deRhamCohomology.mk I k φ)
  have hnat := ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality (k := ℝ)
    (Y := R₀) ιC k ((smoothSingularCohomologyIso (I := I) M R₀ ℝ R₀ k).inv z)) (X'.homologyπ k c)
  rw [ConcreteCategory.comp_apply, ← smoothSingularCohomologyIso_hom (I := I) M R₀ ℝ R₀ k,
    Iso.inv_hom_id_apply] at hnat
  have hleft : ((TopCat.of M).singularKronecker (R := R₀) (M := R₀) ℝ k
        (deRhamHomomorphism I M k (deRhamCohomology.mk I k φ))).hom
        ((smoothSingularHomologyIso I M R₀ k).hom.hom (X'.homologyπ k c)) =
      (HomologicalComplex.homologyMap ιC k ≫ TauCeti.ChainComplex.kronecker ℝ
        ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R₀) R₀ k
        ((smoothSingularCohomologyIso (I := I) M R₀ ℝ R₀ k).inv z)).hom (X'.homologyπ k c) := by
    rw [ConcreteCategory.comp_apply, smoothSingularHomologyIso_hom, TopCat.singularKronecker_def]
    exact congrArg (fun u ↦ (TauCeti.ChainComplex.kronecker ℝ _ R₀ k u).hom _)
      (deRhamHomomorphism_apply_mk I M k φ)
  rw [hleft, ConcreteCategory.comp_apply, ← hnat]
  dsimp only [z]; rw [deRhamCohomology.integration_mk,
    TauCeti.ChainComplex.kronecker_homologyπ_homologyπ, iCycles_integrationCocycle]

/-- Under the Universal Coefficient Theorem isomorphism `singularCohomologyRealEquivDualHomology`,
`deRhamHomomorphism I M k [φ]` acts on the singular homology class of a smooth `k`-cycle `c` by
integrating `φ` over `c` (`3-de_rham_theorem.tex:70-71`). -/
theorem singularCohomologyRealEquivDualHomology_deRhamHomomorphism_smoothCycle (k : ℕ)
    (φ : closedForms I M k)
    (c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).cycles k) :
    (singularCohomologyRealEquivDualHomology M k
      (deRhamHomomorphism I M k (deRhamCohomology.mk I k φ))).hom
      ((smoothSingularHomologyIso I M (ModuleCat.of ℝ ℝ) k).hom.hom
        (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).homologyπ k c)) =
      (integrationCochain φ.1.1).hom
        (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).iCycles k c) := by
  rw [singularCohomologyRealEquivDualHomology_apply]
  exact deRhamHomomorphism_kronecker_smoothCycle I M k φ c

end DeRhamHom

section Naturality

/-- **Simplex Integration Naturality**: for a smooth map `f : M → N` and smooth simplex `σ`,
`∫_σ f^* φ = ∫_{f ∘ σ} φ`. -/
theorem integral_pullback_simplex {E H E' H' : Type*} {M N : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N} (hf : ContMDiff I J ∞ f) {p : ℕ}
    (σ : SmoothSimplex I M p) (φ : SmoothForm J N ℝ p) :
    σ.integral (SmoothForm.mpullback f hf φ).1 = SmoothSimplex.integral (I := J) (M := N)
      ((smoothSingularSubcomplexMap f hf).app (Opposite.op ⦋p⦌) σ) φ.1 := by
  rw [SmoothForm.coe_mpullback]
  exact (SmoothSimplex.integral_smoothSingularSubcomplexMap_app hf σ φ.1).symm

variable {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')

/-- **Lemma 5.3(a) (Naturality of the de Rham Homomorphism)**: `I ∘ F^* = F^* ∘ I`. -/
theorem lemma_5_3_a_naturality {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N] {F : M → N} (hF : ContMDiff I J ∞ F)
    (k : ℕ) (c : deRhamCohomology J N k) :
    deRhamHomomorphism I M k (deRhamCohomology.map F hF k c) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.ofHom ⟨F, hF.continuous⟩) k).hom (deRhamHomomorphism J N k c) :=
  deRhamSingularMap_naturality I J hF k c

/-- Linear-map identity `deRhamHomomorphism ∘ F^* = F^* ∘ deRhamHomomorphism`. -/
theorem deRhamHomomorphism_comp_map {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N] {F : M → N} (hF : ContMDiff I J ∞ F)
    (k : ℕ) :
    (deRhamHomomorphism I M k).comp (deRhamCohomology.map F hF k) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.ofHom ⟨F, hF.continuous⟩) k).hom.comp (deRhamHomomorphism J N k) :=
  LinearMap.ext fun c ↦ lemma_5_3_a_naturality I J hF k c

/-- **Lemma 5.3(b) (Naturality with Mayer–Vietoris Connecting Morphisms)**: `I ∘ δ = ∂^* ∘ I`. -/
theorem lemma_5_3_b_mayer_vietoris {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (U V : Opens M) (hUV : U ⊔ V = ⊤)
    [SigmaCompactSpace ↥(U ⊓ V)] (k : ℕ) (c : deRhamCohomology I ↥(U ⊓ V) k) :
    deRhamHomomorphism I M (k + 1) (deRhamCohomology.map (Diffeomorph.ofTop (U ⊔ V) hUV).symm
        (Diffeomorph.ofTop (U ⊔ V) hUV).symm.contMDiff (k + 1)
        (deRhamCohomology.mayerVietorisδ I U V k c)) =
      (TopCat.singularCohomologyMayerVietorisδ (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
        (X := TopCat.of M) U.isOpen V.isOpen
        (by rw [← Opens.coe_sup, hUV, Opens.coe_top] : (U : Set M) ∪ (V : Set M) = Set.univ)
        k (k + 1) rfl).hom (deRhamHomomorphism I ↥(U ⊓ V) k c) :=
  deRhamSingularMap_mayerVietorisδ I U V hUV k c

end Naturality

end StokesAndDeRhamMap

/-! ### Subsection 5.4: De Rham Manifolds, Covers, Bases, and Basic Invariance -/

section DeRhamDefs

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

include I M in
/-- **De Rham Manifold**: `M` is de Rham if `deRhamHomomorphism I M k` is bijective for all `k`. -/
def IsDeRhamManifold : Prop := ∀ k : ℕ, Function.Bijective (deRhamHomomorphism I M k)

theorem isDeRhamManifold_def : IsDeRhamManifold I M =
    ∀ k : ℕ, Function.Bijective (deRhamHomomorphism I M k) := by dsimp only [IsDeRhamManifold]

@[simp] theorem isDeRhamManifold_iff : IsDeRhamManifold I M ↔
    ∀ k : ℕ, Function.Bijective (deRhamHomomorphism I M k) := by rw [isDeRhamManifold_def]

include I M in
/-- **De Rham Open Subset**: `W : Opens M` is de Rham if `↥W` is a de Rham manifold. -/
def IsDeRhamOpen (W : Opens M) : Prop :=
  let _ := sigmaCompactSpace_opens I W; IsDeRhamManifold I ↥W

theorem isDeRhamOpen_def (W : Opens M) : IsDeRhamOpen I M W =
    let _ := sigmaCompactSpace_opens I W; IsDeRhamManifold I ↥W := by dsimp only [IsDeRhamOpen]

@[simp] theorem isDeRhamOpen_iff (W : Opens M) : IsDeRhamOpen I M W ↔
    let _ := sigmaCompactSpace_opens I W; IsDeRhamManifold I ↥W := by rw [isDeRhamOpen_def]

include I M in
/-- **De Rham Cover**: an open cover `C` whose nonempty finite intersections are de Rham. -/
def IsDeRhamCover (C : Set (Opens M)) : Prop :=
  (⨆ U ∈ C, U) = ⊤ ∧
    ∀ s : Finset (Opens M), s.Nonempty → (↑s : Set (Opens M)) ⊆ C → IsDeRhamOpen I M (s.inf id)

theorem isDeRhamCover_def (C : Set (Opens M)) :
    IsDeRhamCover I M C = ((⨆ U ∈ C, U) = ⊤ ∧ ∀ s : Finset (Opens M),
      s.Nonempty → (↑s : Set (Opens M)) ⊆ C → IsDeRhamOpen I M (s.inf id)) := by
  dsimp only [IsDeRhamCover]

@[simp] theorem isDeRhamCover_iff (C : Set (Opens M)) :
    IsDeRhamCover I M C ↔ (⨆ U ∈ C, U) = ⊤ ∧ ∀ s : Finset (Opens M),
      s.Nonempty → (↑s : Set (Opens M)) ⊆ C → IsDeRhamOpen I M (s.inf id) := by
  rw [isDeRhamCover_def]

include I M in
/-- **De Rham Basis**: a topological basis `B` of `Opens M` that is a de Rham cover. -/
def IsDeRhamBasis (B : Set (Opens M)) : Prop := Opens.IsBasis B ∧ IsDeRhamCover I M B

theorem isDeRhamBasis_def (B : Set (Opens M)) : IsDeRhamBasis I M B =
    (Opens.IsBasis B ∧ IsDeRhamCover I M B) := by dsimp only [IsDeRhamBasis]

@[simp] theorem isDeRhamBasis_iff (B : Set (Opens M)) :
    IsDeRhamBasis I M B ↔ Opens.IsBasis B ∧ IsDeRhamCover I M B := by rw [isDeRhamBasis_def]

/-- A basis `B` of `Opens M` is a de Rham basis iff every nonempty finite intersection of elements
of `B` is de Rham. -/
theorem isDeRhamBasis_iff_isBasis_and_finset_inf (B : Set (Opens M)) :
    IsDeRhamBasis I M B ↔ Opens.IsBasis B ∧ ∀ s : Finset (Opens M),
      s.Nonempty → (↑s : Set (Opens M)) ⊆ B → IsDeRhamOpen I M (s.inf id) := by
  rw [isDeRhamBasis_iff, isDeRhamCover_iff]
  refine ⟨fun ⟨hB, _, hfin⟩ ↦ ⟨hB, hfin⟩, fun ⟨hB, hfin⟩ ↦ ⟨hB, le_antisymm le_top fun x _ ↦ ?_,
    hfin⟩⟩
  obtain ⟨U, hUB, hxU, _⟩ := Opens.isBasis_iff_nbhd.mp hB (U := ⊤) (x := x) trivial
  exact Opens.mem_iSup.mpr ⟨U, Opens.mem_iSup.mpr ⟨hUB, hxU⟩⟩

/-- Every empty manifold is de Rham. -/
theorem isDeRhamManifold_of_isEmpty [IsEmpty M] : IsDeRhamManifold I M := by
  rw [isDeRhamManifold_iff]; intro k
  have : Subsingleton (deRhamCohomology I M k) := ⟨fun a b ↦ by
    obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k a
    obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I k b
    exact congrArg _ (Subtype.ext (Subtype.ext (funext fun x ↦ IsEmpty.elim inferInstance x)))⟩
  have : Subsingleton ((TopCat.of M).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k) :=
    ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_isEmpty _ ℝ _ _ k)
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- The empty open subset `⊥ : Opens M` is de Rham. -/
theorem isDeRhamOpen_bot : IsDeRhamOpen I M ⊥ := by
  rw [isDeRhamOpen_iff]; let _ := sigmaCompactSpace_opens I (⊥ : Opens M)
  have : IsEmpty ↥(⊥ : Opens M) := ⟨fun x ↦ x.2⟩; exact isDeRhamManifold_of_isEmpty I ↥(⊥ : Opens M)

end

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Diffeomorphism Invariance**: any manifold diffeomorphic to a de Rham manifold (possibly
across different models `I` and `J`) is itself de Rham. -/
theorem isDeRhamManifold_of_diffeomorph {E' H' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    (J : ModelWithCorners ℝ E' H') {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    (Φ : M ≃ₘ⟮I, J⟯ N) (hN : IsDeRhamManifold J N) : IsDeRhamManifold I M := by
  rw [isDeRhamManifold_iff] at hN ⊢; intro k
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ; let g := deRhamCohomology.equivOfDiffeomorph Φ k
  let s₁ := TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
    (TopCat.ofHom ⟨Φ, Φ.continuous⟩) k
  have : IsIso s₁ := ContinuousMap.HomotopyEquiv.isIso_singularCohomologyMap
    Φ.toHomeomorph.toHomotopyEquiv R₀ ℝ R₀ k
  have hcomp : (deRhamHomomorphism I M k : deRhamCohomology I M k → _) =
      s₁.hom ∘ deRhamHomomorphism J N k ∘ g.symm := funext fun c ↦ by
    conv_lhs => rw [← g.apply_symm_apply c]
    exact (deRhamCohomology.equivOfDiffeomorph_apply Φ k (g.symm c)).symm ▸
      lemma_5_3_a_naturality I J Φ.contMDiff k (g.symm c)
  rw [hcomp]; exact (asIso s₁).toLinearEquiv.bijective.comp ((hN k).comp g.symm.bijective)

/-- Diffeomorphism invariance for open subsets (possibly across distinct models). -/
theorem isDeRhamOpen_of_diffeomorph {E' H' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    (J : ModelWithCorners ℝ E' H') {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    {U : Opens M} {V : Opens N} (Φ : ↥U ≃ₘ⟮I, J⟯ ↥V) (hV : IsDeRhamOpen J N V) :
    IsDeRhamOpen I M U := by
  rw [isDeRhamOpen_iff] at hV ⊢
  let _ := sigmaCompactSpace_opens I U; let _ := sigmaCompactSpace_opens J V
  exact isDeRhamManifold_of_diffeomorph I J Φ hV

/-- An ambient manifold `M` is de Rham iff `⊤ : Opens M` is a de Rham open subset. -/
theorem isDeRhamOpen_top_iff (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] :
    IsDeRhamOpen I M ⊤ ↔ IsDeRhamManifold I M := by
  rw [isDeRhamOpen_iff]; let _ := sigmaCompactSpace_opens I (⊤ : Opens M)
  let Φ : ↥(⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop (⊤ : Opens M) rfl
  exact ⟨isDeRhamManifold_of_diffeomorph I I Φ.symm, isDeRhamManifold_of_diffeomorph I I Φ⟩

end DeRhamDefs

/-! ### Lemma 5.5: Countable Disjoint Unions are De Rham -/

section DisjointUnionDeRham

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Lemma 5.5 (Disjoint Union is de Rham)**: any countable disjoint union `Σ j : ι, M j` of
de Rham manifolds is a de Rham manifold. -/
theorem lemma_5_5_disjoint_union_de_rham {ι : Type} [Countable ι] (M : ι → Type)
    [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)] [∀ j, SigmaCompactSpace (M j)]
    (hM : ∀ j, IsDeRhamManifold I (M j)) : IsDeRhamManifold I (Σ j : ι, M j) := by
  simp only [isDeRhamManifold_iff] at hM ⊢; intro k
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ; let eD := deRhamCohomologySigmaEquiv (I := I) M k
  let hcT : IsLimit (Fan.mk ((TopCat.of (Σ j, M j)).singularCohomology R₀ ℝ R₀ k)
      (fun j ↦ TopCat.singularCohomologyMap (TopCat.sigmaι (fun j ↦ TopCat.of (M j)) j) k) :
      Fan fun j ↦ (TopCat.of (M j)).singularCohomology R₀ ℝ R₀ k) :=
    TauCeti.isLimitFanSingularCohomology (fun j ↦ TopCat.of (M j)) (ModuleCat.{0} ℝ) R₀ ℝ R₀ k
  have : HasLimitsOfShape (Discrete ι) (ModuleCat.{0} ℝ) := ModuleCat.hasLimitsOfShape
  let eS : (TopCat.of (Σ j, M j)).singularCohomology R₀ ℝ R₀ k ≃ₗ[ℝ]
      ∀ j, (TopCat.of (M j)).singularCohomology R₀ ℝ R₀ k :=
    (IsLimit.conePointUniqueUpToIso hcT (ModuleCat.productConeIsLimit _)).toLinearEquiv
  have heS (y) (j : ι) : eS y j = (TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
      (TopCat.ofHom ⟨Sigma.mk j, continuous_sigmaMk⟩) k).hom y :=
    ConcreteCategory.congr_hom
      (IsLimit.conePointUniqueUpToIso_hom_comp hcT (ModuleCat.productConeIsLimit _) ⟨j⟩) y
  let f (j : ι) : deRhamCohomology I (M j) k → _ := deRhamHomomorphism I (M j) k
  have hcomp : (deRhamHomomorphism I (Σ j, M j) k : deRhamCohomology I (Σ j, M j) k → _) =
      eS.symm ∘ Pi.map f ∘ eD := funext fun c ↦ eS.injective (by
    rw [Function.comp_apply, Function.comp_apply, eS.apply_symm_apply]
    ext j; rw [heS, Pi.map_apply, deRhamCohomologySigmaEquiv_apply]
    exact (lemma_5_3_a_naturality I I (contMDiff_sigmaMk (I := I) (M := M) j) k c).symm)
  have hpi : Function.Bijective (Pi.map f) := ⟨fun _ _ h ↦ funext fun j ↦ (hM j k).1
    (congrFun h j), fun g ↦ ⟨fun j ↦ ((hM j k).2 (g j)).choose,
      funext fun j ↦ ((hM j k).2 (g j)).choose_spec⟩⟩
  rw [hcomp]; exact eS.symm.bijective.comp (hpi.comp eD.bijective)

/-- A countable pairwise-disjoint union of de Rham open subsets of `M` is de Rham. -/
theorem isDeRhamOpen_iSup_disjoint_countable {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {ι : Type} [Countable ι]
    (U : ι → Opens M) (hU : Pairwise (Disjoint on U)) (hdeRham : ∀ j, IsDeRhamOpen I M (U j)) :
    IsDeRhamOpen I M (⨆ j, U j) := by
  rw [isDeRhamOpen_iff]
  let _ := sigmaCompactSpace_opens I (⨆ j, U j); let _ (j : ι) := sigmaCompactSpace_opens I (U j)
  exact isDeRhamManifold_of_diffeomorph I I (diffeomorphSigmaOfDisjoint U hU).symm
    (lemma_5_5_disjoint_union_de_rham I (fun j ↦ ↥(U j)) hdeRham)

/-- A sequence of pairwise-disjoint de Rham open subsets of `M` has a de Rham union. -/
theorem isDeRhamOpen_iSup_disjoint {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (U : ℕ → Opens M) (hU : Pairwise (Disjoint on U)) (hdeRham : ∀ m, IsDeRhamOpen I M (U m)) :
    IsDeRhamOpen I M (⨆ m, U m) :=
  isDeRhamOpen_iSup_disjoint_countable I U hU hdeRham

/-- If a countable pairwise-disjoint family `U : ℕ → Opens M` of de Rham opens covers `M`, then
`M` is de Rham. -/
theorem isDeRhamManifold_of_disjointUnion {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (U : ℕ → Opens M) (hU : Pairwise (Disjoint on U)) (htop : ⨆ m, U m = ⊤)
    (hdeRham : ∀ m, IsDeRhamOpen I M (U m)) : IsDeRhamManifold I M := by
  rw [← isDeRhamOpen_top_iff, ← htop]; exact isDeRhamOpen_iSup_disjoint I U hU hdeRham

end DisjointUnionDeRham

/-! ### Lemma 5.6: Convex Open Subsets are De Rham -/

section ConvexDeRham

private lemma contractibleSpace_of_convex {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (V : Opens H)
    (hV : Convex ℝ (I '' (V : Set H))) (v₀ : V) : ContractibleSpace ↥V := by
  have hmem (t : unitInterval) (x : ↥V) :
      I.symm ((1 - (t : ℝ)) • I x.1 + (t : ℝ) • I v₀.1) ∈ (V : Set H) := by
    rcases hV (mem_image_of_mem I x.2) (mem_image_of_mem I v₀.2)
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ)) with ⟨y, hyV, hy⟩
    rwa [← hy, I.left_inv]
  exact (contractible_iff_id_nullhomotopic ↥V).mpr ⟨v₀, ⟨{
    toFun := fun p ↦ ⟨I.symm ((1 - (p.1 : ℝ)) • I p.2.1 + (p.1 : ℝ) • I v₀.1), hmem p.1 p.2⟩
    continuous_toFun := Continuous.subtype_mk (I.continuous_symm.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (I.continuous.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))) _
    map_zero_left := fun _ ↦ Subtype.ext (by simp [I.left_inv])
    map_one_left := fun _ ↦ Subtype.ext (by simp [I.left_inv]) }⟩⟩

private lemma bijective_of_linearEquiv_real {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (eA : A ≃ₗ[ℝ] ℝ) (eB : B ≃ₗ[ℝ] ℝ) (T : A →ₗ[ℝ] B)
    (hT : T (eA.symm 1) ≠ 0) : Function.Bijective T := by
  set u : ℝ := eB (T (eA.symm 1))
  have hu : u ≠ 0 := fun h ↦ hT (eB.injective (h.trans (map_zero eB).symm))
  have hval (z : A) : eB (T z) = eA z * u := by
    conv_lhs => rw [← eA.symm_apply_apply z, ← mul_one (eA z), ← smul_eq_mul]
    rw [map_smul, map_smul, map_smul, smul_eq_mul]
  exact ⟨fun x y hxy ↦ eA.injective (mul_right_cancel₀ hu (by rw [← hval x, ← hval y, hxy])),
    fun b ↦ ⟨eA.symm (u⁻¹ * eB b), eB.injective (by
      rw [hval, LinearEquiv.apply_symm_apply, mul_right_comm, inv_mul_cancel₀ hu, one_mul])⟩⟩

/-- Every relatively convex open subset `V : Opens H` of a model space `H` is de Rham. -/
theorem isDeRhamOpen_of_convex {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [T2Space H] [SigmaCompactSpace H] (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) :
    IsDeRhamOpen I H V := by
  rw [isDeRhamOpen_iff]; let _ := sigmaCompactSpace_opens I V
  rcases isEmpty_or_nonempty ↥V with _ | ⟨⟨v₀⟩⟩
  · exact isDeRhamManifold_of_isEmpty I ↥V
  · have : ContractibleSpace ↥V := contractibleSpace_of_convex I V hV v₀
    let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ; rw [isDeRhamManifold_iff]; rintro (_ | k)
    · have : PreconnectedSpace ↥V := preconnectedSpace_of_convex V hV
      let eA : deRhamCohomology I ↥V 0 ≃ₗ[ℝ] ℝ := (LinearEquiv.ofBijective
        (deRhamCohomology.const I ↥V) ⟨deRhamCohomology.const_injective,
          fun c ↦ (deRhamCohomology.exists_eq_const c).imp fun _ h ↦ h.symm⟩).symm
      obtain ⟨hEq⟩ := ContractibleSpace.hequiv_unit ↥V
      have : IsIso (TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
          (TopCat.ofHom hEq.toFun) 0) :=
        ContinuousMap.HomotopyEquiv.isIso_singularCohomologyMap hEq R₀ ℝ R₀ 0
      let eEnd : (R₀ ⟶ R₀) ≃ₗ[ℝ] ℝ :=
        { toFun := fun f ↦ f.hom 1, invFun := fun r ↦ ModuleCat.ofHom (r • LinearMap.id)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun r ↦ mul_one r
          left_inv := fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
            change f.hom 1 • x = f.hom x
            rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]) }
      let eB : (TopCat.of ↥V).singularCohomology R₀ ℝ R₀ 0 ≃ₗ[ℝ] ℝ :=
        ((asIso (TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
            (TopCat.ofHom hEq.toFun) 0)).symm ≪≫
          TauCeti.singularCohomologyPointZeroIso R₀ ℝ R₀ (TopCat.of Unit)).toLinearEquiv.trans eEnd
      refine bijective_of_linearEquiv_real eA eB (deRhamHomomorphism I ↥V 0) ?_; intro hzero
      change deRhamHomomorphism I ↥V 0 (deRhamCohomology.const I ↥V 1) = 0 at hzero
      rw [deRhamHomomorphism_apply, deRhamSingularMap_apply, deRhamCohomology.const_eq_mk,
        deRhamCohomology.integration_mk] at hzero
      have hint0 := (ModuleCat.mono_iff_injective (smoothSingularCohomologyIso (I := I) ↥V R₀ ℝ R₀
        0).inv).mp inferInstance (hzero.trans (map_zero _).symm)
      have hiCyc0 := congrArg ((((smoothSingularSubcomplex I ↥V : SSet).chainComplex
        R₀).linearYonedaObj ℝ R₀).iCycles 0)
        (HomologicalComplex.moduleCat_eq_zero_of_homologyπ_eq_zero (K := ((smoothSingularSubcomplex
          I ↥V : SSet).chainComplex R₀).linearYonedaObj ℝ R₀) (n := 0) (by simp) _ hint0)
      rw [iCycles_integrationCocycle, map_zero] at hiCyc0
      let σ : SmoothSimplex I ↥V 0 := SmoothSimplex.mk (ContinuousMap.const _ v₀)
        ((contMDiff_const (c := v₀)).contMDiffOn.contMDiffOnSubset Filter.univ_mem)
      have h1 := deRhamIntegration_f_inv_apply_one (I := I) (M := ↥V) σ
      rw [deRhamIntegration_f_inv_apply, ← show (((closedFormsZeroEquiv I ↥V).symm
        (LocallyConstant.const ↥V 1)).1.1 : RoughForm I ↥V ℝ 0) =
        (SmoothForm.ofFunction (ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) 1)).1 by
        rw [coe_closedFormsZeroEquiv_symm_apply, SmoothForm.coe_ofFunction]; rfl] at h1
      exact one_ne_zero (h1.symm.trans (by
        change (integrationCochain _).hom (((smoothSingularSubcomplex I ↥V : SSet).ιChainComplex
          (R := R₀) σ).hom 1) = 0
        rw [hiCyc0]; rfl))
    · have : Subsingleton (deRhamCohomology I ↥V (k + 1)) :=
        deRhamCohomology_convex_subsingleton_succ V hV k
      have : Subsingleton ((TopCat.of ↥V).singularCohomology R₀ ℝ R₀ (k + 1)) :=
        ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_contractibleSpace
          R₀ ℝ R₀ (TopCat.of ↥V) (Nat.succ_ne_zero k))
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- **Lemma 5.6**: every convex open subset of `ℝⁿ` is de Rham. -/
theorem lemma_5_6_convex_open_de_rham (n : ℕ) (V : Opens (EuclideanSpace ℝ (Fin n)))
    (hV : Convex ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) :
    IsDeRhamOpen 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) V :=
  isDeRhamOpen_of_convex 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) V (by simpa using hV)

/-- Every open ball in `ℝⁿ` is de Rham. -/
theorem isDeRhamOpen_ball_euclideanSpace (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsDeRhamOpen 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      ⟨Metric.ball p r, Metric.isOpen_ball⟩ :=
  lemma_5_6_convex_open_de_rham n ⟨Metric.ball p r, Metric.isOpen_ball⟩ (convex_ball p r)

end ConvexDeRham

/-! ### Binary Mayer–Vietoris Gluing -/

section MayerVietorisGluing

private lemma deRhamCohomology_map_congr {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M M' : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] {f g : M → M'} (h : f = g) (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) (k : ℕ) :
    deRhamCohomology.map f hf k = deRhamCohomology.map g hg k := by subst h; rfl

private lemma singularMV_fromBiprod_apply {M : Type} [TopologicalSpace M] (U V : Opens M) (n : ℕ)
    (x : (TopCat.of (U : Set M)).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n)
    (y : (TopCat.of (V : Set M)).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n) :
    (TopCat.singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
        (X := TopCat.of M) (U : Set M) (V : Set M) n).hom ((ModuleCat.biprodIsoProd
          ((TopCat.of (U : Set M)).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n)
          ((TopCat.of (V : Set M)).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ) n)).inv (x, y)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_left (s := (U : Set M)) (t := (V : Set M))))) n).hom x -
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_right (s := (U : Set M)) (t := (V : Set M))))) n).hom y := by
  let R₀ := ModuleCat.of ℝ ℝ
  let A_s := (TopCat.of (U : Set M)).singularCohomology R₀ ℝ R₀ n
  let B_s := (TopCat.of (V : Set M)).singularCohomology R₀ ℝ R₀ n
  have hinl : (ModuleCat.biprodIsoProd A_s B_s).inv (LinearMap.inl ℝ A_s B_s x) =
      (biprod.inl : A_s ⟶ A_s ⊞ B_s) x := by
    change (ModuleCat.biprodIsoProd A_s B_s).inv ((ModuleCat.ofHom (LinearMap.inl ℝ A_s B_s)) x) = _
    rw [← ModuleCat.inl_comp_biprodIsoProd_hom, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  have hinr : (ModuleCat.biprodIsoProd A_s B_s).inv (LinearMap.inr ℝ A_s B_s y) =
      (biprod.inr : B_s ⟶ A_s ⊞ B_s) y := by
    change (ModuleCat.biprodIsoProd A_s B_s).inv ((ModuleCat.ofHom (LinearMap.inr ℝ A_s B_s)) y) = _
    rw [← ModuleCat.inr_comp_biprodIsoProd_hom, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  have h₁ := ConcreteCategory.congr_hom (TopCat.inl_singularCohomologyMayerVietorisFromBiprod
    R₀ ℝ R₀ (X := TopCat.of M) (U : Set M) (V : Set M) n) x
  have h₂ := ConcreteCategory.congr_hom (TopCat.inr_singularCohomologyMayerVietorisFromBiprod
    R₀ ℝ R₀ (X := TopCat.of M) (U : Set M) (V : Set M) n) y
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  rw [show (x, y) = LinearMap.inl ℝ A_s B_s x + LinearMap.inr ℝ A_s B_s y by ext <;> simp,
    map_add, hinl, hinr, map_add, h₁, h₂, sub_eq_add_neg]; rfl

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Binary Mayer–Vietoris Gluing (Cover of `M`)**: if `U ⊔ V = ⊤` and `U`, `V`, and `U ⊓ V` are
de Rham open subsets of `M`, then `M` is de Rham. -/
theorem isDeRhamManifold_of_union {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (hU : IsDeRhamOpen I M U) (hV : IsDeRhamOpen I M V) (hUV_deRham : IsDeRhamOpen I M (U ⊓ V)) :
    IsDeRhamManifold I M := by
  rw [isDeRhamOpen_iff, isDeRhamManifold_iff] at hU hV hUV_deRham; rw [isDeRhamManifold_iff]
  let _ := sigmaCompactSpace_opens I U; let _ := sigmaCompactSpace_opens I V
  let _ := sigmaCompactSpace_opens I (U ⊓ V); let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let Φ := Diffeomorph.ofTop (I := I) (n := ∞) (U ⊔ V) hUV
  have hUV' : (U : Set M) ∪ (V : Set M) = Set.univ := by rw [← Opens.coe_sup, hUV, Opens.coe_top]
  let dTo (n : ℕ) := (deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
    (contMDiff_inclusion (I := I) _) n).prod (deRhamCohomology.map
    (Opens.inclusion (le_sup_right : V ≤ U ⊔ V)) (contMDiff_inclusion (I := I) _) n)
  let dFrom (n : ℕ) := (deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
    (contMDiff_inclusion (I := I) _) n).coprod (-deRhamCohomology.map
    (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion (I := I) _) n)
  let eBip (n : ℕ) := (ModuleCat.biprodIsoProd ((TopCat.of ↥U).singularCohomology R₀ ℝ R₀ n)
    ((TopCat.of ↥V).singularCohomology R₀ ℝ R₀ n)).toLinearEquiv
  let sTo (n : ℕ) := (eBip n).toLinearMap.comp (TopCat.singularCohomologyMayerVietorisToBiprod
    R₀ ℝ R₀ (X := TopCat.of M) (U : Set M) (V : Set M) n).hom
  let sFrom (n : ℕ) := (TopCat.singularCohomologyMayerVietorisFromBiprod R₀ ℝ R₀
    (X := TopCat.of M) (U : Set M) (V : Set M) n).hom.comp (eBip n).symm.toLinearMap
  let sδ (n : ℕ) := (TopCat.singularCohomologyMayerVietorisδ R₀ ℝ R₀ (X := TopCat.of M)
    U.isOpen V.isOpen hUV' n (n + 1) rfl).hom
  let iUnion (n : ℕ) := (deRhamHomomorphism I M n).comp
    (deRhamCohomology.equivOfDiffeomorph Φ n).symm.toLinearMap
  let iUV (n : ℕ) := (deRhamHomomorphism I ↥U n).prodMap (deRhamHomomorphism I ↥V n)
  let iCap (n : ℕ) := deRhamHomomorphism I ↥(U ⊓ V) n
  have hs_inj0 : Function.Injective (sTo 0) := (eBip 0).injective.comp
    ((ModuleCat.mono_iff_injective _).mp (TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero
      R₀ ℝ R₀ (X := TopCat.of M) U.isOpen V.isOpen hUV'))
  have hs_ex1 (n : ℕ) : Function.Exact (sδ n) (sTo (n + 1)) := fun x ↦ by
    simpa [sTo, sδ] using ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.singularCohomologyMayerVietoris_exact₁ R₀ ℝ R₀ (X := TopCat.of M)
        U.isOpen V.isOpen hUV' n (n + 1) rfl)) x
  have hs_ex2 (n : ℕ) : Function.Exact (sTo n) (sFrom n) := fun p ↦
    (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.singularCohomologyMayerVietoris_exact₂ R₀ ℝ R₀ (X := TopCat.of M)
        U.isOpen V.isOpen hUV' n)) ((eBip n).symm p)).trans
      (exists_congr fun y ↦ by
        simpa only [sTo, LinearMap.comp_apply, LinearEquiv.coe_coe] using (eBip n).eq_symm_apply)
  have hs_ex3 (n : ℕ) : Function.Exact (sFrom n) (sδ n) := fun z ↦
    (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.singularCohomologyMayerVietoris_exact₃ R₀ ℝ R₀ (X := TopCat.of M)
        U.isOpen V.isOpen hUV' n (n + 1) rfl)) z).trans
      ⟨fun ⟨q, hq⟩ ↦ ⟨eBip n q, by simpa [sFrom] using hq⟩, fun ⟨p, hp⟩ ↦ ⟨(eBip n).symm p, hp⟩⟩
  have hcTo (n : ℕ) : (sTo n).comp (iUnion n) = (iUV n).comp (dTo n) := by
    have hmap (c) {W : Opens M} (hW : W ≤ U ⊔ V) : deRhamCohomology.map Subtype.val
        contMDiff_subtype_val n (deRhamCohomology.map Φ.symm Φ.symm.contMDiff n c) =
        deRhamCohomology.map (Opens.inclusion hW) (contMDiff_inclusion (I := I) hW) n c := by
      rw [← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
      exact LinearMap.congr_fun (deRhamCohomology_map_congr I (funext fun x ↦ Φ.symm_apply_eq.mpr
        (show ↑x = Φ (Opens.inclusion hW x) by rw [Diffeomorph.coe_ofTop])) _ _ n) c
    ext c <;> dsimp only [sTo, iUnion, dTo, iUV, eBip, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.prod_apply, LinearMap.prodMap_apply] <;>
      rw [deRhamCohomology.equivOfDiffeomorph_symm_apply]
    · change ((TopCat.singularCohomologyMayerVietorisToBiprod R₀ ℝ R₀ (X := TopCat.of M)
          (U : Set M) (V : Set M) n ≫ biprod.fst) _) = _
      rw [TopCat.singularCohomologyMayerVietorisToBiprod_fst]
      exact (lemma_5_3_a_naturality I I contMDiff_subtype_val n _).symm.trans
        (congrArg (deRhamHomomorphism I ↥U n) (hmap c le_sup_left))
    · change ((TopCat.singularCohomologyMayerVietorisToBiprod R₀ ℝ R₀ (X := TopCat.of M)
          (U : Set M) (V : Set M) n ≫ biprod.snd) _) = _
      rw [TopCat.singularCohomologyMayerVietorisToBiprod_snd]
      exact (lemma_5_3_a_naturality I I contMDiff_subtype_val n _).symm.trans
        (congrArg (deRhamHomomorphism I ↥V n) (hmap c le_sup_right))
  have hcFrom (n : ℕ) : (sFrom n).comp (iUV n) = (iCap n).comp (dFrom n) := by
    apply LinearMap.ext; rintro ⟨a, b⟩; dsimp only [sFrom, dFrom, iUV, iCap, eBip, R₀]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coprod_apply,
      LinearMap.neg_apply, LinearMap.prodMap_apply, ← sub_eq_add_neg]
    refine (singularMV_fromBiprod_apply U V n
      (deRhamHomomorphism I ↥U n a) (deRhamHomomorphism I ↥V n b)).trans ?_
    rw [map_sub, lemma_5_3_a_naturality I I (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U)) n a,
      lemma_5_3_a_naturality I I (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)) n b]; rfl
  have hcδ (n : ℕ) : (sδ n).comp (iCap n) =
      (iUnion (n + 1)).comp (deRhamCohomology.mayerVietorisδ I U V n) := by
    ext c; dsimp only [iUnion, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [deRhamCohomology.equivOfDiffeomorph_symm_apply]
    exact (lemma_5_3_b_mayer_vietoris I U V hUV n c).symm
  intro k
  have hfac : (deRhamHomomorphism I M k : deRhamCohomology I M k → _) =
      iUnion k ∘ deRhamCohomology.equivOfDiffeomorph Φ k := funext fun c ↦ by
    dsimp [iUnion]; rw [LinearEquiv.symm_apply_apply]
  rw [hfac]; refine Function.Bijective.comp ?_ (deRhamCohomology.equivOfDiffeomorph Φ k).bijective
  cases k with
  | zero =>
    exact LinearMap.bijective_of_bijective_of_injective_of_left_exact (dTo 0) (dFrom 0)
      (sTo 0) (sFrom 0) (iUnion 0) (iUV 0) (iCap 0) (hcTo 0) (hcFrom 0)
      (mayerVietoris_longExact I U V 0).2.1 (hs_ex2 0) ((hU 0).prodMap (hV 0))
      (hUV_deRham 0).1 (mayerVietoris_injective_zero I U V) hs_inj0
  | succ k =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (dFrom k) (deRhamCohomology.mayerVietorisδ I U V k) (dTo (k + 1)) (dFrom (k + 1))
      (sFrom k) (sδ k) (sTo (k + 1)) (sFrom (k + 1)) (iUV k) (iCap k) (iUnion (k + 1))
      (iUV (k + 1)) (iCap (k + 1)) (hcFrom k) (hcδ k) (hcTo (k + 1)) (hcFrom (k + 1))
      (mayerVietoris_longExact I U V k).2.2 (mayerVietoris_longExact I U V k).1
      (mayerVietoris_longExact I U V (k + 1)).2.1 (hs_ex3 k) (hs_ex1 k) (hs_ex2 (k + 1))
      ((hU k).2.prodMap (hV k).2) (hUV_deRham k) ((hU (k + 1)).prodMap (hV (k + 1)))
      (hUV_deRham (k + 1)).1

/-- **Binary Mayer–Vietoris Gluing (Open Subsets)**: if `U`, `V`, and `U ⊓ V` are de Rham open
subsets of `M`, then `U ⊔ V` is also a de Rham open subset of `M`. -/
theorem isDeRhamOpen_sup {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (U V : Opens M)
    (hU : IsDeRhamOpen I M U) (hV : IsDeRhamOpen I M V) (hUV : IsDeRhamOpen I M (U ⊓ V)) :
    IsDeRhamOpen I M (U ⊔ V) := by
  rw [isDeRhamOpen_iff]; let _ := sigmaCompactSpace_opens I (U ⊔ V)
  let U' : Opens ↥(U ⊔ V) := opensComapSubtype (U ⊔ V) U
  let V' : Opens ↥(U ⊔ V) := opensComapSubtype (U ⊔ V) V
  have hsup : U' ⊔ V' = ⊤ := by
    ext x; simp only [U', V', SetLike.mem_coe, Opens.mem_sup, mem_opensComapSubtype,
      Opens.mem_top, iff_true]; exact x.2
  have hcap : U' ⊓ V' = opensComapSubtype (U ⊔ V) (U ⊓ V) := by ext x; simp [U', V']
  have hUV' : IsDeRhamOpen I ↥(U ⊔ V) (U' ⊓ V') := by
    rw [hcap]; exact isDeRhamOpen_of_diffeomorph I I
      (opensSubtypeEquiv (I := I) (n := ∞) (inf_le_left.trans le_sup_left)).symm hUV
  exact isDeRhamManifold_of_union I U' V' hsup
    (isDeRhamOpen_of_diffeomorph I I (opensSubtypeEquiv (I := I) (n := ∞) le_sup_left).symm hU)
    (isDeRhamOpen_of_diffeomorph I I (opensSubtypeEquiv (I := I) (n := ∞) le_sup_right).symm hV)
    hUV'

end MayerVietorisGluing

end Papers.arxiv_2411_06296

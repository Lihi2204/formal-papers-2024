module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ComplexProduct
public import PaperLib.Geometry.Lie.LeftInvariantForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Quotient
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
public import TauCeti.Geometry.Symplectic.Manifold.Quotient

import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Discrete Lie Group Quotients and Left-Invariant Almost Complex Structures

Formalization of discrete subgroup quotient manifolds $\Gamma \backslash G$, smooth differential
form descent, left-invariant almost complex structures on $G$, Nijenhuis integrability equivalence
with complex Lie structures on $\mathfrak{g} = T_1 G$, and quotient descent to $\Gamma \backslash G$
from Cao and Zheng, *Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals*
(`arXiv:2410.04791v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_04791.instChartedSpaceQuotientDiscrete`,
  `Papers.arxiv_2410_04791.instIsManifoldQuotientDiscrete`,
  `Papers.arxiv_2410_04791.isLocalDiffeomorph_quotientMk_discrete`: charted-space, manifold,
  Hausdorff, cancellation, and properly discontinuous action instances for a discrete subgroup
  `Γ : Subgroup G`.
- `Papers.arxiv_2410_04791.descendFormDiscrete`,
  `Papers.arxiv_2410_04791.descendLeftInvariantForm`: descent of `Γ`-invariant and
  left-invariant smooth differential forms from `G` to `Γ \ G`.
- `Papers.arxiv_2410_04791.IsLeftInvariantAlmostComplex`,
  `Papers.arxiv_2410_04791.leftInvariantAlmostComplex`,
  `IsLeftInvariantAlmostComplex.nijenhuis_eq_zero_iff_isComplexLieStructure`,
  `Papers.arxiv_2410_04791.IsLeftInvariantAlmostComplex.descendQuotient`: left-invariant almost
  complex structures on `G`, Nijenhuis integrability equivalence, and descent to `Γ \ G`.

## Source correspondence

In `main.tex` (`arXiv:2410.04791v1`):
- Lines 185--188: Left-invariant complex structures on `G`, Nijenhuis integrability
  (`IsLeftInvariantAlmostComplex.nijenhuis_eq_zero_iff_isComplexLieStructure`), and descent to
  discrete quotients `Γ \ G` (`IsLeftInvariantAlmostComplex.descendQuotient`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Filter Manifold Set VectorField
open scoped ContDiff Manifold Pointwise Topology

namespace Papers.arxiv_2410_04791

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Discrete Subgroup Actions and Quotient Manifolds -/

section DiscreteQuotient

/-- Every subgroup `Γ` of a group `G` acts freely and cancellatively on `G` (`γ • x = γ * x`). -/
scoped instance instIsCancelSMulSubgroup {G : Type*} [Group G] (Γ : Subgroup G) :
    IsCancelSMul Γ G where
  left_cancel' a _ _ h := mul_left_cancel (show (a : G) * _ = (a : G) * _ from h)
  right_cancel' _ _ c h := Subtype.ext (mul_right_cancel (show _ * c = _ * c from h))

/-- A smooth real Lie group is a topological group. -/
theorem isTopologicalGroup_of_lieGroup {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    IsTopologicalGroup G where
  continuous_mul := (contMDiff_mul 𝓘(ℝ, E) ∞).continuous
  continuous_inv := (contMDiff_inv 𝓘(ℝ, E) ∞).continuous

/-- Left multiplication by `Γ : Subgroup G` has continuous constant scalar multiplication. -/
theorem continuousConstSMul_subgroup {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (Γ : Subgroup G) : ContinuousConstSMul Γ G :=
  ⟨fun γ ↦ (Homeomorph.mulLeft (γ : G)).continuous⟩

/-- Left multiplication by `Γ : Subgroup G` on a smooth Lie group `G` is smooth. -/
scoped instance instContMDiffConstSMulSubgroup {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (Γ : Subgroup G) : ContMDiffConstSMul 𝓘(ℝ, E) ∞ Γ G :=
  ⟨fun _ ↦ contMDiff_mul_left (G := G) (I := 𝓘(ℝ, E)) (n := ∞)⟩

/-- Every manifold modelled on a finite-dimensional real normed space is locally compact. -/
theorem locallyCompactSpace_of_chartedSpace {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] : LocallyCompactSpace M :=
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  ChartedSpace.locallyCompactSpace E M

/-- In a Hausdorff topological group `G`, every discrete subgroup `Γ : Subgroup G` is closed. -/
theorem isClosed_discrete_subgroup {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    IsClosed (Γ : Set G) := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1U : (1 : G) ∈ U := by
    have h1 : (1 : Γ) ∈ (Subtype.val : Γ → G) ⁻¹' U := by simp [hU_eq]
    simpa using h1
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, h1V₁, h1V₂, hVV⟩ :=
    isOpen_prod_iff.mp (hU_open.preimage ((continuous_fst.inv).mul continuous_snd)) 1 1
      (by simpa using h1U)
  set V : Set G := V₁ ∩ V₂
  have hxV_open : IsOpen ((x * ·) '' V) :=
    (Homeomorph.mulLeft x).isOpenMap V (hV₁_open.inter hV₂_open)
  have hxxV : x ∈ (x * ·) '' V := ⟨1, ⟨h1V₁, h1V₂⟩, mul_one x⟩
  obtain ⟨g₁, hg₁V, hg₁Γ⟩ := mem_closure_iff.mp hx ((x * ·) '' V) hxV_open hxxV
  by_contra hxΓ
  obtain ⟨g₂, ⟨hg₂V, hg₂_ne⟩, hg₂Γ⟩ := mem_closure_iff.mp hx _
    (hxV_open.inter isClosed_singleton.isOpen_compl) ⟨hxxV, fun h ↦ hxΓ (h ▸ hg₁Γ)⟩
  obtain ⟨v₁, hv₁, rfl⟩ := hg₁V; obtain ⟨v₂, hv₂, rfl⟩ := hg₂V
  let γ₁ : Γ := ⟨x * v₁, hg₁Γ⟩; let γ₂ : Γ := ⟨x * v₂, hg₂Γ⟩
  have hprod : ((γ₁⁻¹ * γ₂ : Γ) : G) ∈ U := by
    have hval : ((γ₁⁻¹ * γ₂ : Γ) : G) = v₁⁻¹ * v₂ := by
      change (x * v₁)⁻¹ * (x * v₂) = v₁⁻¹ * v₂; group
    rw [hval]; exact hVV (mk_mem_prod hv₁.1 hv₂.2)
  have hmem : γ₁⁻¹ * γ₂ ∈ ({(1 : Γ)} : Set Γ) := by rwa [← hU_eq]
  have heq : γ₁ = γ₂ := inv_mul_eq_one.mp (Set.mem_singleton_iff.mp hmem)
  exact hg₂_ne (Set.mem_singleton_iff.mpr (congrArg Subtype.val heq.symm))

/-- Left multiplication by a discrete subgroup `Γ` on a Hausdorff topological group `G` is
properly discontinuous. -/
theorem properlyDiscontinuousSMul_of_isTopologicalGroup {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ G where
  finite_disjoint_inter_image {K L} hK hL := by
    have hcomp_pre : IsCompact ((Subtype.val : Γ → G) ⁻¹' (L * K⁻¹)) :=
      (isClosed_discrete_subgroup Γ).isClosedEmbedding_subtypeVal.isCompact_preimage
        (hL.mul hK.inv)
    refine hcomp_pre.finite_of_discrete.subset fun γ ⟨y, ⟨k, hkK, hyk⟩, hyL⟩ ↦ ?_
    subst hyk; change (γ : G) ∈ L * K⁻¹
    rw [show (γ : G) = ((γ : G) * k) * k⁻¹ by group]
    exact mul_mem_mul hyL (inv_mem_inv.mpr hkK)

/-- Every discrete subgroup `Γ` of a Hausdorff smooth Lie group `G` is closed in `G`. -/
theorem isClosed_discrete_subgroup_lieGroup {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] : IsClosed (Γ : Set G) :=
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G); isClosed_discrete_subgroup Γ

/-- Left multiplication by a discrete subgroup `Γ` of a Hausdorff smooth Lie group `G` is
properly discontinuous. -/
theorem properlyDiscontinuousSMul_discrete_subgroup {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] : ProperlyDiscontinuousSMul Γ G :=
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  properlyDiscontinuousSMul_of_isTopologicalGroup Γ

/-- The discrete Lie group quotient `Γ \ G` is Hausdorff. -/
theorem t2Space_quotient_discrete {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    T2Space (MulAction.orbitRel.Quotient Γ G) :=
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  t2Space_of_properlyDiscontinuousSMul_of_t2Space

section LieGroupQuotient

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
  (Γ : Subgroup G) [DiscreteTopology Γ]

/-- Canonical charted-space structure on the discrete Lie group quotient `Γ \ G`. -/
scoped instance instChartedSpaceQuotientDiscrete :
    ChartedSpace E (MulAction.orbitRel.Quotient Γ G) :=
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  MulAction.instChartedSpaceQuotient

/-- Canonical smooth manifold structure on the discrete Lie group quotient `Γ \ G`. -/
scoped instance instIsManifoldQuotientDiscrete :
    IsManifold 𝓘(ℝ, E) ∞ (MulAction.orbitRel.Quotient Γ G) :=
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  TauCeti.instIsManifoldQuotient (I := 𝓘(ℝ, E)) (n := ∞) (G := Γ) (M := G)

/-- The canonical orbit projection `G → Γ \ G` for a discrete subgroup `Γ` is a smooth local
diffeomorphism. -/
theorem isLocalDiffeomorph_quotientMk_discrete :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Quotient.mk (MulAction.orbitRel Γ G)) :=
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E)) (n := ∞) (G := Γ) (M := G)

/-- Every smooth form on `G` invariant under left multiplication by `Γ` descends to `Γ \ G`. -/
def descendFormDiscrete {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (α : TauCeti.SmoothForm 𝓘(ℝ, E) G F k)
    (hα : ∀ γ : Γ, TauCeti.SmoothForm.mpullback (γ • ·) (contMDiff_const_smul γ) α = α) :
    TauCeti.SmoothForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) F k :=
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  TauCeti.SmoothForm.descend α hα

@[simp]
theorem mpullback_quotientMk_descendFormDiscrete {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E) G F k)
    (hα : ∀ γ : Γ, TauCeti.SmoothForm.mpullback (γ • ·) (contMDiff_const_smul γ) α = α) :
    TauCeti.SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel Γ G))
      (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff (descendFormDiscrete Γ α hα) = α := by
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  exact TauCeti.SmoothForm.mpullback_quotientMk_descend (I := 𝓘(ℝ, E)) (G := Γ) (α := α) (hα := hα)

theorem mpullback_quotientMk_discrete_injective {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} :
    Function.Injective (TauCeti.SmoothForm.mpullback (F := F) (k := k)
      (Quotient.mk (MulAction.orbitRel Γ G))
      (isLocalDiffeomorph_quotientMk_discrete (E := E) Γ).contMDiff) := by
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  exact TauCeti.SmoothForm.mpullback_quotientMk_injective (I := 𝓘(ℝ, E)) (G := Γ) (M := G)

theorem mextDerivₗ_descendFormDiscrete {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E) G F k)
    (hα : ∀ γ : Γ, TauCeti.SmoothForm.mpullback (γ • ·) (contMDiff_const_smul γ) α = α) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) k (descendFormDiscrete Γ α hα) =
      descendFormDiscrete Γ (TauCeti.mextDerivₗ 𝓘(ℝ, E) k α)
        (fun γ ↦ by rw [← TauCeti.SmoothForm.mextDerivₗ_mpullback, hα γ]) := by
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  exact TauCeti.SmoothForm.mextDerivₗ_descend (I := 𝓘(ℝ, E)) (G := Γ) (α := α) (hα := hα)

@[simp]
theorem isClosed_descendFormDiscrete_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E) G F k)
    (hα : ∀ γ : Γ, TauCeti.SmoothForm.mpullback (γ • ·) (contMDiff_const_smul γ) α = α) :
    (descendFormDiscrete Γ α hα).IsClosed ↔ α.IsClosed := by
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  exact TauCeti.SmoothForm.isClosed_descend_iff (I := 𝓘(ℝ, E)) (G := Γ) (α := α) (hα := hα)

/-- Every left-invariant smooth form on `G` is invariant under `Γ` and descends to `Γ \ G`. -/
def descendLeftInvariantForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {α : TauCeti.SmoothForm 𝓘(ℝ, E) G F k} (hα : α.IsLeftInvariant) :
    TauCeti.SmoothForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) F k :=
  descendFormDiscrete Γ α fun γ ↦ hα (γ : G)

@[simp]
theorem mpullback_quotientMk_descendLeftInvariantForm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {α : TauCeti.SmoothForm 𝓘(ℝ, E) G F k} (hα : α.IsLeftInvariant) :
    TauCeti.SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel Γ G))
      (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff (descendLeftInvariantForm Γ hα) = α :=
  mpullback_quotientMk_descendFormDiscrete Γ α _

theorem descendLeftInvariantForm_apply_mfderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {α : TauCeti.SmoothForm 𝓘(ℝ, E) G F k} (hα : α.IsLeftInvariant)
    (x : G) (v : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    (descendLeftInvariantForm Γ hα).1 (Quotient.mk (MulAction.orbitRel Γ G) x)
        (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) x (v i)) =
      α.1 x v :=
  (TauCeti.SmoothForm.mpullback_apply _ _ _ x v).symm.trans
    (by rw [mpullback_quotientMk_descendLeftInvariantForm])

theorem mextDerivₗ_descendLeftInvariantForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {α : TauCeti.SmoothForm 𝓘(ℝ, E) G F k} (hα : α.IsLeftInvariant) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) k (descendLeftInvariantForm Γ hα) =
      descendLeftInvariantForm Γ hα.mextDerivₗ :=
  mextDerivₗ_descendFormDiscrete Γ α _

@[simp]
theorem isClosed_descendLeftInvariantForm_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {α : TauCeti.SmoothForm 𝓘(ℝ, E) G F k} (hα : α.IsLeftInvariant) :
    (descendLeftInvariantForm Γ hα).IsClosed ↔ α.IsClosed :=
  isClosed_descendFormDiscrete_iff Γ α _

@[simp]
theorem isSymplectic_descendLeftInvariantForm_iff {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) G}
    (hσ : σ.IsLeftInvariant) :
    TauCeti.SmoothTwoForm.IsSymplectic (descendLeftInvariantForm Γ hσ) ↔ σ.IsSymplectic := by
  let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
  have _ := continuousConstSMul_subgroup Γ
  have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
  have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
  exact TauCeti.SmoothTwoForm.isSymplectic_descend_iff (I := 𝓘(ℝ, E)) (G := Γ) (σ := σ) (hσ := _)

end LieGroupQuotient

end DiscreteQuotient

/-! ### 2. Left-Invariant Almost Complex Structures, Integrability, and Quotient Descent -/

section LeftInvariantComplex

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- A smooth almost complex structure `J_G` on a Lie group `G` is *left-invariant* if every left
translation differential `d(L_g)_x` commutes with `J_G`. -/
def IsLeftInvariantAlmostComplex (J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G) : Prop :=
  ∀ (g x : G) (v : TangentSpace 𝓘(ℝ, E) x),
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x (J_G x v) =
      J_G (g * x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x v)

omit [FiniteDimensional ℝ E] in
theorem isLeftInvariantAlmostComplex_def (J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G) :
    IsLeftInvariantAlmostComplex J_G =
      ∀ (g x : G) (v : TangentSpace 𝓘(ℝ, E) x),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x (J_G x v) =
          J_G (g * x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x v) := rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem isLeftInvariantAlmostComplex_iff {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G} :
    IsLeftInvariantAlmostComplex J_G ↔
      ∀ (g x : G) (v : TangentSpace 𝓘(ℝ, E) x),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x (J_G x v) =
          J_G (g * x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x v) := Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- A left-invariant almost complex structure `J_G` maps left-invariant vector fields to
left-invariant vector fields according to its value at `1 : G`. -/
theorem IsLeftInvariantAlmostComplex.apply_mulInvariantVectorField
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G) (X : GroupLieAlgebra 𝓘(ℝ, E) G) (x : G) :
    J_G x (mulInvariantVectorField X x) =
      mulInvariantVectorField (J_G.toEndomorphism 1 X) x := by
  have hcast : ∀ (y : G), y = x →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1 (J_G 1 X) =
        J_G y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1 X) →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1 (J_G 1 X) =
        J_G x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1 X) := by
    rintro _ rfl h; exact h
  exact (hcast (x * 1) (mul_one x) (hJG x 1 X)).symm

omit [FiniteDimensional ℝ E] in
theorem IsLeftInvariantAlmostComplex.mfderiv_inv_mul_apply
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G) (x : G) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x (J_G x v) =
      J_G 1 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x v) := by
  obtain ⟨X, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  rw [hJG.apply_mulInvariantVectorField, TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

private theorem contMDiff_leftInvariantEndomorphism
    (J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : G ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : G ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1).comp
          ((LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] E from J₀)).comp
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x)))) := by
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace 𝓘(ℝ, E))
    (W := TangentSpace 𝓘(ℝ, E)) (fun x : G ↦
      (show TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x from
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1).comp
          ((LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] E from J₀)).comp
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x))))).mpr fun s hs ↦ ?_
  let term (i : Fin (Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))) (x : G) :
      TangentSpace 𝓘(ℝ, E) x :=
    ((TauCeti.leftInvariantOneForm (b.coord i)).1 x ![s x]) • mulInvariantVectorField (J₀ (b i)) x
  have hterm (i) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : G ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) x (term i x)) := by
    have hint_eq : TauCeti.RoughForm.interior s (TauCeti.leftInvariantOneForm (b.coord i)).1 =
        TauCeti.RoughForm.ofFunction 𝓘(ℝ, E)
          (fun x : G ↦ (TauCeti.leftInvariantOneForm (b.coord i)).1 x ![s x]) := by
      funext x; ext v
      rw [TauCeti.RoughForm.interior_apply, TauCeti.RoughForm.ofFunction_apply]
      congr 1; funext j; fin_cases j; rfl
    have hcoef := TauCeti.isSmoothForm_ofFunction_iff.mp
      (hint_eq ▸ (TauCeti.leftInvariantOneForm (b.coord i)).isSmoothForm.interior hs)
    exact hcoef.smul_section (contMDiff_mulInvariantVectorField_infty (J₀ (b i)))
  have hsum_smooth : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : G ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) x (∑ i, term i x)) := by
    simpa only [Finset.sum_apply] using
      ContMDiff.sum_section (s := Finset.univ) fun i _ ↦ hterm i
  refine hsum_smooth.congr fun x ↦ ?_
  congr 1
  let v₀ : GroupLieAlgebra 𝓘(ℝ, E) G := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x (s x)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1 (J₀ v₀) = ∑ i, term i x
  conv_lhs => rw [← b.sum_repr v₀]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  dsimp only [term]
  rw [TauCeti.leftInvariantOneForm_apply]
  rfl

/-- Construct the unique left-invariant smooth almost complex structure on `G` extending an
almost complex endomorphism `J₀` (`J₀ ∘ₗ J₀ = -id`) of `GroupLieAlgebra 𝓘(ℝ, E) G`. -/
def leftInvariantAlmostComplex (J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hJ₀ : J₀ ∘ₗ J₀ = -LinearMap.id) : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G where
  toEndomorphism :=
    ⟨fun x ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1).comp
      ((LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] E from J₀)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x)),
      by exact contMDiff_leftInvariantEndomorphism J₀⟩
  square_neg x := by
    ext v
    obtain ⟨X, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    have hJJ : J₀ (J₀ X) = -X := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ₀ X
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1
        (J₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1
            (J₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x (mulInvariantVectorField X x)))))) =
      -mulInvariantVectorField X x
    rw [TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1
        (J₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x (mulInvariantVectorField (J₀ X) x))) =
      -mulInvariantVectorField X x
    rw [TauCeti.mfderiv_inv_mul_mulInvariantVectorField, hJJ]
    exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1).map_neg X

@[grind =]
theorem leftInvariantAlmostComplex_apply (J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hJ₀ : J₀ ∘ₗ J₀ = -LinearMap.id) (x : G) (v : TangentSpace 𝓘(ℝ, E) x) :
    leftInvariantAlmostComplex J₀ hJ₀ x v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1 (J₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x v)) := rfl

@[simp, grind =]
theorem leftInvariantAlmostComplex_mulInvariantVectorField
    (J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (hJ₀ : J₀ ∘ₗ J₀ = -LinearMap.id)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (x : G) :
    leftInvariantAlmostComplex J₀ hJ₀ x (mulInvariantVectorField X x) =
      mulInvariantVectorField (J₀ X) x := by
  rw [leftInvariantAlmostComplex_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]; rfl

@[simp, grind =]
theorem leftInvariantAlmostComplex_one (J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hJ₀ : J₀ ∘ₗ J₀ = -LinearMap.id) (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    leftInvariantAlmostComplex J₀ hJ₀ 1 X = J₀ X := by
  simpa only [mulInvariantVectorField_one] using
    leftInvariantAlmostComplex_mulInvariantVectorField J₀ hJ₀ X 1

@[simp]
theorem leftInvariantAlmostComplex_toEndomorphism_one
    (J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (hJ₀ : J₀ ∘ₗ J₀ = -LinearMap.id) :
    ((leftInvariantAlmostComplex J₀ hJ₀).toEndomorphism 1).toLinearMap = J₀ := by
  ext X; exact leftInvariantAlmostComplex_one J₀ hJ₀ X

theorem isLeftInvariantAlmostComplex_leftInvariantAlmostComplex
    (J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (hJ₀ : J₀ ∘ₗ J₀ = -LinearMap.id) :
    IsLeftInvariantAlmostComplex (leftInvariantAlmostComplex J₀ hJ₀) := by
  intro g x v
  obtain ⟨X, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  rw [leftInvariantAlmostComplex_mulInvariantVectorField,
    mfderiv_mul_left_mulInvariantVectorField, mfderiv_mul_left_mulInvariantVectorField,
    leftInvariantAlmostComplex_mulInvariantVectorField]

private lemma mlieBracket_mulInvariant (g : G) (A B : GroupLieAlgebra 𝓘(ℝ, E) G) :
    mlieBracket 𝓘(ℝ, E) (mulInvariantVectorField A) (mulInvariantVectorField B) g =
      mulInvariantVectorField ⁅A, B⁆ g := by
  rw [GroupLieAlgebra.bracket_def, ← mulInvariantVector_mlieBracket, mulInvariantVectorField_one]

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
private lemma mulInvariantVectorField_map_sub (A B : GroupLieAlgebra 𝓘(ℝ, E) G) (g : G) :
    mulInvariantVectorField (A - B) g =
      mulInvariantVectorField A g - mulInvariantVectorField B g :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1).map_sub A B

/-- On left-invariant vector fields, the Nijenhuis tensor of a left-invariant almost complex
structure `J_G` is the left-invariant vector field of `LinearMap.nijenhuisTorsion` at `1 : G`. -/
theorem IsLeftInvariantAlmostComplex.nijenhuis_mulInvariantVectorField
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G) (g : G) (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    J_G.nijenhuis g (mulInvariantVectorField X g) (mulInvariantVectorField Y g) =
      mulInvariantVectorField
        (LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
          (J_G.toEndomorphism 1).toLinearMap X Y) g := by
  let J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := (J_G.toEndomorphism 1).toLinearMap
  have hJ₀_sq : J₀ ∘ₗ J₀ = -LinearMap.id := by ext Z; exact J_G.apply_apply 1 Z
  have hX : MDiffAt (T% (mulInvariantVectorField X)) g :=
    (contMDiff_mulInvariantVectorField_infty X).mdifferentiable (by simp) g
  have hY : MDiffAt (T% (mulInvariantVectorField Y)) g :=
    (contMDiff_mulInvariantVectorField_infty Y).mdifferentiable (by simp) g
  have hJV (Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
      (fun y : G ↦ J_G y (mulInvariantVectorField Z y)) = mulInvariantVectorField (J₀ Z) :=
    funext fun y ↦ hJG.apply_mulInvariantVectorField Z y
  rw [J_G.nijenhuis_apply hX hY, hJV X, hJV Y, mlieBracket_mulInvariant, mlieBracket_mulInvariant,
    mlieBracket_mulInvariant, mlieBracket_mulInvariant, hJG.apply_mulInvariantVectorField,
    hJG.apply_mulInvariantVectorField, LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hJ₀_sq]
  change _ = mulInvariantVectorField (⁅J₀ X, J₀ Y⁆ - J₀ ⁅J₀ X, Y⁆ - J₀ ⁅X, J₀ Y⁆ - ⁅X, Y⁆) g
  simp only [mulInvariantVectorField_map_sub]; abel

/-- **Nijenhuis integrability equivalence for left-invariant almost complex structures**:
a left-invariant smooth almost complex structure `J_G` on `G` has vanishing Nijenhuis tensor
(`J_G.nijenhuis = 0`) if and only if its value `J₀ = J_G 1` at the identity is an integrable
complex structure (`LinearMap.IsComplexLieStructure`) on the Lie algebra `𝔤 = T₁G`. -/
theorem IsLeftInvariantAlmostComplex.nijenhuis_eq_zero_iff_isComplexLieStructure
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G) :
    J_G.nijenhuis = 0 ↔
      LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
        (J_G.toEndomorphism 1).toLinearMap := by
  let J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := (J_G.toEndomorphism 1).toLinearMap
  have hJ₀_sq : J₀ ∘ₗ J₀ = -LinearMap.id := by ext Z; exact J_G.apply_apply 1 Z
  rw [LinearMap.isComplexLieStructure_iff, and_iff_right hJ₀_sq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext X Y
    have h1 : J_G.nijenhuis 1 (mulInvariantVectorField X 1) (mulInvariantVectorField Y 1) = 0 := by
      rw [h]; rfl
    rw [hJG.nijenhuis_mulInvariantVectorField, mulInvariantVectorField_one] at h1; exact h1
  · ext g v w
    obtain ⟨X, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    obtain ⟨Y, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
    rw [hJG.nijenhuis_mulInvariantVectorField, h, LinearMap.zero_apply, LinearMap.zero_apply,
      congrFun mulInvariantVectorField_zero g]
    rfl

/-- Explicit Lie-bracket integrability equation `[X, Y] - [J₀ X, J₀ Y] + J₀ [J₀ X, Y] +
J₀ [X, J₀ Y] = 0` characterizing `J_G.nijenhuis = 0` for left-invariant `J_G`. -/
theorem IsLeftInvariantAlmostComplex.nijenhuis_eq_zero_iff_bracket_eq
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G) :
    J_G.nijenhuis = 0 ↔
      ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G,
        ⁅X, Y⁆ - ⁅J_G 1 X, J_G 1 Y⁆ + J_G 1 ⁅J_G 1 X, Y⁆ + J_G 1 ⁅X, J_G 1 Y⁆ = 0 := by
  let J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := (J_G.toEndomorphism 1).toLinearMap
  have hJ₀_sq : J₀ ∘ₗ J₀ = -LinearMap.id := by ext Z; exact J_G.apply_apply 1 Z
  rw [hJG.nijenhuis_eq_zero_iff_isComplexLieStructure, LinearMap.isComplexLieStructure_iff,
    and_iff_right hJ₀_sq, LinearMap.ext_iff₂]
  refine forall₂_congr fun X Y ↦ ?_
  rw [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hJ₀_sq]
  change ⁅J_G 1 X, J_G 1 Y⁆ - J_G 1 ⁅J_G 1 X, Y⁆ - J_G 1 ⁅X, J_G 1 Y⁆ - ⁅X, Y⁆ = 0 ↔ _
  constructor <;> intro h <;> rw [← neg_eq_zero.mpr h] <;> abel

@[simp]
theorem nijenhuis_leftInvariantAlmostComplex_eq_zero_iff
    (J₀ : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (hJ₀ : J₀ ∘ₗ J₀ = -LinearMap.id) :
    (leftInvariantAlmostComplex J₀ hJ₀).nijenhuis = 0 ↔
      LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) J₀ := by
  rw [(isLeftInvariantAlmostComplex_leftInvariantAlmostComplex J₀ hJ₀)
    |>.nijenhuis_eq_zero_iff_isComplexLieStructure,
    leftInvariantAlmostComplex_toEndomorphism_one]

section QuotientDescent

variable [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ]

/-- Every left-invariant smooth almost complex structure `J_G` on `G` is compatible with the
deck group `Γ` and therefore descends to a smooth almost complex structure on `Γ \ G`. -/
def IsLeftInvariantAlmostComplex.descendQuotient
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G) :
    TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) :=
  TauCeti.SmoothAlmostComplexStructure.descend
    (isLocalDiffeomorph_quotientMk_discrete Γ) Quotient.mk_surjective J_G
    fun {x x'} v v' hq hvv' ↦ by
      obtain ⟨γ, rfl⟩ := Quotient.exact hq.symm
      exact TauCeti.SmoothAlmostComplexStructure.mfderiv_apply_eq_of_deck J_G
        (((isLocalDiffeomorph_quotientMk_discrete Γ) ((γ : G) * x)).isInvertible_mfderiv
          (by simp)).injective
        rfl ((contMDiff_mul_left (G := G) (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt (by simp))
        (funext fun y ↦ Quotient.sound ⟨γ, rfl⟩) (hJG (γ : G) x) v v' hvv'

@[simp]
theorem IsLeftInvariantAlmostComplex.descendQuotient_apply_mfderiv
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G) (x : G) (v : TangentSpace 𝓘(ℝ, E) x) :
    hJG.descendQuotient Γ (Quotient.mk (MulAction.orbitRel Γ G) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) x (J_G x v) :=
  TauCeti.SmoothAlmostComplexStructure.descend_apply_mfderiv _ _ _ _ x v

/-- Uniqueness characterization of `IsLeftInvariantAlmostComplex.descendQuotient`. -/
theorem IsLeftInvariantAlmostComplex.eq_descendQuotient_iff
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (K : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G)) :
    K = hJG.descendQuotient Γ ↔
      ∀ (x : G) (v : TangentSpace 𝓘(ℝ, E) x),
        K (Quotient.mk (MulAction.orbitRel Γ G) x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) x v) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) x (J_G x v) :=
  TauCeti.SmoothAlmostComplexStructure.eq_descend_iff _ _ _ _ K

theorem IsLeftInvariantAlmostComplex.tames_descendQuotient_iff
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G)) :
    σ.Tames (hJG.descendQuotient Γ) ↔
      TauCeti.SmoothTwoForm.Tames
        (TauCeti.SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel Γ G))
          (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff σ) J_G :=
  TauCeti.SmoothAlmostComplexStructure.tames_descend_iff _ _ _ _ σ

theorem IsLeftInvariantAlmostComplex.compatible_descendQuotient_iff
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G)) :
    σ.Compatible (hJG.descendQuotient Γ) ↔
      TauCeti.SmoothTwoForm.Compatible
        (TauCeti.SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel Γ G))
          (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff σ) J_G :=
  TauCeti.SmoothAlmostComplexStructure.compatible_descend_iff _ _ _ _ σ

end QuotientDescent

end LeftInvariantComplex

end Papers.arxiv_2410_04791

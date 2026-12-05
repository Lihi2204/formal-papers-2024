module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Homogeneous Cones and Ishi Matrix Realizations

This module defines the foundational cone and matrix-realization objects for the formalization
of Nakashima's paper on homogeneous cones whose basic relative invariant has maximal degree
(arXiv:2405.09089v1, Section 2), using standard Lean axioms only:

1. Abstract open regular convex cones, automorphism groups, homogeneous cones, irreducible
   homogeneous cones, dual cones, symmetric cones, and their invariance under linear
   isomorphisms.
2. Ishi matrix realizations (`IshiSystem r`) satisfying conditions (V1)–(V3), their ambient
   symmetric block-matrix spaces, positive definite cones, and lower triangular matrix groups.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

/-! ### Section 1: Abstract Cones on a Real Vector Space -/

section AbstractCones

variable {V W : Type*}

/-- A subset `Ω` of a real vector space contains no entire affine line. -/
def ContainsNoLine [AddCommGroup V] [Module ℝ V] (Ω : Set V) : Prop :=
  ∀ x v : V, (∀ t : ℝ, x + t • v ∈ Ω) → v = 0

/-- Unfolding lemma for `ContainsNoLine`. -/
theorem containsNoLine_iff [AddCommGroup V] [Module ℝ V] {Ω : Set V} :
    ContainsNoLine Ω ↔ ∀ x v : V, (∀ t : ℝ, x + t • v ∈ Ω) → v = 0 := by
  rfl

/-- An open, nonempty, convex, positively homogeneous cone containing no entire line. -/
def IsOpenRegularConvexCone [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (Ω : Set V) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧
    (∀ c : ℝ, 0 < c → ∀ x ∈ Ω, c • x ∈ Ω) ∧ ContainsNoLine Ω

/-- Unfolding lemma for `IsOpenRegularConvexCone`. -/
theorem isOpenRegularConvexCone_iff [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {Ω : Set V} :
    IsOpenRegularConvexCone Ω ↔
      IsOpen Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧
        (∀ c : ℝ, 0 < c → ∀ x ∈ Ω, c • x ∈ Ω) ∧ ContainsNoLine Ω := by
  rfl

/-- An open regular convex cone is closed under addition. -/
theorem IsOpenRegularConvexCone.add_mem [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {Ω : Set V} (hΩ : IsOpenRegularConvexCone Ω) {x y : V} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    x + y ∈ Ω := by
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Ω :=
    hΩ.2.2.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 := hΩ.2.2.2.1 2 (by norm_num) _ hmid
  simpa [smul_add, smul_smul] using h2

/-- The linear automorphism group `GL(Ω) = {g ∈ GL(V) | g(Ω) = Ω}` of a subset `Ω ⊆ V`. -/
def coneAutGroup [AddCommGroup V] [Module ℝ V] (Ω : Set V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {g : V ≃ₗ[ℝ] V | g '' Ω = Ω}
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change (g₁ * g₂) '' Ω = Ω
    have hcomp : ((g₁ * g₂ : V ≃ₗ[ℝ] V) : V → V) = (g₁ : V → V) ∘ (g₂ : V → V) := rfl
    rw [hcomp, Set.image_comp, h₂, h₁]
  one_mem' := by
    change (1 : V ≃ₗ[ℝ] V) '' Ω = Ω
    simp
  inv_mem' {g} hg := by
    change g.symm '' Ω = Ω
    have hg' : g '' Ω = Ω := hg
    conv_lhs => rw [← hg']
    rw [← Set.image_comp]
    have hcomp : (g.symm : V → V) ∘ (g : V → V) = id := by
      ext x; exact g.symm_apply_apply x
    rw [hcomp, Set.image_id]

/-- Membership characterization for `coneAutGroup`. -/
@[simp]
theorem mem_coneAutGroup_iff [AddCommGroup V] [Module ℝ V] {Ω : Set V} {g : V ≃ₗ[ℝ] V} :
    g ∈ coneAutGroup Ω ↔ g '' Ω = Ω := by
  rfl

/-- An open regular convex cone whose linear automorphism group acts transitively on it. -/
def IsHomogeneousCone [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (Ω : Set V) : Prop :=
  IsOpenRegularConvexCone Ω ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ∃ g ∈ coneAutGroup Ω, g x = y

/-- Unfolding lemma for `IsHomogeneousCone`. -/
theorem isHomogeneousCone_iff [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {Ω : Set V} :
    IsHomogeneousCone Ω ↔
      IsOpenRegularConvexCone Ω ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ∃ g ∈ coneAutGroup Ω, g x = y := by
  rfl

/-- An irreducible homogeneous cone admits no nontrivial direct-sum decomposition into
homogeneous cones. -/
def IsIrreducibleHomogeneousCone [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (Ω : Set V) : Prop :=
  IsHomogeneousCone Ω ∧
    ¬ ∃ (V₁ V₂ : Submodule ℝ V) (Ω₁ : Set V₁) (Ω₂ : Set V₂),
      V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ IsCompl V₁ V₂ ∧
      IsHomogeneousCone Ω₁ ∧ IsHomogeneousCone Ω₂ ∧
      Ω = {x | ∃ (x₁ : V₁) (x₂ : V₂), x₁ ∈ Ω₁ ∧ x₂ ∈ Ω₂ ∧ (x₁ : V) + (x₂ : V) = x}

/-- Unfolding lemma for `IsIrreducibleHomogeneousCone`. -/
theorem isIrreducibleHomogeneousCone_iff [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {Ω : Set V} :
    IsIrreducibleHomogeneousCone Ω ↔
      IsHomogeneousCone Ω ∧
        ¬ ∃ (V₁ V₂ : Submodule ℝ V) (Ω₁ : Set V₁) (Ω₂ : Set V₂),
          V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ IsCompl V₁ V₂ ∧
          IsHomogeneousCone Ω₁ ∧ IsHomogeneousCone Ω₂ ∧
          Ω = {x | ∃ (x₁ : V₁) (x₂ : V₂), x₁ ∈ Ω₁ ∧ x₂ ∈ Ω₂ ∧ (x₁ : V) + (x₂ : V) = x} := by
  rfl

/-- The open dual cone `Ω* = {y ∈ V | ∀ x ∈ closure Ω \ {0}, B x y > 0}` with respect to a
bilinear form `B`. -/
def dualCone [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Ω : Set V) : Set V :=
  {y | ∀ x ∈ closure Ω, x ≠ 0 → 0 < B x y}

/-- Membership characterization for `dualCone`. -/
@[simp]
theorem mem_dualCone_iff [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Ω : Set V} {y : V} :
    y ∈ dualCone B Ω ↔ ∀ x ∈ closure Ω, x ≠ 0 → 0 < B x y := by
  rfl

/-- Predicate that a bilinear form `B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` is symmetric and positive definite. -/
def IsInnerProductBilin [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y, B x y = B y x) ∧ (∀ x, 0 ≤ B x x) ∧ (∀ x, B x x = 0 → x = 0)

/-- Unfolding lemma for `IsInnerProductBilin`. -/
theorem isInnerProductBilin_iff [AddCommGroup V] [Module ℝ V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} :
    IsInnerProductBilin B ↔
      (∀ x y, B x y = B y x) ∧ (∀ x, 0 ≤ B x x) ∧ (∀ x, B x x = 0 → x = 0) := by
  rfl

/-- A symmetric cone is a homogeneous cone that is self-dual with respect to some inner product
bilinear form. -/
def IsSymmetricCone [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (Ω : Set V) : Prop :=
  IsHomogeneousCone Ω ∧ ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, IsInnerProductBilin B ∧ dualCone B Ω = Ω

/-- Unfolding lemma for `IsSymmetricCone`. -/
theorem isSymmetricCone_iff [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {Ω : Set V} :
    IsSymmetricCone Ω ↔
      IsHomogeneousCone Ω ∧ ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, IsInnerProductBilin B ∧ dualCone B Ω = Ω := by
  rfl

private def linearEquivHomeomorph
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] W) : V ≃ₜ W where
  toEquiv := e.toEquiv
  continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional

/-- Open regular convex cones are preserved by linear isomorphisms between finite-dimensional
real topological vector spaces. -/
theorem IsOpenRegularConvexCone.of_linearEquiv
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    {Ω : Set V} (hΩ : IsOpenRegularConvexCone Ω) (e : V ≃ₗ[ℝ] W) :
    IsOpenRegularConvexCone (e '' Ω) := by
  let h : V ≃ₜ W := linearEquivHomeomorph e
  refine ⟨?_, hΩ.2.1.image e, hΩ.2.2.1.linear_image e.toLinearMap, ?_, ?_⟩
  · exact h.isOpenMap Ω hΩ.1
  · rintro c hc _ ⟨x, hx, rfl⟩
    exact ⟨c • x, hΩ.2.2.2.1 c hc x hx, map_smul e c x⟩
  · intro y w hline
    have hline' : ∀ t : ℝ, e.symm y + t • e.symm w ∈ Ω := by
      intro t
      obtain ⟨z, hz, hze⟩ := hline t
      have hEq : e.symm y + t • e.symm w = z := by
        apply e.injective
        simp [map_add, map_smul, hze]
      rwa [hEq]
    have hw : e.symm w = 0 := hΩ.2.2.2.2 (e.symm y) (e.symm w) hline'
    simpa using congrArg e hw

/-- Homogeneous cones are preserved by linear isomorphisms between finite-dimensional real
topological vector spaces. -/
theorem IsHomogeneousCone.of_linearEquiv
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    {Ω : Set V} (hΩ : IsHomogeneousCone Ω) (e : V ≃ₗ[ℝ] W) :
    IsHomogeneousCone (e '' Ω) := by
  refine ⟨hΩ.1.of_linearEquiv e, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨g, hg, hgx⟩ := hΩ.2 x hx y hy
  refine ⟨(e.symm.trans g).trans e, ?_, by simp [hgx]⟩
  rw [mem_coneAutGroup_iff]
  ext z
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    have hgu : g u ∈ Ω := by rw [← hg]; exact ⟨u, hu, rfl⟩
    exact ⟨g u, hgu, by simp⟩
  · rintro ⟨u, hu, rfl⟩
    have hgu : g.symm u ∈ Ω := by
      have hg' : g.symm ∈ coneAutGroup Ω := (coneAutGroup Ω).inv_mem hg
      rw [mem_coneAutGroup_iff] at hg'
      rw [← hg']
      exact ⟨u, hu, rfl⟩
    exact ⟨e (g.symm u), ⟨g.symm u, hgu, rfl⟩, by simp⟩

/-- Irreducible homogeneous cones are preserved by linear isomorphisms between
finite-dimensional real topological vector spaces. -/
theorem IsIrreducibleHomogeneousCone.of_linearEquiv
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    {Ω : Set V} (hΩ : IsIrreducibleHomogeneousCone Ω) (e : V ≃ₗ[ℝ] W) :
    IsIrreducibleHomogeneousCone (e '' Ω) := by
  refine ⟨hΩ.1.of_linearEquiv e, ?_⟩
  rintro ⟨W₁, W₂, Ω₁, Ω₂, hW₁, hW₂, hcompl, hΩ₁, hΩ₂, hEq⟩
  let V₁ : Submodule ℝ V := W₁.map e.symm.toLinearMap
  let V₂ : Submodule ℝ V := W₂.map e.symm.toLinearMap
  let e₁ : W₁ ≃ₗ[ℝ] V₁ := e.symm.submoduleMap W₁
  let e₂ : W₂ ≃ₗ[ℝ] V₂ := e.symm.submoduleMap W₂
  apply hΩ.2
  refine ⟨V₁, V₂, e₁ '' Ω₁, e₂ '' Ω₂, ?_, ?_, ?_,
    hΩ₁.of_linearEquiv e₁, hΩ₂.of_linearEquiv e₂, ?_⟩
  · intro hbot
    apply hW₁
    ext w
    simp only [Submodule.mem_bot]
    constructor
    · intro hw
      have : e.symm w ∈ V₁ := ⟨w, hw, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      simpa using congrArg e this
    · rintro rfl; exact W₁.zero_mem
  · intro hbot
    apply hW₂
    ext w
    simp only [Submodule.mem_bot]
    constructor
    · intro hw
      have : e.symm w ∈ V₂ := ⟨w, hw, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      simpa using congrArg e this
    · rintro rfl; exact W₂.zero_mem
  · refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot, V₁, V₂, Submodule.mem_map]
      constructor
      · rintro ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩
        have hw : w₁ = w₂ := e.symm.injective (h1.trans h2.symm)
        have hmem : w₁ ∈ W₁ ⊓ W₂ := ⟨hw₁, hw ▸ hw₂⟩
        rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
        rw [← h1, hmem, map_zero]
      · rintro rfl
        exact ⟨⟨0, W₁.zero_mem, map_zero _⟩, ⟨0, W₂.zero_mem, map_zero _⟩⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have htop : e v ∈ W₁ ⊔ W₂ := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp htop
      rw [Submodule.mem_sup]
      refine ⟨e.symm w₁, ⟨w₁, hw₁, rfl⟩, e.symm w₂, ⟨w₂, hw₂, rfl⟩, ?_⟩
      rw [← map_add, hsum, e.symm_apply_apply]
  · ext x
    constructor
    · intro hx
      have hex : e x ∈ e '' Ω := ⟨x, hx, rfl⟩
      rw [hEq] at hex
      obtain ⟨w₁, w₂, hw₁, hw₂, hsum⟩ := hex
      refine ⟨e₁ w₁, e₂ w₂, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, rfl⟩, ?_⟩
      change e.symm (w₁ : W) + e.symm (w₂ : W) = x
      rw [← map_add, hsum, e.symm_apply_apply]
    · rintro ⟨_, _, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, rfl⟩, hsum⟩
      have hex : e x ∈ e '' Ω := by
        rw [hEq]
        refine ⟨w₁, w₂, hw₁, hw₂, ?_⟩
        have hsum' : e.symm (w₁ : W) + e.symm (w₂ : W) = x := hsum
        rw [← hsum', map_add, e.apply_symm_apply, e.apply_symm_apply]
      obtain ⟨y, hy, hyx⟩ := hex
      rwa [e.injective hyx] at hy

/-- Symmetric cones are preserved by linear isomorphisms between finite-dimensional real
topological vector spaces. -/
theorem IsSymmetricCone.of_linearEquiv
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    {Ω : Set V} (hΩ : IsSymmetricCone Ω) (e : V ≃ₗ[ℝ] W) :
    IsSymmetricCone (e '' Ω) := by
  obtain ⟨hHom, B, hB, hdual⟩ := hΩ
  let h : V ≃ₜ W := linearEquivHomeomorph e
  let B' : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun w₁ w₂ => B (e.symm w₁) (e.symm w₂))
      (fun w₁ w₂ w₃ => by simp [map_add])
      (fun c w₁ w₂ => by simp [map_smul])
      (fun w₁ w₂ w₃ => by simp [map_add])
      (fun c w₁ w₂ => by simp [map_smul])
  refine ⟨hHom.of_linearEquiv e, B', ?_, ?_⟩
  · refine ⟨fun w₁ w₂ => hB.1 (e.symm w₁) (e.symm w₂), fun w => hB.2.1 (e.symm w), ?_⟩
    intro w hw
    have h0 : e.symm w = 0 := hB.2.2 (e.symm w) hw
    simpa using congrArg e h0
  · ext w
    simp only [mem_dualCone_iff, B', LinearMap.mk₂_apply]
    have hcl : closure (e '' Ω) = e '' closure Ω := by
      change closure (h '' Ω) = h '' closure Ω
      exact (h.image_closure Ω).symm
    constructor
    · intro hw
      have hmem : e.symm w ∈ dualCone B Ω := by
        intro x hx hx0
        have hex : e x ∈ closure (e '' Ω) := by rw [hcl]; exact ⟨x, hx, rfl⟩
        have hex0 : e x ≠ 0 := fun h0 => hx0 (by simpa using congrArg e.symm h0)
        simpa using hw (e x) hex hex0
      rw [hdual] at hmem
      exact ⟨e.symm w, hmem, e.apply_symm_apply w⟩
    · rintro ⟨x, hx, rfl⟩ y hy hy0
      rw [hcl] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hz0 : z ≠ 0 := fun h0 => hy0 (by simp [h0])
      rw [← hdual] at hx
      simpa using hx z hz hz0

end AbstractCones

/-! ### Section 2: Ishi Matrix Realization -/

/-- An Ishi system of rank `r` consists of positive block sizes `n : Fin r → ℕ` and subspaces
`space k j hjk ⊆ Mat(n_k, n_j; ℝ)` (`j < k`) satisfying conditions (V1), (V2), (V3). -/
structure IshiSystem (r : ℕ) where
  /-- Sizes of the diagonal blocks. -/
  n : Fin r → ℕ
  /-- Every block size is strictly positive. -/
  hn : ∀ i, 0 < n i
  /-- Off-diagonal matrix subspaces `V_{kj}` for `j < k`. -/
  space : ∀ (k j : Fin r), j < k → Submodule ℝ (Matrix (Fin (n k)) (Fin (n j)) ℝ)
  /-- Condition (V1): `X_{kj} * X_{ji} ∈ V_{ki}` for `i < j < k`. -/
  v1 : ∀ {i j k : Fin r} (hij : i < j) (hjk : j < k) {X Y},
    X ∈ space k j hjk → Y ∈ space j i hij → X * Y ∈ space k i (hij.trans hjk)
  /-- Condition (V2): `X_{ki} * X_{ji}ᵀ ∈ V_{kj}` for `i < j < k`. -/
  v2 : ∀ {i j k : Fin r} (hij : i < j) (hjk : j < k) {X Y},
    X ∈ space k i (hij.trans hjk) → Y ∈ space j i hij → X * Yᵀ ∈ space k j hjk
  /-- Condition (V3): `X_{kj} * X_{kj}ᵀ ∈ ℝ · I_{n_k}` for `j < k`. -/
  v3 : ∀ {j k : Fin r} (hjk : j < k) {X},
    X ∈ space k j hjk → ∃ c : ℝ, X * Xᵀ = c • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ)

/-- Block-matrix index type for a matrix associated with `S`. -/
abbrev IshiSystem.BlockIdx {r : ℕ} (S : IshiSystem r) : Type :=
  Σ i : Fin r, Fin (S.n i)

/-- Pairs `(k, j)` with `j < k` indexing strictly lower-triangular blocks. -/
abbrev IshiSystem.OffDiagIdx (r : ℕ) : Type :=
  {p : Fin r × Fin r // p.2 < p.1}

/-- Extract the `(k, j)` block of a block matrix on `S.BlockIdx`. -/
def blockMat {r : ℕ} {S : IshiSystem r} (M : Matrix S.BlockIdx S.BlockIdx ℝ) (k j : Fin r) :
    Matrix (Fin (S.n k)) (Fin (S.n j)) ℝ :=
  fun a b => M ⟨k, a⟩ ⟨j, b⟩

/-- Entry evaluation of `blockMat`. -/
@[simp]
theorem blockMat_apply {r : ℕ} {S : IshiSystem r} (M : Matrix S.BlockIdx S.BlockIdx ℝ)
    (k j : Fin r) (a : Fin (S.n k)) (b : Fin (S.n j)) :
    blockMat M k j a b = M ⟨k, a⟩ ⟨j, b⟩ := by
  rfl

/-- Extensionality for block matrices via `blockMat`. -/
theorem matrix_ext_blockMat {r : ℕ} {S : IshiSystem r} {M N : Matrix S.BlockIdx S.BlockIdx ℝ}
    (h : ∀ k j, blockMat M k j = blockMat N k j) : M = N := by
  ext ⟨k, a⟩ ⟨j, b⟩
  exact congrFun (congrFun (h k j) a) b

@[simp]
theorem blockMat_zero {r : ℕ} {S : IshiSystem r} (k j : Fin r) :
    blockMat (0 : Matrix S.BlockIdx S.BlockIdx ℝ) k j = 0 := by
  rfl

@[simp]
theorem blockMat_one_diag {r : ℕ} {S : IshiSystem r} (i : Fin r) :
    blockMat (1 : Matrix S.BlockIdx S.BlockIdx ℝ) i i = 1 := by
  ext a b
  simp [Matrix.one_apply]

@[simp]
theorem blockMat_one_of_ne {r : ℕ} {S : IshiSystem r} {k j : Fin r} (h : k ≠ j) :
    blockMat (1 : Matrix S.BlockIdx S.BlockIdx ℝ) k j = 0 := by
  ext a b
  simp [h]

@[simp]
theorem blockMat_add {r : ℕ} {S : IshiSystem r} (M N : Matrix S.BlockIdx S.BlockIdx ℝ)
    (k j : Fin r) :
    blockMat (M + N) k j = blockMat M k j + blockMat N k j := by
  rfl

@[simp]
theorem blockMat_sub {r : ℕ} {S : IshiSystem r} (M N : Matrix S.BlockIdx S.BlockIdx ℝ)
    (k j : Fin r) :
    blockMat (M - N) k j = blockMat M k j - blockMat N k j := by
  rfl

@[simp]
theorem blockMat_neg {r : ℕ} {S : IshiSystem r} (M : Matrix S.BlockIdx S.BlockIdx ℝ)
    (k j : Fin r) :
    blockMat (-M) k j = -blockMat M k j := by
  rfl

@[simp]
theorem blockMat_smul {r : ℕ} {S : IshiSystem r} (c : ℝ) (M : Matrix S.BlockIdx S.BlockIdx ℝ)
    (k j : Fin r) :
    blockMat (c • M) k j = c • blockMat M k j := by
  rfl

@[simp]
theorem blockMat_transpose {r : ℕ} {S : IshiSystem r} (M : Matrix S.BlockIdx S.BlockIdx ℝ)
    (k j : Fin r) :
    blockMat Mᵀ k j = (blockMat M j k)ᵀ := by
  rfl

@[simp]
theorem blockMat_mul {r : ℕ} {S : IshiSystem r} (M N : Matrix S.BlockIdx S.BlockIdx ℝ)
    (k j : Fin r) :
    blockMat (M * N) k j = ∑ i : Fin r, blockMat M k i * blockMat N i j := by
  ext a b
  simp only [blockMat_apply, Matrix.mul_apply, Matrix.sum_apply]
  exact Fintype.sum_sigma (fun idx : S.BlockIdx => M ⟨k, a⟩ idx * N idx ⟨j, b⟩)

namespace IshiSystem

variable {r : ℕ} (S : IshiSystem r)

/-- Total matrix size `N = ∑ i, n i`. -/
def totalDim : ℕ := ∑ i : Fin r, S.n i

/-- Unfolding lemma for `totalDim`. -/
theorem totalDim_def : S.totalDim = ∑ i : Fin r, S.n i := by
  rfl

/-- Order-preserving bijection between `S.BlockIdx` and `Fin S.totalDim`. -/
def blockIdxEquivFin : S.BlockIdx ≃ Fin S.totalDim :=
  finSigmaFinEquiv

/-- Explicit formula for `blockIdxEquivFin`. -/
theorem blockIdxEquivFin_apply (idx : S.BlockIdx) :
    (S.blockIdxEquivFin idx : ℕ) = ∑ i : Fin idx.1, S.n (Fin.castLE idx.1.2.le i) + idx.2 := by
  exact finSigmaFinEquiv_apply idx

/-- `blockIdxEquivFin` strictly preserves block order. -/
theorem blockIdxEquivFin_lt_of_fst_lt {k₁ k₂ : Fin r} (hk : k₁ < k₂)
    (a₁ : Fin (S.n k₁)) (a₂ : Fin (S.n k₂)) :
    S.blockIdxEquivFin ⟨k₁, a₁⟩ < S.blockIdxEquivFin ⟨k₂, a₂⟩ := by
  rw [Fin.lt_def, blockIdxEquivFin_apply, blockIdxEquivFin_apply]
  dsimp only
  have hle : ∑ i : Fin k₁, S.n (Fin.castLE k₁.2.le i) + S.n k₁ ≤
      ∑ i : Fin k₂, S.n (Fin.castLE k₂.2.le i) := by
    let f : ℕ → ℕ := fun m => if hm : m < r then S.n ⟨m, hm⟩ else 0
    have hsum : ∀ (k : Fin r), ∑ i : Fin k, S.n (Fin.castLE k.2.le i) =
        ∑ m ∈ Finset.range k.1, f m := by
      intro k
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) < r := lt_trans i.2 k.2
      simp only [f, hi, ↓reduceDIte]
      rfl
    rw [hsum k₁, hsum k₂]
    have hfk₁ : f k₁.1 = S.n k₁ := by simp [f, k₁.2]
    rw [← hfk₁, ← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hk))
  have ha₁ : (a₁ : ℕ) < S.n k₁ := a₁.2
  omega

/-- `blockIdxEquivFin` strictly preserves in-block index order. -/
theorem blockIdxEquivFin_lt_of_snd_lt (k : Fin r) {a₁ a₂ : Fin (S.n k)} (ha : a₁ < a₂) :
    S.blockIdxEquivFin ⟨k, a₁⟩ < S.blockIdxEquivFin ⟨k, a₂⟩ := by
  rw [Fin.lt_def, blockIdxEquivFin_apply, blockIdxEquivFin_apply]
  exact Nat.add_lt_add_left ha _

/-- Structure constants `d_{kj} = dim V_{kj}` for `j < k`. -/
noncomputable def dim (k j : Fin r) (hjk : j < k) : ℕ :=
  Module.finrank ℝ (S.space k j hjk)

/-- Unfolding lemma for `dim`. -/
theorem dim_def (k j : Fin r) (hjk : j < k) :
    S.dim k j hjk = Module.finrank ℝ (S.space k j hjk) := by
  rfl

/-- Ambient symmetric block-matrix space `V ⊆ Sym(N, ℝ)` associated with `S`. -/
def ambientSpace : Submodule ℝ (Matrix S.BlockIdx S.BlockIdx ℝ) where
  carrier :=
    {M | Mᵀ = M ∧
      (∀ i, ∃ x : ℝ, blockMat M i i = x • (1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ)) ∧
      ∀ (k j : Fin r) (hjk : j < k), blockMat M k j ∈ S.space k j hjk}
  add_mem' {M N} hM hN := by
    refine ⟨by rw [Matrix.transpose_add, hM.1, hN.1], fun i => ?_, fun k j hjk => ?_⟩
    · obtain ⟨x, hx⟩ := hM.2.1 i
      obtain ⟨y, hy⟩ := hN.2.1 i
      exact ⟨x + y, by rw [blockMat_add, hx, hy, add_smul]⟩
    · rw [blockMat_add]
      exact (S.space k j hjk).add_mem (hM.2.2 k j hjk) (hN.2.2 k j hjk)
  zero_mem' := ⟨Matrix.transpose_zero, fun i => ⟨0, by simp⟩,
    fun k j hjk => (S.space k j hjk).zero_mem⟩
  smul_mem' c {M} hM := by
    refine ⟨by rw [Matrix.transpose_smul, hM.1], fun i => ?_, fun k j hjk => ?_⟩
    · obtain ⟨x, hx⟩ := hM.2.1 i
      exact ⟨c * x, by rw [blockMat_smul, hx, smul_smul]⟩
    · rw [blockMat_smul]
      exact (S.space k j hjk).smul_mem c (hM.2.2 k j hjk)

/-- Membership characterization for `ambientSpace`. -/
@[simp]
theorem mem_ambientSpace_iff {M : Matrix S.BlockIdx S.BlockIdx ℝ} :
    M ∈ S.ambientSpace ↔
      Mᵀ = M ∧
      (∀ i, ∃ x : ℝ, blockMat M i i = x • (1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ)) ∧
      ∀ (k j : Fin r) (hjk : j < k), blockMat M k j ∈ S.space k j hjk := by
  rfl

/-- The `i`-th diagonal scalar entry of `x ∈ S.ambientSpace`. -/
def diagVal (x : S.ambientSpace) (i : Fin r) : ℝ :=
  blockMat x.1 i i ⟨0, S.hn i⟩ ⟨0, S.hn i⟩

/-- Unfolding lemma for `diagVal`. -/
theorem diagVal_def (x : S.ambientSpace) (i : Fin r) :
    S.diagVal x i = blockMat x.1 i i ⟨0, S.hn i⟩ ⟨0, S.hn i⟩ := by
  rfl

/-- The `i`-th diagonal block of `x ∈ S.ambientSpace` equals `S.diagVal x i • 1`. -/
theorem blockMat_diag_eq (x : S.ambientSpace) (i : Fin r) :
    blockMat x.1 i i = S.diagVal x i • (1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ) := by
  obtain ⟨c, hc⟩ := x.2.2.1 i
  have hval : S.diagVal x i = c := by
    rw [diagVal, hc]
    simp
  rw [hval, hc]

/-- The `(k, j)` off-diagonal block of `x ∈ S.ambientSpace` for `j < k`. -/
def offBlock (x : S.ambientSpace) {k j : Fin r} (hjk : j < k) : S.space k j hjk :=
  ⟨blockMat x.1 k j, x.2.2.2 k j hjk⟩

/-- Entry coercion of `offBlock`. -/
@[simp]
theorem coe_offBlock (x : S.ambientSpace) {k j : Fin r} (hjk : j < k) :
    (S.offBlock x hjk : Matrix (Fin (S.n k)) (Fin (S.n j)) ℝ) = blockMat x.1 k j := by
  rfl

/-- Upper-triangular blocks of `x ∈ S.ambientSpace` are transposes of lower blocks. -/
theorem blockMat_upper_eq (x : S.ambientSpace) {k j : Fin r} (hkj : k < j) :
    blockMat x.1 k j = (S.offBlock x hkj).1ᵀ := by
  have hsym : x.1ᵀ = x.1 := x.2.1
  calc
    blockMat x.1 k j = blockMat x.1ᵀ k j := by rw [hsym]
    _ = (blockMat x.1 j k)ᵀ := blockMat_transpose x.1 k j
    _ = (S.offBlock x hkj).1ᵀ := rfl

@[simp]
theorem diagVal_zero (i : Fin r) : S.diagVal 0 i = 0 := by rfl

@[simp]
theorem diagVal_add (x y : S.ambientSpace) (i : Fin r) :
    S.diagVal (x + y) i = S.diagVal x i + S.diagVal y i := by rfl

@[simp]
theorem diagVal_sub (x y : S.ambientSpace) (i : Fin r) :
    S.diagVal (x - y) i = S.diagVal x i - S.diagVal y i := by rfl

@[simp]
theorem diagVal_neg (x : S.ambientSpace) (i : Fin r) :
    S.diagVal (-x) i = -S.diagVal x i := by rfl

@[simp]
theorem diagVal_smul (c : ℝ) (x : S.ambientSpace) (i : Fin r) :
    S.diagVal (c • x) i = c * S.diagVal x i := by rfl

@[simp]
theorem offBlock_zero {k j : Fin r} (hjk : j < k) : S.offBlock 0 hjk = 0 := by rfl

@[simp]
theorem offBlock_add (x y : S.ambientSpace) {k j : Fin r} (hjk : j < k) :
    S.offBlock (x + y) hjk = S.offBlock x hjk + S.offBlock y hjk := by rfl

@[simp]
theorem offBlock_sub (x y : S.ambientSpace) {k j : Fin r} (hjk : j < k) :
    S.offBlock (x - y) hjk = S.offBlock x hjk - S.offBlock y hjk := by rfl

@[simp]
theorem offBlock_neg (x : S.ambientSpace) {k j : Fin r} (hjk : j < k) :
    S.offBlock (-x) hjk = -S.offBlock x hjk := by rfl

@[simp]
theorem offBlock_smul (c : ℝ) (x : S.ambientSpace) {k j : Fin r} (hjk : j < k) :
    S.offBlock (c • x) hjk = c • S.offBlock x hjk := by rfl

/-- Extensionality for `S.ambientSpace` via diagonal scalars and lower off-diagonal blocks. -/
theorem ambientSpace_ext {x y : S.ambientSpace}
    (hd : ∀ i, S.diagVal x i = S.diagVal y i)
    (ho : ∀ {k j : Fin r} (hjk : j < k), S.offBlock x hjk = S.offBlock y hjk) :
    x = y := by
  apply Subtype.ext
  apply matrix_ext_blockMat
  intro k j
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact congrArg Subtype.val (ho hjk)
  · rw [S.blockMat_diag_eq x j, S.blockMat_diag_eq y j, hd j]
  · rw [S.blockMat_upper_eq x hkj, S.blockMat_upper_eq y hkj, ho hkj]

/-- Construct an element of `S.ambientSpace` from diagonal entries and lower blocks. -/
def mkAmbient (d : Fin r → ℝ) (X : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk) :
    S.ambientSpace :=
  let M : Matrix S.BlockIdx S.BlockIdx ℝ := fun ⟨k, a⟩ ⟨j, b⟩ =>
    if hjk : j < k then (X hjk).1 a b
    else if hkj : k < j then (X hkj).1 b a
    else if (a : ℕ) = (b : ℕ) then d k else 0
  ⟨M, by
    refine ⟨?_, ?_, ?_⟩
    · ext ⟨k, a⟩ ⟨j, b⟩
      rw [Matrix.transpose_apply]
      dsimp only [M]
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · have hnot : ¬ k < j := not_lt_of_gt hjk
        simp [hjk, hnot]
      · simp [eq_comm]
      · have hnot : ¬ j < k := not_lt_of_gt hkj
        simp [hkj, hnot]
    · intro i
      refine ⟨d i, ?_⟩
      ext a b
      dsimp only [blockMat, M]
      simp [Matrix.one_apply, Fin.ext_iff]
    · intro k j hjk
      have hEq : blockMat M k j = (X hjk).1 := by
        ext a b
        dsimp only [blockMat, M]
        simp [hjk]
      rw [hEq]
      exact (X hjk).2⟩

@[simp]
theorem mkAmbient_apply (d : Fin r → ℝ) (X : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk)
    (k j : Fin r) (a : Fin (S.n k)) (b : Fin (S.n j)) :
    (S.mkAmbient d X).1 ⟨k, a⟩ ⟨j, b⟩ =
      if hjk : j < k then (X hjk).1 a b
      else if hkj : k < j then (X hkj).1 b a
      else if (a : ℕ) = (b : ℕ) then d k else 0 := by
  rfl

@[simp]
theorem diagVal_mkAmbient (d : Fin r → ℝ) (X : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk)
    (i : Fin r) :
    S.diagVal (S.mkAmbient d X) i = d i := by
  dsimp only [diagVal, mkAmbient, blockMat]
  simp

@[simp]
theorem offBlock_mkAmbient (d : Fin r → ℝ) (X : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk)
    {k j : Fin r} (hjk : j < k) :
    S.offBlock (S.mkAmbient d X) hjk = X hjk := by
  apply Subtype.ext
  ext a b
  dsimp only [offBlock, mkAmbient, blockMat]
  simp [hjk]

/-- Diagonal block element `diag(d_1 I_{n_1}, ..., d_r I_{n_r})` in `S.ambientSpace`. -/
def diagElem (d : Fin r → ℝ) : S.ambientSpace :=
  S.mkAmbient d (fun _ => 0)

@[simp]
theorem diagVal_diagElem (d : Fin r → ℝ) (i : Fin r) :
    S.diagVal (S.diagElem d) i = d i := by
  exact S.diagVal_mkAmbient d (fun _ => 0) i

@[simp]
theorem offBlock_diagElem (d : Fin r → ℝ) {k j : Fin r} (hjk : j < k) :
    S.offBlock (S.diagElem d) hjk = 0 := by
  exact S.offBlock_mkAmbient d (fun _ => 0) hjk

/-- The identity matrix `I_N` viewed in `S.ambientSpace`. -/
def idElem : S.ambientSpace :=
  S.diagElem (fun _ => 1)

@[simp]
theorem coe_idElem : (S.idElem : Matrix S.BlockIdx S.BlockIdx ℝ) = 1 := by
  apply matrix_ext_blockMat
  intro k j
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hne : k ≠ j := ne_of_gt hjk
    rw [blockMat_one_of_ne hne]
    exact congrArg Subtype.val (S.offBlock_diagElem (fun _ => 1) hjk)
  · rw [S.blockMat_diag_eq S.idElem j, blockMat_one_diag]
    simp [idElem]
  · have hne : k ≠ j := ne_of_lt hkj
    rw [blockMat_one_of_ne hne, S.blockMat_upper_eq S.idElem hkj]
    simp [idElem]

@[simp]
theorem diagVal_idElem (i : Fin r) : S.diagVal S.idElem i = 1 := by
  exact S.diagVal_diagElem (fun _ => 1) i

@[simp]
theorem offBlock_idElem {k j : Fin r} (hjk : j < k) : S.offBlock S.idElem hjk = 0 := by
  exact S.offBlock_diagElem (fun _ => 1) hjk

/-- The homogeneous cone `Ω_V = {x ∈ V | x is positive definite}` of the Ishi system `S`. -/
def cone : Set S.ambientSpace :=
  {x | x.1.PosDef}

/-- Membership characterization for `S.cone`. -/
@[simp]
theorem mem_cone_iff {x : S.ambientSpace} : x ∈ S.cone ↔ x.1.PosDef := by
  rfl

/-- The identity element lies in `S.cone`. -/
theorem idElem_mem_cone : S.idElem ∈ S.cone := by
  rw [mem_cone_iff, coe_idElem]
  exact Matrix.PosDef.one

/-- A diagonal element `S.diagElem d` is positive definite iff every `d i > 0`. -/
theorem diagElem_mem_cone_iff {d : Fin r → ℝ} : S.diagElem d ∈ S.cone ↔ ∀ i, 0 < d i := by
  have hdiag : (S.diagElem d).1 = Matrix.diagonal (fun idx : S.BlockIdx => d idx.1) := by
    apply matrix_ext_blockMat
    intro k j
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have h0 : blockMat (S.diagElem d).1 k j = 0 :=
        congrArg Subtype.val (S.offBlock_diagElem d hjk)
      rw [h0]
      ext a b
      have hne : (⟨k, a⟩ : S.BlockIdx) ≠ ⟨j, b⟩ := by simp [ne_of_gt hjk]
      simp [blockMat_apply, Matrix.diagonal_apply_ne _ hne]
    · rw [S.blockMat_diag_eq (S.diagElem d) j, S.diagVal_diagElem]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [blockMat_apply]
      · simp [blockMat_apply, hab]
    · rw [S.blockMat_upper_eq (S.diagElem d) hkj, S.offBlock_diagElem d hkj]
      ext a b
      have hne : (⟨k, a⟩ : S.BlockIdx) ≠ ⟨j, b⟩ := by simp [ne_of_lt hkj]
      simp [blockMat_apply, Matrix.diagonal_apply_ne _ hne]
  rw [mem_cone_iff, hdiag, Matrix.posDef_diagonal_iff]
  exact ⟨fun h i => h ⟨i, ⟨0, S.hn i⟩⟩, fun h idx => h idx.1⟩

/-- Predicate for membership in the lower-triangular group `H` associated with `S`. -/
def IsLowerMat (h : Matrix S.BlockIdx S.BlockIdx ℝ) : Prop :=
  (∀ i, ∃ t : ℝ, t ≠ 0 ∧ blockMat h i i = t • (1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ)) ∧
  (∀ (k j : Fin r), k < j → blockMat h k j = 0) ∧
  (∀ (k j : Fin r) (hjk : j < k), blockMat h k j ∈ S.space k j hjk)

/-- Unfolding lemma for `IsLowerMat`. -/
theorem isLowerMat_iff {h : Matrix S.BlockIdx S.BlockIdx ℝ} :
    S.IsLowerMat h ↔
      (∀ i, ∃ t : ℝ, t ≠ 0 ∧ blockMat h i i = t • (1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ)) ∧
      (∀ (k j : Fin r), k < j → blockMat h k j = 0) ∧
      (∀ (k j : Fin r) (hjk : j < k), blockMat h k j ∈ S.space k j hjk) := by
  rfl

/-- Diagonal scalar coefficient `t_{ii}` of a block matrix `h`. -/
def diagCoeff (h : Matrix S.BlockIdx S.BlockIdx ℝ) (i : Fin r) : ℝ :=
  blockMat h i i ⟨0, S.hn i⟩ ⟨0, S.hn i⟩

/-- Unfolding lemma for `diagCoeff`. -/
theorem diagCoeff_def (h : Matrix S.BlockIdx S.BlockIdx ℝ) (i : Fin r) :
    S.diagCoeff h i = blockMat h i i ⟨0, S.hn i⟩ ⟨0, S.hn i⟩ := by
  rfl

/-- Diagonal block formula for `h` satisfying `S.IsLowerMat h`. -/
theorem blockMat_diag_eq_of_isLowerMat {h : Matrix S.BlockIdx S.BlockIdx ℝ}
    (hh : S.IsLowerMat h) (i : Fin r) :
    blockMat h i i = S.diagCoeff h i • (1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ) := by
  obtain ⟨t, _, ht⟩ := hh.1 i
  have hval : S.diagCoeff h i = t := by
    rw [diagCoeff, ht]
    simp
  rw [hval, ht]

/-- Diagonal coefficients of `h` satisfying `S.IsLowerMat h` are nonzero. -/
theorem diagCoeff_ne_zero_of_isLowerMat {h : Matrix S.BlockIdx S.BlockIdx ℝ}
    (hh : S.IsLowerMat h) (i : Fin r) :
    S.diagCoeff h i ≠ 0 := by
  obtain ⟨t, ht0, ht⟩ := hh.1 i
  have hval : S.diagCoeff h i = t := by
    rw [diagCoeff, ht]
    simp
  rwa [hval]

/-- Construct a lower-triangular block matrix from diagonal scalars and lower blocks. -/
def mkLower (t : Fin r → ℝ) (T : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk) :
    Matrix S.BlockIdx S.BlockIdx ℝ :=
  fun ⟨k, a⟩ ⟨j, b⟩ =>
    if hjk : j < k then (T hjk).1 a b
    else if k < j then 0
    else if (a : ℕ) = (b : ℕ) then t k else 0

@[simp]
theorem blockMat_mkLower_diag (t : Fin r → ℝ) (T : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk)
    (i : Fin r) :
    blockMat (S.mkLower t T) i i = t i • (1 : Matrix (Fin (S.n i)) (Fin (S.n i)) ℝ) := by
  ext a b
  dsimp only [blockMat, mkLower]
  simp [Matrix.one_apply, Fin.ext_iff]

@[simp]
theorem blockMat_mkLower_lower (t : Fin r → ℝ) (T : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk)
    {k j : Fin r} (hjk : j < k) :
    blockMat (S.mkLower t T) k j = (T hjk).1 := by
  ext a b
  dsimp only [blockMat, mkLower]
  simp [hjk]

@[simp]
theorem blockMat_mkLower_upper (t : Fin r → ℝ) (T : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk)
    {k j : Fin r} (hkj : k < j) :
    blockMat (S.mkLower t T) k j = 0 := by
  ext a b
  have hnot : ¬ j < k := not_lt_of_gt hkj
  dsimp only [blockMat, mkLower]
  simp [hnot, hkj]

@[simp]
theorem diagCoeff_mkLower (t : Fin r → ℝ) (T : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk)
    (i : Fin r) :
    S.diagCoeff (S.mkLower t T) i = t i := by
  rw [diagCoeff, S.blockMat_mkLower_diag]
  simp

/-- `S.mkLower t T` belongs to `H` iff every diagonal scalar `t i` is nonzero. -/
theorem isLowerMat_mkLower_iff (t : Fin r → ℝ)
    (T : ∀ {k j : Fin r} (hjk : j < k), S.space k j hjk) :
    S.IsLowerMat (S.mkLower t T) ↔ ∀ i, t i ≠ 0 := by
  constructor
  · intro hh i
    have h := S.diagCoeff_ne_zero_of_isLowerMat hh i
    simpa using h
  · intro ht
    refine ⟨fun i => ⟨t i, ht i, S.blockMat_mkLower_diag t T i⟩,
      fun k j hkj => S.blockMat_mkLower_upper t T hkj,
      fun k j hjk => ?_⟩
    rw [S.blockMat_mkLower_lower t T hjk]
    exact (T hjk).2

/-- The identity matrix satisfies `S.IsLowerMat 1`. -/
theorem isLowerMat_one : S.IsLowerMat 1 := by
  refine ⟨fun i => ⟨1, one_ne_zero, by simp⟩,
    fun k j hkj => blockMat_one_of_ne (ne_of_lt hkj),
    fun k j hjk => ?_⟩
  rw [blockMat_one_of_ne (ne_of_gt hjk)]
  exact (S.space k j hjk).zero_mem

end IshiSystem

end Papers.arxiv_2405_09089

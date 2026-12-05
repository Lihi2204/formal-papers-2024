module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Calderón, Francisco J. Navarro
   Izquierdo, José M. Sánchez, "Modules over linear spaces admitting a multiplicative basis",
   arXiv:2403.08779, https://arxiv.org/abs/2403.08779v1, DOI:
   https://doi.org/10.1080/03081087.2016.1176985. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Modules over Linear Spaces Admitting a Multiplicative Basis: Foundations

This module formalizes the foundational definitions and constructions of Section 1 and Section 2 of
Calderón, Navarro Izquierdo, and Sánchez, *Modules over linear spaces admitting a multiplicative
basis* (`arXiv:2403.08779`):

1. A vector space `V` over an arbitrary field `F` is moduled by a linear space `W` over `F` via a
   bilinear map `μ : V →ₗ[F] W →ₗ[F] V`.
2. Given bases `v : Module.Basis I F V` and `w : Module.Basis J F W`, `IsMultiplicativeBasis μ v w`
   characterizes when `v` is multiplicative with respect to `w` (for every `i : I` and `j : J`,
   either `μ (v i) (w j) = 0` or `μ (v i) (w j)` is a nonzero scalar multiple of a basis vector
   `v k`, for a unique `k : I`).
3. Given arbitrary index sets `I` and `J`, a target map `α : I × J → I`, and a scalar map
   `β : I × J → F`, `actionOfMaps v w α β` constructs a bilinear action on `V × W → V` admitting
   `v` as a multiplicative basis with respect to `w` (`isMultiplicativeBasis_actionOfMaps`).
4. `IsActionSubmodule μ Y` defines submodules of `V` invariant under `W` (`μ y w₀ ∈ Y` for all
   `y ∈ Y`, `w₀ : W`), together with the restricted action `restrictAction μ hY`, simplicity
   (`IsSimpleActionModule μ`), and submodules admitting a multiplicative basis inherited from `v`
   (`AdmitsInheritedMultiplicativeBasis μ v w Y`).

## Main declarations

- `Papers.arxiv_2403_08779.IsMultiplicativeBasis`: multiplicative basis predicate for a
  bilinear action `μ : V →ₗ[F] W →ₗ[F] V`.
- `Papers.arxiv_2403_08779.actionOfMaps`,
  `Papers.arxiv_2403_08779.isMultiplicativeBasis_actionOfMaps`: explicit construction of a
  module over a linear space admitting a multiplicative basis from maps `α : I × J → I` and
  `β : I × J → F`.
- `Papers.arxiv_2403_08779.IsActionSubmodule`,
  `Papers.arxiv_2403_08779.restrictAction`: `W`-invariant submodules and restricted action.
- `Papers.arxiv_2403_08779.IsSimpleActionModule`: simplicity of a module over a linear space.
- `Papers.arxiv_2403_08779.spanBasis`,
  `Papers.arxiv_2403_08779.AdmitsInheritedMultiplicativeBasis`: inherited multiplicative bases
  on submodules.

## Source correspondence

- Section 1 (`main.tex`):
  - Definition 1 (`V` moduled by `W`): represented directly by `μ : V →ₗ[F] W →ₗ[F] V`.
  - Definition 2: `IsMultiplicativeBasis`, `existsUnique_index_of_ne_zero`.
  - Construction example from `α : I × J → I` and `β : I × J → F`: `actionOfMaps`,
    `isMultiplicativeBasis_actionOfMaps`.
- Section 2 (`main.tex`):
  - Action submodule `YW ⊂ Y`: `IsActionSubmodule`, `restrictAction`.
  - Definition 4: `AdmitsInheritedMultiplicativeBasis`,
    `admitsInheritedMultiplicativeBasis_iff_exists_span`.
  - Simplicity (`V` simple): `IsSimpleActionModule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_08779

section MultiplicativeBasis

variable {F V W I J : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

private theorem basis_ne_zero (v : Module.Basis I F V) (i : I) : v i ≠ 0 := by
  intro h0
  have h1 := congr_arg (fun x ↦ v.repr x i) h0
  simp at h1

/-- A basis `v : Module.Basis I F V` is *multiplicative* with respect to a basis
`w : Module.Basis J F W` for a bilinear action `μ : V →ₗ[F] W →ₗ[F] V` if for every `i : I` and
`j : J`, either `μ (v i) (w j) = 0` or `μ (v i) (w j)` is a nonzero element of `F ∙ v k` for some
`k : I`. -/
def IsMultiplicativeBasis (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) : Prop :=
  ∀ i : I, ∀ j : J, μ (v i) (w j) = 0 ∨
    ∃ k : I, μ (v i) (w j) ≠ 0 ∧ μ (v i) (w j) ∈ Submodule.span F {v k}

/-- Definitional unfolding of `IsMultiplicativeBasis`. -/
theorem isMultiplicativeBasis_def (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) :
    IsMultiplicativeBasis μ v w ↔
      ∀ i : I, ∀ j : J, μ (v i) (w j) = 0 ∨
        ∃ k : I, μ (v i) (w j) ≠ 0 ∧ μ (v i) (w j) ∈ Submodule.span F {v k} :=
  Iff.rfl

/-- Characterization of `IsMultiplicativeBasis` using scalar multiples of basis vectors. -/
theorem isMultiplicativeBasis_iff_exists_smul (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) :
    IsMultiplicativeBasis μ v w ↔
      ∀ i : I, ∀ j : J,
        μ (v i) (w j) = 0 ∨ ∃ (k : I) (c : F), c ≠ 0 ∧ μ (v i) (w j) = c • v k := by
  constructor
  · intro h i j
    rcases h i j with h0 | ⟨k, hne, hk⟩
    · exact Or.inl h0
    · rw [Submodule.mem_span_singleton] at hk
      rcases hk with ⟨c, hc⟩
      refine Or.inr ⟨k, c, ?_, hc.symm⟩
      rintro rfl
      exact hne (by simpa using hc.symm)
  · intro h i j
    rcases h i j with h0 | ⟨k, c, hne, hk⟩
    · exact Or.inl h0
    · refine Or.inr ⟨k, ?_, ?_⟩
      · rw [hk]
        exact smul_ne_zero hne (basis_ne_zero v k)
      · rw [hk, Submodule.mem_span_singleton]
        exact ⟨c, rfl⟩

/-- If `μ (v i) (w j) ≠ 0` and `μ (v i) (w j) ∈ Submodule.span F {v k}`, then the index `k` is
uniquely determined by linear independence of `v`. -/
theorem unique_index_of_mem_span_singleton (v : Module.Basis I F V)
    {x : V} (hx : x ≠ 0) {k₁ k₂ : I}
    (hk₁ : x ∈ Submodule.span F {v k₁}) (hk₂ : x ∈ Submodule.span F {v k₂}) :
    k₁ = k₂ := by
  classical
  rw [Submodule.mem_span_singleton] at hk₁ hk₂
  rcases hk₁ with ⟨c₁, rfl⟩
  rcases hk₂ with ⟨c₂, h₂⟩
  have hc₁ : c₁ ≠ 0 := by
    rintro rfl
    exact hx (zero_smul F (v k₁))
  by_contra hne
  have hcoord := congr_arg (fun z ↦ v.repr z k₁) h₂
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_one, mul_ite, mul_zero, ite_true] at hcoord
  have hk21 : k₂ ≠ k₁ := Ne.symm hne
  simp only [hk21, ite_false] at hcoord
  exact hc₁ hcoord.symm

/-- Under `IsMultiplicativeBasis μ v w`, any nonzero basis product `μ (v i) (w j)` lies in the
line spanned by a unique basis vector `v k`. -/
theorem existsUnique_index_of_ne_zero {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hμ : IsMultiplicativeBasis μ v w) {i : I} {j : J} (hne : μ (v i) (w j) ≠ 0) :
    ∃! k : I, μ (v i) (w j) ∈ Submodule.span F {v k} := by
  rcases hμ i j with h0 | ⟨k, _, hk⟩
  · exact absurd h0 hne
  · exact ⟨k, hk, fun k' hk' ↦ (unique_index_of_mem_span_singleton v hne hk hk').symm⟩

/-- Given bases `v` of `V` and `w` of `W` and maps `α : I × J → I`, `β : I × J → F`, construct
the bilinear action `V →ₗ[F] W →ₗ[F] V` defined on basis pairs by
`v i * w j = β (i, j) • v (α (i, j))`. -/
noncomputable def actionOfMaps (v : Module.Basis I F V) (w : Module.Basis J F W)
    (α : I × J → I) (β : I × J → F) : V →ₗ[F] W →ₗ[F] V :=
  v.constr F fun i ↦ w.constr F fun j ↦ β (i, j) • v (α (i, j))

/-- Evaluating `actionOfMaps v w α β` on basis vectors `v i` and `w j`. -/
@[simp]
theorem actionOfMaps_apply (v : Module.Basis I F V) (w : Module.Basis J F W)
    (α : I × J → I) (β : I × J → F) (i : I) (j : J) :
    actionOfMaps v w α β (v i) (w j) = β (i, j) • v (α (i, j)) := by
  simp [actionOfMaps]

/-- The bilinear action `actionOfMaps v w α β` admits `v` as a multiplicative basis with respect
to `w`. -/
theorem isMultiplicativeBasis_actionOfMaps (v : Module.Basis I F V) (w : Module.Basis J F W)
    (α : I × J → I) (β : I × J → F) :
    IsMultiplicativeBasis (actionOfMaps v w α β) v w := by
  intro i j
  rw [actionOfMaps_apply]
  by_cases hβ : β (i, j) = 0
  · left
    simp [hβ]
  · right
    refine ⟨α (i, j), smul_ne_zero hβ (basis_ne_zero v _), ?_⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨β (i, j), rfl⟩

end MultiplicativeBasis

section Submodules

variable {F V W I J : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- A linear subspace `Y : Submodule F V` is an action submodule (submodule of `V` over `W`) for
`μ : V →ₗ[F] W →ₗ[F] V` if `μ y w₀ ∈ Y` for all `y ∈ Y` and `w₀ : W`. -/
def IsActionSubmodule (μ : V →ₗ[F] W →ₗ[F] V) (Y : Submodule F V) : Prop :=
  ∀ y ∈ Y, ∀ w₀ : W, μ y w₀ ∈ Y

/-- Definitional unfolding of `IsActionSubmodule`. -/
theorem isActionSubmodule_def (μ : V →ₗ[F] W →ₗ[F] V) (Y : Submodule F V) :
    IsActionSubmodule μ Y ↔ ∀ y ∈ Y, ∀ w₀ : W, μ y w₀ ∈ Y :=
  Iff.rfl

@[simp]
theorem isActionSubmodule_bot (μ : V →ₗ[F] W →ₗ[F] V) :
    IsActionSubmodule μ ⊥ := by
  intro y hy w₀
  rw [Submodule.mem_bot] at hy
  subst hy
  simp

@[simp]
theorem isActionSubmodule_top (μ : V →ₗ[F] W →ₗ[F] V) :
    IsActionSubmodule μ ⊤ :=
  fun _ _ _ ↦ Submodule.mem_top

/-- The restricted bilinear action of `W` on an action submodule `Y`. -/
def restrictAction (μ : V →ₗ[F] W →ₗ[F] V) {Y : Submodule F V}
    (hY : IsActionSubmodule μ Y) : Y →ₗ[F] W →ₗ[F] Y where
  toFun y :=
    { toFun := fun w₀ ↦ ⟨μ y.1 w₀, hY y.1 y.2 w₀⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add (μ y.1) w₁ w₂)
      map_smul' := fun c w₀ ↦ Subtype.ext (map_smul (μ y.1) c w₀) }
  map_add' y₁ y₂ := by
    ext w₀
    simp
  map_smul' c y := by
    ext w₀
    simp

@[simp]
theorem coe_restrictAction_apply (μ : V →ₗ[F] W →ₗ[F] V) {Y : Submodule F V}
    (hY : IsActionSubmodule μ Y) (y : Y) (w₀ : W) :
    (restrictAction μ hY y w₀ : V) = μ y.1 w₀ :=
  rfl

/-- A module `V` over `W` with bilinear action `μ` is *simple* if its only action submodules are
`⊥` (`{0}`) and `⊤` (`V`). -/
def IsSimpleActionModule (μ : V →ₗ[F] W →ₗ[F] V) : Prop :=
  ∀ Y : Submodule F V, IsActionSubmodule μ Y → Y = ⊥ ∨ Y = ⊤

/-- Definitional unfolding of `IsSimpleActionModule`. -/
theorem isSimpleActionModule_def (μ : V →ₗ[F] W →ₗ[F] V) :
    IsSimpleActionModule μ ↔ ∀ Y : Submodule F V, IsActionSubmodule μ Y → Y = ⊥ ∨ Y = ⊤ :=
  Iff.rfl

/-- The canonical basis on `Submodule.span F (v '' S)` indexed by `S : Set I`, obtained by
restricting `v : Module.Basis I F V`. -/
noncomputable def spanBasis (v : Module.Basis I F V) (S : Set I) :
    Module.Basis S F (Submodule.span F (v '' S)) :=
  (Module.Basis.span (v.linearIndependent.comp (Subtype.val : S → I) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (congr_arg (Submodule.span F) (Set.image_eq_range v S).symm))

@[simp]
theorem coe_spanBasis_apply (v : Module.Basis I F V) (S : Set I) (s : S) :
    (spanBasis v S s : V) = v s.1 := by
  simp [spanBasis]

/-- A submodule `Y : Submodule F V` admits a multiplicative basis inherited from
`v : Module.Basis I F V` (with respect to `w`) if `Y` is an action submodule and admits a basis
`bY : Module.Basis S F Y` whose image in `V` consists of vectors `v s` (`s ∈ S`), which is
multiplicative for the restricted action on `Y`. -/
def AdmitsInheritedMultiplicativeBasis (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) (Y : Submodule F V) : Prop :=
  ∃ (hY : IsActionSubmodule μ Y) (S : Set I) (bY : Module.Basis S F Y),
    (∀ s : S, (bY s : V) = v s.1) ∧ IsMultiplicativeBasis (restrictAction μ hY) bY w

/-- Definitional unfolding of `AdmitsInheritedMultiplicativeBasis`. -/
theorem admitsInheritedMultiplicativeBasis_def (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) (Y : Submodule F V) :
    AdmitsInheritedMultiplicativeBasis μ v w Y ↔
      ∃ (hY : IsActionSubmodule μ Y) (S : Set I) (bY : Module.Basis S F Y),
        (∀ s : S, (bY s : V) = v s.1) ∧ IsMultiplicativeBasis (restrictAction μ hY) bY w :=
  Iff.rfl

/-- An inherited basis `bY : Module.Basis ιY F Y` whose vectors lie in `Set.range v` is
automatically multiplicative for the restricted action whenever `v` is multiplicative. -/
theorem isMultiplicativeBasis_of_subset_range {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hv : IsMultiplicativeBasis μ v w) {Y : Submodule F V} (hY : IsActionSubmodule μ Y)
    {ιY : Type*} (bY : Module.Basis ιY F Y) (hbY : ∀ a : ιY, ∃ i : I, (bY a : V) = v i) :
    IsMultiplicativeBasis (restrictAction μ hY) bY w := by
  classical
  intro a j
  obtain ⟨i, hi⟩ := hbY a
  have hmem : μ (v i) (w j) ∈ Y := by
    rw [← hi]
    exact hY (bY a).1 (bY a).2 (w j)
  rcases hv i j with h0 | ⟨k, hne, hk⟩
  · left
    ext
    simp [hi, h0]
  · rw [Submodule.mem_span_singleton] at hk
    rcases hk with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hc.symm)
    have hvk_mem : v k ∈ Y := by
      have hc_inv : c⁻¹ • μ (v i) (w j) ∈ Y := Y.smul_mem c⁻¹ hmem
      rwa [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hc_inv
    have h1 : Finsupp.linearCombination F bY (bY.repr ⟨v k, hvk_mem⟩) = ⟨v k, hvk_mem⟩ :=
      bY.linearCombination_repr ⟨v k, hvk_mem⟩
    have hval : (∑ x ∈ (bY.repr ⟨v k, hvk_mem⟩).support,
        bY.repr ⟨v k, hvk_mem⟩ x • (bY x : V)) = v k := by
      have hsub := congr_arg Y.subtype h1
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hsub
      simpa only [map_smul, Submodule.coe_subtype] using hsub
    choose f hf using hbY
    have hsum : (∑ x ∈ (bY.repr ⟨v k, hvk_mem⟩).support,
        bY.repr ⟨v k, hvk_mem⟩ x • v (f x)) = v k := by
      simpa only [hf] using hval
    have hrepr_k : ((Finsupp.lapply k : (I →₀ F) →ₗ[F] F).comp v.repr.toLinearMap)
        (∑ x ∈ (bY.repr ⟨v k, hvk_mem⟩).support, bY.repr ⟨v k, hvk_mem⟩ x • v (f x)) =
        v.repr (v k) k :=
      congr_arg (fun z ↦ v.repr z k) hsum
    simp only [map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, ite_true] at hrepr_k
    have hex_t : ∃ t ∈ (bY.repr ⟨v k, hvk_mem⟩).support, f t = k := by
      by_contra hnone
      have hzero : (∑ x ∈ (bY.repr ⟨v k, hvk_mem⟩).support,
          if f x = k then bY.repr ⟨v k, hvk_mem⟩ x else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hfx ↦ False.elim (hnone ⟨x, hx, hfx⟩)
      rw [hzero] at hrepr_k
      exact zero_ne_one hrepr_k
    rcases hex_t with ⟨t, _, hft⟩
    right
    refine ⟨t, ?_, ?_⟩
    · intro h0
      apply hne
      have hv0 := congr_arg Subtype.val h0
      simpa [hi] using hv0
    · rw [Submodule.mem_span_singleton]
      refine ⟨c, Subtype.ext ?_⟩
      simp [hi, hf t, hft, hc]

/-- When `IsMultiplicativeBasis μ v w` holds, a submodule `Y` admits an inherited multiplicative
basis if and only if `Y` is an action submodule spanned by `v '' S` for some `S : Set I`. -/
theorem admitsInheritedMultiplicativeBasis_iff_exists_span {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W} (hv : IsMultiplicativeBasis μ v w)
    (Y : Submodule F V) :
    AdmitsInheritedMultiplicativeBasis μ v w Y ↔
      IsActionSubmodule μ Y ∧ ∃ S : Set I, Y = Submodule.span F (v '' S) := by
  constructor
  · rintro ⟨hY, S, bY, hbY, _⟩
    refine ⟨hY, S, ?_⟩
    apply le_antisymm
    · intro y hy
      have hy_eq : Finsupp.linearCombination F bY (bY.repr ⟨y, hy⟩) = ⟨y, hy⟩ :=
        bY.linearCombination_repr ⟨y, hy⟩
      have hy_val : (∑ s ∈ (bY.repr ⟨y, hy⟩).support, bY.repr ⟨y, hy⟩ s • v s.1) = y := by
        have hsub := congr_arg Y.subtype hy_eq
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hsub
        simpa only [map_smul, Submodule.coe_subtype, hbY] using hsub
      rw [← hy_val]
      refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨s.1, s.2, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [← hbY ⟨i, hi⟩]
      exact (bY ⟨i, hi⟩).2
  · rintro ⟨hY, S, rfl⟩
    refine ⟨hY, S, spanBasis v S, fun s ↦ coe_spanBasis_apply v S s, ?_⟩
    exact isMultiplicativeBasis_of_subset_range hv hY (spanBasis v S)
      fun s ↦ ⟨s.1, coe_spanBasis_apply v S s⟩

/-- A basis `spanBasis v S` of an action submodule `Submodule.span F (v '' S)` is multiplicative
with respect to `w` whenever `v` is multiplicative with respect to `w`. -/
theorem isMultiplicativeBasis_spanBasis {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W} (hv : IsMultiplicativeBasis μ v w)
    (S : Set I) (hS : IsActionSubmodule μ (Submodule.span F (v '' S))) :
    IsMultiplicativeBasis (restrictAction μ hS) (spanBasis v S) w :=
  isMultiplicativeBasis_of_subset_range hv hS (spanBasis v S)
    fun s ↦ ⟨s.1, coe_spanBasis_apply v S s⟩

end Submodules

end Papers.arxiv_2403_08779

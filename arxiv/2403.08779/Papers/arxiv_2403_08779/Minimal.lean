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

public import Papers.arxiv_2403_08779.Connections
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Minimal Modules and Minimal-Component Decomposition

This module formalizes Section 3 of Calderón, Navarro Izquierdo, and Sánchez, *Modules over linear
spaces admitting a multiplicative basis* (`arXiv:2403.08779`), together with non-vacuity and
concrete example verifications:

1. `IsMinimalActionModule μ v w` defines minimality of a module `V` over `W` with multiplicative
   basis `v` (its only nonzero submodule admitting an inherited multiplicative basis is `⊤`).
2. `IsStarMultiplicativeBasis μ v w` defines $\star$-multiplicative bases: `v` is multiplicative
   with respect to `w`, and whenever `b ∈ starOp μ v w a s` for some `s : J ⊕ J`, the vector
   `v b` lies in `LinearMap.range (μ (v a))` (i.e., `v_b ∈ v_a W`).
3. We prove `isMinimalActionModule_iff_forall_isConnected`: if `v` is $\star$-multiplicative
   with respect to `w`, then `V` is minimal if and only if all elements of `I` are connected.
4. We prove `directSum_isInternal_minimal_components` and `directSum_isInternal_minimalSubmodules`:
   if `v` is $\star$-multiplicative with respect to `w`, then `V` is the internal direct sum of its
   minimal submodules `componentSubmodule μ v w c`, each admitting a $\star$-multiplicative basis
   inherited from `v` (`isStarMultiplicativeBasis_component`).
5. We provide concrete non-vacuous witnesses on nontrivial vector spaces over `ℚ`:
   a connected 2-dimensional minimal module (`two_cycle_connected_witness`), a disconnected
   2-component module decomposing into two minimal 1-dimensional submodules
   (`two_component_split_witness`), a separating example showing that a multiplicative basis need
   not be $\star$-multiplicative (`multiplicative_not_minimal_witness`), and an
   infinite-dimensional witness (`inf_dim_parity_witness`).

## Main declarations

- `Papers.arxiv_2403_08779.IsMinimalActionModule`: minimality relative to inherited
  multiplicative bases.
- `Papers.arxiv_2403_08779.IsStarMultiplicativeBasis`: $\star$-multiplicative basis predicate.
- `Papers.arxiv_2403_08779.isMinimalActionModule_iff_forall_isConnected`: characterization of
  minimality in terms of full connectedness of `I`.
- `Papers.arxiv_2403_08779.isMinimalActionModule_component`,
  `Papers.arxiv_2403_08779.isStarMultiplicativeBasis_component`,
  `Papers.arxiv_2403_08779.directSum_isInternal_minimal_components`,
  `Papers.arxiv_2403_08779.directSum_isInternal_minimalSubmodules`: decomposition of `V` into
  minimal submodules admitting inherited $\star$-multiplicative bases.
- `Papers.arxiv_2403_08779.two_cycle_connected_witness`,
  `Papers.arxiv_2403_08779.two_component_split_witness`,
  `Papers.arxiv_2403_08779.multiplicative_not_minimal_witness`,
  `Papers.arxiv_2403_08779.inf_dim_parity_witness`: non-vacuity and sharpness witnesses.

## Source correspondence

- Section 3 (`main.tex`):
  - Definition 5 (minimal module): `IsMinimalActionModule`.
  - Definition 6 ($\star$-multiplicative basis): `IsStarMultiplicativeBasis`.
  - Theorem 2: `isMinimalActionModule_iff_forall_isConnected`.
  - Theorem 3 (minimal-component direct-sum decomposition):
    `directSum_isInternal_minimal_components`, `directSum_isInternal_minimalSubmodules`,
    `isMinimalActionModule_component`, `isStarMultiplicativeBasis_component`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_08779

section MinimalComponents

variable {F V W I J : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- A module `V` over `W` (with action `μ`) admitting a multiplicative basis `v` with respect to
`w` is *minimal* if its only nonzero submodule admitting a multiplicative basis inherited from `v`
is `⊤` (`V` itself). -/
def IsMinimalActionModule (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) : Prop :=
  IsMultiplicativeBasis μ v w ∧
    ∀ Y : Submodule F V, Y ≠ ⊥ → AdmitsInheritedMultiplicativeBasis μ v w Y → Y = ⊤

/-- Definitional unfolding of `IsMinimalActionModule`. -/
theorem isMinimalActionModule_def (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) :
    IsMinimalActionModule μ v w ↔
      IsMultiplicativeBasis μ v w ∧
        ∀ Y : Submodule F V, Y ≠ ⊥ → AdmitsInheritedMultiplicativeBasis μ v w Y → Y = ⊤ :=
  Iff.rfl

/-- A basis `v : Module.Basis I F V` is *$\star$-multiplicative* with respect to
`w : Module.Basis J F W` if it is multiplicative and whenever `b ∈ starOp μ v w a s` for some
`s : J ⊕ J`, we have `v b ∈ LinearMap.range (μ (v a))` (i.e., `v_b ∈ v_a W`). -/
def IsStarMultiplicativeBasis (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) : Prop :=
  IsMultiplicativeBasis μ v w ∧
    ∀ (a b : I) (s : J ⊕ J), b ∈ starOp μ v w a s → v b ∈ LinearMap.range (μ (v a))

/-- Definitional unfolding of `IsStarMultiplicativeBasis`. -/
theorem isStarMultiplicativeBasis_def (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) :
    IsStarMultiplicativeBasis μ v w ↔
      IsMultiplicativeBasis μ v w ∧
        ∀ (a b : I) (s : J ⊕ J), b ∈ starOp μ v w a s → v b ∈ LinearMap.range (μ (v a)) :=
  Iff.rfl

/-- Equivalent formulation of `IsStarMultiplicativeBasis` using `∃ w₀ : W, μ (v a) w₀ = v b`. -/
theorem isStarMultiplicativeBasis_iff_exists_mul (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) :
    IsStarMultiplicativeBasis μ v w ↔
      IsMultiplicativeBasis μ v w ∧
        ∀ (a b : I) (s : J ⊕ J), b ∈ starOp μ v w a s → ∃ w₀ : W, μ (v a) w₀ = v b :=
  Iff.rfl

/-- Every simple module admitting a multiplicative basis is minimal. -/
theorem isMinimalActionModule_of_isSimple {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hv : IsMultiplicativeBasis μ v w) (hsimple : IsSimpleActionModule μ) :
    IsMinimalActionModule μ v w := by
  refine ⟨hv, fun Y hne hY ↦ ?_⟩
  rcases hY with ⟨hact, _, _, _, _⟩
  rcases hsimple Y hact with hbot | htop
  · exact absurd hbot hne
  · exact htop

/-- If `V` is minimal with respect to `v` and `w` (even without $\star$-multiplicativity),
then all elements of `I` are connected. -/
theorem forall_isConnected_of_isMinimalActionModule {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hmin : IsMinimalActionModule μ v w) (i k : I) :
    IsConnected μ v w i k := by
  rcases hmin with ⟨hv, huniq⟩
  let c : IndexQuotient μ v w := Quotient.mk (connectionSetoid μ v w) i
  have htop : componentSubmodule μ v w c = ⊤ :=
    huniq (componentSubmodule μ v w c) (componentSubmodule_ne_bot μ v w c)
      (admitsInheritedMultiplicativeBasis_component hv c)
  have hvk : v k ∈ componentSubmodule μ v w c := by
    rw [htop]
    exact Submodule.mem_top
  have hsupp : ↑(v.repr (v k)).support ⊆ componentClass μ v w c :=
    (v.mem_span_image).mp hvk
  have hk_supp : k ∈ (v.repr (v k)).support := by
    simp
  exact (mem_componentClass_mk_iff μ v w i k).mp (hsupp hk_supp)

private theorem mem_of_mem_phiFold_of_starMultiplicative {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hstar : IsStarMultiplicativeBasis μ v w) {Y : Submodule F V} (hY : IsActionSubmodule μ Y)
    {i₀ : I} (hi₀ : v i₀ ∈ Y) (l : List (J ⊕ J)) {h : I}
    (hh : h ∈ phiFold μ v w {i₀} l) :
    v h ∈ Y := by
  induction l using List.reverseRecOn generalizing h with
  | nil =>
      simp only [phiFold_nil, Set.mem_singleton_iff] at hh
      subst hh
      exact hi₀
  | append_singleton l s ih =>
      rw [mem_phiFold_append_singleton, mem_phiOp_iff] at hh
      rcases hh with ⟨x, hx, hxh⟩
      have hvx : v x ∈ Y := ih hx
      obtain ⟨w₀, hw₀⟩ := hstar.2 x h s hxh
      rw [← hw₀]
      exact hY (v x) hvx w₀

/-- If `V` admits a $\star$-multiplicative basis `v` with respect to `w`, then `V` is minimal if
and only if all elements of `I` are connected. -/
theorem isMinimalActionModule_iff_forall_isConnected {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hstar : IsStarMultiplicativeBasis μ v w) :
    IsMinimalActionModule μ v w ↔ ∀ i k : I, IsConnected μ v w i k := by
  constructor
  · exact forall_isConnected_of_isMinimalActionModule
  · intro hall
    refine ⟨hstar.1, fun Y hne hY ↦ ?_⟩
    rw [admitsInheritedMultiplicativeBasis_iff_exists_span hstar.1] at hY
    rcases hY with ⟨hact, IY, rfl⟩
    have hIY_ne : IY.Nonempty := by
      by_contra hbot
      rw [Set.not_nonempty_iff_eq_empty] at hbot
      apply hne
      simp [hbot]
    rcases hIY_ne with ⟨i₀, hi₀⟩
    have hvi₀ : v i₀ ∈ Submodule.span F (v '' IY) :=
      Submodule.subset_span ⟨i₀, hi₀, rfl⟩
    rw [eq_top_iff]
    intro x _
    have hx_span : x ∈ Submodule.span F (Set.range v) := by
      rw [v.span_eq]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_span
    · rintro _ ⟨k, rfl⟩
      rcases hall i₀ k with rfl | ⟨l, hl⟩
      · exact hvi₀
      · rw [isConnectionList_iff] at hl
        exact mem_of_mem_phiFold_of_starMultiplicative hstar hact hvi₀ l hl.2
    · exact Submodule.zero_mem _
    · intro x₁ x₂ _ _ hx₁ hx₂
      exact Submodule.add_mem _ hx₁ hx₂
    · intro a x₀ _ hx₀
      exact Submodule.smul_mem _ a hx₀

private theorem starOp_component_subset {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W} (hv : IsMultiplicativeBasis μ v w)
    (c : IndexQuotient μ v w) (a b : componentClass μ v w c) (s : J ⊕ J)
    (hb : b ∈ starOp (restrictAction μ (isActionSubmodule_component hv c))
      (componentBasis μ v w c) w a s) :
    b.1 ∈ starOp μ v w a.1 s := by
  cases s with
  | inl j =>
      rw [mem_starOp_inl_iff] at hb ⊢
      rcases hb with ⟨hne, hspan⟩
      refine ⟨?_, ?_⟩
      · intro h0
        apply hne
        ext
        simp [h0]
      · rw [Submodule.mem_span_singleton] at hspan ⊢
        rcases hspan with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        have hv0 := congr_arg Subtype.val hr
        simpa using hv0
  | inr j =>
      rw [mem_starOp_inr_iff] at hb ⊢
      rcases hb with ⟨hne, hspan⟩
      refine ⟨?_, ?_⟩
      · intro h0
        apply hne
        ext
        simp [h0]
      · rw [Submodule.mem_span_singleton] at hspan ⊢
        rcases hspan with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        have hv0 := congr_arg Subtype.val hr
        simpa using hv0

private theorem starOp_subset_component {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (c : IndexQuotient μ v w) {a : componentClass μ v w c} {k : I} {s : J ⊕ J}
    (hk : k ∈ starOp μ v w a.1 s) :
    k ∈ componentClass μ v w c := by
  have hconn : IsConnected μ v w a.1 k :=
    Or.inr ⟨[s], isConnectionList_singleton μ v w hk⟩
  rw [mem_componentClass_iff]
  have ha := a.2
  rw [mem_componentClass_iff] at ha
  rw [← ha, Quotient.eq]
  exact isConnected_symm hconn

private theorem isStarMultiplicativeBasis_component_aux {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hstar : IsStarMultiplicativeBasis μ v w) (c : IndexQuotient μ v w) :
    IsStarMultiplicativeBasis
      (restrictAction μ (isActionSubmodule_component hstar.1 c))
      (componentBasis μ v w c) w := by
  refine ⟨isMultiplicativeBasis_spanBasis hstar.1 (componentClass μ v w c)
    (isActionSubmodule_component hstar.1 c), fun a b s hb ↦ ?_⟩
  have hab := starOp_component_subset hstar.1 c a b s hb
  obtain ⟨w₀, hw₀⟩ := hstar.2 a.1 b.1 s hab
  refine ⟨w₀, Subtype.ext ?_⟩
  simp [hw₀]

/-- A submodule `Y` admits an inherited $\star$-multiplicative basis if `Y` is an action
submodule admitting a basis `bY : Module.Basis S F Y` consisting of vectors `v s` (`s ∈ S`) which
is $\star$-multiplicative with respect to `w`. -/
def AdmitsInheritedStarMultiplicativeBasis (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) (Y : Submodule F V) : Prop :=
  ∃ (hY : IsActionSubmodule μ Y) (S : Set I) (bY : Module.Basis S F Y),
    (∀ s : S, (bY s : V) = v s.1) ∧ IsStarMultiplicativeBasis (restrictAction μ hY) bY w

/-- Definitional unfolding of `AdmitsInheritedStarMultiplicativeBasis`. -/
theorem admitsInheritedStarMultiplicativeBasis_def (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) (Y : Submodule F V) :
    AdmitsInheritedStarMultiplicativeBasis μ v w Y ↔
      ∃ (hY : IsActionSubmodule μ Y) (S : Set I) (bY : Module.Basis S F Y),
        (∀ s : S, (bY s : V) = v s.1) ∧ IsStarMultiplicativeBasis (restrictAction μ hY) bY w :=
  Iff.rfl

/-- Each `componentSubmodule μ v w c` admits a $\star$-multiplicative basis inherited from `v`. -/
theorem isStarMultiplicativeBasis_component {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hstar : IsStarMultiplicativeBasis μ v w) (c : IndexQuotient μ v w) :
    AdmitsInheritedStarMultiplicativeBasis μ v w (componentSubmodule μ v w c) :=
  ⟨isActionSubmodule_component hstar.1 c, componentClass μ v w c,
    componentBasis μ v w c, fun s ↦ coe_componentBasis_apply μ v w c s,
    isStarMultiplicativeBasis_component_aux hstar c⟩

private theorem phiFold_component_of_phiFold {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hstar : IsStarMultiplicativeBasis μ v w) (c : IndexQuotient μ v w)
    (U : Set (componentClass μ v w c)) (l : List (J ⊕ J)) :
    ∀ x : I, x ∈ phiFold μ v w (Subtype.val '' U) l →
      ∃ y : componentClass μ v w c, y.1 = x ∧
        y ∈ phiFold (restrictAction μ (isActionSubmodule_component hstar.1 c))
          (componentBasis μ v w c) w U l := by
  induction l using List.reverseRecOn with
  | nil =>
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      exact ⟨y, rfl, hy⟩
  | append_singleton l s ih =>
      intro x hx
      rw [mem_phiFold_append_singleton, mem_phiOp_iff] at hx
      rcases hx with ⟨z, hz, hzx⟩
      obtain ⟨y, rfl, hy⟩ := ih z hz
      have hx_cls : x ∈ componentClass μ v w c := starOp_subset_component c hzx
      refine ⟨⟨x, hx_cls⟩, rfl, ?_⟩
      rw [mem_phiFold_append_singleton, mem_phiOp_iff]
      refine ⟨y, hy, ?_⟩
      cases s with
      | inl j =>
          rw [mem_starOp_inl_iff] at hzx ⊢
          rcases hzx with ⟨hne, hspan⟩
          refine ⟨?_, ?_⟩
          · intro h0
            apply hne
            have hval := congr_arg Subtype.val h0
            simpa using hval
          · rw [Submodule.mem_span_singleton] at hspan ⊢
            rcases hspan with ⟨r, hr⟩
            exact ⟨r, Subtype.ext (by simpa using hr)⟩
      | inr j =>
          rw [mem_starOp_inr_iff] at hzx ⊢
          rcases hzx with ⟨hne, hspan⟩
          refine ⟨?_, ?_⟩
          · intro h0
            apply hne
            have hval := congr_arg Subtype.val h0
            simpa using hval
          · rw [Submodule.mem_span_singleton] at hspan ⊢
            rcases hspan with ⟨r, hr⟩
            exact ⟨r, Subtype.ext (by simpa using hr)⟩

/-- Each component submodule `componentSubmodule μ v w c` is minimal with respect to its
inherited basis `componentBasis μ v w c`. -/
theorem isMinimalActionModule_component {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hstar : IsStarMultiplicativeBasis μ v w) (c : IndexQuotient μ v w) :
    IsMinimalActionModule
      (restrictAction μ (isActionSubmodule_component hstar.1 c))
      (componentBasis μ v w c) w := by
  rw [isMinimalActionModule_iff_forall_isConnected
    (isStarMultiplicativeBasis_component_aux hstar c)]
  intro a b
  have hconn : IsConnected μ v w a.1 b.1 := by
    have ha := a.2
    have hb := b.2
    rw [mem_componentClass_iff] at ha hb
    exact Quotient.exact (ha.trans hb.symm)
  rcases hconn with hab | ⟨l, hl⟩
  · left
    exact Subtype.ext hab
  · right
    rw [isConnectionList_iff] at hl
    refine ⟨l, ?_⟩
    rw [isConnectionList_iff]
    refine ⟨hl.1, ?_⟩
    have himg : Subtype.val '' ({a} : Set (componentClass μ v w c)) = {a.1} := by
      simp
    have hfold : b.1 ∈ phiFold μ v w (Subtype.val '' ({a} : Set (componentClass μ v w c))) l := by
      rw [himg]
      exact hl.2
    obtain ⟨y, hy_val, hy_mem⟩ :=
      phiFold_component_of_phiFold hstar c {a} l b.1 hfold
    have hy_eq : y = b := Subtype.ext hy_val
    rwa [← hy_eq]

/-- If `V` admits a $\star$-multiplicative basis `v` with respect to `w`, then `V` decomposes as
the internal direct sum of its component submodules `componentSubmodule μ v w c`, each of which is
minimal (with respect to its inherited basis) and admits a $\star$-multiplicative basis inherited
from `v`. -/
theorem directSum_isInternal_minimal_components
    {μ : V →ₗ[F] W →ₗ[F] V} {v : Module.Basis I F V} {w : Module.Basis J F W}
    [DecidableEq (IndexQuotient μ v w)]
    (hstar : IsStarMultiplicativeBasis μ v w) :
    DirectSum.IsInternal (componentSubmodule μ v w) ∧
      ∀ c : IndexQuotient μ v w,
        IsActionSubmodule μ (componentSubmodule μ v w c) ∧
          IsMinimalActionModule
            (restrictAction μ (isActionSubmodule_component hstar.1 c))
            (componentBasis μ v w c) w ∧
          AdmitsInheritedStarMultiplicativeBasis μ v w (componentSubmodule μ v w c) :=
  ⟨directSum_isInternal_components μ v w,
    fun c ↦ ⟨isActionSubmodule_component hstar.1 c,
      isMinimalActionModule_component hstar c,
      isStarMultiplicativeBasis_component hstar c⟩⟩

/-- A submodule `Y : Submodule F V` is a minimal submodule admitting an inherited multiplicative
basis if `Y ≠ ⊥`, `AdmitsInheritedMultiplicativeBasis μ v w Y`, and any nonzero submodule
`Z ≤ Y` admitting an inherited multiplicative basis equals `Y`. -/
def IsMinimalInheritedSubmodule (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) (Y : Submodule F V) : Prop :=
  Y ≠ ⊥ ∧ AdmitsInheritedMultiplicativeBasis μ v w Y ∧
    ∀ Z : Submodule F V, Z ≤ Y → Z ≠ ⊥ → AdmitsInheritedMultiplicativeBasis μ v w Z → Z = Y

private theorem exists_componentSubmodule_le_of_admits {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hstar : IsStarMultiplicativeBasis μ v w) {Y : Submodule F V}
    (hY_ne : Y ≠ ⊥) (hY_inh : AdmitsInheritedMultiplicativeBasis μ v w Y) :
    ∃ c : IndexQuotient μ v w, componentSubmodule μ v w c ≤ Y := by
  rw [admitsInheritedMultiplicativeBasis_iff_exists_span hstar.1] at hY_inh
  rcases hY_inh with ⟨hact, S, rfl⟩
  have hS_ne : S.Nonempty := by
    by_contra hbot
    rw [Set.not_nonempty_iff_eq_empty] at hbot
    apply hY_ne
    simp [hbot]
  rcases hS_ne with ⟨i₀, hi₀⟩
  have hvi₀ : v i₀ ∈ Submodule.span F (v '' S) :=
    Submodule.subset_span ⟨i₀, hi₀, rfl⟩
  refine ⟨Quotient.mk (connectionSetoid μ v w) i₀, ?_⟩
  rw [componentSubmodule_def, Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩
  have hk_conn : IsConnected μ v w i₀ k := (mem_componentClass_mk_iff μ v w i₀ k).mp hk
  rcases hk_conn with rfl | ⟨l, hl⟩
  · exact hvi₀
  · rw [isConnectionList_iff] at hl
    exact mem_of_mem_phiFold_of_starMultiplicative hstar hact hvi₀ l hl.2

/-- When `v` is $\star$-multiplicative with respect to `w`, a submodule `Y` is a minimal nonzero
submodule admitting an inherited multiplicative basis iff `Y = componentSubmodule μ v w c`
for some `c : IndexQuotient μ v w`. -/
theorem isMinimalInheritedSubmodule_iff_exists_component {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hstar : IsStarMultiplicativeBasis μ v w) (Y : Submodule F V) :
    IsMinimalInheritedSubmodule μ v w Y ↔
      ∃ c : IndexQuotient μ v w, Y = componentSubmodule μ v w c := by
  constructor
  · rintro ⟨hne, hinh, hmin⟩
    obtain ⟨c, hle⟩ := exists_componentSubmodule_le_of_admits hstar hne hinh
    exact ⟨c, (hmin (componentSubmodule μ v w c) hle (componentSubmodule_ne_bot μ v w c)
      (admitsInheritedMultiplicativeBasis_component hstar.1 c)).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨componentSubmodule_ne_bot μ v w c,
      admitsInheritedMultiplicativeBasis_component hstar.1 c, fun Z hZ_le hZ_ne hZ_inh ↦ ?_⟩
    obtain ⟨c', hc'_le⟩ := exists_componentSubmodule_le_of_admits hstar hZ_ne hZ_inh
    obtain ⟨i, rfl⟩ := Quotient.exists_rep c'
    have hvi_mem : v i ∈ componentSubmodule μ v w c :=
      hZ_le (hc'_le (basis_mem_componentSubmodule μ v w i))
    have hi_cls : i ∈ componentClass μ v w c := (v.mem_span_image).mp hvi_mem (by simp)
    have hceq : Quotient.mk (connectionSetoid μ v w) i = c := hi_cls
    rw [hceq] at hc'_le
    exact le_antisymm hZ_le hc'_le

/-- If `V` admits a $\star$-multiplicative basis `v` with respect to `w`, then `V` is the internal
direct sum of the family of all minimal nonzero submodules admitting an inherited multiplicative
basis, and each one admits an inherited $\star$-multiplicative basis. -/
theorem directSum_isInternal_minimalSubmodules
    {μ : V →ₗ[F] W →ₗ[F] V} {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hstar : IsStarMultiplicativeBasis μ v w)
    [DecidableEq {Y : Submodule F V // IsMinimalInheritedSubmodule μ v w Y}] :
    DirectSum.IsInternal
        (fun Y : {Y : Submodule F V // IsMinimalInheritedSubmodule μ v w Y} ↦ Y.1) ∧
      ∀ Y : {Y : Submodule F V // IsMinimalInheritedSubmodule μ v w Y},
        AdmitsInheritedStarMultiplicativeBasis μ v w Y.1 := by
  classical
  let e : IndexQuotient μ v w ≃
      {Y : Submodule F V // IsMinimalInheritedSubmodule μ v w Y} :=
    { toFun := fun c ↦ ⟨componentSubmodule μ v w c,
        (isMinimalInheritedSubmodule_iff_exists_component hstar _).mpr ⟨c, rfl⟩⟩
      invFun := fun Y ↦
        Classical.choose ((isMinimalInheritedSubmodule_iff_exists_component hstar Y.1).mp Y.2)
      left_inv := fun c ↦ by
        apply componentSubmodule_injective μ v w
        exact (Classical.choose_spec
          ((isMinimalInheritedSubmodule_iff_exists_component hstar
            (componentSubmodule μ v w c)).mp
            ((isMinimalInheritedSubmodule_iff_exists_component hstar _).mpr ⟨c, rfl⟩))).symm
      right_inv := fun Y ↦ Subtype.ext
        (Classical.choose_spec
          ((isMinimalInheritedSubmodule_iff_exists_component hstar Y.1).mp Y.2)).symm }
  have he_val : ∀ c : IndexQuotient μ v w, (e c).1 = componentSubmodule μ v w c := fun _ ↦ rfl
  have hdec := directSum_isInternal_components μ v w
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hdec ⊢
  rcases hdec with ⟨hind, hsup⟩
  refine ⟨⟨?_, ?_⟩, fun Y ↦ ?_⟩
  · rw [iSupIndep] at hind ⊢
    intro Y
    obtain ⟨c, rfl⟩ := e.surjective Y
    have hle : (⨆ Y' ≠ e c, Y'.1) ≤ ⨆ d ≠ c, componentSubmodule μ v w d := by
      refine iSup₂_le fun Y' hY' ↦ ?_
      obtain ⟨d, rfl⟩ := e.surjective Y'
      have hdc : d ≠ c := fun h ↦ hY' (congr_arg e h)
      rw [he_val d]
      exact le_iSup_of_le d (le_iSup (fun _ ↦ componentSubmodule μ v w d) hdc)
    rw [he_val c]
    exact (hind c).mono_right hle
  · rw [← hsup]
    apply le_antisymm
    · exact iSup_le fun Y ↦
        let ⟨c, hc⟩ := (isMinimalInheritedSubmodule_iff_exists_component hstar Y.1).mp Y.2
        hc ▸ le_iSup (componentSubmodule μ v w) c
    · refine iSup_le fun c ↦ ?_
      rw [← he_val c]
      exact le_iSup
        (fun Y : {Y : Submodule F V // IsMinimalInheritedSubmodule μ v w Y} ↦ Y.1) (e c)
  · obtain ⟨c, hc⟩ := (isMinimalInheritedSubmodule_iff_exists_component hstar Y.1).mp Y.2
    rw [hc]
    exact isStarMultiplicativeBasis_component hstar c

end MinimalComponents

section Witnesses

/-- Concrete non-vacuous witness of a 2-dimensional $\mathbb{Q}$-module over a 1-dimensional
$\mathbb{Q}$-space admitting a $\star$-multiplicative basis (`v 0 * w 0 = v 1`, `v 1 * w 0 = v 0`)
whose two basis vectors are connected, so the module is minimal. -/
noncomputable def twoCycleConnectedAction :
    (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  actionOfMaps (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1))
    (fun p ↦ if p.1 = 0 then 1 else 0) (fun _ ↦ (1 : ℚ))

/-- Concrete witness showing `twoCycleConnectedAction` admits a $\star$-multiplicative basis and
is a minimal module over `Fin 1 → ℚ`. -/
theorem two_cycle_connected_witness :
    IsStarMultiplicativeBasis twoCycleConnectedAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) ∧
      IsMinimalActionModule twoCycleConnectedAction
        (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) := by
  have hmult : IsMultiplicativeBasis twoCycleConnectedAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) :=
    isMultiplicativeBasis_actionOfMaps _ _ _ _
  have hstar : IsStarMultiplicativeBasis twoCycleConnectedAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) := by
    refine ⟨hmult, fun a b s hab ↦ ?_⟩
    cases s with
    | inl j =>
        rw [mem_starOp_inl_iff] at hab
        have hb : b = (if a = 0 then 1 else 0) := by
          refine unique_index_of_mem_span_singleton (Pi.basisFun ℚ (Fin 2)) hab.1 hab.2 ?_
          rw [twoCycleConnectedAction, actionOfMaps_apply, Submodule.mem_span_singleton]
          exact ⟨1, rfl⟩
        subst hb
        refine ⟨Pi.basisFun ℚ (Fin 1) j, ?_⟩
        rw [twoCycleConnectedAction, actionOfMaps_apply, one_smul]
    | inr j =>
        rw [mem_starOp_inr_iff] at hab
        have ha : a = (if b = 0 then 1 else 0) := by
          refine unique_index_of_mem_span_singleton (Pi.basisFun ℚ (Fin 2)) hab.1 hab.2 ?_
          rw [twoCycleConnectedAction, actionOfMaps_apply, Submodule.mem_span_singleton]
          exact ⟨1, rfl⟩
        have hb_eq : b = (if a = 0 then 1 else 0) := by
          subst ha
          fin_cases b <;> rfl
        subst hb_eq
        refine ⟨Pi.basisFun ℚ (Fin 1) j, ?_⟩
        rw [twoCycleConnectedAction, actionOfMaps_apply, one_smul]
  refine ⟨hstar, (isMinimalActionModule_iff_forall_isConnected hstar).mpr fun i k ↦ ?_⟩
  fin_cases i <;> fin_cases k
  · exact isConnected_refl _ _ _ 0
  · refine Or.inr ⟨[Sum.inl 0], isConnectionList_singleton _ _ _ ?_⟩
    rw [mem_starOp_inl_iff, twoCycleConnectedAction, actionOfMaps_apply, one_smul]
    refine ⟨(Pi.basisFun ℚ (Fin 2)).ne_zero _, ?_⟩
    exact Submodule.subset_span (Set.mem_singleton _)
  · refine Or.inr ⟨[Sum.inl 0], isConnectionList_singleton _ _ _ ?_⟩
    rw [mem_starOp_inl_iff, twoCycleConnectedAction, actionOfMaps_apply, one_smul]
    refine ⟨(Pi.basisFun ℚ (Fin 2)).ne_zero _, ?_⟩
    exact Submodule.subset_span (Set.mem_singleton _)
  · exact isConnected_refl _ _ _ 1

/-- Concrete non-vacuous witness of a 2-dimensional $\mathbb{Q}$-module with two distinct
connected components (`e 0 * w 0 = e 0` and `e 1 * w 0 = 2 e 1`), illustrating a non-minimal
decomposition into two nontrivial minimal submodules. -/
noncomputable def twoComponentSplitAction :
    (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  actionOfMaps (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1))
    (fun p ↦ p.1) (fun p ↦ if p.1 = 0 then 1 else 2)

/-- Concrete witness showing `twoComponentSplitAction` admits a $\star$-multiplicative basis with
disconnected indices `0` and `1`, so it is not minimal. -/
theorem two_component_split_witness :
    IsStarMultiplicativeBasis twoComponentSplitAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) ∧
      ¬ IsConnected twoComponentSplitAction
        (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) (0 : Fin 2) 1 ∧
      ¬ IsMinimalActionModule twoComponentSplitAction
        (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) := by
  have hmult : IsMultiplicativeBasis twoComponentSplitAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) :=
    isMultiplicativeBasis_actionOfMaps _ _ _ _
  have hstar : IsStarMultiplicativeBasis twoComponentSplitAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) := by
    refine ⟨hmult, fun a b s hab ↦ ?_⟩
    have heq : a = b := by
      cases s with
      | inl j =>
          rw [mem_starOp_inl_iff] at hab
          refine (unique_index_of_mem_span_singleton
            (Pi.basisFun ℚ (Fin 2)) hab.1 hab.2 ?_).symm
          rw [twoComponentSplitAction, actionOfMaps_apply, Submodule.mem_span_singleton]
          exact ⟨if a = 0 then 1 else 2, rfl⟩
      | inr j =>
          rw [mem_starOp_inr_iff] at hab
          refine unique_index_of_mem_span_singleton (Pi.basisFun ℚ (Fin 2)) hab.1 hab.2 ?_
          rw [twoComponentSplitAction, actionOfMaps_apply, Submodule.mem_span_singleton]
          exact ⟨if b = 0 then 1 else 2, rfl⟩
    subst heq
    fin_cases a
    · refine ⟨Pi.basisFun ℚ (Fin 1) 0, ?_⟩
      rw [twoComponentSplitAction, actionOfMaps_apply]
      simp
    · refine ⟨(2⁻¹ : ℚ) • Pi.basisFun ℚ (Fin 1) 0, ?_⟩
      rw [map_smul, twoComponentSplitAction, actionOfMaps_apply]
      simp
  have hnot : ¬ IsConnected twoComponentSplitAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) (0 : Fin 2) 1 := by
    intro hconn
    rcases hconn with h01 | ⟨l, hl⟩
    · exact absurd h01 (by decide)
    · rw [isConnectionList_iff] at hl
      have hsub : ∀ U : Set (Fin 2), U ⊆ {0} → ∀ m : List (Fin 1 ⊕ Fin 1),
          phiFold twoComponentSplitAction (Pi.basisFun ℚ (Fin 2))
            (Pi.basisFun ℚ (Fin 1)) U m ⊆ {0} := by
        intro U hU m
        induction m generalizing U with
        | nil => exact hU
        | cons s m ih =>
            refine ih _ ?_
            intro x hx
            rw [mem_phiOp_iff] at hx
            rcases hx with ⟨y, hy, hyx⟩
            have hy0 : y = 0 := hU hy
            subst hy0
            cases s with
            | inl j =>
                rw [mem_starOp_inl_iff] at hyx
                refine unique_index_of_mem_span_singleton
                  (Pi.basisFun ℚ (Fin 2)) hyx.1 hyx.2 ?_
                rw [twoComponentSplitAction, actionOfMaps_apply, Submodule.mem_span_singleton]
                exact ⟨1, rfl⟩
            | inr j =>
                rw [mem_starOp_inr_iff] at hyx
                refine (unique_index_of_mem_span_singleton
                  (Pi.basisFun ℚ (Fin 2)) hyx.1 hyx.2 ?_).symm
                rw [twoComponentSplitAction, actionOfMaps_apply, Submodule.mem_span_singleton]
                exact ⟨if x = 0 then 1 else 2, rfl⟩
      have h10 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) :=
        hsub {0} Set.Subset.rfl l hl.2
      exact absurd h10 (by decide)
  refine ⟨hstar, hnot, fun hmin ↦ hnot (forall_isConnected_of_isMinimalActionModule hmin 0 1)⟩

/-- Concrete bilinear action `v 0 * w 0 = v 1` and `v 1 * w 0 = 0`, separating multiplicative
bases from $\star$-multiplicative bases. -/
noncomputable def oneStepNilpotentAction :
    (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  actionOfMaps (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1))
    (fun p ↦ if p.1 = 0 then 1 else 0) (fun p ↦ if p.1 = 0 then 1 else 0)

/-- Sharpness witness: for `oneStepNilpotentAction` (`v 0 * w 0 = v 1`, `v 1 * w 0 = 0`), all
indices in `Fin 2` are connected (`0 ~ 1`) and `v` is a multiplicative basis, yet
`Submodule.span ℚ {v 1}` is a nonzero proper action submodule with an inherited multiplicative
basis, so `V` is neither minimal nor $\star$-multiplicative. -/
theorem multiplicative_not_minimal_witness :
    IsMultiplicativeBasis oneStepNilpotentAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) ∧
      (∀ i k : Fin 2, IsConnected oneStepNilpotentAction
        (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) i k) ∧
      ¬ IsMinimalActionModule oneStepNilpotentAction
        (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) ∧
      ¬ IsStarMultiplicativeBasis oneStepNilpotentAction
        (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) := by
  have hmult : IsMultiplicativeBasis oneStepNilpotentAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) :=
    isMultiplicativeBasis_actionOfMaps _ _ _ _
  have hconn : ∀ i k : Fin 2, IsConnected oneStepNilpotentAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) i k := by
    have h01 : IsConnected oneStepNilpotentAction
        (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) 0 1 := by
      refine Or.inr ⟨[Sum.inl 0], isConnectionList_singleton _ _ _ ?_⟩
      rw [mem_starOp_inl_iff, oneStepNilpotentAction, actionOfMaps_apply]
      simp only [ite_true, one_smul, ne_eq, Submodule.mem_span_singleton]
      exact ⟨(Pi.basisFun ℚ (Fin 2)).ne_zero 1, ⟨1, one_smul _ _⟩⟩
    intro i k
    fin_cases i <;> fin_cases k
    · exact isConnected_refl _ _ _ 0
    · exact h01
    · exact isConnected_symm h01
    · exact isConnected_refl _ _ _ 1
  let Y : Submodule ℚ (Fin 2 → ℚ) :=
    Submodule.span ℚ (Pi.basisFun ℚ (Fin 2) '' ({1} : Set (Fin 2)))
  have hY_act : IsActionSubmodule oneStepNilpotentAction Y := by
    intro y hy w₀
    have hy1 : y ∈ Submodule.span ℚ {Pi.basisFun ℚ (Fin 2) 1} := by
      simpa [Y, Set.image_singleton] using hy
    rw [Submodule.mem_span_singleton] at hy1
    rcases hy1 with ⟨c, rfl⟩
    have hw0 : Finsupp.linearCombination ℚ (Pi.basisFun ℚ (Fin 1))
        ((Pi.basisFun ℚ (Fin 1)).repr w₀) = w₀ :=
      (Pi.basisFun ℚ (Fin 1)).linearCombination_repr w₀
    rw [← hw0, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    fin_cases j
    rw [map_smul, map_smul, LinearMap.smul_apply, oneStepNilpotentAction, actionOfMaps_apply]
    simp
  have hY_inh : AdmitsInheritedMultiplicativeBasis oneStepNilpotentAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) Y :=
    (admitsInheritedMultiplicativeBasis_iff_exists_span hmult Y).mpr ⟨hY_act, {1}, rfl⟩
  have hY_ne_bot : Y ≠ ⊥ := by
    intro hbot
    have hmem : Pi.basisFun ℚ (Fin 2) 1 ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) := by
      rw [← hbot]
      exact Submodule.subset_span ⟨1, rfl, rfl⟩
    rw [Submodule.mem_bot] at hmem
    exact (Pi.basisFun ℚ (Fin 2)).ne_zero 1 hmem
  have hY_ne_top : Y ≠ ⊤ := by
    intro htop
    have h0mem : Pi.basisFun ℚ (Fin 2) 0 ∈ Y := by
      rw [htop]
      exact Submodule.mem_top
    have h0span : Pi.basisFun ℚ (Fin 2) 0 ∈ Submodule.span ℚ {Pi.basisFun ℚ (Fin 2) 1} := by
      simpa [Y, Set.image_singleton] using h0mem
    rw [Submodule.mem_span_singleton] at h0span
    rcases h0span with ⟨c, hc⟩
    have h00 := congr_fun hc 0
    simp [Pi.basisFun] at h00
  have hnot_min : ¬ IsMinimalActionModule oneStepNilpotentAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) :=
    fun hmin ↦ hY_ne_top (hmin.2 Y hY_ne_bot hY_inh)
  have hnot_star : ¬ IsStarMultiplicativeBasis oneStepNilpotentAction
      (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 1)) :=
    fun hstar ↦ hnot_min ((isMinimalActionModule_iff_forall_isConnected hstar).mpr hconn)
  exact ⟨hmult, hconn, hnot_min, hnot_star⟩

/-- Infinite-dimensional witness on `ℕ →₀ ℚ` over `Fin 1 → ℚ`: parity pairs `2m ↔ 2m + 1`
form an infinite family of minimal 2-dimensional submodules whose internal direct sum is all of
`ℕ →₀ ℚ`. -/
noncomputable def infDimParityAction :
    (ℕ →₀ ℚ) →ₗ[ℚ] (Fin 1 → ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
  actionOfMaps (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ)) (Pi.basisFun ℚ (Fin 1))
    (fun p ↦ if p.1 % 2 = 0 then p.1 + 1 else p.1 - 1) (fun _ ↦ (1 : ℚ))

/-- Infinite-dimensional witness showing `infDimParityAction` on `ℕ →₀ ℚ` has a
$\star$-multiplicative basis decomposing into countably many 2-dimensional parity components. -/
theorem inf_dim_parity_witness :
    IsStarMultiplicativeBasis infDimParityAction
      (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ)) (Pi.basisFun ℚ (Fin 1)) ∧
      (∀ (m : ℕ), IsConnected infDimParityAction
        (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
        (Pi.basisFun ℚ (Fin 1)) (2 * m) (2 * m + 1)) ∧
      ¬ IsConnected infDimParityAction
        (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ)) (Pi.basisFun ℚ (Fin 1)) 0 2 ∧
      ∀ [DecidableEq (IndexQuotient infDimParityAction
        (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ)) (Pi.basisFun ℚ (Fin 1)))],
        DirectSum.IsInternal (componentSubmodule infDimParityAction
          (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ)) (Pi.basisFun ℚ (Fin 1))) := by
  let vN : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  have hmult : IsMultiplicativeBasis infDimParityAction vN (Pi.basisFun ℚ (Fin 1)) :=
    isMultiplicativeBasis_actionOfMaps _ _ _ _
  have hstar : IsStarMultiplicativeBasis infDimParityAction vN (Pi.basisFun ℚ (Fin 1)) := by
    refine ⟨hmult, fun a b s hab ↦ ?_⟩
    have hinv : ∀ n : ℕ,
        (if (if n % 2 = 0 then n + 1 else n - 1) % 2 = 0
          then (if n % 2 = 0 then n + 1 else n - 1) + 1
          else (if n % 2 = 0 then n + 1 else n - 1) - 1) = n := by
      intro n
      by_cases hn : n % 2 = 0
      · simp [hn]
        omega
      · have h1 : (n - 1) % 2 = 0 := by omega
        simp [hn, h1]
        omega
    cases s with
    | inl j =>
        rw [mem_starOp_inl_iff] at hab
        have hspan : infDimParityAction (vN a) (Pi.basisFun ℚ (Fin 1) j) ∈
            Submodule.span ℚ {vN (if a % 2 = 0 then a + 1 else a - 1)} := by
          rw [infDimParityAction, actionOfMaps_apply, Submodule.mem_span_singleton]
          exact ⟨1, rfl⟩
        have hb : b = (if a % 2 = 0 then a + 1 else a - 1) :=
          unique_index_of_mem_span_singleton vN hab.1 hab.2 hspan
        subst hb
        refine ⟨Pi.basisFun ℚ (Fin 1) j, ?_⟩
        rw [infDimParityAction, actionOfMaps_apply, one_smul]
    | inr j =>
        rw [mem_starOp_inr_iff] at hab
        have hspan : infDimParityAction (vN b) (Pi.basisFun ℚ (Fin 1) j) ∈
            Submodule.span ℚ {vN (if b % 2 = 0 then b + 1 else b - 1)} := by
          rw [infDimParityAction, actionOfMaps_apply, Submodule.mem_span_singleton]
          exact ⟨1, rfl⟩
        have ha : a = (if b % 2 = 0 then b + 1 else b - 1) :=
          unique_index_of_mem_span_singleton vN hab.1 hab.2 hspan
        have hb : b = (if a % 2 = 0 then a + 1 else a - 1) := by
          rw [ha, hinv]
        subst hb
        refine ⟨Pi.basisFun ℚ (Fin 1) j, ?_⟩
        rw [infDimParityAction, actionOfMaps_apply, one_smul]
  have h2m : ∀ m : ℕ, IsConnected infDimParityAction vN (Pi.basisFun ℚ (Fin 1))
      (2 * m) (2 * m + 1) := by
    intro m
    refine Or.inr ⟨[Sum.inl 0], isConnectionList_singleton _ _ _ ?_⟩
    rw [mem_starOp_inl_iff, infDimParityAction, actionOfMaps_apply, one_smul]
    have hmod : (2 * m) % 2 = 0 := by omega
    refine ⟨vN.ne_zero _, ?_⟩
    simp only [hmod, ite_true]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hnot02 : ¬ IsConnected infDimParityAction vN (Pi.basisFun ℚ (Fin 1)) 0 2 := by
    intro hconn
    rcases hconn with h02 | ⟨l, hl⟩
    · exact absurd h02 (by omega)
    · rw [isConnectionList_iff] at hl
      have hsub : ∀ U : Set ℕ, U ⊆ ({0, 1} : Set ℕ) → ∀ m : List (Fin 1 ⊕ Fin 1),
          phiFold infDimParityAction vN (Pi.basisFun ℚ (Fin 1)) U m ⊆ ({0, 1} : Set ℕ) := by
        intro U hU m
        induction m generalizing U with
        | nil => exact hU
        | cons s m ih =>
            refine ih _ ?_
            intro x hx
            rw [mem_phiOp_iff] at hx
            rcases hx with ⟨y, hy, hyx⟩
            have hy01 : y ∈ ({0, 1} : Set ℕ) := hU hy
            cases s with
            | inl j =>
                rw [mem_starOp_inl_iff] at hyx
                have hspan : infDimParityAction (vN y) (Pi.basisFun ℚ (Fin 1) j) ∈
                    Submodule.span ℚ {vN (if y % 2 = 0 then y + 1 else y - 1)} := by
                  rw [infDimParityAction, actionOfMaps_apply, Submodule.mem_span_singleton]
                  exact ⟨1, rfl⟩
                have hx_eq : x = (if y % 2 = 0 then y + 1 else y - 1) :=
                  unique_index_of_mem_span_singleton vN hyx.1 hyx.2 hspan
                subst hx_eq
                rcases hy01 with rfl | rfl <;> simp
            | inr j =>
                rw [mem_starOp_inr_iff] at hyx
                have hspan : infDimParityAction (vN x) (Pi.basisFun ℚ (Fin 1) j) ∈
                    Submodule.span ℚ {vN (if x % 2 = 0 then x + 1 else x - 1)} := by
                  rw [infDimParityAction, actionOfMaps_apply, Submodule.mem_span_singleton]
                  exact ⟨1, rfl⟩
                have hy_eq : y = (if x % 2 = 0 then x + 1 else x - 1) :=
                  unique_index_of_mem_span_singleton vN hyx.1 hyx.2 hspan
                rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy01 ⊢
                by_cases hx0 : x % 2 = 0
                · have hxy : y = x + 1 := by simpa [hx0] using hy_eq
                  rcases hy01 with rfl | rfl <;> omega
                · have hxy : y = x - 1 := by simpa [hx0] using hy_eq
                  rcases hy01 with rfl | rfl <;> omega
      have h201 : (2 : ℕ) ∈ ({0, 1} : Set ℕ) := hsub {0} (by simp) l hl.2
      simp at h201
  exact ⟨hstar, h2m, hnot02, fun {_} ↦ directSum_isInternal_components _ _ _⟩

end Witnesses

end Papers.arxiv_2403_08779

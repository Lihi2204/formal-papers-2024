module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.StoneExtensions
public import Papers.arxiv_2404_13480.Witnesses
public import Papers.arxiv_2404_13480.UltrafilterFrame

/-!
# Representation Theorem for Ternary Hybrid Frames

This module formalizes Section 4 of *Conditional algebras* (Sergio Celani, Rafał Gruszczyński, and
Paula Menchón, `arXiv:2404.13480`, 2025-02-27):

1. **Principal ultrafilters on full complex algebras and Example 4.1**: defines
   `TFrame.ComplexAlgebra.principalUltrafilter`, proves each principal ultrafilter is isolated,
   shows `Set.range (principalUltrafilter T)` is not closed on any infinite `X`, and formalizes the
   concrete failure of naive ultrafilter-frame embeddings on `natAddTFrame`.
2. **Extended hybrid relation $T'_A$ and t-frame representation**: defines
   `ConditionalAlgebra.ultrafilterPrimeRel`, shows it coincides with
   `ConditionalAlgebra.ultrafilterRel` on closed middle sets, and proves Theorem 4.5 embedding every
   t-frame into the upward closure of $T'_{\mathcal{P}(X)}$.
3. **Concrete witnesses**: `TrivialCondAlgebra.boolProd_ultrafilterFrame_witness` and
   `natAddRel_tFrame_representation_witness`.

## Main declarations

- `Papers.arxiv_2404_13480.TFrame.ComplexAlgebra.principalUltrafilter`,
  `TFrame.ComplexAlgebra.iInter_image_principalUltrafilter`,
  `TFrame.ComplexAlgebra.isOpen_singleton_principalUltrafilter`,
  `TFrame.ComplexAlgebra.not_isClosed_range_principalUltrafilter`,
  `natAddTFrame_univ_rel`, `not_isClosed_range_principalUltrafilter_natAddRel`,
  `not_ultrafilterRel_range_principalUltrafilter_natAddRel`
- `ConditionalAlgebra.ultrafilterPrimeRel`, `ConditionalAlgebra.ultrafilterPrimeRel_isUpwardClosed`,
  `ConditionalAlgebra.ultrafilterPrimeRel_closedOfPFilter_iff`,
  `TFrame.ComplexAlgebra.ultrafilterPrimeRel_principalUltrafilter_iff`,
  `TFrame.ComplexAlgebra.ultrafilterPrimeRel_principalUltrafilter_iff_of_isUpwardClosed`,
  `TFrame.ComplexAlgebra.upwardClosure_ultrafilterPrimeRel_iff`,
  `TFrame.ComplexAlgebra.rel_imp_upwardClosure_ultrafilterPrimeRel`
- `TrivialCondAlgebra.trivialBoolProdFst`, `TrivialCondAlgebra.trivialBoolProdSnd`,
  `TrivialCondAlgebra.boolProd_ultrafilterFrame_witness`,
  `natAddRel_tFrame_representation_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 4 (lines 892–985):

- Example 4.1 (lines 896–904): `TFrame.ComplexAlgebra.principalUltrafilter`,
  `natAddTFrame_univ_rel`, `not_isClosed_range_principalUltrafilter_natAddRel`,
  `not_ultrafilterRel_range_principalUltrafilter_natAddRel`.
- $T'_A$ and Theorem 4.5 (lines 943–984): `ConditionalAlgebra.ultrafilterPrimeRel`,
  `TFrame.ComplexAlgebra.ultrafilterPrimeRel_principalUltrafilter_iff_of_isUpwardClosed`,
  `TFrame.ComplexAlgebra.upwardClosure_ultrafilterPrimeRel_iff`,
  `TFrame.ComplexAlgebra.rel_imp_upwardClosure_ultrafilterPrimeRel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

/-! ### Principal ultrafilters on full complex algebras and Example 4.1 -/

namespace TFrame.ComplexAlgebra

section PrincipalUltrafilters

variable {X : Type*}

/-- The principal ultrafilter $e(x) = \{M \in \mathcal{P}(X) \mid x \in M\}$ in
`StoneSpectrum (TFrame.ComplexAlgebra T)` associated with `x : X`. -/
def principalUltrafilter (T : X → Set X → X → Prop) (x : X) :
    StoneSpectrum (ComplexAlgebra T) where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {M : ComplexAlgebra T | x ∈ ofSet.symm M})
      ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
      (fun hUV hU ↦ hUV hU)
  isPrime := ⟨⟨fun _ _ hUV hV hU ↦ hV (hUV hU), ⟨⊥, id⟩,
    fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩⟩⟩

@[simp, grind =]
lemma mem_principalUltrafilter {T : X → Set X → X → Prop} {x : X} {M : ComplexAlgebra T} :
    M ∈ principalUltrafilter T x ↔ x ∈ M := Iff.rfl

/-- Membership of `ofSet U` in `principalUltrafilter T x`. -/
lemma mem_principalUltrafilter_ofSet {T : X → Set X → X → Prop} {x : X} {U : Set X} :
    ofSet U ∈ principalUltrafilter T x ↔ x ∈ U := Iff.rfl

/-- Every principal ultrafilter `principalUltrafilter T x` is an isolated point of
`StoneSpectrum (ComplexAlgebra T)`. -/
theorem isOpen_singleton_principalUltrafilter (T : X → Set X → X → Prop) (x : X) :
    IsOpen ({principalUltrafilter T x} : Set (StoneSpectrum (ComplexAlgebra T))) := by
  classical
  have hsing : ({principalUltrafilter T x} : Set (StoneSpectrum (ComplexAlgebra T))) =
      StoneSpectrum.basicSet (ofSet ({x} : Set X)) := by
    ext w
    rw [Set.mem_singleton_iff, StoneSpectrum.mem_basicSet]
    refine ⟨fun hw ↦ hw ▸ mem_principalUltrafilter_ofSet.mpr rfl, fun hxw ↦ ?_⟩
    refine SetLike.ext fun U ↦ ⟨fun hUw ↦ ?_, fun hUx ↦ ?_⟩
    · by_contra hnx
      have hdisj : ofSet ({x} : Set X) ⊓ U = ⊥ :=
        ComplexAlgebra.ext fun y ↦ ⟨fun ⟨hyx, hyU⟩ ↦ hnx (hyx ▸ hyU), False.elim⟩
      have hbot : (⊥ : ComplexAlgebra T) ∈ w := hdisj ▸ w.inf_mem_iff.mpr ⟨hxw, hUw⟩
      exact w.bot_notMem hbot
    · by_contra hnw
      have hc : Uᶜ ∈ w := w.compl_mem_iff.mpr hnw
      have hdisj : ofSet ({x} : Set X) ⊓ Uᶜ = ⊥ :=
        ComplexAlgebra.ext fun y ↦ ⟨fun ⟨hyx, hyUc⟩ ↦ hyUc (hyx ▸ hUx), False.elim⟩
      have hbot : (⊥ : ComplexAlgebra T) ∈ w := hdisj ▸ w.inf_mem_iff.mpr ⟨hxw, hc⟩
      exact w.bot_notMem hbot
  rw [hsing]
  exact StoneSpectrum.isOpen_basicSet _

/-- The principal ultrafilter map `TFrame.ComplexAlgebra.principalUltrafilter T` is injective. -/
theorem principalUltrafilter_injective (T : X → Set X → X → Prop) :
    Function.Injective (principalUltrafilter T) := by
  intro x y h
  have hmem : ofSet (T := T) {x} ∈ principalUltrafilter T x :=
    mem_principalUltrafilter_ofSet.mpr (Set.mem_singleton x)
  rw [h] at hmem
  exact (mem_principalUltrafilter_ofSet.mp hmem).symm

/-- Recovery of the upward-closed principal filter `Set.Ici (ofSet Z)` as the intersection
$\bigcap e[Z]$ of all principal ultrafilters at points of `Z`. -/
theorem iInter_image_principalUltrafilter (T : X → Set X → X → Prop) (Z : Set X) :
    (⋂ u ∈ principalUltrafilter T '' Z, (u : Set (ComplexAlgebra T))) =
      Set.Ici (ofSet Z) := by
  ext U
  simp only [Set.mem_iInter, Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mem_principalUltrafilter, Set.mem_Ici]
  exact ⟨fun h x hx ↦ h x hx, fun h x hx ↦ h hx⟩

/-- Universal quantification over `principalUltrafilter T '' Z` reduces to `ofSet Z ≤ U`. -/
theorem forall_mem_image_principalUltrafilter_iff (T : X → Set X → X → Prop)
    (Z : Set X) (U : ComplexAlgebra T) :
    (∀ u ∈ principalUltrafilter T '' Z, U ∈ u) ↔ ofSet Z ≤ U := by
  have h := Set.ext_iff.mp (iInter_image_principalUltrafilter T Z) U
  simpa only [Set.mem_iInter, SetLike.mem_coe, Set.mem_Ici] using h

/-- `pfilterOfSet` on `principalUltrafilter T '' Z` equals the principal filter
`Order.PFilter.principal (ofSet Z)`. -/
@[simp, grind =]
theorem pfilterOfSet_image_principalUltrafilter (T : X → Set X → X → Prop) (Z : Set X) :
    pfilterOfSet (principalUltrafilter T '' Z) = Order.PFilter.principal (ofSet Z) := by
  refine SetLike.ext fun U ↦ ?_
  rw [mem_pfilterOfSet, Order.PFilter.mem_principal]
  change (∀ u ∈ principalUltrafilter T '' Z, u ∈ StoneSpectrum.basicSet U) ↔ ofSet Z ≤ U
  simp only [StoneSpectrum.mem_basicSet]
  exact forall_mem_image_principalUltrafilter_iff T Z U

/-- On the full range `Set.range (principalUltrafilter T)`, `pfilterOfSet` equals
`⊥ : Order.PFilter (ComplexAlgebra T)`. -/
@[simp, grind =]
theorem pfilterOfSet_range_principalUltrafilter (T : X → Set X → X → Prop) :
    pfilterOfSet (Set.range (principalUltrafilter T)) = ⊥ := by
  rw [← Set.image_univ, pfilterOfSet_image_principalUltrafilter, ofSet_top,
    Order.PFilter.principal_top]

/-- On any infinite type `X`, there exists a non-principal ultrafilter in
`StoneSpectrum (ComplexAlgebra T)`. -/
theorem exists_nonPrincipal_ultrafilter_of_infinite [Infinite X] (T : X → Set X → X → Prop) :
    ∃ w : StoneSpectrum (ComplexAlgebra T), w ∉ Set.range (principalUltrafilter T) := by
  let Fcofin : Order.PFilter (ComplexAlgebra T) := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {S : ComplexAlgebra T | (ofSet.symm S)ᶜ.Finite})
      ⟨⊤, by rw [Set.mem_ofPred_eq, ofSet_symm_top, Set.compl_univ]; exact Set.finite_empty⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, by
        rw [Set.mem_ofPred_eq, ofSet_symm_inf, Set.compl_inter]; exact hU.union hV,
        inf_le_left, inf_le_right⟩)
      (fun hUV hU ↦ Set.Finite.subset hU
        (Set.compl_subset_compl.mpr (ofSet_symm_le_ofSet_symm.mpr hUV)))
  have hdisj : Disjoint (Fcofin : Set (ComplexAlgebra T))
      (Order.Ideal.principal (⊥ : ComplexAlgebra T) : Set (ComplexAlgebra T)) := by
    rw [Set.disjoint_left]
    intro S hS hbot
    rw [SetLike.mem_coe, Order.Ideal.mem_principal, le_bot_iff] at hbot
    subst hbot
    have hS' : (ofSet.symm (⊥ : ComplexAlgebra T))ᶜ.Finite := hS
    rw [ofSet_symm_bot, Set.compl_empty] at hS'
    exact Set.infinite_univ hS'
  obtain ⟨P, hP, hle, _⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨P, hP⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hmem : ofSet (T := T) {x}ᶜ ∈ Fcofin := by
    change (ofSet.symm (ofSet ({x}ᶜ : Set X)))ᶜ.Finite
    rw [Equiv.symm_apply_apply, compl_compl]; exact Set.finite_singleton x
  have hwx : ofSet (T := T) {x}ᶜ ∈ (⟨P, hP⟩ : StoneSpectrum (ComplexAlgebra T)) := hle hmem
  rw [← hx, mem_principalUltrafilter_ofSet] at hwx; exact hwx rfl

/-- On any infinite type `X`, the set `Set.range (principalUltrafilter T)` of principal
ultrafilters is not closed in `StoneSpectrum (ComplexAlgebra T)`. -/
theorem not_isClosed_range_principalUltrafilter [Infinite X] (T : X → Set X → X → Prop) :
    ¬ IsClosed (Set.range (principalUltrafilter T)) := by
  intro hcl
  have heq : Set.range (principalUltrafilter T) = Set.univ := by
    rw [← closedOfPFilter_bot (A := ComplexAlgebra T),
      ← pfilterOfSet_range_principalUltrafilter T]
    exact (closedOfPFilter_pfilterOfSet_of_isClosed hcl).symm
  obtain ⟨w, hw⟩ := exists_nonPrincipal_ultrafilter_of_infinite T
  exact hw (heq ▸ Set.mem_univ w)

end PrincipalUltrafilters

end TFrame.ComplexAlgebra

section Example41

/-- On `ℕ`, `natAddRel n Set.univ m` holds for all `n, m : ℕ`. -/
theorem natAddTFrame_univ_rel (n m : ℕ) : natAddRel n Set.univ m := by
  rw [natAddRel_def]; exact Set.mem_univ _

/-- In `StoneSpectrum (TFrame.ComplexAlgebra natAddRel)`, the range of principal ultrafilters is
not closed. -/
theorem not_isClosed_range_principalUltrafilter_natAddRel :
    ¬ IsClosed (Set.range (TFrame.ComplexAlgebra.principalUltrafilter natAddRel)) :=
  TFrame.ComplexAlgebra.not_isClosed_range_principalUltrafilter natAddRel

/-- On `ℕ`, `ultrafilterRel` fails on the non-closed range `e '' Set.univ` of principal
ultrafilters for `TFrame.ComplexAlgebra natAddRel`. -/
theorem not_ultrafilterRel_range_principalUltrafilter_natAddRel (n m : ℕ) :
    ¬ ConditionalAlgebra.ultrafilterRel (TFrame.ComplexAlgebra natAddRel)
      (TFrame.ComplexAlgebra.principalUltrafilter natAddRel n)
      (TFrame.ComplexAlgebra.principalUltrafilter natAddRel '' Set.univ)
      (TFrame.ComplexAlgebra.principalUltrafilter natAddRel m) := by
  rw [Set.image_univ]
  exact ConditionalAlgebra.not_ultrafilterRel_of_not_isClosed
    not_isClosed_range_principalUltrafilter_natAddRel

end Example41

/-! ### The hybrid relation $T'_A$ and the t-frame representation theorem -/

namespace ConditionalAlgebra

section UltrafilterPrimeRelDef

/-- The extended ultrafilter hybrid relation $T'_A(u, Z, v)$ on `StoneSpectrum A`:
`∀ a : A, (∀ w ∈ Z, a ∈ w) → ∀ b : A, a ▷ b ∈ u → b ∈ v`. -/
def ultrafilterPrimeRel (A : Type*) [ConditionalAlgebra A]
    (u : StoneSpectrum A) (Z : Set (StoneSpectrum A)) (v : StoneSpectrum A) : Prop :=
  ∀ a : A, (∀ w ∈ Z, a ∈ w) → ∀ b : A, a ▷ b ∈ u → b ∈ v

/-- Definitional unfolding of `ConditionalAlgebra.ultrafilterPrimeRel`. -/
lemma ultrafilterPrimeRel_def (A : Type*) [ConditionalAlgebra A]
    (u : StoneSpectrum A) (Z : Set (StoneSpectrum A)) (v : StoneSpectrum A) :
    ultrafilterPrimeRel A u Z v =
      ∀ a : A, (∀ w ∈ Z, a ∈ w) → ∀ b : A, a ▷ b ∈ u → b ∈ v := rfl

/-- `ConditionalAlgebra.ultrafilterPrimeRel A` is already upward closed in `Set.univ` in its
middle coordinate. -/
theorem ultrafilterPrimeRel_isUpwardClosed (A : Type*) [ConditionalAlgebra A] :
    TFrame.IsUpwardClosedIn (ultrafilterPrimeRel A) Set.univ := by
  intro u Z U v h hZU _ a haU b hab
  exact h a (fun w hwZ ↦ haU w (hZU hwZ)) b hab

/-- Upward closure does not change `ConditionalAlgebra.ultrafilterPrimeRel A`. -/
theorem upwardClosure_ultrafilterPrimeRel (A : Type*) [ConditionalAlgebra A] :
    TFrame.upwardClosure (ultrafilterPrimeRel A) = ultrafilterPrimeRel A := by
  funext u U v
  refine propext ⟨fun ⟨Z, hZU, h⟩ ↦ ?_, fun h ↦ TFrame.rel_le_upwardClosure h⟩
  exact ultrafilterPrimeRel_isUpwardClosed A h hZU (Set.mem_univ U)

end UltrafilterPrimeRelDef

section UltrafilterPrimeRelProps

variable {A : Type*} [ConditionalAlgebra A]

/-- Characterization of `ConditionalAlgebra.ultrafilterPrimeRel`. -/
lemma ultrafilterPrimeRel_iff {u : StoneSpectrum A} {Z : Set (StoneSpectrum A)}
    {v : StoneSpectrum A} :
    ultrafilterPrimeRel A u Z v ↔ ∀ a : A, (∀ w ∈ Z, a ∈ w) → ∀ b : A, a ▷ b ∈ u → b ∈ v :=
  Iff.rfl

/-- On filter-closed sets `closedOfPFilter F`, `ultrafilterPrimeRel` coincides with
`ultrafilterRel`. -/
theorem ultrafilterPrimeRel_closedOfPFilter_iff {u v : StoneSpectrum A} {F : Order.PFilter A} :
    ultrafilterPrimeRel A u (closedOfPFilter F) v ↔
      ultrafilterRel A u (closedOfPFilter F) v := by
  rw [ultrafilterPrimeRel_iff, ultrafilterRel_closedOfPFilter_iff]
  refine ⟨fun h b ⟨a, haF, hab⟩ ↦ h a (fun w hw ↦ hw haF) b hab, fun h a ha b hab ↦ ?_⟩
  exact h ⟨a, (sInter_closedOfPFilter F a).mp ha, hab⟩

/-- On closed subsets `Z` of `StoneSpectrum A`, `ultrafilterPrimeRel` coincides with
`ultrafilterRel`. -/
theorem ultrafilterPrimeRel_eq_ultrafilterRel_of_isClosed {u v : StoneSpectrum A}
    {Z : Set (StoneSpectrum A)} (hZ : IsClosed Z) :
    ultrafilterPrimeRel A u Z v ↔ ultrafilterRel A u Z v := by
  obtain ⟨F, rfl⟩ := exists_pfilter_closedOfPFilter_eq hZ
  exact ultrafilterPrimeRel_closedOfPFilter_iff

/-- On closed subsets `Z`, `TFrame.upwardClosure (ultrafilterPrimeRel A)` coincides with
`ultrafilterRel A`. -/
theorem upwardClosure_ultrafilterPrimeRel_iff_ultrafilterRel_of_isClosed {u v : StoneSpectrum A}
    {Z : Set (StoneSpectrum A)} (hZ : IsClosed Z) :
    TFrame.upwardClosure (ultrafilterPrimeRel A) u Z v ↔ ultrafilterRel A u Z v := by
  rw [upwardClosure_ultrafilterPrimeRel]
  exact ultrafilterPrimeRel_eq_ultrafilterRel_of_isClosed hZ

variable (A) in
/-- The t-frame $\langle \mathrm{Ul}(A), T'_A \rangle$ with full middle family `Set.univ`. -/
def ultrafilterPrimeFrame : TFrame (StoneSpectrum A) := TFrame.ofRel (ultrafilterPrimeRel A)

@[simp] lemma carrierSet_ultrafilterPrimeFrame :
    (ultrafilterPrimeFrame A).carrierSet = Set.univ := rfl

@[simp] lemma rel_ultrafilterPrimeFrame :
    (ultrafilterPrimeFrame A).rel = ultrafilterPrimeRel A := rfl

end UltrafilterPrimeRelProps

end ConditionalAlgebra

namespace TFrame.ComplexAlgebra

section TFrameRepresentationTheorem

open scoped ConditionalAlgebra

/-- For any relation `T : X → Set X → X → Prop`, `ultrafilterPrimeRel (ComplexAlgebra T)` on
principal ultrafilters characterizes `TFrame.upwardClosure T`. -/
theorem ultrafilterPrimeRel_principalUltrafilter_iff {X : Type*} (T : X → Set X → X → Prop)
    (x : X) (Z : Set X) (y : X) :
    ConditionalAlgebra.ultrafilterPrimeRel (ComplexAlgebra T)
        (principalUltrafilter T x) (principalUltrafilter T '' Z) (principalUltrafilter T y) ↔
      TFrame.upwardClosure T x Z y := by
  rw [ConditionalAlgebra.ultrafilterPrimeRel_iff]
  refine ⟨fun h ↦ ?_, fun hup U hU V hV ↦ ?_⟩
  · have hsub : ∀ w ∈ principalUltrafilter T '' Z, ofSet (T := T) Z ∈ w := by
      rintro _ ⟨z, hz, rfl⟩; exact mem_principalUltrafilter_ofSet.mpr hz
    have hcon : ofSet (T := T) Z ▷ ofSet (T := T) {z : X | TFrame.upwardClosure T x Z z} ∈
        principalUltrafilter T x := by
      rw [mem_principalUltrafilter, condi_ofSet, mem_ofSet_iff, ← TFrame.fullTCondi_upwardClosure,
        TFrame.fullTCondi_eq_of_isUpwardClosed (TFrame.isUpwardClosedIn_upwardClosure T Set.univ)]
      exact fun _ hz ↦ hz
    exact mem_principalUltrafilter_ofSet.mp (h _ hsub _ hcon)
  · have hZU : Z ⊆ ofSet.symm U := fun z hz ↦
      mem_ofSet_symm_iff.mpr (mem_principalUltrafilter.mp (hU _ ⟨z, hz, rfl⟩))
    have hcl := TFrame.isUpwardClosedIn_upwardClosure T Set.univ
    rw [mem_principalUltrafilter, ← mem_ofSet_symm_iff, ofSet_symm_condi,
      ← TFrame.fullTCondi_upwardClosure, TFrame.fullTCondi_eq_of_isUpwardClosed hcl] at hV
    exact mem_principalUltrafilter.mpr (hV y (hcl hup hZU (Set.mem_univ _)))

/-- When `T : X → Set X → X → Prop` is upward closed in `Set.univ`, `principalUltrafilter T`
embeds `⟨X, T⟩` strongly into
`⟨StoneSpectrum (ComplexAlgebra T), ultrafilterPrimeRel (ComplexAlgebra T)⟩`. -/
theorem ultrafilterPrimeRel_principalUltrafilter_iff_of_isUpwardClosed
    {X : Type*} {T : X → Set X → X → Prop} (hT : TFrame.IsUpwardClosedIn T Set.univ)
    (x : X) (Z : Set X) (y : X) :
    ConditionalAlgebra.ultrafilterPrimeRel (ComplexAlgebra T)
        (principalUltrafilter T x) (principalUltrafilter T '' Z) (principalUltrafilter T y) ↔
      T x Z y := by
  rw [ultrafilterPrimeRel_principalUltrafilter_iff, TFrame.upwardClosure_iff]
  exact ⟨fun ⟨Z₀, hZ₀, h⟩ ↦ hT h hZ₀ (Set.mem_univ _), fun h ↦ ⟨Z, Set.Subset.rfl, h⟩⟩

/-- **Representation theorem for t-frames**: for any `T : X → Set X → X → Prop`,
`TFrame.upwardClosure (ultrafilterPrimeRel (ComplexAlgebra T))` on principal ultrafilters is
equivalent to `TFrame.upwardClosure T`. -/
theorem upwardClosure_ultrafilterPrimeRel_iff {X : Type*} (T : X → Set X → X → Prop)
    (x : X) (Z : Set X) (y : X) :
    TFrame.upwardClosure (ConditionalAlgebra.ultrafilterPrimeRel (ComplexAlgebra T))
        (principalUltrafilter T x) (principalUltrafilter T '' Z) (principalUltrafilter T y) ↔
      TFrame.upwardClosure T x Z y := by
  rw [ConditionalAlgebra.upwardClosure_ultrafilterPrimeRel]
  exact ultrafilterPrimeRel_principalUltrafilter_iff T x Z y

/-- Every triple related by `T` maps to a triple related by
`TFrame.upwardClosure (ultrafilterPrimeRel (ComplexAlgebra T))` under `principalUltrafilter T`. -/
theorem rel_imp_upwardClosure_ultrafilterPrimeRel {X : Type*} {T : X → Set X → X → Prop}
    {x : X} {Z : Set X} {y : X} (h : T x Z y) :
    TFrame.upwardClosure (ConditionalAlgebra.ultrafilterPrimeRel (ComplexAlgebra T))
      (principalUltrafilter T x) (principalUltrafilter T '' Z) (principalUltrafilter T y) :=
  (upwardClosure_ultrafilterPrimeRel_iff T x Z y).mpr (TFrame.rel_le_upwardClosure h)

/-- Bundled `TFrame` embedding: for every `F : TFrame X`, `principalUltrafilter F.rel` maps
`F.rel`-related triples into `TFrame.upwardClosure (ultrafilterPrimeRel (ComplexAlgebra F.rel))`. -/
theorem tFrame_rel_imp_upwardClosure_ultrafilterPrimeRel {X : Type*} (F : TFrame X)
    {x : X} {Z : Set X} {y : X} (h : F.rel x Z y) :
    TFrame.upwardClosure (ConditionalAlgebra.ultrafilterPrimeRel (ComplexAlgebra F.rel))
      (principalUltrafilter F.rel x) (principalUltrafilter F.rel '' Z)
      (principalUltrafilter F.rel y) :=
  rel_imp_upwardClosure_ultrafilterPrimeRel h

/-- On closed middle subsets `Z` of `StoneSpectrum (ComplexAlgebra T)`,
`TFrame.upwardClosure (ultrafilterPrimeRel (ComplexAlgebra T))` restricts exactly to
`ConditionalAlgebra.ultrafilterRel (ComplexAlgebra T)`. -/
theorem upwardClosure_ultrafilterPrimeRel_eq_ultrafilterRel_of_isClosed {X : Type*}
    (T : X → Set X → X → Prop) (u : StoneSpectrum (ComplexAlgebra T))
    {Z : Set (StoneSpectrum (ComplexAlgebra T))} (hZ : IsClosed Z)
    (v : StoneSpectrum (ComplexAlgebra T)) :
    TFrame.upwardClosure (ConditionalAlgebra.ultrafilterPrimeRel (ComplexAlgebra T)) u Z v ↔
      ConditionalAlgebra.ultrafilterRel (ComplexAlgebra T) u Z v :=
  ConditionalAlgebra.upwardClosure_ultrafilterPrimeRel_iff_ultrafilterRel_of_isClosed hZ

end TFrameRepresentationTheorem

end TFrame.ComplexAlgebra

/-! ### Concrete non-degenerate witnesses -/

section Witnesses

namespace TrivialCondAlgebra

open scoped ConditionalAlgebra

/-- On `TrivialCondAlgebra A`, every consequent filter `conseqFilter u.toPFilter F` equals
`u.toPFilter`. -/
theorem conseqFilter_eq_left {A : Type*} [BooleanAlgebra A]
    (u : StoneSpectrum (TrivialCondAlgebra A)) (F : Order.PFilter (TrivialCondAlgebra A)) :
    ConditionalAlgebra.conseqFilter u.toPFilter F = u.toPFilter := by
  refine SetLike.ext fun b ↦ ?_
  rw [ConditionalAlgebra.mem_conseqFilter_iff, StoneSpectrum.mem_toPFilter]
  exact ⟨fun ⟨_, _, hbu⟩ ↦ by simpa [condi_eq] using hbu,
    fun hbu ↦ ⟨⊤, F.top_mem, by simpa [condi_eq] using hbu⟩⟩

/-- On `TrivialCondAlgebra A`, `ultrafilterRel` at a filter-closed set holds iff `u = v`. -/
theorem ultrafilterRel_closedOfPFilter_iff_eq {A : Type*} [BooleanAlgebra A]
    (u v : StoneSpectrum (TrivialCondAlgebra A)) (F : Order.PFilter (TrivialCondAlgebra A)) :
    ConditionalAlgebra.ultrafilterRel (TrivialCondAlgebra A) u (closedOfPFilter F) v ↔
      u = v := by
  rw [ConditionalAlgebra.ultrafilterRel_closedOfPFilter_iff, conseqFilter_eq_left]
  exact ⟨fun h ↦ StoneSpectrum.ext
    (Order.PFilter.eq_of_le_of_isPrime u.isPrime v.isPrime.isProper h), fun h ↦ h ▸ le_rfl⟩

/-- First canonical ultrafilter in `StoneSpectrum (TrivialCondAlgebra (Bool × Bool))`. -/
noncomputable def trivialBoolProdFst : StoneSpectrum (TrivialCondAlgebra (Bool × Bool)) :=
  let φ : BoundedLatticeHom (TrivialCondAlgebra (Bool × Bool)) Bool :=
    { toFun := fun x ↦ (of.symm x).1
      map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl, map_top' := rfl, map_bot' := rfl }
  let F := (BooleanAlgebra.primePFilterEquivBoolHom (TrivialCondAlgebra (Bool × Bool))).symm φ
  ⟨F.1, F.2⟩

/-- Second canonical ultrafilter in `StoneSpectrum (TrivialCondAlgebra (Bool × Bool))`. -/
noncomputable def trivialBoolProdSnd : StoneSpectrum (TrivialCondAlgebra (Bool × Bool)) :=
  let φ : BoundedLatticeHom (TrivialCondAlgebra (Bool × Bool)) Bool :=
    { toFun := fun x ↦ (of.symm x).2
      map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl, map_top' := rfl, map_bot' := rfl }
  let F := (BooleanAlgebra.primePFilterEquivBoolHom (TrivialCondAlgebra (Bool × Bool))).symm φ
  ⟨F.1, F.2⟩

private lemma mem_trivialBoolProdFst_iff {a : TrivialCondAlgebra (Bool × Bool)} :
    a ∈ trivialBoolProdFst ↔ (of.symm a).1 = true := by
  change a ∈ ((BooleanAlgebra.primePFilterEquivBoolHom _).symm _).1 ↔ _
  rw [BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply]; rfl

private lemma mem_trivialBoolProdSnd_iff {a : TrivialCondAlgebra (Bool × Bool)} :
    a ∈ trivialBoolProdSnd ↔ (of.symm a).2 = true := by
  change a ∈ ((BooleanAlgebra.primePFilterEquivBoolHom _).symm _).1 ↔ _
  rw [BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply]; rfl

/-- Non-degenerate witness of the ultrafilter frame, `ultrafilterPrimeRel`, and Stone representation
on the four-element conditional algebra `TrivialCondAlgebra (Bool × Bool)`. -/
theorem boolProd_ultrafilterFrame_witness :
    trivialBoolProdFst ≠ trivialBoolProdSnd ∧
      ConditionalAlgebra.ultrafilterRel (TrivialCondAlgebra (Bool × Bool))
        trivialBoolProdFst (StoneSpectrum.basicSet (of (true, false))) trivialBoolProdFst ∧
      ¬ ConditionalAlgebra.ultrafilterRel (TrivialCondAlgebra (Bool × Bool))
        trivialBoolProdFst (StoneSpectrum.basicSet (of (true, false))) trivialBoolProdSnd ∧
      ConditionalAlgebra.ultrafilterPrimeRel (TrivialCondAlgebra (Bool × Bool))
        trivialBoolProdFst (StoneSpectrum.basicSet (of (true, false))) trivialBoolProdFst ∧
      ConditionalAlgebra.stoneCondHom (TrivialCondAlgebra (Bool × Bool)) (of (true, false)) ≠
        ConditionalAlgebra.stoneCondHom (TrivialCondAlgebra (Bool × Bool)) (of (false, true)) := by
  have hne : trivialBoolProdFst ≠ trivialBoolProdSnd := by
    intro h
    have hmem : of (true, false) ∈ trivialBoolProdSnd := by
      rw [← h, mem_trivialBoolProdFst_iff]; rfl
    exact Bool.false_ne_true (mem_trivialBoolProdSnd_iff.mp hmem : false = true)
  refine ⟨hne, ?_, ?_, ?_, fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).1)
    (ConditionalAlgebra.stoneCondHom_injective h)).symm⟩
  · rw [← closedOfPFilter_principal, ultrafilterRel_closedOfPFilter_iff_eq]
  · rw [← closedOfPFilter_principal, ultrafilterRel_closedOfPFilter_iff_eq]; exact hne
  · rw [← closedOfPFilter_principal,
      ConditionalAlgebra.ultrafilterPrimeRel_closedOfPFilter_iff]
    exact (ultrafilterRel_closedOfPFilter_iff_eq _ _ _).mpr rfl

end TrivialCondAlgebra

/-- The relation `natAddRel` is upward closed in `Set.univ` in its middle coordinate. -/
theorem isUpwardClosed_natAddRel : TFrame.IsUpwardClosedIn natAddRel Set.univ := by
  intro n Z U m h hZU _; rw [natAddRel_def] at h ⊢; exact hZU h

/-- Concrete non-degenerate witness on `natAddRel`: `ultrafilterPrimeRel` on principal
ultrafilters faithfully recovers `n + m ∈ Z` (separating `(1, {3}, 2)` from `(1, {3}, 1)`) and
relates `(0, e '' Set.univ, 0)` even though `ultrafilterRel` fails on `e '' Set.univ`. -/
theorem natAddRel_tFrame_representation_witness :
    let e := TFrame.ComplexAlgebra.principalUltrafilter natAddRel
    ConditionalAlgebra.ultrafilterPrimeRel (TFrame.ComplexAlgebra natAddRel)
        (e 1) (e '' {3}) (e 2) ∧
      ¬ ConditionalAlgebra.ultrafilterPrimeRel (TFrame.ComplexAlgebra natAddRel)
        (e 1) (e '' {3}) (e 1) ∧
      TFrame.upwardClosure
          (ConditionalAlgebra.ultrafilterPrimeRel (TFrame.ComplexAlgebra natAddRel))
          (e 0) (e '' Set.univ) (e 0) ∧
      ¬ ConditionalAlgebra.ultrafilterRel (TFrame.ComplexAlgebra natAddRel)
        (e 0) (e '' Set.univ) (e 0) := by
  refine ⟨?_, ?_, ?_, not_ultrafilterRel_range_principalUltrafilter_natAddRel 0 0⟩
  · rw [TFrame.ComplexAlgebra.ultrafilterPrimeRel_principalUltrafilter_iff_of_isUpwardClosed
      isUpwardClosed_natAddRel, natAddRel_def]; simp
  · rw [TFrame.ComplexAlgebra.ultrafilterPrimeRel_principalUltrafilter_iff_of_isUpwardClosed
      isUpwardClosed_natAddRel, natAddRel_def]; simp
  · exact TFrame.ComplexAlgebra.rel_imp_upwardClosure_ultrafilterPrimeRel
      (natAddTFrame_univ_rel 0 0)

end Witnesses

end Papers.arxiv_2404_13480

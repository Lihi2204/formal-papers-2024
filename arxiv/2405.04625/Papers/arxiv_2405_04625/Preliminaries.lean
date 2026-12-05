module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, "On Geometric
   Implications", arXiv:2405.04625 (arXiv:2405.04625v1), https://arxiv.org/abs/2405.04625, DOI:
   https://doi.org/10.1007/s11225-023-10094-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.EsakiaDuality
public import PaperLib.Order.Frame.Regular

/-!
# Preliminaries: Prime Filters, Poset Adjunctions, Priestley Spectra, and Ideal Suprema

This module formalizes the order-theoretic and Priestley-duality preliminaries for Amirhossein
Akbar Tabatabai, *On Geometric Implications* (`arXiv:2405.04625v1`) under standard Lean axioms:

1. **Prime filters and the Prime Filter Theorem**: characterization of `Order.PFilter.IsPrime` on
   bounded distributive lattices by `⊥ ∉ F` and binary-join primality, together with prime-filter
   separation from disjoint ideals.
2. **Adjoint functor theorem for posets**: characterization of monotone maps out of complete
   lattices admitting right (resp. left) adjoints by preservation of arbitrary least upper bounds
   (resp. greatest lower bounds), together with complete-lattice `sSup`/`sInf` specializations.
3. **Priestley spectrum of a bounded distributive lattice**: the space
   `Order.PrimeFilterSpectrum A` of prime filters of `A` ordered by inclusion and equipped with the
   Priestley topology, the basis of clopen differences `basicOpen a \ basicOpen b`, the order
   isomorphism `A ≃o ClopenUpperSet (Order.PrimeFilterSpectrum A)`, and the finite boolean
   normal-form decomposition of arbitrary clopen subsets.
4. **Finite-join characterization of ideal suprema**: directed finite-join formula for `sSup` in
   `Order.Ideal B` (accompanying the locale instance `Order.Ideal.instFrame` from
   `PaperLib.Order.Frame.Regular`).

## Main declarations

- `Order.PFilter.isPrime_iff_bot_notMem_and_sup_mem`, `Order.PFilter.exists_isPrime_disjoint_ideal`:
  prime filter characterization and the Prime Filter Theorem on bounded distributive lattices.
- `Order.exists_rightAdjoint_iff_forall_isLUB`, `Order.exists_leftAdjoint_iff_forall_isGLB`,
  `Order.exists_rightAdjoint_iff_map_sSup`, `Order.exists_leftAdjoint_iff_map_sInf`:
  adjoint functor theorem for posets and complete-lattice specializations.
- `Order.PrimeFilterSpectrum`, `Order.PrimeFilterSpectrum.basicOpen`,
  `Order.PrimeFilterSpectrum.isTopologicalBasis_basicOpen_sdiff`,
  `Order.PrimeFilterSpectrum.toClopenUpperSet`, `Order.PrimeFilterSpectrum.clopenUpperSetEquiv`,
  `Order.PrimeFilterSpectrum.exists_finset_eq_biUnion_basicOpen_inter_compl_of_isClopen`:
  Priestley space of prime filters of a bounded distributive lattice and clopen representations.
- `Order.Ideal.mem_sSup_iff_exists_finset`: directed finite-join formula for `sSup` of order ideals.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.04625v1`):

- Section 2 (`main.tex` lines 108–111) and `\label{PrimeFilterTheorem}`:
  `Order.PFilter.isPrime_iff_bot_notMem_and_sup_mem`,
  `Order.PFilter.exists_isPrime_disjoint_ideal`.
- `\label{AdjointFunctorTheorem}` (`main.tex` lines 116–118):
  `Order.exists_rightAdjoint_iff_forall_isLUB`, `Order.exists_leftAdjoint_iff_forall_isGLB`,
  `Order.exists_rightAdjoint_iff_map_sSup`, `Order.exists_leftAdjoint_iff_map_sInf`.
- Section 2 Priestley space summary (`main.tex` line 120):
  `Order.PrimeFilterSpectrum`, `Order.PrimeFilterSpectrum.basicOpen`,
  `Order.PrimeFilterSpectrum.instPriestleySpace`,
  `Order.PrimeFilterSpectrum.isTopologicalBasis_basicOpen_sdiff`,
  `Order.PrimeFilterSpectrum.toClopenUpperSet`,
  `Order.PrimeFilterSpectrum.toClopenUpperSet_surjective`,
  `Order.PrimeFilterSpectrum.clopenUpperSetEquiv`,
  `Order.PrimeFilterSpectrum.exists_finset_eq_biUnion_basicOpen_inter_compl_of_isClopen`.
- Section 5 ideal-locale supremum formula in `\label{RepresentationLemma}` (`main.tex` lines
  503–504): `Order.Ideal.mem_sSup_iff_exists_finset` (with `Order.Ideal.instFrame` reused from
  `PaperLib.Order.Frame.Regular`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04625

private lemma isOpen_preimage_bool {α : Type*} [TopologicalSpace α] {φ : α → Bool}
    (ht : IsOpen {x | φ x = true}) (hf : IsOpen {x | φ x = false}) (u : Set Bool) :
    IsOpen (φ ⁻¹' u) := by
  classical
  have hu : φ ⁻¹' u = (if true ∈ u then {x | φ x = true} else ∅) ∪
      (if false ∈ u then {x | φ x = false} else ∅) := by ext x; cases h : φ x <;> simp [h]
  rw [hu]
  exact IsOpen.union (by split_ifs; exacts [ht, isOpen_empty])
    (by split_ifs; exacts [hf, isOpen_empty])

/-! ### Prime filter characterization and the Prime Filter Theorem -/

namespace Order.PFilter

/-- On a bounded distributive lattice `A`, an order filter `F` is prime if and only if `⊥ ∉ F` and
whenever `a ⊔ b ∈ F`, either `a ∈ F` or `b ∈ F`. -/
theorem isPrime_iff_bot_notMem_and_sup_mem {A : Type*} [DistribLattice A] [BoundedOrder A]
    {F : Order.PFilter A} :
    F.IsPrime ↔ (⊥ : A) ∉ F ∧ ∀ ⦃a b : A⦄, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F :=
  ⟨fun hF ↦ ⟨@_root_.Order.PFilter.bot_notMem A _ _ F hF,
      fun _ _ hab ↦ (@_root_.Order.PFilter.sup_mem_iff A _ F hF _ _).mp hab⟩,
    fun ⟨hbot, hsup⟩ ↦
      ⟨{ IsLowerSet := fun _ _ hba ha hb ↦ ha (F.mem_of_le hba hb)
         Nonempty := ⟨⊥, hbot⟩
         Directed := fun a ha b hb ↦
           ⟨a ⊔ b, fun hab ↦ (hsup hab).elim ha hb, le_sup_left, le_sup_right⟩ }⟩⟩

/-- Prime Filter Theorem on a bounded distributive lattice: for any filter `F` and ideal `I` with
disjoint underlying sets, there exists a prime filter `P` extending `F` and disjoint from `I`. -/
theorem exists_isPrime_disjoint_ideal {A : Type*} [DistribLattice A] [BoundedOrder A]
    {F : Order.PFilter A} {I : Order.Ideal A} (hFI : Disjoint (F : Set A) (I : Set A)) :
    ∃ P : Order.PFilter A, P.IsPrime ∧ F ≤ P ∧ Disjoint (P : Set A) (I : Set A) := by
  obtain ⟨P, hP, hFP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hFI
  exact ⟨P, isPrime_iff_bot_notMem_and_sup_mem.mpr
    ⟨@_root_.Order.PFilter.bot_notMem A _ _ P hP,
      fun _ _ hab ↦ (@_root_.Order.PFilter.sup_mem_iff A _ P hP _ _).mp hab⟩, hFP, hPI⟩

end Order.PFilter

/-! ### Adjoint functor theorem for posets -/

namespace Order

/-- Adjoint functor theorem for right adjoints between posets: an order-preserving map `f : P →o Q`
out of a complete lattice `P` into a poset `Q` admits a right adjoint `g : Q →o P` if and only if
`f` sends the supremum of every subset `S ⊆ P` to a least upper bound of `f '' S` in `Q`. -/
theorem exists_rightAdjoint_iff_forall_isLUB {P Q : Type*} [CompleteLattice P] [PartialOrder Q]
    (f : P →o Q) :
    (∃ g : Q →o P, GaloisConnection f g) ↔ ∀ S : Set P, IsLUB (f '' S) (f (sSup S)) := by
  refine ⟨fun ⟨_, hgc⟩ S ↦ hgc.isLUB_l_image (isLUB_sSup S), fun h ↦ ?_⟩
  refine ⟨⟨fun y ↦ sSup {x : P | f x ≤ y}, fun _ _ hy ↦ sSup_le_sSup fun _ hx ↦ hx.trans hy⟩,
    fun x y ↦ ⟨fun hxy ↦ le_sSup hxy, fun hx ↦ ?_⟩⟩
  exact (f.monotone hx).trans ((h {z : P | f z ≤ y}).2 (by rintro _ ⟨z, hz, rfl⟩; exact hz))

/-- Adjoint functor theorem for left adjoints between posets: an order-preserving map `f : P →o Q`
out of a complete lattice `P` into a poset `Q` admits a left adjoint `g : Q →o P` if and only if
`f` sends the infimum of every subset `S ⊆ P` to a greatest lower bound of `f '' S` in `Q`. -/
theorem exists_leftAdjoint_iff_forall_isGLB {P Q : Type*} [CompleteLattice P] [PartialOrder Q]
    (f : P →o Q) :
    (∃ g : Q →o P, GaloisConnection g f) ↔ ∀ S : Set P, IsGLB (f '' S) (f (sInf S)) := by
  refine ⟨fun ⟨_, hgc⟩ S ↦ hgc.isGLB_u_image (isGLB_sInf S), fun h ↦ ?_⟩
  refine ⟨⟨fun y ↦ sInf {x : P | y ≤ f x}, fun _ _ hy ↦ sInf_le_sInf fun _ hx ↦ hy.trans hx⟩,
    fun y x ↦ ⟨fun hgx ↦ ?_, fun hyx ↦ sInf_le hyx⟩⟩
  exact ((h {z : P | y ≤ f z}).2 (by rintro _ ⟨z, hz, rfl⟩; exact hz)).trans (f.monotone hgx)

/-- Complete-lattice specialization of the poset right-adjoint functor theorem: an order-preserving
map `f : P →o Q` between complete lattices admits a right adjoint if and only if it preserves
arbitrary joins `sSup`. -/
theorem exists_rightAdjoint_iff_map_sSup {P Q : Type*} [CompleteLattice P] [CompleteLattice Q]
    (f : P →o Q) :
    (∃ g : Q →o P, GaloisConnection f g) ↔ ∀ S : Set P, f (sSup S) = sSup (f '' S) := by
  rw [exists_rightAdjoint_iff_forall_isLUB]
  exact forall_congr' fun S ↦
    ⟨fun h ↦ h.unique (isLUB_sSup (f '' S)), fun h ↦ h ▸ isLUB_sSup (f '' S)⟩

/-- Complete-lattice specialization of the poset left-adjoint functor theorem: an order-preserving
map `f : P →o Q` between complete lattices admits a left adjoint if and only if it preserves
arbitrary meets `sInf`. -/
theorem exists_leftAdjoint_iff_map_sInf {P Q : Type*} [CompleteLattice P] [CompleteLattice Q]
    (f : P →o Q) :
    (∃ g : Q →o P, GaloisConnection g f) ↔ ∀ S : Set P, f (sInf S) = sInf (f '' S) := by
  rw [exists_leftAdjoint_iff_forall_isGLB]
  exact forall_congr' fun S ↦
    ⟨fun h ↦ h.unique (isGLB_sInf (f '' S)), fun h ↦ h ▸ isGLB_sInf (f '' S)⟩

/-! ### Priestley space of prime filters of a bounded distributive lattice -/

/-- The Priestley spectrum $\mathcal{F}_p(A)$ of a bounded distributive lattice $A$, whose points
are prime order filters of $A$ ordered by inclusion and equipped with the Priestley topology. -/
structure PrimeFilterSpectrum (A : Type*) [DistribLattice A] [BoundedOrder A] where
  /-- The underlying order filter on `A`. -/
  toPFilter : Order.PFilter A
  /-- Primality of `toPFilter`. -/
  isPrime' : toPFilter.IsPrime

namespace PrimeFilterSpectrum

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

/-- Automatic `Order.PFilter.IsPrime` instance for `P.toPFilter`. -/
instance instIsPrimeToPFilter (P : PrimeFilterSpectrum A) : P.toPFilter.IsPrime := P.isPrime'

/-- `SetLike` membership of lattice elements in points of `PrimeFilterSpectrum A`. -/
instance instSetLike : SetLike (PrimeFilterSpectrum A) A where
  coe P := P.toPFilter
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `PrimeFilterSpectrum A`. -/
instance instPartialOrder : PartialOrder (PrimeFilterSpectrum A) :=
  PartialOrder.ofSetLike (PrimeFilterSpectrum A)

/-- Two points of `PrimeFilterSpectrum A` are equal iff they contain the same elements of `A`. -/
@[ext] theorem ext {P Q : PrimeFilterSpectrum A} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q := SetLike.ext h

/-- Membership in `⟨F, hF⟩ : PrimeFilterSpectrum A` coincides with membership in `F`. -/
@[simp, grind =] lemma mem_mk_iff {F : Order.PFilter A} {hF : F.IsPrime} {a : A} :
    a ∈ (⟨F, hF⟩ : PrimeFilterSpectrum A) ↔ a ∈ F := Iff.rfl

/-- Membership in `P.toPFilter` coincides with membership in `P`. -/
@[simp, grind =] lemma mem_toPFilter_iff {P : PrimeFilterSpectrum A} {a : A} :
    a ∈ P.toPFilter ↔ a ∈ P := Iff.rfl

/-- Order comparison of underlying order filters coincides with the order on
`PrimeFilterSpectrum A`. -/
@[simp, grind =] lemma toPFilter_le_iff {P Q : PrimeFilterSpectrum A} :
    P.toPFilter ≤ Q.toPFilter ↔ P ≤ Q := Iff.rfl

/-- Every point of `PrimeFilterSpectrum A` contains `⊤`. -/
@[simp] lemma top_mem (P : PrimeFilterSpectrum A) : (⊤ : A) ∈ P := P.toPFilter.top_mem

/-- No point of `PrimeFilterSpectrum A` contains `⊥`. -/
@[simp] lemma bot_notMem (P : PrimeFilterSpectrum A) : (⊥ : A) ∉ P := P.toPFilter.bot_notMem

/-- A point of `PrimeFilterSpectrum A` contains `a ⊓ b` iff it contains both `a` and `b`. -/
@[simp, grind =] lemma inf_mem_iff {P : PrimeFilterSpectrum A} {a b : A} :
    a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P := P.toPFilter.inf_mem_iff

/-- A point of `PrimeFilterSpectrum A` contains `a ⊔ b` iff it contains `a` or `b`. -/
@[simp, grind =] lemma sup_mem_iff {P : PrimeFilterSpectrum A} {a b : A} :
    a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := Order.PFilter.sup_mem_iff

/-- Upward closure of membership in a point of `PrimeFilterSpectrum A`. -/
lemma mem_of_le {P : PrimeFilterSpectrum A} {a b : A} (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.toPFilter.mem_of_le hab ha

/-- A point of `PrimeFilterSpectrum A` contains `s.inf f` iff it contains `f i` for all `i ∈ s`. -/
@[simp, grind =] lemma finsetInf_mem_iff {ι : Type*} {s : Finset ι} {f : ι → A}
    {P : PrimeFilterSpectrum A} : s.inf f ∈ P ↔ ∀ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

/-- A point of `PrimeFilterSpectrum A` contains `s.sup f` iff it contains `f i` for some `i ∈ s`. -/
@[simp, grind =] lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → A}
    {P : PrimeFilterSpectrum A} : s.sup f ∈ P ↔ ∃ i ∈ s, f i ∈ P := by
  classical induction s using Finset.induction_on with | empty => simp | insert _ _ _ h => simp [h]

/-- Characteristic indicator map embedding `PrimeFilterSpectrum A` into the Cantor cube
`A → Bool`. -/
noncomputable def indicator (P : PrimeFilterSpectrum A) (a : A) : Bool := by
  classical exact decide (a ∈ P)

/-- Definitional unfolding of `Order.PrimeFilterSpectrum.indicator`. -/
lemma indicator_def (P : PrimeFilterSpectrum A) (a : A) :
    P.indicator a = @decide (a ∈ P) (Classical.propDecidable (a ∈ P)) := by classical rfl

/-- `P.indicator a = true` iff `a ∈ P`. -/
@[simp, grind =] lemma indicator_eq_true_iff {P : PrimeFilterSpectrum A} {a : A} :
    P.indicator a = true ↔ a ∈ P := by classical simp [indicator]

/-- `P.indicator a = false` iff `a ∉ P`. -/
@[simp, grind =] lemma indicator_eq_false_iff {P : PrimeFilterSpectrum A} {a : A} :
    P.indicator a = false ↔ a ∉ P := by classical simp [indicator]

/-- `Order.PrimeFilterSpectrum.indicator` is injective. -/
theorem indicator_injective : Function.Injective (indicator (A := A)) := fun _ _ h ↦
  ext fun a ↦ by rw [← indicator_eq_true_iff, ← indicator_eq_true_iff, h]

/-- The Priestley topology on `PrimeFilterSpectrum A`, induced from `A → Bool` along
`indicator`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (PrimeFilterSpectrum A) :=
  TopologicalSpace.induced indicator Pi.topologicalSpace

/-- Subbasic clopen upper set $i(a) = \{P \in \mathcal{F}_p(A) \mid a \in P\}$. -/
def basicOpen (a : A) : Set (PrimeFilterSpectrum A) := {P | a ∈ P}

/-- Definitional unfolding of `Order.PrimeFilterSpectrum.basicOpen`. -/
lemma basicOpen_def (a : A) : basicOpen a = {P : PrimeFilterSpectrum A | a ∈ P} := rfl

/-- Membership in `basicOpen a` is equivalent to `a ∈ P`. -/
@[simp, grind =] lemma mem_basicOpen_iff {a : A} {P : PrimeFilterSpectrum A} :
    P ∈ basicOpen a ↔ a ∈ P := Iff.rfl

/-- `basicOpen ⊤` is the whole spectrum. -/
@[simp, grind =] lemma basicOpen_top : basicOpen (⊤ : A) = Set.univ := by ext P; simp

/-- `basicOpen ⊥` is the empty set. -/
@[simp, grind =] lemma basicOpen_bot : basicOpen (⊥ : A) = ∅ := by ext P; simp

/-- `basicOpen` converts binary meets into intersections. -/
@[simp, grind =] lemma basicOpen_inf (a b : A) : basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by
  ext P; simp

/-- `basicOpen` converts binary joins into unions. -/
@[simp, grind =] lemma basicOpen_sup (a b : A) : basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b := by
  ext P; simp

/-- Continuity of `Order.PrimeFilterSpectrum.indicator` with respect to the Priestley topology. -/
theorem continuous_indicator : Continuous (indicator (A := A)) := continuous_induced_dom

/-- Every basic set `basicOpen a` is clopen in the Priestley topology on `PrimeFilterSpectrum A`. -/
theorem isClopen_basicOpen (a : A) : IsClopen (basicOpen a) := by
  have heq : basicOpen a = indicator ⁻¹' ((fun g : A → Bool ↦ g a) ⁻¹' {true}) := by ext P; simp
  exact heq ▸ (isClopen_discrete {true}).preimage ((continuous_apply a).comp continuous_indicator)

/-- Every basic set `basicOpen a` is upward closed in `PrimeFilterSpectrum A`. -/
theorem isUpperSet_basicOpen (a : A) : IsUpperSet (basicOpen a) := fun _ _ hPQ haP ↦ hPQ haP

/-- The induced Priestley topology on `PrimeFilterSpectrum A` coincides with the topology generated
by the subbasis $\{i(a), i(a)^{\mathrm{c}} \mid a \in A\}$. -/
theorem priestleyTopology_eq_generateFrom :
    (instTopologicalSpace : TopologicalSpace (PrimeFilterSpectrum A)) =
      TopologicalSpace.generateFrom
        ({s | ∃ a : A, s = basicOpen a} ∪ {s | ∃ a : A, s = (basicOpen a)ᶜ}) := by
  let sub : Set (Set (PrimeFilterSpectrum A)) :=
    {s | ∃ a : A, s = basicOpen a} ∪ {s | ∃ a : A, s = (basicOpen a)ᶜ}
  refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
  · rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (isClopen_basicOpen a).isOpen
    · exact (isClopen_basicOpen a).compl.isOpen
  · change TopologicalSpace.generateFrom sub ≤ TopologicalSpace.induced indicator
      (⨅ a : A, TopologicalSpace.induced (fun g : A → Bool ↦ g a) instTopologicalSpaceBool)
    rw [induced_iInf, le_iInf_iff]
    intro a
    rw [induced_compose, TopologicalSpace.le_def]
    intro s hs
    obtain ⟨u, -, rfl⟩ := isOpen_induced_iff.mp hs
    have ht : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : PrimeFilterSpectrum A | ((fun g : A → Bool ↦ g a) ∘ indicator) P = true} := by
      have heq : {P : PrimeFilterSpectrum A | ((fun g : A → Bool ↦ g a) ∘ indicator) P = true} =
          basicOpen a := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
    have hf : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : PrimeFilterSpectrum A | ((fun g : A → Bool ↦ g a) ∘ indicator) P = false} := by
      have heq : {P : PrimeFilterSpectrum A | ((fun g : A → Bool ↦ g a) ∘ indicator) P = false} =
          (basicOpen a)ᶜ := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
    exact @isOpen_preimage_bool _ (TopologicalSpace.generateFrom sub) _ ht hf u

/-- Basic differences `basicOpen a \ basicOpen b` form a clopen topological basis for the Priestley
topology on `PrimeFilterSpectrum A`. -/
theorem isTopologicalBasis_basicOpen_sdiff :
    TopologicalSpace.IsTopologicalBasis
      {s : Set (PrimeFilterSpectrum A) | ∃ a b : A, s = basicOpen a \ basicOpen b} where
  exists_subset_inter := by
    rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ P hP
    refine ⟨basicOpen (a₁ ⊓ a₂) \ basicOpen (b₁ ⊔ b₂), ⟨a₁ ⊓ a₂, b₁ ⊔ b₂, rfl⟩, ?_, ?_⟩
    · simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_basicOpen_iff] at hP
      simp [hP.1.1, hP.2.1, hP.1.2, hP.2.2]
    · intro Q hQ
      simp only [Set.mem_sdiff, basicOpen_inf, basicOpen_sup, Set.mem_inter_iff,
        Set.mem_union, not_or] at hQ
      exact ⟨⟨hQ.1.1, hQ.2.1⟩, ⟨hQ.1.2, hQ.2.2⟩⟩
  sUnion_eq := Set.sUnion_eq_univ_iff.mpr fun _ ↦ ⟨Set.univ, ⟨⊤, ⊥, by simp⟩, trivial⟩
  eq_generateFrom := by
    refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
    · rintro _ ⟨a, b, rfl⟩
      exact ((isClopen_basicOpen a).diff (isClopen_basicOpen b)).isOpen
    · rw [priestleyTopology_eq_generateFrom]
      refine TopologicalSpace.generateFrom_anti ?_
      rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨a, ⊥, by simp⟩
      · exact ⟨⊤, a, by ext P; simp⟩

private def indicatorConstraintSet : Set (A → Bool) :=
  {g | g ⊤ = true} ∩ {g | g ⊥ = false} ∩
    (⋂ (a : A) (b : A), {g | g (a ⊓ b) = (g a && g b)}) ∩
    (⋂ (a : A) (b : A), {g | g (a ⊔ b) = (g a || g b)})

private lemma isClosed_indicatorConstraintSet :
    IsClosed (indicatorConstraintSet (A := A)) := by
  have hand : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
  have hor : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
  refine (((isClosed_eq (continuous_apply (⊤ : A)) continuous_const).inter
    (isClosed_eq (continuous_apply (⊥ : A)) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : A → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hand.comp hpair)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : A → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hor.comp hpair)

private lemma range_indicator_eq :
    Set.range (indicator (A := A)) = indicatorConstraintSet (A := A) := by
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    exact ⟨⟨⟨by simp, by simp⟩, Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩,
      Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩
  · rintro ⟨⟨⟨htop, hbot⟩, hinf⟩, hsup⟩
    have hinf' : ∀ a b : A, g (a ⊓ b) = (g a && g b) := fun a b ↦ Set.mem_iInter₂.mp hinf a b
    have hsup' : ∀ a b : A, g (a ⊔ b) = (g a || g b) := fun a b ↦ Set.mem_iInter₂.mp hsup a b
    let F : Order.PFilter A := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : A | g a = true}) ⟨⊤, htop⟩
        (fun a ha b hb ↦ ⟨a ⊓ b, show g (a ⊓ b) = true by rw [hinf', ha, hb]; rfl,
          inf_le_left, inf_le_right⟩)
        (fun {a b} hab ha ↦ show g b = true by
          rw [← congrArg g (sup_eq_right.mpr hab), hsup', ha, Bool.true_or])
    have hPrime : F.IsPrime := Order.PFilter.isPrime_iff_bot_notMem_and_sup_mem.mpr
      ⟨fun h ↦ Bool.false_ne_true (hbot.symm.trans h),
        fun a b hab ↦ (Bool.or_eq_true (g a) (g b)).mp ((hsup' a b).symm.trans hab)⟩
    exact ⟨⟨F, hPrime⟩, funext fun a ↦
      Bool.eq_iff_iff.mpr (indicator_eq_true_iff (P := ⟨F, hPrime⟩) (a := a))⟩

/-- `Order.PrimeFilterSpectrum.indicator` is a closed topological embedding into `A → Bool`. -/
theorem isClosedEmbedding_indicator : Topology.IsClosedEmbedding (indicator (A := A)) where
  eq_induced := rfl
  injective := indicator_injective
  isClosed_range := (range_indicator_eq (A := A)) ▸ isClosed_indicatorConstraintSet (A := A)

/-- Tychonoff compactness of the prime filter spectrum `PrimeFilterSpectrum A`. -/
instance instCompactSpace : CompactSpace (PrimeFilterSpectrum A) :=
  isClosedEmbedding_indicator.compactSpace

/-- Hausdorff separation of `PrimeFilterSpectrum A`. -/
instance instT2Space : T2Space (PrimeFilterSpectrum A) := isClosedEmbedding_indicator.t2Space

/-- Priestley separation on `PrimeFilterSpectrum A`: whenever `¬ P ≤ Q`, some clopen upper set
`basicOpen a` contains `P` and omits `Q`. -/
instance instPriestleySpace : PriestleySpace (PrimeFilterSpectrum A) where
  priestley {P Q} hnot := by
    have hex : ∃ a ∈ P, a ∉ Q := by by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨a, haP, haQ⟩ := hex
    exact ⟨basicOpen a, isClopen_basicOpen a, isUpperSet_basicOpen a, haP, haQ⟩

/-- Spectral clopen upper set $i(a) \in \mathrm{ClopenUpperSet}(\mathcal{F}_p(A))$. -/
noncomputable def toClopenUpperSet (a : A) : ClopenUpperSet (PrimeFilterSpectrum A) :=
  ClopenUpperSet.ofIsClopen (basicOpen a) (isClopen_basicOpen a) (isUpperSet_basicOpen a)

/-- Definitional unfolding of `Order.PrimeFilterSpectrum.toClopenUpperSet`. -/
lemma toClopenUpperSet_def (a : A) :
    toClopenUpperSet a =
      ClopenUpperSet.ofIsClopen (basicOpen a) (isClopen_basicOpen a) (isUpperSet_basicOpen a) :=
  rfl

/-- Underlying set of `toClopenUpperSet a` is `basicOpen a`. -/
@[simp, grind =] lemma coe_toClopenUpperSet (a : A) :
    (toClopenUpperSet a : Set (PrimeFilterSpectrum A)) = basicOpen a := rfl

/-- Membership characterization for `Order.PrimeFilterSpectrum.toClopenUpperSet a`. -/
@[simp, grind =] lemma mem_toClopenUpperSet_iff {a : A} {P : PrimeFilterSpectrum A} :
    P ∈ toClopenUpperSet a ↔ a ∈ P := Iff.rfl

/-- `Order.PrimeFilterSpectrum.toClopenUpperSet` preserves and reflects the lattice order. -/
@[simp, grind =] theorem toClopenUpperSet_le_iff {a b : A} :
    toClopenUpperSet a ≤ toClopenUpperSet b ↔ a ≤ b :=
  ⟨fun h ↦ Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ha ↦ @h ⟨P, hP⟩ ha,
    fun hab _ ha ↦ mem_of_le hab ha⟩

/-- `Order.PrimeFilterSpectrum.toClopenUpperSet` is injective. -/
theorem toClopenUpperSet_injective : Function.Injective (toClopenUpperSet (A := A)) :=
  fun _ _ h ↦ le_antisymm (toClopenUpperSet_le_iff.mp h.le) (toClopenUpperSet_le_iff.mp h.ge)

/-- `toClopenUpperSet` sends `⊤` to `⊤`. -/
@[simp, grind =] lemma toClopenUpperSet_top :
    toClopenUpperSet (⊤ : A) = ⊤ := by ext P; simp

/-- `toClopenUpperSet` sends `⊥` to `⊥`. -/
@[simp, grind =] lemma toClopenUpperSet_bot :
    toClopenUpperSet (⊥ : A) = ⊥ := by ext P; simp

/-- `toClopenUpperSet` preserves binary meets. -/
@[simp, grind =] lemma toClopenUpperSet_inf (a b : A) :
    toClopenUpperSet (a ⊓ b) = toClopenUpperSet a ⊓ toClopenUpperSet b := by ext P; simp

/-- `toClopenUpperSet` preserves binary joins. -/
@[simp, grind =] lemma toClopenUpperSet_sup (a b : A) :
    toClopenUpperSet (a ⊔ b) = toClopenUpperSet a ⊔ toClopenUpperSet b := by ext P; simp

/-- Surjectivity of `Order.PrimeFilterSpectrum.toClopenUpperSet` onto all clopen upper sets of
`PrimeFilterSpectrum A`. -/
theorem toClopenUpperSet_surjective : Function.Surjective (toClopenUpperSet (A := A)) := by
  intro U
  let Uc : Set (PrimeFilterSpectrum A) := (U : Set (PrimeFilterSpectrum A))ᶜ
  have hpoint : ∀ p : U, ∃ c : A, p.1 ∈ basicOpen c ∧ basicOpen c ⊆ U := fun p ↦ by
    have hsep : ∀ q : Uc, ∃ a : A, a ∈ p.1 ∧ a ∉ q.1 := fun q ↦ by
      have hnotle : ¬ p.1 ≤ q.1 := fun hpq ↦ q.2 (U.upper hpq p.2)
      by_contra hall; push Not at hall; exact hnotle hall
    choose a ha_mem ha_notMem using hsep
    obtain ⟨s, hs⟩ := U.isClopen.compl.isClosed.isCompact.elim_finite_subcover
      (fun q : Uc ↦ (basicOpen (a q))ᶜ) (fun q ↦ (isClopen_basicOpen (a q)).compl.isOpen)
      (fun Q hQ ↦ Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, ha_notMem ⟨Q, hQ⟩⟩)
    refine ⟨s.inf a, finsetInf_mem_iff.mpr fun q _ ↦ ha_mem q, fun Q hQ ↦ ?_⟩
    by_contra hQU
    obtain ⟨q, hqs, hQa⟩ := Set.mem_iUnion₂.mp (hs hQU)
    exact hQa (finsetInf_mem_iff.mp hQ q hqs)
  choose c hc_mem hc_sub using hpoint
  obtain ⟨t, ht⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun p : U ↦ basicOpen (c p)) (fun p ↦ (isClopen_basicOpen (c p)).isOpen)
    (fun P hP ↦ Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hc_mem ⟨P, hP⟩⟩)
  refine ⟨t.sup c, ?_⟩
  ext P
  simp only [coe_toClopenUpperSet, mem_basicOpen_iff, finsetSup_mem_iff, SetLike.mem_coe]
  exact ⟨fun ⟨p, _, hPc⟩ ↦ hc_sub p hPc, fun hPU ↦ by
    obtain ⟨p, hpt, hPc⟩ := Set.mem_iUnion₂.mp (ht hPU); exact ⟨p, hpt, hPc⟩⟩

variable (A) in
/-- Priestley representation of bounded distributive lattices: every bounded distributive lattice
`A` is order-isomorphic to the lattice `ClopenUpperSet (PrimeFilterSpectrum A)` of clopen upper
sets of its prime filter spectrum. -/
noncomputable def clopenUpperSetEquiv : A ≃o ClopenUpperSet (PrimeFilterSpectrum A) where
  toEquiv := Equiv.ofBijective toClopenUpperSet
    ⟨toClopenUpperSet_injective, toClopenUpperSet_surjective⟩
  map_rel_iff' := toClopenUpperSet_le_iff

/-- Evaluation of `Order.PrimeFilterSpectrum.clopenUpperSetEquiv A` equals `toClopenUpperSet`. -/
@[simp, grind =] lemma clopenUpperSetEquiv_apply (a : A) :
    clopenUpperSetEquiv A a = toClopenUpperSet a := rfl

/-- Underlying set of `clopenUpperSetEquiv A a` is `basicOpen a`. -/
@[simp, grind =] lemma coe_clopenUpperSetEquiv_apply (a : A) :
    (clopenUpperSetEquiv A a : Set (PrimeFilterSpectrum A)) = basicOpen a := rfl

/-- Membership characterization for `Order.PrimeFilterSpectrum.clopenUpperSetEquiv A a`. -/
@[grind =] lemma mem_clopenUpperSetEquiv_iff {a : A} {P : PrimeFilterSpectrum A} :
    P ∈ clopenUpperSetEquiv A a ↔ a ∈ P := Iff.rfl

/-- Inverse of `clopenUpperSetEquiv A` evaluated on `toClopenUpperSet a` recovers `a`. -/
@[simp, grind =] lemma clopenUpperSetEquiv_symm_toClopenUpperSet (a : A) :
    (clopenUpperSetEquiv A).symm (toClopenUpperSet a) = a :=
  (clopenUpperSetEquiv A).symm_apply_apply a

/-- For every clopen upper set `U`, `basicOpen` of `(clopenUpperSetEquiv A).symm U` equals `U`. -/
@[simp, grind =] lemma basicOpen_clopenUpperSetEquiv_symm
    (U : ClopenUpperSet (PrimeFilterSpectrum A)) :
    basicOpen ((clopenUpperSetEquiv A).symm U) = (U : Set (PrimeFilterSpectrum A)) := by
  change (clopenUpperSetEquiv A ((clopenUpperSetEquiv A).symm U) : Set (PrimeFilterSpectrum A)) = U
  rw [(clopenUpperSetEquiv A).apply_symm_apply]

/-- Normal-form representation of clopen subsets of `PrimeFilterSpectrum A`: every clopen set `U`
equals a finite union $\bigcup_{r=1}^n (i(a_r) \cap i(b_r)^{\mathrm{c}})$ for suitable elements
$a_r, b_r \in A$. -/
theorem exists_finset_eq_biUnion_basicOpen_inter_compl_of_isClopen
    {U : Set (PrimeFilterSpectrum A)} (hU : IsClopen U) :
    ∃ (n : ℕ) (a b : Fin n → A), U = ⋃ r : Fin n, basicOpen (a r) ∩ (basicOpen (b r))ᶜ := by
  classical
  have hbasis : ∀ p : U, ∃ ab : A × A,
      p.1 ∈ basicOpen ab.1 \ basicOpen ab.2 ∧ basicOpen ab.1 \ basicOpen ab.2 ⊆ U := fun p ↦ by
    obtain ⟨_, ⟨a, b, rfl⟩, hpv, hvU⟩ :=
      isTopologicalBasis_basicOpen_sdiff.exists_subset_of_mem_open p.2 hU.isOpen
    exact ⟨(a, b), hpv, hvU⟩
  choose ab hab_mem hab_sub using hbasis
  obtain ⟨t, ht⟩ := hU.isClosed.isCompact.elim_finite_subcover
    (fun p : U ↦ basicOpen (ab p).1 \ basicOpen (ab p).2)
    (fun p ↦ ((isClopen_basicOpen (ab p).1).diff (isClopen_basicOpen (ab p).2)).isOpen)
    (fun P hP ↦ Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hab_mem ⟨P, hP⟩⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  refine ⟨t.card, fun r ↦ (ab (e r).1).1, fun r ↦ (ab (e r).1).2, ?_⟩
  ext P
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
  refine ⟨fun hPU ↦ ?_, fun ⟨r, hPa, hPb⟩ ↦ hab_sub (e r).1 ⟨hPa, hPb⟩⟩
  obtain ⟨p, hpt, hPab⟩ := Set.mem_iUnion₂.mp (ht hPU)
  refine ⟨e.symm ⟨p, hpt⟩, ?_⟩
  have heq : (e (e.symm ⟨p, hpt⟩)).1 = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hpt⟩)
  rw [heq]
  exact hPab

end PrimeFilterSpectrum

end Order

/-! ### Locale (`Order.Frame`) structure on `Order.Ideal B` -/

namespace Order.Ideal

/-- Directed finite-join characterization of arbitrary suprema in `Order.Ideal B`: for any family
`S` of order ideals on a join-semilattice `B` with bottom, an element `x : B` belongs to `sSup S`
if and only if `x ≤ t.sup g` for some finite subfamily `t` of ideals in `S` and elements
`g J ∈ J`. -/
theorem mem_sSup_iff_exists_finset {B : Type*} [SemilatticeSup B] [OrderBot B]
    {S : Set (Order.Ideal B)} {x : B} :
    x ∈ sSup S ↔
      ∃ (t : Finset (Order.Ideal B)) (g : Order.Ideal B → B),
        (∀ J ∈ t, J ∈ S ∧ g J ∈ J) ∧ x ≤ t.sup g := by
  classical
  let K : Order.Ideal B :=
    { carrier := {y : B | ∃ (t : Finset (Order.Ideal B)) (g : Order.Ideal B → B),
        (∀ J ∈ t, J ∈ S ∧ g J ∈ J) ∧ y ≤ t.sup g}
      lower' := fun _ _ hyz ⟨t, g, htg, hz⟩ ↦ ⟨t, g, htg, hyz.trans hz⟩
      nonempty' := ⟨⊥, ∅, fun _ ↦ ⊥, fun _ hJ ↦ False.elim (Finset.notMem_empty _ hJ), bot_le⟩
      directed' := fun y₁ ⟨t₁, g₁, h₁, hy₁⟩ y₂ ⟨t₂, g₂, h₂, hy₂⟩ ↦ by
        let g : Order.Ideal B → B :=
          fun J ↦ (if J ∈ t₁ then g₁ J else ⊥) ⊔ (if J ∈ t₂ then g₂ J else ⊥)
        refine ⟨y₁ ⊔ y₂, ⟨t₁ ∪ t₂, g, fun J hJ ↦ ?_, sup_le ?_ ?_⟩, le_sup_left, le_sup_right⟩
        · refine ⟨(Finset.mem_union.mp hJ).elim (fun h ↦ (h₁ J h).1) (fun h ↦ (h₂ J h).1),
            J.sup_mem ?_ ?_⟩
          · split_ifs with hJt₁
            · exact (h₁ J hJt₁).2
            · exact J.bot_mem
          · split_ifs with hJt₂
            · exact (h₂ J hJt₂).2
            · exact J.bot_mem
        · refine hy₁.trans (Finset.sup_le fun J hJt₁ ↦ ?_)
          refine le_trans ?_ (Finset.le_sup (f := g) (Finset.mem_union_left t₂ hJt₁))
          simp [g, hJt₁]
        · refine hy₂.trans (Finset.sup_le fun J hJt₂ ↦ ?_)
          refine le_trans ?_ (Finset.le_sup (f := g) (Finset.mem_union_right t₁ hJt₂))
          simp [g, hJt₂] }
  have hSK : sSup S = K := by
    refine le_antisymm (sSup_le fun I hIS y hyI ↦ ?_) (fun y ⟨t, g, htg, hy⟩ ↦ ?_)
    · refine ⟨{I}, fun _ ↦ y, fun J hJ ↦ ?_, by simp⟩
      rw [Finset.mem_singleton.mp hJ]
      exact ⟨hIS, hyI⟩
    · refine (sSup S).lower hy ((sSup S).finsetSup_mem_iff.mpr fun J hJt ↦ ?_)
      exact le_sSup (htg J hJt).1 (htg J hJt).2
  change x ∈ sSup S ↔ x ∈ K
  rw [hSK]

end Order.Ideal

end Papers.arxiv_2405_04625

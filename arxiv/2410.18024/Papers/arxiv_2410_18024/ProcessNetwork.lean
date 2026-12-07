module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adittya Chaudhuri, Ralf Köhl, Olaf
   Wolkenhauer, "A mathematical framework to study organising principles in graphical
   representations of biochemical processes", arXiv:2410.18024 (v2),
   https://arxiv.org/abs/2410.18024v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.Provenance
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Fintype

/-!
# Process Species, Process Networks, and the Category `Process_n`

This module formalizes the core definitions and categorical results of Section 3 and Subsection 4.1
of Chaudhuri, Köhl, and Wolkenhauer, *A mathematical framework to study organising principles in
graphical representations of biochemical processes* (`arXiv:2410.18024v2`), under standard Lean
axioms. Concrete examples and Remark 4.6 (Petri nets with links) live in
`Papers.arxiv_2410_18024.ProcessNetworkExamples`.

## Main declarations

* `Papers.arxiv_2410_18024.AdditiveBool`: Abbreviation for the canonical Boolean semiring
  `ProvenanceSemiring.BoolSemiring` ($\mathbb{B} = (\{0, 1\}, +)$ with $1 + 1 = 1$).
* `Papers.arxiv_2410_18024.BoolFreeMonoid`: The free commutative monoid $\mathbb{B}[E]$ on a
  set $E$ with coefficients in $\mathbb{B}$, modeled as `E →₀ AdditiveBool`, together with
  generators `BoolFreeMonoid.of`, functorial pushforward `BoolFreeMonoid.map`, idempotence, and
  canonical isomorphism `BoolFreeMonoid.supportEquiv : BoolFreeMonoid E ≃ Finset E`.
* `Papers.arxiv_2410_18024.ProcessNetwork`, `Papers.arxiv_2410_18024.FinProcessNetwork`:
  An $n$-legged process network $\mathcal{B} = (E, B, \{l_i\}_n)$ and its finite-carrier variant.
* `Papers.arxiv_2410_18024.ProcessNetwork.evalLegs`,
  `Papers.arxiv_2410_18024.ProcessNetwork.IsMissingLeg`,
  `Papers.arxiv_2410_18024.ProcessNetwork.relevantEntities`,
  `Papers.arxiv_2410_18024.ProcessNetwork.relevantEntitiesCard`: The evaluation function
  $b_{\mathrm{legs}}$, missing-leg predicate, relevant entity sets $\bar{e}_{i, b}$, and
  cardinalities $m^i_b = |\bar{e}_{i, b}|$.
* `Papers.arxiv_2410_18024.ProcessNetwork.Hom`: Morphisms of $n$-legged process networks and
  Lemma 3.5 on evaluation functions and relevant-entity cardinalities.
* `Papers.arxiv_2410_18024.instCategoryProcessNetwork`,
  `Papers.arxiv_2410_18024.processNetworkEquivComma`,
  `Papers.arxiv_2410_18024.instHasFiniteColimitsProcessNetwork`: The category
  $\mathbf{Process}_n$, its equivalence with the comma category $\mathrm{Id}/\mathbb{B}[-]^n$,
  and its finite cocompleteness (plus finite-carrier `FinProcessNetwork` versions).
* `Papers.arxiv_2410_18024.ProcessNetwork.coprod`,
  `Papers.arxiv_2410_18024.ProcessNetwork.isColimitCoprodCofan`,
  `Papers.arxiv_2410_18024.ProcessNetwork.coprodIso`: Explicit binary coproducts in
  $\mathbf{Process}_n$.
* `Papers.arxiv_2410_18024.ProcessNetwork.embeddingFunctor`,
  `Papers.arxiv_2410_18024.ProcessNetwork.exists_full_faithful_embedding_of_lt`: Full and
  faithful leg-extension embedding $\mathbf{Process}_m \hookrightarrow \mathbf{Process}_n$ for
  $m \le n$.

## Source correspondence

* Definition 3.1 ↔
  `AdditiveBool`, `BoolFreeMonoid`, `ProcessNetwork`, `FinProcessNetwork`
* Definition 3.2 ↔
  `ProcessNetwork.evalLegs`, `ProcessNetwork.IsMissingLeg`
* Remark 3.3 ↔
  `ProcessNetwork.relevantEntities`, `ProcessNetwork.relevantEntitiesCard`,
  `ProcessNetwork.leg_eq_sum_relevantEntities`
* Definition 3.4 ↔ `ProcessNetwork.Hom`
* Lemma 3.5 ↔
  `ProcessNetwork.Hom.evalLegs_eq_zero_of_hom`,
  `ProcessNetwork.Hom.evalLegs_ne_zero_of_hom`,
  `ProcessNetwork.Hom.relevantEntitiesCard_le_of_hom`
* Proposition 4.1 ↔ `instCategoryProcessNetwork`
* Lemma 4.2 ↔ `processNetworkEquivComma`,
  `finProcessNetworkEquivComma`
* Proposition 4.3 ↔
  `instHasFiniteColimitsProcessNetwork`, `instHasFiniteColimitsFinProcessNetwork`
* Lemma 4.4 ↔
  `ProcessNetwork.coprod`, `ProcessNetwork.isColimitCoprodCofan`, `ProcessNetwork.coprodIso`
* Proposition 4.5 ↔
  `ProcessNetwork.embeddingFunctor`, `ProcessNetwork.exists_full_faithful_embedding_of_lt`

## Formalization Notes

See `README.md#formalization-notes` for Remark 4.6 (formalized in
`Papers.arxiv_2410_18024.ProcessNetworkExamples`).
-/

@[expose] public section

namespace Papers.arxiv_2410_18024

open CategoryTheory CategoryTheory.Limits

universe w w' u v

/-! ### 1. The Additive Boolean Monoid `𝔹` and Free Commutative Monoid `𝔹[E]` -/

/-- The additive Boolean monoid `𝔹 = ({0, 1}, +)` where `0 + 0 = 0`, `0 + 1 = 1`, `1 + 0 = 1`,
and `1 + 1 = 1`, realized via the canonical Boolean semiring `ProvenanceSemiring.BoolSemiring`. -/
abbrev AdditiveBool : Type := ProvenanceSemiring.BoolSemiring

namespace AdditiveBool

/-- The addition table entry `0 + 0 = 0` in `𝔹`. -/
theorem zero_add_zero : (0 : AdditiveBool) + 0 = 0 := rfl

/-- The addition table entry `0 + 1 = 1` in `𝔹`. -/
theorem zero_add_one : (0 : AdditiveBool) + 1 = 1 := rfl

/-- The addition table entry `1 + 0 = 1` in `𝔹`. -/
theorem one_add_zero : (1 : AdditiveBool) + 0 = 1 := rfl

/-- The addition table entry `1 + 1 = 1` in `𝔹`. -/
theorem one_add_one : (1 : AdditiveBool) + 1 = 1 := rfl

/-- Addition in `𝔹` is idempotent: `x + x = x`. -/
theorem add_self (x : AdditiveBool) : x + x = x :=
  ProvenanceSemiring.add_self_eq x

/-- In `𝔹`, `1 + x = 1` for every `x`. -/
theorem one_add (x : AdditiveBool) : 1 + x = 1 := by
  rcases x with ⟨_ | _⟩ <;> rfl

/-- In `𝔹`, `x + 1 = 1` for every `x`. -/
theorem add_one (x : AdditiveBool) : x + 1 = 1 := by
  rcases x with ⟨_ | _⟩ <;> rfl

/-- Every element of `𝔹` is either `0` or `1`. -/
theorem eq_zero_or_eq_one (x : AdditiveBool) : x = 0 ∨ x = 1 :=
  ProvenanceSemiring.BoolSemiring.eq_zero_or_eq_one x

/-- An element of `𝔹` is nonzero if and only if it is `1`. -/
theorem ne_zero_iff_eq_one {x : AdditiveBool} : x ≠ 0 ↔ x = 1 := by
  rcases x with ⟨_ | _⟩ <;> decide

/-- A sum in `𝔹` vanishes if and only if both summands vanish. -/
theorem add_eq_zero_iff {a b : AdditiveBool} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide

/-- A sum in `𝔹` is nonzero if and only if at least one summand is nonzero. -/
theorem add_ne_zero_iff {a b : AdditiveBool} : a + b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide

end AdditiveBool

/-- The free commutative monoid `𝔹[E]` on a type `E` of entities with coefficients in the
additive Boolean monoid `𝔹`, modeled as finitely supported functions `E →₀ AdditiveBool`. -/
abbrev BoolFreeMonoid (E : Type u) : Type u := E →₀ AdditiveBool

namespace BoolFreeMonoid

variable {E : Type u} {E' : Type v} {E'' : Type w}

/-- The generator `e ∈ 𝔹[E]` sending `e` to `1` and all other elements to `0`. -/
noncomputable def of (e : E) : BoolFreeMonoid E := Finsupp.single e 1

theorem of_def (e : E) : of e = Finsupp.single e 1 := rfl

@[simp] theorem of_ne_zero (e : E) : of e ≠ 0 := by simp [of]

@[simp] theorem support_of (e : E) : (of e).support = {e} :=
  Finsupp.support_single e (by decide : (1 : AdditiveBool) ≠ 0)

theorem apply_of_self (e : E) : of e e = 1 := Finsupp.single_eq_same

/-- An entity `e` has coefficient `1` in `x ∈ 𝔹[E]` if and only if `e ∈ x.support`. -/
theorem apply_eq_one_iff {x : BoolFreeMonoid E} {e : E} : x e = 1 ↔ e ∈ x.support := by
  rw [Finsupp.mem_support_iff, AdditiveBool.ne_zero_iff_eq_one]

/-- An entity `e` has coefficient `0` in `x ∈ 𝔹[E]` if and only if `e ∉ x.support`. -/
theorem apply_eq_zero_iff {x : BoolFreeMonoid E} {e : E} : x e = 0 ↔ e ∉ x.support :=
  Finsupp.notMem_support_iff.symm

/-- Addition in `𝔹[E]` is idempotent: `x + x = x`. -/
theorem add_self (x : BoolFreeMonoid E) : x + x = x := by
  ext e
  exact congr_arg ProvenanceSemiring.BoolSemiring.toBool (AdditiveBool.add_self (x e))

/-- The support of a sum in `𝔹[E]` is the union of the supports. -/
theorem support_add [DecidableEq E] (x y : BoolFreeMonoid E) :
    (x + y).support = x.support ∪ y.support := by
  ext e
  simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, ne_eq,
    AdditiveBool.add_eq_zero_iff, not_and_or]

/-- The support of a finite sum in `𝔹[E]` is the biUnion of the supports of the summands. -/
theorem support_sum [DecidableEq E] {ι : Type*} (s : Finset ι) (f : ι → BoolFreeMonoid E) :
    (∑ i ∈ s, f i).support = s.biUnion (fun i ↦ (f i).support) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, support_add, ih, Finset.biUnion_insert]

/-- The support of a formal sum of distinct generators over `s : Finset E` is `s`. -/
theorem support_sum_of (s : Finset E) : (∑ e ∈ s, of e).support = s := by
  classical
  rw [support_sum]
  simp

/-- Two elements of `𝔹[E]` are equal if and only if they have the same support (relevant entities).
-/
theorem ext_support {x y : BoolFreeMonoid E} : x = y ↔ x.support = y.support := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext e
  rcases AdditiveBool.eq_zero_or_eq_one (x e) with hx | hx <;>
    rcases AdditiveBool.eq_zero_or_eq_one (y e) with hy | hy
  · rw [hx, hy]
  · exfalso
    have he : e ∈ y.support := apply_eq_one_iff.mp hy
    rw [← h, ← apply_eq_one_iff, hx] at he
    exact absurd he (by decide)
  · exfalso
    have he : e ∈ x.support := apply_eq_one_iff.mp hx
    rw [h, ← apply_eq_one_iff, hy] at he
    exact absurd he (by decide)
  · rw [hx, hy]

/-- Every element `x ∈ 𝔹[E]` is uniquely written as the sum of distinct generators over its
support. -/
theorem eq_sum_support (x : BoolFreeMonoid E) : x = ∑ e ∈ x.support, of e := by
  rw [ext_support, support_sum_of]

/-- The canonical equivalence between `𝔹[E]` and finite subsets `Finset E` sending `x` to its
support. -/
noncomputable def supportEquiv (E : Type u) : BoolFreeMonoid E ≃ Finset E where
  toFun x := x.support
  invFun s := ∑ e ∈ s, of e
  left_inv x := (eq_sum_support x).symm
  right_inv s := support_sum_of s

@[simp] theorem supportEquiv_apply (x : BoolFreeMonoid E) : supportEquiv E x = x.support := rfl
@[simp] theorem supportEquiv_symm_apply (s : Finset E) :
    (supportEquiv E).symm s = ∑ e ∈ s, of e := rfl

/-- The unique monoid homomorphism `𝔹[α] : 𝔹[E] →+ 𝔹[E']` extending a function `α : E → E'`. -/
noncomputable def map (α : E → E') : BoolFreeMonoid E →+ BoolFreeMonoid E' :=
  Finsupp.mapDomain.addMonoidHom α

theorem map_def (α : E → E') : map α = Finsupp.mapDomain.addMonoidHom α := rfl

@[simp] theorem map_of (α : E → E') (e : E) : map α (of e) = of (α e) := by simp [map, of]
@[simp] theorem map_id (x : BoolFreeMonoid E) : map id x = x := by simp [map]

theorem map_id_hom : map (id : E → E) = AddMonoidHom.id (BoolFreeMonoid E) := by
  ext x; simp

theorem map_comp (α : E → E') (α' : E' → E'') (x : BoolFreeMonoid E) :
    map (α' ∘ α) x = map α' (map α x) :=
  Finsupp.mapDomain_comp

theorem map_comp_hom (α : E → E') (α' : E' → E'') :
    map (α' ∘ α) = (map α').comp (map α) :=
  Finsupp.mapDomain.addMonoidHom_comp α' α

/-- Universal property of `𝔹[E]`: `BoolFreeMonoid.map α` is the unique additive monoid homomorphism
extending `e ↦ BoolFreeMonoid.of (α e)`. -/
theorem map_unique {α : E → E'} (φ : BoolFreeMonoid E →+ BoolFreeMonoid E')
    (hφ : ∀ e : E, φ (of e) = of (α e)) : φ = map α := by
  refine AddMonoidHom.ext fun x ↦ ?_
  rw [eq_sum_support x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [hφ e, map_of]

/-- The support of `𝔹[α](x)` is the image of the support of `x` under `α`. -/
@[simp] theorem support_map [DecidableEq E'] (α : E → E') (x : BoolFreeMonoid E) :
    (map α x).support = x.support.image α := by
  classical
  conv_lhs => rw [eq_sum_support x]
  rw [map_sum, support_sum]
  ext e'
  simp only [map_of, support_of, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image,
    eq_comm]

/-- `𝔹[α](x) = 0` if and only if `x = 0`. -/
@[simp] theorem map_eq_zero_iff (α : E → E') (x : BoolFreeMonoid E) :
    map α x = 0 ↔ x = 0 := by
  classical
  rw [← Finsupp.support_eq_empty, support_map, Finset.image_eq_empty, Finsupp.support_eq_empty]

theorem map_ne_zero_iff (α : E → E') (x : BoolFreeMonoid E) : map α x ≠ 0 ↔ x ≠ 0 :=
  (map_eq_zero_iff α x).not

/-- Scoped `Fintype` instance on `BoolFreeMonoid E` when `E` is finite. -/
noncomputable scoped instance instFintype [Fintype E] : Fintype (BoolFreeMonoid E) := by
  classical exact Finsupp.fintype

/-- Scoped `Finite` instance on `BoolFreeMonoid E` when `E` is finite. -/
scoped instance instFinite [Finite E] : Finite (BoolFreeMonoid E) := by
  cases nonempty_fintype E; infer_instance

end BoolFreeMonoid

/-! ### 2. Process Networks, Process Species, Evaluation Functions, and Relevant Entities -/

/-- An `n`-legged process network `ℬ = (E, B, {l_i}_n)` consisting of a type `E` of entities,
a type `B` of process species, and an `n`-tuple of leg functions `l_i : B → 𝔹[E]` indexed by
`i : Fin n`. -/
structure ProcessNetwork (n : ℕ) where
  /-- The carrier type `E` of entities. -/
  E : Type u
  /-- The carrier type `B` of process species. -/
  B : Type u
  /-- The family of `n` leg functions `l_i : B → 𝔹[E]` indexed by `i : Fin n`. -/
  leg : Fin n → B → BoolFreeMonoid E

/-- An `n`-legged process network with finite carrier sets `E` and `B` in `FintypeCat`. -/
structure FinProcessNetwork (n : ℕ) where
  /-- The finite carrier set `E` of entities. -/
  E : FintypeCat.{u}
  /-- The finite carrier set `B` of process species. -/
  B : FintypeCat.{u}
  /-- The family of `n` leg functions `l_i : B → 𝔹[E]` indexed by `i : Fin n`. -/
  leg : Fin n → B → BoolFreeMonoid E

namespace FinProcessNetwork

/-- The underlying `ProcessNetwork` of a `FinProcessNetwork`. -/
abbrev toProcessNetwork {n : ℕ} (P : FinProcessNetwork.{u} n) : ProcessNetwork.{u} n where
  E := P.E
  B := P.B
  leg := P.leg

@[simp] theorem toProcessNetwork_E {n : ℕ} (P : FinProcessNetwork.{u} n) :
    P.toProcessNetwork.E = P.E := rfl
@[simp] theorem toProcessNetwork_B {n : ℕ} (P : FinProcessNetwork.{u} n) :
    P.toProcessNetwork.B = P.B := rfl
@[simp] theorem toProcessNetwork_leg {n : ℕ} (P : FinProcessNetwork.{u} n) (i : Fin n) (b : P.B) :
    P.toProcessNetwork.leg i b = P.leg i b := rfl

end FinProcessNetwork

namespace ProcessNetwork

variable {n : ℕ}

/-- A process network `P` is finite if both its entity type `P.E` and its process species type
`P.B` are finite. -/
def IsFinite (P : ProcessNetwork.{u} n) : Prop := Finite P.E ∧ Finite P.B

theorem isFinite_def (P : ProcessNetwork.{u} n) : P.IsFinite ↔ Finite P.E ∧ Finite P.B := Iff.rfl

theorem isFinite_toProcessNetwork (P : FinProcessNetwork.{u} n) : P.toProcessNetwork.IsFinite :=
  ⟨P.E.property, P.B.property⟩

/-- The evaluation function `b_legs : {l_1, ..., l_n} → 𝔹[E]` of a process species `b ∈ P.B`,
sending `i` to `l_i(b)`. -/
def evalLegs (P : ProcessNetwork.{u} n) (b : P.B) : Fin n → BoolFreeMonoid P.E :=
  fun i ↦ P.leg i b

@[simp] theorem evalLegs_apply (P : ProcessNetwork.{u} n) (b : P.B) (i : Fin n) :
    P.evalLegs b i = P.leg i b := rfl

/-- The `i`-th leg of a process species `b` is missing if `b_legs(l_i) = 0`. -/
def IsMissingLeg (P : ProcessNetwork.{u} n) (b : P.B) (i : Fin n) : Prop := P.evalLegs b i = 0

@[simp] theorem isMissingLeg_iff (P : ProcessNetwork.{u} n) (b : P.B) (i : Fin n) :
    P.IsMissingLeg b i ↔ P.leg i b = 0 := Iff.rfl

/-- The finite set `ē_{i, b}` of relevant entities attached to the `i`-th leg of process species
`b`, defined as the support of `l_i(b) ∈ 𝔹[E]`. -/
def relevantEntities (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B) : Finset P.E :=
  (P.leg i b).support

theorem relevantEntities_eq_support (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B) :
    P.relevantEntities i b = (P.leg i b).support := rfl

theorem mem_relevantEntities_iff_mem_support (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B)
    (e : P.E) :
    e ∈ P.relevantEntities i b ↔ e ∈ (P.leg i b).support := Iff.rfl

@[simp] theorem mem_relevantEntities_iff (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B)
    (e : P.E) : e ∈ P.relevantEntities i b ↔ P.leg i b e = 1 :=
  BoolFreeMonoid.apply_eq_one_iff.symm

/-- The number `m^i_b = |ē_{i, b}|` of relevant entities on the `i`-th leg of process species
`b`. -/
def relevantEntitiesCard (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B) : ℕ :=
  (P.relevantEntities i b).card

theorem relevantEntitiesCard_def (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B) :
    P.relevantEntitiesCard i b = (P.relevantEntities i b).card := rfl

/-- For every process species `b` and leg `i`, `l_i(b)` is the formal sum of distinct generators
over its finite set `ē_{i, b}` of relevant entities. -/
theorem leg_eq_sum_relevantEntities (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B) :
    P.leg i b = ∑ e ∈ P.relevantEntities i b, BoolFreeMonoid.of e :=
  BoolFreeMonoid.eq_sum_support (P.leg i b)

/-- When `l_i(b) = 0`, the relevant entity set `ē_{i, b}` is empty, and vice versa. -/
@[simp] theorem relevantEntities_eq_empty_iff (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B) :
    P.relevantEntities i b = ∅ ↔ P.leg i b = 0 :=
  Finsupp.support_eq_empty

/-- The relevant entity set `ē_{i, b}` is nonempty if and only if `l_i(b) ≠ 0`. -/
theorem relevantEntities_nonempty_iff (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B) :
    (P.relevantEntities i b).Nonempty ↔ P.leg i b ≠ 0 :=
  Finsupp.support_nonempty_iff

/-- The cardinality `m^i_b = |ē_{i, b}|` vanishes if and only if the `i`-th leg of `b` is
missing. -/
@[simp] theorem relevantEntitiesCard_eq_zero_iff (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B) :
    P.relevantEntitiesCard i b = 0 ↔ P.IsMissingLeg b i := by
  rw [relevantEntitiesCard, Finset.card_eq_zero, relevantEntities_eq_empty_iff, isMissingLeg_iff]

/-- The cardinality `m^i_b = |ē_{i, b}|` is positive if and only if `l_i(b) ≠ 0`. -/
theorem relevantEntitiesCard_pos_iff (P : ProcessNetwork.{u} n) (i : Fin n) (b : P.B) :
    0 < P.relevantEntitiesCard i b ↔ P.leg i b ≠ 0 := by
  rw [relevantEntitiesCard, Finset.card_pos, relevantEntities_nonempty_iff]

/-! ### 3. Morphisms of Process Networks and Evaluation Behavior (Definition 3.4 & Lemma 3.5) -/

/-- A morphism `F = (α, β)` of `n`-legged process networks from `P = (E, B, {l_i}_n)` to
`Q = (E', B', {l'_i}_n)` consists of an entity map `α : P.E → Q.E` and a process species map
`β : P.B → Q.B` such that `l'_i(β(b)) = 𝔹[α](l_i(b))` for all `i : Fin n` and `b : P.B`. -/
@[ext]
structure Hom (P Q : ProcessNetwork.{u} n) where
  /-- The map `α : P.E → Q.E` on entities. -/
  entityMap : P.E → Q.E
  /-- The map `β : P.B → Q.B` on process species. -/
  speciesMap : P.B → Q.B
  /-- The leg-commutativity condition `l'_i ∘ β = 𝔹[α] ∘ l_i` for every leg `i : Fin n`. -/
  comm : ∀ (i : Fin n) (b : P.B),
    Q.leg i (speciesMap b) = BoolFreeMonoid.map entityMap (P.leg i b)

namespace Hom

variable {P Q R : ProcessNetwork.{u} n}

/-- The identity morphism `id_ℬ = (id_E, id_B)` on a process network `P`. -/
def id (P : ProcessNetwork.{u} n) : Hom P P where
  entityMap := _root_.id
  speciesMap := _root_.id
  comm _ _ := by simp

/-- Composition `G ∘ F = (α' ∘ α, β' ∘ β)` of morphisms of process networks. -/
def comp (F : Hom P Q) (G : Hom Q R) : Hom P R where
  entityMap := G.entityMap ∘ F.entityMap
  speciesMap := G.speciesMap ∘ F.speciesMap
  comm i b := by dsimp; rw [G.comm, F.comm, ← BoolFreeMonoid.map_comp]

@[simp] theorem id_entityMap (P : ProcessNetwork.{u} n) : (id P).entityMap = _root_.id := rfl
@[simp] theorem id_speciesMap (P : ProcessNetwork.{u} n) : (id P).speciesMap = _root_.id := rfl
@[simp] theorem comp_entityMap (F : Hom P Q) (G : Hom Q R) :
    (F.comp G).entityMap = G.entityMap ∘ F.entityMap := rfl
@[simp] theorem comp_speciesMap (F : Hom P Q) (G : Hom Q R) :
    (F.comp G).speciesMap = G.speciesMap ∘ F.speciesMap := rfl

/-- Under a morphism `F = (α, β) : P → Q`, `β(b)_legs(l'_i) = 𝔹[α](b_legs(l_i))`. -/
theorem evalLegs_speciesMap (F : Hom P Q) (b : P.B) (i : Fin n) :
    Q.evalLegs (F.speciesMap b) i = BoolFreeMonoid.map F.entityMap (P.evalLegs b i) :=
  F.comm i b

/-- Part (a) of Lemma 3.5: if `b_legs(l_i) = 0`, then `β(b)_legs(l'_i) = 0`. -/
theorem evalLegs_eq_zero_of_hom (F : Hom P Q) {b : P.B} {i : Fin n}
    (h : P.evalLegs b i = 0) : Q.evalLegs (F.speciesMap b) i = 0 := by
  rw [F.evalLegs_speciesMap, h, map_zero]

/-- Part (b) of Lemma 3.5: if `b_legs(l_i) ≠ 0`, then `β(b)_legs(l'_i) ≠ 0`. -/
theorem evalLegs_ne_zero_of_hom (F : Hom P Q) {b : P.B} {i : Fin n}
    (h : P.evalLegs b i ≠ 0) : Q.evalLegs (F.speciesMap b) i ≠ 0 := by
  rw [F.evalLegs_speciesMap, BoolFreeMonoid.map_ne_zero_iff]
  exact h

/-- A morphism of process networks preserves and reflects missing legs:
`β(b)_legs(l'_i) = 0 ↔ b_legs(l_i) = 0`. -/
theorem evalLegs_eq_zero_iff_of_hom (F : Hom P Q) (b : P.B) (i : Fin n) :
    Q.evalLegs (F.speciesMap b) i = 0 ↔ P.evalLegs b i = 0 := by
  rw [F.evalLegs_speciesMap, BoolFreeMonoid.map_eq_zero_iff]

/-- Under a morphism `F = (α, β) : P → Q`, the relevant entity set `ē_{i, β(b)}` is the image of
`ē_{i, b}` under `α`. -/
theorem relevantEntities_hom (F : Hom P Q) [DecidableEq Q.E] (i : Fin n) (b : P.B) :
    Q.relevantEntities i (F.speciesMap b) = (P.relevantEntities i b).image F.entityMap := by
  simp [relevantEntities, F.comm i b]

/-- Part (c) of Lemma 3.5 (unconditional form): `|ē_{i, β(b)}| ≤ |ē_{i, b}|` for every process
species `b` and leg `i`. -/
theorem relevantEntitiesCard_le_of_hom (F : Hom P Q) (i : Fin n) (b : P.B) :
    Q.relevantEntitiesCard i (F.speciesMap b) ≤ P.relevantEntitiesCard i b := by
  classical
  rw [relevantEntitiesCard, relevantEntitiesCard, F.relevantEntities_hom]
  exact Finset.card_image_le

/-- Parts (b) and (c) of Lemma 3.5 combined: if `b_legs(l_i) ≠ 0`, then
`0 < |ē_{i, β(b)}| ≤ |ē_{i, b}|`. -/
theorem relevantEntitiesCard_pos_and_le_of_hom (F : Hom P Q) {i : Fin n} {b : P.B}
    (h : P.evalLegs b i ≠ 0) :
    0 < Q.relevantEntitiesCard i (F.speciesMap b) ∧
      Q.relevantEntitiesCard i (F.speciesMap b) ≤ P.relevantEntitiesCard i b :=
  ⟨(Q.relevantEntitiesCard_pos_iff i (F.speciesMap b)).mpr (F.evalLegs_ne_zero_of_hom h),
    F.relevantEntitiesCard_le_of_hom i b⟩

end Hom

/-- No morphism exists from `P` to `Q` if `P` has a process species `b` with `b_legs(l_i) = 0`
while every process species `b'` of `Q` has `b'_legs(l'_i) ≠ 0`. -/
theorem isEmpty_hom_of_missing_to_non_missing {P Q : ProcessNetwork.{u} n} (i : Fin n)
    (b : P.B) (hb : P.evalLegs b i = 0) (hQ : ∀ b' : Q.B, Q.evalLegs b' i ≠ 0) :
    IsEmpty (Hom P Q) :=
  ⟨fun F ↦ hQ (F.speciesMap b) (F.evalLegs_eq_zero_of_hom hb)⟩

/-- No morphism exists from `P` to `Q` if `P` has a process species `b` with `b_legs(l_i) ≠ 0`
while every process species `b'` of `Q` has `b'_legs(l'_i) = 0`. -/
theorem isEmpty_hom_of_non_missing_to_missing {P Q : ProcessNetwork.{u} n} (i : Fin n)
    (b : P.B) (hb : P.evalLegs b i ≠ 0) (hQ : ∀ b' : Q.B, Q.evalLegs b' i = 0) :
    IsEmpty (Hom P Q) :=
  ⟨fun F ↦ F.evalLegs_ne_zero_of_hom hb (hQ (F.speciesMap b))⟩

/-- No morphism exists from `P` to `Q` if `P` has a process species `b` whose `i`-th leg has
strictly fewer relevant entities than the `i`-th leg of every process species `b'` of `Q`. -/
theorem isEmpty_hom_of_card_lt {P Q : ProcessNetwork.{u} n} (i : Fin n)
    (b : P.B) (h : ∀ b' : Q.B, P.relevantEntitiesCard i b < Q.relevantEntitiesCard i b') :
    IsEmpty (Hom P Q) :=
  ⟨fun F ↦ Nat.not_le_of_gt (h (F.speciesMap b)) (F.relevantEntitiesCard_le_of_hom i b)⟩

end ProcessNetwork

/-! ### 4. Category of Process Networks, Comma Equivalence, and Finite Colimits -/

/-- Proposition 4.1: For any `n ∈ ℕ`, `n`-legged process networks and their morphisms form a
category `Process_n`. -/
@[reducible]
noncomputable instance instCategoryProcessNetwork (n : ℕ) : Category (ProcessNetwork.{u} n) where
  Hom := ProcessNetwork.Hom
  id := ProcessNetwork.Hom.id
  comp := ProcessNetwork.Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace ProcessNetwork

variable {n : ℕ} {P Q R : ProcessNetwork.{u} n}

@[simp] theorem id_entityMap' (P : ProcessNetwork.{u} n) :
    (𝟙 P : P ⟶ P).entityMap = _root_.id := rfl
@[simp] theorem id_speciesMap' (P : ProcessNetwork.{u} n) :
    (𝟙 P : P ⟶ P).speciesMap = _root_.id := rfl
@[simp] theorem comp_entityMap' (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).entityMap = g.entityMap ∘ f.entityMap := rfl
@[simp] theorem comp_speciesMap' (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).speciesMap = g.speciesMap ∘ f.speciesMap := rfl

@[ext] theorem hom_ext {f g : P ⟶ Q} (hE : f.entityMap = g.entityMap)
    (hB : f.speciesMap = g.speciesMap) : f = g :=
  Hom.ext hE hB

end ProcessNetwork

/-- Morphisms of finite-carrier `n`-legged process networks are morphisms of their underlying
process networks. -/
@[reducible]
noncomputable instance instCategoryFinProcessNetwork (n : ℕ) :
    Category (FinProcessNetwork.{u} n) where
  Hom P Q := P.toProcessNetwork ⟶ Q.toProcessNetwork
  id P := 𝟙 P.toProcessNetwork
  comp f g := ProcessNetwork.Hom.comp f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace FinProcessNetwork

/-- The fully faithful forgetful functor from `FinProcessNetwork n` to `ProcessNetwork n`. -/
@[simps]
noncomputable def forget (n : ℕ) : FinProcessNetwork.{u} n ⥤ ProcessNetwork.{u} n where
  obj P := P.toProcessNetwork
  map f := f

instance instFullForget (n : ℕ) : (forget.{u} n).Full where
  map_surjective f := ⟨f, rfl⟩

instance instFaithfulForget (n : ℕ) : (forget.{u} n).Faithful where
  map_injective h := h

end FinProcessNetwork

/-- The endofunctor `𝔹[-]^n : Set → Set` sending a type `E` to `Fin n → 𝔹[E]` and a function
`α : E → E'` to `f ↦ (i ↦ 𝔹[α](f i))`. -/
noncomputable abbrev boolFreeMonoidPowFunctor (n : ℕ) : Type u ⥤ Type u where
  obj E := Fin n → BoolFreeMonoid E
  map α := ↾fun f i ↦ BoolFreeMonoid.map α (f i)
  map_id E := by
    apply ConcreteCategory.hom_ext
    intro f
    funext i
    exact BoolFreeMonoid.map_id (f i)
  map_comp α α' := by
    apply ConcreteCategory.hom_ext
    intro f
    funext i
    exact BoolFreeMonoid.map_comp α α' (f i)

/-- The functor `F : Process_n ⥤ Id / 𝔹[-]^n` sending `(E, B, {l_i}_n)` to
`(B, b ↦ (l_1(b), ..., l_n(b)), E)` and `(α, β)` to `(β, α)`. -/
noncomputable def processNetworkToComma (n : ℕ) :
    ProcessNetwork.{u} n ⥤ Comma (𝟭 (Type u)) (boolFreeMonoidPowFunctor.{u} n) where
  obj P :=
    { left := P.B
      right := P.E
      hom := ↾fun b i ↦ P.leg i b }
  map F :=
    { left := ↾F.speciesMap
      right := ↾F.entityMap
      w := by
        apply ConcreteCategory.hom_ext
        intro b
        funext i
        exact F.comm i b }

/-- The inverse functor `Id / 𝔹[-]^n ⥤ Process_n` sending a comma object `(B, h, E)` to
`(E, B, i b ↦ h b i)` and a comma morphism `(β, α)` to `(α, β)`. -/
noncomputable def commaToProcessNetwork (n : ℕ) :
    Comma (𝟭 (Type u)) (boolFreeMonoidPowFunctor.{u} n) ⥤ ProcessNetwork.{u} n where
  obj X :=
    { E := X.right
      B := X.left
      leg := fun i b ↦ X.hom b i }
  map {X Y} f :=
    { entityMap := f.right
      speciesMap := f.left
      comm := fun i b ↦ by
        have hw := congr_arg (fun g : (𝟭 (Type u)).obj X.left ⟶
          (boolFreeMonoidPowFunctor.{u} n).obj Y.right ↦ g b i) f.w
        exact hw }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Lemma 4.2: The category `Process_n` is equivalent to the comma category `Id / 𝔹[-]^n`. -/
noncomputable def processNetworkEquivComma (n : ℕ) :
    ProcessNetwork.{u} n ≌ Comma (𝟭 (Type u)) (boolFreeMonoidPowFunctor.{u} n) :=
  CategoryTheory.Equivalence.mk
    (processNetworkToComma.{u} n)
    (commaToProcessNetwork.{u} n)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext <;> rfl))

section FinComma

open scoped BoolFreeMonoid

/-- The endofunctor `𝔹[-]^n : FinSet → FinSet` on `FintypeCat` sending a finite type `E` to
`Fin n → 𝔹[E]`. -/
noncomputable abbrev finBoolFreeMonoidPowFunctor (n : ℕ) : FintypeCat.{u} ⥤ FintypeCat.{u} where
  obj E := FintypeCat.of (Fin n → BoolFreeMonoid E)
  map α := FintypeCat.homMk (fun f i ↦ BoolFreeMonoid.map α (f i))
  map_id _ := by
    apply FintypeCat.hom_ext
    intro f
    funext i
    exact BoolFreeMonoid.map_id (f i)
  map_comp α α' := by
    apply FintypeCat.hom_ext
    intro f
    funext i
    exact BoolFreeMonoid.map_comp α α' (f i)

/-- The functor from finite-carrier process networks `FinProcessNetwork n` to the comma category
`Id / 𝔹[-]^n` on `FintypeCat`. -/
noncomputable def finProcessNetworkToComma (n : ℕ) :
    FinProcessNetwork.{u} n ⥤ Comma (𝟭 FintypeCat.{u}) (finBoolFreeMonoidPowFunctor.{u} n) where
  obj P :=
    { left := P.B
      right := P.E
      hom := FintypeCat.homMk (fun b i ↦ P.leg i b) }
  map F :=
    { left := FintypeCat.homMk F.speciesMap
      right := FintypeCat.homMk F.entityMap
      w := by
        apply FintypeCat.hom_ext
        intro b
        funext i
        exact F.comm i b }

/-- The inverse functor from the comma category `Id / 𝔹[-]^n` on `FintypeCat` to
`FinProcessNetwork n`. -/
noncomputable def commaToFinProcessNetwork (n : ℕ) :
    Comma (𝟭 FintypeCat.{u}) (finBoolFreeMonoidPowFunctor.{u} n) ⥤ FinProcessNetwork.{u} n where
  obj X :=
    { E := X.right
      B := X.left
      leg := fun i b ↦ X.hom b i }
  map {X Y} f :=
    { entityMap := f.right
      speciesMap := f.left
      comm := fun i b ↦ by
        have hw := congr_arg (fun g : (𝟭 FintypeCat.{u}).obj X.left ⟶
          (finBoolFreeMonoidPowFunctor.{u} n).obj Y.right ↦ g b i) f.w
        exact hw }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The category `FinProcessNetwork n` of finite process networks is equivalent to the comma
category `Id / 𝔹[-]^n` over `FintypeCat`. -/
noncomputable def finProcessNetworkEquivComma (n : ℕ) :
    FinProcessNetwork.{u} n ≌ Comma (𝟭 FintypeCat.{u}) (finBoolFreeMonoidPowFunctor.{u} n) :=
  CategoryTheory.Equivalence.mk
    (finProcessNetworkToComma.{u} n)
    (commaToFinProcessNetwork.{u} n)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext x <;> rfl))

end FinComma

/-- `Process_n` has colimits of shape `J` whenever `Type u` has colimits of shape `J`,
transferred from the comma category `Id / 𝔹[-]^n`. -/
noncomputable instance instHasColimitsOfShapeProcessNetwork (n : ℕ) {J : Type w}
    [Category.{w'} J] [HasColimitsOfShape J (Type u)] :
    HasColimitsOfShape J (ProcessNetwork.{u} n) :=
  Adjunction.hasColimitsOfShape_of_equivalence (processNetworkEquivComma.{u} n).functor

/-- Proposition 4.3: `Process_n` contains all finite colimits. -/
noncomputable instance instHasFiniteColimitsProcessNetwork (n : ℕ) :
    HasFiniteColimits (ProcessNetwork.{u} n) :=
  ⟨fun J _ _ ↦ by
    have : HasColimitsOfShape J (Type u) := HasFiniteColimits.out J
    infer_instance⟩

/-- `Process_n` contains all small colimits. -/
noncomputable instance instHasColimitsProcessNetwork (n : ℕ) :
    HasColimits (ProcessNetwork.{u} n) :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- `FinProcessNetwork n` has colimits of any finite diagram shape `J`, transferred from the comma
category `Id / 𝔹[-]^n` over `FintypeCat`. -/
noncomputable instance instHasColimitsOfShapeFinProcessNetwork (n : ℕ) {J : Type}
    [SmallCategory J] [FinCategory J] :
    HasColimitsOfShape J (FinProcessNetwork.{u} n) :=
  Adjunction.hasColimitsOfShape_of_equivalence (finProcessNetworkEquivComma.{u} n).functor

/-- Finite-carrier Proposition 4.3: `FinProcessNetwork n` contains all finite colimits. -/
noncomputable instance instHasFiniteColimitsFinProcessNetwork (n : ℕ) :
    HasFiniteColimits (FinProcessNetwork.{u} n) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-! ### 5. Explicit Binary Coproducts in `Process_n` (Lemma 4.4) -/

namespace ProcessNetwork

variable {n : ℕ}

/-- The explicit binary coproduct `P₁ + P₂` of two `n`-legged process networks `P₁` and `P₂`,
with entity carrier `P₁.E ⊕ P₂.E`, species carrier `P₁.B ⊕ P₂.B`, and legs induced via
`𝔹[Sum.inl]` and `𝔹[Sum.inr]`. -/
noncomputable abbrev coprod (P₁ P₂ : ProcessNetwork.{u} n) : ProcessNetwork.{u} n where
  E := P₁.E ⊕ P₂.E
  B := P₁.B ⊕ P₂.B
  leg i := Sum.elim
    (fun b₁ ↦ BoolFreeMonoid.map Sum.inl (P₁.leg i b₁))
    (fun b₂ ↦ BoolFreeMonoid.map Sum.inr (P₂.leg i b₂))

@[simp] theorem coprod_leg_inl (P₁ P₂ : ProcessNetwork.{u} n) (i : Fin n) (b₁ : P₁.B) :
    (coprod P₁ P₂).leg i (Sum.inl b₁) = BoolFreeMonoid.map Sum.inl (P₁.leg i b₁) := rfl
@[simp] theorem coprod_leg_inr (P₁ P₂ : ProcessNetwork.{u} n) (i : Fin n) (b₂ : P₂.B) :
    (coprod P₁ P₂).leg i (Sum.inr b₂) = BoolFreeMonoid.map Sum.inr (P₂.leg i b₂) := rfl

/-- The left coproduct injection `P₁ ⟶ P₁.coprod P₂`. -/
noncomputable abbrev coprodInl (P₁ P₂ : ProcessNetwork.{u} n) : P₁ ⟶ coprod P₁ P₂ where
  entityMap := Sum.inl
  speciesMap := Sum.inl
  comm _ _ := rfl

/-- The right coproduct injection `P₂ ⟶ P₁.coprod P₂`. -/
noncomputable abbrev coprodInr (P₁ P₂ : ProcessNetwork.{u} n) : P₂ ⟶ coprod P₁ P₂ where
  entityMap := Sum.inr
  speciesMap := Sum.inr
  comm _ _ := rfl

/-- Universal coproduct descender `coprod P₁ P₂ ⟶ Q` induced by morphisms `f₁ : P₁ ⟶ Q` and
`f₂ : P₂ ⟶ Q`. -/
noncomputable abbrev coprodDesc {P₁ P₂ Q : ProcessNetwork.{u} n}
    (f₁ : P₁ ⟶ Q) (f₂ : P₂ ⟶ Q) : coprod P₁ P₂ ⟶ Q where
  entityMap := Sum.elim f₁.entityMap f₂.entityMap
  speciesMap := Sum.elim f₁.speciesMap f₂.speciesMap
  comm i b := by
    cases b with
    | inl b₁ =>
      change Q.leg i (f₁.speciesMap b₁) =
        BoolFreeMonoid.map (Sum.elim f₁.entityMap f₂.entityMap)
          (BoolFreeMonoid.map Sum.inl (P₁.leg i b₁))
      rw [← BoolFreeMonoid.map_comp, Sum.elim_comp_inl, f₁.comm]
    | inr b₂ =>
      change Q.leg i (f₂.speciesMap b₂) =
        BoolFreeMonoid.map (Sum.elim f₁.entityMap f₂.entityMap)
          (BoolFreeMonoid.map Sum.inr (P₂.leg i b₂))
      rw [← BoolFreeMonoid.map_comp, Sum.elim_comp_inr, f₂.comm]

@[simp] theorem coprodInl_comp_coprodDesc {P₁ P₂ Q : ProcessNetwork.{u} n}
    (f₁ : P₁ ⟶ Q) (f₂ : P₂ ⟶ Q) : coprodInl P₁ P₂ ≫ coprodDesc f₁ f₂ = f₁ := by
  ext x <;> rfl

@[simp] theorem coprodInr_comp_coprodDesc {P₁ P₂ Q : ProcessNetwork.{u} n}
    (f₁ : P₁ ⟶ Q) (f₂ : P₂ ⟶ Q) : coprodInr P₁ P₂ ≫ coprodDesc f₁ f₂ = f₂ := by
  ext x <;> rfl

/-- The binary cofan `(coprod P₁ P₂, coprodInl, coprodInr)` is a colimit cofan in `Process_n`. -/
noncomputable def isColimitCoprodCofan (P₁ P₂ : ProcessNetwork.{u} n) :
    IsColimit (BinaryCofan.mk (coprodInl P₁ P₂) (coprodInr P₁ P₂)) :=
  BinaryCofan.IsColimit.mk _
    (fun f₁ f₂ ↦ coprodDesc f₁ f₂)
    (fun f₁ f₂ ↦ coprodInl_comp_coprodDesc f₁ f₂)
    (fun f₁ f₂ ↦ coprodInr_comp_coprodDesc f₁ f₂)
    (fun f₁ f₂ m hm₁ hm₂ ↦ by
      ext (x | x)
      · exact congr_fun (congr_arg Hom.entityMap hm₁) x
      · exact congr_fun (congr_arg Hom.entityMap hm₂) x
      · exact congr_fun (congr_arg Hom.speciesMap hm₁) x
      · exact congr_fun (congr_arg Hom.speciesMap hm₂) x)

/-- Lemma 4.4: The canonical isomorphism `P₁ ⨿ P₂ ≅ P₁.coprod P₂` in `Process_n` identifying the
categorical coproduct with the explicit disjoint-union construction. -/
noncomputable def coprodIso (P₁ P₂ : ProcessNetwork.{u} n) : P₁ ⨿ P₂ ≅ coprod P₁ P₂ :=
  colimit.isoColimitCocone ⟨_, isColimitCoprodCofan P₁ P₂⟩

/-! ### 6. Full Embedding `Process_m ↪ Process_n` for `m < n` (Proposition 4.5) -/

/-- The object map of the embedding `Process_m ⥤ Process_n` for `m ≤ n`, extending an `m`-legged
process network `(E, B, {l_i}_m)` to an `n`-legged process network by setting `l_k = 0` for
`k ≥ m`. -/
abbrev extendLegs (m n : ℕ) (P : ProcessNetwork.{u} m) : ProcessNetwork.{u} n where
  E := P.E
  B := P.B
  leg i b := if hi : i.val < m then P.leg ⟨i.val, hi⟩ b else 0

theorem extendLegs_leg_lt (m n : ℕ) (P : ProcessNetwork.{u} m)
    (i : Fin n) (hi : i.val < m) (b : P.B) :
    (extendLegs m n P).leg i b = P.leg ⟨i.val, hi⟩ b := by
  dsimp [extendLegs]
  exact dite_eq_left hi

theorem extendLegs_leg_ge (m n : ℕ) (P : ProcessNetwork.{u} m)
    (i : Fin n) (hi : m ≤ i.val) (b : P.B) :
    (extendLegs m n P).leg i b = 0 := by
  dsimp [extendLegs]
  exact dite_eq_right (Nat.not_lt_of_ge hi)

/-- The functor `Process_m ⥤ Process_n` for `m ≤ n` extending every `m`-legged process network by
setting legs `m, ..., n - 1` to `0`, and acting as the identity on morphism data `(α, β)`. -/
noncomputable def embeddingFunctor (m n : ℕ) (_h : m ≤ n) :
    ProcessNetwork.{u} m ⥤ ProcessNetwork.{u} n where
  obj P := extendLegs m n P
  map F :=
    { entityMap := F.entityMap
      speciesMap := F.speciesMap
      comm := fun i b ↦ by
        dsimp [extendLegs]
        split_ifs with hi
        · exact F.comm ⟨i.val, hi⟩ b
        · simp }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The embedding functor `Process_m ⥤ Process_n` is full. -/
instance instFullEmbeddingFunctor (m n : ℕ) (h : m ≤ n) :
    (embeddingFunctor.{u} m n h).Full where
  map_surjective {P Q} F :=
    ⟨{ entityMap := F.entityMap
       speciesMap := F.speciesMap
       comm := fun i b ↦ by
         have hcomm := F.comm ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ b
         dsimp only [embeddingFunctor, extendLegs] at hcomm
         rw [dite_eq_left i.isLt, dite_eq_left i.isLt] at hcomm
         exact hcomm },
     by ext <;> rfl⟩

/-- The embedding functor `Process_m ⥤ Process_n` is faithful. -/
instance instFaithfulEmbeddingFunctor (m n : ℕ) (h : m ≤ n) :
    (embeddingFunctor.{u} m n h).Faithful where
  map_injective {P Q} f g hfg := by
    ext x
    · exact congr_fun (congr_arg Hom.entityMap hfg) x
    · exact congr_fun (congr_arg Hom.speciesMap hfg) x

/-- The embedding functor `Process_m ⥤ Process_n` is injective on objects for `m ≤ n`. -/
theorem embeddingFunctor_obj_injective (m n : ℕ) (h : m ≤ n) :
    Function.Injective (embeddingFunctor.{u} m n h).obj := by
  rintro ⟨E₁, B₁, l₁⟩ ⟨E₂, B₂, l₂⟩ heq
  have hE : E₁ = E₂ := congrArg ProcessNetwork.E heq
  have hB : B₁ = B₂ := congrArg ProcessNetwork.B heq
  subst hE hB
  congr 1
  funext i b
  have hleg : (fun (j : Fin n) (x : B₁) ↦
      if hj : j.val < m then l₁ ⟨j.val, hj⟩ x else 0) =
      (fun (j : Fin n) (x : B₁) ↦
        if hj : j.val < m then l₂ ⟨j.val, hj⟩ x else 0) :=
    eq_of_heq (ProcessNetwork.mk.inj heq).2.2
  have hi := congrFun (congrFun hleg ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) b
  simpa [dite_eq_left i.isLt] using hi

/-- Proposition 4.5: For any `m < n`, there exists a full embedding (full, faithful, and
injective on objects) from `Process_m` to `Process_n` given by
`embeddingFunctor m n (Nat.le_of_lt h)`. -/
theorem exists_full_faithful_embedding_of_lt {m n : ℕ} (h : m < n) :
    ∃ F : ProcessNetwork.{u} m ⥤ ProcessNetwork.{u} n,
      F.Full ∧ F.Faithful ∧ Function.Injective F.obj :=
  ⟨embeddingFunctor m n (Nat.le_of_lt h), inferInstance, inferInstance,
    embeddingFunctor_obj_injective m n (Nat.le_of_lt h)⟩

end ProcessNetwork

end Papers.arxiv_2410_18024

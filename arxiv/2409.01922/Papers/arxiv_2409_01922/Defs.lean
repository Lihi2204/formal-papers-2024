module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân,
   "A complete classification of perfect unitary Cayley graphs", arXiv:2409.01922,
   https://arxiv.org/abs/2409.01922. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import PaperLib.Combinatorics.SimpleGraph.TensorPower
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Jacobson.Ideal

import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Fintype.Card

/-!
# Unitary Cayley Graphs of Rings and Semisimple Decomposition Data

Core definitions and graph-isomorphism functoriality for Mináč–Nguyen–Tân (`arXiv:2409.01922`),
*A complete classification of perfect unitary Cayley graphs*:

1. **Unitary Cayley graph of a ring**: for any unital associative ring `R`,
   `Papers.arxiv_2409_01922.unitaryCayleyGraph R : SimpleGraph R` has adjacency
   `a ≠ b ∧ IsUnit (a - b)` (`\label{sec:introduction}`). On nontrivial rings `a ≠ b` follows
   from `IsUnit (a - b)`, on `ZMod n` it agrees with `SimpleGraph.unitaryCayleyGraph n`, on
   fields it is the complete graph `⊤`, on subsingleton rings it is `⊥`, and on finite products
   of nontrivial rings it decomposes as a tensor/product of unitary Cayley graphs.
2. **Semisimple Wedderburn–Artin decomposition data**: `SemisimpleWedderburnData R` packages the
   Artin–Wedderburn factorization of the semisimplification `R ⧸ Ring.jacobson R` into sorted
   finite field factors and matrix rings over finite fields, together with the three-branch
   perfection criterion `SemisimpleWedderburnData.IsPerfectClassification` (`\label{thm:main}`).

## Main declarations

* `Papers.arxiv_2409_01922.unitaryCayleyGraph`, `unitaryCayleyGraph_def`,
  `unitaryCayleyGraph_adj`, `unitaryCayleyGraph_adj_of_nontrivial`,
  `unitaryCayleyGraph_eq_addCayley`, `unitaryCayleyGraph_zmod_eq`,
  `unitaryCayleyGraph_field_eq_top`, `unitaryCayleyGraph_of_subsingleton`.
* `Papers.arxiv_2409_01922.unitaryCayleyGraphRingEquivIso`,
  `unitaryCayleyGraphRingHomEmbedding`, `unitaryCayleyGraphProdIso`,
  `unitaryCayleyGraphPiIso`.
* `Papers.arxiv_2409_01922.SemisimpleWedderburnData`,
  `SemisimpleWedderburnData.IsPerfectClassification`,
  `SemisimpleWedderburnData.isPerfectClassification_def`,
  `SemisimpleWedderburnData.isPerfectClassification_iff`.

## Source correspondence

`perfect_unitary_cayley.tex` (`arXiv:2409.01922`):
* Section 1 (`\label{question:main}`): `unitaryCayleyGraph` and basic graph properties.
* Section 2–4 (`\label{sec:reduction}`, `\label{thm:main}`): `unitaryCayleyGraphProdIso`,
  `unitaryCayleyGraphPiIso`, `SemisimpleWedderburnData`,
  `SemisimpleWedderburnData.IsPerfectClassification`.
-/

@[expose] public section

namespace Papers.arxiv_2409_01922

section UnitaryCayleyGraph

/-- The **unitary Cayley graph** `G_R = \mathrm{Cay}(R, R^\times)` of a unital associative ring
`R`: two elements `a, b : R` are adjacent if and only if `a ≠ b` and `a - b` is a unit in `R`. -/
def unitaryCayleyGraph (R : Type*) [Ring R] : SimpleGraph R where
  Adj a b := a ≠ b ∧ IsUnit (a - b)
  symm := ⟨fun _ _ ⟨hne, hu⟩ ↦ ⟨hne.symm, by simpa only [neg_sub] using hu.neg⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `unitaryCayleyGraph R`. -/
theorem unitaryCayleyGraph_def (R : Type*) [Ring R] (a b : R) :
    (unitaryCayleyGraph R).Adj a b = (a ≠ b ∧ IsUnit (a - b)) := rfl

/-- Logical characterization of adjacency in `unitaryCayleyGraph R`. -/
@[simp, grind =] theorem unitaryCayleyGraph_adj {R : Type*} [Ring R] {a b : R} :
    (unitaryCayleyGraph R).Adj a b ↔ a ≠ b ∧ IsUnit (a - b) := Iff.rfl

/-- On a nontrivial ring `R`, `0` is not a unit, so `(unitaryCayleyGraph R).Adj a b` simplifies
to `IsUnit (a - b)`. -/
theorem unitaryCayleyGraph_adj_of_nontrivial {R : Type*} [Ring R] [Nontrivial R] {a b : R} :
    (unitaryCayleyGraph R).Adj a b ↔ IsUnit (a - b) :=
  ⟨fun h ↦ h.2, fun hu ↦ ⟨fun hab ↦ not_isUnit_zero (sub_eq_zero.mpr hab ▸ hu), hu⟩⟩

/-- `unitaryCayleyGraph R` coincides with the additive Cayley graph `SimpleGraph.addCayley` on
the group of units `{u : R | IsUnit u}`. -/
theorem unitaryCayleyGraph_eq_addCayley (R : Type*) [Ring R] :
    unitaryCayleyGraph R = SimpleGraph.addCayley {u : R | IsUnit u} := by
  ext a b
  simp only [unitaryCayleyGraph_adj, SimpleGraph.addCayley_adj, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦
    ⟨fun hu ↦ Or.inr (by simpa only [neg_add_eq_sub] using hu), ?_⟩
  rintro (hu | hu)
  · rw [neg_add_eq_sub] at hu
    simpa only [neg_sub] using hu.neg
  · simpa only [neg_add_eq_sub] using hu

/-- On `ZMod n`, `unitaryCayleyGraph (ZMod n)` agrees with `SimpleGraph.unitaryCayleyGraph n`. -/
theorem unitaryCayleyGraph_zmod_eq (n : ℕ) :
    unitaryCayleyGraph (ZMod n) = SimpleGraph.unitaryCayleyGraph n := rfl

/-- For any field `F`, `unitaryCayleyGraph F` is the complete graph `⊤`. -/
@[simp] theorem unitaryCayleyGraph_field_eq_top (F : Type*) [Field F] :
    unitaryCayleyGraph F = ⊤ := by
  ext a b
  simp only [unitaryCayleyGraph_adj, SimpleGraph.top_adj, isUnit_iff_ne_zero, sub_ne_zero,
    and_self]

/-- On a subsingleton (zero) ring `R`, `unitaryCayleyGraph R` is the edgeless graph `⊥`. -/
@[simp] theorem unitaryCayleyGraph_of_subsingleton (R : Type*) [Ring R] [Subsingleton R] :
    unitaryCayleyGraph R = ⊥ := by
  ext a b
  simp [Subsingleton.elim a b]

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism between `unitaryCayleyGraph R`
and `unitaryCayleyGraph S`. -/
def unitaryCayleyGraphRingEquivIso {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    unitaryCayleyGraph R ≃g unitaryCayleyGraph S where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, unitaryCayleyGraph_adj,
      e.injective.ne_iff, ← map_sub]
    exact and_congr_right fun _ ↦
      ⟨fun hu ↦ by simpa using hu.map e.symm.toMonoidHom, fun hu ↦ hu.map e.toMonoidHom⟩

/-- Forward evaluation of `unitaryCayleyGraphRingEquivIso` agrees with `e`. -/
@[simp] theorem unitaryCayleyGraphRingEquivIso_apply {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (a : R) :
    unitaryCayleyGraphRingEquivIso e a = e a := rfl

/-- Inverse evaluation of `unitaryCayleyGraphRingEquivIso` agrees with `e.symm`. -/
@[simp] theorem unitaryCayleyGraphRingEquivIso_symm_apply {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (b : S) :
    (unitaryCayleyGraphRingEquivIso e).symm b = e.symm b := rfl

/-- An injective ring homomorphism `f : R →+* S` induces an induced subgraph embedding
`unitaryCayleyGraph R ↪g unitaryCayleyGraph S` whenever `f` reflects units (in particular
for any ring homomorphism between finite rings or into a matrix ring). -/
def unitaryCayleyGraphRingHomEmbedding {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hinj : Function.Injective f) (hrefl : ∀ r : R, IsUnit (f r) → IsUnit r) :
    unitaryCayleyGraph R ↪g unitaryCayleyGraph S where
  toEmbedding := ⟨f, hinj⟩
  map_rel_iff' {a b} := by
    simp only [Function.Embedding.coeFn_mk, unitaryCayleyGraph_adj, hinj.ne_iff, ← map_sub]
    exact and_congr_right fun _ ↦ ⟨hrefl (a - b), fun hu ↦ hu.map f.toMonoidHom⟩

/-- Evaluation of `unitaryCayleyGraphRingHomEmbedding` agrees with `f`. -/
@[simp] theorem unitaryCayleyGraphRingHomEmbedding_apply {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hinj : Function.Injective f) (hrefl : ∀ r : R, IsUnit (f r) → IsUnit r)
    (a : R) :
    unitaryCayleyGraphRingHomEmbedding f hinj hrefl a = f a := rfl

/-- For nontrivial rings `R` and `S`, `unitaryCayleyGraph (R × S)` is isomorphic to the tensor
product `(unitaryCayleyGraph R).tensorProd (unitaryCayleyGraph S)`. -/
def unitaryCayleyGraphProdIso (R S : Type*) [Ring R] [Ring S] [Nontrivial R] [Nontrivial S] :
    unitaryCayleyGraph (R × S) ≃g
      (unitaryCayleyGraph R).tensorProd (unitaryCayleyGraph S) where
  toEquiv := Equiv.refl (R × S)
  map_rel_iff' {x y} := by
    rw [SimpleGraph.tensorProd_adj, unitaryCayleyGraph_adj_of_nontrivial,
      unitaryCayleyGraph_adj_of_nontrivial, unitaryCayleyGraph_adj_of_nontrivial,
      Prod.isUnit_iff]
    rfl

/-- Evaluation of `unitaryCayleyGraphProdIso` is the identity. -/
@[simp] theorem unitaryCayleyGraphProdIso_apply (R S : Type*) [Ring R] [Ring S]
    [Nontrivial R] [Nontrivial S] (x : R × S) :
    unitaryCayleyGraphProdIso R S x = x := rfl

/-- Inverse evaluation of `unitaryCayleyGraphProdIso` is the identity. -/
@[simp] theorem unitaryCayleyGraphProdIso_symm_apply (R S : Type*) [Ring R] [Ring S]
    [Nontrivial R] [Nontrivial S] (x : R × S) :
    (unitaryCayleyGraphProdIso R S).symm x = x := rfl

private lemma isUnit_pi_iff {ι : Type*} {S : ι → Type*} [∀ i, Ring (S i)] (f : ∀ i, S i) :
    IsUnit f ↔ ∀ i, IsUnit (f i) := by
  refine ⟨fun hu i ↦ hu.map (Pi.evalRingHom S i).toMonoidHom, fun hi ↦ ?_⟩
  choose u hu using hi
  exact ⟨⟨f, fun i ↦ ↑(u i)⁻¹, funext fun i ↦ by simp [← hu i],
    funext fun i ↦ by simp [← hu i]⟩, rfl⟩

/-- For any family `S : ι → Type*` of nontrivial rings (including empty `ι`),
`unitaryCayleyGraph (∀ i, S i)` is isomorphic to the indexed tensor product
`SimpleGraph.piTensorProd (fun i ↦ unitaryCayleyGraph (S i))`. -/
def unitaryCayleyGraphPiIso {ι : Type*} (S : ι → Type*)
    [∀ i, Ring (S i)] [∀ i, Nontrivial (S i)] :
    unitaryCayleyGraph (∀ i, S i) ≃g
      SimpleGraph.piTensorProd (fun i ↦ unitaryCayleyGraph (S i)) where
  toEquiv := Equiv.refl (∀ i, S i)
  map_rel_iff' {x y} := by
    rw [SimpleGraph.piTensorProd_adj, unitaryCayleyGraph_adj, isUnit_pi_iff]
    refine ⟨fun ⟨⟨i⟩, h⟩ ↦ ?_, fun ⟨hne, hu⟩ ↦ ?_⟩
    · refine ⟨fun hxy ↦ ?_, fun j ↦ unitaryCayleyGraph_adj_of_nontrivial.1 (h j)⟩
      have h0 := unitaryCayleyGraph_adj_of_nontrivial.1 (h i)
      rw [hxy, sub_self] at h0
      exact not_isUnit_zero h0
    · obtain ⟨i, _⟩ := Function.ne_iff.mp hne
      exact ⟨⟨i⟩, fun j ↦ unitaryCayleyGraph_adj_of_nontrivial.2 (hu j)⟩

/-- Evaluation of `unitaryCayleyGraphPiIso` is the identity. -/
@[simp] theorem unitaryCayleyGraphPiIso_apply {ι : Type*} (S : ι → Type*)
    [∀ i, Ring (S i)] [∀ i, Nontrivial (S i)] (x : ∀ i, S i) :
    unitaryCayleyGraphPiIso S x = x := rfl

/-- Inverse evaluation of `unitaryCayleyGraphPiIso` is the identity. -/
@[simp] theorem unitaryCayleyGraphPiIso_symm_apply {ι : Type*} (S : ι → Type*)
    [∀ i, Ring (S i)] [∀ i, Nontrivial (S i)] (x : ∀ i, S i) :
    (unitaryCayleyGraphPiIso S).symm x = x := rfl

end UnitaryCayleyGraph

section SemisimpleDecomposition

universe u

/-- Wedderburn–Artin decomposition of the semisimplification `R ⧸ Ring.jacobson R` of a finite
ring `R` into sorted finite field factors `R_0, ..., R_{s-1}` and matrix rings
`M_{d_0}(F_0), ..., M_{d_{r-1}}(F_{r-1})` with `d_j ≥ 2` over finite fields `F_j`. -/
structure SemisimpleWedderburnData (R : Type u) [Ring R] where
  /-- Number `s` of commutative field factors in the Wedderburn–Artin decomposition. -/
  s : ℕ
  /-- The `i`-th finite field factor `R_i` (`0 ≤ i < s`). -/
  fieldFactor : Fin s → Type u
  /-- Field structure on each `fieldFactor i`. -/
  [instFieldFactor : ∀ i, Field (fieldFactor i)]
  /-- Finiteness of each `fieldFactor i`. -/
  [instFintypeFieldFactor : ∀ i, Fintype (fieldFactor i)]
  /-- Non-decreasing cardinality ordering `|R_0| ≤ |R_1| ≤ ... ≤ |R_{s-1}|`. -/
  card_fieldFactor_mono : Monotone (fun i ↦ Fintype.card (fieldFactor i))
  /-- Number `r` of noncommutative matrix-ring factors `M_{d_j}(F_j)` (`d_j ≥ 2`). -/
  r : ℕ
  /-- Matrix size `d_j ≥ 2` of the `j`-th matrix factor. -/
  matSize : Fin r → ℕ
  /-- Each matrix factor has size `d_j ≥ 2`. -/
  two_le_matSize : ∀ j, 2 ≤ matSize j
  /-- Base finite field `F_j` of the `j`-th matrix factor. -/
  matField : Fin r → Type u
  /-- Field structure on each `matField j`. -/
  [instMatField : ∀ j, Field (matField j)]
  /-- Finiteness of each `matField j`. -/
  [instFintypeMatField : ∀ j, Fintype (matField j)]
  /-- Ring isomorphism identifying `R ⧸ Ring.jacobson R` with the product decomposition. -/
  equiv : (R ⧸ Ring.jacobson R) ≃+*
    (∀ i, fieldFactor i) × (∀ j, Matrix (Fin (matSize j)) (Fin (matSize j)) (matField j))

/-- Field instance on each `fieldFactor i` of a `SemisimpleWedderburnData`. -/
instance SemisimpleWedderburnData.fieldFactorField {R : Type u} [Ring R]
    (D : SemisimpleWedderburnData R) (i : Fin D.s) :
    Field (D.fieldFactor i) :=
  D.instFieldFactor i

/-- Fintype instance on each `fieldFactor i` of a `SemisimpleWedderburnData`. -/
instance SemisimpleWedderburnData.fieldFactorFintype {R : Type u} [Ring R]
    (D : SemisimpleWedderburnData R) (i : Fin D.s) :
    Fintype (D.fieldFactor i) :=
  D.instFintypeFieldFactor i

/-- Field instance on each `matField j` of a `SemisimpleWedderburnData`. -/
instance SemisimpleWedderburnData.matFieldField {R : Type u} [Ring R]
    (D : SemisimpleWedderburnData R) (j : Fin D.r) :
    Field (D.matField j) :=
  D.instMatField j

/-- Fintype instance on each `matField j` of a `SemisimpleWedderburnData`. -/
instance SemisimpleWedderburnData.matFieldFintype {R : Type u} [Ring R]
    (D : SemisimpleWedderburnData R) (j : Fin D.r) :
    Fintype (D.matField j) :=
  D.instFintypeMatField j

/-- The three-branch classification predicate of Theorem 4.5 (`\label{thm:main}`) for a
Wedderburn–Artin decomposition `D` of `R ⧸ Ring.jacobson R`:
1. `|R_1| = 2` (in 0-indexed notation, `0 < D.s` and `Fintype.card (D.fieldFactor ⟨0, h⟩) = 2`),
2. `s ≤ 2` and `r = 0`, or
3. `R ⧸ Ring.jacobson R ≃+* M_2(𝔽_2)` (`s = 0`, `r = 1`, `d_0 = 2`, and `|F_0| = 2`). -/
def SemisimpleWedderburnData.IsPerfectClassification {R : Type u} [Ring R]
    (D : SemisimpleWedderburnData R) : Prop :=
  (∃ h : 0 < D.s, Fintype.card (D.fieldFactor ⟨0, h⟩) = 2) ∨
    (D.s ≤ 2 ∧ D.r = 0) ∨
    (D.s = 0 ∧ D.r = 1 ∧ ∀ j : Fin D.r, D.matSize j = 2 ∧ Fintype.card (D.matField j) = 2)

/-- Definitional expansion of `SemisimpleWedderburnData.IsPerfectClassification`. -/
theorem SemisimpleWedderburnData.isPerfectClassification_def {R : Type u} [Ring R]
    (D : SemisimpleWedderburnData R) :
    D.IsPerfectClassification =
      ((∃ h : 0 < D.s, Fintype.card (D.fieldFactor ⟨0, h⟩) = 2) ∨
        (D.s ≤ 2 ∧ D.r = 0) ∨
        (D.s = 0 ∧ D.r = 1 ∧
          ∀ j : Fin D.r, D.matSize j = 2 ∧ Fintype.card (D.matField j) = 2)) := rfl

/-- Logical characterization of `SemisimpleWedderburnData.IsPerfectClassification`. -/
@[simp, grind =] theorem SemisimpleWedderburnData.isPerfectClassification_iff
    {R : Type u} [Ring R] (D : SemisimpleWedderburnData R) :
    D.IsPerfectClassification ↔
      (∃ h : 0 < D.s, Fintype.card (D.fieldFactor ⟨0, h⟩) = 2) ∨
        (D.s ≤ 2 ∧ D.r = 0) ∨
        (D.s = 0 ∧ D.r = 1 ∧
          ∀ j : Fin D.r, D.matSize j = 2 ∧ Fintype.card (D.matField j) = 2) := Iff.rfl

end SemisimpleDecomposition

end Papers.arxiv_2409_01922

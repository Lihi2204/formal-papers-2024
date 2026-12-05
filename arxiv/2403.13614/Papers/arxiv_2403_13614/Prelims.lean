module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Won Cho, Victoria Gould, Nik Ruškuc,
   Dandan Yang, "Graph products of residually finite monoids are residually finite",
   arXiv:2403.13614, https://arxiv.org/abs/2403.13614, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.07.057. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GraphProduct
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Preliminaries on Monoid Presentations, Graph Products, and Reduced Words

This module records the Section 2.1–2.3 preliminaries of Cho, Gould, Ruškuc, and Yang
(`arXiv:2403.13614`) on canonical `Mathlib` and `PaperLib` carriers: monoid presentations,
graph products of monoids, free and restricted direct product specializations, trace monoids and
right-angled Artin groups, functoriality on vertex monoid morphisms, induced-subgraph retractions,
shuffle equivalence, and reduced forms, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_13614.TraceMonoid`, `Papers.arxiv_2403_13614.RightAngledArtinGroup`.
- `Papers.arxiv_2403_13614.graphProduct_presentationEquiv`,
  `Papers.arxiv_2403_13614.graphProduct_botEquivCoprodI`,
  `Papers.arxiv_2403_13614.graphProduct_topEquivRestrictedProd`,
  `Papers.arxiv_2403_13614.graphProduct_topEquivPi`.
- `Papers.arxiv_2403_13614.existsUnique_graphProduct_map`,
  `Papers.arxiv_2403_13614.graphProduct_retract_induced`.
- `Papers.arxiv_2403_13614.IsReducedForm`,
  `Papers.arxiv_2403_13614.exists_isReducedForm`,
  `Papers.arxiv_2403_13614.isReducedForm_shuffleEquiv_iff`,
  `Papers.arxiv_2403_13614.IsReducedForm.length_eq`.

## Source correspondence

- `main.tex`, Section 2.1–2.3:
  - `\label{defn:graphprodmonoids}`: `SimpleGraph.MonoidGraphProduct`,
    `graphProduct_presentationEquiv`.
  - `\label{rem:freeprod}`: `graphProduct_botEquivCoprodI`,
    `graphProduct_topEquivRestrictedProd`, `graphProduct_topEquivPi`, `TraceMonoid`,
    `RightAngledArtinGroup`.
  - `\label{la:morph}`: `existsUnique_graphProduct_map`.
  - `\label{lem:thedeletiontrick}`: `graphProduct_retract_induced`.
  - `\label{defn:shuffle}`, `\label{thm:conf}`:
    `IsReducedForm`, `exists_isReducedForm`, `isReducedForm_shuffleEquiv_iff`,
    `IsReducedForm.length_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13614

open SimpleGraph SimpleGraph.MonoidGraphProduct

section GraphProductPrelims

variable {V : Type*} (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)]

/-- Presentation equivalence between the presented monoid
`PresentedMonoid (presentationRels Γ M)` and `MonoidGraphProduct Γ M`. -/
def graphProduct_presentationEquiv :
    PresentedMonoid (presentationRels Γ M) ≃* MonoidGraphProduct Γ M :=
  presentationEquiv Γ M

/-- When `Γ` has no edges (`Γ = ⊥`), the graph product is canonically isomorphic to the indexed
free product `Monoid.CoprodI M`. -/
def graphProduct_botEquivCoprodI :
    (⊥ : SimpleGraph V).MonoidGraphProduct M ≃* Monoid.CoprodI M :=
  botEquivCoprodI M

/-- When `Γ` is complete (`Γ = ⊤`), the graph product is canonically isomorphic to the restricted
direct product `RestrictedProd M`. -/
noncomputable def graphProduct_topEquivRestrictedProd :
    (⊤ : SimpleGraph V).MonoidGraphProduct M ≃* RestrictedProd M :=
  topEquivRestrictedProd M

/-- When `Γ = ⊤` and `V` is finite, the graph product is canonically isomorphic to the full
direct product `∀ v, M v`. -/
noncomputable def graphProduct_topEquivPi [Finite V] :
    (⊤ : SimpleGraph V).MonoidGraphProduct M ≃* ∀ v, M v :=
  topEquivPi M

/-- A trace monoid (free partially commutative monoid) on `Γ` with vertex alphabets `A : V → Type*`
is the graph product of the free monoids `FreeMonoid (A v)`. -/
abbrev TraceMonoid {V : Type*} (Γ : SimpleGraph V) (A : V → Type*) : Type _ :=
  Γ.MonoidGraphProduct (fun v ↦ FreeMonoid (A v))

/-- A free partially commutative group (and, for finite `Γ` and finite `A v`, a right-angled Artin
group) is the graph product of the free groups `FreeGroup (A v)`. -/
abbrev RightAngledArtinGroup {V : Type*} (Γ : SimpleGraph V) (A : V → Type*) : Type _ :=
  Γ.MonoidGraphProduct (fun v ↦ FreeGroup (A v))

variable {Γ M}

/-- Any family of vertex monoid homomorphisms `φ v : M v →* N v` extends uniquely to a monoid
homomorphism `Φ : MonoidGraphProduct Γ M →* MonoidGraphProduct Γ N` satisfying
`Φ (of Γ M v x) = of Γ N v (φ v x)`. -/
theorem existsUnique_graphProduct_map {N : V → Type*} [∀ v, Monoid (N v)]
    (φ : ∀ v, M v →* N v) :
    ∃! Φ : MonoidGraphProduct Γ M →* MonoidGraphProduct Γ N,
      ∀ (v : V) (x : M v), Φ (of Γ M v x) = of Γ N v (φ v x) := by
  refine ⟨MonoidGraphProduct.map φ, fun v x ↦ map_of φ v x, fun Ψ hΨ ↦ ?_⟩
  exact hom_ext' fun v x ↦ (hΨ v x).trans (map_of φ v x).symm

/-- For any vertex subset `U : Set V`, the graph product over the induced subgraph
`SimpleGraph.induce U Γ` is a retract of `MonoidGraphProduct Γ M`. -/
theorem graphProduct_retract_induced (U : Set V) :
    ∃ (ι : MonoidGraphProduct (SimpleGraph.induce U Γ) (fun u : U ↦ M u) →*
          MonoidGraphProduct Γ M)
      (ρ : MonoidGraphProduct Γ M →*
          MonoidGraphProduct (SimpleGraph.induce U Γ) (fun u : U ↦ M u)),
      Function.Injective ι ∧ ρ.comp ι = MonoidHom.id _ :=
  ⟨induceHom Γ M U, retractHom Γ M U, induceHom_injective Γ M U, retractHom_comp_induceHom Γ M U⟩

end GraphProductPrelims

section ReducedForms

variable {V : Type*} (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]

/-- A syllable word `W` is a reduced form of `U` if `IsReducedWord Γ W` and
`evalWord Γ W = evalWord Γ U`. -/
def IsReducedForm (W U : List (Syllable M)) : Prop :=
  IsReducedWord Γ W ∧ evalWord Γ W = evalWord Γ U

/-- Definitional characterization of `IsReducedForm Γ W U`. -/
theorem isReducedForm_def (W U : List (Syllable M)) :
    IsReducedForm Γ W U ↔ IsReducedWord Γ W ∧ evalWord Γ W = evalWord Γ U :=
  Iff.rfl

variable {Γ}

/-- Every syllable word `U` admits a reduced form `W` with `W.length ≤ U.length`. -/
theorem exists_isReducedForm (U : List (Syllable M)) :
    ∃ W : List (Syllable M), IsReducedForm Γ W U ∧ W.length ≤ U.length := by
  obtain ⟨W, hred, hlen, heval⟩ := exists_isReducedWord_le_length_evalWord_eq (Γ := Γ) U
  exact ⟨W, ⟨hred, heval⟩, hlen⟩

/-- Two reduced words evaluate to the same element in `MonoidGraphProduct Γ M` if and only if they
are shuffle equivalent. -/
theorem isReducedForm_shuffleEquiv_iff {W₁ W₂ : List (Syllable M)}
    (h₁ : IsReducedWord Γ W₁) (h₂ : IsReducedWord Γ W₂) :
    evalWord Γ W₁ = evalWord Γ W₂ ↔ ShuffleEquiv Γ W₁ W₂ :=
  evalWord_eq_evalWord_iff h₁ h₂

/-- Any two reduced forms of the same syllable word `U` are shuffle equivalent and therefore have
the same syllable length. -/
theorem IsReducedForm.length_eq {W₁ W₂ U : List (Syllable M)}
    (h₁ : IsReducedForm Γ W₁ U) (h₂ : IsReducedForm Γ W₂ U) :
    W₁.length = W₂.length :=
  ((evalWord_eq_evalWord_iff h₁.1 h₂.1).mp (h₁.2.trans h₂.2.symm)).length_eq

end ReducedForms

end Papers.arxiv_2403_13614

end

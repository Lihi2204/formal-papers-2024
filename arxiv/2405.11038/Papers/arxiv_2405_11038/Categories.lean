module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Cappelletti and Andrea Montoli, "Homological lemmas in a non-pointed context",
arXiv:2405.11038 (published in Theory and Applications of Categories, Vol. 44, 2025, No. 18,
pp. 544-564), https://arxiv.org/abs/2405.11038. Original paper copyright (c) 2024-2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2405_11038.ElementaryToposColimits
public import Papers.arxiv_2405_11038.ElementaryToposDual
public import Papers.arxiv_2405_11038.HeytingAndMVAlgebras
public import Papers.arxiv_2405_11038.ToposDual
public import Papers.arxiv_2405_11038.VarietiesAndRings

/-!
# Concrete Non-Pointed Categories and Examples (`arXiv:2405.11038`, Section 3)

This module collects and re-exports all Section 3 concrete non-pointed category examples and
supporting infrastructure for Andrea Cappelletti and Andrea Montoli, *Homological lemmas in a
non-pointed context* (`arXiv:2405.11038`,
`non-pointed_hom_lemmas_revised.tex`, lines 211–219):

1. **Equivalence transport & algebraic/topological varieties with a constant**
   (`Papers.arxiv_2405_11038.VarietiesAndRings`):
   - Transport of `Regular`, `IsBournProtomodular`, `IsBarrExact`, and `IsIdeallyExact` along
     categorical equivalences `C ≌ D`.
   - Regularity, Bourn protomodularity, ideal exactness, and `IsRegularEpi (0 ⟶ 1)` for
     universal-algebraic varieties `Variety.ModelCat` and topological models
     `Variety.TopModelCat` admitting closed constant terms and syntactic Bourn terms (including
     topological unitary rings).
   - Unitary rings `RingCat`: regularity, Bourn protomodularity, Barr-exactness, ideal exactness,
     identification of `regularQuotientsOfInitial RingCat` with quotients of `ℤ`, and
     characterization of isomorphic zero parts via `ringChar A = ringChar B`.
   - Boolean algebras `BoolAlg`: regularity, Bourn protomodularity, Barr-exactness, ideal
     exactness, and proof that `regularQuotientsOfInitial BoolAlg` consists precisely of `0`
     (`ULift Bool`) and `1` (`PUnit`).
2. **Heyting algebras and MV-algebras** (`Papers.arxiv_2405_11038.HeytingAndMVAlgebras`):
   - `HeytAlg` and `Papers.arxiv_2405_11038.MVAlgCat`: equational axiomatizations, syntactic
     Bourn terms, regularity, Bourn protomodularity, Barr-exactness, ideal exactness,
     identification of `ULift Bool` as the initial object, and proof that
     `regularQuotientsOfInitial` consists precisely of `0` and `1`.
3. **Duals of elementary topoi** (`Papers.arxiv_2405_11038.ElementaryToposColimits`,
   `Papers.arxiv_2405_11038.ElementaryToposDual`, and `Papers.arxiv_2405_11038.ToposDual`):
   - Mikkelsen's theorem constructing finite colimits (`HasInitial`, `HasStrictInitialObjects`,
     `HasBinaryCoproducts`, `HasCoequalizers`, and `HasFiniteColimits`) in any Lawvere–Tierney
     elementary topos `E`.
   - Unconditional proofs under `[IsElementaryTopos E]` alone of `Regular E`, `Regular Eᵒᵖ`,
     `IsBournProtomodular Eᵒᵖ`, `IsZeroSubcategory (regularQuotientsOfInitial Eᵒᵖ)`,
     $\mathcal{Z} = \{Z \in \mathcal{E}^{\mathrm{op}} \mid \exists\, Z \rightarrowtail 1 \text{ in }
     \mathcal{E}\}$, regular epimorphy of $0 \to 1$, and equivalence between isomorphic zero parts
     and equal truth values in $\mathcal{E}$.
   - General adhesive-category theorems and concrete realizations on `(Type u)ᵒᵖ`,
     `(Dᵒᵖ ⥤ Type w)ᵒᵖ`, `(Sheaf J (Type w))ᵒᵖ`, and the three-truth-value Sierpiński presheaf
     separation witness `((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ`.

## Source correspondence

Corresponds to `non-pointed_hom_lemmas_revised.tex`:
- Section 3 ("Examples", lines 211–219).

## Formalization Notes

None.
-/

@[expose] public section

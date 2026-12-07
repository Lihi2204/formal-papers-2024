# Formalization of *Homological lemmas in a non-pointed context* (`arXiv:2405.11038`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Andrea Cappelletti and Andrea Montoli,
*Homological lemmas in a non-pointed context* (`arXiv:2405.11038`; *Theory and Applications of
Categories*, Vol. 44, 2025, No. 18, pp. 544–564; compiled source
`non-pointed_hom_lemmas_revised.tex`).

## Scope & Verification

- Every compiled definition, remark, example, counterexample, lemma, proposition, and theorem from
  Sections 2–5 of `non-pointed_hom_lemmas_revised.tex` is formalized in Lean 4 under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
  axioms.
- All paper-specific declarations live inside `namespace Papers.arxiv_2405_11038` and are
  exported through `Papers/arxiv_2405_11038.lean`.
- General textbook pullback-reflection lemmas for regular and Bourn-protomodular categories (used
  in Section 4 and Section 5, including Lemma `\label{lemma pb reg epi}`) are formalized in
  `PaperLib/CategoryTheory/RegularCategory/PullbackReflection.lean`.
- One literal statement discrepancy in Section 4 (third Proposition, lines 287–292, requiring the
  canonical induced morphism on $\mathcal{Z}$-kernels to be an isomorphism rather than merely an
  abstract isomorphism of objects) is documented with a compiling counterexample and adjusted formulation
  in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers/arxiv_2405_11038.lean` | Umbrella | Re-exports all paper modules. |
| `Papers/arxiv_2405_11038/Context.lean` | §2 & §3 | Zero subcategories (`IsZeroSubcategory`), equivalence of posetal monocoreflectivity inverting monomorphisms with elementary zero-part conditions, uniqueness up to isomorphism closure, strong epimorphy into $\mathcal{Z}$, the ideal $\mathcal{N}_{\mathcal{Z}}$ and strong-epi cancellation, regular quotients of $0$, and initial object construction from essentially small $\mathcal{Z}$ with products. |
| `Papers/arxiv_2405_11038/VarietiesAndRings.lean` | §3 | Equivalence transport of `Regular`, `IsBournProtomodular`, `IsBarrExact`, and `IsIdeallyExact`; protomodular varieties and topological models with a constant (including topological unitary rings); unitary rings `RingCat` (regularity, protomodularity, ideal exactness, quotients of $\mathbb{Z}$, and characteristic classification of zero parts); Boolean algebras `BoolAlg` ($\mathcal{Z} = \{0, 1\}$). |
| `Papers/arxiv_2405_11038/HeytingAndMVAlgebras.lean` | §3 | Equational varieties, syntactic Bourn terms, regularity, protomodularity, Barr-exactness, ideal exactness, initial object `ULift Bool`, and $\mathcal{Z} = \{0, 1\}$ for Heyting algebras (`HeytAlg`) and MV-algebras (`MVAlgCat`). |
| `Papers/arxiv_2405_11038/ElementaryToposColimits.lean` | §3 | Mikkelsen's construction of finite colimits (`HasInitial`, `HasStrictInitialObjects`, `HasBinaryCoproducts`, `HasCoequalizers`, `HasFiniteColimits`) in any Lawvere–Tierney elementary topos. |
| `Papers/arxiv_2405_11038/ToposDual.lean` | §3 | Duals `Eᵒᵖ` of adhesive categories with finite limits/colimits; truth-value subobject and classifying morphism API; concrete instantiations on `(Type u)ᵒᵖ`, presheaf duals `(Dᵒᵖ ⥤ Type w)ᵒᵖ` (with three-truth-value Sierpiński witness), and Grothendieck sheaf duals `(Sheaf J (Type w))ᵒᵖ`. |
| `Papers/arxiv_2405_11038/ElementaryToposDual.lean` | §3 | Unconditional proof under `[IsElementaryTopos E]` alone (via partial-map classifiers and internal logic) of `Regular E`, `Regular Eᵒᵖ`, `IsBournProtomodular Eᵒᵖ`, `IsZeroSubcategory (regularQuotientsOfInitial Eᵒᵖ)`, $\mathcal{Z} = \{Z \in \mathcal{E}^{\mathrm{op}} \mid \exists\, Z \rightarrowtail 1\}$, regular epimorphy of $0 \to 1$, and truth-value classification of zero parts. |
| `Papers/arxiv_2405_11038/Categories.lean` | §3 | Re-exports all Section 3 example modules. |
| `Papers/arxiv_2405_11038/ZKernels.lean` | §4 | $\mathcal{Z}$-kernels and $\mathcal{Z}$-cokernels, duality, monomorphy/epimorphy and unique comparison isomorphisms, pullback characterization and existence, cube isomorphism theorem, protomodular partial converse, and monomorphism detection for arrows inverted by $\mathsf{Z}$. |
| `Papers/arxiv_2405_11038/HomologicalLemmas.lean` | §5 | Short $\mathcal{Z}$-exact sequences (`IsShortZExact`), Short Five Lemma, pullback-monomorphy equivalence, regular-epimorphism and monomorphism Short Five Lemmas, auxiliary $2 \times 3$ regular-epimorphism lemma, lower/upper/middle Nine Lemmas, and a non-abelian witness in `GrpCat.{0}`. |
| `Papers/arxiv_2405_11038/Counterexamples.lean` | §3–§5 | Pointed and quasi-pointed specializations (including regular epimorphisms as $\mathcal{Z}$-cokernels); all `RingCat.{0}` counterexamples (no $\mathcal{Z}$-cokernel of $\mathrm{id}_{\mathbb{Z}\times\mathbb{Z}}$, $\pi_1 : \mathbb{Z}\times\mathbb{Z} \to \mathbb{Z}$ not a $\mathcal{Z}$-cokernel, pullback $\mathbb{Z} \to \mathbb{Z}/2$ with non-isomorphic $\mathcal{Z}$-kernels, formalization note counterexample to Section 4 third Proposition, $p_n : \mathbb{Z} \to \mathbb{Z}/n$, sharpness of $\mathsf{Z}(B) \cong \mathsf{Z}(B')$ via $\mathbb{Z} \to 1$, and $\mathbb{Z} \times \mathbb{Z} \notin \mathcal{Z}$); non-pointed Nine Lemma witness in `RingCat.{0}`. |
| `PaperLib/CategoryTheory/RegularCategory/PullbackReflection.lean` | §4–§5 | Paper-independent pullback-reflection lemmas for regular and Bourn-protomodular categories (including Lemma `\label{lemma pb reg epi}`). |

## Formalization Notes

Source version checked: `arXiv:2405.11038` (*Theory and Applications of Categories*, Vol. 44, 2025,
No. 18, pp. 544–564; compiled source file
`non-pointed_hom_lemmas_revised.tex`).

### Section 4, third Proposition (lines 287–292): Induced-morphism condition on $\mathcal{Z}$-kernels

- **Location**: Section 4 ("$\mathcal{Z}$-kernels and $\mathcal{Z}$-cokernels"), third Proposition,
  `non-pointed_hom_lemmas_revised.tex`, lines 287–292.
- **Statement as printed**: Given a commutative square
  $$f : A \twoheadrightarrow B, \quad h : A \to C, \quad l : B \to D, \quad g : C \to D$$
  in a regular protomodular category with a zero subcategory $\mathcal{Z}$, where $f$ is a regular
  epimorphism, $\mathsf{Z}(l)$ is an isomorphism, and "$\mathcal{Z}\text{-}\mathrm{ker}(g)$ is
  isomorphic to $\mathcal{Z}\text{-}\mathrm{ker}(f)$", the square is a pullback.
- **Issue**: Read literally as an abstract isomorphism $K(f) \cong K(g)$ between the
  $\mathcal{Z}$-kernel objects (rather than requiring the canonical induced morphism
  $\varphi : K(f) \to K(g)$ from the commutative square to be an isomorphism), the statement is
  false. The proof in the paper (lines 294–296) relies on the induced morphism $\varphi$ in the
  commutative cube `\eqref{cube kernels}` being an isomorphism so that the back face is a pullback.
- **Counterexample**: In $\mathbf{Ring}$ (`RingCat.{0}`, a regular Bourn-protomodular category with
  zero subcategory $\mathcal{Z} = \mathrm{regularQuotientsOfInitial}\,\mathbf{Ring}$), take
  $A = C = \mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}$, $B = D = \mathbb{Z} \times \mathbb{Z}$,
  $f = g : (x, y, z) \mapsto (x, y)$, $l = \mathrm{id}_B$, and
  $h : (x, y, z) \mapsto (x, y, x)$. Then $f$ is surjective (hence a regular epimorphism),
  $\mathsf{Z}(l) = \mathrm{id}$ is an isomorphism, and $f = g$ have identical $\mathcal{Z}$-kernels
  $k : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z}^3$, $(x, z) \mapsto (x, x, z)$ (hence abstractly
  isomorphic via the identity), yet the square is not a pullback because $l = \mathrm{id}$ while $h$
  is not injective (the induced morphism on $\mathcal{Z}$-kernels is $(x, z) \mapsto (x, x)$, which
  is not an isomorphism). Formalized in
  `Papers.arxiv_2405_11038.exists_commSq_iso_zKernels_not_isPullback_ring`
  (`Papers/arxiv_2405_11038/Counterexamples.lean`).
- **Formalization**: Require that the canonical induced morphism $\varphi : K(f) \to K(g)$
  satisfying $\varphi \gg n = k \gg h$ be an isomorphism (equivalently, that there exist an
  isomorphism $e : K(f) \cong K(g)$ commuting with the square: $e.\mathrm{hom} \gg n = k \gg h$).
  Formalized in `Papers.arxiv_2405_11038.IsZKernel.isPullback_of_commSq` and
  `Papers.arxiv_2405_11038.IsZKernel.isPullback_of_iso_comm`
  (`Papers/arxiv_2405_11038/ZKernels.lean`).

## Source & Attribution

- **Title**: *Homological Lemmas in a Non-pointed Context*
- **Author(s)**: Andrea Cappelletti, Andrea Montoli
- **Copyright**: Copyright © 2025 Andrea Cappelletti, Andrea Montoli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11038 (`arXiv:2405.11038v2`); *Theory and Applications of Categories*, Vol. 44, 2025, No. 18, pp. 544–564
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

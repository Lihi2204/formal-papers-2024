# On Geometric Implications (`arXiv:2405.04625v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Geometric Implications* by Amirhossein Akbar Tabatabai
(`arXiv:2405.04625v1`), formalized under standard Lean axioms.

## Formalization Notes

Paper: Amirhossein Akbar Tabatabai, *On Geometric Implications*, `arXiv:2405.04625v1`
(https://arxiv.org/abs/2405.04625; DOI: https://doi.org/10.1007/s11225-023-10094-x).

All numbered definitions, lemmas, theorems, and corollaries in `main.tex`
(`arXiv:2405.04625v1`) hold as stated and are proved under standard Lean axioms. Below we record two
statement discrepancies occurring in prose remarks in the compiled source, together with compiling
counterexamples on genuine carriers and sharp repaired characterizations.

---

### 1. Section 3, Remark 3.9 (`main.tex`, lines 204–219, `arXiv:2405.04625v1`)

#### Source statement

In an explicitly unproved motivating remark (*"We do not prove these claims as they will not be
used in the present paper"*), Remark 3.9 states that on a poset $(K, \le)$, the condition
$R^{\mathrm{op}} \subseteq {\le}$ from Example 3.8 together with
order-compatibility of $R$ ($x \le y$ and $(y, z) \in R$ imply $(x, z) \in R$, Definition 3.5)
restricts $R$ to relations of the form
$$\{(f(k), k) \in K^2 \mid k \in L\} \cup \{(k, k) \in K^2 \mid k \in L\},$$
where $L$ is a subset of minimal elements of $K$ and $f : L \to K$ is an injective function with
$f(k) \ge k$ for all $k \in L$, and adds that when $R \subseteq {\le}$ also holds (weakly Boolean
standard frames), $f$ collapses to the identity so $R = \{(k, k) \mid k \in L\}$.

#### Discrepancy and counterexample

Order-compatibility closes each right-fiber $\{y \in K \mid (y, k) \in R\}$ downward in $(K, \le)$,
so whenever $f(k) > k$ lies above an intermediate element $k < m < f(k)$, $(f(k), k) \in R$ forces
$(m, k) \in R$ as well. On the 3-element chain `Fin 3` ($0 < 1 < 2$) in
`Papers/arxiv_2405_04625/KNFrames.lean`:

- For $L = \{0\}$ and $f(0) = 2 \ge 0$, the two-element graph relation $\{(2, 0), (0, 0)\}$ fails
  order-compatibility at $1 \le 2$ (`Papers.arxiv_2405_04625.Order.not_compat_twoPointGraphFin3`).
- Conversely, `Papers.arxiv_2405_04625.Order.chainThreeInvRel` ($\{(2, 0), (1, 0), (0, 0)\}$)
  satisfies both order-compatibility and $R^{\mathrm{op}} \subseteq {\le}$
  (`Papers.arxiv_2405_04625.Order.chainThreeInvRel_compat_and_invSubsetLe`), yet has three pairs
  over the unique minimal element $0$ and therefore cannot be written as
  $\{(f(k), k) \mid k \in L\} \cup \{(k, k) \mid k \in L\}$ for any subset $L$ of minimal elements
  and function $f : L \to \mathrm{Fin}\,3$
  (`Papers.arxiv_2405_04625.Order.not_exists_graph_eq_chainThreeInvRel`).

#### Repaired characterization

In `Papers/arxiv_2405_04625/KNFrames.lean`:

- `Papers.arxiv_2405_04625.Order.invSubsetLe_compat_iff` and
  `Papers.arxiv_2405_04625.Order.invSubsetLe_compat_right_unique` prove that $R$ is
  order-compatible and satisfies $R^{\mathrm{op}} \subseteq {\le}$ if and only if every right-fiber
  $\{y \in K \mid (y, z) \in R\}$ is a lower set (`IsLowerSet`) and every $(y, z) \in R$ has $z$
  minimal in $K$ with $z \le y$ (with pairwise-disjoint right-fibers over distinct minimal
  elements).
- `Papers.arxiv_2405_04625.Order.subsetLe_and_invSubsetLe_compat_iff` confirms the companion
  weakly Boolean claim in Remark 3.9: order-compatibility together with both $R \subseteq {\le}$
  and $R^{\mathrm{op}} \subseteq {\le}$ holds if and only if
  $R = \{(x, y) \in K^2 \mid x = y \land y \in L\}$ for a subset $L$ of minimal elements of $K$.

---

### 2. Section 4, Post-Definition 4.2 Remark (`main.tex`, line 426, `arXiv:2405.04625v1`)

#### Source statement

Definition 4.2 (`main.tex`, lines 400–423) defines when a category $\mathcal{C}$ of strong spaces
is geometric over a (not necessarily full) subcategory $\mathcal{S}$ of $\mathbf{Top}$: `(i)` the
forgetful functor $U : \mathcal{C} \to \mathbf{Top}$ maps $\mathcal{C}$ into $\mathcal{S}$ and is
surjective on objects of $\mathcal{S}$, and `(ii)` for every $(Y, \to_Y) \in \mathcal{C}$ and every
morphism $f : X \to Y$ in $\mathcal{S}$, there exists $(X, \to_X) \in \mathcal{C}$ such that $f$
lifts to a strong space morphism $(X, \to_X) \to (Y, \to_Y)$ in $\mathcal{C}$. Immediately afterward
(`main.tex`, line 426), the text shows that $U$ maps $\mathrm{Mor}(\mathcal{C})$ surjectively onto
$\mathrm{Mor}(\mathcal{S})$ and concludes: *"This implies that to show the equality of two geometric
categories over a fixed category, it is enough to show that their objects are the same."*

#### Discrepancy and counterexample

Surjectivity of $U$ onto $\mathrm{Mor}(\mathcal{S})$
(`Papers.arxiv_2405_04625.Subcat.IsGeometricOver.hom_iff`) guarantees that every $f : X \to Y$ in
$\mathcal{S}$ admits *some* lift in $\mathcal{C}$ into each $(Y, \to_Y) \in \mathcal{C}$, but
Definition 4.2 does not require $\mathcal{C}$ to include *every* strong space morphism between its
objects whose base map lies in $\mathcal{S}$. Over a non-local subcategory $\mathcal{S}_0$
consisting of the discrete two-point space $X_0$ and singleton space $Y_0$ with identities and the
unique map $! : X_0 \to Y_0$, both the Boolean implication $\to_b$ and the two-valued order
implication `Order.StrongAlgebra.orderImp` on $\mathcal{O}(X_0)$ satisfy $\top \to \bot = \bot$, so
$!$ is a strong space map into $(Y_0, \to_b)$ from both $(X_0, \to_b)$ and
$(X_0, \to_{\mathrm{order}})$. Taking $\mathcal{C}_1$ and $\mathcal{C}_2$ with the same three
objects $\{(X_0, \to_b), (X_0, \to_{\mathrm{order}}), (Y_0, \to_b)\}$, where $\mathcal{C}_1$ keeps
only the lift $! : (X_0, \to_b) \to (Y_0, \to_b)$ (plus identities) and $\mathcal{C}_2$ keeps both
lifts of $!$, produces two distinct geometric subcategories $\mathcal{C}_1 \neq \mathcal{C}_2$ over
$\mathcal{S}_0$ with identical object classes
(`Papers.arxiv_2405_04625.exists_isGeometricOver_obj_eq_and_ne` in
`Papers/arxiv_2405_04625/GeometricDefs.lean`).

#### Repaired characterizations and preservation of all numbered theorems

In `Papers/arxiv_2405_04625/GeometricDefs.lean` and
`Papers/arxiv_2405_04625/GeometricClassification.lean`:

- Objectwise equality implies $\mathcal{C}_1 = \mathcal{C}_2$ whenever both categories are full
  over $\mathcal{S}$ (`Papers.arxiv_2405_04625.Subcat.IsGeometricOver.eq_of_obj_eq_of_isFullOver`).
- Whenever all objects of a geometric category $\mathcal{C}$ over $\mathcal{S}$ are weakly Boolean
  spaces, uniqueness of the pullback core $M_X = f^{-1}(M_Y)$ forces *every* strong space morphism
  between objects of $\mathcal{C}$ lying over $\mathcal{S}$ to coincide with the existential lift
  supplied by Definition 4.2`(ii)`, so $\mathcal{C}$ is **automatically** full over $\mathcal{S}$
  (`Papers.arxiv_2405_04625.Subcat.IsGeometricOver.isFullOver_of_forall_isWeaklyBooleanSpace` and
  `Papers.arxiv_2405_04625.Subcat.IsGeometricOver.eq_of_obj_eq_of_forall_isWeaklyBooleanSpace`).
- Because locality of $\mathcal{S}$ implies that all objects of any geometric category over
  $\mathcal{S}$ are weakly Boolean spaces
  (`Papers.arxiv_2405_04625.Subcat.IsGeometricOver.isWeaklyBooleanSpace_of_isLocal`), two
  geometric categories over any local subcategory $\mathcal{S}$ of $\mathbf{Top}$ are equal if and
  only if their objects coincide
  (`Papers.arxiv_2405_04625.Subcat.IsGeometricOver.eq_iff_obj_eq_of_isLocal`). Consequently,
  Theorem 4.5, Corollary 4.6, and Corollary 4.7 hold verbatim without any additional hypothesis.

## Source & Attribution

- **Title**: *On Geometric Implications*
- **Author(s)**: Amirhossein Akbar Tabatabai
- **Copyright**: Copyright © 2024 Amirhossein Akbar Tabatabai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04625 (`arXiv:2405.04625v1`); DOI: https://doi.org/10.1007/s11225-023-10094-x (*Studia Logica*, Springer Mathematics Journals)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2405.04625v1`). Mathematical statements and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, remark, example, lemma, theorem, and corollary in
`main.tex` (`arXiv:2405.04625v1`) is formalized in the namespace
`Papers.arxiv_2405_04625` and verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture
hypotheses. Two prose remarks containing statement discrepancies (`main.tex` lines 205 and 426) are
accompanied by compiling counterexamples and repaired characterizations documented in
`## Formalization Notes`; all numbered results hold verbatim as stated in the paper.

## Module Architecture

| Module | Source Coverage (`arXiv:2405.04625v1`) | Principal Lean Declarations (`namespace Papers.arxiv_2405_04625`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_04625/Preliminaries.lean` | Section 2: Theorem 2.1 (Prime Filter Theorem); Theorem 2.2 (poset Adjoint Functor Theorem); Priestley spectrum $(\mathcal{F}_p(\mathcal{A}), \subseteq)$ and clopen normal form; ideal-locale suprema | `Order.PFilter.exists_isPrime_disjoint_ideal`, `Order.exists_rightAdjoint_iff_forall_isLUB`, `Order.exists_leftAdjoint_iff_forall_isGLB`, `Order.PrimeFilterSpectrum`, `Order.PrimeFilterSpectrum.clopenUpperSetEquiv`, `Order.PrimeFilterSpectrum.exists_finset_eq_biUnion_basicOpen_inter_compl_of_isClopen`, `Order.Ideal.mem_sSup_iff_exists_finset` |
| `Papers/arxiv_2405_04625/Implications.lean` | Section 1: Definition 1.1; Remark 1.2; Example 1.3. Section 3: Definition 3.1; Remark 3.2; Lemma 3.3; Example 3.4; Theorem 3.10; Remark 3.11; Theorem 3.12; Remark 3.13. Section 4: Lemma 4.1 | `Order.IsImplication`, `Order.StrongAlgebra`, `Order.StrongAlgebraHom`, `Order.StrongAlgebraEmbedding`, `Order.StrongAlgebra.transfer`, `Order.StrongAlgebra.IsOpen`, `Order.StrongAlgebra.IsClosed`, `Order.StrongAlgebra.IsWeaklyBoolean`, `Order.StrongAlgebra.booleanAlgebraIccNegTop`, `Order.StrongAlgebra.ofIcc`, `Order.StrongAlgebra.exists_lift_of_leftInverse`, `Order.StrongAlgebra.existsUnique_wbi_lift_of_surjective`, `Order.StrongAlgebra.existsUnique_wbi_lift_of_booleanAlgebra` |
| `Papers/arxiv_2405_04625/IrreducibleMaps.lean` | Subsection 3.1: locally indiscrete spaces; Lemma 3.14; Lemma 3.15; Hausdorff finite subsets. Subsection 3.2: Definition 3.19; Example 3.20; Definition 3.21; Example 3.22 ($\mathbf{OI}$, $\mathbf{CI}$, fiber criteria, $f_! \dashv f^{-1} \dashv f_*$) | `TopologicalSpace.IsLocallyIndiscrete`, `TopologicalSpace.forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_compl`, `TopologicalSpace.discreteTopology_of_isLocallyIndiscrete_t0Space`, `TopologicalSpace.IsOpenIrreducibleSpace`, `TopologicalSpace.IsClosedIrreducibleSpace`, `Topology.IsOpenIrreducibleMap`, `Topology.IsClosedIrreducibleMap`, `IsOpenMap.opensShriek`, `IsClosedMap.opensStar` |
| `Papers/arxiv_2405_04625/KNFrames.lean` | Section 3: Example 3.4 (unit-shift counterexample on $\mathcal{O}(\mathbb{R})$); Definition 3.5 (KN-frames); Example 3.6; Remark 3.7; Example 3.8; Remark 3.9 | `Order.realShiftStrongAlgebra`, `Order.not_isOpen_realShiftStrongAlgebra`, `Order.not_isClosed_realShiftStrongAlgebra`, `Order.KNFrame`, `Order.KNFrame.strongAlgebra`, `Order.KNFrame.toFull`, `Order.KNFrame.toFullEmbedding`, `Order.closedNotOpenStandardKNFrame`, `Order.invSubsetLe_compat_iff`, `Order.subsetLe_and_invSubsetLe_compat_iff` |
| `Papers/arxiv_2405_04625/StrongSpaces.lean` | Section 1: Definition 1.1 (`StrongSpaceCat`). Subsection 3.1: Corollary 3.16; Remark 3.17; Example 3.18. Subsection 3.2: Theorem 3.23 | `Topology.IsStrongSpaceMap`, `StrongSpaceCat`, `StrongSpaceCat.forgetToTop`, `TopologicalSpace.Opens.wbiOfCore`, `TopologicalSpace.Opens.eq_wbiOfCore_neg_top`, `StrongSpaceCat.IsWeaklyBooleanSpace`, `StrongSpaceCat.isStrongSpaceMap_iff_comap_core_eq`, `TopologicalSpace.Opens.open_preservation_tfae`, `TopologicalSpace.Opens.closed_preservation_tfae` |
| `Papers/arxiv_2405_04625/GeometricDefs.lean` | Section 4: Definition 4.2 (geometric categories over $\mathcal{S}$); Example 4.3 ($\mathcal{S}_t, \mathcal{S}_b, \mathcal{S}_{bt}, \mathcal{S}_a$, $\mathbf{OI}$, $\mathbf{CI}$, $\mathbf{Srj}$); Definition 4.4 (local subcategories and full/terminal objects); Theorem 4.8 (infinite Hausdorff family) | `Subcat`, `Subcat.IsGeometricOver`, `Subcat.IsGeometricOver.isFullOver_of_forall_isWeaklyBooleanSpace`, `Subcat.trivialGeom`, `Subcat.booleanGeom`, `Subcat.booleanTrivialGeom`, `Subcat.allWBIGeom`, `openGeomCat`, `le_openGeomCat_of_isGeometricOver`, `closedGeomCat`, `le_closedGeomCat_of_isGeometricOver`, `surjectiveGeomCat`, `Subcat.IsLocal`, `not_exists_isTerminal_embeddingSubcat`, `Subcat.infinite_isGeometricOver_of_t2Space_of_injective` |
| `Papers/arxiv_2405_04625/GeometricClassification.lean` | Section 4: Theorem 4.5; Corollary 4.6; Corollary 4.7 (uniqueness of $\mathbf{Top}_t$ over $\mathbf{Top}$); intended-domain witnesses | `Subcat.IsGeometricOver.isWeaklyBooleanSpace_of_isLocal`, `Subcat.geometricOver_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete`, `Subcat.classification_of_isLocallyIndiscrete`, `Subcat.classification_of_indiscreteTopology`, `Subcat.geometricOver_full_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete`, `Subcat.classification_full_of_isLocallyIndiscrete`, `Subcat.classification_full_of_indiscreteTopology`, `isGeometricOver_top_iff`, `setOf_isGeometricOver_top` |
| `Papers/arxiv_2405_04625/Representation.lean` | Section 1: Example 1.3 (Heyting-transfer note). Section 5: Lemma 5.1; Definition 5.2 (KN-spaces); Theorem 5.3; Corollary 5.4 (full KN-frame representation) | `Order.RepLocale`, `Order.StrongAlgebra.repLocaleEmbedding`, `Order.StrongAlgebra.exists_locale_representation`, `Order.StrongAlgebra.exists_locale_heyting_transfer_embedding`, `Order.KNSpace`, `Order.localeRepKNSpaceEmbedding`, `Order.StrongAlgebra.repKNSpaceEmbedding`, `Order.StrongAlgebra.exists_knSpace_representation`, `Order.StrongAlgebra.exists_full_knFrame_representation` |

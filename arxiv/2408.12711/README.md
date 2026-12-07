# A Proof for a Part of Noncrossed Product Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mehran Motiee**, *"A proof for a part of noncrossed product theorem"*
(`arXiv:2408.12711` / `arXiv:2408.12711v1`).

## Source & Attribution

- **Title**: *A proof for a part of noncrossed product theorem*
- **Author(s)**: Mehran Motiee
- **Copyright**: Copyright © 2024 Mehran Motiee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12711 (`arXiv:2408.12711`, `arXiv:2408.12711v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, and theorem in `arXiv:2408.12711v1` is formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
external `megatheorem` axioms.

Following Pierce (*Associative Algebras*, §§20.5, 20.8), the generic matrix algebra $B_n$ and
universal division algebra $UD(k, n)$ are constructed parametrically as `GenericMatrixAlgebra k n ι`
and `UniversalDivisionAlgebra k n ι` over an arbitrary field $k$ (finite or infinite) and any
nontrivial index type `ι` (`Nontrivial ι`, i.e., at least two generic $n \times n$ matrices). Both
the countably-indexed specialization `UD k n` (`ι = ℕ`) and the finite-index specialization
`ι = {r : ℕ // 2 ≤ r ∧ r < n}` (automatically nontrivial whenever $p^3 \mid n$ with $n \ne 0$,
since $n \ge 8$) are exported.

## Mathematical Summary

Amitsur's 1972 noncrossed product theorem shows that certain universal division algebras
$UD(k, n)$ do not contain any maximal subfield Galois over their center. Motiee's note gives a
short, self-contained proof of the Galois-group incompatibility step whenever
$\mathrm{char}(k) \nmid n$ and $p^3 \mid n$ for some prime $p$, avoiding general ramification
theory for Henselian valued fields:

1. **Amitsur specialization (Theorem 1)**: if $UD(k, n)$ is a $G$-crossed product
   over its center $L_n = \mathrm{Frac}(Z(B_n))$, then every central division algebra $D$ of degree
   $n$ whose center $F$ embeds $k$ is also a $G$-crossed product. This is proved unconditionally
   using Formanek central polynomials, Kaplansky's theorem for primitive PI-algebras, and
   specialization of generic-matrix rational identities via Zariski non-vanishing on $B_n \to M_n(D)$.
2. **Unique $n$-th roots in $1 + \mathfrak{m}_D$ (Lemma 2)**: for a central
   division $F$-algebra $D$ of index $n$ equipped with a valuation whose restriction to $F$ is
   Henselian, if $\mathrm{char}(\overline{F}) \nmid n$, then every element of $1 + \mathfrak{m}_D$
   has a unique $n$-th root in $1 + \mathfrak{m}_D$.
3. **Iterated twisted Laurent series $\Delta_{2r}(k; n_1, \dots, n_r)$ and exact Galois diagram
   (Proposition 3)**: realized as a Mal'cev--Neumann division algebra over the
   right-to-left lexicographic group $\mathbb{Z}^{2r}$ twisted by a skew-bicharacter of roots of
   unity, $D = \Delta_{2r}(k; n_1, \dots, n_r)$ has degree $\prod_{i=1}^r n_i$, Henselian center
   $F = k((x_1^{n_1}))((y_1^{n_1}))\cdots((x_r^{n_r}))((y_r^{n_r}))$, and unit-valuation kernel
   $\ker(v) = k^*(1 + \mathfrak{m}_D)$. For any Galois maximal subfield $K/F$ with unit normalizer
   $H = N_{D^*}(K^*)$, Skolem--Noether conjugation and Lemma 2 yield the exact diagram (6):

   $$1 \longrightarrow H / F^*(H \cap (1 + \mathfrak{m}_D)) \longrightarrow \bigoplus_{i=1}^r (\mathbb{Z}/n_i\mathbb{Z} \oplus \mathbb{Z}/n_i\mathbb{Z}), \qquad H / F^*(H \cap (1 + \mathfrak{m}_D)) \twoheadrightarrow \mathrm{Gal}(K/F) \longrightarrow 1,$$

   forcing both $H / F^*(H \cap (1 + \mathfrak{m}_D))$ and $\mathrm{Gal}(K/F)$ to be abelian.
4. **Main Noncrossed Product Theorem (Theorem 4)**: if $\mathrm{char}(k) \nmid n$ and $p^3 \mid n$ for a prime
   $p$, adjoining a primitive $n$-th root of unity in $k(\zeta_n)$ (`CyclotomicField n k`) and
   comparing $D_1 = \Delta_{2r}(k(\zeta_n); p_1, \dots, p_r)$ ($n = p_1 \cdots p_r$ prime) against
   $D_2 = \Delta_2(k(\zeta_n); n)$ yields competing $p$-torsion bounds
   $p^3 \le |\{g \in G : g^p = 1\}| \le p^2$ for any putative crossed-product group $G$ of
   $UD(k, n)$, a contradiction.

## Module Map

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_12711/ValuedDivisionAlgebra.lean` | Preliminaries on crossed products, valued division algebras, Henselian valued fields, and Lemma 2 | `IsMaximalSubfield`, `IsGCrossedProduct`, `IsCrossedProduct`, `exists_unit_conj_of_algEquiv_subalgebra`, `valuationSubringDiv`, `maximalTwoSidedIdeal`, `ResidueDivisionRing`, `IsHenselianValuedField`, `lemma2_unique_nth_root` |
| `Papers/arxiv_2408_12711/MalcevNeumannAlgebra.lean` | Construction of $\Delta_{2r}(k; n_1, \dots, n_r)$, relations (3), minimum-support valuation, and equation (5) | `RlexIntVec`, `IteratedLaurentDivAlg`, `xGen`, `yGen`, `minSuppVal`, `exists_unit_minSuppVal_eq_zero_iff`, `exists_unit_minSuppVal_eq` |
| `Papers/arxiv_2408_12711/MalcevNeumannCenter.lean` | Center $F$ of $\Delta_{2r}(k; n_1, \dots, n_r)$, Henselianity, degree/index $n_1 \cdots n_r$, and quotient $\Gamma_D / \Gamma_F$ | `IteratedLaurentCenter`, `centerEquivHahnSeries`, `iteratedLaurentCenter_eq_center`, `isHenselianValuedField_centerValuation`, `deg_iteratedLaurentDivAlg`, `index_iteratedLaurentDivAlg`, `valueGroupQuotientEquiv` |
| `Papers/arxiv_2408_12711/UniversalDivisionAlgebra.lean` | Generic matrix domain $B_n$, universal division algebra $UD(k, n)$, and Theorem 1 | `GenericMatrixAlgebra`, `isDomain_genericMatrixAlgebra`, `GenericMatrixCenter`, `UniversalCenter`, `UniversalDivisionAlgebra`, `UDCenter`, `UD`, `deg_universalDivisionAlgebra`, `isGCrossedProduct_of_universalDivisionAlgebra`, `theorem1_ud_isGCrossedProduct` |
| `Papers/arxiv_2408_12711/IteratedLaurentGalois.lean` | Normalizer $H = N_{D^*}(K^*)$, exact diagram (6) (Proposition 3), and $p$-torsion rank bounds | `normalizerSubfieldUnits`, `ReducedNormalizerQuotient`, `rowHom`, `colHom`, `prop3_exact_diagram`, `prop3_exact_diagram_of_two_le`, `isGCrossedProduct_prime_tuple_torsion_card_ge`, `isGCrossedProduct_prime_tuple_mulEquiv_zmod`, `isGCrossedProduct_single_factor_torsion_card_le` |
| `Papers/arxiv_2408_12711/NoncrossedProduct.lean` | Main noncrossed product theorem (Theorem 4), concrete degree-$8$ witnesses, and degree-$2$ crossed-product contrast | `theorem_ud_not_isCrossedProduct`, `not_isCrossedProduct_ud`, `not_isCrossedProduct_universalDivisionAlgebra`, `not_isCrossedProduct_finiteIndexUniversalDivisionAlgebra`, `not_isCrossedProduct_ud_rat_eight`, `not_isCrossedProduct_ud_zmod3_eight`, `isCrossedProduct_ud_two` |
| `Papers/arxiv_2408_12711.lean` | Paper umbrella module | Re-exports all modules under `Papers.arxiv_2408_12711` |

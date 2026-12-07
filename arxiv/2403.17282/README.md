# D-Inverse Constellations (`arXiv:2403.17282`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source
`invconst_resub.tex` (`arXiv:2403.17282`, dated 2025-08-27). Each
entry cites the compiled location, provides a compiling Lean counterexample satisfying all stated
hypotheses, and records the sharp amended statement formalized in the corresponding module.

---

### 1. Theorem 5.1 (`\label{invconsteg}`, `invconst_resub.tex`, lines 557–584): missing product-closure hypothesis for proper subsets $T \subsetneq R_E(S)$

#### Note

Theorem 5.1 states that for any semigroup $S$ with nonempty $E \subseteq E(S)$ and
$E \subseteq T \subseteq R_E(S)$, the partial algebra $\mathcal{I}_E(T) = (I_E(T), \cdot, D)$ is a
D-inverse constellation (with $(s', s)$ the D-inverse of $(s, s')$) if and only if $E$ is
$T$-normal.

In the proof (line 573), given composable pairs $(s, s'), (t, t') \in I_E(T)$, $T$-normality of
$E$ establishes that $t's'$ is an $E$-inverse of $st$, hence $st, t's' \in R_E(S)$. However, when
$T$ is a proper subset of $R_E(S)$, $T$-normality alone does not imply that $st \in T$ and
$t's' \in T$, so the operation $(s, s') \cdot (t, t') = (st, t's')$ need not remain inside
$I_E(T)$. Even if one truncates the operation by declaring the product undefined whenever
$(st, t's') \notin I_E(T)$, the constellation axiom `(Const2)` fails in general.

(The statement is unaffected when $T = R_E(S)$, as in Corollary 5.2, or when $T = I^*(S)$ in an
involuted semigroup, since those subsets are automatically closed under composable products.)

#### Counterexample

In `Papers/arxiv_2403_17282/Nambooripad.lean`, theorem
`iePairs_zmod4_not_closed_and_fails_const2` takes the finite group $S = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ with $E = \{1\}$ and
$T = \{1, \overline{1}, \overline{3}\}$ (which is even closed under inverses):
- $E \subseteq E(S)$ is nonempty, $E \subseteq T \subseteq R_E(S) = S$, and $E$ is $T$-normal;
- for $p = (\overline{1}, \overline{3}) \in I_E(T)$, the composability conditions for $p \cdot p$
  hold, yet $(\overline{1} \cdot \overline{1}, \overline{3} \cdot \overline{3}) = (\overline{2}, \overline{2}) \notin I_E(T)$;
- under the truncated operation `ieTruncMul? E T`, taking $x = p = (\overline{1}, \overline{3})$,
  $y = d_1 = (1, 1)$, and $z = p = (\overline{1}, \overline{3})$, both $x \cdot y = p$ and
  $y \cdot z = p$ are defined whereas $x \cdot (y \cdot z) = p \cdot p$ is undefined, falsifying
  `(Const2)` (and likewise $x = p$, $y = p$, $z = (\overline{3}, \overline{1})$ gives a counterexample to
  `(Const1)`).

#### Formalization

Adding the closure predicate `IsIEProductClosed E T` (for all $(s, s'), (t, t') \in I_E(T)$ with
$s = stt'$ and $tt's' = s'$, we have $st \in T$ and $t's' \in T$) yields the sharp equivalence in
`Papers/arxiv_2403_17282/Nambooripad.lean`:
- `exists_dInverseConstellation_ieTruncMul?_iff`: for arbitrary $E \subseteq T \subseteq R_E(S)$,
  `ieTruncMul? E T` supports a D-inverse constellation structure on $I_E(T)$ with
  $\mathrm{inv}(s, s') = (s', s)$ and $D(s, s') = (ss', ss')$ if and only if
  `IsTNormal E T ∧ IsIEProductClosed E T` (constructed explicitly as `ieDInverseConstellation`).
- `exists_dInverseConstellation_ieTruncMul?_eRegularSet_iff`: for $T = R_E(S)$,
  `IsIEProductClosed E (eRegularSet E)` follows automatically from `IsTNormal E (eRegularSet E)`
  (`isIEProductClosed_eRegularSet`), so the original biconditional holds unconditionally on
  $I_E(R_E(S))$.

---

### 2. Corollary 5.3 (`\label{Tnorm}`, `invconst_resub.tex`, lines 596–602): missing $E$-inverse and product-closure hypotheses for proper subsets $T \subsetneq R_E(S)$

#### Note

Corollary 5.3 states that if $S$ is a semigroup with $E \subseteq E(S)$ pre-reduced and
$T$-normal, and $E \subseteq T \subseteq R_E(S)$, then $T$ is a D-inverse constellation with
$s \cdot t = st$ whenever $stt' = s$ and $tt's' = s'$ (where $s', t'$ are the unique $E$-inverses
of $s, t$) and D-inverse $s'$.

The proof (line 601) asserts that every $s \in T$ has its unique $E$-inverse $s'$ in $T$ and
deduces the result from Theorem 5.1 via $s \leftrightarrow (s, s')$. For a general proper subset
$T \subsetneq R_E(S)$, two additional closure conditions are needed:
1. closure of $T$ under unique $E$-inverses ($s \in T \implies s' \in T$), so that $s' \in T$ and
   $s \mapsto (s, s')$ maps $T$ into $I_E(T)$;
2. closure of $T$ under composable products ($s, t \in T$, $s = stt'$, $tt's' = s' \implies st \in T$),
   inherited from Theorem 5.1.

(Both closure properties hold automatically when $T = R_E(S)$ and when $T = I^*(S)$ in an involuted
semigroup, so Lawson's theorem on $I^*(S)$ follows unconditionally.)

#### Counterexamples

In `Papers/arxiv_2403_17282/LawsonPartialIsometries.lean`:
1. `zmod3_counterexample_uniqueEInv_not_mem` takes $S = \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$,
   $E = \{1\}$ (pre-reduced and $T$-normal), and $T = \{1, \overline{1}\} \subseteq R_E(S) = S$:
   the unique $E$-inverse of $\overline{1} \in T$ is $\overline{2} \notin T$.
2. `zmod4_counterexample_tTruncMul?_fails_const2` takes $S = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$,
   $E = \{1\}$ (pre-reduced and $T$-normal), and $T = \{1, \overline{1}, \overline{3}\}$ (closed
   under unique $E$-inverses): for $s = \overline{1} \in T$, the composability conditions for
   $s \cdot s$ hold yet $s * s = \overline{2} \notin T$, and the truncated operation
   `tTruncMul? E T` fails `(Const2)` (and admits no D-inverse constellation structure on $T$).

#### Formalization

In `Papers/arxiv_2403_17282/LawsonPartialIsometries.lean`:
- `tNormDInverseConstellation` and `tNormConstellationIsoIEPairs` prove Corollary 5.3 and the
  constellation isomorphism $T \cong I_E(T)$ under the explicit closure hypotheses
  `∀ ⦃s⦄, s ∈ T → uniqueEInv E s ∈ T` and closure of $T$ under composable products.
- `eRegularDInverseConstellation` proves the unconditional statement for $T = R_E(S)$.
- `lawsonDInverseConstellation` and `lawsonOrderedGroupoid` recover Lawson's D-inverse
  constellation and ordered groupoid on $I^*(S)$ unconditionally for every involuted semigroup $S$.

## Source & Attribution

- **Title**: *D-inverse constellations*
- **Author(s)**: Victoria Gould, Tim Stokes
- **Copyright**: Copyright © 2025 Victoria Gould, Tim Stokes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17282 (`arXiv:2403.17282v2`); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, corollaries, examples, and
remarks of the compiled LaTeX source `invconst_resub.tex`
(`arXiv:2403.17282`, dated 2025-08-27). All proofs are verified in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations scoped inside
`namespace Papers.arxiv_2403_17282`.

The formalization adopts the paper's left-to-right composition convention (`x · y` and `x ∘ y`
denote "first `x`, then `y`") throughout, and interoperates with canonical upstream types:
- `PFun` and `PEquiv` for partial functions ($\mathcal{C}_X$) and partial bijections
  ($\mathcal{I}_X$),
- `CategoryTheory.Cat` for strict isomorphisms of categories,
- `CategoryTheory.PartialGroupoid` (`IsOrderedGroupoid`, `IsInductiveGroupoid`, `IsOrderedHom`,
  `IsInductiveHom`) for the bridge to ordered and inductive groupoids,
- `Semigroup.IsRegular`, `InverseSemigroup`, `InverseSemigroup.idempotents`, and `NaturalLE` for
  regular semigroups, inverse semigroups, and idempotent sets,
- `IsStarProjection` and `TauCeti.IsPartialIsometry` for projections $E^*(S)$ and partial
  isometries $I^*(S)$ of involuted semigroups.

In Section 5, Theorem 5.1 and Corollary 5.3 omit closure
hypotheses on proper subsets $T \subsetneq R_E(S)$. Both statements are formalized in sharp
amended form for arbitrary $T$, unconditionally for $T = R_E(S)$ and for Lawson's $I^*(S)$, and
accompanied by explicit finite counterexamples; see `## Formalization Notes`.

## Section-to-Module Map

| Paper Section | Compiled Items | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| §2.1–2.5 Background | Def. 2.1, object-free categories/groupoids, ordered categories with restrictions, ordered/inductive groupoids | `Papers/arxiv_2403_17282/Background.lean` | `PartialComp`, `ObjFreeCategory`, `ObjFreeGroupoid`, `OrderedCatWithRestrictions`, `OrderedGroupoid`, `ObjFreeGroupoid.toPartialGroupoid`, `ObjFreeGroupoid.ofPartialGroupoid`, `OrderedGroupoid.equivPartialGroupoidOrdered` |
| §2.6 Constellations | Results 2.2–2.3 (`2p3`, `parnormal`), $\mathcal{C}_X$, $\mathcal{I}_X$, radiants, Cayley embedding | `Papers/arxiv_2403_17282/Constellation.lean` | `Constellation`, `Constellation.IsNormal`, `pfunConstellation`, `pequivConstellation`, `IsRadiant`, `IsStrongRadiant`, `ConstellationIso`, `Constellation.cayleyEmbedding` |
| §3 D-regular & D-inverse constellations | Defs. 3.1, 3.3, 3.7, 3.9; Props. 3.2, 3.4–3.6, 3.8, 3.11–3.12, 3.14; Cor. 3.10; Thm. 3.13 (`normiso`) | `Papers/arxiv_2403_17282/DInverse.lean` | `Constellation.IsDRegular`, `Constellation.IsRightCancellative`, `Constellation.IsDInverseOf`, `DInverseConstellation`, `DInverseConstellation.ofInverseSemigroup`, `Constellation.cayleyEmbeddingPEquiv`, `Constellation.isDInverse_iff_exists_iso_inverseSubconstellation_pequiv`, `pequivDInverseConstellation` |
| §4.1–4.2 Constellations with range | Defs. 4.1, 4.4–4.5, 4.10; Results 4.2–4.3, 4.6–4.8 (`corresp`, `1to1`, `equiv`); Ex. 4.12 (`counter2`, right vs. strong right cancellativity) | `Papers/arxiv_2403_17282/RangeConstellation.lean` | `ConstellationWithPreRange`, `ConstellationWithRange`, `ConstellationWithRange.IsStronglyRightCancellative`, `ConstellationWithRange.toOrderedCatWithRestrictions`, `OrderedCatWithRestrictions.toConstellationWithRange`, `ordCatIsoRangeConstCat`, `counterexample410_right_cancel`, `not_isStronglyRightCancellative_counterexample410` |
| §4.2 Ordered groupoid isomorphism | Props. 4.9, 4.11 (`isopro`, `isopro2`); Thms. 4.13–4.14 (`main`, `invcorresp`) | `Papers/arxiv_2403_17282/OrderedGroupoidEquiv.lean` | `DInverseConstellation.toOrderedGroupoid`, `OrderedGroupoid.toDInverseConstellation`, `DInvConstellationObj`, `OrderedGroupoidObj`, `dInvConstellationIsoOrderedGroupoidCat` |
| §4.2 Inductive constellations & ESN | Cor. 4.15 (`corinv`); inverse-semigroup coincidence | `Papers/arxiv_2403_17282/InductiveEquiv.lean` | `DInverseConstellation.HasProjectionMeets`, `InductiveDInverseConstellation`, `InductiveDInvConstellationObj`, `InverseSemigroupObj`, `inductiveDInvConstellationIsoInverseSemigroupCat`, `DInverseConstellation.ofInverseSemigroup_toOrderedGroupoid` |
| §5 Nambooripad's construction | $E$-regularity, $T$-normality, pre-reduced sets; Thm. 5.1 (`invconsteg`, repaired + counterexample); Cor. 5.2 | `Papers/arxiv_2403_17282/Nambooripad.lean` | `IsERegular`, `IsEInverseOf`, `IsTNormal`, `IsPreReducedIdempotentSet`, `IsIEProductClosed`, `ieDInverseConstellation`, `exists_dInverseConstellation_ieTruncMul?_iff`, `exists_dInverseConstellation_ieTruncMul?_eRegularSet_iff`, `iePairs_zmod4_not_closed_and_fails_const2`, `regularElements_eq_univ_iff_isRegular`, `regSemigroupDInverseConstellation`, `nambooripadOrderedGroupoid` |
| §5 Corollary 5.3 & Lawson's $I^*(S)$ | Cor. 5.3 (`Tnorm`, repaired + counterexamples); remark on $(s\cdot t)' \neq t'\cdot s'$; Lawson's $I^*(S)$ | `Papers/arxiv_2403_17282/LawsonPartialIsometries.lean` | `uniqueEInv`, `tNormDInverseConstellation`, `tNormConstellationIsoIEPairs`, `eRegularDInverseConstellation`, `tNormDInverseConstellation_isEInverseOf_mul`, `tNorm_inv_mul_not_comp_matrix2`, `zmod3_counterexample_uniqueEInv_not_mem`, `zmod4_counterexample_tTruncMul?_fails_const2`, `starProjections`, `partialIsometries`, `lawsonDInverseConstellation`, `lawsonOrderedGroupoid`, `matrix2_int_lawson_noninverse_benchmark` |
| §6 Pre-constellations | Defs. 6.1, 6.2, 6.4; Props. 6.3, 6.5–6.6 (`regisinv`, `cond12`); Thm. 6.7 | `Papers/arxiv_2403_17282/PreConstellation.lean` | `PreConstellation`, `PreConstellation.IsRegular`, `PreConstellation.IsInverse`, `PreConstellation.isInverse_iff_of_isRegular`, `PreConstellation.toDInverseConstellation`, `PreConstellation.exists_dInverseConstellation_iff` |

# Formalization of *Decision problem on interactions* (`arXiv:2410.11292v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hidetada Wachi, *Decision problem on interactions* (`arXiv:2410.11292v1`), inside `namespace Papers.arxiv_2410_11292`. Every definition, lemma, proposition, theorem, and remark of the compiled source (`main.tex`, `irrq.tex`, `not_irreq.tex`) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem axioms or unproved hypotheses.

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing Hidetada Wachi, *Decision problem on interactions* (`arXiv:2410.11292v1`), together with their formalized counterexamples and the formulations proved in `Papers/arxiv_2410_11292/`.

---

### 1. Site-Swap Symmetry in `lem:irred-q-implies-exchangeable` (`main.tex:325–340`, `arXiv:2410.11292v1`)

- **Source statement**: Definition 2.1 (`def:interaction`, `main.tex:225–231`, following Definition 1.1 at `main.tex:144–148`) defines an interaction on $S$ as a pair $(S, \phi)$ such that $(S \times S, \phi)$ is a loopless symmetric digraph, without requiring invariance under swapping the two site coordinates:
  $$((s, t), (s', t')) \in \phi \implies ((t, s), (t', s')) \in \phi.$$
  Lemma 2.8 (`lem:irred-q-implies-exchangeable`, `main.tex:325–327`) states that every irreducibly quantified interaction $(S, \phi)$ is exchangeable and separable. In the proof on the complete symmetric two-vertex digraph $(X', E')$ (`main.tex:336–339`), line 337 identifies $\Phi_{E'}$ with $\phi$.
- **Note**: Because $(X', E') = K_2$ contains both directed edges $(0, 1)$ and $(1, 0)$, the induced transition relation $\Phi_{E'}$ on $S^{X'} \cong S \times S$ equals the site-swap closure $\phi \cup \phi^{\mathrm{swap}}$, which strictly enlarges $\phi$ whenever $\phi$ is not site-swap symmetric. Consequently, an interaction $(S, \phi)$ satisfying Definition 2.1 can be irreducibly quantified without being exchangeable.
- **Formalized counterexample (`NonSwapCounterexample.lean`)**: On $S = \mathrm{Fin}\,3$, let $\phi$ consist of the three undirected transition pairs
  $$(0, 2) \leftrightarrow (1, 1), \qquad (0, 1) \leftrightarrow (1, 0), \qquad (1, 2) \leftrightarrow (2, 1)$$
  (`nonSwapIrreqFinThree`). Then:
  - `(2, 0)` is isolated in $(S \times S, \phi)$ while `(0, 2)` is not, so `(0, 2)` and `(2, 0)` lie in distinct connected components of $(S \times S, \phi)$ (`nonSwapIrreqFinThree_not_isExchangeable : ¬ nonSwapIrreqFinThree.IsExchangeable`).
  - On any nonempty connected graph $(X, E)$ with $|X| \ge 2$, every undirected edge $\{x, y\}$ supplies both $(x, y) \in E$ and $(y, x) \in E$, so $\Phi_E$ coincides with the configuration digraph of `nonSwapIrreqFinThree.swapClosure` (in which $(2, 0) \leftrightarrow (1, 1)$ is also available), and `nonSwapIrreqFinThree` is irreducibly quantified (`exists_fin_three_isIrreduciblyQuantified_not_isExchangeable : nonSwapIrreqFinThree.IsIrreduciblyQuantified ∧ ¬ nonSwapIrreqFinThree.IsExchangeable`).
- **Formalized resolution**:
  1. Separability holds unconditionally for every irreducibly quantified interaction (`Interaction.IsIrreduciblyQuantified.isSeparable`), and exchangeability holds under site-swap symmetry `I.IsSwapSymmetric` (`Interaction.IsIrreduciblyQuantified.isExchangeable_of_isSwapSymmetric` in `ConfigConnectivity.lean`).
  2. Because `I.swapClosure` is always site-swap symmetric (`Interaction.isSwapSymmetric_swapClosure`) and satisfies `I.swapClosure.IsIrreduciblyQuantified ↔ I.IsIrreduciblyQuantified` (`Interaction.isIrreduciblyQuantified_swapClosure_iff`), reducing $(S, \phi)$ to `I.swapClosure` (`ofArcList_swapArcs`) yields the main decidability theorem `computablePred_isIrreduciblyQuantified` (`thm:decidable`, `Decidability.lean`) **unconditionally** for all interactions $(S, \phi)$ satisfying Definition 2.1.

---

### 2. Four-State Case in Remark 4.3 (`main.tex:706–709`, `arXiv:2410.11292v1`)

- **Source statement**: Remark 4.3 (`main.tex:706–709`) states that for both $S = \{0, 1, 2\}$ and $S = \{0, 1, 2, 3\}$, any interaction which is exchangeable and separable is irreducibly quantified.
- **Note**: The statement holds for $|S| \le 3$ (in particular $S = \{0, 1, 2\}$), but does not hold for $S = \{0, 1, 2, 3\}$ ($|S| = 4$).
- **Formalized counterexample (`Appendix.lean`)**: On $S = \mathrm{Fin}\,4$, define `orbit3Counterexample` with swap transitions $(a, b) \leftrightarrow (b, a)$ for all $a \ne b$ together with
  $$(0, 3) \leftrightarrow (1, 2), \qquad (3, 0) \leftrightarrow (1, 2), \qquad (0, 3) \leftrightarrow (2, 1), \qquad (3, 0) \leftrightarrow (2, 1), \qquad (1, 3) \leftrightarrow (2, 2), \qquad (3, 1) \leftrightarrow (2, 2).$$
  - Every pair $(a, b)$ is adjacent to $(b, a)$, so `orbit3Counterexample` is site-swap symmetric and exchangeable (`orbit3Counterexample_isExchangeable`).
  - The space of conserved quantities is spanned by $1$ and $\xi(s) = s$, which separates all four states (`orbit3Counterexample_isSeparable`).
  - On the two-vertex complete graph $K_2$, the configurations $\eta = (0, 2)$ and $\eta' = (1, 1)$ satisfy $\xi_{K_2}(\eta) = \xi_{K_2}(\eta')$ for every conserved quantity $\xi$, yet $(1, 1)$ is isolated in $(S^{K_2}, \Phi_{K_2})$ (its total sum is $2$, whereas every non-swap transition has sum $3$ or $4$), so `orbit3Counterexample` is not irreducibly quantified (`not_orbit3Counterexample_isIrreduciblyQuantified`). Equivalently, in the associated commutative semigroup $M(S, \phi)$ we have $a_0 a_2 a_3 = a_1 a_3 a_2 = a_2^3$ and $a_1^2 a_3 = a_1 (a_1 a_3) = a_1 a_2^2$, while $a_0 a_2 \ne a_1^2$, so $M(S, \phi)$ fails cancellativity: multiplying $(0, 2)$ and $(1, 1)$ by an auxiliary site in state $3$ connects them on $K_3$, but not on $K_2$.
- **Formalized resolution**: `isIrreduciblyQuantified_of_card_le_three` (`Appendix.lean`) proves that every exchangeable, separable interaction on `Fin n` with $n \le 3$ is irreducibly quantified, while `orbit3Counterexample` establishes sharpness at $n = 4$.

---

### 3. Minor Typographic Notes (`arXiv:2410.11292v1`)

- `main.tex:274` (`rem:basis`): writes "consisting of functions $\xi$ such that $\xi(*)$" for $\xi(*) = 0$ (assuming $S$ nonempty; formalized as `Interaction.consvBaseEquiv`).
- `main.tex:293` (`lem:separable-decide` proof): writes $\xi_i(s) = \xi_i(t)$ in place of $\xi_i(s) \ne \xi_i(t)$ when separating $s \ne t$.
- `main.tex:469, 491` (`lem:isom-of-vector-space`): writes $\xi \in \mathrm{Consv}^\phi(S)$ at line 469 for $\xi \in \mathrm{Map}^\phi(S, \mathbb{R})$ (matching line 473) and $\xi(a_i)$ at line 491 for $\xi(i)$ (`mapPhiEquivSemigroupHom`).
- `main.tex:513, 519` (`lem:inter-to-semig-surj`): writes $f : S \to M(S, \phi)$ at line 513 for $S^X \to \{a \in M(S, \phi) \mid \mathrm{len}(a) = |X|\}$ (with $X$ nonempty, matching line 510) and $\iota(i)$ at line 519 for $\iota(x)$ (`configElem_surjective`).
- `main.tex:685, 691` (`sec:appendix`): line 685 indexes $\xi_i$ by $i = 1, \dots, 5$, whereas the captions of Figures 1 and 2 (`not_irreq.tex`, `irrq.tex`) use $\xi_1, \dots, \xi_4$ on $S = \{0, 1, 2, 3, 4\}$ (modulo constants, setting $\xi(0) = 0$); line 691 writes $\xi(\eta')$ and $\eta \in \mathrm{Consv}^{\phi'}(S)$ for $\xi_X(\eta')$ and $\xi \in \mathrm{Consv}^{\phi'}(S)$.

## Source & Attribution

- **Title**: *Decision problem on interactions*
- **Author(s)**: Hidetada Wachi
- **Copyright**: Copyright © 2024 Hidetada Wachi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11292 (`arXiv:2410.11292v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Axioms**: Verified exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Cited external theorems — Narendran & Ó'Dúnlaing (1989), Theorem 5.8 (`thm:no`, decidability of cancellativity for finitely presented commutative semigroups) and Grillet (2001), *Commutative Semigroups*, Chapter II, Proposition 5.4 and Corollary 7.4 (`prop:embedding`) — are proved constructively from first principles rather than assumed as axioms.
- **Section 4 catalog & classification (`main.tex:673–709`)**: All 19 five-state irreducibly quantified interactions `(A)`–`(S)` of Figure 2 (`irrq.tex`) and all three non-irreducible five-state interactions `(A)`–`(C)` of Figure 1 (`not_irreq.tex`) are defined verbatim, verified against their captioned conserved-quantity bases (`deltaXi`), and proved irreducibly quantified (or refuted on `K_3`), together with the completeness theorem proving that every irreducibly quantified five-state interaction is equivalent to one of the 19 entries in `figIrreqList` (`exists_mem_figIrreqList_isEquivalent`), the `(D)` vs `(D')` equivalence separation (`exists_equivalent_irreq_and_not_irreq`), and Remark 4.3 (`|S| ≤ 3` classification and `|S| = 4` counterexample; see `## Formalization Notes`).

## Module Overview & Source Correspondence

| Module | Contents & Source Correspondence (`arXiv:2410.11292v1`) |
|:--- |:--- |
| `Interaction.lean` | `Interaction` (`def:interaction`), `IsSwapSymmetric`, `swapClosure`, `IsExchangeable` (`def:interaction`), `IsConserved`, `mapPhi`, `consvPhi` (`def:conserved-quantity`), `consvBaseEquiv` (`rem:basis`), `IsSeparable` (`def:separable`), `ofArcList`, `exists_ofArcList_eq`. |
| `ConfigConnectivity.lean` | `configDigraph`, `configSum`, `IsIrreduciblyQuantified` (`def:irreq`), `IsIrreduciblyQuantified.isSeparable` and `IsIrreduciblyQuantified.isExchangeable_of_isSwapSymmetric` (`lem:irred-q-implies-exchangeable`; see `## Formalization Notes`), `configSwap_reachable_of_isExchangeable` (`lem:app-exchangeable`). |
| `ConservedBasis.lean` | Integer basis existence for `I.mapPhi` (`Interaction.exists_int_basis_mapPhi`, `rem:basis`) via rational Gauss-Jordan kernel bases. |
| `ExchangeableDecidable.lean` | Primitive-recursive breadth-first reachability on `(S × S, φ)` and `computablePred_isExchangeable` (`prop:exchangeable-is-decidable`). |
| `ListRowReduce.lean`, `SeparableDecidable.lean` | Exact rational/integer-pair Gauss-Jordan row reduction and `computablePred_isSeparable` (`lem:separable-decide`). |
| `NonSwapCounterexample.lean` | Three-state interaction `nonSwapIrreqFinThree` proving that without site-swap symmetry an irreducibly quantified interaction need not be exchangeable (`## Formalization Notes`). |
| `Semigroup.lean` | `IsPowerCancellative`, `isPowerCancellative_iff_envelopingGroup_torsionFree` (Grillet II, Prop. 5.4), `prop_embedding` (`prop:embedding`, Grillet II, Cor. 7.4), `interactionSemigroup` and `interactionLen`, `commutative_interactionSemigroup_iff` (`lem:commuatative-and-exchangeable`), `mapPhiEquivSemigroupHom` (`lem:isom-of-vector-space`), `configElem_surjective` (`lem:inter-to-semig-surj`), `configDigraph_toWCC_eq_iff_configElem_eq` (`lem:path-and-equation`), `isIrreduciblyQuantified_iff_cancel_and_powerCancel` (`thm:ccpcs-is-irred-q-intor`, `thm:ccpcs-is-irred-q`). |
| `BinomialSemigroup.lean`, `BinomialCertificates.lean`, `BinomialBuchberger.lean` | Pure-binomial ideal bridge (`commPresentedSemigroup`), Buchberger and `optionLex` colon-ideal witness verifiers, and `computablePred_isCancelMul_commPresentedSemigroup` (`thm:no`, Narendran & Ó'Dúnlaing 1989, Theorem 5.8). |
| `TorsionFreeDecidable.lean` | Enveloping-group presentation `envelopingGroupEquivQuotient` (`G(M) ≅ ℤ^n / im(A)`), rectangular Smith normal form torsion-freeness criterion `quotient_range_torsionFree_iff_forall_eq_one`, and `computablePred_envelopingGroup_torsionFree`. |
| `Decidability.lean` | `interactionSemigroupMulEquivCommPresented`, `isIrreduciblyQuantified_iff_of_isSwapSymmetric`, `ofArcList_swapArcs`, and the unconditional main theorem `computablePred_isIrreduciblyQuantified` (`thm:decidable-intro`, `thm:decidable`) plus `exists_computable_decide_isIrreduciblyQuantified`. |
| `Appendix.lean`, `InteractionDIrreq.lean` | `Interaction.IsEquivalent` and induced linear isomorphisms (`mapPhiLinearEquiv`, `consvPhiLinearEquiv`), `interactionD` (`subfig:ireq-d`) and `interactionDMod` with `interactionD_isIrreduciblyQuantified` and `exists_equivalent_irreq_and_not_irreq`, `interactionNotIrreqA/B/C` (`fig:not-irreq`), `isIrreduciblyQuantified_of_card_le_three` (`|S| ≤ 3`), and `orbit3Counterexample` (`|S| = 4`, `## Formalization Notes`). |
| `FigIrreqDefs.lean`, `FigIrreqBases.lean`, `FigIrreqProofs.lean` | All 19 five-state interactions `interactionA`–`interactionS` (`fig:irreq`, `irrq.tex`) assembled in `figIrreqList`, exact conserved-quantity basis verification (`deltaXi`, `captionBasis*`, `*_consvPhiBasis`) for all 19 Figure 2 and 3 Figure 1 diagrams, and `forall_mem_figIrreqList_isIrreduciblyQuantified`. |
| `FinFiveClassification.lean` | Non-irreducibility of any `Fin 5` interaction equivalent to `interactionNotIrreqA/B/C`, 22-orbit separable classification (`exists_mem_catalog22_isEquivalent`), and completeness of the Figure 2 catalog (`exists_mem_figIrreqList_isEquivalent`). |

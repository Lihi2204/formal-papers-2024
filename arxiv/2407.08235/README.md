# Zero-Set Intersection Graph On $C_+(X)$ (`arXiv:2407.08235v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Soumi Basu and Bedanta Bose, *Zero-Set Intersection Graph on $C_+(X)$* (`arXiv:2407.08235v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Zero-Set Intersection Graph On C+(X)*
- **Author(s)**: Soumi Basu, Bedanta Bose
- **Copyright**: Copyright © 2024 Soumi Basu, Bedanta Bose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08235 (`arXiv:2407.08235v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage

- **Completeness**: Formalizes all compiled mathematical results in `main.tex` (`arXiv:2407.08235v1`, Sections 2–4, including the Section 2 cited preliminaries from Vechtomov–Mikhalev–Sidorov and Ray, the Section 3 clique and neighbourhood results, the Section 4 extension and five-way equivalence theorem together with the TikZ pentagon, the concluding $C_-(X)$ $\Gamma$-semiring remark, and the final seven-way equivalence theorem (Theorem 4.13)) with zero `sorry`s.
- **Statement clarifications and repairs**: Four compiled-source statement discrepancies are documented below under `## Formalization Notes`, with verified counterexamples on canonical spaces ($\mathbb{R}$, $\mathrm{Fin}\,3$, $\mathrm{Fin}\,2$) and repaired theorems proved in `Papers/arxiv-2407.08235/Errata.lean` and the main paper modules.

## Module Structure

### Reusable Mathematical Infrastructure (`PaperLib/`)

- `PaperLib/Topology/ContinuousMap/NonnegSemiring.lean`: Semiring structure on `C(X, ℝ≥0)`, difference generation `C(X, ℝ) = C_+(X) - C_+(X)`, Vechtomov ideal correspondence, Stone–Čech maximal ideals, Gelfand property, and Ray's realcompact semiring rigidity theorem.
- `PaperLib/Algebra/Semiring/GammaSemiring.lean`: Commutative binary $\Gamma$-semirings, `NegSubsemiring R` of a subsemiring inside a commutative ring, and equivalence between semiring isomorphisms of $R_+$ and $\Gamma$-semiring isomorphisms of $-R_+$.
- `PaperLib/Topology/ContinuousMap/ZeroSetGraph/Basic.lean`: Prime cliques in simple graphs, zero-set intersection graphs $\Gamma(C(X))$ and $\Gamma(C_+(X))$, graph invariants, ideal/clique correspondences, Stone–Čech germ prime cliques, and closed neighbourhood characterization of zero-set inclusion.
- `PaperLib/Topology/ContinuousMap/ZeroSetGraph/Rigidity.lean`: Poset of nonempty zero sets, induced Stone–Čech homeomorphism, Bose–Das realcompact rigidity for $\Gamma(C(X))$, and concrete realcompact witness/separation results.

### Paper Modules (`Papers/arxiv-2407.08235/`)

| Source Section (`main.tex`) | Lean Module | Main Content |
| :--- | :--- | :--- |
| Sections 2, 3, 3.1 (lines 89–271) | `Papers/arxiv-2407.08235/PreliminariesAndCliques.lean` | $C_+(X)$ preliminaries, graph invariants ($\mathrm{connected}$, $\mathrm{triangulated}$, $\mathrm{diam}=2$, $\mathrm{girth}=3$), maximal cliques, $\beta\mathbb{N}$ counterexamples, ideal containment, union-of-intersections representation |
| Sections 3.2, 3.3 (lines 277–389) | `Papers/arxiv-2407.08235/PrimeCliquesAndNeighbourhood.lean` | Prime ideals and prime cliques, square-closed restriction, repaired $O^+_{M'}$ construction and $\mathrm{Fin}\,3$ witness, neighbourhood characterization, simpliciality, prime-clique common neighbourhood |
| Section 4 (lines 394–543) | `Papers/arxiv-2407.08235/GraphIsomorphism.lean` | Semiring/$\Gamma(C(X))$-induced graph isomorphisms, Jordan splitting, $\bar{\varphi}$ extension, arbitrary-space $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y)) \iff \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$, five-way realcompact equivalence |
| Section 4 Remark & Final Theorem (lines 549–566) | `Papers/arxiv-2407.08235/GammaSemiringEquivalence.lean` | $\Gamma$-semiring structure on $C_-(X)$, $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_-(X))$, $C_+(X) \simeq+* C_+(Y) \iff C_-(X) \simeq_\Gamma C_-(Y)$, seven-way realcompact equivalence, concrete $\mathbb{R}$ and $[0,1]$ witnesses |
| Counterexamples & repairs | `Papers/arxiv-2407.08235/Errata.lean` | Formalized counterexamples and repaired statements for the four compiled-source discrepancies documented below |
| Umbrella export | `Papers/arxiv-2407.08235.lean` | Public re-export of all paper modules |

## Formalization Notes

While formalizing `main.tex` (`arXiv:2407.08235v1`), four compiled statements required sharpening or hypothesis clarification. Each is backed by a verified counterexample on a canonical space ($\mathbb{R}$, $\mathrm{Fin}\,3$, or $\mathrm{Fin}\,2$) satisfying all standing hypotheses (`T35Space`, `IsRealcompactSpace`, `Nonempty`, `Nontrivial`), together with the repaired theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv-2407.08235/Errata.lean` and the downstream modules.

1. **Properness required for ideal-to-clique inclusion (Theorem 3.3 (1), `main.tex:184`, `arXiv:2407.08235v1`)**:
   - Section 2 (`main.tex:106–108`) defines an ideal of a semiring without requiring properness, and Theorem 3.3 (1) (`main.tex:184`) states that every ideal in $C_+(X)$ is a clique in $\mathcal{N}'(X)$. However, the improper ideal $\top = C_+(X)$ contains the unit $1 \notin \mathcal{N}'(X)$, and even its nonunit vertex subset fails to be a clique whenever $X$ is a nontrivial Tychonoff space (since $\mathrm{diam}(\Gamma(C_+(X))) = 2$).
   - **Verified counterexample**: `Papers.arxiv_2407_08235.erratum_clique_obs_top_not_clique` on $X = \mathbb{R}$, using $f_0(x) = \max(x, 0)$ and $g_0(x) = \max(1 - x, 0)$.
   - **Repaired theorem**: `Papers.arxiv_2407_08235.isClique_nnrealIdealVertices` (under the properness hypothesis `I ≠ ⊤`, the vertex set `{u : {f : C(X, ℝ≥0) // ¬ IsUnit f} | u.1 ∈ I}` is a clique in $\Gamma(C_+(X))$).

2. **Prime-clique restriction from $\Gamma(C(X))$ to $\Gamma(C_+(X))$ (Theorem 3.14, `main.tex:300–306`, `arXiv:2407.08235v1`)**:
   - Theorem 3.14 states that if $P$ is a prime clique of $\Gamma(C(X))$, then $P \cap C_+(X)$ is a prime clique of $\Gamma(C_+(X))$. Nonunit vertices $f, g \in \Gamma(C_+(X)) \setminus (P \cap C_+(X))$ adjacent to every element of $P \cap C_+(X)$ need not be adjacent to elements of $P \setminus C_+(X)$, so an additional hypothesis linking $P$ to $P \cap C_+(X)$ (such as zero-set domination by $P \cap C_+(X)$, or in particular closure under $u \mapsto u^2$) is needed.
   - **Verified counterexample**: `Papers.arxiv_2407_08235.erratum_prime_clique_inter_not_prime_clique` on $X = \mathrm{Fin}\,3$, where $P = \{(0, 0, 1), (0, -1, -1)\}$ is a prime clique of $\Gamma(C(\mathrm{Fin}\,3))$ whose restriction $\{(0, 0, 1)\}$ to $\Gamma(C_+(\mathrm{Fin}\,3))$ fails to be a prime clique (witnessed by $(1, 0, 1)$ and $(0, 1, 1)$).
   - **Repaired theorems**: `Papers.arxiv_2407_08235.isPrimeClique_preimage_nnrealToRealGraphEmb_of_zeroSet_dom` and `Papers.arxiv_2407_08235.isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed`.

3. **Maximal vs. proper ideals in the construction of $O^+_{M'}$ (Theorem 3.16, `main.tex:318–326`, `arXiv:2407.08235v1`)**:
   - Lines 318–322 define $O_M = \bigcup_{N \in \mathcal{A}} \bigcap_{M^p \in \mathcal{N}'} O^p$ and $O^+_{M'} = O_M \cap C_+(X)$, where $\mathcal{A}$ is the family of *maximal* ideals of $C(X)$ contained in a maximal clique $M$, and Theorem 3.16 asserts that $O^+_{M'}$ is a prime clique in $\Gamma(C_+(X))$ for every maximal clique $M'$. A non-ideal maximal clique $M$ need not contain any maximal ideal of $C(X)$, in which case $\mathcal{A} = \emptyset$ and $O^+_{M'} = \emptyset$, which is not a prime clique whenever $\Gamma(C_+(X))$ has two non-adjacent vertices.
   - **Verified counterexample**: `Papers.arxiv_2407_08235.erratum_literal_OMPlus_empty_not_prime_clique` on $X = \mathrm{Fin}\,3$, showing `Papers.arxiv_2407_08235.literalOMPlus M = ∅` for the non-ideal maximal clique $M'$ of nonunits vanishing on $\{0, 1\}$, $\{1, 2\}$, or $\{0, 2\}$.
   - **Repaired construction and theorem**: `Papers.arxiv_2407_08235.nonnegPrimeCliqueOfMaximal` and `Papers.arxiv_2407_08235.isPrimeClique_nonnegPrimeCliqueOfMaximal`, taking the family of all *proper* ideals $N \neq \top$ contained in $M$ (consistent with Theorem 3.10, which guarantees a nonzero proper ideal inside every maximal clique).

4. **Non-ideal claim for $O^+_{M'}$ (Example 3.17, `main.tex:334–338`, `arXiv:2407.08235v1`)**:
   - Example 3.17 (following Theorem 3.16) states without qualification that for a maximal clique $M'$ in $\mathcal{N}'(X)$, $O^+_{M'}$ is not an ideal of $C_+(X)$. When $M'$ is itself the nonunit vertex set of a maximal ideal (maximal as a clique by Theorem 3.7), $O^+_{M'} = M'$ is an ideal.
   - **Verified counterexample**: `Papers.arxiv_2407_08235.erratum_OMPlus_is_ideal_fin_two` on $X = \mathrm{Fin}\,2$, where both `Papers.arxiv_2407_08235.literalOMPlus` and `Papers.arxiv_2407_08235.nonnegPrimeCliqueOfMaximal` agree with the maximal ideal `Papers.arxiv_2407_08235.finTwoEvalZeroIdeal`.
   - **Repaired existential theorems**: `Papers.arxiv_2407_08235.exists_maximal_isClique_nonnegPrimeCliqueOfMaximal_not_ideal_fin_three` and `Papers.arxiv_2407_08235.repaired_exists_nonnegPrimeCliqueOfMaximal_not_ideal` on $X = \mathrm{Fin}\,3$.

- **Routine conventions**: Section 3 invariants (items (i)–(iv)) and Theorem 3.4 (non-maximality of $\Gamma(C_+(X))$-maximal cliques inside $\Gamma(C(X))$) carry the standing nondegeneracy hypotheses `[Nonempty X]` (for connectedness) and `[T35Space X] [Nontrivial X]` (for triangulation, $\mathrm{diam} = 2$, $\mathrm{girth} = 3$, and non-maximality inside $\Gamma(C(X))$). In the proof of Lemma 4.5 (ii) (`main.tex:449, 457, 459`), the text writes $\phi(f^-)$ where $\phi(-f^-)$ is intended (matching the definition of $\bar{\varphi}$ on line 443); the formalization uses `-f⁻` (`Papers.arxiv_2407_08235.negPartNegNonunit f`).

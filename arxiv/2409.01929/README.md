# Formalization of `arXiv:2409.01929`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ján Mináč, Tung T. Nguyen, and Nguyễn Duy Tân, *"On the gcd-graphs over polynomial rings"* (`arXiv:2409.01929v2`, Canadian Journal of Mathematics, 2025, DOI `10.4153/s0008414x25101673`).

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and concrete examples in the compiled source (`main.tex`) are formalized and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved assumptions. Three minor statement discrepancies in the compiled source (Proposition 3.6, Theorem 4.3, and Proposition 5.6) are accompanied by formally verified counterexamples and adjusted formulations preserving all downstream results; see `## Formalization Notes`.

The formalization reuses canonical shared carriers from `Mathlib` and `PaperLib` (`SimpleGraph`, `SimpleGraph.circulantGraph`, `SimpleGraph.IsBipartite`, `SimpleGraph.adjMatrix`, `SimpleGraph.tensorProd`, `SimpleGraph.lexProd`, `SimpleGraph.IsModule`, `SimpleGraph.IsPrimeGraph`, `SimpleGraph.IsPerfect`, `SimpleGraph.IsIntegral`, `SimpleGraph.unitaryCayley`, `SimpleGraph.unitaryCayleyGraph`, and `SimpleGraph.icgGraph`), and exports all results via `Papers/arxiv_2409_01929.lean` inside `namespace Papers.arxiv_2409_01929`.

## Module Map

| Module | Paper Coverage |
|---|---|
| `Papers/arxiv_2409_01929/Defs.lean` | Core definitions (`PolyQuot`, `polyGcd`, `monicDivisors`, `properMonicDivisors`, `gcdGenSet`, `gcdGraph`, `polyOmega`, `polyRad`, `polyMoebius`, `polyTotient`), CRT ring isomorphism, regularity (Section 1), Lemma 3.5, Remark 3.11, and Lemma 5.4. |
| `Papers/arxiv_2409_01929/Connectedness.lean` | Section 3: Lemma 3.1, Theorem 3.2, Proposition 3.3, Corollary 3.4, Proposition 3.6 (counterexample + adjusted formulation), Corollary 3.7, Theorem 3.8, Remark 3.9, and Examples 1.4 and 3.10. |
| `Papers/arxiv_2409_01929/Bipartite.lean` | Section 4: Lemma 4.1, Corollary 4.2, Theorem 4.3 (counterexample + adjusted formulation), Theorem 4.4, and Remark 4.5 (bipartiteness of integer gcd-graphs). |
| `Papers/arxiv_2409_01929/Prime.lean` | Section 5: Proposition 5.1, Proposition 5.2 (including the maximal-module subgroup lemma), Lemma 5.3, Theorem 5.5 (module criterion and wreath-product decomposition), Proposition 5.6 (counterexample + adjusted formulation), and Corollary 5.7. |
| `Papers/arxiv_2409_01929/SymmetricAlgebra.lean` | Section 6.1: Proposition 6.1, Definition 6.2, Example 6.3, Lemma 6.4, Proposition 6.5, Corollary 6.6, Proposition 6.7, Corollary 6.8, Proposition 6.9, and Proposition 6.10. |
| `Papers/arxiv_2409_01929/RamanujanSum.lean` | Section 6.2: Definition 6.11 (`polyRamanujanSum`), Lemma 6.14, Proposition 6.15, and Theorem 6.16 (Möbius-totient evaluation and integrality). |
| `Papers/arxiv_2409_01929/Spectrum.lean` | Section 6.3 & Theorem 1.1: Proposition 6.17, Lemma 6.18, Theorem 6.19 (explicit eigenvalues and integrality of `gcdGraph f D`), Example 6.20 (characteristic polynomials of Examples 1.4 and 3.10), Proposition 6.21, Remark 6.22, and Theorem 1.1 (So's theorem over `ℤ/nℤ`). |
| `Papers/arxiv_2409_01929/PerfectBasic.lean` | Section 7 foundations: perfectness of bipartite graphs, non-perfectness of odd cycles (`≥ 5`), perfectness of `K_a × K_b` and its complement, non-perfectness of `K_3 × K_3 × K_3`, and Corollary 7.1 (perfect unitary Cayley graphs over `ℤ/nℤ`). |
| `Papers/arxiv_2409_01929/Perfect.lean` | Section 7: Corollary 7.2 (perfect unitary Cayley graphs over `𝔽_q[x]/(f)`), Proposition 7.3, Proposition 7.4, Proposition 7.5, and Remark 7.7(1). |
| `Papers/arxiv_2409_01929/InducedSubgraphs.lean` | Section 8: Lemma 8.1, Erdős–Evans theorem over `ℤ/nℤ`, Proposition 8.2, Corollary 8.3, the clique-number upper bound, and Proposition 8.4 (base-field extension universality). |
| `Papers/arxiv_2409_01929.lean` | Top-level umbrella re-exporting all modules above. |

## Formalization Notes

Source: Ján Mináč, Tung T. Nguyen, and Nguyễn Duy Tân, *"On the gcd-graphs over polynomial rings"* (`arXiv:2409.01929v2`, Canadian Journal of Mathematics, 2025, DOI `10.4153/s0008414x25101673`), compiled from `main.tex`.

Each entry below documents a minor discrepancy in a compiled statement of `main.tex`, together with a formally verified counterexample (proved under standard Lean axioms) and a sharp amended statement that preserves all downstream proofs.

---

### 1. Proposition 3.6 (`main.tex:423-427`, `arXiv:2409.01929v2`)

**Compiled statement.** For a divisor $g \mid f$ and the canonical projection $\Phi_{f,g}\colon \mathbb{F}_q[x]/(f) \to \mathbb{F}_q[x]/(g)$ with $\overline{D} = \{\gcd(f_i, g) : 1 \le i \le k\}$, the paper asserts $\Phi_{f,g}(S_D) \subseteq S_{\overline{D}}$ and concludes that $\Phi_{f,g}\colon G_f(D) \to G_g(\overline{D})$ is a graph morphism (Definition 2.4, preserving adjacency).

**Discrepancy.** While $\Phi_{f,g}(S_D) \subseteq S_{\overline{D}}$ holds unconditionally, whenever some $d \in D$ satisfies $g \mid d$, adjacent vertices $u, v \in \mathbb{F}_q[x]/(f)$ with $\gcd(u - v, f) = d$ satisfy $\Phi_{f,g}(u) = \Phi_{f,g}(v)$. Since $G_g(\overline{D})$ is loopless (Definition 1.3), $(\Phi_{f,g}(u), \Phi_{f,g}(v))$ is not an edge of $G_g(\overline{D})$.

**Formal counterexample.** `Papers.arxiv_2409_01929.prop_projection_morphism_counterexample` (`Papers/arxiv_2409_01929/Connectedness.lean`): over $\mathbb{F}_2[x]$, take $f = x^2$, $g = x$, and $D = \{x\}$ (a proper monic divisor of $f$). Then $0$ and $x$ are adjacent in $G_{x^2}(\{x\})$, whereas $\Phi_{x^2,x}(0) = \Phi_{x^2,x}(x) = 0$ are not adjacent in $G_x(\{x\})$.

**Repair and downstream impact.**
- `Papers.arxiv_2409_01929.projMap_image_gcdGenSet_subset`: $\Phi_{f,g}(S_D) \subseteq S_{\overline{D}}$ holds unconditionally.
- `Papers.arxiv_2409_01929.projMap_adj_or_eq`: for every edge $(u,v)$ of $G_f(D)$, either $\Phi_{f,g}(u) = \Phi_{f,g}(v)$ or $(\Phi_{f,g}(u), \Phi_{f,g}(v))$ is an edge of $G_g(\overline{D})$.
- `Papers.arxiv_2409_01929.projMap_hom_iff` and `projMapHom`: $\Phi_{f,g}\colon G_f(D) \to G_g(\overline{D})$ is a graph homomorphism if and only if $g \nmid d$ for all $d \in D$.
- Downstream Corollary 3.7 (`reachable_projMap_of_reachable` and `connected_projDivisors_of_connected`) holds unconditionally via `projMap_adj_or_eq`.

---

### 2. Theorem 4.3 (`main.tex:560-562`, `arXiv:2409.01929v2`)

**Compiled statement.** For $f \in \mathbb{F}_2[x]$ with $\gcd(x(x+1), f) \notin \{1, x(x+1)\}$, the theorem states that $G_f(D)$ is bipartite if and only if $\gcd(x(x+1), f) \nmid f_i$ for all $1 \le i \le k$, without assuming connectedness of $G_f(D)$.

**Discrepancy.** The proof invokes Lemma 4.1, which requires $G_f(D)$ to be connected (as explicitly hypothesized in the neighboring Theorem 4.4). Without connectedness, the "only if" direction fails: a disconnected gcd-graph can be bipartite even when $\gcd(x(x+1), f)$ divides an element of $D$.

**Formal counterexample.** `Papers.arxiv_2409_01929.thm_bipartite_partial_counterexample` (`Papers/arxiv_2409_01929/Bipartite.lean`): over $\mathbb{F}_2[x]$, take $f = x^2$ and $D = \{x\}$. Then $\gcd(x(x+1), f) = x \notin \{1, x(x+1)\}$ and $x \mid x \in D$, yet $G_{x^2}(\{x\}) \cong K_2 \sqcup K_2$ is bipartite (partitioned by the coefficient of $x$).

**Repair and downstream impact.**
- `Papers.arxiv_2409_01929.isBipartite_of_not_dvd_partial`: the "if" direction holds unconditionally (without connectedness).
- `Papers.arxiv_2409_01929.isBipartite_iff_of_card_two_partial_dvd`: adding the hypothesis `(hconn : (gcdGraph f D).Connected)` yields the full equivalence, matching the proof's use of Lemma 4.1.

---

### 3. Proposition 5.6 (`main.tex:700-712`, `arXiv:2409.01929v2`)

**Compiled statement.** Inheriting $g \mid f$ and $I = (g) \subseteq \mathbb{F}_q[x]/(f)$ from Theorem 5.5, with $f_i \nmid f_j$ for all $i \neq j$ and $\gcd(f_1, \dots, f_k) = 1$, Proposition 5.6 states that $I$ is a homogeneous set in $G_f(D)$ if and only if (1) $f_i \mid g$ for all $i$ and (2) $\mathrm{rad}(g/f_i) = \mathrm{rad}(f/f_i)$ for all $i$, and concludes that if $f$ is squarefree then $f = g$.

**Discrepancy.** The statement omits the requirement $g \neq 1$ (equivalently, that $I$ be a proper ideal of $\mathbb{F}_q[x]/(f)$). When $g = 1$, $I = \mathbb{F}_q[x]/(f)$ is trivially a homogeneous set (module) of $G_f(D)$, whereas $D_1 = \{f_i \in D : g \nmid f_i\} = \emptyset$, so the proof's claim "$D_1 \neq \emptyset$" fails; in fact $f_i \nmid 1$ whenever $\deg(f_i) \ge 1$, and $f \neq g$ even for squarefree $f$.

**Formal counterexample.** `Papers.arxiv_2409_01929.prop_sufficient_condition_prime_counterexample` (`Papers/arxiv_2409_01929/Prime.lean`): over $\mathbb{F}_3[x]$, take $f = x(x+1)$ (monic, squarefree), $D = \{x, x+1\}$ (antichain with $\gcd(D) = 1$, and $G_f(D)$ connected and anti-connected), and $g = 1$. Then $I = (1)$ is a homogeneous set in $G_f(D)$, yet $x \nmid 1$ and $f \neq 1$.

**Repair and downstream impact.**
- `Papers.arxiv_2409_01929.ideal_isModule_iff_of_antichain` and `eq_of_ideal_isModule_of_squarefree`: adding the hypothesis `hg1 : g ≠ 1` makes $D_1$ nonempty (since $\gcd(D) = 1$) and validates both the equivalence and the squarefree conclusion $g = f$.
- Downstream Corollary 5.7 (`isPrimeGraph_of_squarefree_antichain`) holds unconditionally as stated, because non-primeness via Proposition 5.2 yields a nontrivial proper ideal ($g \neq 1$ and $g \neq f$).

## Source & Attribution

- **Title**: *On the gcd-graphs over polynomial rings*
- **Author(s)**: Ján Mináč, Tung T. Nguyen, Nguyễn Duy Tân
- **Copyright**: Copyright © 2025 Ján Mináč, Tung T. Nguyen, Nguyễn Duy Tân (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01929v2 (`arXiv:2409.01929v2`); DOI: https://doi.org/10.4153/s0008414x25101673; Canadian Journal of Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

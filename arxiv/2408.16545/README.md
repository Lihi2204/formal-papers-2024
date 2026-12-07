# On Neighborhoods in the Enhanced Power Graph Associated with a Finite Group (`arXiv:2408.16545`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark L. Lewis and Carmine Monetta, *On neighborhoods in the enhanced power graph associated with a finite group* (`arXiv:2408.16545`).

## Scope

Every compiled definition, lemma, proposition, theorem, and remark in `main.tex` is formalized in `Papers/arxiv_2408_16545/` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All results are stated on canonical group-theoretic carriers (`Group.enhancedPowerGraph`, `IsPGroup`, `Monoid.exponent`, `IsCyclic`, `DihedralGroup`, `QuaternionGroup`, `ModularMaximalCyclicGroup`, `SemidihedralGroup`, and `Subgroup.IsElemAbelian`). Two local mathematical discrepancies in `main.tex` (a sign discrepancy in the connected-component remark at line 141 and an understated vertex choice in the semidihedral step of Proposition 2.7 at line 235) are documented in `## Formalization Notes` with formal counterexample theorems and proved adjusted formulations; all downstream propositions and main theorems hold unconditionally as stated.

## Module Overview

- `Papers/arxiv_2408_16545.lean`: top-level export module re-exporting all four submodules.
- `Papers/arxiv_2408_16545/Defs.lean`: closed cyclic neighborhoods $I_{\mathcal{C}}(x)$ (`cyclicNeighborhood`), deleted cyclic graph $\Delta(G)$ (`cyclicGraph`), maximum closed neighborhood size $n_G$ (`maxCyclicNeighborhoodSize`), the bounds $\exp(G) \le n_G \le |G|$, Lemma 2.1, the amended identity $n_G = |\Upsilon| + 1$, and a counterexample on $C_3$ refuting $n_G = |\Upsilon| - 1$.
- `Papers/arxiv_2408_16545/Abelian.lean`: Lemmas 2.2, 2.3, and 2.4, Proposition 2.5, and the sharpness identity $n_{C_{p^2} \times C_p} = p^3 - p^2 + p$.
- `Papers/arxiv_2408_16545/Families.lean`: Theorem 2.6 (with part (iii) proved for all $\alpha \ge 3$, covering order $16$ as well as $\alpha > 3$), exponent and $n_G$ computations/bounds for $D_{2^{\alpha+1}}$, $Q_{2^{\alpha+1}}$, $M_{p^{\alpha+1}}$, and $S_{2^{\alpha+1}}$, and a counterexample on $S_{16}$ to the intermediate step $|I_{\mathcal{C}}(yx)| > \exp(G)$.
- `Papers/arxiv_2408_16545/Main.lean`: Proposition 2.7, Theorem 1.1, Proposition 1.2, and non-vacuity witness theorems on intended finite $p$-groups ($D_8$, $C_9 \times C_3$, and $M_{27}$).

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2408_16545.*`) | Module |
| --- | --- | --- |
| §1 (L97–100): $I_{\mathcal{C}}(x)$, $n_G$, $\exp(G) \le n_G \le \|G\|$ | `cyclicNeighborhood`, `maxCyclicNeighborhoodSize`, `exponent_le_maxCyclicNeighborhoodSize_le_natCard` | `Defs.lean` |
| Theorem 1.1 (L103–105) | `maxCyclicNeighborhoodSize_eq_exponent_iff` | `Main.lean` |
| Proposition 1.2 (L109–111) | `le_maxCyclicNeighborhoodSize_of_exponent_lt` | `Main.lean` |
| §1 Sharpness remark (L113): $C_{p^2} \times C_p$ | `maxCyclicNeighborhoodSize_prod_prime_sq_prime` | `Abelian.lean` |
| §2 (L131): $\Delta(G)$ | `cyclicGraph` | `Defs.lean` |
| Lemma 2.1 (L133–135) | `exists_orderOf_eq_prime_ncard_cyclicNeighborhood_eq_max` | `Defs.lean` |
| §2 Remark (L141): $n_G = \|\Upsilon\| + 1$ (repair & counterexample) | `maxCyclicNeighborhoodSize_eq_ncard_connectedComponent_add_one`, `counterexample_remark_connectedComponent_sub_one` | `Defs.lean` |
| Lemma 2.2 (L147–149) | `maxCyclicNeighborhoodSize_eq_natCard_of_isCyclic`, `maxCyclicNeighborhoodSize_eq_exponent_of_isCyclic` | `Abelian.lean` |
| Lemma 2.3 (L157–159) | `maxCyclicNeighborhoodSize_eq_prime_of_exponent_eq_prime` | `Abelian.lean` |
| Lemma 2.4 (L169–171) | `le_maxCyclicNeighborhoodSize_of_not_isCyclic_abelian`, `exponent_lt_maxCyclicNeighborhoodSize_of_not_isCyclic_abelian` | `Abelian.lean` |
| Proposition 2.5 (L185–187) | `maxCyclicNeighborhoodSize_eq_exponent_iff_of_abelian` | `Abelian.lean` |
| Theorem 2.6 (L212–220) | `classification_nonabelian_cyclic_maximal` | `Families.lean` |
| Proposition 2.7 (L224–226) | `maxCyclicNeighborhoodSize_eq_exponent_iff_of_cyclic_maximal` | `Main.lean` |
| §2.2 Semidihedral step (L235, counterexample & repair) | `counterexample_semidihedral_yx_neighborhood`, `maxCyclicNeighborhoodSize_semidihedralGroup` | `Families.lean` |

### Clarifications on Minor Source Conventions

- Following the paper's definition of $n_G$ as the maximum of $|I_{\mathcal{C}}(x)|$ over $x \in G \setminus \{1\}$, theorems quantifying over general finite $p$-groups assume `[Nontrivial G]` so the index set $G \setminus \{1\}$ is nonempty (for Proposition 1.2 and Proposition 2.7, nontriviality follows automatically from $n_G > \exp(G)$ and $|G| = p^{\alpha+1}$ respectively).
- In `classification_nonabelian_cyclic_maximal`, part (iii) of Theorem 2.6 is proved for all $\alpha \ge 3$ (strictly strengthening the paper's $\alpha > 3$ to include order $16$), and the formalization uses the canonical group types `QuaternionGroup (2 ^ (α - 1))` and `SemidihedralGroup (α - 3)` (addressing typographical slips in the informal presentation displays at `main.tex:204,207`).
- In `Main.lean`, Proposition 2.7 handles all four nonabelian families from Theorem 2.6 (including `QuaternionGroup`, which is implicit in the paper's proof prose), and Theorem 1.1 and Proposition 1.2 are proved directly without external computer algebra (including the $|G| = 16$ case noted via GAP in `main.tex:243`).

## Formalization Notes

Source: Mark L. Lewis and Carmine Monetta, *On neighborhoods in the enhanced power graph associated with a finite group* (`arXiv:2408.16545v1`, `main.tex`).

Both discrepancies below are local and repairable; every main proposition and theorem of the paper (Proposition 2.5, Proposition 2.7, Theorem 1.1, and Proposition 1.2) holds as stated and is proved in full under standard Lean axioms.

### 1. Sign discrepancy in the connected-component size remark (`main.tex:141`)

- **Compiled claim**: Immediately after Lemma 2.1 (`main.tex:141`), the paper writes:
  > By Lemma 2.1 and Lemma 2.2 of [CLSTU], one can easily see that $n_G = |\Upsilon| - 1$, where $\Upsilon$ is a connected component of $\Delta(G)$ containing a vertex of degree $n_G$.
- **Note**: By definition (`main.tex:93,97`), $I_{\mathcal{C}}(z)$ is the *closed* neighborhood of $z$ in the enhanced power graph $\Gamma_{\mathcal{C}}(G)$ on $G$, which includes both $z$ and the identity $1 \in G$. By contrast (`main.tex:131`), the deleted cyclic graph $\Delta(G)$ has vertex set $G \setminus \{1\}$, so its connected component $\Upsilon$ containing an element $z$ of order $p$ consists of all nontrivial elements $y \in G \setminus \{1\}$ with $z \in \langle y \rangle$. Consequently $I_{\mathcal{C}}(z) = \Upsilon \cup \{1\}$ with $1 \notin \Upsilon$, giving $n_G = |\Upsilon| + 1$ rather than $|\Upsilon| - 1$.
- **Formal counterexample**: `Papers.arxiv_2408_16545.counterexample_remark_connectedComponent_sub_one` (`Papers/arxiv_2408_16545/Defs.lean`), proved under standard Lean axioms on $G = C_3 = \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ with $z = 1 \pmod 3$: $z$ has order $3$, attains $|I_{\mathcal{C}}(z)| = n_G = 3$, lies in a connected component $\Upsilon$ of $\Delta(C_3)$ of size $|\Upsilon| = 2$, and satisfies $n_G = 3 \ne 1 = |\Upsilon| - 1$.
- **Formalization**: `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_eq_ncard_connectedComponent_add_one` (`Papers/arxiv_2408_16545/Defs.lean`), proving $n_G = |\Upsilon| + 1$ for any element $z$ of order $p$ attaining $n_G$ in a finite $p$-group $G$.

### 2. Understated vertex in the semidihedral case of Proposition 2.7 (`main.tex:235`)

- **Compiled claim**: In the proof of Proposition 2.7 (`main.tex:234-235`), for $p = 2$ and $G \simeq S_{2^{\alpha+1}}$, the paper writes:
  > Then $(yx)^2 = x^{2^{\alpha-1}}$ and $|I_{\mathcal{C}}(yx)| > \exp(G)$.
- **Note**: In the semidihedral group $S_{2^{\alpha+1}}$ ($\alpha \ge 3$), the element $yx$ has order $4$ and generates a maximal cyclic subgroup of order $4$ (no element of order $8$ or higher has $yx$ as a power, since every element outside $\langle x \rangle$ has order $2$ or $4$). Therefore $I_{\mathcal{C}}(yx) = \langle yx \rangle$ has cardinality $4 < 2^{\alpha} = \exp(S_{2^{\alpha+1}})$. The element whose closed cyclic neighborhood exceeds $\exp(G)$ is instead the central involution $(yx)^2 = x^{2^{\alpha-1}}$, which is adjacent to all elements of $\langle x \rangle$ and all $2^{\alpha-1}$ elements of order $4$ in $S_{2^{\alpha+1}} \setminus \langle x \rangle$, giving $|I_{\mathcal{C}}((yx)^2)| = 2^{\alpha+1} - 2^{\alpha} + 2^{\alpha-1} > 2^{\alpha} = \exp(S_{2^{\alpha+1}})$.
- **Formal counterexample**: `Papers.arxiv_2408_16545.counterexample_semidihedral_yx_neighborhood` (`Papers/arxiv_2408_16545/Families.lean`), proved under standard Lean axioms on $S_{16} = \mathrm{SemidihedralGroup}\ 0$: $(yx)^2 = x^4$, $o(yx) = 4$, $|I_{\mathcal{C}}(yx)| = 4 < 8 = \exp(S_{16})$, whereas $|I_{\mathcal{C}}((yx)^2)| = 12 > 8$.
- **Formalization**: `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_semidihedralGroup` and `Papers.arxiv_2408_16545.exponent_lt_maxCyclicNeighborhoodSize_semidihedralGroup` (`Papers/arxiv_2408_16545/Families.lean`), proving $n_{S_{2^{\alpha+1}}} = 2^{\alpha+1} - 2^{\alpha} + 2^{\alpha-1} > \exp(S_{2^{\alpha+1}})$ for every $\alpha \ge 3$ and completing Proposition 2.7.

## Source & Attribution

- **Title**: *On neighborhoods in the enhanced power graph associated with a finite group*
- **Author(s)**: Mark L. Lewis, Carmine Monetta
- **Copyright**: Copyright © 2024 Mark L. Lewis, Carmine Monetta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16545 (`arXiv:2408.16545v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

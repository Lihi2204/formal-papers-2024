# On the Enumeration of Permutations Avoiding Chains of Patterns

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Robin D. P. Zhou and Yongchun Zang, *"On the enumeration of permutations avoiding chains of patterns"* (`arXiv:2405.03268v1`).

## Formalization Notes

All new lemmas, recurrences, and main enumeration theorems proved by Robin D. P. Zhou and Yongchun Zang in `arXiv:2405.03268v1` hold as stated. Below we record one minor boundary-hypothesis omission in a cited background theorem restated in Section 2.

### 1. Omitted length bound $n \ge 2$ in Theorem 2.2

- **Source location**: `main.tex`, Section 2, Theorem 2.2 (, lines 241–248), `arXiv:2405.03268v1` (citing M. Bóna and R. Smith, *Pattern avoidance in permutations and their squares*, Discrete Math. 342(11) (2019), 3194–3200, Theorem 3.1).
- **Note**: Theorem 2.2 states, without an explicit lower bound on the permutation length $n$ (whereas the paper works with permutations of $[n]$ for $n \ge 1$, e.g. Conjecture 1.1 on line 154 and line 406):
  > For any permutation $\pi$ ending in $1$, the following two statements are equivalent:
  > (A) The permutation $\pi$ is strongly $312$-avoiding.
  > (B) The permutation $\pi$ has form $\pi = (k+1)(k+2)\cdots n\,k(k-1)(k-2)\cdots 1$ where $\lceil \frac{n}{2} \rceil \le k \le n - 1$.

  In Bóna and Smith's original characterization, the upper bound $k \le n - 1$ reflects that the increasing prefix $(k+1)\cdots n$ of entries greater than $k$ is non-empty, which implicitly requires $n \ge 2$ (so that a permutation ending in $1$ also contains $n > 1$ ahead of the final position). At $n = 1$, the unique permutation $\pi = 1 \in \mathcal{S}_1$ ends in $1$ and satisfies (A) (both $\pi$ and $\pi^2$ have length $1 < 3$ and therefore avoid $312$), whereas the integer interval $\lceil \frac{1}{2} \rceil \le k \le 1 - 1$ ($1 \le k \le 0$) in (B) is empty.
- **Impact on downstream results**: None. Theorem 2.2 is invoked solely in the proof of Lemma 2.3 (, line 269), which explicitly assumes $n \ge 3$.
- **Lean counterexample and amended statements** (`Papers/arxiv_2405_03268/Chain231.lean`):
  - `Papers.arxiv_2405_03268.bona_smith_one_counterexample`: verifies on `Equiv.Perm (Fin 1)` that the identity permutation `1` ends in the minimum element `0` and satisfies `StronglyAvoids 1 PatternPerm.perm312`, while no `k : ℕ` (nor `k : ℤ`) satisfies `⌈1 / 2⌉ ≤ k ≤ 1 - 1`.
  - `Papers.arxiv_2405_03268.bona_smith_stronglyAvoids_perm312_iff`: proves the exact equivalence between (A) and (B) for all $n \ge 2$ (`2 ≤ n`).
  - `Papers.arxiv_2405_03268.bona_smith_stronglyAvoids_perm312_iff_of_one_le`: proves the uniform extension valid for all $n \ge 1$ (`1 ≤ n`), replacing the upper bound $n - 1$ by $\max(1, n - 1)$ so that $k = 1$ (empty increasing prefix) is included when $n = 1$.

## Source & Attribution

- **Title**: *On the enumeration of permutations avoiding chains of patterns*
- **Author(s)**: Robin D. P. Zhou, Yongchun Zang
- **Copyright**: Copyright © 2024 Robin D. P. Zhou, Yongchun Zang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03268 (`arXiv:2405.03268v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, background characterization, intermediate lemma, recurrence, and main enumeration theorem in `arXiv:2405.03268v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems, custom axioms, or unproved hypotheses are used.

The paper resolves two enumeration conjectures posed by K. Archer and A. Geary (*Powers of permutations that avoid chains of patterns*, `arXiv:2312.14351v1`) for permutations $\pi \in \mathcal{S}_n$ modeled on `Equiv.Perm (Fin n)`:

1. **Enumeration of $\mathcal{S}_n(231, 1432 : 231)$ (Conjecture 1.1)**: For all $n \ge 1$, the number of permutations avoiding both $231$ and $1432$ whose square avoids $231$ is
   $$|\mathcal{S}_n(231, 1432 : 231)| = L_{n+1} - \left\lceil \frac{n}{2} \right\rceil - 1,$$
   where $L_m$ (`Nat.lucas m`) is the companion Lucas sequence ($L_0 = 2, L_1 = 1, L_2 = 3, L_{m+2} = L_m + L_{m+1}$).
2. **Enumeration of $\mathcal{S}_n(213, 312 : \overline{213})$ (Conjecture 1.2)**: For all $n \ge 2$, the number of unimodal permutations (those avoiding both $213$ and $312$) whose square avoids the consecutive pattern $\overline{213}$ is
   $$|\mathcal{S}_n(213, 312 : \overline{213})| = 2^{n-2} + n - 1.$$

All paper-specific declarations reside in `namespace Papers.arxiv_2405_03268`. See `## Formalization Notes` for a minor $n = 1$ boundary-hypothesis note on the cited characterization of Bóna and Smith (Theorem 2.2), which does not affect any of the paper's new lemmas or main results.

## Section-to-Module Mapping

| Paper section | Lean module | Contents |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv_2405_03268.lean`](Papers/arxiv_2405_03268/) | Re-exports all paper modules |
| Section 1 & Section 2 | [`Papers/arxiv_2405_03268/Defs.lean`](Papers/arxiv_2405_03268/Defs.lean) | Strong avoidance (`StronglyAvoids`), consecutive pattern avoidance (`AvoidsConsecutive`), single-pattern and general chain avoidance (`AvoidsSingleChain`, `AvoidsChain`, `chainAvoidingFinset`), target finsets `chain231And1432To231` and `chain213And312ToConsec213`, permutation direct sums (`permDirectSum`, `permDirectSumCast`, `(σ ⊕ τ)^2 = σ^2 ⊕ τ^2`), pattern-avoidance transfer, and introductory examples |
| Section 2 & Conjecture 1.1 | [`Papers/arxiv_2405_03268/Chain231.lean`](Papers/arxiv_2405_03268/Chain231.lean) | Boundary dichotomy (Lemma 2.1), partition into $\mathcal{P}_n^1, \mathcal{P}_n^2, \mathcal{P}_n^3$, proof of Bóna–Smith Theorem 3.1 (Theorem 2.2), characterizations and counts of $\mathcal{P}_n^1, \mathcal{P}_n^2, \mathcal{P}_n^3$ (Lemmas 2.3–2.5), recurrence, and Lucas closed form (`card_chain231And1432To231`) |
| Section 3 & Conjecture 1.2 | [`Papers/arxiv_2405_03268/Chain213.lean`](Papers/arxiv_2405_03268/Chain213.lean) | Unimodality of $\mathcal{S}_n(213, 312)$ (`IsUnimodalFin`), partition into $\mathcal{Q}_n^1, \mathcal{Q}_n^2$, direct-sum bijection for $\mathcal{Q}_n^1$ (Lemma 3.1), peak localization of consecutive $\overline{213}$ in $\pi^2$ (Lemma 3.2), classification of $\mathcal{Q}_n^2$ (Lemma 3.3), computable subset bijection `sigmaTopTwoTauOneEquiv`, recurrence, and closed form (`card_chain213And312ToConsec213`) |

## Key Formalized Statements

- `Papers.arxiv_2405_03268.first_eq_max_or_last_eq_max_or_penult_last_of_mem_chain231` — Lemma 2.1
- `Papers.arxiv_2405_03268.bona_smith_stronglyAvoids_perm312_iff` — Theorem 2.2 (, $n \ge 2$)
- `Papers.arxiv_2405_03268.mem_P1Finset_iff`, `card_P1Finset_eq_ceil` — Lemma 2.3
- `Papers.arxiv_2405_03268.permDirectSum_sq`, `permDirectSumCast_sq` — Equation (2.1)
- `Papers.arxiv_2405_03268.mem_P2Finset_iff`, `card_P2Finset` — Lemma 2.4
- `Papers.arxiv_2405_03268.mem_P3Finset_iff`, `card_P3Finset` — Lemma 2.5
- `Papers.arxiv_2405_03268.card_chain231And1432To231` — Conjecture 1.1
- `Papers.arxiv_2405_03268.avoidsPattern_perm213_and_perm312_iff_isUnimodalFin` — Unimodality of $\mathcal{S}_n(213, 312)$
- `Papers.arxiv_2405_03268.mem_Q1Finset_iff`, `card_Q1Finset` — Lemma 3.1
- `Papers.arxiv_2405_03268.eq_max_of_hasConsecutivePatternAt_sq_perm213` — Lemma 3.2
- `Papers.arxiv_2405_03268.mem_Q2Finset_iff`, `Q2Finset_eq`, `sigmaTopTwoTauOneEquiv`, `card_Q2Finset` — Lemma 3.3 and subset enumeration
- `Papers.arxiv_2405_03268.card_chain213And312ToConsec213` — Conjecture 1.2

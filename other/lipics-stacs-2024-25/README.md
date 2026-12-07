# Depth-3 Circuit Lower Bounds for $k$-OV (`lipics-stacs-2024-25`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.STACS.2024.25`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Depth-3 Circuit Lower Bounds for $k$-OV** (`lipics-stacs-2024-25`, LIPIcs STACS 2024).

## Source & Attribution

- **Title**: *Depth-3 Circuit Lower Bounds for $k$-OV*
- **Author(s)**: Tameem Choudhury, Karteek Sreenivasaiah
- **Copyright**: Copyright © Tameem Choudhury and Karteek Sreenivasaiah (retained under CC BY 4.0).
- **Source**: `lipics-stacs-2024-25`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.25; LIPIcs STACS 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- `CslibFrontier.Logics.Propositional.CNF` / `DNF`: `Cslib.Logic.PL.Literal`, `Clause`, `CNF`, `Term`, `DNF`, `eval`, `Term.negate`.
- `CslibFrontier.Computability.Circuit.Boolean.AltFormula`: `Cslib.Circuits.Boolean.AltFormula`, `eval`, `size`.
- `CslibFrontier.Algorithms.Lean.Matroid.Intersection.Konig`: `Cslib.Algorithms.Lean.Matroid.exists_maxMatching_separatorCover` (Proposition 10).

## Module Overview & Result Coverage

| Paper Result | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definitions 4–5 ($k$-OV, $k$-Int) | `kOV`, `kInt`, `twoOV`, `twoInt` | `Prelims.lean` |
| Definitions 6–7 (Monotone, Unate, $\mathcal{C}_t^\pm$) | `IsMonotone`, `IsUnate`, `IsPosUnateBounded`, `IsNegUnateBounded` | `Prelims.lean` |
| Definitions 8–9, 14 (Maxterm, $t$-limit, Co-disjoint) | `IsMaximalZeroInput`, `IsTLimit`, `IsUpperTLimit`, `IsCoDisjoint` | `Prelims.lean` |
| Definition 26 (Iterated Intersection $S_{n,d}$) | `iteratedInt` | `Prelims.lean` |
| Proposition 10 (Kőnig's theorem) | `konig_bipartite_matching_vertexCover` | `Prelims.lean` |
| Lemma 24 (Upper $t$-limit fools $\mathrm{OR} \circ \mathcal{C}_t^+$) | `eval_eq_false_of_isPosUnateBounded_of_isUpperTLimit`, `AndOrGenCircuit.evalMiddle_eq_false_of_isUpperTLimit`, `AndOrAndCircuit.evalMiddle_eq_false_of_isUpperTLimit` | `Prelims.lean` |
| Lemma 20 (Disjoint edges or high-degree vertex) | `exists_disjoint_or_high_degree` | `Hypergraph.lean` |
| Lemma 21 ($k$-partite hypergraph sunflower lemma) | `exists_bipartite_sunflower`, `exists_kPartite_sunflower`, `exists_kPartite_sunflower_xor` | `Hypergraph.lean` |
| Definition 11 (Permutation-maxterms $\mathcal{N}_{\mathcal{P}}^{n,k,d}$) | `OrderedPartition`, `mkMaxterm`, `permMaxterms`, `mkMaxterm_isMaximalZeroInput`, `card_permMaxterms` | `LowerBound.lean` |
| Lemmas 15–16 (Support graph & co-disjointness) | `supportGraph_tuple_eq_of_share`, `supportGraph_tuple_coDisjoint_of_ne`, `pairwise_coDisjoint_of_disjoint_support` | `LowerBound.lean` |
| Lemma 23 (Upper $t$-limit in permutation-maxterms) | `exists_upperTLimit_of_permMaxterms` | `LowerBound.lean` |
| Theorem 25 ($\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{C}_t^+$ / $\mathrm{AND}$ lower bound for $k$-Int) | `andOrGen_kInt_lowerBound`, `andOrGen_kInt_lowerBound_real`, `andOrAnd_kInt_lowerBound` | `LowerBound.lean` |
| Theorem 17 & Corollary 18 ($2\text{-Int}$ / $2\text{-OV}$ warm-up) | `andOrGen_twoInt_lowerBound`, `orAndOr_twoOV_lowerBound` | `LowerBound.lean` |
| Theorem 1 ($\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ lower bound for $k$-OV) | `orAndOr_kOV_lowerBound`, `orAndOr_kOV_lowerBound_real`, `cnfList_kOV_lowerBound` | `LowerBound.lean` |
| Theorem 2 ($\mathrm{OR} \circ \mathrm{AND} \circ \mathcal{C}_t^-$ lower bound for $k$-OV) | `orAndGen_kOV_lowerBound`, `orAndGen_kOV_lowerBound_real` | `LowerBound.lean` |
| Proposition 27 (Unconditional HJP bound for $S_{n,d}$) | `orAndOr_iteratedInt_hjp_lowerBound`, `orAndOr_iteratedInt_hjp_lowerBound_sharp`, `altFormula_iteratedInt_hjp_lowerBound` | `ExponentialBound.lean` |
| Theorem 28 ($\Sigma_3$ bound for $2\text{-Int}_{n,d}$) | `twoIntToIteratedIntProj`, `twoInt_evalProj_eq_iteratedInt`, `orAndOr_twoInt_exp_lowerBound` | `ExponentialBound.lean` |
| Theorem 3 ($\Pi_3$ exponential bound for $2$-OV & $k$-OV) | `andOrAnd_twoOV_exp_lowerBound`, `andOrAnd_twoOV_two_pow_n_lowerBound`, `andOrAnd_kOV_two_pow_n_lowerBound` | `ExponentialBound.lean` |
| Section 5 & Equations (1)–(3) (General upper bound) | `kIntUpperCircuit`, `kIntUpperCircuit_fanIns`, `kOVUpperCircuit`, `kOVUpperCircuit_fanIns`, `kOVUpperCircuit_eq3` | `UpperBound.lean` |
| Joint Non-Vacuity Witnesses | `witness_lower_upper_kOV`, `witness_exp_lower_twoOV` | `UpperBound.lean` |

## Formalization Notes

- **Definition 9 ($t$-limit):** The paper writes $\forall S \subseteq [m], |S| = t$ for $t$-limits and upper $t$-limits. When $t$ exceeds the ambient dimension $m = |V|$, quantifying over subsets of exact cardinality $t$ would be vacuously true and would break Lemma 24. We formalize `IsTLimit` and `IsUpperTLimit` using `T.card ≤ t` and prove `isUpperTLimit_iff_card_eq` showing that the two formulations are equivalent whenever $t \le |V|$.
- **Lemma 20 ($m \ge 1, k \ge 2$):** The statement requires both a non-empty edge set ($m \ge 1$, `E.Nonempty`) and $k \ge 2$; we record explicit counterexample witnesses `lemma20_counterexample_empty` ($m = 0$) and `lemma20_counterexample_k_one` ($k = 1, t = 2, m = 2$).
- **Lemma 21 ($t \ge 1$):** Mutually exclusive dichotomy between "all edges share a vertex in part $i$" and "all edges are pairwise distinct in part $i$" holds when $|S| \ge 2$, which is guaranteed by $t \ge 1$ (`IsKPartiteSunflower.xor_of_two_le_card`, `exists_kPartite_sunflower_xor`).
- **Theorem 25 ($k \ge 2$ vs. $k = 1$):** Sections 3.1–3.2 operate under the standing assumption $2 \le k \le d$, under which the factor-$2$ lower bound $2 n^k \le s t^k$ holds unconditionally (`andOrGen_kInt_lowerBound`). For $k = 1$ and $d \ge 1$, we prove the sharp bound $n \le s t$ (`andOrGen_oneInt_lowerBound`) together with the boundary witness `theorem25_counterexample_k_one` ($k = 1, d = 1, n = 1, t = 1$, $s = 1 < 2$).
- **Proposition 27 & Theorem 28:** Proposition 27 (`orAndOr_iteratedInt_hjp_lowerBound`) is proved unconditionally from first principles under standard Lean axioms, and its sharp $(\ell - 1)$-denominator form (`orAndOr_iteratedInt_hjp_lowerBound_sharp`) yields the exact bound $\min\{2^\ell, (d / (n\ell))^n\}$ of Theorem 28 without floor loss. For $d \ge 2 n^2$ (taking $\ell = n$), Theorem 3 yields the explicit bound $2^n \le \text{size}$ (`andOrAnd_twoOV_two_pow_n_lowerBound`, `andOrAnd_kOV_two_pow_n_lowerBound`).

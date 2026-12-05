# Almost Envy-free Allocation of Indivisible Goods: A Tale of Two Valuations (`arXiv:2407.05139`)

Lean 4 formalization of the compiled definitions, lemmas, observations, and theorems in
*Almost Envy-free Allocation of Indivisible Goods: A Tale of Two Valuations* (`arXiv:2407.05139`)
by Alireza Kaviani, Masoud Seddighin, and AmirMohammad Shahrezaei.

## Source & Attribution

- **Title**: *Almost Envy-free Allocation of Indivisible Goods: A Tale of Two Valuations*
- **Author(s)**: Alireza Kaviani, Masoud Seddighin, AmirMohammad Shahrezaei
- **Copyright**: Copyright © 2024 Alireza Kaviani, Masoud Seddighin, AmirMohammad Shahrezaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05139 (`arXiv:2407.05139`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` (`IsComplete`, `allocatedGoods`,
  disjointness API)
- `Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation` (`IsEFX`, `mono`)
- `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation` (`weight`, `bundleVal`,
  `toMonotoneValuation`)
- `TauCeti.Data.Multiset.Sort` (`Multiset.sort_add`, `Multiset.sort_cons` for the source-potential
  lemma `\label{lem:phi}`)
- `Mathlib` (`Finset.all_card_le_biUnion_card_iff_exists_injective` for Hall's marriage theorem in
  Lemma `\label{lem:bfa}`, `Equiv.Perm.SameCycle` for cycle decomposition in Lemma `\label{lem:cycle}`
  and Rule 4, `Finite.wellFounded_of_trans_of_irrefl` for termination of `PQRAX`)

## Module Overview

All declarations live inside `namespace Papers.arxiv_2407_05139` and are exported by
`Papers/arxiv_2407_05139.lean`:

| Module | Contents |
| --- | --- |
| `Defs.lean` | `(p, q)`-bounded valuations (`IsPQBounded`), restricted additive valuations (`RestrictedAdditive`), `EFX`/`EF2X`/`α-EFX`/`α-EF2X`, basic feasible allocations, envy-weight graph `G_A`, LP `\eqref{lp1}`, `rank`, `rankPath`, `root`, and `virtualValue`. |
| `BasicTheory.lean` | Section 2 results (`lem:bfa`, `upper-bound-no-cycle`, `rank-upper-bound`, `obs:rankpath`, `lem:11`, `lem:12`) and Section 4 warmup (`Property51`, `warmupPotential`, envy-cycle resolution). |
| `EnvyElimination.lean` | Section 5 envy-elimination procedure (`Property2`, `sourcePotential`, Lemma `\label{lem:2}`), Appendix Lemma `\label{lem:phi}`, and Section 6 definitions (`nashSocialWelfare`, `PropQ1`). |
| `RestrictedP2Core.lean` | Section 7 (`sec:8`) pair-relevance `p2RelevantPair`, Properties `\ref{prop42}`–`\ref{prop43}`, potential `pqraxPotential`, Observations `\label{obs41}` & `\label{path-virtual}`, Lemma `\label{lem:prop43}`, and Update Rule 1 (`graph-unchanged`, `lem:U81`). |
| `RestrictedP2Rule2.lean` | Section 7 Update Rule 2: path-shifting operation (`shiftAlongPath`), counterexample to the literal Rule 2 wording (`rule2_literal_counterexample`), sharp ordering repair (`exists_rule2_ordered_pair`), and repaired Lemma `\label{lem:U82}` (`rule2_preserves_invariants`). |
| `RestrictedP2Rules34.lean` | Section 7 Update Rules 3 and 4: `remGoods`, `applyRule3`, Lemmas `\label{lem:U83}` & `\label{no-se-1}`, Lemma `\label{lem:cycle}` (`posEnvyGraph_disjoint_cycles`), `cyclePerm`/`applyRule4`, and Lemmas `\label{lem:U84}` & `\label{no-se-2}`. |
| `RestrictedP2Main.lean` | Section 7 Final Step (`pqraxInv_finalStep`), `PQRAXInv` progress & termination, Theorem `\label{thm8}` (`pqrax_isComplete_and_isEFX` and unconditional `exists_complete_efx_of_restrictedAdditive_two_bounded`), and non-degenerate 3-agent, 4-good witness (`restrictedAdditive_two_bounded_witness`). |

## Formalized Results Correspondence

| Paper Reference (`main.tex`, `arXiv:2407.05139`) | Lean Declaration (`Papers.arxiv_2407_05139.*`) |
| --- | --- |
| Def. `\label{def1}` (`main.tex:310`), `(p, q)`-bounded | `IsPQBounded`, `isPQBounded_iff_filter_card` |
| Restricted additive valuations (`main.tex:305`) | `RestrictedAdditive` |
| Def. `\label{weighted-envy-def}` (`main.tex:354`) | `envyWeight`, `IsBetaEnvyEdge`, `IsPosEnvyEdge` |
| Basic feasible allocation & Lemma `\label{lem:bfa}` (`main.tex:367-374`) | `IsBasicFeasibleAllocation`, `exists_basicFeasibleAllocation`, `bfa_zero_val_reduction` |
| Defs. `\label{def:rank}`, LP `\eqref{lp1}` (`main.tex:378-412`) | `LP1FeasibleOn`, `rankOn`, `rankPathOn`, `rootOn`, `virtualValueOn`, `IsVirtuallyEFX` |
| Lemma `\label{upper-bound-no-cycle}` (`main.tex:415-422`) | `noCycleWeightGtOneOn_of_lp1FeasibleOn`, `noCycleWeightGtOne_of_lp1Feasible` |
| Lemma `\label{rank-upper-bound}` (`main.tex:425-435`) | `rankOn_le_of_lp1FeasibleOn`, `rank_le_of_lp1Feasible` |
| Observation `\label{obs:rankpath}` (`main.tex:437-439`) | `rankPathOn_edge_mul_eq`, `rankPath_edge_mul_eq` |
| Lemma `\label{lem:11}` (`main.tex:444-463`) | `restrictedAdditive_noCycleWeightGtOneOn`, `restrictedAdditive_noCycleWeightGtOne` |
| Lemma `\label{lem:12}` (`main.tex:465-471`) | `restrictedAdditive_envyEdge_val_eq_inherentVal` |
| Section 4 warmup (`\label{prop:51}`, `main.tex:535-550`) | `Property51`, `warmupPotential`, `resolveEnvyCycle_preserves_property51_and_increases_potential` |
| Section 5 (`\label{prop:2}`, Lemma `\label{lem:2}`, `main.tex:561-601`) | `Property2`, `sourcePotential`, `envyEliminate_spec`, `lem_envyElimination_sqrt2` |
| Section 6 definitions (`\label{q1-no-greater-1-cycle}`–`\label{q1-relevant}`, `main.tex:614-621`) | `nashSocialWelfare`, `PropQ1` |
| Properties `\label{prop42}`, `\label{prop43}` (`main.tex:640-644`) | `Property42`, `Property43` |
| Observation `\label{obs41}` (`main.tex:653-667`) | `virtualValueOn_eq_inherentVal_rootOn` |
| Observation `\label{path-virtual}` (`main.tex:669-680`) | `virtualValueOn_le_of_posReachable`, `virtualValueOn_le_inherentVal_of_posReachable` |
| Lemma `\label{lem:prop43}` (`main.tex:682-695`) | `property43_of_self_bound` |
| Observation `\label{graph-unchanged}` (`main.tex:703-705`) | `rule1_posEnvyEdge_iff` |
| Lemma `\label{lem:U81}` (`main.tex:707-743`) | `rule1_preserves_invariants` |
| Update Rule 2 literal disproof & Lemma `\label{lem:U82}` (`main.tex:747-756`) | `rule2_literal_counterexample`, `exists_rule2_ordered_pair`, `rule2_preserves_invariants` |
| Lemma `\label{lem:U83}` (`main.tex:763-770`) | `rule3_preserves_invariants` |
| Lemma `\label{no-se-1}` (`main.tex:772-805`) | `rule3_no_strong_envy` |
| Lemma `\label{lem:cycle}` (`main.tex:811-816`) | `posEnvyGraph_disjoint_cycles` |
| Lemma `\label{lem:U84}` (`main.tex:821-849`) | `rule4_preserves_invariants` |
| Lemma `\label{no-se-2}` (`main.tex:852-890`) | `rule4_no_strong_envy` |
| Final Step & Theorem `\label{thm8}` (`main.tex:893-901`) | `pqraxInv_finalStep`, `pqrax_isComplete_and_isEFX`, `exists_complete_efx_of_restrictedAdditive_two_bounded` |
| Appendix Lemma `\label{lem:phi}` (`main.tex:915-976`) | `sourcePotential_lt_of_unique_source` |

## Formalization Notes

1. **Update Rule 2 pair-ordering condition (`main.tex:747-751`, `arXiv:2407.05139`):**
   As stated literally in `main.tex:747`, Update Rule 2 fixes an arbitrary agent $i \in N$ for
   which some $j$ satisfies $\widehat{v}_i(\chi) < v(\chi_0[i, j])$, selects $j$ minimizing
   $\widehat{v}_j(\chi)$, and allocates to $i$ a minimal subset $T \subseteq \chi_0[i, j]$ with
   $v(T) > \widehat{v}_i(\chi)$. When $\widehat{v}_i(\chi) > \widehat{v}_j(\chi)$, assigning $T$
   to $i$ can create a new positive envy edge $j \to i$ that lowers $\widehat{v}_i$ below its
   previous value and breaks both Property `\ref{prop43}` and `EFX`. The theorem
   `Papers.arxiv_2407_05139.rule2_literal_counterexample` constructs an explicit 2-agent, 5-good
   restricted additive $(2, \infty)$-bounded instance with inherent values $(100, 40, 39, 39, 39)$
   and a positive-value basic feasible allocation where Update Rule 1 is inapplicable, $j = 1$
   uniquely minimizes $\widehat{v}_j(\chi)$ for $i = 0$, and the literal Rule 2 update drops
   $\widehat{v}_0$ from $100$ to $40$ while violating Property `\ref{prop43}` and `EFX`.

   **Sharp repair:** Require $\widehat{v}_i(\chi) \le \widehat{v}_j(\chi)$ (equivalently, choose
   $(i, j)$ minimizing $\widehat{v}_i(\chi)$ among applicable pairs). Because
   $\chi_0[i, j] = \chi_0[j, i]$, the applicability predicate `Rule2Applicable` is unchanged
   (`Papers.arxiv_2407_05139.exists_rule2_ordered_pair`), Lemma `\label{lem:U82}` holds in full
   (`Papers.arxiv_2407_05139.rule2_preserves_invariants`), and all downstream results in
   Section 7—including Lemmas `\label{no-se-1}`, and Theorem `\label{thm8}`—go
   through without modification.

2. **Update Rule 4 cycle-shift indexing (`main.tex:819`, `arXiv:2407.05139`):**
   In the second branch of Update Rule 4 (when agent $i$ selects $\chi_{j_1}$ along the cycle
   $i \to j_1 \to j_2 \to \dots \to j_k \to i$), `main.tex:819` writes
   "for every $2 \le \ell < k$, we give $\chi_{\ell+1}$ to agent $j_\ell$ and give $\chi_i$ to
   agent $j_k$." The intended shift rotates every agent along the cycle, giving $\chi_{j_{\ell+1}}$
   to $j_\ell$ for all $1 \le \ell < k$ (including $j_1$, and handling $k = 1$ where $j_1 = j_k$
   receives $\chi_i$). Our formalization expresses this rotation uniformly via
   `permuteBundles A (cyclePerm σ i)`, verifying Lemmas `\label{lem:U84}` and `\label{no-se-2}`
   and Theorem `\label{thm8}`.

3. **Compiled source scope (`main.tex`):**
   In the arXiv source file `main.tex` (986 lines), the external `\input{src/...}` lines inside
   Sections 4 (`sec:7`), 5 (`sec:5`), 6 (`sec:eh`), and the second half of the Appendix are
   commented out and not included in the staged archive. Every compiled definition, observation,
   lemma, and theorem present in `main.tex`—Sections 2, 4, 5, and 6, the entire Section 7
   culminating in Theorem `\label{thm8}`, and Appendix Lemma `\label{lem:phi}`—is formalized.

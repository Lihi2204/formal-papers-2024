# Constructions of Turán Systems That Are Tight Up to a Multiplicative Constant (`arxiv-2406.07443`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of:

> Oleg Pikhurko, *Constructions of Turán systems that are tight up to a multiplicative constant*, `main.tex` (arXiv:2406.07443).

## Source & Attribution

- **Title**: *Constructions of Turán systems that are tight up to a multiplicative constant*
- **Author(s)**: Oleg Pikhurko
- **Copyright**: Copyright © 2025 Oleg Pikhurko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07443 (`arXiv:2406.07443v3`); DOI: https://doi.org/10.1016/j.aim.2025.110148; Advances in Mathematics (Rank #18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

An $r$-uniform hypergraph $H$ on $n$ vertices is a **Turán $(n, s, r)$-system** if every $s$-subset of vertices contains at least one hyperedge of $H$. Writing $T(n, s, r)$ for the minimum edge count among all Turán $(n, s, r)$-systems and $t(s, r) = \lim_{n \to \infty} T(n, s, r) / \binom{n}{r} = 1 - \pi(K_s^{(r)})$ for the asymptotic covering density, de Caen (1983) proved the general lower bound $t(s, r) \ge 1 / \binom{s - 1}{r - 1}$ — in particular $t(r + 1, r) \ge 1 / r$ — and conjectured that $r \cdot t(r + 1, r) \to \infty$ as $r \to \infty$.

Pikhurko disproves de Caen's conjecture by combining an order-based deterministic right-extension recursion on $[n]$ with a binomial random $(k - R)$-uniform prefix hypergraph and first-moment probabilistic selection:

1. **Explicit unconditional bound (`\label{th:main}`, part 1, via `\label{lm:main}`)**:
   For all $n, r \in \mathbb{N}$, $T(n, r + 1, r) \le \frac{6.239}{r + 1} \binom{n}{r}$, whence $t(r + 1, r) \le \frac{6.239}{r + 1}$ and $r \cdot t(r + 1, r) \not\to \infty$.
2. **General fixed-$R$ asymptotic construction (`\label{th:New}`, via `\label{lm:General}`)**:
   For every $R \ge 1$, letting $c_0 = c_0(R)$ denote the largest real root of $\mathrm{e}^c = (c + 1)^{R + 1}$ and $\mu(R) = \left(\frac{c_0 + 1}{c_0}\right)^R (c_0 + 1)$, there exists $D > 0$ such that
   $$t(r + R, r) \le \frac{\mu(R) + D / \ln(r + 3)}{\binom{r + R}{R}} \quad \text{for all } r,$$
   matching Sidorenko's lower bound up to a multiplicative constant depending only on $R$.
3. **Asymptotic $R = 1$ bound (`\label{th:main}`, part 2)**:
   Since $2.512 < c_0(1) < 2.513$ gives $\mu(1) < 4.911$, there exists $r_0 \ge 1$ such that $T(n, r + 1, r) \le \frac{4.911}{r + 1} \binom{n}{r}$ for all $r \ge r_0$ and all $n \in \mathbb{N}$.
4. **Large-$R$ asymptotics**:
   For all $R \ge 3$, $R \ln R + R \ln \ln R < c_0(R)$, and for all sufficiently large $R$,
   $$\limsup_{r \to \infty} t(r + R, r) \binom{r + R}{R} \le \mu(R) < R \ln R + 3 R \ln \ln R.$$

## Architecture & Module Summary

All hypergraphs are modeled directly on canonical `TauCeti.UniformHypergraph r V` carriers (`PaperLib.Combinatorics.Hypergraph.TuranDensity`), with paper-specific declarations placed in `namespace Papers.arxiv_2406_07443` and reusable hypergraph covering foundations in `PaperLib.Combinatorics.Hypergraph.CoveringSystem*`.

| Component | Module | Scope |
|:--- |:--- |:--- |
| `PaperLib` | `PaperLib.Combinatorics.Hypergraph.CoveringSystem` | `IsTuranSystem`, 5-way `TFAE` complementation duality, `turanSystemNumber`, `turanSystemDensity`, KNS monotonicity, limit convergence |
| `PaperLib` | `PaperLib.Combinatorics.Hypergraph.CoveringSystemGraph` | `primalSimpleGraph`, exact `r = 2` graph Turán formulas `t(k, 2) = 1 / (k - 1)`, elementary covering bound `1 / k.choose r ≤ t(k, r)` |
| `PaperLib` | `PaperLib.Combinatorics.Hypergraph.CoveringSystemBounds` | De Caen's (1983) lower bound `1 / (k - 1).choose (r - 1) ≤ t(k, r)`, Turán's `(4, 3)`-construction (`t(4, 3) ≤ 4 / 9`), `m`-partite bounds, `TuranConjectureFourThree` |
| `Papers` | `Papers.arxiv_2406_07443.AsymptoticRoot` | Transcendental root `cZero R`, `muOpt R`, `betaOpt R`, rational certificates `(6.239, 4.9109)`, `muOpt 1 < 4.911`, asymptotic `R ln R + O(R ln ln R)` bounds |
| `Papers` | `Papers.arxiv_2406_07443.RandomSubset` | `bernoulliWeight` complement/disjointness marginals, first-moment method, binomial random hypergraphs `toUniformHypergraphOfSubsets` |
| `Papers` | `Papers.arxiv_2406_07443.RightExtension` | `initSegment`, `rightExtendComplete`, `coverBall`, `uncoveredSubsets`, `rightExtendFamily`, fiberwise edge counts, covering recursion |
| `Papers` | `Papers.arxiv_2406_07443.MainLemma` | `\label{lm:main}`, unconditional `6.239 / (r + 1)` bound (`\label{th:main}` part 1), de Caen refutation, `T(n, 3, 2) ≤ (1 / 2) * n.choose 2` |
| `Papers` | `Papers.arxiv_2406_07443.GeneralLemma` | `\label{lm:General}` inductive construction with `D / log (r + 3)` error absorption, binomial ratio `O(1 / r)` perturbation bounds |
| `Papers` | `Papers.arxiv_2406_07443.MainTheorems` | `\label{th:New}`, `\label{th:main}` part 2 & combined form, `\label{cr:General}` with guarded `Filter.limsup`, `DeCaenConjecture` disproof, `TuranSuccAsympQuestion` |
| `Papers` | `Papers.arxiv_2406_07443` | Top-level re-export umbrella (`Papers/arxiv_2406_07443.lean`) |

## Source-to-Lean Correspondence (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Turán $(n, s, r)$-systems, $T(n, s, r)$, limit `\eqref{eq:t}` $t(s, r)$ (`lines 100–123`) | `IsTuranSystem`, `isTuranSystem_tfae`, `turanSystemNumber`, `turanSystemDensity`, `tendsto_turanSystemNumber_div_choose`, `turanSystemDensity_add_singleTuranDensity_complete` | Proved on general `UniformHypergraph r V` via KNS monotonicity and complementation duality |
| Turán's $r = 2$ theorem $t(s, 2) = \frac{1}{s - 1}$ and elementary $t(s, r) \ge \binom{s}{r}^{-1}$ (`lines 135, 163`) | `turanSystemNumber_two_eq`, `turanSystemNumber_two_eq_mul_choose_add`, `turanSystemDensity_two`, `choose_le_choose_mul_turanSystemNumber`, `inv_choose_le_turanSystemDensity` | Exact finite formulas bridged to `SimpleGraph.turanNumber` |
| Turán's $(4, 3)$-construction $t(4, 3) \le 4 / 9$ and conjecture (`lines 137–139`) | `turanSystemFourThree`, `turanSystemDensity_three_four_le`, `TuranConjectureFourThree`, `turanConjectureFourThree_iff_singleTuranDensity` | Canonical `Prop` in `CoveringSystemBounds` |
| De Caen's bound `\eqref{eq:Decaen83}` $t(s, r) \ge \binom{s - 1}{r - 1}^{-1}$ (`lines 142, 163–166`) | `deCaen_card_edges_lower_bound`, `deCaen_turanSystemNumber_lower_bound`, `deCaen_turanSystemDensity_lower_bound`, `inv_natCast_le_turanSystemDensity_succ` | Proved unconditionally by Cauchy–Schwarz / Chebyshev double counting on strong independent extensions |
| De Caen's conjecture $r \cdot t(r + 1, r) \to \infty$ (`lines 101, 103–104, 147–152`) | `DeCaenConjecture`, `not_deCaenConjecture`, `not_tendsto_mul_turanSystemDensity_succ_atTop`, `mul_turanSystemDensity_succ_bounds`, `limsup_mul_turanSystemDensity_succ_bounds` | Unconditionally disproved (`1 ≤ r * t(r + 1, r) ≤ 6.239` for all `r ≥ 1`, `limsup ≤ 4.911`) |
| Theorem 1.1 (`\label{th:main}`, `lines 157–160, 297–309, 415–416`) | `turanSystemNumber_succ_le_mainPartOne`, `turanSystemDensity_succ_le_mainPartOne`, `turanSystemNumber_succ_le_mainPartTwo`, `turanSystemDensity_succ_le_mainPartTwo`, `turanSystemNumber_main` | Generalized to all `n, r : ℕ` without requiring `n > r ≥ 1` |
| Theorem 1.2 (`\label{th:New}`, `lines 175–181, 380–412`) | `cZero`, `isGreatest_root_cZero`, `muOpt`, `betaOpt`, `exists_turanSystemDensity_add_le_muOpt`, `limsup_turanSystemDensity_add_mul_choose_le_muOpt`, `turanSystemDensity_add_asymp_new` | Includes explicit `D / log(r + 3)` quantitative bound plus `IsBoundedUnder`/`IsCoboundedUnder` guards on `Filter.limsup` |
| Corollary 1.3 (`\label{cr:General}`, `lines 186–191, 421–451`) | `natCast_mul_log_add_lt_cZero`, `eventually_cZero_bounds`, `exists_muOpt_lt`, `exists_limsup_turanSystemDensity_add_mul_choose_lt`, `turanSystemDensity_add_general_corollary` | Proves strict `< R * log R + 3 * R * log (log R)` as well as `≤` |
| Right extensions & covering balls (`lines 215–226`) | `initSegment`, `rightExtendComplete`, `coverBall`, `uncoveredSubsets`, `rightExtendFamily`, `card_edges_rightExtendFamily`, `sum_choose_max_mul_choose_above`, `isTuranSystem_rightExtendComplete_union_rightExtendFamily` | Exact fiberwise edge count and deterministic covering recursion |
| Lemma 2.1 (`\label{lm:main}`, `lines 231–292`) & `T(n, 3, 2)` remark (`line 311`) | `exists_isTuranSystem_succ_card_edges_le`, `turanSystemNumber_succ_le_of_feasible`, `turanSystemDensity_succ_le_of_feasible`, `turanSystemNumber_three_two_le` | Generalized to all `n, r : ℕ` |
| Lemma 2.2 (`\label{lm:General}`, `lines 315–375`) | `choose_add_div_floor_choose_le`, `choose_add_div_sub_floor_add_choose_le`, `inv_log_sub_floor_add_three_le`, `exists_isTuranSystem_add_card_edges_le`, `exists_turanSystemNumber_add_le`, `exists_turanSystemDensity_add_le` | Generalized to all `n, r : ℕ` with explicit logarithmic error absorption |
| Section 3 open question $t(r + 1, r) \stackrel{?}{=} (1 + o(1)) / r$ (`line 474`) | `TuranSuccAsympQuestion`, `turanSuccAsympQuestion_iff_limsup_le_one` | Equivalent to `limsup_{r → ∞} r * t(r + 1, r) ≤ 1` via de Caen's lower bound |

## Proof Notes

- **Formalization notes**: `None.` (`## Formalization Notes`). Every theorem, lemma, and corollary statement in `main.tex` holds unconditionally as stated (and generalizes naturally to all `n, r : ℕ`).
- **Proof-Step Precision Notes**:
  - In the proof of `\eqref{eq:c0}` (`main.tex:435–438`), bounding $c - (R + 1)\ln(c + 1)$ from above requires a *lower* bound on $c + 1$ rather than $c + 1 \le \mathrm{e} R \ln R$; `natCast_mul_log_add_lt_cZero` uses $R \ln R < c + 1$ for $R \ge 3$ directly.
  - In `\label{lm:General}` (`main.tex:326, 368–373`), the base-case and logarithmic-discrepancy constants are instantiated explicitly via $D \ge \max\{\binom{r_0 + R}{R} \ln(r_0 + 3), C / \delta\}$ with $\delta = (1 - \mathrm{e}^{-c} / (1 - \beta)^R) / 3$.

## Verification

- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all `PaperLib` and `Papers.arxiv_2406_07443` declarations (`0` `sorry`, `0` `megatheorem`s).
- **Linter & Static Gates**: Passes scoped `lake build --no-ansi -q`, `lake exe runLinter --no-build`, `lake exe module-system`, `lake exe axioms --module`, and repository hygiene/axiom checks.

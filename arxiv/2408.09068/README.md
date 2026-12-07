# A Rapid Algorithm for Beam Illumination Patterns and Hopping Time Plan (`arXiv:2408.09068v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the beam-hopping time plan optimization models, linear-programming relaxation lower bounds, and Decomposition by Powers of Two (`DP2`) heuristic from Angus L. Gaudry and Vicky Mak-Hau, *A Rapid Algorithm for Beam Illumination Patterns and Hopping Time Plan* (`arXiv:2408.09068v1`).

## Formalization Notes

Formalization notes, explicit domain conventions, and statement discrepancies observed against the compiled source `ijcai22.tex` (`arXiv:2408.09068v1`, dated 2024-08-16). Every substantive discrepancy below is accompanied by a compiling Lean counterexample on genuine carriers in [`Errata.lean`](Papers/arxiv_2408_09068/Errata.lean) and a sharp amended theorem under standard Lean axioms.

### 1. Proposition 1 candidate weight set (Section 3.1, Proposition 1; `ijcai22.tex` lines 309, 379–408; `arXiv:2408.09068v1`)

- **Source statement**: Section 3.1 (line 309) defines the candidate weight set as $\mathcal{H} = \{1, \ldots, \min\{W, \Omega\}\}$, where $\Omega$ is the number of distinct demands, while Proposition 1 (lines 379–408) states that the optimal value of the linear programming relaxation of Formulation 2 is $1$, setting $\hat{y}^{p,M}_b$ and $\hat{z}^{p,M}$ at weight $M = \max_{b \in \mathcal{N}} D_b$ in lines 399–406.
- **Note**: Whenever $M > \min\{W, \Omega\}$ (which holds in particular when $\Omega < M$, as on the paper's own test instances `INS1` and `INS2`), the weight $M$ does not lie in $\mathcal{H}$ and every $h \in \mathcal{H}$ satisfies $h \le \min\{W, \Omega\} < M$. On a beam $b^*$ with $D_{b^*} = M$, the demand constraint yields $M = \sum_p \sum_{h \in \mathcal{H}} h y^{p,h}_{b^*} \le \min\{W, \Omega\} \sum_p \sum_{h \in \mathcal{H}} z^{p,h}$, forcing every LP-feasible objective to be at least $M / \min\{W, \Omega\} > 1$.
- **Lean counterexample**: In [`Errata.lean`](Papers/arxiv_2408_09068/Errata.lean), using `INS1` (`ins1Graph`, `ins1Demands`, $M = 56$, $\Omega = 10$), `ins1_paperWeightSet_lp_ge` proves that every LP-feasible solution over `paperWeightSet W (distinctDemandCount ins1Demands)` has objective at least $56 / 10 = 5.6$ (so `ins1_paperWeightSet_one_not_mem` proves $1$ is unattainable for any finite pattern set `P` and any `W`), and `ins1_paperWeightSet_lp_opt_eq` proves that for `W = 56` and `P = Fin 12` the LP relaxation is feasible with minimum and infimum equal to $56 / 10 \ne 1$.
- **Formalized statement**: [`LPRelaxation.lean`](Papers/arxiv_2408_09068/LPRelaxation.lean) proves `form2_lp_opt_isLeast_one` and `form2_lp_opt_sInf_eq_one` (specialized to `sharpWeightSet M = {1, ..., M}` in `form2_lp_opt_isLeast_one_sharpWeightSet` and instantiated on `INS1` and `INS2` in `ins1_joint_prop1_witness` and `ins2_joint_prop1_and_prop2_witness` in [`MainTheorems.lean`](Papers/arxiv_2408_09068/MainTheorems.lean)) under the explicit hypotheses $M > 0$, $0 \le D_b \le M$, $\exists b,\, D_b = M$, $M \in \mathcal{H}$, $\forall h \in \mathcal{H},\, h \le M$, and $2 \le \lvert\mathcal{P}\rvert$.

### 2. Formulation 3 variable-type and natural-integrality remark (Section 3.2, Formulation 3; `ijcai22.tex` line 466; `arXiv:2408.09068v1`)

- **Source statement**: Section 3.2 (line 466) states that *"even though the $y^p_b$ and $T^p$ variables are continuous, the optimal solution is naturally integral if $D_b$ are integers for all $b \in \mathcal{N}$."*
- **Note**: First, $y^p_b \in \{0,1\}$ is binary (line 426), while $x^p_b \in \mathbb{R}_+$ and $T^p \in \mathbb{R}_+$ are the continuous variables (lines 427–428). Second, fixing the binary pattern matrix $y$ yields a linear subsystem in $(T, x)$ whose $\{0,1\}$ incidence matrix need not be totally unimodular; consequently, even when all demands $D_b$ are positive integers, Formulation 3 can attain its minimum pattern count at solutions with strictly fractional dwell times $T^p$ and allocations $x^p_b$.
- **Lean counterexample**: In [`Errata.lean`](Papers/arxiv_2408_09068/Errata.lean), for `nonIntegralThreeDemands = [2, 3, 4]` on 3 beams with `G = ⊥` and $M = 4$, `nonIntegralThree_min_patterns` proves that every feasible Formulation 3 schedule over any finite pattern set uses at least $3$ patterns, while `nonIntegralThree_halfInt_optimal` exhibits a feasible 3-pattern schedule (even with cardinality limit `Nmax = 2`) attaining objective $3$ with $T = [1/2, 3/2, 5/2]$ and every $T^p$ and active $x^p_b$ non-integral (alongside the integral optimal schedule `nonIntegralThree_integral_optimal` with $T = [2, 3, 4]$).

### 3. Formulation 3 constraint quantifier typos and Proposition 2 domain preconditions (Section 3.2, Formulation 3 & Proposition 2; `ijcai22.tex` lines 437, 447, 467–493; `arXiv:2408.09068v1`)

- **Formulation 3 quantifier typos**: In Formulation 3, the logic constraint $x^p_b \le D_b y^p_b$ (line 437) is printed with $\forall b \in \mathcal{N}$ omitting $\forall p \in \mathcal{P}$, and the cardinality constraint $\sum_{b \in \mathcal{N}} y^p_b \le N_{\max}$ (line 447) is printed with $\forall b \in \mathcal{N}$ instead of $\forall p \in \mathcal{P}$. [`Form3Defs.lean`](Papers/arxiv_2408_09068/Form3Defs.lean) formalizes both constraints with their intended quantifiers ($\forall p \in \mathcal{P},\, b \in \mathcal{N}$ and $\forall p \in \mathcal{P}$, respectively).
- **Proposition 2 preconditions**: Section 3.2 (line 467) explicitly omits the cardinality constraint from Proposition 2, and its proof (lines 471–493) implicitly uses the non-degenerate domain conditions $2 \le \lvert\mathcal{P}\rvert$ (so that $z^p \le 0.5$ can sum to $1$), $\forall b \in \mathcal{N},\, 0 \le D_b$, $\exists b \in \mathcal{N},\, 0 < D_b$ (so that the lower bound $w^* \ge 1$ holds), and $\forall b \in \mathcal{N},\, D_b \le M$. [`LPRelaxation.lean`](Papers/arxiv_2408_09068/LPRelaxation.lean) makes these exact preconditions explicit in `form3_lp_opt_isLeast_one` and `form3_lp_opt_sInf_eq_one`, and [`MainTheorems.lean`](Papers/arxiv_2408_09068/MainTheorems.lean) verifies them on `INS1` and `INS2` (`ins1_prop2_of_card_ge_two`, `ins2_prop1_and_prop2_of_card_ge_two`).

### 4. Section 4 three-BIP interference decomposition and layer index range (Section 4; `ijcai22.tex` line 535; `arXiv:2408.09068v1`)

- **Source statement**: Section 4 (line 535) states that for all $j = 1, \ldots, K$, each power-of-two layer $H^j = h_j P^j$ can be decomposed into at most three BIPs $H^{j,1}, H^{j,2}, H^{j,3}$ to eliminate neighbouring beam interference, without stating a graph-coloring hypothesis on the interference graph.
- **Note**:
  1. An arbitrary interference graph $G$ need not be 3-colorable; decomposing an arbitrary active layer into independent sets requires at least $\chi(G)$ patterns rather than $3$.
  2. Algorithm 1 (lines 520–528) outputs layers $j = 0, \ldots, K$ including $h_0 = 2^0 = 1$; writing $j = 1, \ldots, K$ omits layer $j = 0$, leaving every odd beam demand unreconstructed.
- **Lean counterexamples**: In [`Errata.lean`](Papers/arxiv_2408_09068/Errata.lean), `completeFour_not_colorable_three` shows `(⊤ : SimpleGraph (Fin 4))` ($K_4$) is not 3-colorable, and `completeFour_no_three_pattern_form3` / `completeFour_no_three_pattern_form3_card` prove that no 3-pattern Formulation 3 schedule exists on $K_4$ for positive uniform demand $D \equiv 1$; `ins1_dp2_one_to_five_ne` verifies on `INS1` that summing layers $j \in \{1, \ldots, 5\}$ for beam $b = 4$ gives $14 \ne 15 = D_4$.
- **Amended statements**: [`DP2.lean`](Papers/arxiv_2408_09068/DP2.lean) proves `sum_dp2Weight_mul_dp2Pattern` over $0 \le j < \mathrm{dp2NumBits}(D)$ (layers $0, \ldots, K$), and [`DP2Splitting.lean`](Papers/arxiv_2408_09068/DP2Splitting.lean) proves the upper-bound theorems `dp2_isForm3Feasible_of_colorable`, `dp2_isForm2CardFeasible_of_colorable` for general `G.Colorable c` and `dp2_isForm3Feasible_of_three_colorable`, `dp2_isForm2CardFeasible_of_three_colorable` under the explicit hypothesis `G.Colorable 3`.

### 5. Reported maximum demand of `INS1` (Section 5.1 line 557 & Section 5.2 line 652 vs Appendix A lines 678–681; `arXiv:2408.09068v1`)

- **Source statement**: Lines 557 and 652 state $\max D_b = 39$ for `INS1`.
- **Note**: Appendix A (lines 678–681) lists `Demands = [20, 56, 30, 28, 15, 2, 39, 10, 38, 29]`, whose actual maximum is $56$ (at beam 2, 0-indexed `b = 1`). Because $\lfloor \log_2 39 \rfloor = \lfloor \log_2 56 \rfloor = 5$, the resulting DP2 layer count of $6$ patterns is unchanged.
- **Lean witness**: `ins1_dp2MaxDemand` in [`Instance1.lean`](Papers/arxiv_2408_09068/Instance1.lean) and `ins1_maxDemand_discrepancy` in [`Errata.lean`](Papers/arxiv_2408_09068/Errata.lean) verify `dp2MaxDemand ins1Demands = 56`, `56 ≠ 39`, `ins1Demands 1 = 56`, and `Nat.log 2 39 = Nat.log 2 56`.

### 6. DP2 vs optimal pattern count on `INS2` in Settings 1 and 2 (Section 5.2 line 652 vs Section 5.1 Table 2 line 577; `arXiv:2408.09068v1`)

- **Source statement**: Line 652 states that for `INS2`, DP2 produces $8$ patterns for Settings 1 and 2, *"same as the optimal solution returned by the exact mathematical formulations."*
- **Note**: Table 2 in Section 5.1 (line 577) reports optimal objective $6$ for Formulation 3 (F3 and F3S) under Setting 2 on `INS2`, strictly below the $8$ patterns produced by DP2.
- **Lean witness**: `ins2_six_pattern_form2`, `ins2_six_pattern_form3`, and `ins2_six_pattern_form3_monotone` in [`Instance2.lean`](Papers/arxiv_2408_09068/Instance2.lean) and `ins2_dp2_strictly_above_opt` in [`Errata.lean`](Papers/arxiv_2408_09068/Errata.lean) exhibit an explicit 6-pattern feasible schedule `[8, 20, 23, 24, 31, 50]` for Formulation 2, Formulation 3, and symmetry-eliminated Formulation 3 on `INS2` in Settings 1–2, strictly smaller than DP2's $8$ patterns (`ins2_dp2ActiveBits_card = 8`).

### 7. Setting 3 simultaneous-beam limit choices (`Nmax = 3` for `INS1`, `Nmax = 4` for `INS2`; Section 5.1 & Appendices A–B; `arXiv:2408.09068v1`)

- **Note**: Section 5.1 defines Setting 3 as enforcing both the cardinality and adjacent-beam interference constraints, and Appendices A–B specify the beam counts, demands, and adjacency lists for `INS1` and `INS2`, without printing the numerical values of $N_{\max}$ used in Setting 3. To construct concrete Setting-3 schedule witnesses matching the reported structure, [`Instance1.lean`](Papers/arxiv_2408_09068/Instance1.lean), [`Instance2.lean`](Papers/arxiv_2408_09068/Instance2.lean), and [`MainTheorems.lean`](Papers/arxiv_2408_09068/MainTheorems.lean) instantiate Setting 3 with `Nmax = 3` on `INS1` (yielding the 8-pattern optimal schedule and 15-/14-pattern DP2 schedules) and `Nmax = 4` on `INS2` (yielding the 25-pattern DP2 schedule).

## Source & Attribution

- **Title**: *A Rapid Algorithm for Beam Illumination Patterns and Hopping Time Plan*
- **Author(s)**: Angus L. Gaudry, Vicky Mak-Hau
- **Copyright**: Copyright © 2024 Angus L. Gaudry, Vicky Mak-Hau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09068 (`arXiv:2408.09068v1`, dated 2024-08-16; arXiv `math.OC` 2024; compiled TeX source `ijcai22.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2408_09068.lean` and `Papers/arxiv_2408_09068/*.lean`) and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. Mathematical definitions, formulations, propositions, algorithms, and test-instance proofs have been translated into Lean 4 and verified mechanically. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Formalized mathematical scope**: Covers the mathematical definitions, integer and mixed-integer linear programming formulations (Formulations 1, 2, and 3), Propositions 1 and 2, symmetry elimination, pattern merging, Algorithm 1 (`DP2`) correctness and graph-coloring / cardinality-splitting upper bounds, concrete benchmark instances `INS1` and `INS2` (Appendices A–B and Section 5.1 Table 2 objective witnesses), and formal counterexamples and amended statements for all identified statement discrepancies (`## Formalization Notes`).
- **Empirical benchmarks outside formal scope**: Solver wall-clock times and CPLEX optimality gaps reported in Table 2 (Section 5.1), the synthetic `100 × 100` geographic grid simulation statistics in Section 5.2 (Table 3 and Figures 2–4), uncompiled `litReview.tex`, and text after `\end{document}` are empirical computational benchmarks or uncompiled files outside deductive formalization.

## Module Structure

| Module | Source section(s) | Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2408_09068`](Papers/arxiv_2408_09068/) | Sections 2–5, Appendices A–B | Top-level umbrella module re-exporting all components inside `namespace Papers.arxiv_2408_09068`. |
| [`Defs.lean`](Papers/arxiv_2408_09068/Defs.lean) | Sections 2–3.1 (Formulations 1–2) | Proportional allocations (`trivialFlexDwell`, `trivialFixedSlots`), weight sets (`paperWeightSet`, `sharpWeightSet`), Formulations 1–2 and LP relaxation values (`form2LPValues`). |
| [`Form3Defs.lean`](Papers/arxiv_2408_09068/Form3Defs.lean) | Section 3.2 (Formulation 3, symmetry elimination) | Flexible-length super-frame MILP (`IsForm3Core`, `IsForm3UnboundedCardFeasible`, `IsForm3Feasible`), LP relaxation (`IsForm3LPFeasible`, `form3LPValues`), and `IsMonotoneDwell`. |
| [`FormulationBridges.lean`](Papers/arxiv_2408_09068/FormulationBridges.lean) | Sections 2–3 (Formulations 1–3) | Trivial proportional schedule feasibility, Formulations 1–3 bridges (including Method 2 load scaling to `IsForm1Feasible`), and pattern-index equivalence transport. |
| [`LPRelaxation.lean`](Papers/arxiv_2408_09068/LPRelaxation.lean) | Section 3 (Formulations 2–3, Propositions 1–2) | Propositions 1 and 2 (`form2_lp_opt_isLeast_one`, `form2_lp_opt_sInf_eq_one`, `form3_lp_opt_isLeast_one`, `form3_lp_opt_sInf_eq_one`). |
| [`SymmetryMerging.lean`](Papers/arxiv_2408_09068/SymmetryMerging.lean) | Sections 3.2 & 4 (symmetry elimination, pattern merging) | Dwell-sorting pattern permutations, pattern merging (`mergePatterns`, `mergePatterns_eq_add`), and active-pattern distinctness at optimality. |
| [`DP2.lean`](Papers/arxiv_2408_09068/DP2.lean) | Section 4 (Algorithm 1) | Recursive Algorithm 1 (`dp2Loop`), loop invariant and binary-bit equivalence (`dp2Pattern_eq_testBit`), demand reconstruction, and unconstrained DP2 feasibility bounds. |
| [`DP2Splitting.lean`](Papers/arxiv_2408_09068/DP2Splitting.lean) | Section 4 (lines 533–544) | `colorSplit` and `cardSplit` partitions, `Nat.ceil` ceiling bridge, and `G.Colorable c` / `G.Colorable 3` feasibility and power-of-two upper bounds for Formulations 2 and 3. |
| [`Instance1.lean`](Papers/arxiv_2408_09068/Instance1.lean) | Section 5.1 (Table 2) & Appendix A | Finite-pattern schedule constructors and 10-beam `INS1` data, proper 3-coloring, 5-pattern Settings 1–2 optimal schedule, 8-pattern Setting-3 (`Nmax = 3`) optimal schedule, and DP2 6- / 15-pattern schedules. |
| [`Instance2.lean`](Papers/arxiv_2408_09068/Instance2.lean) | Section 5.1 (Table 2) & Appendix B | 15-beam `INS2` data, proper 3-coloring, 6-pattern Settings 1–2 optimal schedule (including monotone F3S), and DP2 8- / 25-pattern schedules. |
| [`MainTheorems.lean`](Papers/arxiv_2408_09068/MainTheorems.lean) | Sections 3–5 & Appendices A–B | Intended-domain Proposition 1–2 joint witnesses on `INS1`/`INS2`, symmetry-eliminated and pattern-merged Setting-3 schedules (`15 → 14` on `INS1`), Method-2 `IsForm1Feasible` bridges, and end-to-end DP2-to-LP sandwich theorems. |
| [`Errata.lean`](Papers/arxiv_2408_09068/Errata.lean) | Sections 3–5 & Appendices A–B | Compiling Lean 4 counterexamples on genuine carriers for every statement discrepancy cataloged in `## Formalization Notes`. |

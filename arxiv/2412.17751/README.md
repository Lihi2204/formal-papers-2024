# Group Testing with General Correlation Using Hypergraphs (`arXiv:2412.17751v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Group Testing with General Correlation Using Hypergraphs* by Hesam Nikpey,
Saswati Sarkar, and Shirin Saeedi Bidokhti (`arXiv:2412.17751v2`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Group Testing with General Correlation Using Hypergraphs*
- **Author(s)**: Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti
- **Copyright**: Copyright © 2025 Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17751 (`arXiv:2412.17751v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2412_17751.lean` — Top-level umbrella re-exporting all modules of the paper.
- `Papers/arxiv_2412_17751/Defs.lean` — Core hypergraph group-testing types, priors, adaptive /
  randomized / non-adaptive / SNAGT algorithms, and noisy channel definitions (Sections 1–2).
- `Papers/arxiv_2412_17751/Prelims.lean` — Double-counting identity for $\mu$, Figure 1 correlation
  properties, independent and family/community priors, Theorem 2.1 (`thm:LCH`), and Theorem 2.2
  (`theorem:lowerbound`) with Fano lower-bound repairs.
- `Papers/arxiv_2412_17751/Part1_Sec3.lean` — Section 3 challenges, subset-weight / edge-removal
  definitions, Figure 1 and island examples (`ex:islands`), and Algorithm 1 (`mainalg`).
- `Papers/arxiv_2412_17751/Part1_Sec4.lean` — Section 4 analysis of Algorithm 1: posterior updates,
  informative test count (Lemma 4.4), Stage-1 and Stage-2 bounds (Corollary 4.6, Proposition 4.7,
  Lemma 4.8, Lemma 4.1), Theorem 4.9, Corollary 4.10, Theorem 4.11, and Corollary 4.12.
- `Papers/arxiv_2412_17751/Part1_Sec5.lean` — Section 5 recovery and improvement of prior models
  (independent Bernoulli, family/community model, combinatorial uniform, and SBIM).
- `Papers/arxiv_2412_17751/Part1_Sec6a.lean` — Section 6.1–6.3 lower-bound examples and claims
  (Claims 6.2, 6.4, and 6.9, along with Examples 6.1, 6.3, 6.5–6.8).
- `Papers/arxiv_2412_17751/Part1_Sec6b.lean` — Section 6.4 random $d$-regular hypergraph optimality
  regimes (Propositions 6.10–6.11) and linear-$d$ remark (`main.tex:1010-1016`).
- `Papers/arxiv_2412_17751/Part2_Sec7.lean` — Section 7 non-adaptive lower bound on the nested
  example (Claim 7.2, adaptive vs. non-adaptive gap) and Section 7 / Appendix C bucketed SNAGT
  construction and probability bounds.
- `Papers/arxiv_2412_17751/Part2_Sec7b.lean` — Section 7 / Appendix C assembly: finite-sample
  and asymptotic Theorem 7.1 (`theorem:NATAS`), $d$-regular corollary, and non-vacuity witness.
- `Papers/arxiv_2412_17751/Part2_Sec8a.lean` — Section 8 majority-vote repetition library for
  `DTree` and `SNAGTAlgorithm`, exact noisy Bayesian posterior, and entropy-drop telescoping.
- `Papers/arxiv_2412_17751/Part2_Sec8a_Adapt.lean` — Section 8 Stage-2 noisy individual testing,
  finite-sample and asymptotic Theorem 8.1 (`theorem:noisyadapt`), and $\delta \to (1/2)^-$ remark.
- `Papers/arxiv_2412_17751/Part2_Sec8b.lean` — Section 8 Theorem 8.3 (`main.tex:1340-1342`): noisy
  SNAGT via majority-vote repetition wrapped around Theorem 7.1.
- `Papers/arxiv_2412_17751/Part2_AppendixA.lean` — Appendix A (`app:hypmodel`): hypergraph prior
  formulas for edge-faulty random graphs (`nikpey2022group`, `arasli2023group`) and the general
  stochastic block infection model (`ahn2021adaptive`).
- `Papers/arxiv_2412_17751/Part2_AppendixB.lean` — Appendix B (`app:provecoms`): SBIM concentration
  and unconditional order-optimality of Algorithm 1.

## Formalization Notes

The notes below record compiled mathematical discrepancies identified while formalizing
Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi Bidokhti, *"Group Testing with General Correlation
Using Hypergraphs"* (`arXiv:2412.17751v2`). All disproofs and sharp repairs below are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Literal $L \ge (1 - \varepsilon) H(X)$ lower bound in Theorem 2.1 (`thm:LCH`, `main.tex:250-251`) and Theorem 2.2 (`theorem:lowerbound`, `main.tex:259-265`)

- **Compiled claim (`arXiv:2412.17751v2`, `main.tex:250-251, 259-265`)**: Both Theorem 2.1
  (`thm:LCH`) and Theorem 2.2 (`theorem:lowerbound`) state that any algorithm recovering the
  infected hyperedge with probability at least $1 - \varepsilon$ using $L$ tests satisfies
  $L \ge (1 - \varepsilon) H(X)$.
- **Discrepancy**: Without the standard Fano correction terms, the literal
  inequality $L \ge (1 - \varepsilon) H(X)$ fails for every $\varepsilon \in (0, 1)$, even for
  independent Bernoulli priors, and can be violated by an arbitrarily large gap for non-uniform
  priors:
  - Concrete $1$-vertex independent Bernoulli($1/2$) counterexample: the zero-test algorithm
    outputting $\emptyset$ achieves error probability $P_e = 1/2$ and expected cost $0$, whereas
    $(1 - 1/2) H_2(X) = 1/2 > 0$. Formalized in
    `Papers.arxiv_2412_17751.thm_LCH_lower_bound_counterexample`
    (recalled from `ProbabilityTheory.exists_counterexample_naive_entropy_lower_bound`).
  - Unbounded-gap counterexample for arbitrary $\varepsilon \in (0, 1)$ and $M \in \mathbb{R}$:
    assigning mass $1 - \varepsilon$ to $\emptyset$ and $\varepsilon / (2^n - 1)$ uniformly to all
    nonempty subsets of $\mathrm{Fin}\,n$, the zero-test algorithm outputting $\emptyset$ has
    $P_e = \varepsilon$ and cost $0$, while $(1 - \varepsilon) H_2(\mathcal{D}) > M$ for large $n$.
    Formalized in `Papers.arxiv_2412_17751.theorem_lowerbound_unbounded_counterexample`
    (recalled from `ProbabilityTheory.exists_unbounded_gap_naive_entropy_lower_bound`).
- **Adjusted formulations**:
  - At zero error ($\varepsilon = 0$), $H_2(\mathcal{D}) \le \mathbb{E}[L]$ holds unconditionally
    for deterministic and randomized adaptive algorithms:
    `Papers.arxiv_2412_17751.thm_LCH_zero_error_lower_bound`,
    `Papers.arxiv_2412_17751.theorem_lowerbound_zero_error`, and
    `Papers.arxiv_2412_17751.theorem_lowerbound_zero_error_randomized`.
  - For general error probability $P_e$, letting $h(x) = -x \ln x - (1 - x) \ln(1 - x)$ be the
    natural-logarithm binary entropy, the variable-length Fano bound
    $H_2(\mathcal{D}) - h(P_e)/\ln 2 - P_e \log_2 |E| \le \mathbb{E}[L]$ (and the sharp
    $|E| - 1$ refinement when $|E| \ge 2$ and outputs lie in $E$, as well as randomized adaptive
    and non-adaptive variants) holds unconditionally:
    `Papers.arxiv_2412_17751.thm_LCH_fano_lower_bound`,
    `Papers.arxiv_2412_17751.theorem_lowerbound_fano_adaptive`,
    `Papers.arxiv_2412_17751.theorem_lowerbound_fano_adaptive_sharp`,
    `Papers.arxiv_2412_17751.theorem_lowerbound_fano_randomized`, and
    `Papers.arxiv_2412_17751.theorem_lowerbound_fano_nonAdaptive`.
  - Under a uniform prior on $E$, $H_2(\mathcal{D}) = \log_2 |E|$ and the bound simplifies to
    $(1 - P_e) H_2(\mathcal{D}) - h(P_e)/\ln 2 \le \mathbb{E}[L]$:
    `Papers.arxiv_2412_17751.theorem_lowerbound_uniform`.

### 2. Independent Bernoulli entropy expression in Theorem 2.1 (`thm:LCH`, `main.tex:252`)

- **Compiled claim (`arXiv:2412.17751v2`, `main.tex:252`)**: Theorem 2.1 writes
  $H(X) = \sum_{v \in V} -p_v \log p_v$ for an independent Bernoulli vector $X$.
- **Discrepancy**: The healthy-state term
  $-(1 - p_v) \log_2 (1 - p_v)$ is omitted. Whenever at least one vertex satisfies $0 < p_v < 1$,
  the exact base-$2$ Shannon entropy
  $H_2(X) = \sum_{v \in V} \bigl(-p_v \log_2 p_v - (1 - p_v) \log_2(1 - p_v)\bigr)$ is strictly
  larger than $\sum_{v \in V} -p_v \log_2 p_v$.
  - Formalized discrepancy: `Papers.arxiv_2412_17751.thm_LCH_entropy_formula_discrepancy`.
  - Exact Shannon entropy identity: `Papers.arxiv_2412_17751.independentPrior_entropy_formula`
    (recalled from `ProbabilityTheory.pmfEntropyBase_indepInfectionPMF`).
- **Formalization**: The adaptive zero-error upper bound in
  `Papers.arxiv_2412_17751.thm_LCH_adaptive_upper_bound` (recalled from
  `ProbabilityTheory.exists_adaptive_zero_error_tree_indep_bound`) establishes
  $\mathbb{E}[L] \le 2 \sum_{v \in V} (-p_v \log_2 p_v) + 4 \mu + 1$ and simultaneously
  $\mathbb{E}[L] \le 2 H_2(X) + 4 \mu + 1$, recovering the $O(\mu + H(X))$ upper bound under both
  interpretations with zero error probability.

### 3. Linear-size hyperedge remark (`main.tex:1010-1016`)

- **Compiled claim (`arXiv:2412.17751v2`, `main.tex:1010-1016`)**: The Remark following
  Proposition 6.11 (`Prop2`) asserts that when $d = \alpha n$ with $0 < \alpha < 1$ and
  $r = O(\alpha^{c_r d})$, the expected number of edges $\mathbb{E}[|E_r|]$ converges to $0$
  "as long as $c_r \ge 0$".
- **Discrepancy**: At $n = 2m$, $d = m$ ($\alpha = 1/2$), and
  $c_r = 1/2 \ge 0$, we have $\mathbb{E}[|E_r|] \ge 2^{m/2} \to \infty$ as $m \to \infty$
  (`Papers.arxiv_2412_17751.remark_linear_d_counterexample`,
  `Papers.arxiv_2412_17751.remark_linear_d_counterexample_tendsto`).
- **Adjusted formulation**: Under the sharp threshold $e \alpha^{c_r - 1} < 1$ (equivalently
  $c_r > 1 + 1 / \ln(1/\alpha)$) with $d \ge \alpha n$ and $r \le C \alpha^{c_r d}$, both
  $\mathbb{E}[|E_r|]$ and $\Pr(|E_r| \ge 1)$ are bounded by $C (e \alpha^{c_r - 1})^d \to 0$
  (`Papers.arxiv_2412_17751.remark_linear_d_repaired`,
  `Papers.arxiv_2412_17751.remark_linear_d_repaired_tendsto`).

### 4. Printed SBIM hypergraph prior formula in Appendix A (`app:hypmodel`, `main.tex:1439`)

- **Compiled claim (`arXiv:2412.17751v2`, `main.tex:1439`)**: Appendix A prints the probability of
  infected set $S$ under the general SBIM model (`ahn2021adaptive`) as
  $\sum_{T \subseteq S} q^{|T|} (1-q)^{n-|T|} \prod_{v \in T \setminus S} [1 - (1-q_1)^{N(v)} (1-q_2)^{|T| - N(v)}]$.
- **Discrepancy**: For $T \subseteq S$ the product index $T \setminus S$ is
  always empty, and the non-infection factor over $V \setminus S$ is omitted. On $V = \mathrm{Fin}\,2$
  with one community and $q = q_1 = 1/2$, $q_2 = 0$, the true probability of $S = \{0\}$ is $1/8$,
  whereas the literal printed formula evaluates to $1/2$ (and sums to $9/4 \neq 1$ over all $S$),
  and replacing $T \setminus S$ by $S \setminus T$ without the $V \setminus S$ factor evaluates to
  $1/4 \neq 1/8$ (`Papers.arxiv_2412_17751.appA_ahn2021_printed_formula_counterexample`).
- **Adjusted formulation**: The exact probability formula includes both the secondary-infection
  product over $v \in S \setminus T$ and the non-infection product over $v \in V \setminus S$
  (`Papers.arxiv_2412_17751.appA_ahn2021_repaired_formula`), and specializes directly to the
  Section 5 zero-inter-community prior (`Papers.arxiv_2412_17751.sbimGeneralPrior_eq_sbimZeroInterPrior`).

### 5. SBIM concentration conditions in Appendix B (`app:provecoms`, `main.tex:1455-1462`)

- **Compiled claim (`arXiv:2412.17751v2`, `main.tex:1455-1462`)**: Appendix B writes
  $\mathbb{E}[S] = m(1 - p)^k$ for the expected number of infected communities (missing the
  complement $1 - (1 - p)^k$), omits the minus sign in the Chernoff upper-tail exponent
  $e^{-\mathbb{E}[S] \delta^2 / 2}$, and argues that $k p \ll m^{-\beta}$ alone yields
  $\Pr(|e^*| > 2\mu) = o(1)$.
- **Discrepancy**: The exact mean of infected communities is
  $m (1 - (1 - p)^k)$ (`Papers.arxiv_2412_17751.appB_infected_communities_mean`). Moreover,
  $k p = o(m^{-\beta})$ without $m k p \to \infty$ does not imply $\Pr(|e^*| > 2\mu) \to 0$: for
  any $k \ge 2$, taking $p = 1/(mk)$ and $q = 1$ gives $kp = 1/m = o(m^{-\beta})$ for every
  $\beta < 1$, yet $\Pr(|e^*| > 2\mu) \ge 1/384$ for every $m \ge 6$
  (`Papers.arxiv_2412_17751.appB_missing_mkp_counterexample`).
- **Adjusted formulation**: Under $m k p \to \infty$ (together with $k p \le 1/4$, $1/k \le q \le 1/16$),
  Chebyshev's inequality establishes $\Pr(|e^*| > 2\mu) \le 48 / (m k p) \to 0$
  (`Papers.arxiv_2412_17751.appB_sbim_chebyshev_bound`) and unconditional $O(H(X))$ expected-test
  recovery by Algorithm 1 (`Papers.arxiv_2412_17751.appB_sbim_unconditional_optimal`).

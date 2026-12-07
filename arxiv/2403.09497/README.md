# Formalization of "On the Gotzmann threshold of monomials" (`arXiv:2403.09497`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Vittoria Bonanzinga and Shalom Eliahou, *"On the Gotzmann threshold of monomials"* (`arXiv:2403.09497v1`, `main.tex`; DOI `10.1007/s10801-025-01475-7`).

### 1. Statement Discrepancy & Adjusted Formulation: Proposition 4.6 (`main.tex:647–655`)

#### Literal claim

In `main.tex:647–655`, Proposition 4.6 states:

> Let $u, v \in S_n$ such that $x_n$ divides $u$ and $v > u$. Assume that $x_k$ divides $\mu_n(u, v)$ for some $k \le n - 1$. Then there exists $v' \in S_n$ such that $u \le v' < v$ and $\pi_k(\mu_n(u, v) / x_k) = \pi_k(\mu_n(u, v'))$.

#### Mathematical issue

In the proof (`main.tex:650–655`), letting $u_1 \xrightarrow{x_k} u_2 = \mathrm{pred}_n(u_1)$ be the lexicographically largest elementary $x_k$-step along the upward path from $u$ to $v$, the text invokes Lemma 4.5 to conclude that $\mu_n(u_2, v)$ involves only variables $x_j$ with $j > k$.

However, Lemma 4.5 requires the starting monomial to be divisible by $x_n$. When $x_k$ divides $u_1$ to power $1$ (so $u_1 = w x_k$ with $\max(w) < k$, e.g., $x_2 x_3 \xrightarrow{x_3} x_2^2$), the predecessor $u_2 = \mathrm{pred}_n(u_1) = w x_{k-1}$ is not divisible by $x_n$. Consequently, Lemma 4.5 does not apply to $(u_2, v)$: instead of restarting a chain at $x_n$, the ongoing descending chain continues directly from $u_2$ to $x_{k-1}$ (and possibly further to variables $x_j$ with $j < k$) without stepping again at $x_k$. Because those steps contribute factors $x_j$ with $j < k$ to $\mu_n(u_2, v)$, the prefix truncation $\pi_k(\mu_n(u, u_1))$ can strictly lack those $x_j$-factors present in $\pi_k(\mu_n(u, v) / x_k)$.

#### Formal counterexamples & universal disproof

All counterexample and repair theorems below are proved under standard Lean axioms in `Papers/arxiv_2403_09497/Errata.lean`:

- **`Papers.arxiv_2403_09497.propKey_counterexample`**: In $S_4$ ($n = 4$, $0$-based `Fin 4`) with $u = x_3 x_4$, $v = x_1 x_4$, and $k = 3$ (`2 : Fin 4`), the upward path is
  $$
  x_3 x_4 \xrightarrow{x_4} x_3^2 \xrightarrow{x_3} x_2 x_4 \xrightarrow{x_4} x_2 x_3 \xrightarrow{x_3} x_2^2 \xrightarrow{x_2} x_1 x_4,
  $$
  giving $\mu_4(u, v) = x_2 x_3^2 x_4^2$. The maximal $x_3$-step is $x_2 x_3 \xrightarrow{x_3} x_2^2$, where $u_2 = x_2^2$ is not divisible by $x_4$ and the ongoing chain continues directly via $x_2^2 \xrightarrow{x_2} x_1 x_4$ of cost $x_2$ ($j = 2 < 3$). Thus $\pi_3(\mu_4(u, v) / x_3) = x_2 x_3$, whereas every $v'$ with $u \le v' < v$ satisfies $v' \le x_2^2$ and hence either misses the $x_2$-factor ($v' \le x_2 x_3$) or retains both $x_3$-factors ($v' = x_2^2$).
- **`Papers.arxiv_2403_09497.propKey_counterexample_in_init`**: Extending to $v = x_1 x_3$ shows the literal claim also fails under the stronger hypothesis $x_n \nmid v$.
- **`Papers.arxiv_2403_09497.propKey_not_forall`**: Formal universal negation of the literal quantified statement under all standing hypotheses.

#### Adjusted formulation & downstream proof status

- **Existence and uniqueness of the maximal $x_k$-step**: `exists_maximal_cost_step` and `maximal_cost_step_unique` establish that whenever $x_k \mid \mu_n(u, v)$, there is a unique step $u_1 \to \mathrm{pred}_n(u_1)$ in $[u, v)$ with $\max(u_1) = x_k$ and $x_k \nmid \mu_n(\mathrm{pred}_n(u_1), v)$.
- **Exact characterization & adjusted formulation**: `propKey_iff_tail_zero` and `propKey_iff_exists_tail_zero` prove that a witness $v' \in [u, v)$ with $\pi_k(\mu_n(u, v) / x_k) = \pi_k(\mu_n(u, v'))$ exists if and only if the tail cost $\mu_n(\mathrm{pred}_n(u_1), v)$ vanishes on all indices $j < k$ (equivalently, $\pi_k(\mu_n(\mathrm{pred}_n(u_1), v)) = 1$). Under this exact tail hypothesis, `propKey_repaired` and `propKey_repaired_truncExp` recover the full conclusion with $v' = u_1$.
- **Unconditional proof of Theorem 4.7**: In the paper (`main.tex:696`), Proposition 4.6 is invoked inside the proof of Theorem 4.7 ($k = n - 1$) only to decompose a path hitting target $w(t)$ at $u'''(t) \to u''(t)$. In `Papers/arxiv_2403_09497/ZMinStep.lean`, `zMin_succ` proves Theorem 4.7 ($z_n(t + 1) = z_n(t) x_n$ for every $z_n(t)$) unconditionally under standard Lean axioms via the direct uniqueness criterion `eq_zMin_of_pred_step` and `lexCost_add_single_last`, without relying on Proposition 4.6.

### 2. Minor Proof Typo in Theorem 5.2 (`main.tex`, Section 5)

In the proof of Theorem 5.2, the final elementary step in $S_5$ from $x_2^{d+f_3} x_3^{\delta_4-1} x_4^{t-f_3-\delta_4+1}$ is written as reaching $z_5(t) = x_2^{d+f_3} x_3^{\delta_4} x_4^{t-f_3-\delta_4}$. By the predecessor formula $\mathrm{pred}_5(v_0 x_4^a) = v_0 x_3 x_5^{a-1}$, the actual endpoint is $z_5(t) = x_2^{d+f_3} x_3^{\delta_4} x_5^{t-f_3-\delta_4}$, which agrees with the subsequent computation $\deg_{x_5}(z_5(t)) = t - f_3 - \delta_4$ and $\delta_5 = \tau_5(x_2^d) - \tau_4(x_2^d)$. The statement of Theorem 5.2 is unaffected and is formally proved in `Papers/arxiv_2403_09497/CaseX2d.lean` (`tau_five_single_one`, `tau_five_single_one_all`).

## Source & Attribution

- **Title**: *On the Gotzmann threshold of monomials*
- **Author(s)**: Vittoria Bonanzinga, Shalom Eliahou
- **Copyright**: Copyright © 2024–2025 Vittoria Bonanzinga, Shalom Eliahou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09497 (`arXiv:2403.09497v1`, March 2024, sourced from `main.tex` and `NOTICE`); published version DOI: https://doi.org/10.1007/s10801-025-01475-7 (*Journal of Algebraic Combinatorics*, 2025-10-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, examples, lemmas, propositions, theorems, and corollaries of Vittoria Bonanzinga and Shalom Eliahou, *"On the Gotzmann threshold of monomials"* (`main.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, and `Quot.sound`) with zero `sorry`s and no external axiom extensions.

- **Statement refinement (Proposition 4.6, `main.tex:647–655`)**: The literal statement of Proposition 4.6 admits counterexamples in 4 variables; explicit witnesses (`Papers.arxiv_2403_09497.propKey_counterexample`, `propKey_counterexample_in_init`), its negation (`propKey_not_forall`), and the sharp necessary-and-sufficient condition (`propKey_repaired`, `propKey_iff_tail_zero`) are formalized in `Papers/arxiv_2403_09497/Errata.lean` and documented in `## Formalization Notes`. The main stabilization theorem Theorem 4.7 (`zMin_succ`) is proved unconditionally via `eq_zMin_of_pred_step` without relying on the unamended statement.
- **Open conjecture (Conjecture 5.3, Section 5.1, `main.tex:1236–1260`)**: The polynomiality conjecture for $\tau_n(x_2^d)$ is defined as a reusable `Prop` predicate `MvPolynomial.gotzmannThresholdSingleSecondPolyConjecture` in `PaperLib.RingTheory.BorelIdeal.GotzmannMonomial` (together with the limit corollary `tendsto_gotzmannThreshold_single_one_div_of_conjecture`), and its verified base cases $n = 3, 4, 5$ are proved unconditionally in `Papers/arxiv_2403_09497/CaseX2d.lean` (`conjecture_case_three`, `conjecture_case_four`, `conjecture_case_five`, `gotzmannThresholdSingleSecondPolyConjecture_le_five`).

## Canonical Carriers & Conventions

- Monomials in $R_{N} = K[x_1, \dots, x_N]$ are represented on the canonical Mathlib carrier `Fin N →₀ ℕ` inside `MvPolynomial (Fin N) K`, with variables indexed $0$-based (`x_1 = X 0 > \dots > x_N = X (Fin.last (N - 1))`) under `toLex`.
- Monomials $u_0 \in S_{n+1}$ embed into $S_{n+2}$ as $u_0 x_{n+2}^t$ via `MvPolynomial.finsuppSnoc u₀ t`.
- The general theory of Gotzmann ideals, Macaulay stabilization, Eliahou–Kervaire Hilbert functions, lexicographic intervals, `maxgen`, `lexPred`, `lexCost`, `mgMonomial`, `mcMonomial`, `prefixSum` ($\sigma_n$), `IsGotzmannMonomial`, and `gotzmannThreshold` ($\tau_n$) is imported from the shared library modules `PaperLib.RingTheory.BorelIdeal.{Basic,PrefixSum,GotzmannIdeal,BorelHilbert,LexInterval,GotzmannMonomial}`.

## Module & Result Map

All paper-specific declarations live inside `namespace Papers.arxiv_2403_09497`.

| Module | Sections / Source Items | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_09497.lean` | Umbrella export | Public re-export of all six submodules |
| `Papers/arxiv_2403_09497/Defs.lean` | §2.4 (Definitions 2.12, 2.14, $\pi_i$), §3.3 (Notation 3.10, $w(t)$), §4.2 (Definition 4.3), §4.4 (Definition 4.11) | `truncExp`, `target`, `iTarget`, `wTarget`, `fFun`, `zCand`, `zExists`, `zMin`, `hFun`, `kFun` |
| `Papers/arxiv_2403_09497/Errata.lean` | §4.2 (Proposition 4.6) | `exists_maximal_cost_step`, `maximal_cost_step_unique`, `propKey_repaired`, `propKey_iff_tail_zero`, `propKey_counterexample`, `propKey_counterexample_in_init`, `propKey_not_forall` |
| `Papers/arxiv_2403_09497/CharacterizationsAndSigma.lean` | §1 (Theorem 1.2), §2.3 (Theorem 2.10, Corollary 2.11), §3.1–3.4 (Lemmas 3.2–3.3, Propositions 3.4–3.5, Corollary 3.6, Theorem 3.7, Proposition 3.8, Corollary 3.9, Theorem 3.11, Corollary 3.12, Proposition 3.14) | `isGotzmann_iff_threshold_eq_zero`, `threshold_snoc`, `thm_VB`, `cor_equiv_gotzmann`, `sigma_add`, `sigma_snoc`, `sigma_iterate_apply`, `mg_add_last_pow`, `mg_eq_prod`, `finsuppInit_mg_snoc_zero`, `wTarget_eq_mg`, `fFun_formula`, `fPoly`, `fPoly_natDegree_le_of_x1_not_dvd`, `prop_mu_sigma` |
| `Papers/arxiv_2403_09497/ZMinStep.lean` | §4.1–4.3 (Propositions 4.1–4.2, Example 4.4, Lemma 4.5, Theorem 4.7, Proposition 4.8, Lemma 4.9) | `substLast`, `prop_mu_init`, `prop_wTarget`, `zExists_iff_threshold_le`, `example_x2_sq_not_zExists_zero`, `example_x2_sq_zMin`, `lemma_interval_monomials`, `eq_zMin_of_pred_step`, `zMin_succ`, `zMin_succ_of_ge_threshold`, `prop_partial`, `lemma_power` |
| `Papers/arxiv_2403_09497/ThresholdMethod.lean` | §4.4–4.6 (Proposition 4.12, Corollary 4.13, Theorems 4.14–4.15, example $x_2^2 x_4$) | `fFun_succ`, `hFun_succ`, `kFun_succ`, `fFun_sub_hFun_eq_const`, `hPoly`, `kPoly`, `isGotzmann_snoc_iff_nat`, `isGotzmann_snoc_iff_poly`, `tau_eq_poly_eval_zero`, `threshold_snoc_zero_eq_int_of_zExists`, `example_x2_sq_x4_threshold` |
| `Papers/arxiv_2403_09497/CaseX2d.lean` | §1 ($\tau_2, \tau_3, \tau_4$, $x_1^a$-invariance), §5 (Proposition 5.1, Theorem 5.2), §5.1 (Conjecture 5.3 for $n=3,4,5$) | `gotzmannThreshold_two_vars`, `gotzmannThreshold_add_single_zero`, `gotzmannThreshold_three_vars`, `gotzmannThreshold_four_vars`, `lovasz_sum`, `mgMonomial_single_one`, `tau_five_x2d_z4`, `tau_five_x2d_zMin`, `tau_five_single_one`, `tau_five_single_one_all`, `conjecture_case_three`, `conjecture_case_four`, `conjecture_case_five`, `gotzmannThresholdSingleSecondPolyConjecture_le_five` |

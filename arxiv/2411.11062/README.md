# Dynamic Programming: From Local Optimality to Global Optimality

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Dynamic Programming: From Local Optimality to Global Optimality* (`arXiv:2411.11062v3`) by John Stachurski, Jingni Yang, and Ziyue Yang.

## Formalization Notes

In formalizing `opt.tex` (`arXiv:2411.11062v3`), the following domain specifications and Section 5.3 statement adjustments are documented:

### 1. Topological and Nonemptiness Guards in Sections 2.2, 3, and 4

- **Source location**: `opt.tex`, Section 2.2 (`StandardMDP`, Proposition 2.2, Lemma 2.3) and Sections 3–4 (Lemmas 3.1–3.2, Theorems 3.3, 4.2, 4.4).
- **Note**: While Section 2.2 introduces $\mathsf{X}$ and $\mathsf{A}$ as arbitrary metric spaces, product Borel measurability of $(x, \sigma(x)) \mapsto r(x, \sigma(x))$ for a general continuous reward $r$ and Borel measurable $\sigma$ uses `[SecondCountableTopologyEither X A]`, and Proposition 2.2 relies on cited Borel-space measurable selection theorems (Bäuerle & Rieder 2011; Hernández-Lerma & Lasserre 2012), which are formalized under `[SecondCountableTopologyEither X A]` without requiring completeness (`PolishSpace A`) or separability of both spaces simultaneously (via isometric embedding into the metric completion of $\mathsf{A}$ when $\mathsf{A}$ is second-countable, and into a closed separable subspace containing $\bigcup_{x \in \mathsf{X}} \Gamma(x)$ via lower hemicontinuity and compactness of $\Gamma$ when $\mathsf{X}$ is second-countable). Consequently, all `StandardMDP` results in Sections 2.2, 3, and 4 (`rPolicy`, `policyOp`, `lifetimeValue`, `valueFunction`, `IsOptimalPolicy`, `IsPointwiseLocallyOptimal`, `IsDistLocallyOptimal`, Proposition 2.2, Lemmas 2.3, 3.1–3.2, 4.1, and Theorems 3.3, 4.2, 4.4) carry only `[SecondCountableTopologyEither X A]`. Additionally, the global-to-local implication `(E3) → (E1)` in Theorems 3.3, 4.2, and 4.4 carries `[Nonempty X]`, since `(E3)` is vacuous while `(E1)` and `(E2)` are false when $\mathsf{X} = \emptyset$. All concrete applications in Section 5 have second-countable (and Polish) nonempty state and action spaces.

### 2. Policy Class $\Sigma_{\mathrm{inv}}$ vs. All Borel Measurable Policies in Theorem 5.4

- **Source location**: `opt.tex`, Section 5.3, lines 1403–1404 and Theorem 5.4, lines 1424–1434.
- **Note**: Line 1403 defines the policy class $\Sigma$ to be the set $\Sigma_{\mathrm{inv}}$ of policies $\sigma : \mathsf{X} \to \{0, 1\}$ for which the policy operator $T_\sigma$ in Section 5.3 leaves $ib\mathsf{X}$ invariant ($T_\sigma(ib\mathsf{X}) \subseteq ib\mathsf{X}$). However, because $ib\mathsf{X}$ contains arbitrary positive and negative constant functions $v \equiv M$ ($M \in \mathbb{R}$) while the stopping payoff $\pi$ is bounded, any non-constant stopping rule $\sigma$ fails to preserve $ib\mathsf{X}$ (for large $M > 0$, $(T_\sigma(\mathbf{M}))(x) = -c + \beta(x)M > \pi(x') = (T_\sigma(\mathbf{M}))(x')$ at states $x < x'$ with $\sigma(x) = 0$ and $\sigma(x') = 1$, and symmetrically for $M < 0$ when $\sigma(x) = 1$ and $\sigma(x') = 0$). Consequently, on $\mathsf{X} = \mathbb{R}$, $\Sigma_{\mathrm{inv}}$ collapses to the two constant policies $\sigma \equiv 0$ (never enter) and $\sigma \equiv 1$ (always enter), so the restricted supremum $v^*_{\mathrm{inv}}(x) \coloneq \sup_{\sigma \in \Sigma_{\mathrm{inv}}} v_\sigma(x)$ neither satisfies the Bellman equation $T v^*_{\mathrm{inv}} = v^*_{\mathrm{inv}}$ nor admits an optimal policy inside $\Sigma_{\mathrm{inv}}$.
- **Counterexample (`FirmEntry.lean`)**: On `firmEntryCounterexampleModel` ($\mathsf{X} = \mathbb{R}$, $Q(x, \cdot) = \mathcal{N}(0, 1)$, $\beta(x) \equiv 1/2$, $c = 0$, $\pi(x) = \max(-1, \min(1, x))$), `isInvariantMonotonePolicy_counterexample_iff` proves $\Sigma_{\mathrm{inv}} = \{\sigma \equiv 0, \sigma \equiv 1\}$, `valueFunctionInv_counterexample_apply` computes $v^*_{\mathrm{inv}}(x) = \max(0, \pi(x))$, `bellmanOp_valueFunctionInv_ne_counterexample` proves $(T v^*_{\mathrm{inv}})(-1) > v^*_{\mathrm{inv}}(-1)$ (counterexample to part (a) of Theorem 5.4 on $\Sigma_{\mathrm{inv}}$), and `not_exists_optimalPolicy_inv_counterexample` proves that no $\sigma \in \Sigma_{\mathrm{inv}}$ attains $v^*_{\mathrm{inv}}$ everywhere (counterexample to part (c) of Theorem 5.4 on $\Sigma_{\mathrm{inv}}$).
- **Adjusted formulation (`FirmEntry.lean`)**: Defining $v^*(x) = \sup_{\sigma \in \Sigma_{\mathrm{all}}} v_\sigma(x)$ over all Borel measurable stopping policies $\sigma : \mathbb{R} \to \{0, 1\}$ restores all three conclusions of Theorem 5.4: $v^*$ is the unique Bellman fixed point in $b\mathbb{R}$, $v^*$ is increasing and continuous, and an optimal measurable threshold policy exists (`FirmEntryModel.bellmanOp_unique_fixedPoint`, `FirmEntryModel.monotone_and_continuous_valueFunction`, `FirmEntryModel.exists_optimalPolicy`, and `FirmEntryModel.firmEntry_optimality`).

### 3. Continuation-State Hypothesis $\sigma(x) = 0$ in Lemma 5.7 and Theorem 5.5

- **Source location**: `opt.tex`, Section 5.3, Lemma 5.7 (lines 1498–1527) and Theorem 5.5 (lines 1440–1442 and 1550–1558).
- **Note**: In the proof of Lemma 5.7 (`opt.tex`, lines 1507–1515), substituting $v_\sigma(x) = v^*(x)$ into $(T_\sigma v_\sigma)(x) = (T_\sigma v^*)(x)$ via the definition of $T_\sigma$ yields
  $$(1 - \sigma(x))\beta(x) \int v_\sigma(x')\,Q(x, \mathrm{d}x') = (1 - \sigma(x))\beta(x) \int v^*(x')\,Q(x, \mathrm{d}x').$$
  Canceling $(1 - \sigma(x))\beta(x)$ requires $1 - \sigma(x) \neq 0$, i.e., $\sigma(x) = 0$ (the firm continues at state $x$ rather than stopping immediately at $x$). When $\sigma(x) = 1$, $(T_\sigma v)(x) = \pi(x)$ is independent of the continuation value, so local equality $v_\sigma(x) = v^*(x)$ at a stopping state carries no information about $v_\sigma$ on the rest of the state space.
- **Counterexample (`FirmEntry.lean`)**: On `firmEntryCounterexampleModel`, the constant stopping policy $\sigma \equiv 1$ belongs to $\Sigma_{\mathrm{inv}}$, has increasing lifetime value, and satisfies $v_\sigma(1) = \pi(1) = 1 = v^*(1)$ (`alwaysEnter_attains_valueFunction_at_one_counterexample`), yet $v_\sigma(x) = \max(-1, x) < 0 \le v^*(x)$ for all $x < 0$. Thus $v_\sigma$ is not almost everywhere equal to $v^*$ (`not_lifetimeValue_ae_eq_alwaysEnter_counterexample`, giving a counterexample to Lemma 5.7 without $\sigma(x) = 0$) and $\sigma \equiv 1$ is not optimal (`not_isOptimalPolicy_alwaysEnter_counterexample`, giving a counterexample to Theorem 5.5 without $\sigma(x) = 0$).
- **Adjusted formulation (`FirmEntry.lean`)**: Adding the hypothesis $\sigma(x) = 0$ at the point $x$ where $v_\sigma(x) = v^*(x)$ restores both Lemma 5.7 (`FirmEntryModel.lifetimeValue_ae_eq_valueFunction_of_eq_at_cont`) and Theorem 5.5 (`FirmEntryModel.isOptimalPolicy_of_monotone_lifetimeValue_eq_at_cont` for any policy with increasing $v_\sigma$, and `FirmEntryModel.isOptimalPolicy_of_invariantMonotone_eq_at_cont` for any $\sigma \in \Sigma_{\mathrm{inv}}$). Joint non-vacuity of the amended hypotheses is verified in `exists_nonconstant_witness_counterexample` and `exists_invariantMonotone_witness`.

## Source & Attribution

- **Title**: *Dynamic Programming: From Local Optimality to Global Optimality*
- **Author(s)**: John Stachurski, Jingni Yang, Ziyue Yang
- **Copyright**: Copyright © 2025 John Stachurski, Jingni Yang, Ziyue Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11062 (`arXiv:2411.11062v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, theorems, and examples across Sections 2–5 of `opt.tex` (`arXiv:2411.11062v3`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`):

- **Section 2 (`BoundedMeasurable.lean`, `MDP.lean`)**: Banach space and pointwise lattice structure on bounded Borel measurable functions $b\mathsf{X}$, closedness of bounded continuous functions $cb\mathsf{X}$, positivity and non-vanishing of point evaluation functionals (Lemma 2.1), Markov operators, standard MDPs `(r, Γ, β, P)` on metric state and action spaces, policy operators $T_\sigma$ and lifetime values $v_\sigma$, Bellman optimality, continuity of $v^*$, and existence of optimal Borel policies via Berge's maximum theorem and Kuratowski–Ryll-Nardzewski measurable selection (Proposition 2.2), and Lemma 2.3 (vanishing $n$-step and summed optimality gap integrals).
- **Sections 3 & 4 (`LocalToGlobal.lean`)**: Equivalence of pointwise local optimality `(E1)` and distributional local optimality `(E2)` (Lemma 3.1), $\rho$-almost-everywhere optimality under distributional optimality (Lemma 3.2), Schaefer's dual pairing characterization of irreducible positive operators on $b\mathsf{X}$, local-to-global optimality under strong irreducibility (Theorem 3.3), propagation of optimality along $P_\sigma$-reachable states for continuous policies (Lemma 4.1), local-to-global optimality under open set irreducibility (Theorem 4.2), implications among strong, weak, and open set irreducibility (Lemma 4.3), and local-to-global optimality under weak irreducibility (Theorem 4.4).
- **Sections 5.1 & 5.2 (`OptimalSavings.lean`)**: Optimal savings MDP on $\mathbb{R}_+$ with stochastic returns and labor income (wealth flow equation (9) and its transition kernel), open set irreducibility under full-support shocks (Lemma 5.1), concavity of $v^*$ and uniqueness and continuity of the optimal consumption policy (Proposition 5.2), Monte Carlo rollout objective and loss equivalence, and failure of weak and open set irreducibility when returns and income have bounded support (Proposition 5.3). Numerical PyTorch neural-network experiments and training plots in Section 5.1 and Appendices A–C are empirical simulations outside the scope of theorem proving.
- **Section 5.3 (`FirmEntry.lean`)**: Firm entry optimal stopping with state-dependent discounting (Bellman equation and policy operator $T_\sigma$), Bellman optimality and monotonicity/continuity of $v^*$ (Theorem 5.4), local-to-global optimality at continuation states (Theorem 5.5), global stability via Gelfand's spectral radius formula (Lemma 5.6), almost-everywhere optimality at continuation states (Lemma 5.7), and equality of increasing functions agreeing almost everywhere below a continuous function (Lemma 5.8). Two subtle quantifier/domain discrepancies in the compiled preprint's Section 5.3 statements—along with compiling Gaussian counterexamples and adjusted formulations—are documented in `## Formalization Notes`.
- **Section 5.4 (`TwoStateExample.lean`)**: Equivalence of strong irreducibility and discrete irreducibility on finite state spaces (Lemma 5.9) and the explicit two-state MDP counterexample demonstrating that local optimality of a continuous policy does not imply global optimality when irreducibility fails.

## Module Map

- [`Papers/arxiv_2411_11062/BoundedMeasurable.lean`](Papers/arxiv_2411_11062/BoundedMeasurable.lean): $b\mathsf{X}$, $cb\mathsf{X}$, point evaluations (Lemma 2.1), Markov operators, and irreducibility predicates.
- [`Papers/arxiv_2411_11062/MDP.lean`](Papers/arxiv_2411_11062/MDP.lean): `StandardMDP`, `FeasiblePolicy`, `policyOp`, `lifetimeValue`, `bellmanOp`, Proposition 2.2, and Lemma 2.3.
- [`Papers/arxiv_2411_11062/LocalToGlobal.lean`](Papers/arxiv_2411_11062/LocalToGlobal.lean): Lemma 3.1, Lemma 3.2, Schaefer's criterion, Theorem 3.3, Lemma 4.1, Theorem 4.2, Lemma 4.3, and Theorem 4.4.
- [`Papers/arxiv_2411_11062/OptimalSavings.lean`](Papers/arxiv_2411_11062/OptimalSavings.lean): Optimal savings MDP (Section 5.1, wealth flow Eq. (9)), Lemma 5.1, Proposition 5.2, Monte Carlo rollout loss, and Proposition 5.3 (reducible bounded-shock optimal savings).
- [`Papers/arxiv_2411_11062/FirmEntry.lean`](Papers/arxiv_2411_11062/FirmEntry.lean): Firm entry stopping model (Section 5.3), Theorem 5.4, Theorem 5.5, Lemma 5.6, Lemma 5.7, Lemma 5.8, and Section 5.3 counterexamples.
- [`Papers/arxiv_2411_11062/TwoStateExample.lean`](Papers/arxiv_2411_11062/TwoStateExample.lean): Lemma 5.9 and the two-state sharpness counterexample (Section 5.4).

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2411_11062.LocalToGlobal \
  --module Papers.arxiv_2411_11062.OptimalSavings \
  --module Papers.arxiv_2411_11062.FirmEntry \
  --module Papers.arxiv_2411_11062.TwoStateExample
```

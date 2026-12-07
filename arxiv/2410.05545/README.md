# Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity Information

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emanuel Buttaci and Giuseppe Carlo Calafiore, *"Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity Information"* (`arXiv:2410.05545v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity Information*
- **Author(s)**: Emanuel Buttaci, Giuseppe Carlo Calafiore
- **Copyright**: Copyright © 2024 Emanuel Buttaci, Giuseppe Carlo Calafiore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05545 (`arXiv:2410.05545v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Mathematical Coverage**: Formalizes all mathematical definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2410.05545v1` under standard Lean axioms, including:
  - **Definitions 1–3 & Section 3.3**: Client misalignment `clientMisalignment`, similarity adjacency matrix `similarityAdjacency`, mutual similarity and aggregation weights (`similarityWeights`, `aggregationWeights`), similarity graph Laplacian `similarityGraphLaplacian` (Appendix C), variational optimality of the perturbed iterate (`localVariabilityObj`, `isMinOn_localVariabilityObj_iff`), and statistical heterogeneity `statisticalHeterogeneity`.
  - **Algorithm 1 & Lemma 1**: Full-participation recursive formulation (`perturbedRoundState`, `perturbedU`, `perturbedLocal`, `perturbedTilde`, `perturbedAvg`) and average perturbed iterate identity (`lemma_our_algorithm_average_perturbed_iterate`).
  - **Baseline FedProx Analysis (Theorems 1–2, Appendix A Lemmas A.1–A.4)**: Single-round deviation/divergence (`lemma_fedprox_single_round_local_deviation`, `lemma_fedprox_single_round_local_divergence`), strongly convex progress and convergence (`lemma_fedprox_single_round_global_progress`, `theorem_convergence_fedprox_strongly_convex`), and nonconvex progress and convergence (`lemma_fedprox_nonconvex_single_round_global_progress`, `theorem_convergence_fedprox_nonconvex`). Also includes a concrete counterexample to an unnumbered intermediate inequality in Appendix A (`counterexample_fedprox_nonconvex_eq346`; see [Formalization Notes](#formalization-notes)) together with a repaired proof of Lemma A.4 and Theorem 2.
  - **Perturbed Federated Algorithm Analysis (Theorems 3–4, Corollary 1, Appendix B Lemmas B.1–B.4)**: Neighbor difference (`lemma_our_algorithm_lemma_u_difference`), perturbed iterate divergence (`lemma_our_algorithm_perturbed_iterates_difference`), strongly convex progress and convergence (`lemma_our_algorithm_single_round_global_progress`, `theorem_convergence_our_algorithm_strongly_convex`), nonconvex progress and convergence (`lemma_our_algorithm_nonconvex_single_round_global_progress`, `theorem_convergence_our_algorithm_nonconvex`), and optimal local steps `E = Θ(T^{1/3})` yielding `O(T^{-2/3})` convergence (`nonconvexRateFn_optimal_le`, `corollary_our_algorithm_optimal_local_steps`, `corollary_our_algorithm_theta_cube_root_steps`).
  - **Section 5 Comparisons & Joint Non-Vacuity Witness**: Strongly convex contraction factor comparisons (`contractionRateComparison_le`, `contractionRateComparison_strict`, `contractionRateComparison_eq_fedavg`), nonconvex `ε`-accuracy round complexity bounds (`fedProx_nonconvex_eps_complexity`, `perturbed_nonconvex_eps_complexity`), and an explicit noisy, statistically heterogeneous 2-client 2D network (`joint_convergence_witness_noisy_heterogeneous`) jointly satisfying and instantiating Theorems 1–4.
- **Parameter & Empirical Notes**: Theorems 1 and 3 include the standard positivity assumption `0 < D` on the ambient model dimension (`ℝ^D`) so that `μ`-strong convexity and `L`-smoothness entail `μ ≤ L`; Assumptions 2–3 are stated over the executed local steps `k' < E`. Empirical benchmarking sections (Section 6 and Appendix C dataset splits, CIFAR10/FEMNIST/CIFAR100 experiments, PyTorch hyperparameters, and empirical plots/tables) are experimental evaluations outside the mathematical theorem statements.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_05545.lean` | Umbrella export importing all modules of the formalization |
| `Papers/arxiv_2410_05545/Defs.lean` | Similarity graph, local variability minimizer, global objective, `TauCeti.HasLipschitzGrad` & `StrongConvexOn` API, heterogeneity, algebraic bounds |
| `Papers/arxiv_2410_05545/StochGrad.lean` | `MemLp 2` closure, causal dependence (`DependsOnlyOn`), Fubini unbiasedness orthogonality, variance bounds, `uniformPairMeasure` |
| `Papers/arxiv_2410_05545/FedProxIterates.lean` | Recursive FedProx iterates, `L²`/causal API, Lemmas A.1–A.2, per-step stochastic helpers |
| `Papers/arxiv_2410_05545/FedProxStronglyConvex.lean` | Strongly convex FedProx contraction bound, Lemma A.3, Theorem 1 |
| `Papers/arxiv_2410_05545/FedProxNonConvex.lean` | Nonconvex FedProx Lemma A.4 (repaired proof), Theorem 2, counterexample to the unnumbered intermediate inequality at line 346 of `appendices/analysis_fedprox.tex` |
| `Papers/arxiv_2410_05545/PerturbedFedIterates.lean` | Recursive Algorithm 1 iterates, `L²`/causal API, Lemma 1, Lemmas B.1–B.2 |
| `Papers/arxiv_2410_05545/PerturbedFedStronglyConvex.lean` | Strongly convex Algorithm 1 contraction bound, Lemma B.3, Theorem 3 |
| `Papers/arxiv_2410_05545/PerturbedFedNonConvex.lean` | Nonconvex Algorithm 1 Lemma B.4, Theorem 4, Corollary 1 (`E = Θ(T^{1/3})` optimal rate) |
| `Papers/arxiv_2410_05545/ComparisonAndWitness.lean` | Section 5 contraction comparison, `ε`-accuracy complexity bounds, joint non-vacuity witness |

## Formalization Notes

1. **Intermediate inequality in the proof of Lemma A.4** (`appendices/analysis_fedprox.tex`, line 346, `arXiv:2410.05545v1`):
   - **Compiled claim**: In the proof of Lemma A.4, expanding $a_3 = \frac{L}{2} \left\|\alpha \gamma_t (\overline{\mathbf{w}}_{t,0} - \overline{\mathbf{w}}_{t,k}) - \gamma_t \sum_{i=1}^C p_i \mathbf{g}_i(\mathbf{w}_{t,k}^i)\right\|^2$, the unnumbered displayed inequality at line 346 of `appendices/analysis_fedprox.tex` states
     $$\mathbb{E}\,a_3 \le \frac{\gamma_t^2 L}{2} \mathbb{E}\left\|\sum_{i=1}^C p_i \mathbf{g}_i(\mathbf{w}_{t,k}^i)\right\|^2 + \frac{\gamma_t^2 \alpha^2 L}{8} \mathbb{E}\left\|\overline{\mathbf{w}}_{t,0} - \overline{\mathbf{w}}_{t,k}\right\|^2.$$
     (Because `main.tex` enables `\mathtoolsset{showonlyrefs}`, this display carries no compiled equation number; the `eq346` suffix in the Lean declaration name refers to source line 346 of `appendices/analysis_fedprox.tex` rather than a compiled equation number `(346)`.)
   - **Discrepancy**: Applying $\|\mathbf{u} - \mathbf{v}\|^2 \le 2\|\mathbf{u}\|^2 + 2\|\mathbf{v}\|^2$ to $(L/2)\|\mathbf{u} - \mathbf{v}\|^2$ yields coefficients $\gamma_t^2 L$ and $\gamma_t^2 \alpha^2 L$, whereas the displayed coefficients $\gamma_t^2 L / 2$ and $\gamma_t^2 \alpha^2 L / 8$ are too small and can fail along genuine FedProx trajectories satisfying all standing assumptions of Lemma A.4.
   - **Counterexample (`Papers.arxiv_2410_05545.counterexample_fedprox_nonconvex_eq346` in `Papers/arxiv_2410_05545/FedProxNonConvex.lean`)**: For $C = 1$, $D = 1$, $E = 2$, $\alpha = 1/2$, $L = 1$, $\gamma = 1 \le \min\{1/L, 1/(2\alpha)\}$, $f_0(w) = \frac{1}{2}\|w\|^2$, exact gradient $g_0(w) = w$, $w_0 = 1$, and $t = 0, k = 1$, we have $\mathbf{w}_{0,1}^0 = \overline{\mathbf{w}}_{0,1} = 0$, $\mathbf{g}_0(\mathbf{w}_{0,1}^0) = 0$, and $\overline{\mathbf{w}}_{0,0} - \overline{\mathbf{w}}_{0,1} = 1$, giving $\mathbb{E}\,a_3 = 1/8 > 1/32$.
   - **Repair**: The statement of Lemma A.4 (`lemma_fedprox_nonconvex_single_round_global_progress`) and Theorem 2 (`theorem_convergence_fedprox_nonconvex`) remain true as written. In `FedProxNonConvex.lean`, `fedProx_nonconvex_step_le` bypasses the line 346 intermediate inequality by absorbing the squared descent step directly into the first-order term via `fedProx_nonconvex_quadratic_identity` ($\langle x, v - x\rangle + \frac{s}{2}\|v - x\|^2 \le -\frac{1}{4}\|x\|^2 + \frac{1}{2}\|v\|^2$ for $s = \gamma_t L \le 1$) and summing $\sum_{k=0}^{E-1} k^2 \le E^3 / 3$ (`sum_sq_range_le_cube_div_three`).

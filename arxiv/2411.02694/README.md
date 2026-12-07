# Point Processes with Event Time Uncertainty

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and training algorithms of *"Point processes with
event time uncertainty"* (`arXiv:2411.02694v2`).

## Source & Attribution

- **Title**: *Point processes with event time uncertainty*
- **Author(s)**: Xiuyuan Cheng, Tingnan Gong, Yao Xie
- **Copyright**: Copyright © 2026 Xiuyuan Cheng, Tingnan Gong, Yao Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02694 (`arXiv:2411.02694v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, assumptions, lemmas, propositions, theorems, remarks, and stochastic batch-based
training algorithms in Sections 2–6 and Appendices A–C and D.1 of `arXiv:2411.02694v2` are
formalized inside `namespace Papers.arxiv_2411_02694` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproven conjecture
hypotheses.

- **Reusable library infrastructure**: General harmonic recurrence bounds, one-step Hilbert
  projection expansions, strong-monotonicity coercivity bounds, and sublinear $O(1/k)$ mean-squared
  error convergence for stochastic projected variational inequalities are formalized in
  `PaperLib.Optimization.FirstOrder.StochasticVI`.
- **Empirical sections**: Sections 7–8 and Appendices D.2–D.6 report numerical simulations and
  empirical benchmark evaluations (on the Sepsis-Associated-Derangements ICU dataset and downtown
  Atlanta burglary records) and contain no additional mathematical theorems beyond the models,
  regularizers, and algorithms formalized here.

## Module Map

| Module | Source sections | Mathematical content |
|:--- |:--- |:--- |
| `ContinuousTime.lean` | §2.1, §3.1, App. A | Classical Hawkes intensity; non-overlapping uncertain event windows (Assumption 1); survival/hazard reconstruction; continuous-time log-likelihood (Lemma 3.1); kernel superposition, stationary specialization, and shrinking-window limit (Remarks 3.1–3.2). |
| `DiscreteTime.lean` | §3.2, §3.3, App. A | Uniform time grid and grid-aligned windows (Assumption 2); discrete average intensity and quantized kernel matrix (Lemma 3.2); unit-time uncertainty (Assumption 3); constructive autoregressive Bernoulli process measure and GLM conditional expectation (Lemma 3.3); future-interval event and survival prediction. |
| `TimeOnlyModel.lean` | §4.1–§4.3, App. B.1–B.2 | Finite-memory lag-rearranged matrix `Ψ` (Figure 3); binary history features `η_t`; physical intensity assumptions and trajectory positivity (Assumption 4, Lemma 4.2); feature covariance strict positive definiteness (Lemma 4.3); MLE gradient field and expected strong convexity (Proposition 4.1). |
| `TimeOnlyVI.lean` | §4.3, App. B.1 | Monotone VI operator and root identity at `z*`; strong monotonicity (Lemma 4.4); first- and second-moment bounds (Lemma B.1); $O(1/k)$ stochastic projected VI recovery on i.i.d. trajectories (Theorem 4.5); $O(h^{-2})$ continuity-limit scaling and GD factor comparison (Remark 4.1); infinite-horizon i.i.d. witness. |
| `TimeOnlyStationary.lean` | §4.4, App. B.3 | Time-invariant lag embedding; rank-1 lag matrix `Ψ = 1 ψᵀ` and middle-chunk submatrix rank bounds; stationary covariance positivity and strong monotonicity (Lemma 4.6); $O(1/k)$ stationary VI convergence and improved $O(h^{-1})$ continuity-limit scaling. |
| `NetworkModel.lean` | §2.2, §5.1–§5.2, App. C.1–C.3 | Continuous-time network point process with time uncertainty and log-likelihood (Lemma 5.1); shrinking-window and single-node `V = 1` reductions (Remarks 5.1–5.2); time-quantized network kernel (Assumption 5); discrete-time network intensity and log-likelihood (Lemmas 5.2–5.3); network future-interval prediction. |
| `NetworkBernoulli.lean` | §5.3, App. C.4 | Spatial-temporal Bernoulli process on `Fin M → Option (Fin V)`; equivalence of intensities and log-likelihoods; constructive finite-horizon probability measure; vector GLM link `Φ` and conditional expectation identity (Lemma 5.4). |
| `NetworkEstimation.lean` | §5.2, §5.4, App. D.1 | Four-way lag-rearranged spatial-temporal tensor `Ψ`; network history features `η_{t,u}`; network VI and GD fields, population VI unbiasedness, exact negative log-likelihood gradient, and `[0, 1]` intensity-ratio stability; stationary and concatenated middle-chunk low-rank matrix structures. |
| `KernelRegularization.lean` | §4.4, §6.1–§6.2, App. D.1 | Logarithmic and quadratic lower-bound barriers and Euclidean gradients; temporal smoothness regularizer and Laplacian gradient; middle-chunk SVD truncation via `Matrix.CompactSVD`; bisection search geometric convergence; scalar and Gauss–Seidel baseline-elimination root existence and uniqueness. |
| `Algorithms.lean` | §6.1–§6.2, App. D.1 | Empirical baseline initialization; exact baseline log-likelihood derivatives; batch violation splitting, VI/GD + barrier updates, bisection baseline updates, epoch smoothness steps, post-training SVD truncation, and end-to-end training procedures (Algorithms 1 and 2). |

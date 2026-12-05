module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v1), https://arxiv.org/abs/2407.13858v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13858.Algorithm2QNSCD
public import Papers.arxiv_2407_13858.Convergence2QNSCD
public import Papers.arxiv_2407_13858.Defs
public import Papers.arxiv_2407_13858.EnsembleMetric
public import Papers.arxiv_2407_13858.ExperimentSetup
public import Papers.arxiv_2407_13858.GeneralConvergence
public import Papers.arxiv_2407_13858.GradEstimator
public import Papers.arxiv_2407_13858.QFIMEstimator
public import Papers.arxiv_2407_13858.QNGDConvergence
public import Papers.arxiv_2407_13858.SampleComplexity
public import Papers.arxiv_2407_13858.UpdateEquiv
public import Papers.arxiv_2407_13858.WitnessTrajectories

/-!
# Quantum Natural Stochastic Pairwise Coordinate Descent (`arXiv:2407.13858v1`)

Umbrella module exporting the complete Lean 4 formalization of:

> Mohammad Aamir Sohail, Mohsen Heidari, S. Sandeep Pradhan,
> *Quantum Natural Stochastic Pairwise Coordinate Descent*,
> `arXiv:2407.13858v1` (quant-ph / cs.LG / math.OC, submitted 2025-06-03, updated 2025-06-05),
> CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/`).

All results are proved inside `namespace Papers.arxiv_2407_13858` under standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`), building on reusable finite-dimensional Uhlmann
fidelity, Bures distance, Watrous block-PSD SDP, joint concavity, and CPTP data-processing
theory in `PaperLib.InformationTheory.QuantumChannel.Fidelity` alongside canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Module Architecture

- `Papers.arxiv_2407_13858.Defs`: Pure ensembles (`PureEnsemble`), observable covariance,
  ensemble fidelity and distance, single-qubit Pauli rotations (`TauCeti.pauli`), layered PQCs
  (`LayeredPQC`), Born probabilities, per-sample/expected/empirical losses, Fubini–Study metric
  (Supp Note 1 Def 1), and Bures metric entry (Supp Note 1 Def 2).
- `Papers.arxiv_2407_13858.EnsembleMetric`: Ensemble distance zero characterization, repaired
  Eq. (5) and CPTP monotonicity (Supp Note 4), Erratum 1 `LayeredPQC 2 2` counterexample,
  Theorem 1 (`thm:EQFI`, Supp Note 5) and reduction to Fubini–Study, and Lemma 1 (`lem:QNN_EQFI`,
  Supp Note 6).
- `Papers.arxiv_2407_13858.QFIMEstimator`: Sequential-measurement anticommutator estimator
  (Lemma 2, Supp Note 7), Algorithm 2 (`alg:qfimEst`) and `2 × 2` unbiasedness (Lemma 3,
  Supp Note 8), full sparse E-QFIM unbiasedness (Theorem 2, Supp Note 9), and Remark 2 /
  Supp Note 14 spectral regularization thresholds.
- `Papers.arxiv_2407_13858.GradEstimator`: PQC expected-loss partial derivatives (Supp Note 10),
  parameter-shift commutator identity (Lemma A.1, Supp Note 11), ancilla observable representation
  (Lemma 4), Algorithm 3 (`alg:gradientEst`) pairwise unbiasedness (Lemma 5, Supp Note 12), and
  Holevo–Helstrom optimal expected loss (`eqn:optimalLoss`).
- `Papers.arxiv_2407_13858.QNGDConvergence`: PL and QGI inequalities (Defs 3–4 bridged to
  `TauCeti.IsPolyakLojasiewicz` and `Matrix.quadOverLin`), Theorem A.1 (`thm:QNGDconv`),
  Example 1 polar-coordinate loss, Supp Note 3 1-qubit Pauli-X VQE analysis, and Errata 2–3
  counterexamples and repairs.
- `Papers.arxiv_2407_13858.UpdateEquiv`: Matrix absolute value block algebra and 2-QNSCD update
  equivalence (`eq:2QNCD update`, `eqn:2QNSCDfinalequivalent`), Assumptions 1–2 (both global and
  domain-restricted), PL reduction, and automatic contraction bounds.
- `Papers.arxiv_2407_13858.Algorithm2QNSCD`: Exact finite-horizon trajectory measure for
  Algorithm 1 (`alg:2-QNSCD`), Markov tower identity, and uniform second-moment bound `α²`.
- `Papers.arxiv_2407_13858.Convergence2QNSCD`: One-step conditional descent (`T₁` via operator
  Jensen and Kiefer inequality; `T₂` via spectral norm bound), basin-restricted and global
  Theorem 3 (`thm:2QNCDconv`, Supp Note 13) for Algorithm 3 PQC expected losses.
- `Papers.arxiv_2407_13858.GeneralConvergence`: General-loss Algorithm 1 Markov chain and
  Theorem 3 (`general_twoQnscd_convergence_on`, `general_twoQnscd_convergence`) for arbitrary
  smooth losses with an unbiased finite-support coordinate-gradient oracle, plus global
  bounded-gradient/bounded-moment regularized QGI obstructions
  (`erratum5_bounded_grad_global_regQGI_forces_const`,
  `erratum5_bounded_moment_global_regQGI_forces_const`).
- `Papers.arxiv_2407_13858.SampleComplexity`: Sample complexity Theorem 4
  (`thm:2QNSCDsample-comp`), Erratum 4 necessity vs. sufficiency disproof, Erratum 5
  `4π`-periodicity obstruction for global Assumption 2 on PQC losses, and joint intended-domain
  static non-vacuity witnesses (`witness1*`, `witness2*`).
- `Papers.arxiv_2407_13858.WitnessTrajectories`: End-to-end trajectory instantiation of
  `general_twoQnscd_convergence_on` on Witness 1 (`witness1_general_twoQnscd_convergence`) on an
  exact 2-QNSCD forward-invariant ball `B(0, 1)`, and formal proof that Witness 2's unbounded
  Algorithm 1 trajectory escapes the bounded basin `|θ₀ + θ₁ + θ₂| ≤ π/2` with positive
  probability (`witness2_badStep_escapes_t1`, `witness2_escapes_bounded_basin`).
- `Papers.arxiv_2407_13858.ExperimentSetup`: Multi-qubit synthetic dataset states
  (`datasetPhi1/2/3`, `Figure_3` `2`-qubit and `3`-qubit formulas, label marginals), Supp Note 14
  readout parity POVMs (`suppNote14POVM3Q`, `suppNote14POVMEven`), concrete `3Q`–`6Q` PQCs
  (`pqc3Q`–`pqc6Q2`), and unbiasedness of `2-RQSGD` and `6-RQSGD`.

## Formalization Notes

See `README.md#formalization-notes` for the five verified statement discrepancies in
`arXiv:2407.13858v1` (repaired Eq. (5) via root fidelity, squared quadratic norm in Eq. (A.5) and
attainment of `μ/L = 1`, VQE saddle-point limit `4` and subrectangle QGI restriction, repaired
sample-complexity threshold `(1/σ) ln(r₀/(ε-Δ))`, and global Assumption 2 obstructions for
`4π`-periodic PQC losses and uniformly bounded gradient moments together with bounded-basin
escape).
-/

public section

namespace Papers.arxiv_2407_13858

end Papers.arxiv_2407_13858

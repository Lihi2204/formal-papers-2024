# Joint Semantic Communication and Target Sensing for 6G Communication System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2401.17108v1` (*Joint Semantic Communication and Target Sensing
for 6G Communication System*).

## Formalization Notes

1. **Section III-B, Step 3 (Eq. (33), `ISAC.tex`, line 410 —
   convexity and dual-method solvability of the extraction-ratio subproblem)**:
   - *Source statement (`arXiv:2401.17108v1`)*: Problem (33) maximizes
     $$\sum_{k=1}^K \frac{1}{\rho_k}\bigl(\log_2 A_k - \log_2 B_k - \log_2 C_k\bigr)$$
     over $\rho_k$ subject to Eq. (33b) ($\underline{\rho}_k \le \rho_k \le 1$),
     Eq. (33c) ($\frac{1}{\rho_k}(\log_2 A_k - \log_2 B_k) \ge \varsigma$), and
     Eq. (33d) ($P_{\mathrm{comp}}(\rho) = \sum_{k=1}^K F \ln(1/\rho_k) \le P_t - P_{\mathrm{c\&s}}$).
     Line 410 states that this subproblem *"is also convex and can be solved through the dual method."*
   - *Discrepancy*: While the feasible set of Problem (33) is convex whenever $\underline{\rho}_k > 0$
     and $F \ge 0$ (`convex_setOf_isStep3ExtractionFeasible`), the maximization objective is a linear
     combination of $1/\rho_k$ weighted by the physical-layer secrecy margins
     $d_k = \log_2 A_k - \log_2 B_k - \log_2(1 + \lambda_k)$. In the positive-secrecy operating
     regime ($d_k > 0$), each term $d_k / \rho_k$ is strictly **convex** rather than concave on
     $(0, 1]$ (`convexOn_step3ExtractionObjective`, `not_concaveOn_step3ExtractionObjective_of_pos`),
     so maximizing the objective is not a convex optimization problem. Moreover, dualizing the
     computation-power constraint Eq. (33d) can incur a strictly positive Lagrangian duality
     gap (for $K = 2$ users with $d_1 = d_2 = 1$, $F = 10$, $\underline{\rho}_k = 1/2$, and
     $P_t - P_{\mathrm{c\&s}} = 15 \ln 2$, the primal optimum is bounded above by $2 + \sqrt{2}$
     whereas the dual function is bounded below by $7/2 > 2 + \sqrt{2}$ for every $\mu \ge 0$).
   - *Compiled counterexamples*:
     - `Papers.arxiv_2401_17108.erratum_step3_not_convex_intendedDomain`
       (`Papers/arxiv_2401_17108/Benchmarks.lean`): exhibits an explicit $N = 18, K = 2, L = 3,
       \varsigma = 1, \xi = 5, F = 10$ rank-one Hermitian positive semidefinite configuration
       satisfying all standing assumptions and full `IsISSCFeasible` feasibility where
       `step3ExtractionObjective` is not concave on `IsStep3ExtractionFeasible`.
     - `Papers.arxiv_2401_17108.erratum_step3_strict_duality_gap_intendedDomain`
       (`Papers/arxiv_2401_17108/Benchmarks.lean`): exhibits an explicit $N = 18, K = 2, L = 3,
       \varsigma = 1, F = 10$ configuration with strict duality gap $2 + \sqrt{2} < 7/2$.
   - *Amended statement*: The feasible set of Problem (33) is convex for $\underline{\rho}_k > 0$
     and $F \ge 0$ (`convex_setOf_isStep3ExtractionFeasible`), and the maximization objective is
     concave on the feasible set when $d_k \le 0$ for all $k$
     (`concaveOn_step3ExtractionObjective_of_nonpos`); when $d_k \ge 0$ for all $k$, the objective
     is convex on $\{\rho : \forall k, \rho_k > 0\}$ (`convexOn_step3ExtractionObjective`). Any
     Step 3 feasible update that does not decrease `step3ExtractionObjective` still preserves SDR
     feasibility and monotonicity of Algorithm 1 (`slackSecrecyObjective_le_of_step3_update`).

## Source & Attribution

- **Title**: *Joint Semantic Communication and Target Sensing for 6G Communication System*
- **Author(s)**: Yinchao Yang, Mohammad Shikh-Bahaei, Zhaohui Yang, Chongwen Huang, Wei Xu, and
  Zhaoyang Zhang
- **Copyright**: Copyright © 2024 Yinchao Yang, Mohammad Shikh-Bahaei, Zhaohui Yang, Chongwen
  Huang, Wei Xu, and Zhaoyang Zhang (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2401.17108](https://arxiv.org/abs/2401.17108)
  (`arXiv:2401.17108v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2401_17108.lean`,
  `Papers/arxiv_2401_17108/**/*.lean`) and companion `README.md` is an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalizable definitions, analytical lemmas, optimization reformulations, convexity/concavity
results, first-order Taylor minorization bounds, alternating-optimization monotonicity theorems,
and benchmark comparisons in Sections II, III, IV, and Appendix A of `arXiv:2401.17108v1` are
formalized inside `namespace Papers.arxiv_2401_17108` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

**Scope notes**:
- The convexity and dual-method claim for Step 3 (Eq. (33), `ISAC.tex`, line 410) does not
  hold in the positive-secrecy operating regime; see `## Formalization Notes` for the exact analysis, compiling
  intended-domain counterexamples (`erratum_step3_not_convex_intendedDomain`,
  `erratum_step3_strict_duality_gap_intendedDomain`), and repaired concavity condition
  (`concaveOn_step3ExtractionObjective_of_nonpos`).
- Numerical simulation curves (Fig. 2 and the MUSIC spectrum plot in Fig. 3) and the randomized
  post-processing execution in Step 4 of Algorithm 1 (Gaussian randomization) are not replayed as
  numerical solver traces; instead, the analytical benchmark comparisons, user capability
  orderings, ULA sensing-only feasibility witness, and joint intended-domain satisfiability witness
  for the paper's $N = 18$-antenna, $K = 2$-user, $L = 3$-target parameter regime are proved
  directly.

## Section-to-Module Mapping

| Paper Section / Labels | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section II Signal Model (Eq. (1)–(10)) | `Papers/arxiv_2401_17108/SignalModel.lean` | Downlink CU/target/echo signals, ULA steering vector & rank-one matrix, transmit covariance identity via Bochner integration under uncorrelated unit-variance signals, transmit beampattern, Hermitian real-valuedness, and Frobenius trace-pairing identity. |
| Section II-A–D & Appendix A (Eq. (11)–(20), Lemma 1 (Eq. (14) / Appendix A), Eq. (21)–(22)) | `Papers/arxiv_2401_17108/SemanticAndSensing.lean` | Channel quadratic power, CU SINR, semantic rate, BLEU score & Lemma 1 (`extractionRatioLowerBound_le_of_bleuScore_ge`), eavesdropper SNR/rate, worst-case SSR reformulation, logarithmic computation power & convexity, sensing-only convex problem (`IsSensingOnlyFeasible`, feasible-set convexity, and objective concavity), and Frobenius beampattern mismatch & convexity. |
| Section III-A & III-B Surrogate (Eq. (23)–(30)) | `Papers/arxiv_2401_17108/ProblemAndSurrogate.lean` | Joint rank-one and SDR optimization problems, BLEU feasibility guarantee, auxiliary slack reformulation (lower bound, tightness, and exact equivalence in the nonnegative-secrecy regime), difference-of-logs identity, first-order Taylor minorization bounds, surrogate semantic-rate concavity, and surrogate SDR feasibility/minorization/tightness. |
| Section III-B Steps 1–3 & Algorithm 1 (Eq. (31)–(33), Algorithm 1) | `Papers/arxiv_2401_17108/AlternatingOptimization.lean` | Step 1 linearized eavesdropper equivalence, feasible-set convexity, and objective concavity; Step 2 feasible-set convexity, objective concavity, and closed-form global optimal slack profile; Step 3 QoS linearization, feasible-set convexity, objective convexity/non-concavity characterization, and repaired concavity condition; Algorithm 1 per-step and full-sweep monotonicity theorems. |
| Section IV & Step 3 Formalization Notes Counterexamples | `Papers/arxiv_2401_17108/Benchmarks.lean` | Non-semantic Benchmark 1 ($\rho_k = 1$), secrecy rate amplification, SNR dominance criterion, user capability ordering, ULA sensing-only non-vacuity witness at $N = 18, L = 3$, joint ISSC intended-domain satisfiability witness at $N = 18, K = 2, L = 3$, and Step 3 non-concavity & strict duality-gap counterexamples. |
| Umbrella export | `Papers/arxiv_2401_17108.lean` | Re-exports `SignalModel`, `SemanticAndSensing`, `ProblemAndSurrogate`, `AlternatingOptimization`, and `Benchmarks`. |

# Hypothesis Testing of Symmetry in Quantum Dynamics (`arXiv:2411.14292v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, protocol constructions, error bounds,
semidefinite programming duality, representation-theoretic lower bounds, and optimality results of
*"Hypothesis testing of symmetry in quantum dynamics"* (`arXiv:2411.14292v2`).

## Formalization Notes

This document records mathematical statement discrepancies noted while formalizing
Yu-Ao Chen, Chenghong Zhu, Keming He, Yingjian Liu, and Xin Wang,
*"Hypothesis testing of symmetry in quantum dynamics"*, `arXiv:2411.14292v2`
(`PRA_v2.tex`). Every item below corresponds to compiled text prior
to `\end{document}` and is accompanied by a compiling counterexample on the paper's canonical
unitary-group carriers in `Papers.arxiv_2411_14292.Errata` under standard Lean axioms, together
with the corresponding repair in `Papers.arxiv_2411_14292`.

---

### 1. Entrywise Complex Conjugation in the Measurement Choi Operator and Protocol Notation (`PRA_v2.tex:590, 599, 1597`)

- **Compiled location**: Main text Theorem 2, Eqs. (6)–(8) (`PRA_v2.tex:587–601`), and Appendix
  Section II.A, Theorem 4 (`PRA_v2.tex:1594–1608`).
- **Note**:
  1. Appendix Section I.A, Eq. (S1) (`PRA_v2.tex:1467`) fixes the Choi operator convention
     $\mathcal{J}_{\mathcal{N}}:= \sum_{i,j} |i\rangle\langle j|_{\mathcal{I}} \otimes
     \mathcal{N}(|i\rangle\langle j|)_{\mathcal{O}}$. For the binary projective measurement channel
     $\mathcal{M}_\psi(\rho) = \mathrm{Tr}(\rho |\psi\rangle\langle\psi|)\,|0\rangle\langle 0| +
     \mathrm{Tr}(\rho (I - |\psi\rangle\langle\psi|))\,|1\rangle\langle 1|$, evaluating on
     $|i\rangle\langle j|$ produces $\langle\psi|i\rangle\langle j|\psi\rangle =
     (|\psi\rangle\langle\psi|^*)_{i,j}$, so Eq. (S1) requires entrywise complex conjugation on
     $|\psi\rangle\langle\psi|$:
     \[
       \mathcal{J}_{\mathcal{M}_\psi} =
         |\psi\rangle\langle\psi|^* \otimes |0\rangle\langle 0| +
         (I - |\psi\rangle\langle\psi|^*) \otimes |1\rangle\langle 1|.
     \]
     Main text Eq. (6) and the corresponding Choi-operator display in Appendix Theorem 4 omit the
     complex conjugate $*$ on $|\psi\rangle\langle\psi|$ (which agrees when $|\psi\rangle$ has real
     entries in the computational basis, as in the paper's explicit qubit examples, but differs for
     complex common eigenstates, whereas Main text Eqs. (5) and (8) and the corresponding trace
     displays in Appendix Section II.A retain $|\psi\rangle\langle\psi|^*$ in
     $|\psi\rangle\langle\psi|^* \otimes |\psi\rangle\langle\psi|$).
  2. In Main text Eq. (8) (`PRA_v2.tex:599`), the Type-II error of the specific protocol
     $\mathcal{C}_\psi$ for an arbitrary common eigenstate $|\psi\rangle$ is written with the
     minimal-error symbol $\beta_0^{(m)}$ on the left-hand side, whereas the corresponding display
     in Appendix Theorem 4 (`PRA_v2.tex:1606`) writes $\beta(\mathcal{C}_\psi)$.
- **Counterexamples (`Papers.arxiv_2411_14292.Errata`)**:
  - For $d = 2$, $m = 1$, $\mu_0 = \mu_{\mathrm{SO}(2)}$ (`haarSO2Measure`), and
    $|\psi\rangle = (|0\rangle + i|1\rangle)/\sqrt{2}$ (`plusIState`), $|\psi\rangle$ is a unit
    common eigenstate (`norm_plusIState`, `isCommonEigenstate_plusIState`), yet
    `choiOperator_measureChannel_ne_literalMeasureChoi` shows
    $\mathcal{J}_{\mathcal{M}_\psi} \neq \mathcal{J}_{\mathrm{lit}}$, and
    `literalMeasureChoi_plusIState_typeIError_ne_zero` shows the unconjugated operator measures the
    orthogonal projector $|\psi^*\rangle\langle\psi^*|$ and incurs Type-I error $1 \neq 0$.
  - For $d = 2$, $m = 2$, $\mu_0 = \mu_D$, and $\mu_1 = \mu_U$, $|00\rangle$ (`zSymRepState 2`) is
    a normalized common eigenstate of $\mu_D$ whose protocol Type-II error is $1/3$, whereas
    $\beta_0^{(2)} \le 1/4$ (`commonEigenstate_trace_ne_optTypeIIError`).
- **Formalized statement**: `choiOperator_measureChannel` and `theorem_parallel_protocol` in
  `Papers.arxiv_2411_14292.BoundsAndOptimality` use `(stateProj ψ).map star` and state the
  Type-II error for `parallelProtocolComb ψ` as in Appendix Theorem 4.

---

### 2. Existence of Ancilla-Free Common Eigenstates for Odd-Slot Qubit T-Symmetry (`PRA_v2.tex:576–586, 647, 1619–1625`)

- **Compiled location**: Main text Theorem 1, Eq. (5) (`PRA_v2.tex:576–586`), Main text discussion
  of 3- and 5-slot T-symmetry (`PRA_v2.tex:647`), and Appendix Section II.A, Corollary 5, Eq. (S30)
  (`PRA_v2.tex:1619–1625`).
- **Note**: Theorem 1 and its Appendix counterpart Corollary 5 express the upper bound
  $\beta_{up}^{(m)}$ as a minimum over normalized states $|\psi\rangle \in \mathcal{H}_{d^m}$ that
  are common eigenstates of $U^{\otimes m}$ for $\mu_0$-almost all $U$, and `PRA_v2.tex:647` refers
  to Theorem 1's common-eigenstate bound when explaining why $m = 3$ and $m = 5$ do not improve over
  $m = 2$ and $m = 4$ in qubit T-symmetry testing ($\mu_0 = \mu_O$ on $\mathrm{O}(2)$). On the
  ancilla-free space $\mathcal{H}_{2^m} = (\mathbb{C}^2)^{\otimes m}$, however, no normalized
  common eigenstate of $\mathrm{O}(2)^{\otimes m}$ exists whenever $m$ is odd: the rotation
  $J = \begin{psmallmatrix} 0 & -1 \\ 1 & 0 \end{psmallmatrix} \in \mathrm{O}(2)$ and reflection
  $F = \begin{psmallmatrix} 1 & 0 \\ 0 & -1 \end{psmallmatrix} \in \mathrm{O}(2)$ satisfy
  $(J^{\otimes m})^2 = -I$ and $F^{\otimes m} J^{\otimes m} F^{\otimes m} = -J^{\otimes m}$ for
  odd $m$, ruling out simultaneous nonzero eigenvectors. Optimal zero-Type-I-error parallel
  protocols at odd $m$ instead prepare an $(m-1)$-slot state and discard the extra slot (a mixed
  parallel comb `discardLastSlotComb`).
- **Counterexample (`Papers.arxiv_2411_14292.Errata`)**:
  `not_exists_isCommonEigenstate_haarOrthogonal_odd` (with specializations
  `not_exists_isCommonEigenstate_haarOrthogonal_one`,
  `not_exists_isCommonEigenstate_haarOrthogonal_three`, and
  `not_exists_isCommonEigenstate_haarOrthogonal_five`) proves that for every odd $m$, there is no
  $\psi \in (\mathbb{C}^2)^{\otimes m}$ with $\|\psi\| = 1$ and
  `IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) m ψ`.
- **Formalized statement**: `optTypeIIError_zero_le_upperBoundZero`, `exists_upperBoundZero_attained`,
  and `unified_bounds_sandwich` in `Papers.arxiv_2411_14292.BoundsAndOptimality` include the
  explicit common-eigenstate existence hypothesis `∃ ψ, ‖ψ‖ = 1 ∧ IsCommonEigenstate μ₀ m ψ`, while
  odd-slot T-symmetry optimality (`m = 1, 3, 5`) is proved unconditionally in
  `Papers.arxiv_2411_14292.ExactOptimality` via `constAcceptComb` and `discardLastSlotComb`.

---

### 3. First Bell-Pair Matching in the 6-Slot T-Symmetry Protocol (`PRA_v2.tex:641, 1642, 1729`)

- **Compiled location**: Main text Table 1 (`PRA_v2.tex:641`), Appendix Example 1
  (`PRA_v2.tex:1642`), and Proof for Example 1 (`PRA_v2.tex:1729`).
- **Note**: The 6-slot T-symmetry input state is printed as
  \[
    |\psi_{\mathrm{lit}}\rangle =
      \frac{\sqrt{7}-2}{6}|\Phi^+\rangle_{05}|\Phi^+\rangle_{13}|\Phi^+\rangle_{24} +
      \frac{\sqrt{7}+1}{6}|\Phi^+\rangle_{01}|\Phi^+\rangle_{24}|\Phi^+\rangle_{35} +
      \frac{\sqrt{7}+1}{6}|\Phi^+\rangle_{02}|\Phi^+\rangle_{13}|\Phi^+\rangle_{45}.
  \]
  In this expression, the first matching $\{(0,5),(1,3),(2,4)\}$ shares the pair $\{2,4\}$ with the
  second matching and the pair $\{1,3\}$ with the third matching, yielding two-cycle overlaps of
  $1/2$ instead of single-6-cycle overlaps of $1/4$. Consequently,
  $\|\psi_{\mathrm{lit}}\|^2 = (41 - \sqrt{7})/36 \neq 1$, and even after normalizing
  $\hat{\psi}_{\mathrm{lit}} = \psi_{\mathrm{lit}} / \|\psi_{\mathrm{lit}}\|$, its Haar Type-II
  error strictly exceeds $1/10$. Transposing indices $3 \leftrightarrow 4$ in the first term gives
  $|\Phi^+\rangle_{05}|\Phi^+\rangle_{14}|\Phi^+\rangle_{23}$, making all three perfect matchings
  pairwise edge-disjoint and reproducing the exact polynomial amplitude of `PRA_v2.tex:1734` and
  Type-II error $1/10$.
- **Counterexample (`Papers.arxiv_2411_14292.Errata`)**:
  `norm_sq_literalTSymState6`, `norm_literalTSymState6_ne_one`,
  `literalTSymState6_trace_ne_one_tenth`, `normalizedLiteralTSymState6_typeIIError_gt`, and
  `normalizedLiteralTSymState6_typeIIError_ne`.
- **Formalized statement**: `tSymState6` (`tSym6Perm051423`) in
  `Papers.arxiv_2411_14292.TSymmetryProtocols` uses the edge-disjoint first matching
  $|\Phi^+\rangle_{05}|\Phi^+\rangle_{14}|\Phi^+\rangle_{23}$ and proves unit norm
  (`norm_tSymState6`), the exact amplitude of `PRA_v2.tex:1734` (`tSymState6_amplitude`), and exact
  Type-II error $1/10$ (`tSymState6_typeIIError_re`).

---

### 4. Classical Postprocessing Channel in the Naive Repetition Proposition (`PRA_v2.tex:1761`)

- **Compiled location**: Appendix Section II.D, Proposition 8 (`PRA_v2.tex:1758–1774`).
- **Note**: The $s$-qubit-to-1-qubit postprocessing channel is printed as
  $A(\rho_0, \dots, \rho_{s-1}) = |0\rangle\langle 0| - Z \prod_{j=0}^{s-1} \langle 1|\rho_j|1\rangle$,
  whose $|0\rangle\langle 0|$ entry equals $1 - \prod_{j=0}^{s-1} \langle 1|\rho_j|1\rangle$
  (accepting hypothesis $0$ whenever *at least one* sub-protocol outputs $0$, i.e., logical OR).
  For independent normalized common-eigenstate protocols, logical AND of acceptance is required so
  that the composite protocol accepts iff every sub-protocol outputs $0$, matching the claimed
  product Type-II error $\mathrm{Tr}[\Omega_{\mu_1}^{(m)}(|\psi\rangle\langle\psi|^* \otimes
  |\psi\rangle\langle\psi|)]$ in `PRA_v2.tex:1769` and all subsequent naive repetition examples
  (`PRA_v2.tex:1778–1842`).
- **Counterexample (`Papers.arxiv_2411_14292.Errata`)**:
  `literalPostprocessMat_zSymState1_two_expectation` shows that for $s = 2$ copies of the 1-slot
  Z-symmetry protocol $|\psi_0\rangle = |\psi_1\rangle = |0\rangle$ against $\mu_1 = \mu_U$ on
  $\mathrm{U}(2)$, the printed formula yields average $|0\rangle\langle 0|$ weight $2/3 \neq 1/3$.
- **Formalized statement**: `andPostprocessChannel`, `andPostprocessChannel_piKronecker`, and
  `naiveRepetition_protocol` in `Papers.arxiv_2411_14292.BoundsAndOptimality` use the logical-AND
  postprocessing channel $|1\rangle\langle 1| + \bigl(\prod_{j=0}^{s-1} \langle 0|\rho_j|0\rangle\bigr) Z$.

---

### 5. Dual SDP Constraint Subscripts in Appendix Lemma 10 (`PRA_v2.tex:1869`)

- **Compiled location**: Appendix Section III, Lemma 10, second display equation
  (`PRA_v2.tex:1868–1870`).
- **Note**: The dual SDP constraint in the lemma statement is printed as
  $\Omega_U^{(m)} - t \Omega_{\mu_1}^{(m)} \succeq 0$, whereas both Main text Eq. (10)
  (`PRA_v2.tex:615`) and the conclusion of the lemma's own proof (`PRA_v2.tex:1890`) state
  $\Omega_{\mu_1}^{(m)} - t \Omega_{\mu_0}^{(m)} \succeq 0$.
- **Counterexample (`Papers.arxiv_2411_14292.Errata`)**:
  `literalLowerBoundDualS48_counterexample` evaluates the printed constraint on $d = 2$, $m = 1$,
  $\epsilon = 0$, $\mu_0 = \mu_D$, and $\mu_1 = \mu_U$, where $\Omega_U^{(1)} = \Omega_{\mu_1}^{(1)}$
  yields dual value $1$, strictly exceeding both the primal SDP value $\le 1/2$ and the optimal
  Type-II error $\beta_0^{(1)} = 1/2$.
- **Formalized statement**: `lowerBoundDual` and `lowerBoundPrimal_eq_lowerBoundDual` in
  `Papers.arxiv_2411_14292.BoundsAndOptimality` formalize the dual constraint
  $\Omega_{\mu_1}^{(m)} - t \Omega_{\mu_0}^{(m)} \succeq 0$ matching `PRA_v2.tex:615, 1890`.

## Source & Attribution

- **Title**: *Hypothesis testing of symmetry in quantum dynamics*
- **Author(s)**: Yu-Ao Chen, Chenghong Zhu, Keming He, Yingjian Liu, Xin Wang
- **Copyright**: Copyright © 2025 Yu-Ao Chen, Chenghong Zhu, Keming He, Yingjian Liu, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14292 (`arXiv:2411.14292v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical vs. numerical and prose remarks**: Where the preprint notes numerical SDP evaluations
  in MATLAB/CVX/SDPT3 and Mathematica for $1 \le m \le 6$ (`PRA_v2.tex:668`), this formalization
  establishes analytical representation-theoretic proofs of the dual SDP lower bounds for all
  $m \in \mathbb{N}$ via $\mathrm{SU}(2)$ Clebsch–Gordan decomposition and Schur orthogonality,
  together with exact matching protocol evaluations for $1 \le m \le 6$ (qubit T-symmetry) and
  $1 \le m \le 5$ (qubit Z-symmetry). The concluding prose remark (`PRA_v2.tex:676`) conjecturing
  the existence of $\mathcal{O}(m^{-2})$ upper-bound protocols for arbitrary $m \to \infty$ is not
  assumed by any theorem in the paper; the matching $\Theta(m^{-2})$ lower bound is proved for all
  $m \in \mathbb{N}$.
- **Statement discrepancies**: Five statement/notation discrepancies in `arXiv:2411.14292v2` (with
  compiling genuine-carrier counterexamples and repairs) are documented in
  `## Formalization Notes` and formalized in `Papers.arxiv_2411_14292.Errata`.

## Mathematical Overview & Module Map

All paper-specific declarations reside inside `namespace Papers.arxiv_2411_14292` and are
exported through `Papers/arxiv_2411_14292.lean`:

- **`Papers/arxiv_2411_14292/Setup.lean`**:
  - $m$-fold unitary tensor powers (`unitaryTensorPow`), normalized Haar probability measures on
    $\mathrm{U}(d)$ (`haarUnitaryMeasure`), $\mathrm{O}(d)$ (`haarOrthogonalMeasure`), and
    $\mathrm{U}(1)^d$ (`haarDiagonalMeasure`), and 1- and 2-moment Haar twirling formulas
    (`momentTwirl_haarUnitary_one`, `momentTwirl_haarUnitary_two`).
  - Characterizations of T-symmetry (`IsTSymmetric`) and Z-symmetry (`IsZSymmetric`).
  - Quantum comb hierarchy (`IsParallelComb ⊆ IsSequentialComb ⊆ IsQuantumComb`), convexity,
    `parallelProtocolComb`, `discardLastSlotComb`, the performance operator `performanceOp`, and
    average Type-I / Type-II error probabilities (`typeIError`, `typeIIError`).
- **`Papers/arxiv_2411_14292/BoundsAndOptimality.lean`**:
  - Optimal Type-II error `optTypeIIErrorICO`, `optTypeIIErrorSeq`, and `optTypeIIErrorPar` across
    causal strategies, common eigenstates (`IsCommonEigenstate`), projective measurement channel
    `measureChannel`, parallel protocol theorem (`theorem_parallel_protocol`), and upper bound
    `upperBoundZero` (`optTypeIIError_zero_le_upperBoundZero`, `exists_upperBoundZero_attained`).
  - Primal–dual SDP lower bounds (`lowerBoundPrimal`, `lowerBoundDual`,
    `lowerBoundPrimal_eq_lowerBoundDual`) and quantum max-relative entropy lower bound
    (`theorem_maxRelativeEntropy_lower_bound`, `exists_maxRelativeEntropy_haarUnitary_lower_bound`).
  - Unified $(1 - \epsilon)$ error-tolerance proportionality (`optTypeIIError_le_one_sub_mul_zero`,
    `unified_bounds_sandwich`, `unified_optimality_eq`) and classical-AND naive repetition
    (`andPostprocessChannel`, `naiveRepetition_protocol`).
- **`Papers/arxiv_2411_14292/SU2Integration.lean`**:
  - Pauli sphere parametrization `pauliExpansionMat` and homeomorphism `su2OfSphereHomeomorph`
    ($S^3 \simeq_t \mathrm{SU}(2)$), Haar measure identification, reduction of phase-invariant
    $\mathrm{U}(2)$ moments to $S^3$, and paired-square $S^3 \to S^1 \to [0, 2\pi] \to [0, 1]$
    integral reductions (`su2_sphere_integral_eq`, `su2_sphere_integral_mvPolynomial`).
- **`Papers/arxiv_2411_14292/TSymmetryProtocols.lean`**:
  - Maximally entangled Bell state `bellPhiPlus`, transpose trick (`transpose_trick`), general
    $k$-pair Bell matching states (`bellMatchingState`), optimal qubit T-symmetry protocols
    `tSymState2` ($1/3$), `tSymState4` ($1/6$), and repaired `tSymState6` ($1/10$), and naive
    repetition protocols `tSymRepState` ($1/(2k+1)$) and `tSymRep42State` ($5/42$).
- **`Papers/arxiv_2411_14292/ZSymmetryProtocols.lean`**:
  - Constant Hamming-weight diagonal eigenstate criterion, optimal qubit Z-symmetry protocols
    `zSymState1` ($1/2$), `zSymState2` ($1/4$), `zSymState3` ($1/6$), `zSymState4` ($1/9$), and
    `zSymState5` ($1/12$), and naive repetition protocols `zSymRepState` ($1/(k+1)$),
    `zSymRep12State` ($3/16$), `zSymRep13State` ($2/15$), and `zSymRep22State` ($11/80$).
- **`Papers/arxiv_2411_14292/SU2ClebschGordan.lean` & `Papers/arxiv_2411_14292/SU2LowerBound.lean`**:
  - Unitary irreducible symmetric-power representations `symRep n` of $\mathrm{SU}(2)$, inductive
    Clebsch–Gordan trace decomposition on $(\mathbb{C}^2)^{\otimes m}$, and unconditional second-moment
    trace bounds `zSymmetry_trace_moment_lower_bound` and `tSymmetry_trace_moment_lower_bound` for
    all $m \in \mathbb{N}$.
- **`Papers/arxiv_2411_14292/ExactOptimality.lean`**:
  - Performance-operator Loewner dominance (`posSemidef_performanceOp_sub_zLowerConst`,
    `posSemidef_performanceOp_sub_tLowerConst`) for all $m \in \mathbb{N}$, exact optimality and
    equality of parallel, sequential, and indefinite-causal-order strategies across all
    $\epsilon \in [0, 1]$ (`zSymmetry_exact_optimality` for $1 \le m \le 5$,
    `tSymmetry_exact_optimality` for $1 \le m \le 6$), odd-slot no-improvement for $m = 3, 5$,
    strict entanglement advantage over naive repetition, and $\Theta(m^{-2})$ versus
    $\Theta(m^{-1})$ asymptotic scaling.
- **`Papers/arxiv_2411_14292/Errata.lean`**:
  - Genuine-carrier counterexamples and discrepancy witnesses corresponding to `## Formalization Notes`.

Supporting paper-independent foundations added in `PaperLib/`:
- `PaperLib.InformationTheory.QuantumChannel.LinkProduct`: partial transpose, flat Choi operator
  bridge, and Chiribella–D'Ariano–Perinotti link product calculus.
- `PaperLib.InformationTheory.QuantumEntropy.MaxRelativeEntropy`: Datta quantum max-relative
  entropy $D_{\max}(P \| Q)$ and primal–dual semidefinite programming strong duality.

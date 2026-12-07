# Cyclic Measurements and Simplified Quantum State Tomography (`arXiv:2404.18847v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Cyclic measurements and simplified quantum state tomography* (`arXiv:2404.18847v4`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All paper-specific declarations live inside `namespace Papers.arxiv_2404_18847`, while the paper-independent finite-field / iterated-quadratic theory of Wiedemann's self-reciprocal polynomials over $\mathbb{F}_2$ lives in `PaperLib.FieldTheory.Finite.IteratedQuadratic`.

## Formalization Notes

This section records mathematical statement and formula discrepancies observed in the source preprint (`arXiv:2404.18847v4`, *Cyclic measurements and simplified quantum state tomography* by Victor Gonzalez Avella, Jakub Czartowski, Dardo Goyeneche, and Karol Życzkowski) together with compiling counterexamples and amended statements in `Papers.arxiv_2404_18847`.

### 1. Construction 1 (Section 2) — Scaling Prefactor and Product Order

- **Printed statement (`arXiv:2404.18847v4`, Section 2)**:
  For $n' = 2^n$ qubits ($d = 2^{2^n}$), Construction 1 defines
  $$U_{2^n} = 2^{\frac{n-1}{2}}\,\mathrm{diag}[U_{2^{n-1}}]\,\bigl(U_{2^{n-1}} \otimes U_{2^{n-1}}\bigr)$$
  recursively from the single-qubit cyclic MUB $U_1$ in Eq. (1).
- **Discrepancies**:
  1. **Unitarity prefactor**: Every entry of $U_{2^{n-1}}$ has squared modulus $2^{-2^{n-1}}$, so making $\mathrm{diag}[U_{2^{n-1}}]$ unitary requires multiplying by $\sqrt{2^{2^{n-1}}} = 2^{2^{n-2}}$ rather than $2^{(n-1)/2}$. For $n = 1$ ($d = 4$), $2^{(1-1)/2} = 1$ (`seyfarthUnitaryUnscaledOne` in [`Papers/arxiv_2404_18847/SeyfarthMUB.lean`](Papers/arxiv_2404_18847/SeyfarthMUB.lean)), which fails unitarity with $(U U^\dagger)_{0,0} = 1/2 \ne 1$.
  2. **Left vs. right product order**: Even after replacing the scalar prefactor by $\sqrt{2^{2^{n-1}}}$ (`seyfarthUnitary`), left-multiplying $\mathrm{diag}[U_{2^{n-1}}](U_{2^{n-1}} \otimes U_{2^{n-1}})$ fails to generate cyclic MUBs at $n = 2$ ($d = 16$): its $8 \times 8$ symplectic Clifford matrix `leftSymplecticMat 2` over $\mathbb{F}_2$ satisfies `(leftSymplecticMat 2) ^ 15 = 1`, forcing `(seyfarthUnitary 2) ^ 15` to commute up to phase with a non-identity diagonal Pauli-$Z$ matrix and therefore have vanishing entries, contradicting unbiasedness with the computational basis.
- **Counterexamples**:
  - `seyfarthUnitaryUnscaledOne_not_mem_unitaryGroup` (`seyfarthUnitaryUnscaledOne ∉ Matrix.unitaryGroup (Fin 4) ℂ`).
  - `not_isCyclicMUB_seyfarthUnitary_two` (`¬ IsCyclicMUB 16 (seyfarthUnitary 2)`).
- **Amended formalization**:
  Following Seyfarth's thesis (`arXiv:1907.02726`), the right-product ordering `seyfarthRightUnitary` $(U_{2^{n-1}} \otimes U_{2^{n-1}})\,\sqrt{2^{2^{n-1}}}\,\mathrm{diag}[U_{2^{n-1}}]$ is always unitary (`seyfarthRightUnitary_mem_unitaryGroup`) and satisfies `isCyclicMUB_seyfarthRightUnitary_iff : IsCyclicMUB (2 ^ (2 ^ n)) (seyfarthRightUnitary n) ↔ Polynomial.WiedemannConjectureAt n`. This yields cyclic MUBs and cyclic $2$-designs unconditionally for all $0 \le n \le 4$, i.e. $d \in \{2, 4, 16, 256, 65536\}$ (`seyfarthRightUnitary_isCyclicMUB_of_le_four`, `seyfarthRightUnitary_isCyclicDesign_two_of_le_four`).

### 2. Lemma 1 (Section 2) — Bistochasticity Constraint and Unitary Lift

- **Printed statement and proof (`arXiv:2404.18847v4`, Section 2)**:
  For the two-valued circulant matrix $B_{\alpha\beta} = a(1 - \delta_{\alpha\beta}) + b\,\delta_{\alpha\beta}$ of order $d$, Lemma 1 writes $a, b \ge 0$ with $a^2 + b^2 = 1$, and its proof writes $U = \sqrt{a}\,\mathfrak{D} + \sqrt{b}\,(H - \mathfrak{D})$, where $\mathfrak{D}_{\alpha\alpha} = H_{\alpha\alpha}$.
- **Discrepancies**:
  1. Each row and column of $B$ contains one diagonal entry $b$ and $d - 1$ off-diagonal entries $a$, so bistochasticity requires $(d - 1)a + b = 1$ rather than $a^2 + b^2 = 1$.
  2. In the unitary lift, $\mathfrak{D}$ occupies the diagonal positions (squared modulus $b$) and $H - \mathfrak{D}$ occupies the off-diagonal positions (squared modulus $a$), so the factors $\sqrt{a}$ and $\sqrt{b}$ are interchanged in the proof's formula.
- **Counterexamples (`Papers/arxiv_2404_18847/Constructions.lean`)**:
  - `not_mem_doublyStochastic_twoValuedCirculant_three_fifths`: at $d = 2$ with $(a, b) = (3/5, 4/5)$, $a^2 + b^2 = 1$ holds yet $a + b = 7/5 \ne 1$ and `twoValuedCirculantMat 2 (3/5) (4/5) ∉ doublyStochastic ℝ (Fin 2)`.
  - `not_mem_unitaryGroup_printed_lem10_lift_dim_four`: at $d = 4$, taking the Paley skew-Hadamard matrix `paleyMatrixFin 3` (embedded as a genuine robust complex Hadamard matrix $H$) and valid bistochastic weights $(a, b) = (1/5, 2/5)$ with $3a + b = 1$, the printed formula $U = \sqrt{a}\,\mathfrak{D} + \sqrt{b}\,(H - \mathfrak{D})$ has $(U U^\dagger)_{0,0} = 7/5 \ne 1$, so $U \notin \mathcal{U}(4)$.
- **Amended formalization**:
  [`twoValuedCirculantUnitary`](Papers/arxiv_2404_18847/Constructions.lean) defines $U = \sqrt{b}\,\mathfrak{D} + \sqrt{a}\,(H - \mathfrak{D})$ under the hypothesis $(d - 1)a + b = 1$ ($a, b \ge 0$), proving `twoValuedCirculantMat_mem_doublyStochastic` and `isUnistochastic_twoValuedCirculant_of_robustComplexHadamard`.

### 3. Section 3.1 Canonical Two-Amplitude Family — Normalization

- **Printed formula (`arXiv:2404.18847v4`, Section 3.1)**:
  After Theorem 9, the text displays
  $$\left\{a = \frac{-d + \sqrt{d+1} + 1}{d\sqrt{d+1}},\; b = \frac{1}{d - \sqrt{d+1} + 1}\right\}.$$
- **Note**:
  At $d = 3$, these expressions evaluate to $a = 0$ and $b = \frac{1}{2}$, failing the simplex/bistochasticity normalization $(d - 1)a + b = 1$ (giving $2 \cdot 0 + \tfrac{1}{2} = \tfrac{1}{2} \ne 1$). Moreover, in $U = \sqrt{b}\,\mathfrak{D} + \sqrt{a}\,(H - \mathfrak{D})$ these entries correspond to the squared moduli (probabilities) rather than linear amplitudes.
- **Counterexample (`Papers/arxiv_2404_18847/Constructions.lean`)**:
  - `printed_amplitudes_not_sum_one_dim_three`: verifies $((3 : \mathbb{R}) - 1)a + b \ne 1$ directly at $d = 3$.
- **Amended formalization**:
  [`canonicalSimplexTwoDesignOffProb`](Papers/arxiv_2404_18847/Constructions.lean) ($a = \frac{\sqrt{d+1} - 1}{d\sqrt{d+1}}$) and [`canonicalSimplexTwoDesignDiagProb`](Papers/arxiv_2404_18847/Constructions.lean) ($b = \frac{d + \sqrt{d+1} - 1}{d\sqrt{d+1}}$) satisfy $a, b \ge 0$, $(d - 1)a + b = 1$, $b^2 + (d - 1)a^2 = \frac{2}{d+1}$, and yield an exact $d$-point simplex $2$-design for every $d \ge 2$ (`isSimplexDesign_two_of_twoValuedCirculant_unitary`).

### 4. Proposition 14 (Section 3.1, Eq. (14)) — Average Rényi-$2$ Uncertainty Bound

- **Printed statement (`arXiv:2404.18847v4`, Section 3.1)**:
  For a unitary $U$ generating a cyclic $t$-design of $k + 1$ orthonormal bases, Eq. (14) writes
  $$\frac{1}{k+1}\sum_{j=1}^{k+1} H_j \ge \log_2(k + 1) - 1.$$
- **Note**:
  The Sussman–Wootters average Rényi-$2$ entropic uncertainty lower bound for a $2$-design of orthonormal bases in $\mathcal{H}_d$ depends on the Hilbert-space dimension $d$ ($\log_2(d + 1) - 1$) rather than the number of bases $k + 1$, and requires $t \ge 2$. When $k > d$, the printed right-hand side $\log_2(k + 1) - 1$ strictly exceeds the true value $\log_2(d + 1) - 1$ attained by any eigenvector of $U$. (The two expressions agree when $k = d$, i.e. for cyclic MUBs.)
- **Counterexample (`Papers/arxiv_2404_18847/MUBAndUncertainty.lean`)**:
  - `exists_cyclicDesign_two_three_avgRenyiTwoEntropy_lt`: at $d = 2, k = 3$ ($4$ bases), the Appendix A Bloch-cone unitary `qubitConeUnitary (Real.arcsin (Real.sqrt (2 / 3))) (π / 2)` generates a cyclic $2$-design (indeed a cyclic $3$-design) whose unit eigenvector achieves $\frac{1}{4}\sum_{j=0}^3 H_j = \log_2 3 - 1 < \log_2(3 + 1) - 1 = 1$.
- **Amended formalization**:
  Assuming `IsCyclicDesign d k 2 U` (`t = 2`), [`sussman_wootters_avgRenyiTwoEntropy_ge`](Papers/arxiv_2404_18847/MUBAndUncertainty.lean) proves `Real.logb 2 ((d : ℝ) + 1) - 1 ≤ avgRenyiTwoEntropy d k U φ` for all unit states `φ`, and [`avgRenyiTwoEntropy_eq_of_eigenvector`](Papers/arxiv_2404_18847/MUBAndUncertainty.lean) proves equality for every unit eigenvector of $U$.

### 5. Theorem 16 (Section 3.2, Eq. (18) & Appendix F) — Error Scaling Factor $\langle\varepsilon\rangle$

- **Printed formula (`arXiv:2404.18847v4`, Section 3.2 & Appendix F)**:
  Theorem 16 (Eq. (18)) and the concluding formula of Appendix F state $\langle\varepsilon\rangle = \frac{2(d - 1)}{k + 1}$.
- **Note**:
  Appendix F derives the exact average frame potential
  $$\langle F_2 \rangle = \frac{1}{\binom{d+1}{2}} + \frac{d - 1}{d(d + 1)(k + 1)}.$$
  Matching Definition 10 ($F_2 = \frac{1 + \varepsilon}{\binom{d+1}{2}}$ with $\binom{d+1}{2} = \frac{d(d+1)}{2}$) gives
  $$\langle\varepsilon\rangle = \frac{\binom{d+1}{2}(d - 1)}{d(d + 1)(k + 1)} = \frac{d - 1}{2(k + 1)},$$
  which differs from the printed $\frac{2(d - 1)}{k + 1}$ by a factor of $4$.
- **Counterexample (`Papers/arxiv_2404_18847/RandomHamiltonians.lean`)**:
  - `avgRandomPhaseFramePotential_two_ne_printed_eps_two_zero`: at $d = 2, k = 0$ with the simplex-$2$-design eigenbasis `qubitSimplexTwoDesignBasis` $\in \mathcal{U}(2)$, the exact $[0, 2\pi)^2$ phase-averaged frame potential is $\frac{1}{2} = (1 + \frac{1}{2}) W(2, 2)$ ($\langle\varepsilon\rangle = \frac{1}{2}$), whereas the printed formula gives $\langle\varepsilon\rangle = 2$ and $(1 + 2) W(2, 2) = 1 \ne \frac{1}{2}$.
- **Amended formalization**:
  [`avgRandomPhaseFramePotential_two`](Papers/arxiv_2404_18847/RandomHamiltonians.lean) proves the Appendix F average frame potential formula unconditionally and [`avgRandomPhaseFramePotential_two_eq_welch`](Papers/arxiv_2404_18847/RandomHamiltonians.lean) proves `phaseAvg ... = (1 + randomPhaseDesignEps d k) * welchBound d 2` with `randomPhaseDesignEps d k = ((d : ℝ) - 1) / (2 * ((k : ℝ) + 1))`.

### 6. Appendix B.1 — Cubic-Moment Cost Formula

- **Printed formula (`arXiv:2404.18847v4`, Appendix B.1)**:
  Appendix B.1 expresses the cubic-moment cost $F(\phi)$ on the parametric 3-point simplex $2$-design family in $\Delta_3$ as $\frac{\sin^2\phi}{46656} + \frac{\sqrt{6}\sin\phi}{19440} + \frac{59641}{1555200}$.
- **Note**:
  Evaluating `baladramCost (dim3SimplexTwoDesignFamily φ)` gives the exact expression $\frac{100\cos^2(3\phi) + 280\cos(3\phi) + 187}{194400}$, which respects the $2\pi/3$ cyclic symmetry in $\phi$ and disagrees numerically with the printed right-hand side (e.g. at $\phi = 0$, $\frac{567}{194400} \ne \frac{59641}{1555200}$).
- **Counterexample (`Papers/arxiv_2404_18847/DimThree.lean`)**:
  - `printedBaladramEq35Rhs_zero_ne`: verifies `printedBaladramEq35Rhs 0 ≠ baladramCost (dim3SimplexTwoDesignFamily 0)`.
- **Amended formalization**:
  [`baladramCost_dim3Family_eq`](Papers/arxiv_2404_18847/DimThree.lean) and [`baladramCost_dim3Family_ge`](Papers/arxiv_2404_18847/DimThree.lean) prove the exact closed form and its global minimum $\frac{7}{194400} > 0$, preserving the main nonexistence conclusion `not_exists_three_point_simplexDesign_three_dim_three` unconditionally.

### 7. Appendix D — Reduced Symmetry Equation Coefficient

- **Printed equation (`arXiv:2404.18847v4`, Appendix D)**:
  From the $\alpha = \beta$ symmetry-reduced equation for the fourth-moment matrix kernel, Appendix D prints $A_1 + \frac{(d - 1)(d + 2)}{3(d + 3)} A_2 = 0$.
- **Note**:
  Substituting the exact degree-$4$ simplex moments via Eq. (5) yields diagonal entry $\frac{4(d + 5)}{d(d + 1)(d + 2)(d + 3)}$ on $A_1$ and $\frac{2(d - 1)(d + 4)}{d(d + 1)(d + 2)(d + 3)}$ on $A_2$, so dividing by the $A_1$ coefficient gives $A_1 + \frac{(d - 1)(d + 4)}{2(d + 5)} A_2 = 0$ rather than $A_1 + \frac{(d - 1)(d + 2)}{3(d + 3)} A_2 = 0$.
- **Counterexample (`Papers/arxiv_2404_18847/SimplexMoments.lean`)**:
  - `printed_eqD5_coeff_ne_true_dim_two`: at $d = 2$ with $(A_1, A_2) = (-4/15, 1)$, the printed equation equals $0$, whereas $\frac{(2 - 1)(2 + 2)}{3(2 + 3)} = \frac{4}{15} \ne \frac{3}{7} = \frac{(2 - 1)(2 + 4)}{2(2 + 5)}$ and `simplexFourthMomentOp 2 X 0 0 ≠ 0`.
- **Amended formalization**:
  [`simplexFourthMomentOp_const_off_diag`](Papers/arxiv_2404_18847/SimplexMoments.lean), [`appendixD_symmetry_system_unique_zero`](Papers/arxiv_2404_18847/CyclicBounds.lean), and [`finrank_range_simplexFourthMomentOp`](Papers/arxiv_2404_18847/SimplexMoments.lean) derive the exact reduced system, prove $A_1 = A_2 = 0$, and establish $\operatorname{rank}(M) = \binom{d+1}{2}$ for all $d \ge 2$.

## Source & Attribution

- **Title**: *Cyclic measurements and simplified quantum state tomography*
- **Author(s)**: Victor Gonzalez Avella, Jakub Czartowski, Dardo Goyeneche, Karol Życzkowski
- **Copyright**: Copyright © 2025 Victor Gonzalez Avella, Jakub Czartowski, Dardo Goyeneche, Karol Życzkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18847 (`arXiv:2404.18847v4`); DOI: https://doi.org/10.22331/q-2025-06-04-1763; Quantum 9, 1763 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjectures 7, 8, 12, and Appendix D Conjecture 18 are formalized as explicit `Prop` predicates (`NoSimplexThreeDesignConjecture`, `CyclicDesignDegreeLeTwoConjecture`, `CyclicTwoDesignAllDimConjecture`, `SimplexDesignCardLowerBoundConjecture`), alongside `noSimplexThreeDesignConjecture_implies_cyclic_deg_le_two`. (Conjecture 8 prints "exists for $t = 1$ or $t = 2$", whereas its preceding derivation and follow-up remark clarify that the intended corollary of Conjecture 7 is $t \le 2$ only, matching `CyclicDesignDegreeLeTwoConjecture`; Conjecture 12 is formalized for all dimensions $d \ge 2$ matching its surrounding discussion rather than its repeated infinite-family wording from Theorem 11.) Wiedemann's root-order conjecture is likewise defined as `Polynomial.WiedemannConjectureAt` / `Polynomial.WiedemannConjecture`, with unconditional proofs for $0 \le n \le 4$ ($d \in \{2, 4, 16, 256, 65536\}$).

## Scope & Coverage

- **Analytical coverage**: Formalizes all mathematical definitions, observations, lemmas, propositions, theorems, corollaries, and proofs from the paper (Section 2, Section 3.1, Section 3.2, and Appendices A–F), reusing canonical `Mathlib` and `PaperLib` carriers (`stdSimplex`, `doublyStochastic`, `Orthonormal`, `Matrix.circulant`, `Matrix.IsDensityMatrix`, `ContinuousLinearMap`, `ProbabilityTheory.IsProbDist`, `MeasureTheory.integral_fintype_prod_eq_prod`, `Nat.mianChowlaSeq`, `Set.IsAddSidon`, `Finset.IsDifferenceSet`, `Finset.IsPlanarDiffSet`, and `Polynomial.wiedemannPoly`).
- **Non-theorem numerical and schematic content**: Rounded floating-point matrices and heuristic numerical optimization outputs in Section 3.3 (Table 2 numerical entries for $d = 4$, $k \in \{6, 7, 8, 10, 11\}$), Appendices G and H (`V_5, V_6, V_7` and numerical $4 \times 4$ matrices), the numerical nonexistence remark for a difference set at $d = 5, k = 21$, and schematic diagrams (Figures 1 and 2) are outside the formal theorem scope. The analytical entries of Table 2 ($d = 3, k = 3$ impossibility, cyclic MUBs at $d = 2$ and $d = 4$, and $k \ge d(d - 1)$ difference-set constructions) are proved formally.
- **Source discrepancies**: Seven mathematical statement or formula discrepancies found during formalization are documented with compiling genuine-carrier counterexamples and amended theorems in [Formalization Notes](#formalization-notes).

## Module Map

### Reusable Finite-Field Prerequisite
- [`PaperLib/FieldTheory/Finite/IteratedQuadratic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/Finite/IteratedQuadratic.lean): Meyn's irreducibility criterion over $\mathbb{F}_2$, Wiedemann's iterated self-reciprocal polynomials `Polynomial.wiedemannPoly`, quadratic extension tower `FiniteField.WiedemannTower`, Fermat-number order divisibility, `Polynomial.WiedemannConjectureAt` / `Polynomial.WiedemannConjecture` (proved unconditionally for $0 \le n \le 4$), and block-matrix field embedding `Matrix.wiedemannMat`.

### Paper Formalization Modules
- [`Papers/arxiv_2404_18847.lean`](Papers/arxiv_2404_18847/): Root umbrella exporting all 11 paper modules.
- [`Papers/arxiv_2404_18847/Defs.lean`](Papers/arxiv_2404_18847/Defs.lean): Canonical definitions for MUBs, cyclic MUBs, projective $t$-designs, Welch bound, simplex $t$-designs, cyclic designs, state decoherence, unistochastic matrices, robust/skew complex Hadamard matrices, and $\varepsilon$-approximate $t$-designs.
- [`Papers/arxiv_2404_18847/WelchBound.lean`](Papers/arxiv_2404_18847/WelchBound.lean): Symmetric subspace projector trace, Welch bound and saturation characterization, balanced-polynomial equivalence, simplex-monomial characterization, single-qubit cyclic MUB (`qubitCyclicMUBMat`), and positive/negative witnesses.
- [`Papers/arxiv_2404_18847/SimplexMoments.lean`](Papers/arxiv_2404_18847/SimplexMoments.lean): Flat Lebesgue integration over the simplex (`normalizedSimplexIntegral_monomial`), fourth-moment operator `simplexFourthMomentOp` of rank $\binom{d+1}{2}$ (Appendix D), and disproof of $d$-point simplex $4$-designs (`not_forall_fourth_moment_eq_of_card_le`).
- [`Papers/arxiv_2404_18847/DifferenceSets.lean`](Papers/arxiv_2404_18847/DifferenceSets.lean): Modular $(\nu, K, \lambda)$-difference sets, Golomb bound `K(K - 1) + 1 ≤ ν`, bridges to `Set.IsAddSidon` / `Finset.IsDifferenceSet` / `Finset.IsPlanarDiffSet`, $(7, 3, 1)$ and Singer sets, dyadic difference sets `twoPowDiffSet`, Mian–Chowla cubic upper bound, infinitely many primes $p \equiv 3 \pmod 4$, and Paley skew-Hadamard matrices `paleyMatrixFin`.
- [`Papers/arxiv_2404_18847/CyclicBounds.lean`](Papers/arxiv_2404_18847/CyclicBounds.lean): Decoherence necessity and no-go criterion (Observation 2, Corollary 3, Theorem 4), $t \le 3$ bound (Theorem 6, Appendix D), qubit $2 \to 3$ cyclic design upgrade and Bloch-cone characterization (Theorem 5, Appendix A), and Conjectures 7, 8, 12, and 18.
- [`Papers/arxiv_2404_18847/MUBAndUncertainty.lean`](Papers/arxiv_2404_18847/MUBAndUncertainty.lean): Bounds $d \le |s|$ and $d \le k$, Bloch-hypersphere MUB equivalence for $d + 1$ bases (Proposition 13), cyclic $2$-design characterization at $k = d$, and corrected Sussman–Wootters average Rényi-$2$ entropic uncertainty bound (Proposition 14).
- [`Papers/arxiv_2404_18847/Constructions.lean`](Papers/arxiv_2404_18847/Constructions.lean): Corrected robust Hadamard unistochasticity (Lemma 1), canonical two-valued simplex $2$-design probabilities, difference-set cyclic $1$- and $2$-design constructions (Theorem 9, Observation 10, Appendix E), and infinite-dimension existence (Theorem 11).
- [`Papers/arxiv_2404_18847/SeyfarthMUB.lean`](Papers/arxiv_2404_18847/SeyfarthMUB.lean): Printed Construction 1 (`seyfarthUnitary`, `seyfarthUnitaryUnscaledOne`) with $n = 1$ unitarity and $n = 2$ cyclic-MUB counterexamples, repaired right-product `seyfarthRightUnitary`, Clifford–Wiedemann equivalence `isCyclicMUB_seyfarthRightUnitary_iff`, and unconditional cyclic MUBs for $0 \le n \le 4$ ($d \in \{2, 4, 16, 256, 65536\}$).
- [`Papers/arxiv_2404_18847/ApproxDesigns.lean`](Papers/arxiv_2404_18847/ApproxDesigns.lean): Operator-norm bound `approxDesign_clm_opNorm_le` (Theorem 15), implementation time `tomographyTotalTime_eq_sum`, and linear state-tomography bounds `linearTomographyReconstruct_clm_opNorm_le_of_oneDesign` / `cyclicLinearTomographyReconstruct_clm_opNorm_le` (Corollary 17, Appendix F.1).
- [`Papers/arxiv_2404_18847/RandomHamiltonians.lean`](Papers/arxiv_2404_18847/RandomHamiltonians.lean): Normalized $[0, 2\pi)^d$ product Lebesgue average of the frame potential for random-eigenvalue cyclic ensembles `avgRandomPhaseFramePotential_two` and `avgRandomPhaseFramePotential_two_eq_welch` (Theorem 16, Appendix F).
- [`Papers/arxiv_2404_18847/DimThree.lean`](Papers/arxiv_2404_18847/DimThree.lean): Full classification of 3-point simplex $2$-designs in $\Delta_3$ (`dim3SimplexTwoDesignFamily`, Appendix B), aligned and golden eigenbases, nonexistence of 3-point simplex $3$-designs in $\Delta_3$ (`not_exists_three_point_simplexDesign_three_dim_three`, Appendix B.1), and nonexistence of cyclic MUBs in $d = 3$ (`not_isCyclicMUB_three`, Appendix C).

## Source-to-Lean Correspondence Summary

| Source item (`arXiv:2404.18847v4`) | Primary Lean declaration(s) |
|:--- |:--- |
| Section 2, Definitions 1–2 (MUBs and Cyclic MUB) | `IsUnbiasedBasisPair`, `IsMUB`, `IsCyclicMUB`, `qubitCyclicMUBMat_isCyclicMUB` |
| Section 2, Construction 1 and Eq. (1) | `seyfarthRightUnitary`, `isCyclicMUB_seyfarthRightUnitary_iff`, `seyfarthRightUnitary_isCyclicMUB_of_le_four` (repaired; see `## Formalization Notes`) |
| Section 2, Definition 3 and Eq. (4) (Welch bound) | `IsComplexProjectiveDesign`, `isComplexProjectiveDesign_iff_welchBound_eq`, `isComplexProjectiveDesign_iff_balancedPoly` |
| Section 2, Definition 4 and Eq. (5) (Simplex $t$-design) | `IsSimplexDesign`, `isSimplexDesign_iff_monomials`, `normalizedSimplexIntegral_monomial` |
| Section 2, Definitions 5–6 (Cyclic measurements and decoherence) | `cyclicMeasurementVectors`, `IsCyclicDesign`, `decohereState` |
| Section 2, Definition 7 (Difference sets) | `IsDifferenceSet`, `IsLambdaOneDifferenceSet`, `card_mul_pred_add_one_le_of_isDifferenceSet_one`, `exists_singerDifferenceSet`, `mianChowlaSeq_cast_le_cubic` |
| Section 2, Definitions 8–9 (Bistochastic and unistochastic matrices) | `IsUnistochastic`, `IsComplexHadamard`, `IsRobustComplexHadamard`, `IsSkewHadamard` |
| Section 2, Lemma 1 (Robust Hadamard unistochasticity) | `isUnistochastic_twoValuedCirculant_of_robustComplexHadamard` (repaired; see `## Formalization Notes`) |
| Section 3.1, Observation 2 & Corollary 3 (Decoherence no-go) | `IsComplexProjectiveDesign.isSimplexDesign_decohereEnsemble`, `not_isComplexProjectiveDesign_of_not_isSimplexDesign_decohere` |
| Section 3.1, Theorem 4 (Eigenbasis decoherence) | `IsCyclicDesign.isSimplexDesign_eigenbasis_decohere` |
| Section 3.1, Theorem 5 & Appendix A ($d = 2$ cyclic $3$-designs) | `isCyclicDesign_three_of_two_dim_two`, `not_isCyclicDesign_four_dim_two`, `isCyclicDesign_three_qubitConeUnitary_iff` |
| Section 3.1, Theorem 6 & Appendix D ($t \le 3$ degree bound) | `finrank_range_simplexFourthMomentOp`, `not_isCyclicDesign_of_gt_three` (Appendix D note in `## Formalization Notes`) |
| Section 3.1 & Appendix D, Conjectures 7, 8, 12, and 18 | `NoSimplexThreeDesignConjecture`, `CyclicDesignDegreeLeTwoConjecture`, `CyclicTwoDesignAllDimConjecture`, `SimplexDesignCardLowerBoundConjecture`, `noSimplexThreeDesignConjecture_implies_cyclic_deg_le_two` |
| Section 3.1, Theorem 9, Observation 10, Theorem 11 & Appendix E | `isCyclicDesign_one_of_injective_phases`, `isCyclicDesign_two_of_diffSet`, `isCyclicDesign_two_mianChowlaSeq`, `exists_gt_dim_isCyclicDesign_two` |
| Section 3.1, Proposition 13 ($d + 1$ bases as MUBs) | `isComplexProjectiveDesign_two_bases_iff_isMUB`, `isCyclicDesign_two_eq_dim_iff_isCyclicMUB` |
| Section 3.1, Proposition 14 & Eq. (14) (Average Rényi-$2$ bound) | `sussman_wootters_avgRenyiTwoEntropy_ge`, `avgRenyiTwoEntropy_eq_of_eigenvector` (repaired; see `## Formalization Notes`) |
| Section 3.2, Definition 10 & Theorem 15 (Approximate designs) | `IsApproxComplexProjectiveDesign`, `approxDesign_clm_opNorm_le` |
| Section 3.2, Theorem 16, Eq. (18) & Appendix F | `avgRandomPhaseFramePotential_two`, `avgRandomPhaseFramePotential_two_eq_welch` (repaired; see `## Formalization Notes`) |
| Section 3.2, Corollary 17 & Appendix F.1 (Linear tomography) | `tomographyTotalTime_eq_sum`, `linearTomographyReconstruct_clm_opNorm_le_of_oneDesign`, `cyclicLinearTomographyReconstruct_clm_opNorm_le` |
| Appendices B & B.1 ($d = 3$ simplex $2$-designs and $3$-design obstruction) | `exists_dim3SimplexTwoDesignFamily_eq_of_isSimplexDesign`, `dim3AlignedEigenbasis`, `dim3GoldenEigenbasis`, `not_exists_three_point_simplexDesign_three_dim_three` |
| Appendix C (No cyclic MUBs in $d = 3$) | `not_isComplexHadamard_of_eigenbasis_decohere_isSimplexDesign_two`, `not_isCyclicDesign_two_of_unbiased_one`, `not_isCyclicDesign_three_three_two`, `not_isCyclicMUB_three` |

## Verification

Verified with zero `sorry` and under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using:

```bash
lake build PaperLib.FieldTheory.Finite.IteratedQuadratic
lake exe runLinter --no-build PaperLib.FieldTheory.Finite.IteratedQuadratic
lake exe module-system Papers.arxiv_2404_18847 PaperLib.FieldTheory.Finite.IteratedQuadratic
lake exe axioms --module Papers.arxiv_2404_18847
lake exe axioms --module PaperLib.FieldTheory.Finite.IteratedQuadratic
```

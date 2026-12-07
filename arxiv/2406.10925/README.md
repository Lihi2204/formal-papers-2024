# Formalization of `arXiv:2406.10925v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chung-Ru Lee, *Determination of the Hamiltonian from the Equations of Motion with Illustration from Examples* (`arXiv:2406.10925v2`).

## Source & Attribution

- **Title**: *Determination of the Hamiltonian from the Equations of Motion with Illustration from Examples*
- **Author(s)**: Chung-Ru Lee
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2406.10925 (`arXiv:2406.10925v2`); arXiv math-ph (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, constructive factorizations, dynamical examples, Lagrangian correspondences, and discrepancy counterexamples in this formalization are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars (`megatheorem`s). Nine minor statement/formula discrepancies in the source preprint (`main.tex` lines 235, 341, 353, 384–390, 462, 530, 535, 537, and 543) are documented with formal counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Shared Linear Algebra Foundation

- [PaperLib/LinearAlgebra/Matrix/SkewSymmetricProduct.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/SkewSymmetricProduct.lean): General theory over a field $K$ (reusable beyond this paper), proving:
  - Invariant factors under negation (`Matrix.invariantFactors_neg`) and similarity of any matrix over a field to its transpose (`Matrix.isConj_companion_transpose`, `Matrix.isConj_transpose`, `Matrix.invariantFactors_transpose`).
  - Parity characterization (`Matrix.isConj_neg_iff_isEven_invariantFactors`, `Matrix.even_card_of_isUnit_of_isConj_neg`, `Matrix.isEven_charpoly_of_isConj_neg`): for $2 \neq 0$ and invertible $A$, $A \sim -A$ iff every invariant factor is an even polynomial.
  - Explicit invertible alternating-times-symmetric factorization of even-degree even companion matrices (`Matrix.evenCompanionSkew`, `Matrix.evenCompanionSymm`, `Matrix.evenCompanionSkew_mul_evenCompanionSymm`).
  - Rodman's theorem (`Matrix.exists_isAlternating_isUnit_isSymm_mul_eq_iff_isConj_neg`) and singular counterexample $J_3(0) \oplus J_1(0)$ (`Matrix.not_exists_isAlternating_isUnit_isSymm_mul_eq_jordan_three_one`).

## Paper Modules (`namespace Papers.arxiv_2406_10925`)

- [Papers/arxiv_2406_10925.lean](Papers/arxiv_2406_10925/): Root export module importing all paper components.
- [Defs.lean](Papers/arxiv_2406_10925/Defs.lean): Phase space `(Fin n ⊕ Fin n) → ℝ`, block extractions (`block11`–`block22`), linear symplectic forms via `TauCeti.SymplecticForm`, `symplecticMatrix`, `canonicalSymplecticForm`, `hamiltonianVec` ($i_{\mathbf{X}_H}\omega = -dH$, related to `TauCeti.SymplecticForm.hamiltonianVectorField` by negation), Poisson brackets `poissonBracket`, and quadratic Hamiltonians `quadraticHamiltonian` / `underlineH`.
- [EvolutionDefs.lean](Papers/arxiv_2406_10925/EvolutionDefs.lean): `AllowsHamiltonian`, `AllowsCanonicalHamiltonian`, `IsAdmissible` (Definition II.1), `motionB1`/`motionB2`, `stdEvolutionMatrix`, equivalence between first-order and second-order equations of motion (`satisfiesSecondOrderMotion_of_firstOrder`, `exists_firstOrder_of_satisfiesSecondOrderMotion`), and the upper-block subgroup `upperBlockSubgroup` ($P \le \mathrm{GL}_{2n}(\mathbb{R})$) with `IsPConj`.
- [Criterion.lean](Papers/arxiv_2406_10925/Criterion.lean):
  - **Theorem II.1**: `allowsHamiltonian_iff_isConj_neg_of_isUnit`, `allowsHamiltonian_gl_iff_isConj_neg`, `isConj_neg_of_allowsHamiltonian`, plus the 1D free-particle and $J_3(0) \oplus J_1(0)$ witnesses.
  - **Characteristic polynomial & damped oscillator**: `isEven_charpoly_of_allowsHamiltonian`, `charpoly_eq_sum_even_of_allowsHamiltonian`, `allowsHamiltonian_dampedOscillator_iff`, `dampedOscillatorOneForm`, `not_exists_contDiff_hamiltonianVec_dampedOscillator`.
  - **Section III RCF companion recurrence**: `evenCompanion_factorization`, `evenCompanionPair_b_zero`, `evenCompanionPair_y_zero_mul_b_zero`, `evenCompanionPair_recurrence_y`, `evenCompanionPair_recurrence_coeff`, and `rcfRecurrence_typo_counterexample`.
- [StandardForm.lean](Papers/arxiv_2406_10925/StandardForm.lean):
  - **Theorem II.2**: `isPConj_stdEvolutionMatrix`, `isConj_stdEvolutionMatrix`, `satisfiesSecondOrderMotion_stdEvolutionMatrix_iff`, plus `not_isUnit_diag_block12_example` and `diag_block12_conj_ne_one_example`.
  - **Lemma III.1**: `sameAdmissibleMotion_iff_isPConj`, `sameSecondOrderMotion_iff_isPConj`.
  - **Remark III.1**: `stabilizer_stdEvolutionMatrix_inter_upperBlockSubgroup`, `admissibleQuotientEquiv` ($\mathcal{A}/P \simeq M_n(\mathbb{R}) \times \mathrm{GL}_n(\mathbb{R})$), `not_in_range_admissibleMotion_zero`, and `invBlock21QuotientEquiv`.
  - **Theorem II.3**: `stdEvolutionMatrix_eq_semiCanonical`, `surgeryHamiltonianMatrix`, `surgeryEvolutionMatrix`, `allowsCanonicalHamiltonian_of_surgery`, `secondOrderMotion_canonicalHamiltonian_of_surgery`.
- [Examples.lean](Papers/arxiv_2406_10925/Examples.lean):
  - **Section I (Bateman–Bender coupled oscillators)**: `satisfiesSecondOrderMotion_bender_iff` (Eq. (4)), canonical Hamiltonian `benderCanonicalH` with shifted momenta `benderCanonicalH_shifted_momenta`, conserved quantity `benderConservedH` (`hasDerivAt_benderConservedH_eq_zero`), non-canonical symplectic structure `benderSymplecticForm` with Poisson brackets `poissonBracket_benderSymplecticForm`, and Hamilton's equations (`hamiltonianVec_benderSymplecticForm_coords`, `poissonBracket_coord_benderSymplecticForm`).
  - **Section IV.A (Dual Bateman–Bender system)**: `satisfiesSecondOrderMotion_dualBender_iff` (Eq. (14)), non-canonical `(dualBenderH, dualBenderSymplecticForm)`, canonical `dualBenderCanH`, characteristic polynomial factorization (`charpoly_dualBenderMatrix`, `charpoly_dualBenderMatrix_eq_prod`), complex eigenvalue characterization (`charpoly_dualBenderMatrix_eval_rootSq`, `exists_dualBenderMatrix_rootSqPlus`, `exists_dualBenderMatrix_rootSqMinus_of_abs_lt_one`), root-square negativity `dualBender_rootSq_neg_iff` ($|\lambda| < 1$), and `dualBender_neg_two_counterexample`.
- [InteractivePair.lean](Papers/arxiv_2406_10925/InteractivePair.lean):
  - **Section IV.B (Interactive pair of PT-symmetric systems)**: `satisfiesSecondOrderMotion_interactivePair_iff` (Eq. (15)), non-canonical `(interactivePairH, interactivePairSymplecticForm)`, and canonical surgery representation `interactivePairCanH` (`satisfiesSecondOrderMotion_of_interactivePairCanonical`).
- [HenonHeiles.lean](Papers/arxiv_2406_10925/HenonHeiles.lean):
  - **Section IV.C (Hénon–Heiles system with balanced energy loss–gain)**: `henonHeilesSymplecticForm`, potential PDE derivation `henonHeiles_potential_pde_iff`, uniqueness up to an additive constant `eq_henonHeilesV_add_const_of_pde`, explicit `henonHeilesH` reproducing Eq. (17) (`hamiltonianVec_henonHeilesH`, `henonHeiles_secondOrder_iff_firstOrder`), and energy conservation `henonHeilesH_const_along_solution` via `TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField`.
- [Lagrangian.lean](Papers/arxiv_2406_10925/Lagrangian.lean):
  - **Section V (Relation to Lagrangian mechanics)**: `semiCanonicalTheta` with $d\theta = \omega$ (`extDeriv_semiCanonicalTheta`), `lagrangianFromSymplectic` ($L = \theta(\mathbf{X}_H) - H$, Eq. (18)), `quadraticHamiltonian_semiCanonicalSymm`, `surgeryLagrangian`, `surgeryLagrangian_eulerLagrange_iff` (Eq. (19)), `surgeryLagrangian_isActionStationary_iff` via `TauCeti.isActionStationary_iff_eulerLagrange`, total time-derivative gauge invariance (`lagrangianFromSymplectic_add_extDeriv`, `eulerLagrange_add_totalDeriv_iff`), dual Bateman–Bender Lagrangians (`dualBenderLagrangian`, `dualBenderLagrangianGauge`, `lagrangianFromSymplectic_dualBender_symm`, `lagrangianFromSymplectic_dualBender_gauge`, `dualBenderLagrangian_eulerLagrange_iff`, `dualBenderLagrangianGauge_eulerLagrange_iff`), and discrepancy witnesses (`semiCanonicalOmega_ne_inv_witness`, `theta_missing_half_mismatch`, `semiCanonicalHamiltonian_sign_mismatch`, `dualBenderLagrangianPrinted_counterexample`).
- [Formalization Notes](#formalization-notes): Formal statement-discrepancy notes and counterexamples.

## Formalization Notes

All notes below concern compiled TeX lines in `main.tex` (`arXiv:2406.10925v2`, Chung-Ru Lee, *Determination of the Hamiltonian from the Equations of Motion with Illustration from Examples*). Every discrepancy is witnessed in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and paired with a sharp repaired statement.

1. **Theorem II.1 (`main.tex:235`) — Invertibility scope in necessity and sufficiency**:
   - *Printed statement*: A first-order system $\dot{\xi} = M\xi$ allows a Hamiltonian $H$ with symplectic structure $\omega$ if and only if $M \in \mathrm{GL}_{2n}(\mathbb{R})$ satisfies $M \sim -M$.
   - *Discrepancy & counterexamples*: If $M \in \mathrm{GL}_{2n}(\mathbb{R})$ is placed inside the right-hand side of the biconditional, the forward implication fails for singular Hamiltonian systems such as the 1D free particle (`Papers.arxiv_2406_10925.freeParticleMatrix_allowsHamiltonian_and_not_isUnit`), since any linear system allowing a Hamiltonian satisfies $M \sim -M$ (`Papers.arxiv_2406_10925.isConj_neg_of_allowsHamiltonian`). Conversely, invertibility of $M$ cannot be omitted as a standing hypothesis on sufficiency: the singular nilpotent $4 \times 4$ matrix $J_3(0) \oplus J_1(0)$ (`Papers.arxiv_2406_10925.singularFourMatrix`) is conjugate to $-M$ yet admits no quadratic Hamiltonian with any constant symplectic structure (`Papers.arxiv_2406_10925.singularFourMatrix_isConj_neg_and_not_allowsHamiltonian`, and over $\mathbb{Q}$ in `Matrix.not_exists_isAlternating_isUnit_isSymm_mul_eq_jordan_three_one`).
   - *Repaired formalization*: `Papers.arxiv_2406_10925.allowsHamiltonian_iff_isConj_neg_of_isUnit` and `Papers.arxiv_2406_10925.allowsHamiltonian_gl_iff_isConj_neg` treat $M \in \mathrm{GL}_{2n}(\mathbb{R})$ as the standing hypothesis, pairing with the general forward theorem `Papers.arxiv_2406_10925.isConj_neg_of_allowsHamiltonian`.

2. **Section III proof of Theorem II.1 (`main.tex:341`) — Shifted index in the companion-factor recurrence**:
   - *Printed statement*: For $m = 1, \dots, r_k - 1$, $\sum_{l=1}^m b_l y_{m-l} = -a_{2r_k - 2 - 2m}$.
   - *Discrepancy & counterexample*: Expanding $(A_k S_k)_{2r_k - 2m,\, 2r_k - 1} = a_{2r_k - 2m}$ yields $\sum_{l=1}^m b_l y_{m-l} = -a_{2r_k - 2m}$; the extra $-2$ in the printed subscript evaluates at $m = r_k - 1$ to $-a_0$ (already fixed by $b_0 = a_0$) rather than $-a_2$. Refuted at $r = 2, m = 1, p(X) = X^4 + X^2 + 2$ by `Papers.arxiv_2406_10925.rcfRecurrence_typo_counterexample`.
   - *Repaired formalization*: `Papers.arxiv_2406_10925.evenCompanionPair_recurrence_coeff` (derived from `Matrix.evenCompanionSkew_mul_evenCompanionSymm`).

3. **Section III proof of Theorem II.2 (`main.tex:353`) — Wrong diagonal block in first conjugating matrix**:
   - *Printed statement*: Bring $M_{21}$ to $\mathbbm{1}_n$ by conjugating $M$ with $\mathrm{diag}(M_{12}, \mathbbm{1}_n)$.
   - *Discrepancy & counterexamples*: First, $M_{12}$ need not be invertible even for admissible $M$ (`Papers.arxiv_2406_10925.not_isUnit_diag_block12_example`, with $M = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$). Second, even when $M_{12}$ is invertible, conjugating $M$ by $\mathrm{diag}(M_{12}, \mathbbm{1}_n)$ leaves $M_{21}$ unchanged when $M_{21} \neq \mathbbm{1}_n$ (`Papers.arxiv_2406_10925.diag_block12_conj_ne_one_example`, with $M = \begin{pmatrix} 1 & 1 \\ 2 & 1 \end{pmatrix}$).
   - *Repaired formalization*: `Papers.arxiv_2406_10925.isPConj_stdEvolutionMatrix` uses $T = M_{21}^{-1}$ in `upperBlockGL` (corresponding to $\mathrm{diag}(M_{21}^{-1}, \mathbbm{1}_n)$ under $g^{-1} M g$).

4. **Remark III.1 (`main.tex:384–390`) — Codomain of the quotient bijection $\mathcal{A}/P$**:
   - *Printed statement*: The map $\varphi : \mathcal{A} \to \mathbb{R}^{n \times 2n}$, $M \mapsto (B_1, B_2)$, descends to a bijection $\mathcal{A}/P \to \mathbb{R}^{n \times 2n}$.
   - *Discrepancy & counterexample*: Because $\mathcal{A} \subset \mathrm{GL}_{2n}(\mathbb{R})$ consists of invertible matrices and $M_{\mathrm{std}}(B_1, B_2)$ is invertible iff $B_2 \in \mathrm{GL}_n(\mathbb{R})$ (`Papers.arxiv_2406_10925.isUnit_stdEvolutionMatrix_iff`), no admissible matrix maps to $(0, 0)$ (`Papers.arxiv_2406_10925.not_in_range_admissibleMotion_zero`).
   - *Repaired formalization*: `Papers.arxiv_2406_10925.admissibleQuotientEquiv` establishes $\mathcal{A}/P \simeq M_n(\mathbb{R}) \times \mathrm{GL}_n(\mathbb{R})$, while `Papers.arxiv_2406_10925.invBlock21QuotientEquiv` shows that dropping $M \in \mathrm{GL}_{2n}(\mathbb{R})$ yields $\{M \mid M_{21} \in \mathrm{GL}_n(\mathbb{R})\} / P \simeq M_n(\mathbb{R}) \times M_n(\mathbb{R})$.

5. **Section IV.A (`main.tex:462`) — Missing absolute value in oscillatory stability condition**:
   - *Printed statement*: For the dual Bateman–Bender system (Eq. (14)), oscillatory behavior ($t^2 < 0$ for both root-squares $r_\pm$) occurs when $\lambda < 1$.
   - *Discrepancy & counterexample*: Since $r_- = -\frac{1}{2}(2 + \gamma^2 - \sqrt{\gamma^4 + 4\gamma^2 + 4\lambda^2})$, $r_- < 0$ holds if and only if $|\lambda| < 1$. At $\gamma = 0, \lambda = -2$, $\lambda < 1$ holds while $r_- = 1 > 0$ (`Papers.arxiv_2406_10925.dualBender_neg_two_counterexample`).
   - *Repaired formalization*: `Papers.arxiv_2406_10925.dualBender_rootSq_neg_iff`.

6. **Section V (`main.tex:530`) — Symplectic matrix inverse mislabeling**:
   - *Printed statement*: $\underline{\omega}^{-1} = \begin{pmatrix} \mathbf{0} & S_1 \\ -S_1 & S_1 A_1 S_1 \end{pmatrix}$.
   - *Discrepancy & witness*: This matrix is $\underline{\omega}$ (`Papers.arxiv_2406_10925.semiCanonicalOmega`), the inverse of $\underline{\omega}^{-1} = \begin{pmatrix} A_1 & -S_1^{-1} \\ S_1^{-1} & \mathbf{0} \end{pmatrix}$ (`Papers.arxiv_2406_10925.semiCanonicalSkew`) from Eq. (13). Witnessed at $n = 1, S_1 = 2 \cdot I_1, A_1 = 0$ by `Papers.arxiv_2406_10925.semiCanonicalOmega_ne_inv_witness`.
   - *Repaired formalization*: `Papers.arxiv_2406_10925.inv_semiCanonicalOmega` and `Papers.arxiv_2406_10925.semiCanonicalOmega_mul_semiCanonicalSkew`.

7. **Section V (`main.tex:535`) — Missing $\frac{1}{2}$ factor in $\theta(\mathbf{X}_H)$**:
   - *Printed statement*: $\theta(\mathbf{X}_H) = \dot{\mathbf{x}}^t S_1 \dot{\mathbf{x}} + \mathbf{x}^t S_1 A_1 S_1 \dot{\mathbf{x}}$.
   - *Discrepancy & counterexample*: Without the $\frac{1}{2}$ factor on the second term, subtracting $H = \frac{1}{2}(\dot{\mathbf{x}}^t S_1 \dot{\mathbf{x}} - \mathbf{x}^t S_2 \mathbf{x})$ deviates from line 539's `surgeryLagrangian` by $\frac{1}{2}\mathbf{x}^t (S_1 B_1) \dot{\mathbf{x}}$ (`Papers.arxiv_2406_10925.theta_missing_half_discrepancy`), witnessed at $n = 2, S_1 = I_2, B_1 = A_1 \neq 0, B_2 = I_2$ by `Papers.arxiv_2406_10925.theta_missing_half_mismatch`.
   - *Repaired formalization*: `Papers.arxiv_2406_10925.semiCanonicalTheta`, `Papers.arxiv_2406_10925.semiCanonicalTheta_hamiltonianVec`, and `Papers.arxiv_2406_10925.lagrangianFromSymplectic_semiCanonical`.

8. **Section V (`main.tex:537`) — Wrong sign on $\mathbf{x}^t S_2 \mathbf{x}$ in $H$**:
   - *Printed statement*: $H = \frac{1}{2}(\dot{\mathbf{x}}^t S_1 \dot{\mathbf{x}} - \mathbf{x}^t S_2 \mathbf{x})$, where $S_2 := -S_1 B_2$ (`main.tex:400, 406–408`).
   - *Discrepancy & counterexample*: Since the semi-canonical Hessian matrix in Eq. (13) is $\mathrm{diag}(S_1, S_2) = \mathrm{diag}(S_1, -S_1 B_2)$, the Hamiltonian is $H = \frac{1}{2}(\dot{\mathbf{x}}^t S_1 \dot{\mathbf{x}} + \mathbf{x}^t S_2 \mathbf{x}) = \frac{1}{2}(\dot{\mathbf{x}}^t S_1 \dot{\mathbf{x}} - \mathbf{x}^t (S_1 B_2) \mathbf{x})$. With the printed minus sign on $\mathbf{x}^t S_2 \mathbf{x}$, $H$ differs from `quadraticHamiltonian (semiCanonicalSymm S₁ B₂)` by $\mathbf{x}^t (S_1 B_2) \mathbf{x}$ (`Papers.arxiv_2406_10925.semiCanonicalHamiltonian_sign_discrepancy`) and flips the $\mathbf{x}^t S_1 B_2 \mathbf{x}$ term in $\theta(\mathbf{X}_H) - H$ relative to line 539's `surgeryLagrangian`, witnessed at $n = 1, S_1 = I_1, A_1 = B_1 = 0, B_2 = -I_1, S_2 = I_1$ by `Papers.arxiv_2406_10925.semiCanonicalHamiltonian_sign_mismatch`.
   - *Repaired formalization*: `Papers.arxiv_2406_10925.quadraticHamiltonian_semiCanonicalSymm` and `Papers.arxiv_2406_10925.lagrangianFromSymplectic_semiCanonical`.

9. **Section V (`main.tex:543`) — Sign typo in the first dual Bateman–Bender Lagrangian**:
   - *Printed statement*: $L = \frac{1}{2}(\dot{x}^2 + \dot{y}^2) - \frac{1}{2}\gamma(x\dot{y} + y\dot{x}) - \frac{1}{2}(x^2 + y^2 + 2\lambda xy)$.
   - *Discrepancy & counterexample*: The term $-\frac{1}{2}\gamma(x\dot{y} + y\dot{x}) = \frac{d}{dt}(-\frac{1}{2}\gamma xy)$ is a total time derivative, so the Euler–Lagrange equations of the printed formula lose $\gamma$ completely and reduce to $\ddot{x} + x = -\lambda y, \ddot{y} + y = -\lambda x$ (`Papers.arxiv_2406_10925.dualBenderLagrangianPrinted_eulerLagrange_iff`). For $\gamma = 1, \lambda = 0$, the trajectory $(x(t), y(t)) = (0, \sin t)$ solves its Euler–Lagrange equations for all $t \in \mathbb{R}$ yet fails Eq. (14) (`Papers.arxiv_2406_10925.dualBenderLagrangianPrinted_counterexample`).
   - *Repaired formalization*: Restoring the minus sign gives $L = \frac{1}{2}(\dot{x}^2 + \dot{y}^2) - \frac{1}{2}\gamma(x\dot{y} - y\dot{x}) - \frac{1}{2}(x^2 + y^2 + 2\lambda xy)$ (`Papers.arxiv_2406_10925.dualBenderLagrangian`), matching `surgeryLagrangian` (`Papers.arxiv_2406_10925.dualBenderLagrangian_eq_surgeryLagrangian`), differing from line 547's `dualBenderLagrangianGauge` by $\frac{d}{dt}(-\frac{1}{2}\gamma xy)$ (`Papers.arxiv_2406_10925.dualBenderLagrangianGauge_eq_add_totalDeriv`), and producing Eq. (14) via Euler–Lagrange (`Papers.arxiv_2406_10925.dualBenderLagrangian_eulerLagrange_iff`).

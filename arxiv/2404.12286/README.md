# Conjugate Operators of 1D-harmonic Oscillator (`arXiv:2404.12286v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Conjugate Operators of 1D-harmonic Oscillator*
- **Author(s)**: Fumio Hiroshima, Noriaki Teranishi
- **Copyright**: Copyright © 2025 Fumio Hiroshima, Noriaki Teranishi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12286 (`arXiv:2404.12286v3`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of all compiled mathematical definitions, propositions, lemmas, theorems, examples, and corollaries of Hiroshima and Teranishi (`arXiv:2404.12286v3`, source file `CAOT2.tex`, excluding `\iffalse...\fi` draft blocks). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

All operators are formalized directly on the canonical complex Hilbert spaces:

- `L2R := MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` ($L^2(\mathbb{R}, \mathbb{C})$),
- `ell2 := lp (fun _ : ℕ ↦ ℂ) 2` ($\ell^2(\mathbb{N}, \mathbb{C})$),

connected via the Wiener–Itô unitary isomorphism `wienerItoU : L2R ≃ₗᵢ[ℂ] ell2` constructed from the orthonormal Hermite basis `TauCeti.hermiteFunctionLp`. Unbounded operators are represented as partially defined linear maps `H →ₗ.[ℂ] H` (`LinearPMap`), with operator series (`opExp`, `opLog`, `opArctan`) defined by strong convergence in norm.

Seven discrepancies in the compiled preprint `arXiv:2404.12286v3` (sign inconsistency between Definition 4.4, Lemma 4.5, and Theorem 4.9; sesquilinear slot typo in $\mathcal{T}_1$/$\mathcal{T}_{A1}$; the $0$-index factor in $f!_k(N)$ and $k\alpha$ convergence thresholds in Lemma 4.17; missing divergence condition in Theorem 5.9(1); missing complex conjugation in Lemma 5.11, eq. (5.7); missing $|\omega - 1| < 1$ hypothesis in Theorem 6.2; and a domain gap in the proof of Corollary 7.4) are documented in [Formalization Notes](#formalization-notes), with machine-checked counterexamples in `Errata.lean` and sharp repaired theorems proved in the corresponding modules.

## Section-to-Module Mapping

Environment numbers in the table follow the compiled LaTeX numbering of `CAOT2.tex` (where `\newtheorem{remark}[theorem]{Remark}` shares the `[theorem]` counter).

| Paper Section (`arXiv:2404.12286v3`) | Lean Module(s) | Key Formalized Results |
| :--- | :--- | :--- |
| **Section 1**: Introduction, conjugate & time operators, Kennard inequality (Defs. 1.1, 1.3, Prop. 1.4) | `OperatorCalculus.lean`, `Defs.lean`, `Foundations.lean` | `IsCCRDomain`, `IsConjugateOperator`, `IsTimeOperator`, `opDirectSum`, `kennard_inequality` |
| **Section 2**: Super-coherent vectors, Wiener–Itô decomposition, shift operators (Lems. 2.1–2.2) | `Defs.lean`, `Foundations.lean`, `SuperCoherent.lean` | `wienerItoU`, `annihOp_eq_leftShift_sqrtN`, `creatOp_eq_sqrtN_rightShift`, `vacuum_mem_opExp_creatOp_sq_iff`, `norm_sq_superCoherent`, `shiftEigenvector` |
| **Section 3**: Phase operators and $\log A$ (Def. 3.1, Lem. 3.2) | `OperatorCalculus.lean`, `Foundations.lean` | `opLog`, `opLog_annihOp_domain_inf_ell2Fin`, `opLog_creatOp_domain_eq_bot`, `phaseOp_domain_eq_bot` |
| **Section 4.1–4.2**: Angle operators $T_A$, $S_0$, $S_1$, $L_{A0}$, $L_{A1}$, ultra-weak time operator (Lems. 4.1–4.3, Def. 4.4, Lem. 4.5, Def. 4.6, Thms. 4.7, 4.9) | `GaussianHermite.lean`, `AngleOperators.lean`, `AngleEquivalence.lean`, `AngleTimeOperator.lean`, `UltraWeakTimeOperator.lean` | `wienerItoU_gaussPolyLp_zero`, `wienerItoU_gaussPolyLp_one`, `not_isBoundedOp_opLog_opB0`, `not_isBoundedOp_opLog_opB1`, `wienerItoU_opArctan_qInvP_eq`, `wienerItoU_opH0_eq_opLA0`, `ultraWeakTimeOperator_angleUWTL2` |
| **Section 4.3**: Generalized angle operators (Lems. 4.10–4.13, Thms. 4.14–4.16) | `GeneralizedAngleBase.lean`, `GeneralizedAngle.lean` | `lemma_4_9_comm`, `lemma_4_10_domain`, `lemma_4_11_eigenvec`, `lemma_4_12_log`, `theorem_4_13`, `theorem_4_14_ccr`, `theorem_4_15_ultraWeakOn`, `theorem_4_15_dense`, `theorem_4_16` |
| **Section 4.4**: Conjugate operators $\log p(L)$ (Lem. 4.17, Ex. 4.18, Thm. 4.19, Lem. 4.20) | `PolynomialLog.lean` | `lemma_4_16_te3`, `lemma_4_16_te1`, `lemma_4_16_te2`, `example_4_18_opLA0`, `example_4_18_opLA1`, `theorem_4_18_part1`, `theorem_4_18_part2`, `lemma_4_19_ker_prod`, `lemma_4_19_iSupIndep` |
| **Section 5.1–5.2**: Galapon operators $T_G$, $L_G$ and generalized Galapon operators $L_g$ (Lem. 5.1, Def. 5.3, Thms. 5.4–5.5, Lem. 5.8, Thm. 5.9, Cor. 5.10) | `GalaponOperators.lean` | `opLog_oneSub_leftShift_xi`, `opLog_oneSub_rightShift_xi`, `galaponOp_unitaryEquiv_galaponOpL2`, `norm_galaponOp_le`, `isTimeOperator_numberOp_galaponOp`, `genGalaponOp_unitaryEquiv_galaponOp_on_ell2Fin`, `opComm_numberOp_genGalaponOp`, `isBoundedOp_and_isTimeOperator_genGalaponOp`, `isTimeOperator_symmetrized_genGalaponOp` |
| **Section 5.3**: Conjugate operators $\log(1 - p(L)) - \log(1 - p(L^*))$ (Lem. 5.11, Thm. 5.12, Cor. 5.13) | `PolynomialConjugates.lean` | `lemma_5_8_left`, `lemma_5_8_right`, `lemma_5_8_right_real`, `theorem_5_9_ccrDomain`, `theorem_5_9_isConjugateOperator`, `corollary_5_10_isTimeOperator` |
| **Section 6**: Classification of $\mathcal{T}_{\{0\}}$, $\mathcal{T}_{\mathbb{D}\setminus\{0\}}$, and $\mathcal{T}_{\partial\mathbb{D}}$ (Thms. 6.1–6.2, Def. 6.3, Thm. 6.4) | `Classification.lean`, `ToeplitzBounded.lean`, `UnitCircleOperators.lean` | `isConjugateOperator_numberOp_opLog_leftShift_pow`, `not_finite_ccrDomain_opLog_leftShift_pow`, `thm62_positive_repaired`, `thm62_no_infinite_dim_ccrDomain`, `isTimeOperator_numberOp_opLOmega` |
| **Section 7**: Weak Weyl relations for $N$ (Def. 7.1, Thm. 7.2, Ex. 7.3, Cor. 7.4) | `WeakWeyl.lean` | `not_exists_strong_time_operator_numberOp`, `timeEvol_opT`, `timeEvol_opT_periodic`, `timeEvol_opLA0_periodic`, `timeEvol_opLA1_periodic`, `opLog_neg_exp_leftShift_pow_ne` |
| **Appendix A**: CCR-domains for $\mathcal{T}_{\overline{\mathbb{D}}^c}$ via Dunford calculus (Lem. A.1, Thm. A.2) | `DunfordCalculus.lean` | `dunfordLogPoly`, `lemma_A_1_general`, `lemma_A_1`, `theorem_A_2` |
| **Errata Counterexamples** | `Errata.lean` | `erratum_def44_sign_inconsistency`, `erratum_angleUWT1_not_sesquilinear`, `erratum_lemma416_kStepFactOp_annihilates_multiples`, `erratum_lemma416_te1_fails_literal`, `erratum_lemma417_te1_diverges_k2`, `erratum_lemma417_te3_diverges_k3`, `erratum_thm56_counterexample_const_two`, `erratum_lemma511_eq_l2_missing_conj`, `erratum_thm62_counterexample_neg_half`, `erratum_cor74_xi_not_mem_domain` |

All declarations live in `namespace Papers.arxiv_2404_12286` and are re-exported by `Papers/arxiv_2404_12286.lean`.

## Formalization Notes

This document records seven mathematical discrepancies identified in the compiled LaTeX source (`CAOT2.tex`, excluding `\iffalse...\fi` blocks) of Fumio Hiroshima and Noriaki Teranishi, *Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v3`). Environment numbers below match the compiled LaTeX numbering (where `\newtheorem{remark}[theorem]{Remark}` shares the `[theorem]` counter). Each entry cites the exact compiled source location, describes the discrepancy and its repair, and references both the machine-checked counterexample in `Papers/arxiv-2404.12286/Errata.lean` and the repaired theorem in the formalization.

---

### 1. Sign Inconsistency Between Definition 4.4, Lemma 4.5, and Theorem 4.9

- **Location (`arXiv:2404.12286v3`)**: `CAOT2.tex`, Definition 4.4 (line 746), Lemma 4.5 (line 798), and Theorem 4.9 (lines 979 and 988).
- **Discrepancy**: Definition 4.4 writes the operator arctangent series with a leading minus sign:
  $$\arctan A = -\sum_{n=0}^{\infty} \frac{(-1)^n}{2n+1} A^{2n+1}.$$
  On the subspace $\mathcal{M}_0 = U^{-1}\mathcal{N}_0$, the standard arctangent series $+\sum_{n=0}^{\infty} \frac{(-1)^n}{2n+1} A^{2n+1}$ (`opArctan`) satisfies Lemma 4.5 ($U \arctan(q^{-1} p) U^* = -S_0 = -L_{A0}$ on $\mathcal{N}_0$) and fails Theorem 4.9 ($U \arctan(q^{-1} p) U^* = L_{A0}$), whereas the negated series of Definition 4.4 (`opArctanPaper`, yielding `opH0`) satisfies Theorem 4.9 and fails Lemma 4.5. Since $S_0 = L_{A0} \neq 0$ on $\mathcal{N}_0$, no single sign convention satisfies both Lemma 4.5 and Theorem 4.9 simultaneously.
- **Counterexample**: `erratum_def44_sign_inconsistency` in `Errata.lean` evaluates both `opArctan opQInvP` and `opH0` on the nonzero vector $\varphi = e^{\frac{1}{4}(a^*)^2}\Omega \in \mathcal{N}_0$.
- **Repair**: `AngleTimeOperator.lean` formalizes both sign conventions explicitly: `wienerItoU_opArctan_qInvP_eq` / `wienerItoU_opArctan_pQInv_eq` for Lemma 4.5 with standard `opArctan`, and `wienerItoU_opH0_eq_opLA0` / `wienerItoU_opH1_eq_opLA1` for Theorem 4.9 with Definition 4.4's `opArctanPaper`.

---

### 2. Sesquilinear Slot Typo in $\mathcal{T}_1$ and $\mathcal{T}_{A1}$

- **Location (`arXiv:2404.12286v3`)**: `CAOT2.tex`, Section 4.1, lines 902 and 922 (preceding Theorem 4.7).
- **Discrepancy**: The forms $\mathcal{T}_1$ and $\mathcal{T}_{A1}$ are printed as
  $$\mathcal{T}_1[\varphi, \psi] = \frac{1}{2}\big((S_1 \varphi, \psi) + (\psi, S_1 \varphi)\big)$$
  (and analogously with $H_1$ for $\mathcal{T}_{A1}$). Because the second term places $\psi$ in the conjugate-linear slot rather than the linear slot, $\mathcal{T}_1[\varphi, \cdot]$ is not $\mathbb{C}$-linear in $\psi$, violating the sesquilinearity requirement of Definition 4.6 (line 883).
- **Counterexample**: `erratum_angleUWT1_not_sesquilinear` in `Errata.lean` constructs $\varphi = a^* e^{\frac{1}{4}(a^*)^2}\Omega \in \mathcal{N}_1 \subset D(S_1)$ and proves `angleUWT1Paper φ (I • φ) ≠ I * angleUWT1Paper φ φ`.
- **Repair**: Replacing $(\psi, S_1 \varphi)$ with $(\varphi, S_1 \psi)$ (matching $\mathcal{T}_0$ on line 901) yields `angleUWT1` and `angleUWTL2_1`, under which Theorem 4.7 holds in full (`ultraWeakTimeOperator_angleUWT`, `ultraWeakTimeOperator_angleUWTL2` in `UltraWeakTimeOperator.lean`).

---

### 3. Zero-Index Factor in $f!_k(N)$ and $k\alpha$ Convergence Thresholds in Lemma 4.17

- **Location (`arXiv:2404.12286v3`)**: `CAOT2.tex`, Section 4.4, line 1343 and Lemma 4.17 (eqs. (4.21), (4.22), and (4.23), lines 1348–1364).
- **Discrepancy**:
  1. **Zero-index factor**: The $k$-step factorial operator $f!_k(N)$ is defined on line 1343 by
     $$f!_k(N)\xi_n = \left(\prod_{m=0}^{\lfloor n/k \rfloor} f(n - km)\right)\xi_n.$$
     Whenever $k \mid n$, the upper index $m = n/k$ produces the factor $f(0)$. For the sequence $h_n = n$ used in Lemma 4.17 (lines 1357–1363), $h(0) = 0$, so the literal operator $h!_k(N)$ (`kStepFactOpPaper`) annihilates $\xi_{jk}$ for every $j \in \mathbb{N}$. Consequently, $h!_k(N)^{-1}$ in eq. (4.23) does not exist, and at $k = 1$, $\alpha = 1/2$, eq. (4.22) fails because the right-hand side vanishes identically while the left-hand side is $(\log(1/2)) e^{\frac{1}{2} N L^*}\Omega \neq 0$.
  2. **Missing $k\alpha$ convergence bounds**: Lemma 4.17 assumes only $\alpha \in (0, 1)$ and $\Omega \in D(e^{\alpha f_N (L^*)^k})$. However, for $h_n = n$, the $j$-th term of $e^{\alpha N (L^*)^k}\Omega$ is $(k\alpha)^j \xi_{jk}$, which diverges in $\ell^2(\mathbb{N})$ whenever $k\alpha \ge 1$ (e.g., $k = 2$, $\alpha = 1/2 \in (0, 1)$), so eqs. (4.22) and (4.23) require $0 < k\alpha < 1$. Moreover, in eq. (4.21), $(N + k\mathbf{1})L^k$ acts on $e^{\alpha (L^*)^k}\Omega$ with eigenvalue $k\alpha$, so the logarithm series $-\sum_{m=1}^{\infty} m^{-1}(1 - (N + k\mathbf{1})L^k)^m$ converges precisely when $|1 - k\alpha| < 1$, i.e., $0 < k\alpha < 2$ (and diverges for $k\alpha > 2$, e.g., $k = 3$, $\alpha = 3/4 \in (0, 1)$, $f_n = 1$, $g_n = n$, where $\Omega \in D(e^{\frac{3}{4}(L^*)^3})$ yet $e^{\frac{3}{4}(L^*)^3}\Omega \notin D(\log((N+3\mathbf{1})L^3))$).
- **Counterexamples**: `erratum_lemma416_kStepFactOp_annihilates_multiples`, `erratum_lemma416_te1_fails_literal`, `erratum_lemma417_te1_diverges_k2`, and `erratum_lemma417_te3_diverges_k3` in `Errata.lean`.
- **Repair**: Truncating the product strictly before index $0$, i.e., $\prod_{m=0}^{\lfloor n/k \rfloor - 1} f(n - km)$ (`kStepFactOp` in `PolynomialLog.lean`), and imposing the sharp bounds $0 < k\alpha < 2$ for eq. (4.21) (`lemma_4_16_te3`) and $0 < k\alpha < 1$ for eqs. (4.22)–(4.23) (`lemma_4_16_te1`, `lemma_4_16_te2`) repairs Lemma 4.17 completely.

---

### 4. Missing Divergence Condition in Theorem 5.9(1)

- **Location (`arXiv:2404.12286v3`)**: `CAOT2.tex`, Section 5.2, Theorem 5.9(1) (lines 1772–1780 and proof line 1790).
- **Discrepancy**: Theorem 5.9(1) assumes only $|g_n| > 0$ for all $n \in \mathbb{N}$ and asserts that $[N, L_g] = -i\mathbf{1}$ on $D(N L_g) \cap D(L_g N)$, citing the inclusion $D(N L_g) \cap D(L_g N) \subset \ell_1^2(g)$ on line 1790. For any $\varphi \in D(N L_g) \cap D(L_g N)$, the coordinate identity gives
  $$([N, L_g]\varphi)_n = i \left(\prod_{k < n} g_k\right)^{-1} S - i \varphi_n, \qquad S = \sum_{m=0}^{\infty} \left(\prod_{k < m} g_k\right) \varphi_m.$$
  When $\sum_{n=0}^{\infty} |\prod_{k < n} g_k|^{-2} < \infty$, the sequence $n \mapsto (\prod_{k < n} g_k)^{-1}$ already belongs to $\ell^2(\mathbb{N})$, so $S = 0$ is not forced and $D(N L_g) \cap D(L_g N) \not\subset \ell_1^2(g)$. In particular, for $g_n = 2$, the vacuum $\xi_0$ satisfies $\xi_0 \in D(N L_g) \cap D(L_g N)$, yet $([N, L_g]\xi_0)_0 = 0 \neq -i = (-i\xi_0)_0$.
- **Counterexample**: `erratum_thm56_counterexample_const_two` in `Errata.lean`.
- **Repair**: Adding the sharp divergence hypothesis $\sum_{n=0}^{\infty} |\prod_{k < n} g_k|^{-2} = \infty$ (which holds automatically when $|g_n| = 1$ as in Theorem 5.9(2) and under the polynomial-growth bounds of Corollary 5.10) yields `opComm_numberOp_genGalaponOp` in `GalaponOperators.lean`; without that hypothesis, the commutation relation holds on $(D(N L_g) \cap D(L_g N)) \cap \ell_1^2(g)$ (`opComm_numberOp_genGalaponOp_of_tendsto_zero`).

---

### 5. Missing Complex Conjugation in Lemma 5.11, eq. (5.7)

- **Location (`arXiv:2404.12286v3`)**: `CAOT2.tex`, Section 5.3, Lemma 5.11, eq. (5.7) (line 1867).
- **Discrepancy**: For a complex polynomial $p(z) = \sum c_j z^j$, the adjoint of $Y_p = \mathbf{1} - p(L)$ is $Y_p^* = \mathbf{1} - \overline{p}(L^*)$ where $\overline{p}(z) = \sum \overline{c_j} z^j$. Equation (5.7) prints
  $$[N, \log(Y_p^*)] = -L^* p'(L^*)(Y_p^*)^{-1},$$
  omitting complex conjugation on the coefficients of $p$ (whereas Section 5.3 applies Lemma 5.11 to complex-coefficient polynomials such as $p(z) = \omega z^m$ with $|\omega| = 1$ in Corollary 5.13). For $p(z) = \frac{i}{2} z$, $Y_p$ is injective and $p(L)^k \to 0$ strongly, $\varphi = Y_p^* \xi_0 \in D([N, \log(Y_p^*)])$, and $[N, \log(Y_p^*)]\varphi = \frac{i}{2}\xi_1$, whereas $-L^* p'(L^*)\xi_0 = -\frac{i}{2}\xi_1 \neq \frac{i}{2}\xi_1$.
- **Counterexample**: `erratum_lemma511_eq_l2_missing_conj` in `Errata.lean`.
- **Repair**: `PolynomialConjugates.lean` proves the conjugated formula `[N, log(Y_p*)] φ = -L* (polyConj p)'(L*) ψ` for arbitrary complex polynomials (`lemma_5_8_right`), together with the literal specialization `lemma_5_8_right_real` for real-coefficient polynomials (`polyConj p = p`).

---

### 6. Missing Hypothesis $|\omega - 1| < 1$ in Theorem 6.2

- **Location (`arXiv:2404.12286v3`)**: `CAOT2.tex`, Section 6, Theorem 6.2 (lines 2017–2026; compare proof line 2030).
- **Discrepancy**: The statement of Theorem 6.2 assumes only $\omega \in \mathbb{D} \setminus \{0\}$ ($0 < |\omega| < 1$) and claims that for every $m \ge 1$ there exists $c \in \mathbb{C} \setminus \{0\}$ with $\dim D(\omega - z^m, c) \ge 1$. However, the proof on line 2030 relies on $|\omega - 1| < 1$ to ensure $|1 - \omega + \alpha^m| < 1$ for sufficiently small $|c|$. When $\omega = -1/2 \in \mathbb{D} \setminus \{0\}$, we have $|1 - \omega| = 3/2$; for every $m \ge 1$ and every $c \in \mathbb{C}$ with $|c| < m/4$, any root of $\alpha^m = \frac{c}{m+c}\omega$ satisfies $|\alpha^m| \le 1/6$ and hence $|1 - \omega + \alpha^m| \ge 4/3 > 1$, so $D(-1/2 - z^m, c) = \{0\}$.
- **Counterexample**: `erratum_thm62_counterexample_neg_half` in `Errata.lean`.
- **Repair**: Adding the hypothesis $|1 - \omega| < 1$ (matching line 2030 of the proof) yields the repaired theorem `thm62_positive_repaired` in `Classification.lean`, alongside the unconditional nonexistence of infinite-dimensional CCR-domains `thm62_no_infinite_dim_ccrDomain`.

---

### 7. Domain Gap in the Proof of Corollary 7.4

- **Location (`arXiv:2404.12286v3`)**: `CAOT2.tex`, Section 7, proof of Corollary 7.4 (lines 2270–2275).
- **Discrepancy**: The statement of Corollary 7.4 ($\log(-e^{-itm} L^m) \neq \log(e^{-itm}) + \log(-L^m)$ when $\arg e^{-itm} \neq 0$) is true, and is proved in `opLog_neg_exp_leftShift_pow_ne` (`WeakWeyl.lean`) by comparing domains on shift eigenvectors $\varphi_\alpha$. However, the proof printed on lines 2270–2275 evaluates $T_{0, m} = \frac{i}{m}\log(-L^m)$ on an eigenvector $v_n = \xi_n$ of $N$. For every $m \ge 1$ and every $n \in \mathbb{N}$, the partial sums of $\log(-L^m)\xi_n$ have $n$-th coordinate $-\sum_{k=1}^{K} \frac{1}{k} \to -\infty$, so $\xi_n \notin D(\log(-L^m)) = D(T_{0, m})$.
- **Counterexample**: `erratum_cor74_xi_not_mem_domain` in `Errata.lean`.
- **Repair**: `opLog_neg_exp_leftShift_pow_ne` in `WeakWeyl.lean` proves Corollary 7.4 unconditionally by exhibiting an explicit shift eigenvector $\varphi_\alpha \in \ell^2(\mathbb{N})$ that belongs to $D(\log(-L^m))$ but not to $D(\log(-e^{-itm} L^m))$.

# Formalization of `arXiv:2411.06472v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `MKS_KIAS_2024_e3a_submit.tex` of
`arXiv:2411.06472v3` (*Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective
Matrix-Valued Dynamical Systems*, Saori Morimoto, Makoto Katori, Tomoyuki Shirai). Every item is
accompanied by a compiling counterexample on the actual complex matrix model and a proof of the
sharp amended statement under standard Lean axioms.

### 1. Theorem 2.1, eq. `(2.8)` (`eq:eigenvalues`, line 960): lower summation limit typo

- **Compiled statement**: The correction term in the polynomial eigenvalue equation `(2.8)` prints
  the inner summation over $q$ starting at $q = n - t(p_1(t) - k) + 1$, whereas the equivalent
  rational equation `(2.7)` (`eq:eigenvaluesG1`, line 933) starts at
  $q = n - (t + 1)(p_1(t) - k) + 1$.
- **Counterexample**: `Papers.arxiv_2411_06472.counterexample_eq_eigenvalues_typo`
  (`Eigenvalues.lean`) evaluates both expressions at $(n, t, b, \delta) = (7, 1, 2, 1)$
  ($p_1 = 3, p_2 = 2$), showing that the literal expression `(2.8)` evaluates to $1/3$ at $z = 0$
  (instead of $-1/81$) and fails to vanish at a true nonzero eigenvalue of $S^{(2)}(1, J)$.
- **Formalized statement**: `eigenEqPolyRepaired_eq_eigenPoly_div` and
  `eigenEqPolyRepaired_eq_zero_iff` (`Eigenvalues.lean`) establish exact equivalence with the
  characteristic polynomial factor using $q = n - (t + 1)(p_1(t) - k) + 1$.

### 2. Theorem 2.1 (`thm:ev1`, `eq:a02`, lines 907–975) and Proposition 3.2 (`thm:k0`, lines 1410–1446): omitted non-vanishing condition $c_0(n, t, b) \ne 0$

- **Compiled statement**: Theorem 2.1 states that $S^{(b)}(t, \delta J)$ has $p_1(t) + 1$ nonzero
  eigenvalues and algebraic multiplicity $a_0(t) = n - p_1(t) - 1$ at $\lambda_0 = 0$ for all
  $b, \delta \in \mathbb{C}$, and Proposition 3.2 states that the Jordan block sizes $d_0^{(\ell)}(t)$
  and index $k_0(t)$ are given by `(3.8)`–`(3.9)` without excluding $\delta = 0$ or exceptional
  complex values of $b$ where the constant-term coefficient
  $$c_0(n, t, b) = \sum_{j=0}^{p_1(t)} \binom{p_1(t)}{j} \max\big(n - (t + 1)p_1(t) - j, 0\big)\, b^j$$
  vanishes (eqs. `(2.7)`–`(2.8)` also divide by $1 + b$, requiring $1 + b \ne 0$). When
  $c_0(n, t, b) = 0$, $z = 0$ is an additional root of the degree-$(p_1(t) + 1)$ factor
  $P_{n, t, b, \delta}(z)$, increasing both $a_0(t)$ and the Jordan index $k_0(t)$.
- **Counterexamples**:
  - `Papers.arxiv_2411_06472.counterexample_thm_ev1_a0_exceptional_b` (`Eigenvalues.lean`): at
    $(n, t, b, \delta) = (5, 2, -2, 1)$ (with $\delta \ne 0$ and $1 + b = -1 \ne 0$),
    $c_0(5, 2, -2) = 0$ and $\lambda_0 = 0$ has algebraic multiplicity $4$ rather than
    $a_0(2) = 3$.
  - `Papers.arxiv_2411_06472.counterexample_prop_k0_exceptional_b` and
    `counterexample_prop_k0_chain` (`GeneralizedEigenspace.lean`): at
    $(n, t, b, \delta) = (4, 1, -2, 1)$, the formula gives $k_0(1) = 2$, yet the generalized
    $0$-eigenspace strictly grows from step $2$ to step $3$ and has true stabilization index $3$.
- **Amended statements**: `rootMultiplicity_zero_charpoly_dynMat`,
  `card_nonzero_roots_charpoly_dynMat` (`Eigenvalues.lean`), and
  `finrank_maxGenEigenspace_zero_eq`, `genRightEigVec_span_eq_maxGenEigenspace_of_c0`,
  `jordanIndex_eq_maxGenEigenspaceIndex` (`JordanResolvent.lean`) prove the full statements under
  $\delta \ne 0$ and $c_0(n, t, b) \ne 0$ (which holds automatically for every real $b \ge 0$ by
  `c0Const_ne_zero_of_nonneg`).

### 3. Proposition 2.4 (`thm:ev3`, lines 1237–1251): omitted growth condition $p_1(t) \to \infty$ and interior-root exclusion $|\beta_k| \le \theta \alpha_k$

- **Compiled statement**: For fixed $\delta$ and $b$ (implicitly $\delta > 0$ and $1 + b > 0$),
  Proposition 2.4 asserts that if $\delta > 4\{(1 + b)(t + 1) + b\} / n^2$ and
  $p_1(t) = p_2(t)$, then as $n \to \infty$ the $p_1(t)$ non-outlier nonzero eigenvalues approach
  the punctured $(p_1(t) + 1)$-st roots of unity on the circle of radius $1 + b$. In terms of the
  exact rescaled polynomial identity (`eigenPoly_mul_one_sub_sq_eq`) with
  $\gamma_k = \frac{t_k + 1}{n_k} + \frac{b}{(1 + b) n_k}$,
  $\alpha_k = 1 - p_1(n_k, t_k) \gamma_k$, and $\beta_k = (p_1(n_k, t_k) + 1) \gamma_k - 1$,
  the literal claim fails in two independent regimes:
  1. **Bounded $p_1(t)$**: when $t$ grows proportionally to $n$ so that $p_1(t)$ stays constant,
     the non-outlier roots remain uniformly bounded away from the circle $|z| = 1 + b$.
  2. **Interior zero of $\alpha_k + \beta_k w$ even when $p_1(t) = p_2(t) \to \infty$**: whenever
     $\beta_k > \alpha_k$, the linear term $\alpha_k + \beta_k w$ vanishes at
     $w_* = -\alpha_k / \beta_k \in (-1, 0)$, forcing a genuine negative real nonzero eigenvalue
     strictly inside the disk $|z| < 1 + b$ that never approaches the circle $|z| = 1 + b$. This
     occurs both at $b = 0$ (when the remainder $r_k = n_k - p_1(n_k, t_k)(t_k + 1)$ is smaller
     than $(t_k + 1)/2$) and at $b > 1$ even under exact divisibility $(t_k + 1) \mid n_k$.
- **Counterexamples**:
  - `Papers.arxiv_2411_06472.counterexample_prop_ev3_constant_p1` (`CircularAsymptotics.lean`):
    at $b = 0$, $\delta = 1$, $n = 4m$, and $t = m - 1$ ($m \ge 10$), all literal hypotheses hold
    with $p_1(t) = p_2(t) = 3$, yet every root $z$ with $|z| \le 2$ satisfies $|z| < 33/40$.
  - `Papers.arxiv_2411_06472.counterexample_prop_ev3_nondiv_interior`
    (`CircularAsymptotics.lean`): at $b = 0$, $\delta = 1$, $t = k^2$, and
    $n = k(k^2 + 2) + 1$ ($k \ge 6$), all literal hypotheses hold with
    $p_1(t) = p_2(t) = k \to \infty$, yet there exists a real negative eigenvalue
    $x \in (-2/k, 0)$ in $\sigma(S^{(0)}(t, J))$ with $|x| < 2/k \to 0$.
  - `Papers.arxiv_2411_06472.counterexample_prop_ev3_div_b_large` (`CircularAsymptotics.lean`):
    at $b = 10$, $\delta = 1$, $t = k$, and $n = (k + 1)^2$ ($k \ge 10$), all literal hypotheses
    and exact divisibility $(t + 1) \mid n$ hold with $p_1(t) = p_2(t) = k \to \infty$, yet there
    exists a real negative eigenvalue $x \in (-11/3, 0)$ in $\sigma(S^{(10)}(t, J))$ with
    $|x| < 11/3 = (1 + b)/3$.
- **Amended statements**: `proposition_nonoutlier_circle_config` (`CircularAsymptotics.lean`)
  proves uniform convergence of all $p_1(n_k, t_k)$ non-outlier eigenvalues to the punctured
  $(p_1(n_k, t_k) + 1)$-st roots of unity on the circle of radius $1 + b$ for any real $b > -1$
  and $\delta > 0$ under $p_1(n_k, t_k) = p_2(n_k, t_k) \to \infty$ and the sharp interior-root
  exclusion condition $\exists \theta \in [0, 1),\ \forall^{\infty} k,\ |\beta_k| \le \theta \alpha_k$
  (without divisibility or ratio restrictions). For $b = 0$,
  `proposition_nonoutlier_circle_config_b_zero` gives the equivalent sharp remainder-ratio
  criterion $\exists c > 1/2,\ \forall^{\infty} k,\ n_k - p_1(n_k, t_k)(t_k + 1) \ge c(t_k + 1)$.

### 4. Remark 3.4 (`thm:remark3_2`, line 1661): missing exponent $t + 1$ in $b = 0$ transpose formula

- **Compiled statement**: For $b = 0$, Remark 3.4 writes
  $\mathbf{v}_0^{(\ell, 2)}(t) = S^{\mathsf{T}} \mathbf{v}_0^{(\ell, 1)}(t)$ on line 1661,
  whereas the displayed coordinate vector on the very next line has $t + 1$ leading zeros,
  corresponding to $(S^{\mathsf{T}})^{t+1} \mathbf{v}_0^{(\ell, 1)}(t)$.
- **Counterexample**: `Papers.arxiv_2411_06472.counterexample_remark3_2_b0_transpose`
  (`Appendix.lean`) shows $S^{\mathsf{T}} \mathbf{v}_0^{(1, 1)}(1) \ne (S^{\mathsf{T}})^2 \mathbf{v}_0^{(1, 1)}(1)$
  at $n = 4, t = 1$.
- **Formalized statement**: `remark3_2_b_zero` (`Appendix.lean`) proves equality with
  `downShift n (t + 1) *ᵥ rightEigVecBase n t ht ℓ`.

### 5. Remark 3.5 (`thm:remark3_3`, eq. `(3.23)`, lines 1724–1735): missing conjugate transpose in $W(t) = V(t)^{-1}$

- **Compiled statement**: Remark 3.5 defines $W(t)$ by placing the left (generalized) eigenvectors
  as columns, and then states $W(t) = V(t)^{-1}$ and
  $W(t) S^{(b)}(t, \delta J) V(t) = \mathbf{J}(t) \oplus \mathrm{diag}(\lambda_1(t), \dots, \lambda_{p_1(t)+1}(t))$.
  With the Hermitian inner-product biorthonormality convention $\langle \mathbf{w}, \mathbf{v} \rangle = \delta$
  and the block expansion `(3.21)` using $W_{0, \ell}(t)^\dagger$, the inverse relation is
  $W(t)^\dagger = V(t)^{-1}$ and $W(t)^\dagger S^{(b)}(t, \delta J) V(t) = \mathbf{J}(t) \oplus \mathrm{diag}(\dots)$.
- **Counterexample**: `Papers.arxiv_2411_06472.counterexample_remark3_3_V_inv`
  (`Pseudospectra.lean`) shows at $(n, t, b, \delta) = (6, 2, 0, 1)$ that
  `jordanDualMat ≠ (jordanBasisMat)⁻¹` while `jordanDualMatᴴ = (jordanBasisMat)⁻¹`.
- **Amended statements**: `jordanDualMat_conjTranspose_mul_jordanBasisMat` and
  `jordanDualMat_conjTranspose_mul_dynMat_mul_jordanBasisMat` (`JordanResolvent.lean`).

### 6. Proposition 3.6 (`thm:resolvent1`, eq. `(3.27)`, lines 1888–1912) and Theorem 3.8 (`thm:upperPS`, eq. `(3.30)`, lines 1960–1979): infimal constants for the zero-eigenvalue pole and fixed-$\varepsilon$ pseudospectra

- **Compiled statements**:
  1. Both Proposition 3.6 (`eq:resolvent3`) and Theorem 3.8 (`eq:upperPS`) state that the infimum
     of possible values of $C_0(t)$ for the exponent $-(n + t + 1)/(t + 1)$ (resp.
     $(t + 1)/(n + t + 1)$) is $t \kappa_0(t)$. Because $k_0(t) < (n + t + 1)/(t + 1)$ strictly
     (`jordanIndex_lt_bound`), the lower-order singularity $|z|^{-k_0(t)}$ is dominated by
     $C_0 |z|^{-(n+t+1)/(t+1)}$ for *every* $C_0 > 0$ on a sufficiently small punctured disk, so
     the infimum of admissible $C_0(t)$ for that exponent is $0$.
  2. Even with the sharp exponent $-k_0(t)$ (resp. $1/k_0(t)$), the exact infimal constant is the
     operator 2-norm $\|N_0(t)\|_2$ of the leading zero-pole matrix
     $N_0(t) = \sum_{\ell : d_0^{(\ell)}(t) = k_0(t)} \mathbf{v}_0^{(\ell, 1)}(t) \mathbf{w}_0^{(\ell, k_0(t))}(t)^\dagger$.
     The triangle inequality gives $\|N_0(t)\|_2 \le t \kappa_0(t)$, which can be strict when
     $t \ge 2$.
  3. In Theorem 3.8, for a single fixed $\varepsilon \in (0, 1)$, choosing $C_0(t)$ large enough
     that $\mathbb{D}(0, (\varepsilon C_0(t))^{(t+1)/(n+t+1)})$ covers the bounded pseudospectrum
     allows arbitrarily small $C_j(t) > 0$, making the fixed-$\varepsilon$ infimum of $C_j(t)$ equal
     to $0$; the infimal value $\kappa_j(t)$ holds in the asymptotic $\varepsilon \to 0^+$ sense.
- **Counterexamples**:
  - `Papers.arxiv_2411_06472.sInf_resolvent_const_zero_paper` (`JordanResolvent.lean`) and
    `sInf_pseudospectrum_const_zero_paper` (`Pseudospectra.lean`): prove the infimum for the
    printed exponent is $0$ for every admissible $(n, t, b, \delta)$.
  - `Papers.arxiv_2411_06472.counterexample_prop36_thm38_strict_inf` (`Pseudospectra.lean`): at
    $(n, t, b, \delta) = (6, 2, 0, 1)$, proves $\|N_0(2)\|_2 = 1 < 4 / \sqrt{3} = 2 \kappa_0(2)$,
    showing the exact sharp-exponent infimum is strictly smaller than $t \kappa_0(t)$.
  - `Papers.arxiv_2411_06472.sInf_pseudospectrum_const_nonzero_fixed_eps` (`Pseudospectra.lean`):
    proves the fixed-$\varepsilon$ infimum of $C_j(t)$ is $0$.
- **Amended statements**: `sInf_resolvent_const_zero_sharp`, `sInf_resolvent_const_nonzero`,
  `l2_opNorm_leadingZeroPoleMat_le` (`JordanResolvent.lean`), and `pseudospectrum_subset_sharp`,
  `sInf_pseudospectrum_const_zero_sharp`, `sInf_pseudospectrum_const_nonzero` (`Pseudospectra.lean`).

### 7. Lemma A.1 (`thm:wsol`, lines 2828–2839): existential vs. universal vanishing condition

- **Compiled statement**: Lemma A.1 assumes $v_j = 0$ for *some* $j \ge n - t$ (in 0-based
  indexing, $j \ge n - (t + 1)$). The proof requires $S^{t+1} S^{-(t+1)} (I + \hat{h}(S))\mathbf{v} = (I + \hat{h}(S))\mathbf{v}$,
  which requires $v_j = 0$ for *all* $j \ge n - t$.
- **Counterexample**: `Papers.arxiv_2411_06472.counterexample_lemma_wsol_some_index`
  (`Appendix.lean`) takes $n = 4, t = 1, h = \hat{h} = 0, \delta = 1$, and $\mathbf{v} = \mathbf{e}_3$:
  $v_4 = 0$ holds, yet $(S^2 + J)\mathbf{w} = \mathbf{e}_3$ has no solution $\mathbf{w} \in \mathbb{C}^4$.
- **Formalized statement**: `lemma_wsol` (`Appendix.lean`) proves the formula under
  $\forall j \ge n - (t + 1), v_j = 0$.

### 8. Appendix B (`sec:b0`, lines 2941–2966 and eq. `(B.2)` `eq:tkappa0_b0`, lines 3055–3068) and Remark 3.9(ii) (lines 2010–2017): $\xi = 1$ left eigenvectors and $b = 0$ formula for $t \kappa_0(t)$

- **Compiled statements**:
  1. Appendix B(ii) states a single formula for the $b = 0$ left eigenvectors covering both
     $\xi(t, n) = 0$ and $\xi(t, n) = 1$. At $\xi = 1$, the last coordinate lies in a partial
     block of length $1$ rather than $t + 1$, so the $\xi = 0$ formula fails biorthonormality.
  2. Eq. `(B.2)` (`eq:tkappa0_b0`) drops the inequality $\sqrt{(\xi - 1)/\xi} \le \sqrt{(t - 1)/t}$
     to write $t \kappa_0(t) = \sqrt{2 t (t - 1)}$ for all $2 \le \xi \le t$, whereas equality
     holds only when $\xi = t$. Remark 3.9(ii) then evaluates `eq:tkappa0_b0` at $t = T = n - 2$
     (where $\xi(n - 2, n) = 1$, not $\ge 2$) as $\sqrt{2(n - 2)(n - 1)}$ (also substituting $t + 1$
     for $t - 1$), whereas the exact value at $t = n - 2$ is $2(n - 2)$.
- **Counterexamples**:
  - `Papers.arxiv_2411_06472.counterexample_appendixB_xi_one` (`Appendix.lean`): at
    $(n, t) = (5, 1)$ ($\xi = 1$), the literal Appendix B(ii) left vector has inner product
    $-1/2 \ne 1$ with $\mathbf{v}_0^{(1, 2)}(1)$.
  - `Papers.arxiv_2411_06472.counterexample_eq_tkappa0_b0_strict_ineq` (`Appendix.lean`): proves
    $3 \kappa_0(3) = 3 < \sqrt{12}$ at $(n, t) = (10, 3)$ ($\xi = 2 < 3$) and
    $3 \kappa_0(3) = 6 \ne \sqrt{24}$ at $(n, t) = (5, 3)$ ($t = T = n - 2, \xi = 1$).
- **Amended statements**: `bZeroLeftEigVec`, `bZeroLeftEigVec_left_chain_top`,
  `bZeroLeftEigVec_left_chain_step`, `bZeroLeftEigVec_biorthonormal`,
  `mul_bZeroGenCondNum_xi_zero`, `mul_bZeroGenCondNum_xi_one`, `mul_bZeroGenCondNum_terminal`,
  `mul_bZeroGenCondNum_ge_two` (`Appendix.lean`), and `maxGenCondNum_b_zero`,
  `bZero_max_tkappa0_eq` (`Pseudospectra.lean`), establishing
  $\max_{1 \le t \le n - 2} t \kappa_0(t) = 2(n - 2)$ for all $n \ge 3$ at $b = 0$.

### 9. Section 1(ii)/(iv) (lines 643–645, 725–734, 760–765), Section 3.2 (`eq:eigenvectors`, `eq:general_VW`, Remark 3.5 `thm:remark3_3`, `eq:resolvent1`, lines 1259–1271, 1693–1887), Proposition 3.6 (`thm:resolvent1`, lines 1888–1912), and Theorem 3.8 (`thm:upperPS`, lines 1960–1979): omitted simplicity condition on nonzero eigenvalues

- **Compiled statements**: Section 1(ii) asserts unconditionally that all $p_1(t) + 1$ nonzero
  eigenvalues of $S^{(b)}(t, \delta J)$ are simple roots of the degree-$(p_1(t) + 1)$ factor
  $P_{n, t, b, \delta}(z)$, Section 1(iv) asserts diagonalizability of the nonzero spectral block
  and full diagonalizability at terminal time $t = T = n - 2$, and Section 3.2, Remark 3.5,
  Proposition 3.6, and Theorem 3.8 state the diagonal nonzero block decomposition, simple-pole
  resolvent asymptotics $|z - \lambda_j(t)|^{-1}$, and linear $\varepsilon C_j(t)$ pseudospectral
  disk bounds without excluding parameter values where $P_{n, t, b, \delta}(z)$ has a multiple root.
  At exceptional complex $\delta$ (even under all standing assumptions $2 \le n$,
  $1 \le t \le n - 2$, $\delta \ne 0$, $1 + b \ne 0$, and $c_0(n, t, b) \ne 0$),
  $P_{n, t, b, \delta}(z)$ can have a repeated nonzero root whose eigenspace is $1$-dimensional,
  producing a defective nonzero Jordan block of size $\ge 2$, a higher-order resolvent pole, and
  non-diagonalizability even at $t = T = n - 2$.
- **Counterexamples**:
  - `Papers.arxiv_2411_06472.counterexample_nonzero_multiple_root` (`Pseudospectra.lean`): at
    $(n, t, b, \delta) = (4, 1, 0, -1/2)$, $c_0(4, 1, 0) = 2 \ne 0$ and
    $P_{4, 1, 0, -1/2}(z) = (z + 1)^2$, so $\lambda = -1$ has algebraic multiplicity $2$ and
    geometric multiplicity $1$ (eigenspace spanned by $(0, 0, 1, 1)^{\mathsf{T}}$), falsifying
    unconditional simplicity, the diagonal nonzero block in `eq:JordanA1` / `eq:general_VW` /
    Remark 3.5, and simple-pole resolvent/pseudospectral scaling at $\lambda = -1$.
  - `Papers.arxiv_2411_06472.counterexample_terminal_non_diagonalizable` (`Pseudospectra.lean`):
    at terminal time $t = T = n - 2$ with $(n, t, b, \delta) = (3, 1, 0, -4/9)$,
    $c_0(3, 1, 0) = 1 \ne 0$ and $P_{3, 1, 0, -4/9}(z) = (z + 2/3)^2$, so $\lambda = -2/3$ has
    algebraic multiplicity $2$ and geometric multiplicity $1$, and $S^{(0)}(1, (-4/9) J)$ is not
    similar to any diagonal matrix.
- **Amended statements**: `isUnit_jordanBasisMat`, `dynMat_isSimilar_jordanForm`,
  `dynMat_jordan_expansion`, `resolvent_jordan_expansion`, `resolvent_norm_bound_near_nonzero`,
  `sInf_resolvent_const_nonzero`, `sInf_resolvent_const_zero_sharp` (`JordanResolvent.lean`), and
  `spectrum_dynMat_eq`, `pseudospectrum_subset_sharp`, `sInf_pseudospectrum_const_nonzero`,
  `sInf_pseudospectrum_const_zero_sharp`, `genLeftEigVec_b_zero`, `maxGenCondNum_b_zero`
  (`Pseudospectra.lean`) include the explicit simplicity hypothesis
  `(hlam_inj : Function.Injective lam)` on the $p_1(t) + 1$ nonzero roots of `eigenPoly`. At
  terminal time $t = n - 2$ ($n \ge 3$), `boundary_final_time_similar_diag` (`Pseudospectra.lean`)
  proves full diagonalizability under the exact discriminant condition $n^2 \delta + 4 \ne 0$ (which
  holds in particular for all real $\delta > 0$).

## Source & Attribution

- **Title**: *Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective Matrix-Valued Dynamical Systems*
- **Author(s)**: Saori Morimoto, Makoto Katori, Tomoyuki Shirai
- **Copyright**: Copyright © 2025 Saori Morimoto, Makoto Katori, Tomoyuki Shirai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06472 (`arXiv:2411.06472v3`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This package formalizes the spectral theory, generalized zero-eigenspace Jordan structure,
resolvent decomposition, generalized condition numbers, and time-dependent pseudospectra of the
discrete-time nonnormal matrix-valued dynamical system
$$S^{(b)}(t, \delta J) = S^{t+1} + b S^{t+2} + \delta J \in \mathbb{C}^{n \times n}, \qquad t = 0, 1, \dots, T := n - 2,$$
where $S = S_n$ is the $n \times n$ upper shift matrix and $J = \mathbf{1}\mathbf{1}^{\mathsf{T}}$
is the all-ones rank-1 perturbation matrix.

- **Axiom footprint**: Every declaration in `Papers/arxiv-2411.06472.lean` and
  `Papers/arxiv-2411.06472/*.lean` is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with no external axiom pillars or conditional conjecture
  assumptions.
- **Coverage**: All formal mathematical definitions, theorems, propositions, lemmas, corollaries,
  examples, and analytic remarks from Sections 1–4.1 and Appendices A–B of `arXiv:2411.06472v3`
  (`MKS_KIAS_2024_e3a_submit.tex`) are formalized. Section 4.2 (numerical eigenvalue simulations
  under i.i.d. Gaussian random perturbations and linear-fit plots) and Section 5 (open/future
  problems, including a numerical symbol-curve conjecture) contain empirical observations and open
  questions rather than proved theorems and are outside the formalized theorem scope.
- **Statement discrepancies**: Where the literal printed text of `arXiv:2411.06472v3` contains an
  index typo, omitted non-degeneracy hypothesis, or non-sharp infimal constant, we include both a
  compiling counterexample to the literal formulation and a proof of the sharp amended statement;
  see `## Formalization Notes`.

## Module Map

| Module | Source Correspondence (`arXiv:2411.06472v3`) | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2411_06472.Model` | Sec. 1 (`eq:S`, `eq:model`, `eq:p1`, `eq:a0`, `eq:xi`, `eq:k02`), Sec. 2 (`eq:alpha`, `eq:Jv=a1`, `eq:p2`), Sec. 3.1 (`eq:v0_ell1`, `eq:d0A`, `eq:d0B`, `eq:S_inverse`) | Core matrices `shiftMat`, `downShift`, `allOnesMat`, `nilpotentToeplitz`, `dynMat`, discrete invariants `p1`, `p2`, `xi`, `a0Formula`, `jordanBlockSize`, `jordanIndex`, `c0Const`, and `eigenPoly`. |
| `Papers.arxiv_2411_06472.Eigenvalues` | Sec. 2: Theorem 2.1 (`thm:ev1`, `eq:eigenvaluesG1`, `eq:eigenvalues`, `eq:a02`), Remark 2.2 (`rem:remark1`, `eq:eigenvalues0`) | Exact characteristic polynomial factorization `charpoly_dynMat`, algebraic multiplicity $a_0(t)$, rational and polynomial eigenvalue equations, $p_1(t) - p_2(t)$ indicator identity, $b = 0$ reduction, and formalization notes counterexamples. |
| `Papers.arxiv_2411_06472.OutlierAsymptotics` | Sec. 2: Proposition 2.3 (`thm:ev2`, `eq:large_evG`) | Existence and truncated Catalan-number asymptotic expansion `proposition_outlier_eigenvalue_catalan` of the outlier eigenvalue $\lambda_1(t)$ as $|n \delta| \to \infty$. |
| `Papers.arxiv_2411_06472.CircularAsymptotics` | Sec. 2: Proposition 2.4 (`thm:ev3`) | Exact polynomial identity `eigenPoly_mul_one_sub_sq_eq`, sharp uniform convergence of the $p_1(t)$ non-outlier eigenvalues to punctured roots of unity on the circle of radius $1 + b$ for $b > -1$ (`proposition_nonoutlier_circle_config`, `proposition_nonoutlier_circle_config_b_zero`), and three counterexamples (constant $p_1$ and $p_1 = p_2 \to \infty$ interior-root regimes). |
| `Papers.arxiv_2411_06472.GeneralizedEigenspace` | Sec. 3.1: Proposition 3.1 (`thm:g0`), Proposition 3.2 (`thm:k0`), Remark 3.3 (`thm:remark3_1`) | Kernel characterization, geometric multiplicity $g_0(t) = t$, inductive right Jordan chains `genRightEigVec`, echelon linear independence, chain maximality, $n = 6, t = 2$ explicit biorthonormal basis, and exceptional-$b$ counterexample. |
| `Papers.arxiv_2411_06472.JordanResolvent` | Sec. 3.1–3.2: Proposition 3.2 bridge, Remark 3.5 (`thm:remark3_3`), eqs. `(3.18)`–`(3.24)`, Proposition 3.6 (`thm:resolvent1`) | Unconditional Proposition 3.2 bridge, full Jordan basis $V(t)$ and dual $W(t)$ with $W(t)^\dagger = V(t)^{-1}$, `Matrix.IsSimilar` to canonical Jordan normal form, block and Laurent resolvent expansions, generalized condition numbers, and sharp/paper-exponent local resolvent bounds and infima. |
| `Papers.arxiv_2411_06472.Pseudospectra` | Sec. 1(iii)–(iv), Sec. 3.3 & 4.1: Definitions 3.7 & 4.1 (`thm:PS`, `thm:PS2`), Theorem 3.8 (`thm:upperPS`), Remark 3.9 (`thm:remarks_PS`) | Canonical `Matrix.pseudospectrum` and perturbation equivalence, sharp and paper-exponent pseudospectrum inclusions and exact infimal constants, Remark 3.9 monotonicity and $b = 0$ bridge to Appendix B, boundary times $t = 0$ and $t = n - 2$ (including terminal-time diagonalizability and intermediate strict defectivity), joint non-vacuity witnesses, and Sec. 1(ii)/(iv) / Remark 3.5 / Prop. 3.6 / Thm. 3.8 counterexamples. |
| `Papers.arxiv_2411_06472.Appendix` | Sec. 3.1: Remark 3.4 (`thm:remark3_2`), Appendix A (`thm:wsol`, `thm:v_corr`, `eq:example`), Appendix B (`sec:b0`, `eq:w0_eigenvector2`, `eq:tkappa0_b0`) | General nilpotent Toeplitz inversion `lemma_wsol`, `corollary_v_corr`, `example_linear_sol`, Remark 3.4 closed forms, explicit $b = 0$ generalized right/left eigenvectors for all remainders $\xi(t, n)$, exact $t \kappa_0(t)$ formulas, and counterexamples. |
| `Papers.arxiv_2411_06472` | Umbrella export | Public re-export of all eight modules above. |

# Continuous bi-g-frames for operators in Hilbert spaces (`arXiv:2404.09743v1`)

Lean 4 formalization of *Continuous bi-g-frames for operators in Hilbert spaces* by Abdelilah Karara and Mohamed Rossafi (`arXiv:2404.09743v1`, `math.FA`, 2024).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in *Continuous bi-g-frames for operators in Hilbert spaces* by Abdelilah Karara and Mohamed Rossafi (`arXiv:2404.09743v1`, `main.tex`) during formalization in Lean 4, together with the corresponding Lean counterexamples and amended theorems.

### 1. Corollary 5.2 (`main.tex:334, 342`) — Perturbation Difference Typo

- **Compiled claim**: Corollary 5.2 writes the perturbation hypothesis as
  $$
  \left\|\int_\Omega (\Psi_\omega^* \Phi_\omega - \Psi_\omega^* \Phi_\omega) f \, d\mu(\omega)\right\| \le D \|f\|,
  $$
  and in line 342 writes $D\|f\| \le \frac{1}{\sqrt{A}}\left(\int_\Omega \langle \Phi_\omega f, \Psi_\omega f \rangle \, d\mu(\omega)\right)^{1/2} \le D\sqrt{\frac{B}{A}}\|f\|$.
- **Note**: The second term inside the integral is a typographical misprint for $\Gamma_\omega^* \Lambda_\omega$ (as in Theorem 5.1 and Theorem 5.3), and the intermediate bound in line 342 omits the factor $D$. Because $0 < A \le B$ implies $1 \le \sqrt{B/A}$, the direct estimate $D\|f\| \le D\sqrt{B/A}\|f\|$ holds unconditionally for $0 < D$.
- **Lean formalization**: `Papers.arxiv_2404_09743.bessel_stability_additive` (`BiGFrames.lean`) proves the continuous bi-`g`-Bessel bound $\sqrt{B_\Phi B_\Psi} + D\sqrt{B/A}$ under the intended hypothesis $\left\|\int_\Omega (\Psi_\omega^* \Phi_\omega - \Gamma_\omega^* \Lambda_\omega) f \, d\mu(\omega)\right\| \le D\|f\|$.

### 2. Example 6.3 (`main.tex:399, 405, 423`) — Upper Frame Bound Slip

- **Compiled claim**: For the 3-dimensional orthonormal-basis example, lines 398–399 evaluate
  $$
  \int_\Omega \langle f, \mathcal{X}(\omega)\rangle\langle\mathcal{Y}(\omega), f\rangle \, d\mu(\omega) = 4|\langle f, e_1\rangle|^2 + 3|\langle f, e_2\rangle|^2 + 6|\langle f, e_3\rangle|^2,
  $$
  and lines 405 and 423 conclude the two-sided inequality
  $$
  2\|K^* f\|^2 \le \int_\Omega \langle \Phi_\omega f, \Psi_\omega f \rangle \, d\mu(\omega) \le 3\|f\|^2.
  $$
- **Note**: Since $\|f\|^2 = |\langle f, e_1\rangle|^2 + |\langle f, e_2\rangle|^2 + |\langle f, e_3\rangle|^2$, the quadratic form $4|\langle f, e_1\rangle|^2 + 3|\langle f, e_2\rangle|^2 + 6|\langle f, e_3\rangle|^2$ is bounded above by $6\|f\|^2$ (and below by $3\|K^* f\|^2 \ge 2\|K^* f\|^2$), not by $3\|f\|^2$. Evaluating at $f = e_3$ yields $6 > 3 = 3\|e_3\|^2$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2404_09743.example6_3_upperBoundThree_counterexample` (`KBiGFrames.lean`) disproves upper bound `3` at `f = ex63Basis 2`.
  - Repair: `Papers.arxiv_2404_09743.example6_3_isContinuousKBiGFrame` (`KBiGFrames.lean`) establishes that `(ex63Phi, ex63Psi)` is a continuous `ex63KOp`-bi-`g`-frame with sharp bounds `A = 2` and `B = 6`.

### 3. Theorem 6.6(1) and Corollary 6.7(1) (`main.tex:481, 489, 498, 540, 553`) — Missing Cauchy–Schwarz Factors

- **Compiled claim**:
  - Theorem 6.6(1) (`main.tex:481, 489, 498`) estimates $\|(\alpha_1 K_1 + \alpha_2 K_2)^* f\|^2 \le |\alpha_1|^2 \|K_1^* f\|^2 + |\alpha_2|^2 \|K_2^* f\|^2$ and concludes lower bound $\frac{A C}{C|\alpha_1|^2 + A|\alpha_2|^2}$.
  - Corollary 6.7(1) (`main.tex:540, 553`) estimates $\left\|\left(\sum_{j=1}^n \alpha_j K_j\right)^* f\right\|^2 \le \sum_{j=1}^n |\alpha_j|^2 \|K_j^* f\|^2$ and concludes lower bound $\left(\sum_{j=1}^n \frac{|\alpha_j|^2}{A_j}\right)^{-1}$.
- **Note**: By the triangle and Cauchy–Schwarz inequalities in a normed space, $\|u_1 + u_2\|^2 \le 2(\|u_1\|^2 + \|u_2\|^2)$ and $\left\|\sum_{j=1}^n u_j\right\|^2 \le n \sum_{j=1}^n \|u_j\|^2$. Omitting the factors $2$ and $n$ overstates the lower frame bound by a factor of $2$ (respectively $n$). For example, on $\mathcal{H} = \mathbb{C}$ with a Dirac mass, $\Phi = \Psi = I$, $K_1 = K_2 = I$, $\alpha_1 = \alpha_2 = 1$, and $A = B = C = D = 1$, the frame integral at $f = 1$ is $1$, whereas the claimed lower bound is $\frac{1}{2}\|(2I)^* 1\|^2 = \frac{1}{2} \cdot 4 = 2 > 1$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2404_09743.example6_6_1_counterexample` and `Papers.arxiv_2404_09743.example6_7_1_counterexample` (`KBiGFrames.lean`).
  - Repairs: `Papers.arxiv_2404_09743.IsContinuousKBiGFrame.linearComb` (with `linearComb_exact`) and `Papers.arxiv_2404_09743.IsContinuousKBiGFrame.finsetSum` (with `finsetSum_exact`) in `KBiGFrames.lean` establish the sharp lower bounds $\frac{A C}{2(C|\alpha_1|^2 + A|\alpha_2|^2)}$ and $\left(n \sum_{j=1}^n \frac{|\alpha_j|^2}{A_j}\right)^{-1}$ (capped by the upper bound when needed to maintain $A' \le B'$).

### 4. Theorem 7.2 (`main.tex:661-684`) — Left Multiplication vs. Right Composition

- **Compiled claim**: Theorem 7.2 states that if $(\Phi, \Psi)_K$ is a continuous $K$-bi-$g$-frame and $\mathcal{T} \in \mathcal{B}(\mathcal{H})$ is a positive operator, then $(\Phi + \mathcal{T}\Phi, \Psi + \mathcal{T}\Psi)_K$ and $(\Phi + \mathcal{T}^n \Phi, \Psi + \mathcal{T}^n \Psi)_K$ are continuous $K$-bi-$g$-frames, asserting in line 671 that
  $$
  \int_\Omega (\Psi_\omega + \mathcal{T}\Psi_\omega)^*(\Phi_\omega + \mathcal{T}\Phi_\omega)f \, d\mu(\omega) = (I + \mathcal{T})^* S_{\Phi,\Psi} (I + \mathcal{T}) f.
  $$
- **Note**: Expanding the left-multiplied integrand yields
  $$
  \int_\Omega (\Psi_\omega + \mathcal{T}\Psi_\omega)^*(\Phi_\omega + \mathcal{T}\Phi_\omega)f \, d\mu(\omega) = \int_\Omega \Psi_\omega^* (I + \mathcal{T})^* (I + \mathcal{T}) \Phi_\omega f \, d\mu(\omega),
  $$
  where $(I + \mathcal{T})^*(I + \mathcal{T})$ sits *between* $\Psi_\omega^*$ and $\Phi_\omega$ rather than outside $S_{\Phi,\Psi}$. Consequently, even when $\mathcal{T} \ge 0$ and $K = I$, left multiplication need not preserve positivity of the quadratic form. On $\mathcal{H} = \mathbb{C}^2$ with $\Omega = \{0\}$ (counting measure), $K = I$, $\Phi_0 = \mathrm{diag}(10, 1)$, $\Psi_0 = I$, and the rank-one positive self-adjoint operator $\mathcal{T} = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, $(\Phi, \Psi)$ is a continuous $1$-bi-$g$-frame with bounds $A = 1, B = 10$, yet at $f = (1, -2)$ the left-multiplied quadratic form evaluates to $-18 < 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2404_09743.theorem7_2_leftMultiplication_counterexample` (`OperatorsAndStability.lean`).
  - Repair: `Papers.arxiv_2404_09743.isContinuousKBiGFrame_comp_one_add_of_nonneg` and `Papers.arxiv_2404_09743.isContinuousKBiGFrame_comp_one_add_pow_of_nonneg` (`OperatorsAndStability.lean`) prove that right composition $(\Phi_\omega (I + \mathcal{T}), \Psi_\omega (I + \mathcal{T}))$ and $(\Phi_\omega (I + \mathcal{T}^n), \Psi_\omega (I + \mathcal{T}^n))$ when $\mathcal{T} \ge 0$ commutes with $K$ preserves the continuous $K$-bi-$g$-frame property.

### 5. Section 8 (`main.tex:733-855`) — Lower Frame Bounds in Perturbation Stability

- **Compiled claim**: Theorem 8.1 (`main.tex:733-745`), Corollary 8.2 (`main.tex:806-812`), Theorem 8.3 (`main.tex:824-836`), and Theorem 8.4 (`main.tex:840-852`) state that if $(\Lambda, \Gamma)$ satisfies an operator-norm perturbation bound
  $$
  \left\|\int_\Omega (\Psi_\omega^* \Phi_\omega - \Gamma_\omega^* \Lambda_\omega) f \, d\mu(\omega)\right\| \le \alpha \left\|\int_\Omega \Psi_\omega^* \Phi_\omega f \, d\mu(\omega)\right\| + \beta \left\|\int_\Omega \Gamma_\omega^* \Lambda_\omega f \, d\mu(\omega)\right\| + \sigma \|f\| + \gamma \|K^* f\|,
  $$
  then $(\Lambda, \Gamma)$ is a continuous $K$-bi-$g$-frame with explicit lower and upper bounds.
- **Note**:
  1. In lines 799–802 of the proof of Theorem 8.1, the bound $\|\mathcal{M}\| \ge A \frac{1 - (\alpha + \gamma)}{1 + \beta}\|K K^*\|$ controls the *operator norm* $\|\mathcal{M}\|$ (an upper bound), not the quadratic form $\langle \mathcal{M} f, f \rangle$ from below, nor does it ensure that $\langle \mathcal{M} f, f \rangle$ is real-valued.
  2. In Corollary 8.2 (`main.tex:807-811`), the hypothesis $0 < D < A$ does not prevent $1 - D\sqrt{B/A} \le 0$, which can already occur when $B = A > 1$ (e.g., $A = B = 4$, $D = 7/2$) as well as when $B > A$.
  3. On $\mathcal{H} = \mathbb{C}$ with $\Omega = \{0\}$ (counting measure), taking $(\Lambda, \Gamma) = (0, 0)$ satisfies all standing and local hypotheses of Theorem 8.1 ($K = I, \Phi_0 = \Psi_0 = \frac{1}{2}I, A = B = \frac{1}{4}, \alpha = \beta = 0, \gamma = \frac{1}{4}$), Corollary 8.2 ($K = \frac{1}{3}I, \Phi_0 = \Psi_0 = I, A = B = 4, D = \frac{7}{2}$), Theorem 8.3 ($K = \frac{1}{2}I, \Phi_0 = \Psi_0 = \frac{1}{2}I, A = B = 1, \alpha = \beta = 0, \gamma = \frac{1}{2}$), and Theorem 8.4 (same with $\sigma = 0$), yet $(0, 0)$ is not a continuous $K$-bi-$g$-frame.
- **Lean counterexamples, unconditional upper bounds & repairs (`OperatorsAndStability.lean`)**:
  - Counterexamples: `theorem8_1_lowerBound_counterexample`, `corollary8_2_lowerBound_counterexample`, `theorem8_3_lowerBound_counterexample`, and `theorem8_4_lowerBound_counterexample`.
  - Unconditional upper continuous bi-`g`-Bessel bounds: `theorem8_1_upperBessel`, `corollary8_2_upperBessel`, `theorem8_3_upperBessel`, and `theorem8_4_upperBessel`.
  - Sharp lower-bound repairs: `theorem8_1_sharp_repair`, `corollary8_2_sharp_repair`, `theorem8_3_sharp_repair`, and `theorem8_4_sharp_repair` establish the continuous $K$-bi-$g$-frame lower bound $(1 - \eta) A \|K^* f\|^2 \le \mathrm{Re}\int_\Omega \langle \Lambda_\omega f, \Gamma_\omega f \rangle \, d\mu(\omega)$ whenever $\int_\Omega \langle \Lambda_\omega f, \Gamma_\omega f \rangle \, d\mu(\omega)$ is real-valued and satisfies $\mathrm{Re}\int_\Omega (\langle \Phi_\omega f, \Psi_\omega f \rangle - \langle \Lambda_\omega f, \Gamma_\omega f \rangle) \, d\mu(\omega) \le \eta A \|K^* f\|^2$ for some $\eta \in [0, 1)$.

## Source & Attribution

- **Title**: *Continuous bi-g-frames for operators in Hilbert spaces*
- **Author(s)**: Abdelilah Karara, Mohamed Rossafi
- **Copyright**: Copyright © 2024 Abdelilah Karara, Mohamed Rossafi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09743 (`arXiv:2404.09743v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2404_09743` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2404_09743.lean`](Papers/arxiv_2404_09743/): root umbrella module re-exporting the four submodules below.
- [`Papers/arxiv_2404_09743/Preliminaries.lean`](Papers/arxiv_2404_09743/Preliminaries.lean):
  - Core definitions (`IsContinuousGBessel`, `IsContinuousGFrame`, `IsContinuousBiGBessel`, `IsContinuousBiGFrame`, `IsTightContinuousBiGFrame`, `IsParsevalContinuousBiGFrame`, `IsContinuousKBiGFrame`, `IsTightContinuousKBiGFrame`, `IsParsevalContinuousKBiGFrame`, `IsControlledContinuousGFrame`, `IsBiControlledContinuousGFrame`, `IsControlledContinuousKGFrame`, `IsBiControlledContinuousKGFrame`) and `_iff` lemmas.
  - Bochner inner-product identities and operator-integral builder (`integrable_inner_pair`, `inner_integral_adjoint_left`, `inner_integral_adjoint_right`, `opIntegral`, `opIntegral_apply`, `opNorm_opIntegral_le`).
  - Complex polarization bound and continuous bi-`g`-frame operator `S_{Φ, Ψ}` (`norm_integral_adjoint_le_of_isContinuousBiGFrame`, `biGFrameOp`, `biGFrameOp_apply`, `inner_biGFrameOp_left`, `inner_biGFrameOp_self`).
  - Section 2 operator-theoretic preliminaries: Abramovich–Aliprantis closed-range injectivity characterization (`injective_closedRange_iff_norm_sq_le`), Douglas's factorization theorem (`douglas_factorization_tfae`), and Casazza–Christensen's perturbation lemma (`perturbed_identity_invertible_bounds`).
- [`Papers/arxiv_2404_09743/BiGFrames.lean`](Papers/arxiv_2404_09743/BiGFrames.lean):
  - Section 3: specializations to continuous `g`-frames and controlled / bi-controlled continuous `g`-frames (Remark 3.2), rank-one functional continuous bi-`g`-frame induced by a continuous scalar biframe (Example 3.3), and symmetry of `(Φ, Ψ)` vs `(Ψ, Φ)` (Theorem 3.4).
  - Section 4: self-adjointness, Loewner interval `A • 1 ≤ S_{Φ, Ψ} ≤ B • 1`, positivity, invertibility, and inverse bound `‖S_{Φ, Ψ}⁻¹‖ ≤ A⁻¹` (Proposition 4.1); left and right reconstruction formulas `reconstruction_left` and `reconstruction_right` (Theorem 4.2); canonical dual families `canonicalDualLeft`, `canonicalDualRight` and their continuous bi-`g`-Bessel bound `A⁻¹` (Lemma 4.3).
  - Section 5: Cauchy–Schwarz estimates for continuous `g`-Bessel sequences and perturbation stability bounds for continuous bi-`g`-Bessel sequences (`bessel_stability_general`, `bessel_stability_additive`, `bessel_stability_weighted` for Theorem 5.1, Corollary 5.2, and Theorem 5.3).
- [`Papers/arxiv_2404_09743/KBiGFrames.lean`](Papers/arxiv_2404_09743/KBiGFrames.lean):
  - Section 6: identity specialization `K = 1`, Remark 6.2 reductions, explicit 3D Example 6.3 (`example6_3_isContinuousKBiGFrame` with sharp bounds `A = 2, B = 6`, plus counterexample `example6_3_upperBoundThree_counterexample` refuting upper bound `3`), symmetry (`IsContinuousKBiGFrame.symm`, Theorem 6.5), linear combinations and products (`IsContinuousKBiGFrame.linearComb`, `IsContinuousKBiGFrame.comp`, Theorem 6.6, plus counterexample `example6_6_1_counterexample`), finite sums and products (`IsContinuousKBiGFrame.finsetSum`, `IsContinuousKBiGFrame.listProd`, Corollary 6.7, plus counterexample `example6_7_1_counterexample`), norm condition `1 ≤ ‖K‖` (`isContinuousKBiGFrame_of_isContinuousBiGFrame_of_one_le_opNorm`, Theorem 6.8), Loewner order characterization `S_{Φ, Ψ} ≥ A K K^*` (`isContinuousKBiGFrame_iff_loewner_le_biGFrameOp`, Theorem 6.9), tightness characterization `S_{Φ, Ψ} = A K K^*` (`isTightContinuousKBiGFrame_iff_biGFrameOp_eq`, Corollary 6.10), and Douglas square-root factorization `K = S_{Φ, Ψ}^{1/2} U` (`isContinuousKBiGFrame_iff_exists_cfcSqrt_comp`, Theorem 6.11).
- [`Papers/arxiv_2404_09743/OperatorsAndStability.lean`](Papers/arxiv_2404_09743/OperatorsAndStability.lean):
  - Section 7: range inclusion `R(T) ≤ R(K)` (`isContinuousKBiGFrame_of_range_le`, Proposition 7.1), left-multiplication counterexample (`theorem7_2_leftMultiplication_counterexample`) and repaired right-composition theorems with `1 + T` and `1 + T^n` (`isContinuousKBiGFrame_comp_one_add_of_nonneg`, `isContinuousKBiGFrame_comp_one_add_pow_of_nonneg`, Theorem 7.2), right composition with `M^*` via Moore–Penrose pseudoinverse (`isContinuousKBiGFrame_comp_adjoint`, Theorem 7.3), and surjectivity characterization for tight `K`-bi-`g`-frames (`tight_comp_adjoint_isContinuousKBiGFrame_iff_surjective`, Theorem 7.4).
  - Section 8: counterexamples refuting the lower `K`-bi-`g`-frame bounds of Theorem 8.1, Corollary 8.2, Theorem 8.3, and Theorem 8.4 (`theorem8_1_lowerBound_counterexample`, `corollary8_2_lowerBound_counterexample`, `theorem8_3_lowerBound_counterexample`, `theorem8_4_lowerBound_counterexample`), unconditional proofs of the upper continuous bi-`g`-Bessel bounds (`theorem8_1_upperBessel`, `corollary8_2_upperBessel`, `theorem8_3_upperBessel`, `theorem8_4_upperBessel`), and sharp lower-bound repairs (`theorem8_1_sharp_repair`, `corollary8_2_sharp_repair`, `theorem8_3_sharp_repair`, `theorem8_4_sharp_repair`).

## Mathematical Scope

Every definition, remark, example, lemma, proposition, theorem, and corollary in Sections 2–8 of `arXiv:2404.09743v1` is formalized. Where the source preprint contains arithmetic or algebraic slips (Corollary 5.2, Example 6.3, Theorem 6.6(1), Corollary 6.7(1), Theorem 7.2, and the lower bounds in Section 8), both compiling counterexamples to the unamended statements and proofs of the sharp corrected statements are provided; see `## Formalization Notes` for details.

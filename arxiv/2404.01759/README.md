# Formalization of `arXiv:2404.01759v1`: Maximum Principles and Moving Planes Method for the Fractional $p(x,\cdot)$-Laplacian

## Formalization Notes

The following discrepancies in `arXiv:2404.01759v1` were identified during formalization, verified via Lean counterexamples, and resolved with sharp amended statements.

### 1. Jump Discontinuity at $t = 1$ in Section 2, Example 2.1(i)

- **Source location**: `arXiv:2404.01759v1`, Section 2, Example 2.1(i).
- **Source statement**: Example 2.1(i) states that for $t \ge 0$ and $0 < m < 1$,
  $$
  Q(t) = t\chi_{[0,1]}(t) + \left(\arctan(t) - \frac{\pi}{4}\right)\chi_{[1,\infty)}(t) + 1 - \frac{1}{\ln(m)}
  $$
  satisfies conditions $(\mathrm{P}_1)$ and $(\mathrm{P}_2)$, which require $Q$ to be continuous on $[0, \infty)$.
- **Note**: At $t = 1$, $\arctan(1) - \pi/4 = 0$, so the literal formula gives
  $$
  Q_{\mathrm{lit}}(1) = 1 + 0 + 1 - \frac{1}{\ln(m)} = 2 - \frac{1}{\ln(m)},
  $$
  whereas the right-hand limit is
  $$
  \lim_{t \to 1^+} Q_{\mathrm{lit}}(t) = 0 + 1 - \frac{1}{\ln(m)} = 1 - \frac{1}{\ln(m)}.
  $$
  Thus $Q_{\mathrm{lit}}$ has a jump discontinuity of size $1$ at $t = 1$ and is not continuous on $[0, \infty)$. Adding $+1$ to the second branch on $(1, \infty)$,
  $$
  Q(t) = t\chi_{[0,1]}(t) + \left(\arctan(t) - \frac{\pi}{4} + 1\right)\chi_{(1,\infty)}(t) + 1 - \frac{1}{\ln(m)},
  $$
  restores continuity at $t = 1$ while preserving monotonicity and all hypotheses $(\mathrm{P}_1)$–$(\mathrm{P}_2)$.
- **Counterexample and formalization**:
  - Literal definition: `Papers.arxiv_2404_01759.exampleExpQ1Literal` (`Papers/arxiv-2404.01759/TechnicalLemmas.lean`).
  - Disproof of continuity on $[0, \infty)$: `Papers.arxiv_2404_01759.not_exampleExpQ1Literal_continuousOn` (`Papers/arxiv-2404.01759/TechnicalLemmas.lean`).
  - Repaired profile and verification of $(\mathrm{P}_1)$–$(\mathrm{P}_2)$: `Papers.arxiv_2404_01759.exampleExpQ1` and `Papers.arxiv_2404_01759.exampleExpQ1_isVarExponentP1_and_P2` (`Papers/arxiv-2404.01759/TechnicalLemmas.lean`).

### 2. Boundary Equality on $\overline{\Omega} \cap T_\lambda$ in Section 3, Lemma 3.1

- **Source location**: `arXiv:2404.01759v1`, Section 3, Lemma 3.1.
- **Source statement**: Lemma 3.1 states that for a bounded domain $\Omega \subset H_\lambda$ under $(\mathrm{P}_1)$–$(\mathrm{P}_2)$ and any $x^0 \in \overline{\Omega}$,
  $$
  \frac{1}{|x^0 - y|^{N + s p(x^0, y)}} > \frac{1}{|x^0 - y_\lambda|^{N + s p(x^0, y_\lambda)}} \quad \text{for all } y \in H_\lambda.
  $$
- **Note**: Whenever $\overline{\Omega}$ meets the reflecting hyperplane $T_\lambda = \{x \in \mathbb{R}^N : x_1 = \lambda\}$ (for instance, $\Omega = H_0 \cap B_1(0) \subset H_0$ has $0 \in \overline{\Omega} \cap T_0$), any boundary point $x^0 \in \overline{\Omega} \cap T_\lambda$ is fixed by reflection ($x^0_\lambda = x^0$). Because reflection is an isometry, $|x^0 - y| = |x^0_\lambda - y_\lambda| = |x^0 - y_\lambda|$, and $(\mathrm{P}_2)$ gives $p(x^0, y) = p(x^0, y_\lambda)$; hence equality holds rather than strict inequality. On $\overline{\Omega} \subset \overline{H_\lambda}$, non-strict inequality holds everywhere, while strict inequality holds whenever $x^0 \in H_\lambda$ lies strictly in the open half-space (which is all that is needed in Theorems 3.2 and 3.3, because a negative minimum $x^0 \in \overline{\Omega}$ of $w_\lambda$ cannot lie on $T_\lambda$ where $w_\lambda = 0$).
- **Counterexample and formalization**:
  - Counterexample on $\Omega = H_0 \cap B_1(0)$ at $x^0 = 0 \in \overline{\Omega} \cap T_0$: `Papers.arxiv_2404_01759.not_lemma_3_1_literal_on_closure` and concrete $N = 2$ witness `Papers.arxiv_2404_01759.not_lemma_3_1_literal_witness` (`Papers/arxiv_2404_01759/MovingPlaneGeometry.lean`).
  - Sharp non-strict bound on $\overline{H_{\nu,\lambda}}$: `Papers.arxiv_2404_01759.reflectedKernelDiff_nonneg_of_mem_closure` (`Papers/arxiv_2404_01759/MovingPlaneGeometry.lean`).
  - Sharp strict inequality on the open half-space $H_{\nu,\lambda}$: `Papers.arxiv_2404_01759.kernel_gt_reflected_of_mem_leftHalfSpaceDir` and `Papers.arxiv_2404_01759.reflectedKernelDiff_pos` (`Papers/arxiv_2404_01759/MovingPlaneGeometry.lean`).

### 3. Zero-Witness Domain in Section 3, Theorem 3.2

- **Source location**: `arXiv:2404.01759v1`, Section 3, Theorem 3.2.
- **Source statement**: Theorem 3.2 states that if $w_\lambda(x) = 0$ at some point $x \in B_1(0)$, then $w_\lambda = 0$ almost everywhere in $\mathbb{R}^N$.
- **Note**: Whenever $T_\lambda \cap B_1(0) \neq \emptyset$ (for example, when $|\lambda| < 1$), every point $x \in T_\lambda \cap B_1(0)$ satisfies $x_\lambda = x$ and therefore $w_\lambda(x) = u(x_\lambda) - u(x) = 0$ identically, even when $w_\lambda > 0$ on $H_\lambda$. Thus the zero-witness hypothesis must be restricted to the open half-space domain $x \in \Omega_\lambda = H_\lambda \cap B_1(0)$ (and the formalization also relaxes $u \in (0, m)$ to $u \in [0, m]$).
- **Formalization**: `Papers.arxiv_2404_01759.antiSymmStrongMaxPrincipleDir` and `Papers.arxiv_2404_01759.antiSymmStrongMaxPrinciple_ball` (`Papers/arxiv_2404_01759/BoundaryHopf.lean`).

### 4. Additional Hypotheses Required on $q(x)$ in Section 4, Theorem 4.1

- **Source location**: `arXiv:2404.01759v1`, Section 4, Theorem 4.1, Eq. (4.2)–(4.3), and Step 1.
- **Source statement**: Theorem 4.1 states that if $(\mathrm{P}_1)$–$(\mathrm{P}_2)$ hold and $u \in C^{1,1}_{\mathrm{loc}}(\mathbb{R}^N) \cap L_{s p(x,\cdot)}$ with $u \in (0, 1)$ solves $(-\Delta)^s_{p(x,\cdot)} u(x) = u(x)^{q(x)}$ in $B_1(0)$ and $u(x) = 0$ outside $B_1(0)$ with $q \in C(B_1(0), (1, \infty))$, then $u$ is radially symmetric and monotone decreasing about the origin.
- **Note**: Two steps in the proof of Theorem 4.1 require additional conditions on $q(x)$ beyond $q \in C(B_1(0), (1, \infty))$:
  1. **Radial nondecreasing monotonicity of $q$ (`|x| ≤ |y| → q(x) ≤ q(y)`)**: In Eq. (4.2), the proof writes
     $$
     (-\Delta)^s_{p(x,\cdot)} u_\lambda(x) - (-\Delta)^s_{p(x,\cdot)} u(x) = q(x)\xi_\lambda^{q(x)-1}(x) w_\lambda(x) \quad \text{on } \Omega_\lambda = H_\lambda \cap B_1(0),
     $$
     whereas $(-\Delta)^s_{p(x,\cdot)} u_\lambda(x) = (-\Delta)^s_{p(x,\cdot)} u(x_\lambda) = u(x_\lambda)^{q(x_\lambda)}$ carries exponent $q(x_\lambda)$ rather than $q(x)$. When $x \in \Omega_\lambda$ and $\lambda \le 0$, we have $|x_\lambda| \le |x|$ and $0 < u(x_\lambda) < 1$, so $u(x_\lambda)^{q(x_\lambda)} \ge u(x_\lambda)^{q(x)}$ requires $q(x_\lambda) \le q(x)$. Moreover, for a non-radial continuous exponent such as $q(x) = 3 + x_1$ on $B_1(0)$ with $p \equiv 3$, any radially symmetric $u$ has radially symmetric $(-\Delta)^s_{p(x,\cdot)} u$ under $(\mathrm{P}_2)$, so $u(x)^{q(x)}$ would have to be radially symmetric, which is impossible when $0 < u(x) < m < 1$.
  2. **Lower bound $p^+ - 1 \le q(x)$ on $B_1(0)$**: In Step 1 of Theorem 4.1, the proof compares $C u(x^0)^{p^+ - 2} / \delta^{s p^-}$ against $q(x^0) u(x^0)^{q(x^0) - 1}$ as $\delta \to 0^+$ and $u(x^0) \to 0^+$, which requires $p^+ - 2 \le q(x^0) - 1$, i.e., $p^+ - 1 \le q(x)$ on $B_1(0)$.
- **Counterexample and formalization**:
  - Reflection invariance of $(-\Delta)^s_{p(x,\cdot)} u$ across hyperplanes through the origin for radially symmetric $u$ under $(\mathrm{P}_2)$: `Papers.arxiv_2404_01759.fracVarPLaplacian_reflectZero_of_isRadiallySymmetricOrigin` (`Papers/arxiv_2404_01759/BallCounterexamples.lean`).
  - Counterexample on genuine carriers ($N = 1$, $s = 1/4$, $m = 1/2$, $p \equiv 3$, $q(x) = 3 + x_1$) showing no positive solution in $B_1(0)$ can be radially symmetric about $0$ and giving a counterexample to Eq. (4.2): `Papers.arxiv_2404_01759.not_radiallySymmetric_of_ball_eq_nonradial_pow` and `Papers.arxiv_2404_01759.not_ball_pde_eq2c_of_nonradial_q` (`Papers/arxiv_2404_01759/BallCounterexamples.lean`).
  - Repaired radial decreasing monotonicity, radial symmetry, and constant-exponent theorems assuming `‖x‖ ≤ ‖y‖ → q x ≤ q y` and `expUpperBound p - 1 ≤ q x` on $B_1(0)$: `Papers.arxiv_2404_01759.radiallyDecreasing_of_ball_eq_pow`, `Papers.arxiv_2404_01759.radiallySymmetric_of_ball_eq_pow`, and `Papers.arxiv_2404_01759.radiallySymmetric_of_ball_eq_const_pow` (`Papers/arxiv_2404_01759/BallRadialSymmetry.lean`).

### 5. Range Convention $u \in (0, 1)$ vs. $u \in (0, m)$ in Section 4, Theorems 4.1–4.2

- **Source location**: `arXiv:2404.01759v1`, Section 4, Theorems 4.1 and 4.2.
- **Source statement**: Theorems 4.1 and 4.2 write $u \in (0, 1)$ in their statements, while Section 4 invokes the standing assumptions of Theorem 3.2 (which require $u \in (0, m)$ for the parameter $0 < m < 1$ from $(\mathrm{P}_1)$).
- **Note**: The formalization adopts $u \in (0, m)$ in Theorems 4.1 and 4.2 to match $(\mathrm{P}_1)$ and Theorem 3.2, where $|u(x) - u(y)| \le m$ is required so that $1 - 1/\ln(m) \le p^-$ ensures monotonicity of the signed-power difference.
- **Formalization**: `Papers.arxiv_2404_01759.radiallyDecreasing_of_ball_eq_pow`, `Papers.arxiv_2404_01759.radiallySymmetric_of_ball_eq_pow` (`Papers/arxiv_2404_01759/BallRadialSymmetry.lean`), and `Papers.arxiv_2404_01759.exists_isRadiallySymmetricAround_of_wholeSpace_eq` (`Papers/arxiv_2404_01759/RadialSymmetry.lean`).

## Source & Attribution

- **Title**: *Maximum principles and moving planes method for the fractional $p(x,\cdot)$-Laplacian*
- **Author(s)**: Anouar Bahrouni, Abdelhakim Sahbani, Ariel Salort
- **Copyright**: Copyright © 2024 Anouar Bahrouni, Abdelhakim Sahbani, Ariel Salort (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01759 (`arXiv:2404.01759v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, and main theorems in Sections 1–4 of `arXiv:2404.01759v1` are formalized and proved in Lean 4 (`namespace Papers.arxiv_2404_01759`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. The informal open problems listed in the unnumbered concluding remarks (`arXiv:2404.01759v1`, Section 4 concluding remarks) are research directions rather than mathematical claims and are outside the theorem scope.

## Mathematical Overview

For $s \in (0, 1)$, dimension $N \ge 1$, and a continuous variable exponent $p : \mathbb{R}^{2N} \to (2, \infty)$ satisfying $(\mathrm{P}_1)$ ($1 - 1/\ln m \le p^- \le p(x, y) \le p^+$ with $0 < m < 1$ and $s p^+ < N$) and $(\mathrm{P}_2)$ ($p(x, y) = Q(|x - y|)$ with $Q$ continuous, nondecreasing, and $t \mapsto t^{Q(t)}$ strictly increasing on $[0, \infty)$), the fractional $p(x, \cdot)$-Laplacian is defined as the Cauchy principal value
$$
(-\Delta)^s_{p(x,\cdot)} u(x) = \mathrm{p.v.} \int_{\mathbb{R}^N} \frac{|u(x) - u(y)|^{p(x,y)-2}(u(x) - u(y))}{|x - y|^{N + s p(x,y)}} \, dy.
$$

The formalization establishes:
1. Well-definedness of the principal-value integral on $C^{1,1}_{\mathrm{loc}}(\mathbb{R}^N) \cap L_{s p(x,\cdot)}$ via local odd-linear cancellation on $B_1(x) \setminus B_\varepsilon(x)$ and tail integrability on $\mathbb{R}^N \setminus B_1(x)$.
2. The Strong Maximum Principle for supersolutions on bounded open domains (Theorem 3.1), the Antisymmetric Strong Maximum Principle for reflected differences $w_\lambda(x) = u(x_\lambda) - u(x)$ (Theorem 3.2), and the quantitative boundary Hopf-type estimate as $x^k \in H_{\lambda_k}$ approaches $T_{\lambda_0}$ (Theorem 3.3).
3. The direct moving planes method yielding radial decreasing monotonicity and radial symmetry about the origin for positive solutions of $(-\Delta)^s_{p(x,\cdot)} u = u^{q(x)}$ in $B_1(0)$ vanishing outside $B_1(0)$ (Theorem 4.1), and radial symmetry around some center in $\mathbb{R}^N$ for decaying positive solutions of $(-\Delta)^s_{p(x,\cdot)} u = f(u)$ on $\mathbb{R}^N$ with $f'(t) \le 0$ for $t \le 1$ (Theorem 4.2).

## Section-to-Module Mapping

| Source item (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2404_01759.*`) |
|:--- |:--- |:--- |
| Sec. 1–2, Eq. (1.2), `L_{s p(x,·)}`, `(P₁)`–`(P₂)` (lines 90–194) | `Defs.lean` | `expLowerBound`, `expUpperBound`, `IsVarExponentP1Literal`, `IsVarExponentP1`, `IsRadialExponentP2`, `signedPow`, `IsLocC11`, `MemTailSpace`, `MemGlobalTailSpace`, `HasVarPLaplacianPV`, `fracVarPLaplacian`, `reflectDir`, `reflectCoord`, `antiSymmDiffDir`, `antiSymmDiff`, `IsRadiallySymmetricOrigin`, `IsRadiallyDecreasingOrigin`, `IsRadiallySymmetricAround` |
| Sec. 2, Example 2.1(i)–(ii) (lines 195–207) | `TechnicalLemmas.lean` | `exampleExpQ1Literal`, `not_exampleExpQ1Literal_continuousOn`, `exampleExpQ1`, `exampleExpQ2`, `exampleExpQ1_isVarExponentP1_and_P2`, `exampleExpQ2_isVarExponentP1_and_P2`, `exists_nonconstant_varExponent_P1_P2` |
| Sec. 2, Lemma 2.1 (lines 211–220) | `TechnicalLemmas.lean` | `inf_kernel_weight_pos`, `sInf_kernel_weight_pos` |
| Sec. 2, Lemma 2.2 (lines 224–290) | `OperatorRegularity.lean` | `integrableOn_varPLaplacianIntegrand_compl_ball`, `hasVarPLaplacianPV_of_isLocC11_memTailSpace`, `hasVarPLaplacianPV_of_isLocC11_memGlobalTailSpace`, `fracVarPLaplacian_reflectedFunDir`, `fracVarPLaplacian_reflectedFun` |
| Sec. 2, Lemma 2.3 (lines 293–343) | `TechnicalLemmas.lean` | `mvtSignedPowConst`, `mvt_signedPow_lowerBound`, `exists_between_signedPow_lowerBound` |
| Sec. 3, Theorem 3.1 (lines 347–397) | `MaximumPrinciples.lean` | `strongMaxPrinciple_nonneg_of_subsolution`, `strongMaxPrinciple_eq_zero_of_exists_zero`, `strongMaxPrinciple_varPLaplacian` |
| Sec. 3, Lemma 3.1 (lines 450–469) | `MovingPlaneGeometry.lean` | `not_lemma_3_1_literal_on_closure`, `not_lemma_3_1_literal_witness`, `reflectedKernelDiff_nonneg_of_mem_closure`, `reflectedKernelDiff_pos`, `kernel_gt_reflected_of_mem_leftHalfSpaceDir` |
| Sec. 3, Theorem 3.2 (lines 425–446, 473–583) | `BoundaryHopf.lean` | `antiSymmStrongMaxPrincipleDir`, `antiSymmStrongMaxPrinciple_ball` |
| Sec. 3, Theorem 3.3 (lines 588–650) | `BoundaryHopf.lean` | `boundaryHopfEstimateDir_of_exists_pos`, `boundaryHopfEstimateDir`, `boundaryHopfEstimateDir_limsup_neg`, `boundaryHopfEstimate`, `boundaryHopfEstimate_limsup_neg` |
| Sec. 4, Theorem 4.1 (lines 667–822) | `BallRadialSymmetry.lean`, `BallCounterexamples.lean` | `not_radiallySymmetric_of_ball_eq_nonradial_pow`, `not_ball_pde_eq2c_of_nonradial_q`, `radiallyDecreasing_of_ball_eq_pow`, `radiallySymmetric_of_ball_eq_pow`, `radiallySymmetric_of_ball_eq_const_pow` |
| Sec. 4, Theorem 4.2 (lines 827–884) | `RadialSymmetry.lean` | `exists_isRadiallySymmetricAround_of_wholeSpace_eq` |
| Root re-export | `Papers/arxiv-2404.01759.lean` | Imports and re-exports all nine modules above |

# Formalization of `arXiv:2406.04884v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in Benedetta Bertoli, Benjamin D. Goddard, and
Grigorios A. Pavliotis, *Stability of stationary states for mean field models with multichromatic
interaction potentials* (`arXiv:2406.04884v3`).

All declarations reside in `namespace Papers.arxiv_2406_04884` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below refer strictly to the compiled LaTeX source `main.tex`
of `arXiv:2406.04884v3` (excluding commented lines and `\begin{comment}` blocks). Each discrepancy
is accompanied by a verified Lean counterexample and the corresponding amended theorem in
`namespace Papers.arxiv_2406_04884`.

---

### 1. Proposition 2.1 (`prop:kura`, Section 2.1, line 215): $\mathcal{F}(\rho, \beta, \kappa) = 0$ vs. Stationary Equation

- **Source statement (`arXiv:2406.04884v3`, Section 2.1, line 215)**:
  Proposition 2.1 states that for $\beta > \beta_c$, "the equation $\mathcal{F}(\rho, \beta, \kappa) = 0$ has only two solutions in $L^2([0, 2\pi])$ (up to translations)", where $\mathcal{F}$ is the free energy functional defined in Eq. `(e:free_en)` (line 125).
- **Note**:
  The free energy $\mathcal{F}(\rho, \beta, 1)$ does not vanish at stationary states: for every $\beta > 0$ and $k \ge 1$, the uniform stationary state has $\mathcal{F}(\rho_0, \beta, 1) = -\log(2\pi)/\beta < 0$, and for $\beta > 2$ the nontrivial stationary state $\rho_\beta$ has strictly smaller (hence also strictly negative) free energy. The intended equation is the stationarity condition (Kirkwood–Monroe fixed-point equation `(e:lane_emden)` / stationary McKean–Vlasov PDE `(e:mckean_external)` / criticality $\frac{\delta \mathcal{F}}{\delta \rho} = \text{const}$).
- **Lean counterexample**:
  `freeEnergy_uniformDensity_neg` and `freeEnergy_kuramotoNontrivialDensity_neg` in `Papers/arxiv_2406_04884/KuramotoPhaseTransition.lean`.
- **Amended theorems**:
  `kuramoto_stationary_unique_of_le_two` and `kuramoto_stationary_classification_of_gt_two` in `Papers/arxiv_2406_04884/KuramotoPhaseTransition.lean` prove that up to spatial translation, the Kirkwood–Monroe equation has a unique solution (the uniform density) for $0 < \beta \le 2$ and exactly two solutions ($\rho_0$ and $\rho_\beta$) for $\beta > 2$.

---

### 2. Section 2.1, Eq. `(e:stationary_state)` (lines 234–238) and Section 2.2, Eq. `(stationaryrho)` (lines 291–303): Missing Evenness / Sine-Moment Terms and Missing Minus Sign in $Z$

- **Source statement (`arXiv:2406.04884v3`, Section 2.1, lines 234–238 and Section 2.2, lines 291–303)**:
  Lines 234–238 state that if $W(x) = \sum_{k=1}^n a_k \cos(kx)$ and $V(x) = \sum_{k=1}^{n'} v_k \cos(kx)$, then "every stationary state can be written as"
  $$\rho_\infty(x) = \frac{1}{Z} \exp\!\left(-\beta \sum_{k=1}^{\max\{n, n'\}} (v_k + r_k a_k) \cos(kx)\right),$$
  with
  $$Z = \int_0^{2\pi} \exp\!\left(\beta \sum_{k=1}^{\max\{n', n\}} (v_k + r_k a_k) \cos(kx)\right)$$
  (omitting the minus sign in the exponent of $Z$), and lines 291–303 assert the analogous pure-cosine formula `(stationaryrho)` for invariant measures of the bichromatic potential without assuming $\rho$ is even.
- **Note**:
  1. **Evenness / sine-moment requirement (lines 234 and 293)**: Without assuming $\rho$ is even (so that the sine moments $s_k = \int_0^{2\pi} \sin(kx)\rho(x)\,\mathrm{d}x$ vanish), the convolution $(W \star \rho)(x) = \sum_{k=1}^n a_k (r_k \cos(kx) + s_k \sin(kx))$ includes sine terms. In particular, for $V = 0$, $W(x) = -\cos x$, and $\beta = 3 > 2$, the translated stationary density $\rho(x) = \rho_3(x - \pi/2) \propto \exp(3 R_3 \sin x)$ solves both the Kirkwood–Monroe equation and the stationary McKean–Vlasov PDE, yet is not even and cannot equal any pure-cosine density of the form `(e:stationary_state)` or `(stationaryrho)`.
  2. **Missing minus sign in $Z$ (line 238)**: When $\sum_k (v_k + r_k a_k) \cos(kx)$ is not identically anti-symmetric under a phase shift (for instance, with both $\cos x$ and $\cos(2x)$ terms nonzero), flipping the sign in the exponent strictly changes the integral, so dividing by the printed $Z$ does not produce a probability density integrating to $1$.
- **Lean counterexamples**:
  `non_even_stationary_counterexample` (part 1) and `erratum_selfConsistencyZ_sign_counterexample` (part 2, exhibiting both the bichromatic exponent $\cos x + \cos(2x)$ and a genuine stationary state with $V(x) = -\cos x - \cos(2x)$, $W = 0$, $\beta = 1$) in `Papers/arxiv_2406_04884/SelfConsistencyAndInverse.lean`.
- **Amended theorems**:
  `isKirkwoodMonroe_cosPoly_general` (general cosine–sine form for arbitrary periodic stationary states), `isKirkwoodMonroe_even_iff_selfConsistency`, `isKirkwoodMonroe_bichromatic_even_iff`, and `integral_selfConsistencyDensity` in `Papers/arxiv_2406_04884/SelfConsistencyAndInverse.lean`, using `selfConsistencyZ` with the matching minus sign $-\beta \sum_k (v_k + r_k a_k) \cos(kx)$ and explicit `Function.Even ρ` for the pure-cosine reduction.

---

### 3. Section 2.1, Lemma 2.2 (lines 249–259): Non-Negativity vs. Strict Positivity, and Sign in Proof Formula for $V$

- **Source statement (`arXiv:2406.04884v3`, Section 2.1, lines 249–259)**:
  Lemma 2.2 states that for any smooth, non-negative, $2\pi$-periodic function $\hat\rho$ and fixed interaction kernel $W$, there exists an external potential $V$ making $\hat\rho$ an equilibrium of `(e:mckean_external)`. In the proof (line 258), $V$ is written as $V(x) = f(x) + (W \star \hat\rho)(x) - c$ where $\hat\rho(x) = \exp(-\beta f(x))$.
- **Note**:
  1. **Strict positivity required**: Any smooth equilibrium of the Kirkwood–Monroe equation with continuous $V$ (or $C^2$ stationary PDE solution with $C^2$ potentials $V, W$ and $\beta > 0$) cannot vanish anywhere; in particular, the smooth non-negative $2\pi$-periodic probability density $\hat\rho(x) = (1 + \cos x)/(2\pi)$ vanishes at $x = \pi$ with $\hat\rho'(\pi) = 0$ and $\hat\rho''(\pi) = 1/(2\pi) > 0$, making the stationary PDE operator equal to $(2\pi\beta)^{-1} \ne 0$ at $x = \pi$ for every $C^2$ potential $V$.
  2. **Sign of $(W \star \hat\rho)$ in the proof (line 258)**: Solving $f(x) = V(x) + (W \star \hat\rho)(x) - \log Z$ for $V$ gives $V(x) = f(x) - (W \star \hat\rho)(x) + c$, not $f(x) + (W \star \hat\rho)(x) - c$. With the printed $+$ sign, the exponent becomes $-\beta(f + 2 W \star \hat\rho - c)$, which fails to reproduce $\hat\rho$ whenever $W \star \hat\rho$ is non-constant.
- **Lean counterexamples**:
  `lemma_inverse_potential_counterexample` (part 1) and `lemma_inverse_potential_line258_sign_counterexample` (part 2, with $\beta = \kappa = 1$, $W(x) = -\cos x$, $\hat\rho(x) = (2 + \cos x)/(4\pi) > 0$) in `Papers/arxiv_2406_04884/SelfConsistencyAndInverse.lean`.
- **Amended theorems**:
  `exists_confiningPotential_of_pos` and `inverseConfiningPotential_spec` in `Papers/arxiv_2406_04884/SelfConsistencyAndInverse.lean`, assuming strict positivity $\hat\rho(x) > 0$ (and normalization $\int_0^{2\pi} \hat\rho = 1$) with $V(x) = -\beta^{-1}\log\hat\rho(x) - \kappa (W \star \hat\rho)(x) + c$.

---

### 4. Section 2.1, Fourier-Mode Count Remark (line 261): Modes of $\rho$ vs. Modes of $\log \rho$

- **Source statement (`arXiv:2406.04884v3`, Section 2.1, line 261)**:
  Line 261 remarks that "the maximum number of non-zero Fourier modes required to produce an equilibrium distribution with $M$ non-zero Fourier modes under a kernel with $n$ non-zero Fourier modes is $\max\{n, M\}$."
- **Note**:
  Because $V = -\beta^{-1}\log \rho - \kappa (W \star \rho) + c$, the Fourier support of $V$ is controlled by the Fourier modes of $\log \rho$ and $W$, not those of $\rho$ itself. For the smooth, strictly positive, $2\pi$-periodic probability density $\rho(x) = (2 + \cos x)/(4\pi)$ ($M = 1$ non-zero Fourier mode) and $W(x) = -\cos x$ ($n = 1$ non-zero Fourier mode) at $\beta = \kappa = 1$, any 1-mode trigonometric confining potential $V(x) = c + d_1 \cos x + e_1 \sin x$ would yield a Gibbs density satisfying $\rho(0)\rho(\pi) = \rho(\pi/2)\rho(3\pi/2)$, whereas $\frac{3}{16\pi^2} \ne \frac{4}{16\pi^2}$.
- **Lean counterexample**:
  `inverse_mode_bound_line261_counterexample` in `Papers/arxiv_2406_04884/SelfConsistencyAndInverse.lean`.
- **Amended theorems**:
  `inverseConfiningPotential_cosPoly_modes` and `exists_cosPoly_confiningPotential_of_log_cosPoly` in `Papers/arxiv_2406_04884/SelfConsistencyAndInverse.lean`, which prove the $\max\{n, M\}$ bound when $\log \rho$ (rather than $\rho$ itself) is a cosine polynomial of degree $M$.

---

### 5. Section 2.2, Eq. `(e:self_consist_single)` (lines 268–273): Sign in Exponent of Kuramoto Self-Consistency Equation

- **Source statement (`arXiv:2406.04884v3`, Section 2.2, lines 268–273)**:
  For the Kuramoto interaction $W(x) = -\cos x$ ($a_1 = -1$), lines 268–273 write $\rho(x) = Z^{-1} \exp(-\beta r \cos x)$ and
  $$r = \frac{\int_0^{2\pi} \cos(x) \exp(-\beta r \cos(x)) \, \mathrm{d}x}{\int_0^{2\pi} \exp(-\beta r \cos(x)) \, \mathrm{d}x}.$$
- **Note**:
  Because $a_1 = -1$, the exponent in Eq. `(e:stationary_state)` is $-\beta (r a_1) \cos x = +\beta r \cos x$ (as used later in Section 4.1, line 772). With the minus sign $-\beta r \cos x$, the right-hand side equals $-I_1(\beta r)/I_0(\beta r)$, which has the opposite sign to $r$ for every $r \ne 0$, so $r = 0$ is the unique real solution for all $\beta > 0$ and no phase transition occurs.
- **Lean counterexample**:
  `kuramoto_signed_selfConsistency_only_zero` in `Papers/arxiv_2406_04884/BesselRatio.lean`.
- **Amended theorems**:
  `existsUnique_pos_kuramoto_root` (`Papers/arxiv_2406_04884/BesselRatio.lean`), `kuramoto_stationary_unique_of_le_two`, and `kuramoto_stationary_classification_of_gt_two` (`Papers/arxiv_2406_04884/KuramotoPhaseTransition.lean`), using $+\beta r \cos x$.

---

### 6. Section 2.2, Eqs. `(e:inv_meas_magnetic)`–`(e:inv_meas_magnetic_beta)` (lines 276–289): Field-Strength Condition $\eta < a$ for the Secondary Stationary State

- **Source statement (`arXiv:2406.04884v3`, Section 2.2, lines 276–289)**:
  For the magnetic Kuramoto model with $V(x) = -\eta \cos x$ and $W(x) = -a \cos x$, lines 280–289 state without restricting the ratio $\eta / a$ that there is a critical $\beta_c$ above which a second stationary state $\rho_*$ with $a^* < 0 < a^{\min}$ exists. (Eqs. `(e:inv_meas_magnetic)`–`(e:inv_meas_magnetic_beta)` also retain $\cos(2\pi x)$ from the $[0, 1]$-periodic convention of the cited reference and print $1/Z_{\min}$ alongside $Z_*$ in Eq. `(e:inv_meas_magnetic_beta)`.)
- **Note**:
  Because $|I_1(z)/I_0(z)| < 1$ for all $z \in \mathbb{R}$, the scalar self-consistency equation $c - \beta a \, I_1(c)/I_0(c) = \beta \eta$ has no negative solution $c < 0$ whenever $a \le \eta$: in that regime $\rho_{\min}$ is the unique stationary state for every $\beta > 0$, and no second branch $\rho_*$ bifurcates at any finite $\beta$. A finite critical threshold $\beta_c(a, \eta) > 2/a$ with a negative branch exists precisely when $0 < \eta < a$.
- **Lean counterexample**:
  `magnetic_unique_stationary_of_ge` in `Papers/arxiv_2406_04884/MagneticKuramoto.lean` (proving uniqueness of `magneticMinDensity β a η` for all $\beta > 0$ whenever $0 < a \le \eta$).
- **Amended theorems**:
  `two_div_lt_magneticCriticalBeta`, `magnetic_unique_stationary_of_lt_criticalBeta`, `exists_neg_magnetic_stationary_of_gt_criticalBeta`, `magneticMinDensity_minimizes_freeEnergy`, `magneticMinDensity_unique_minimizer`, `magneticMinDensity_unique_minimizer_continuous`, and `freeEnergy_magneticMinDensity_lt_of_neg_param` in `Papers/arxiv_2406_04884/MagneticKuramoto.lean` (with explicit $0 < \eta < a$ for the bifurcation and consistent $2\pi$-periodic $\cos x$ and normalization $Z_*$).

---

### 7. Section 3.1, Eq. `(evalue)` (line 598): Sign of the Integral Term

- **Source statement (`arXiv:2406.04884v3`, Section 3.1, line 598)**:
  Eq. `(evalue)` writes the eigenvalue problem for the second variation of the free energy at $\rho_0 = 1/(2\pi)$ as
  $$2\pi \frac{\mathrm{d}^2 q}{\mathrm{d}x^2} + \beta \int_0^{2\pi} q(y) \left(\sum_{k=1}^n k^2 a_k \cos(k(x-y))\right) \mathrm{d}y = -2\lambda q.$$
- **Note**:
  Multiplying the kernel $K(x,y) = \frac{1}{2}\sum_{k=1}^n k^2 a_k \cos(k(x-y)) - \frac{\beta^{-1}}{2} \delta(x-y) (2\pi \partial_x^2)$ by $-2\beta$ produces a **minus** sign in front of the integral term:
  $$2\pi \frac{\mathrm{d}^2 q}{\mathrm{d}x^2} - \beta \int_0^{2\pi} q(y) \left(\sum_{k=1}^n k^2 a_k \cos(k(x-y))\right) \mathrm{d}y = -2\lambda q.$$
  This minus sign is needed to obtain the eigenvalue $\lambda_s = \frac{\pi s^2}{2}(2 + \beta a_s)$ printed on line 610 (for $a_1 = -1$, $\beta = 4$, $q(x) = \sin x$, the literal $+\beta$ operator yields $\lambda = 3\pi > 0$ instead of $\lambda_1 = -\pi < 0$).
- **Lean counterexample**:
  `secondVarEigenOpPaper_line598_counterexample` in `Papers/arxiv_2406_04884/UniformStability.lean`.
- **Amended theorems**:
  `secondVarEigenOp_sin_mode` and `secondVarEigenOp_cos_mode` in `Papers/arxiv_2406_04884/UniformStability.lean`.

---

### 8. Section 3.1 (line 612): Positivity Inequalities for $\lambda_s$

- **Source statement (`arXiv:2406.04884v3`, Section 3.1, line 612)**:
  Immediately after $\lambda_s = \frac{\pi s^2}{2}(2 + \beta a_s)$, line 612 states: "This is positive for $\beta a_s < -2$, so $\beta < -\frac{a_s}{2}$."
- **Note**:
  For $s \ge 1$ and $a_s < 0$, $\lambda_s > 0$ holds if and only if $2 + \beta a_s > 0$, i.e., $\beta a_s > -2$ and $\beta < -2 / a_s$ (not $\beta a_s < -2$ and not $\beta < -a_s / 2$, which inverts $a_s$). Note that the very next sentence on line 612 uses the correct threshold $\beta_c = \min_k \{ -2/a_k : 1 \le k \le n \}$. For $a_1 = -1$ and $\beta = 1$, $\lambda_1 = \pi/2 > 0$, while both $\beta a_1 < -2$ and $\beta < -a_1/2$ are false.
- **Lean counterexample**:
  `secondVarEigenvalue_line612_counterexample` in `Papers/arxiv_2406_04884/UniformStability.lean`.
- **Formalized statement**:
  `secondVarEigenvalue_pos_iff_lt_criticalBeta` in `Papers/arxiv_2406_04884/UniformStability.lean`.

---

### 9. Section 3.2 (line 690): Missing Factor of $j$ in Growth Rate $\gamma_j$ for $j \le n$

- **Source statement (`arXiv:2406.04884v3`, Section 3.2, line 690)**:
  From $\gamma_j = -\frac{j}{2\pi} \int_0^{2\pi} \sin(jy) \sum_{k=1}^n k a_k \sin(ky) \, \mathrm{d}y - \beta^{-1} j^2$ (line 682), line 690 evaluates the case $j \le n$ as
  $$\gamma_j = -\frac{1}{2\pi} \int_0^{2\pi} \sin(jy) \sum_{k=1}^n k a_k \sin(ky) \, \mathrm{d}y - \beta^{-1} j = -\frac{j a_j}{2} - \beta^{-1} j.$$
- **Note**:
  An overall factor of $j$ was dropped from both terms on line 690; the exact evaluation of line 682 (and of the linearized McKean–Vlasov operator on $\cos(jx)$ and $\sin(jx)$) for $1 \le j \le n$ is
  $$\gamma_j = -\frac{j^2 a_j}{2} - \beta^{-1} j^2 = -j^2\!\left(\frac{a_j}{2} + \beta^{-1}\right).$$
  Because $j > 0$, the sign condition $\gamma_j > 0 \iff \beta > -2/a_j$ is unaffected, but the numerical value differs whenever $j \ge 2$ (e.g., for $j = n = 2$, $a_2 = -1$, $\beta = 1$, the exact growth rate is $-2$ rather than $-1$).
- **Lean counterexample**:
  `growthRate_line690_counterexample` in `Papers/arxiv_2406_04884/UniformStability.lean`.
- **Amended theorems**:
  `growthRateIntegral_cosPoly`, `linearizedUniformOp_cos_mode`, and `linearizedUniformOp_sin_mode` in `Papers/arxiv_2406_04884/UniformStability.lean`.

---

### 10. Section 4.2 (lines 1016 and 1106): Second-Order Harmonic Eigenvalue Correction for $m = n$

- **Source statement (`arXiv:2406.04884v3`, Section 4.2, lines 1016 and 1106)**:
  For the higher harmonic potential $W(x) = -\cos(nx)$ and mode $m = n$, line 1016 writes
  $$E_2 = -\frac{5 n^2}{12} - \frac{n^2}{4} = \frac{2 n^2}{3},$$
  and the third bullet on line 1106 writes
  $$E_n = -n^2 - \delta^2\!\left(\frac{n^2}{6}\right).$$
- **Note**:
  Both sums $-5 n^2 / 12 - n^2 / 4$ evaluate to $-2 n^2 / 3$ (strictly negative, not $+2 n^2 / 3$ and not $-n^2 / 6$). Correspondingly, the perturbed eigenvalue is $E = -n^2 - \frac{2}{3} n^2 \delta^2$, which agrees with the Kuramoto result $E = -1 - \frac{2}{3} \delta^2$ at $n = 1$ and with the paper's numerical tables in Section 4.2 for $m = n = 2, \delta = 0.1$ ($-4 - \frac{8}{3}(0.01) \approx -4.0267$, Table 1) and $m = n = 3, \delta = 0.1$ ($-9 - 6(0.01) = -9.0600$, Table 2). Note also a minor typographical condition repeat on line 995 ($m \ne n/2$ printed on both branches of the piecewise definition of $E_1$, where the second branch is $m = n/2$).
- **Lean counterexamples**:
  `harmonic_E2_line1016_counterexample` and `harmonic_E2_line1106_counterexample` in `Papers/arxiv_2406_04884/HarmonicPerturb.lean`.
- **Amended theorems**:
  `harmonic_E1`, `harmonic_E2`, `harmonic_order_one_eigenvalue`, and `harmonic_order_two_eigenvalue` in `Papers/arxiv_2406_04884/HarmonicPerturb.lean`.

---

### 11. Section 4.3 (line 1327): Sign of $U''$ in the Bichromatic Schrödinger Operator

- **Source statement (`arXiv:2406.04884v3`, Section 4.3, lines 1320–1328)**:
  For $W(x) = -\cos x - \frac{1}{2} \cos(2x)$, line 1321 defines $U(x) := \frac{\beta}{2} (W \star \rho_\infty)(x) = -\frac{\beta}{2} r_1 \cos x - \frac{\beta}{4} r_2 \cos(2x)$, and lines 1326–1327 write
  $$H f = f'' - \left(\frac{(U')^2}{4} + \frac{U''}{2}\right) f = f'' - \left(\frac{\beta^2}{4}(r_1 \sin x + r_2 \sin(2x))^2 + \frac{\beta}{2}(r_1 \cos x + 2 r_2 \cos(2x))\right) f.$$
- **Note**:
  Under the ground-state transformation $H f = \rho_\infty^{-1/2} \mathcal{L}(\rho_\infty^{1/2} f)$ derived on lines 753–768 with $\mathcal{U} = W \star \rho_\infty = -r_1 \cos x - \frac{r_2}{2} \cos(2x)$ (note also the factor of $\frac{\beta}{2}$ in $U$ vs. $\mathcal{U}$, since $\mathcal{U}' = r_1 \sin x + r_2 \sin(2x)$ and $\mathcal{U}'' = r_1 \cos x + 2 r_2 \cos(2x)$), the exact ground-state potential is
  $$\Phi(x) = \frac{\beta^2}{4} (\mathcal{U}'(x))^2 - \frac{\beta}{2} \mathcal{U}''(x) = \frac{\beta^2}{4}(r_1 \sin x + r_2 \sin(2x))^2 - \frac{\beta}{2}(r_1 \cos x + 2 r_2 \cos(2x)),$$
  with a **minus** sign on the second derivative term (matching the Kuramoto formula on line 781). With the $+\frac{\beta}{2}$ sign written on line 1327, the ground state $\rho_\infty^{1/2} \propto \exp(-\beta \mathcal{U}/2)$ fails to lie in $\ker H$ whenever $\beta, r_1, r_2 > 0$. This sign carries through to $H_2$ on line 1352: the paper's printed operator gives $H_2 f = -\frac{1}{2}\sqrt{\frac{3}{2}}(1 + 3\cos(2x)) f$ and $E_2(n=1) = -(36)^{1/4}/12 - \frac{3}{2}\sqrt{\frac{3}{2}} = -\frac{5}{3}\sqrt{\frac{3}{2}}$, whereas the true ground-state operator gives $H_2^{\mathrm{true}} f = -\frac{1}{2}\sqrt{\frac{3}{2}}(1 - 5\cos(2x)) f$ and $E_2^{\mathrm{true}}(n=1) = +\frac{1}{3}\sqrt{\frac{3}{2}}$ (while $E_2$ for $n \ge 2$ is unchanged). Shifting $x \mapsto x + \pi$ flips the sign of $H_1$ ($\cos(x + \pi) = -\cos x$, leaving $E_1$ and $\langle \psi_0, H_1 \psi_1 \rangle$ invariant) while preserving $H_2^{\mathrm{true}}$.
- **Lean counterexample**:
  `bichromatic_line1327_counterexample` in `Papers/arxiv_2406_04884/BichromaticPerturb.lean`.
- **Amended theorems**:
  `groundStatePotential_bichromatic`, `bichromaticTrueOp_asymp`, `bichromaticTrueOp_shift_asymp`, `bichromatic_E2_true`, and `bichromatic_order_two_eigenvalue_true` (alongside the exact formalization of the printed operator in `bichromaticPaperOp_asymp`, `bichromatic_E2_paper_one`, `bichromatic_E2_paper_one_radical`, `bichromatic_E2_paper_ne_one`, and `bichromatic_order_two_eigenvalue_paper`) in `Papers/arxiv_2406_04884/BichromaticPerturb.lean`.

## Source & Attribution

- **Title**: *Stability of stationary states for mean field models with multichromatic interaction potentials*
- **Author(s)**: Benedetta Bertoli, Benjamin D. Goddard, Grigorios A. Pavliotis
- **Copyright**: Copyright © 2025 Benedetta Bertoli, Benjamin D. Goddard, Grigorios A. Pavliotis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04884 (`arXiv:2406.04884v3`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves all analytical definitions, lemmas, propositions, and perturbative
calculations in Sections 1–4 of `arXiv:2406.04884v3`, as well as the analytical critical inverse
temperatures $\beta_c$ stated for the interaction potentials in Section 5, under standard Lean
axioms.

**Outside formal proof scope**:
- Numerical PDE and SDE simulations in Section 5 (pseudospectral time-integration of the
  McKean–Vlasov PDE, Euler–Maruyama Monte Carlo simulations of the $N$-particle interacting
  diffusion system, and the numerical Haken–Kelso–Bunz bifurcation plots).
- Numerical matrix eigenvalue computations (`MATLAB` `eig` tables and figures in Section 4).
- Empirical curve-fitting / regression derivation of the ansatz $r_2(\beta) = \sqrt{3/2 - 3/\beta}$
  in Section 4.3; the formalization proves the analytical quadratic truncation
  $r_1 = \sqrt{r_2(r_2 + 2/\beta)}$, derives the exact $O(\eta^3)$ asymptotic expansions of both
  the printed and ground-state Schrödinger operators from this ansatz (`bichromaticPaperOp_asymp`,
  `bichromaticTrueOp_asymp`, `bichromaticTrueOp_shift_asymp`), and computes the exact
  Rayleigh–Schrödinger eigenvalues.

Algebraic, sign, and hypothesis discrepancies found in the compiled text of `arXiv:2406.04884v3`
are documented with compiling Lean counterexamples and proved amended statements in
`## Formalization Notes`.

## Module Overview

| Source Section (`arXiv:2406.04884v3`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Sections 1–4 (trigonometric identities) | `Papers/arxiv_2406_04884/TrigIntegrals.lean` | Orthogonality and product integrals of $\cos(mx), \sin(nx)$ on $[0, 2\pi]$. |
| Sections 1, 2.1, 3, 4 (core setup) | `Papers/arxiv_2406_04884/Defs.lean` | Periodic convolution, free energy $\mathcal{F}$, stationary McKean–Vlasov PDE, Kirkwood–Monroe map and equivalence (`isStationaryPDE_of_isKirkwoodMonroe`, `isKirkwoodMonroe_of_isStationaryPDE`), cosine-polynomial potentials, critical threshold $\beta_c$, probability measures on `AddCircle (2 * π)`, rescaled Fokker–Planck and Schrödinger operators. |
| Section 2.1 (H-stable potentials) | `Papers/arxiv_2406_04884/HStable.lean` | Convexity of the free energy (`freeEnergy_convex_of_hStable`), global minimization by the uniform density (`uniformDensity_minimizes_freeEnergy_of_hStable`), and uniqueness of the uniform stationary state (`eq_uniformDensity_of_isKirkwoodMonroe_hStable`). |
| Sections 2.1–2.2 (Bessel ratio & order parameter) | `Papers/arxiv_2406_04884/BesselRatio.lean` | Strict monotonicity and limits of `Real.besselIRatioDiv 0` complementing `Real.besselIRatio` (`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio`), unique positive Kuramoto order parameter $R_\beta$ for $\beta > 2$ (`existsUnique_pos_kuramoto_root`), limits $R_\beta \to 0$ ($\beta \to 2^+$) and $R_\beta \to 1$ ($\beta \to \infty$), and counterexample to the minus-sign Kuramoto self-consistency equation (`kuramoto_signed_selfConsistency_only_zero`). |
| Section 2.1 (Proposition 2.1) | `Papers/arxiv_2406_04884/KuramotoPhaseTransition.lean` | Generalized Kuramoto model $W(x) = -\cos(kx)$ on `TauCeti.Probability.vonMisesPDFReal` and `Real.besselIRatio 0`: classification of all stationary states up to translation (`kuramoto_stationary_unique_of_le_two`, `kuramoto_stationary_classification_of_gt_two`), continuous transition at $\beta_c = 2$, global free-energy minimization (`kuramotoNontrivialDensity_minimizes_freeEnergy`), narrow convergence in `ProbabilityMeasure (AddCircle (2 * π))` to equidistributed Dirac measures (`tendsto_kuramotoNontrivialMeasure_atTop`), and sign check for $\mathcal{F}(\rho, \beta, \kappa) = 0$ (`freeEnergy_uniformDensity_neg`, `freeEnergy_kuramotoNontrivialDensity_neg`). |
| Sections 2.1–2.2 (self-consistency & Lemma 2.2) | `Papers/arxiv_2406_04884/SelfConsistencyAndInverse.lean` | Non-stationarity of uniform density for non-constant $V$ (`not_isKirkwoodMonroe_uniformDensity_of_nonconst_confining`, `not_isStationaryPDE_uniformDensity_of_nonconst_confining`), general cosine–sine expansion (`isKirkwoodMonroe_cosPoly_general`), even self-consistency reduction (`isKirkwoodMonroe_even_iff_selfConsistency`, `isKirkwoodMonroe_bichromatic_even_iff`), non-even counterexample (`non_even_stationary_counterexample`), $Z$-sign counterexample (`erratum_selfConsistencyZ_sign_counterexample`), Lemma 2.2 counterexamples and repaired existence (`lemma_inverse_potential_counterexample`, `lemma_inverse_potential_line258_sign_counterexample`, `exists_confiningPotential_of_pos`), and Fourier-mode bound counterexample and repair (`inverse_mode_bound_line261_counterexample`, `exists_cosPoly_confiningPotential_of_log_cosPoly`). |
| Section 2.2 (magnetic Kuramoto model) | `Papers/arxiv_2406_04884/MagneticKuramoto.lean` | Noisy Kuramoto model in an external magnetic field ($V(x) = -\eta\cos x$, $W(x) = -a\cos x$) via `TauCeti.Probability.vonMisesPDFReal` and `Real.besselIRatio 0`: symmetry breaking and scalar reduction (`isKirkwoodMonroe_magnetic_iff`), unique positive minimizer branch (`existsUnique_pos_magnetic_param`), critical threshold $\beta_c(a,\eta) > 2/a$, uniqueness below $\beta_c$ and for $\eta \ge a$ (`magnetic_unique_stationary_of_lt_criticalBeta`, `magnetic_unique_stationary_of_ge`), negative-branch bifurcation above $\beta_c$ (`exists_neg_magnetic_stationary_of_gt_criticalBeta`), and unique global free-energy minimization (`magneticMinDensity_minimizes_freeEnergy`, `magneticMinDensity_unique_minimizer`, `magneticMinDensity_unique_minimizer_continuous`, `freeEnergy_magneticMinDensity_lt_of_neg_param`). |
| Sections 3.1–3.2 & 5 (uniform stability) | `Papers/arxiv_2406_04884/UniformStability.lean` | Second variation of $\mathcal{F}$ via Gâteaux derivatives, Parseval Fourier series, cumulative perturbation integration by parts, eigenvalue problem, and linearized McKean–Vlasov Fourier growth rates; threshold $\beta_c = \min_k(-2/a_k)$, exact values for Kuramoto, multichromatic, and Hodgkin–Huxley examples, and counterexamples to compiled sign/algebra slips. |
| Section 4 intro (ground-state transform) | `Papers/arxiv_2406_04884/GroundState.lean` | Ground-state transformation $\rho_\infty^{-1/2} \mathcal{L}(\rho_\infty^{1/2} f) = f'' - \Phi f$ (`groundState_transformation`, `groundState_transformation_exp`), ground-state kernel (`schrodingerOp_groundState_eq_zero`), symmetry (`l2Inner_schrodingerOp_symm`), and non-positivity (`l2Inner_schrodingerOp_groundState_nonpos`, `eigenvalue_nonpos_of_schrodingerOp_groundState`). |
| Section 4.1 (Kuramoto perturbation) | `Papers/arxiv_2406_04884/KuramotoPerturb.lean` | Kuramoto Schrödinger operator, $O(\delta^3)$ operator and coefficient asymptotic expansions near $\beta = 2(1 + \delta^2)$ (`kuramotoPerturbOp_asymp`, `kuramotoGroundStateOp_asymp`, `kuramoto_coeff_asymp`, `kuramoto_coeff_sq_asymp`), and Rayleigh–Schrödinger eigenvalue perturbation yielding $E_1 = 0$ (`kuramoto_order_one_eigenvalue`, `kuramoto_E1_eq_zero`), $E_2 = -2/3$ ($m = 1$), and $E_2 = -1/(2(4m^2 - 1)) - 1/2$ ($m \ge 2$) (`kuramoto_order_two_eigenvalue`, `kuramoto_E2`). |
| Section 4.2 (higher harmonic perturbation) | `Papers/arxiv_2406_04884/HarmonicPerturb.lean` | Higher harmonic $W(x) = -\cos(nx)$: quadratic exponential truncation $r = \sqrt{\varepsilon}/(1+\varepsilon)$, exact and $O(\delta^3)$ Schrödinger operator expansions (`harmonicPerturbOp_eq_shifted_groundState`, `harmonicPerturbOp_asymp`), Rayleigh–Schrödinger projections for $E_1$ (`harmonic_order_one_eigenvalue`, `harmonic_E1`) and $E_2$ when $2m \ne n$ (`harmonic_order_two_eigenvalue`, `harmonic_E2`), and counterexamples to the two compiled $m = n$ formula slips (`harmonic_E2_line1016_counterexample`, `harmonic_E2_line1106_counterexample`). |
| Section 4.3 (bichromatic perturbation) | `Papers/arxiv_2406_04884/BichromaticPerturb.lean` | Bichromatic $W(x) = -\cos x - \frac{1}{2}\cos(2x)$: quadratic truncation deriving $r_1 = \sqrt{r_2(r_2 + 2/\beta)}$ (`bichromatic_r1_r2_relation`), $O(\eta^3)$ operator asymptotic expansions in $\eta = \varepsilon^{1/4}$ (`bichromaticPaperOp_asymp`, `bichromaticTrueOp_asymp`, `bichromaticTrueOp_shift_asymp`), Rayleigh–Schrödinger eigenvalue projections for the printed operator (`bichromatic_order_one_eigenvalue`, `bichromatic_order_two_eigenvalue_paper`, `bichromatic_E2_paper_one`, `bichromatic_E2_paper_one_radical`, `bichromatic_E2_paper_ne_one`), ground-state sign counterexample (`bichromatic_line1327_counterexample`), and repaired $E_2^{\mathrm{true}}$ (`bichromatic_order_two_eigenvalue_true`, `bichromatic_E2_true`). |
| Umbrella module | `Papers/arxiv_2406_04884.lean` | Re-exports all 12 submodules. |

## Verification

Build and inspect the formalization with:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2406_04884'
```

# Formalization of *A note on linear differential equations with variable coefficients* (`arXiv:2410.08630v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, theorems, differential equivalences, Floquet representations, and examples in `arXiv:2410.08630v1`. All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms.

## Formalization Notes

**Paper**: Manuel Gadella and Luis Pedro Lara, *"A note on linear differential equations with variable coefficients"*, `arXiv:2410.08630v1` (2024), <https://arxiv.org/abs/2410.08630>.

All items below refer specifically to compiled LaTeX statements in `main.tex` (lines 1–499 of `arXiv:2410.08630v1`). Every item below is accompanied by a compiling Lean 4 counterexample theorem constructed on entire real-analytic coefficient paths $a_{11}, a_{12} : \mathbb{R} \to \mathbb{R}$ satisfying all standing and local assumptions of the paper, together with the corresponding amended theorem.

---

### 1. Section 2: Eigenvalues, Eigenvectors, and Closed-Form Hyperbolic Exponential (Eqs. (12), (13), (15), (17))

Let

$$
K = \begin{pmatrix} -\beta/2 & 1 \\ \alpha & \beta/2 \end{pmatrix}, \qquad S(t) = g(t) K.
$$

Because $\mathrm{tr}(K) = 0$ and $\det(K) = -(4\alpha + \beta^2)/4$, the characteristic polynomial of $S(t)$ is $\lambda^2 - \frac{4\alpha + \beta^2}{4} g(t)^2$.

1. **Discriminant exponent in Equation `(12)` (`main.tex`, lines 137–139)**:
   - *Source statement*: $\nu_\pm = \pm \gamma g(t)$ with $\gamma = +\frac{1}{2}\sqrt{4\alpha^2 + \beta^2}$.
   - *Discrepancy*: The term $\alpha^2$ under the radical should be $\alpha$, i.e., $\gamma = \frac{1}{2}\sqrt{4\alpha + \beta^2}$. Note that Equation `(16)` ($\alpha = -\beta^2/4$ when $\gamma = 0$) and Subsection 2.1 ("If $\gamma$ is imaginary") already use $4\alpha + \beta^2$ implicitly, since $4\alpha^2 + \beta^2 \ge 0$ for all real $\alpha, \beta$.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum1_eq12_counterexample` (`PlanarSpectral.lean`, using constant real-analytic $a_{11} = 0, a_{12} = 1$ at $t = 1$ for $(\alpha, \beta) = (-1, 0)$ and $(2, 0)$); repaired in `Papers.arxiv_2410_08630.planarGamma`, `Papers.arxiv_2410_08630.charpoly_smul_planarTracelessGen`, and `Papers.arxiv_2410_08630.isRoot_charpoly_smul_planarTracelessGen_iff`.

2. **Scalar prefactor in Equation `(13)` (`main.tex`, lines 143–145)**:
   - *Source statement*: For $\gamma \ne 0$ and $\alpha \ne 0$, $v_\pm = \frac{1}{\alpha}\left(-\frac{\beta}{2} \pm \gamma, 1\right)$.
   - *Discrepancy*: Multiplying both coordinates by $1/\alpha$ gives $\left(\frac{-\beta/2 \pm \gamma}{\alpha}, \frac{1}{\alpha}\right)$, whereas only the first coordinate should carry the factor $1/\alpha$, matching the columns $\left(\frac{-\beta/2 \pm \gamma}{\alpha}, 1\right)^\top$ of the modal matrix $Q$ in Equation `(14)`.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum1_eq13_counterexample` (`PlanarSpectral.lean`, at $\alpha = 2, \beta = 0$); repaired in `Papers.arxiv_2410_08630.planarEigvecPos`, `Papers.arxiv_2410_08630.planarEigvecNeg`, `Papers.arxiv_2410_08630.smul_planarTracelessGen_mulVec_planarEigvecPos`, and `Papers.arxiv_2410_08630.smul_planarTracelessGen_mulVec_planarEigvecNeg`.

3. **Normalization and diagonal entry in Equation `(15)` (`main.tex`, lines 155–157)**:
   - *Source statement*: $e^{S(t)} = [2\gamma \cosh(\gamma g(t)) - \beta \sinh(\gamma g(t))] I + 2\sinh(\gamma g(t)) \begin{pmatrix} 0 & 1 \\ \alpha & 0 \end{pmatrix}$.
   - *Discrepancy*: Evaluating at $g(t) = 0$ gives $2\gamma I$ instead of $I$, and the $(2,2)$ entry omits $+\beta\sinh(\gamma g(t))/ \gamma$. Since $K^2 = \gamma^2 I$, the exact identity is
     $$e^{S(t)} = \cosh(\gamma g(t))\, I + \frac{\sinh(\gamma g(t))}{\gamma}\, K = \frac{1}{2\gamma}\left[\bigl(2\gamma\cosh(\gamma g(t)) - \beta\sinh(\gamma g(t))\bigr) I + 2\sinh(\gamma g(t))\begin{pmatrix} 0 & 1 \\ \alpha & \beta \end{pmatrix}\right].$$
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum1_eq15_counterexample` (`PlanarSpectral.lean`, at $\alpha = 1, \beta = 2$ for both $g = 0$ and $g = 1$); repaired in `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_of_pos`, `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_pos`, and `Papers.arxiv_2410_08630.map_ofReal_exp_smul_planarTracelessGen`.

4. **Eigenvalue branch pairing in Equation `(17)` (`main.tex`, lines 163–167)**:
   - *Source statement*: For $\alpha = 0$ and $\gamma \ne 0$, $v_+ = (1, 0)$ and $v_- = (1/\beta, 1)$ are respective eigenvectors for $\nu_\pm = \pm \gamma g(t)$.
   - *Discrepancy*: When $\alpha = 0$, $S(t) = g(t)\begin{pmatrix} -\beta/2 & 1 \\ 0 & \beta/2 \end{pmatrix}$, so $(1, 0)$ has eigenvalue $-(\beta/2)g(t)$ and $(1/\beta, 1)$ has eigenvalue $+(\beta/2)g(t)$. Because $\gamma = |\beta|/2 > 0$, whenever $\beta > 0$ and $g(t) \ne 0$ the vectors $(1, 0)$ and $(1/\beta, 1)$ correspond to $\nu_-$ and $\nu_+$ respectively (the opposite order from $\nu_\pm$).
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum1_eq17_branch_counterexample` (`PlanarSpectral.lean`, at $\alpha = 0, \beta = 2, g = 1$); exact signed eigenvalue equations proved in `Papers.arxiv_2410_08630.smul_planarTracelessGen_zero_mulVec_fst` and `Papers.arxiv_2410_08630.smul_planarTracelessGen_zero_mulVec_snd`.

---

### 2. Subsection 2.1: Elliptic Periodicity and Parabolic Norm Limits (`main.tex`, lines 193–224)

1. **Elliptic periodicity / quasiperiodicity (`main.tex`, Bullet 2, Items 1–2, lines 193–202)**:
   - *Source statement*: When $\gamma$ is imaginary ($4\alpha + \beta^2 < 0$), (1) if $f(t) + \frac{\beta}{2} g(t) = 0$, then $\|\Phi(t)\|$ is periodic; (2) if $f(t) + \frac{\beta}{2} g(t)$ is periodic, then $\|\Phi(t)\|$ is either periodic or quasiperiodic.
   - *Discrepancy*: Under $f + \frac{\beta}{2} g = 0$, $\Phi(t) = \cos(\omega g(t)) I + \frac{\sin(\omega g(t))}{\omega} K$ is periodic as a function of $g(t)$, so $\|\Phi(t)\|$ is periodic in $t$ when $g(t)$ is periodic or nonconstant affine ($a_{12}$ constant nonzero), and two-frequency quasiperiodic in item 2 under those conditions or for general $T$-periodic coefficients $a_{11}, a_{12}$ with $\int_0^T a_{11} + \frac{\beta}{2}\int_0^T a_{12} = 0$ and $\overline{a_{12}} \ne 0$. For general entire real-analytic coefficients, however, $g(t)$ can be bounded and strictly monotone: taking $\alpha = -2, \beta = 0$ ($\omega = \sqrt{2}$), $a_{11}(t) = 0$, and $a_{12}(t) = \frac{\pi}{2\sqrt{2}} e^{-t}$ gives $f(t) + \frac{\beta}{2} g(t) \equiv 0$, $\|\Phi(0)\| = 1$, and $\lim_{t \to +\infty} \|\Phi(t)\| = \sqrt{2}$, which excludes both periodicity for every $P > 0$ and arbitrarily large $\varepsilon$-almost-periods.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum2_imaginary_not_periodic_counterexample` (`AsymptoticsAndPerturbation.lean`); repaired in `Papers.arxiv_2410_08630.exists_norm_planarFundMatrix_le_of_neg`, `Papers.arxiv_2410_08630.periodic_norm_planarFundMatrix_of_periodic`, `Papers.arxiv_2410_08630.periodic_norm_planarFundMatrix_of_const`, `Papers.arxiv_2410_08630.exists_biperiodic_norm_planarFundMatrix_of_periodic`, `Papers.arxiv_2410_08630.exists_biperiodic_norm_planarFundMatrix_of_const`, and `Papers.arxiv_2410_08630.exists_biperiodic_norm_planarFundMatrix_of_periodic_coeff`.

2. **Parabolic limit as $f(t), g(t) \to 0$ (`main.tex`, Bullet 3, Item 2, line 213)**:
   - *Source statement*: For $\gamma = 0$, if $\lim_{t \to \infty} f(t) = 0$ and $\lim_{t \to \infty} g(t) = 0$, then $\lim_{t \to \infty} \|\Phi(t)\| = 0$.
   - *Discrepancy*: As $f(t) \to 0$ and $g(t) \to 0$, $D(t) \to 0$ and hence $\Phi(t) = e^{D(t)} \to I$, so $\|\Phi(t) - I\| \to 0$ and $\|\Phi(t)\| \to \|I\| = 1 \ne 0$.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum2_zero_gamma_limit_counterexample` (`AsymptoticsAndPerturbation.lean`, using non-constant entire real-analytic $a_{11}(t) = a_{12}(t) = (1 - t)e^{-t}$ at $\alpha = -1, \beta = 2$); repaired in `Papers.arxiv_2410_08630.tendsto_exp_planarCommMatrix_nhds_one_of_eq_zero` and `Papers.arxiv_2410_08630.tendsto_planarFundMatrix_nhds_one_of_eq_zero`.

3. **Parabolic limits with unbounded $g(t)$ (`main.tex`, Bullet 3, Items 3–4, lines 217–221)**:
   - *Source statement*: For $\gamma = 0$, (3) if $\lim_{t \to \infty} f(t) = \infty$, then $\lim_{t \to \infty} \|\Phi(t)\| = \infty$; (4) if $\lim_{t \to \infty} f(t) = -\infty$, then $\lim_{t \to \infty} \|\Phi(t)\| = 0$.
   - *Discrepancy*: In Equation `(16)`, the scalar exponential prefactor is $\exp(f(t) + \frac{\beta}{2} g(t))$, unlike Bullet 1 where $g(t)$ was explicitly assumed bounded. When $\beta \ne 0$ and $g(t)$ is unbounded, $\frac{\beta}{2} g(t)$ can outweigh $f(t)$: at $\alpha = -1, \beta = 2$, constant real-analytic $a_{11} = 1, a_{12} = -2$ gives $f(t) = t \to +\infty$ while $\|\Phi(t)\| \sim 4 t e^{-t} \to 0$, and $a_{11} = -1, a_{12} = 2$ gives $f(t) = -t \to -\infty$ while $\|\Phi(t)\| \ge e^t \to +\infty$.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum2_zero_gamma_unbounded_g_counterexamples` (`AsymptoticsAndPerturbation.lean`); repaired with bounded $g(t)$ (and unconditionally in $g$ when $\beta = 0$ for item 3) in `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_atTop_of_eq_zero`, `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_zero_atTop`, and `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_nhds_zero_of_eq_zero`.

---

### 3. Section 4: Matrix-Logarithm Biconditional, Qualitative Regimes, and $\alpha = 0$ Floquet Exponents (`main.tex`, lines 332–363, Eqs. (33), (36))

1. **Forward implication in Equation `(33)` (`main.tex`, line 333)**:
   - *Source statement*: $e^{D(T)} = e^{BT} \Longleftrightarrow B = \frac{1}{T} D(T)$.
   - *Discrepancy*: While $B = \frac{1}{T} D(T)$ implies $e^{D(T)} = e^{BT}$ (`Papers.arxiv_2410_08630.exp_smul_matrixTimeAverage_planarCommMatrix`), the converse fails because the matrix exponential is non-injective: at $\alpha = -1, \beta = 0, T = 1$ with constant $1$-periodic real-analytic $a_{11} = 0, a_{12} = 2\pi$, $D(1) = \begin{pmatrix} 0 & 2\pi \\ -2\pi & 0 \end{pmatrix}$ satisfies $e^{D(1)} = I = e^{1 \cdot 0}$, while $0 \ne \frac{1}{1} D(1) = \overline{A}$.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum3_eq33_nonunique_log_counterexample` (`PeriodicFloquet.lean`); sufficient existence theorem proved in `Papers.arxiv_2410_08630.exp_smul_matrixTimeAverage_planarCommMatrix` and `Papers.arxiv_2410_08630.isFloquetRepresentation_planarCommMatrix`.

2. **Boundedness when $\overline{a_{11}} + \frac{\beta}{2}\overline{a_{12}} = 0$ (`main.tex`, Bullet 2, line 354)**:
   - *Source statement*: "If $\overline{a_{11}} + \frac{\beta}{2}\overline{a_{12}} = 0$ all solutions are bounded."
   - *Discrepancy*: Unlike Bullet 1 (which assumes $\gamma$ purely imaginary), Bullet 2 omits a discriminant hypothesis. When $0 < 4\alpha + \beta^2$ and $\overline{a_{12}} \ne 0$, one Floquet exponent $\pm \gamma \overline{a_{12}}$ is strictly positive, producing exponentially growing trajectories; when $4\alpha + \beta^2 = 0$ and $\overline{a_{12}} \ne 0$, the Jordan block $I + g(t) K$ produces linearly growing trajectories. All solutions are uniformly bounded whenever $4\alpha + \beta^2 < 0$ or $\overline{a_{12}} = 0$.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum3_bounded_counterexamples` (`PeriodicFloquet.lean`, with $1$-periodic real-analytic $a_{11} = 0, a_{12} = 1$ at $(\alpha, \beta) = (1, 0)$ and $(0, 0)$); repaired in `Papers.arxiv_2410_08630.exists_norm_planarFundMatrix_mulVec_le_of_average_eq_zero`.

3. **Non-oscillation when $\gamma$ is real and $\overline{a_{12}} = 0$ (`main.tex`, Bullet 3, line 356)**:
   - *Source statement*: "If $\gamma$ were real, there is no oscillatory solutions."
   - *Discrepancy*: For $0 \le 4\alpha + \beta^2$ and $\overline{a_{12}} \ne 0$, $|g(t)| \to \infty$ as $t \to +\infty$, so every coordinate of a solution is either identically zero or eventually nonzero. However, when $\overline{a_{12}} = 0$, $g(t)$ is $T$-periodic and bounded, allowing sign-changing periodic oscillations even when $\gamma > 0$: taking $\alpha = 1, \beta = 0$ ($\gamma = 1$), $a_{11} = 0$, $a_{12}(t) = \cos t$ ($T = 2\pi$), and $\mathbf{x}_0 = (0, 1)^\top$ gives $x_1(t) = \sinh(\sin t)$, which hits $0$, $> 0$, and $< 0$ for arbitrarily large $t$.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum3_real_gamma_oscillatory_counterexample` (`PeriodicFloquet.lean`); repaired under the non-zero mean hypothesis $\overline{a_{12}} \ne 0$ in `Papers.arxiv_2410_08630.forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_nonneg` and `Papers.arxiv_2410_08630.forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_pos`.

4. **Factor of $1/2$ in Equation `(36)` when $\alpha = 0$ (`main.tex`, Bullet 4, lines 358–363)**:
   - *Source statement*: If $\alpha = 0$, the Floquet exponents are $\lambda_+ = \overline{a_{11}} + \frac{\beta}{2}\overline{a_{12}}$ and $\lambda_- = \overline{a_{11}}$.
   - *Discrepancy*: When $\alpha = 0$, the average matrix $\overline{A} = \begin{pmatrix} \overline{a_{11}} & \overline{a_{12}} \\ 0 & \overline{a_{11}} + \beta \overline{a_{12}} \end{pmatrix}$ is upper-triangular with diagonal entries $\overline{a_{11}}$ and $\overline{a_{11}} + \beta \overline{a_{12}}$ (equivalently, $\gamma = |\beta|/2$ in `(34)` gives $\frac{\beta}{2} \pm \frac{|\beta|}{2} \in \{\beta, 0\}$), so the coefficient in $\lambda_+$ is $\beta$ rather than $\beta/2$.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum3_eq36_alpha_zero_counterexample` (`PeriodicFloquet.lean`, at $\alpha = 0, \beta = 2, T = 1, a_{11} = 0, a_{12} = 1$); repaired in `Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_zero_iff`.

---

### 4. Section 5: Grau–Peralta-Salas Floquet Formula, Eliminated Scalar ODE, and Gaussian `erfi` Solution (Eqs. (39), (41), (44))

1. **Upper limit of integration in Equation `(39)` (`main.tex`, lines 383–385)**:
   - *Source statement*: $\lambda_\pm = \sigma_0 \pm \frac{1}{T}\sqrt{1 - \sigma_1 \sigma_2} \int_0^t a(s)\,ds$.
   - *Discrepancy*: Floquet exponents are constant eigenvalues of the period-average matrix $\overline{A}$; the upper integration limit is the period $T$ rather than the time variable $t$, i.e., $\lambda_\pm = \sigma_0 \pm \frac{1}{T}\sqrt{1 - \sigma_1 \sigma_2}\int_0^T a(s)\,ds$ (as used immediately in line 389 to obtain $\lambda_\pm = -1 \pm \frac{1}{2}i$).
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum4_eq39_counterexample` (`Examples.lean`, at $(\sigma_0, \sigma_1, \sigma_2) = (0, 0, 1)$ with $\sigma_2 \ne 0$, $T = 1$, and $a \equiv 1$ evaluated at $t = 0$); repaired in `Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_complex_iff` and `Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_real_iff`.

2. **Missing square on $a_{12}$ in Equation `(41)` (`main.tex`, lines 402–404)**:
   - *Source statement*: $\ddot{x}(t) - (2a_{11} + s(t))\dot{x}(t) + (a_{11}^2 - \alpha a_{12} - \dot{a}_{11} + a_{11} s(t))x(t) = 0$.
   - *Discrepancy*: Differentiating $\dot{x} = a_{11} x + a_{12} y$ and substituting $\dot{y} = \alpha a_{12} x + (a_{11} + \beta a_{12}) y$ multiplies $\alpha a_{12} x$ by $a_{12}$, yielding $-\alpha a_{12}(t)^2$ rather than $-\alpha a_{12}(t)$. Note that Equation `(45)` subsequently prints the squared term $-\alpha a_{12}^2(t) x(t)$.
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum4_eq41_counterexample` (`Examples.lean`, at $\alpha = 1, \beta = 0, a_{11} = 0, a_{12} = 2$); repaired in `Papers.arxiv_2410_08630.forall_planarCommMatrix_mulVec_iff_secondOrder` and `Papers.arxiv_2410_08630.exists_hasDerivAt_planarCommMatrix_of_secondOrder`.

3. **Exponential placement and Gaussian prefactor in Equation `(44)` (`main.tex`, lines 419–422)**:
   - *Source statement*: For $a_{11}(t) = -\frac{1}{2}s(t)$ and $a_{12}(t) = e^{t^2}$ (`(43)`), $x(t) = \frac{1}{2\gamma}\exp\left\{2\gamma \cosh\left(\frac{\gamma}{2}\sqrt{\pi}\,\mathrm{erfi}(t)\right) - \beta\sinh\left(\frac{\gamma}{2}\sqrt{\pi}\,\mathrm{erfi}(t)\right)\right\}$.
   - *Discrepancy*: Since $s(t) = \beta e^{t^2} + 2t$, the scalar prefactor in `(11)` is $\exp\left(\int_0^t a_{11}(u)\,du + \frac{\beta}{2}\int_0^t a_{12}(u)\,du\right) = \exp\left(-\int_0^t u\,du\right) = e^{-t^2/2}$, and this prefactor multiplies (rather than exponentiating) the $(1,1)$ entry $\frac{1}{2\gamma}[2\gamma \cosh(\gamma g(t)) - \beta\sinh(\gamma g(t))]$ of $e^{S(t)}$:
     $$x(t) = \frac{1}{2\gamma} e^{-t^2/2}\left[2\gamma \cosh\left(\frac{\gamma}{2}\sqrt{\pi}\,\mathrm{erfi}(t)\right) - \beta\sinh\left(\frac{\gamma}{2}\sqrt{\pi}\,\mathrm{erfi}(t)\right)\right].$$
   - *Counterexample & repair*: `Papers.arxiv_2410_08630.erratum4_eq44_counterexample` (`Examples.lean`, at $\alpha = 1, \beta = 0, t = 0$, where $a_{12}(0)^2 = a_{12}(0) = 1$ so both literal and repaired `(41)` agree and give residual $e^2 \ne 0$); repaired in `Papers.arxiv_2410_08630.gaussianErfi`, `Papers.arxiv_2410_08630.gaussianErfi_eq_neg_I_mul_erf`, `Papers.arxiv_2410_08630.gaussianErfi_eq_integral`, `Papers.arxiv_2410_08630.gaussianSecondOrderSol`, `Papers.arxiv_2410_08630.gaussianSecondOrderSol_eq_planarFundMatrix_mulVec`, and `Papers.arxiv_2410_08630.exists_hasDerivAt_gaussianSecondOrderSol`.

---

### Minor Typographical & Formalization Notes

The following routine typographical slips and implicit conventions in `arXiv:2410.08630v1` are handled quietly in the Lean signatures without separate formalization notes counterexamples:

- Display `(2)` omits `=` between the column vector $(y', z')^\top$ and the companion matrix product (`Papers.arxiv_2410_08630.scalarSecondOrderCompanion_mulVec_iff`).
- Line 235 refers to `(5)` for $A(t)$ (instead of `(7)`) and describes $B(\mathbf{x}(t), t)$ in `(18)` as a $2 \times 2$ matrix rather than an $\mathbb{R}^2$-valued vector field (`Papers.arxiv_2410_08630.hasDerivAt_planarFundMatrix_mulVec_add_iff`).
- Equation `(24)` prints $\mathbf{y}(t) := P(t)\mathbf{x}(t) \Longleftrightarrow \mathbf{x}(t) = P(t)\mathbf{y}(t)$ for $\mathbf{y}(t) := P(t)^{-1}\mathbf{x}(t)$ (`Papers.arxiv_2410_08630.eq_inv_floquetPeriodicFactor_mulVec_iff`); Equation `(26)` prints $\mathbf{y}(y)$ for $\mathbf{y}(t)$; line 274 writes that the imaginary part of $\lambda$ is defined modulo $2\pi$ (rather than $2\pi/T$, as stated explicitly modulo $2\pi i/T$ in `(29)`); Equation `(29)` omits the summand $\lambda_k$ in $\sum_{k=1}^n \lambda_k$ (`Papers.arxiv_2410_08630.exists_int_sum_roots_charpoly_floquetGen_eq`); and line 325 writes $D(t_0) = I$ where $D(t_0) = 0$ and $\Phi(t_0) = e^{D(t_0)} = I$ (`Papers.arxiv_2410_08630.matrixPrimitive_self`, `Papers.arxiv_2410_08630.planarFundMatrix_self`).
- In Section 5, Equation `(38)` divides by $\sigma_2$ ($\sigma_2 \ne 0$, made explicit in `Papers.arxiv_2410_08630.grauMatrix_eq_planarCommMatrix`, while `Papers.arxiv_2410_08630.commute_grauMatrix_matrixPrimitive` and `Papers.arxiv_2410_08630.grau_asymptotically_stable_of_neg_of_one_lt` hold for all $\sigma_2 \in \mathbb{R}$ via `Papers.arxiv_2410_08630.grauDirMatrix`); lines 389–395 (`(40)`) correspond to the concrete periodic choice $(\sigma_0, \sigma_1, \sigma_2) = (-1, -2, -1)$ and $a(t) = -\cos^2 t$ ($T = \pi$, formalized in `Papers.arxiv_2410_08630.hasDerivAt_grauParticularSol`, `Papers.arxiv_2410_08630.grauParticularSol_eq_exp_matrixPrimitive_mulVec`, and `Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_particular_iff`); and display `(45)` prints the first `+` as `=` (`Papers.arxiv_2410_08630.forall_planarCommMatrix_parametricOscillator_iff`).

## Source & Attribution

- **Title**: *A note on linear differential equations with variable coefficients*
- **Authors**: Manuel Gadella and Luis Pedro Lara
- **Source**: `arXiv:2410.08630v1` (submitted 11 October 2024), <https://arxiv.org/abs/2410.08630>
- **Copyright / Public-Domain Status**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (`SOURCE_LICENSE.txt`).
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication — <https://creativecommons.org/publicdomain/zero/1.0/> (legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Disclaimer of Warranties**: Provided without warranties of any kind pursuant to Section 4(b) of the CC0 1.0 Universal legal code (<https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2410_08630.lean` and `Papers/arxiv_2410_08630/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the preprint `arXiv:2410.08630v1`, including explicit formalization hypotheses and statement repairs documented in `## Formalization Notes`. No endorsement by or affiliation with Manuel Gadella or Luis Pedro Lara is implied.

## Mathematical Overview & Scope

Gadella and Lara study homogeneous first-order linear differential systems $\dot{\mathbf{x}}(t) = A(t)\mathbf{x}(t)$ whose variable coefficient matrix $A(t)$ commutes with its entrywise primitive $D(t) = \int_{t_0}^t A(s)\,ds$, focusing on the two-parameter planar family

$$
A(t) = \begin{pmatrix} a_{11}(t) & a_{12}(t) \\ \alpha\, a_{12}(t) & a_{11}(t) + \beta\, a_{12}(t) \end{pmatrix}.
$$

Every compiled section of `arXiv:2410.08630v1` (Eqs. (1)–(47)) is formalized inside `namespace Papers.arxiv_2410_08630` on genuine real and complex matrix, calculus, interval-integral, and Dyson-series propagator carriers:

1. **Companion systems, commuting primitives, and spectral closed-form exponentials (Sections 1 & 2, Eqs. (1)–(17))**:
   - Equivalence between $a(t)y''(t) + b(t)y'(t) + c(t)y(t) = 0$ and its $2 \times 2$ companion system (`Papers.arxiv_2410_08630.scalarSecondOrderCompanion`, `Papers.arxiv_2410_08630.hasDerivAt_scalarSecondOrderCompanion_iff`).
   - Fréchet differentiation of `NormedSpace.exp` along a curve commuting with its derivative (`Papers.arxiv_2410_08630.expFDeriv_apply_of_commute`, `Papers.arxiv_2410_08630.hasDerivAt_exp_of_commute`), proving that $\Phi(t) = \exp\bigl(\int_{t_0}^t A(s)\,ds\bigr)$ solves $\dot{\Phi}(t) = A(t)\Phi(t)$ with $\Phi(t_0) = I$, agrees with `TauCeti.linearPropagator` and `TauCeti.dysonSeriesLeft`, and uniquely solves the global Cauchy problem $\mathbf{x}(t) = \Phi(t)\mathbf{x}_0$ (`Papers.arxiv_2410_08630.eq_exp_matrixPrimitive_mulVec`, plus local connected-domain variants).
   - Decomposition $D(t) = \bigl(f(t) + \frac{\beta}{2}g(t)\bigr)I + g(t) K$ (`Papers.arxiv_2410_08630.planarTracelessGen`) and closed-form exponentials across the hyperbolic ($4\alpha + \beta^2 > 0$, `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_pos`), parabolic ($4\alpha + \beta^2 = 0$, `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_eq_zero`, plus the $\gamma \to 0$ limit `Papers.arxiv_2410_08630.tendsto_exp_planarCommMatrix_parabolic`), elliptic ($4\alpha + \beta^2 < 0$, `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_neg`), triangular ($\alpha = 0$), and unified complex hyperbolic (`Papers.arxiv_2410_08630.map_ofReal_exp_smul_planarTracelessGen`) regimes.

2. **Qualitative norm asymptotics, periodicity, and variation of parameters (Subsection 2.1, Eqs. (18)–(20))**:
   - Exact operator-norm factorization and trace bounds (`Papers.arxiv_2410_08630.norm_exp_planarCommMatrix_eq`, `Papers.arxiv_2410_08630.exp_mul_cosh_le_norm_exp_planarCommMatrix_of_pos`, `Papers.arxiv_2410_08630.norm_exp_planarCommMatrix_le_of_neg`).
   - Hyperbolic divergence and decay laws, elliptic uniform boundedness, periodicity, and two-frequency quasiperiodicity (`Papers.arxiv_2410_08630.exists_biperiodic_norm_planarFundMatrix_of_periodic`, `Papers.arxiv_2410_08630.exists_biperiodic_norm_planarFundMatrix_of_const`, `Papers.arxiv_2410_08630.exists_biperiodic_norm_planarFundMatrix_of_periodic_coeff`), parabolic boundedness and limit theorems, and the variation-of-parameters Cauchy-problem equivalence $\mathbf{x}(t) = \Phi(t)\mathbf{y}(t)$ for $\dot{\mathbf{x}}(t) = A(t)\mathbf{x}(t) + B(\mathbf{x}(t), t)$ (`Papers.arxiv_2410_08630.planarFundMatrix_cauchy_mulVec_add_iff`).

3. **General $n \times n$ Floquet theory and commuting time-average Floquet exponents (Sections 3 & 4, Eqs. (21)–(36))**:
   - Necessary and sufficient periodicity criterion $\Phi(T) = e^{TB}$ for $P(t) = \Phi(t)e^{-tB}$ (`Papers.arxiv_2410_08630.periodic_floquetPeriodicFactor_iff`), spectral mapping $\rho = e^{\lambda T}$ with algebraic multiplicities via Schur triangularization (`Papers.arxiv_2410_08630.roots_charpoly_exp_smul`, `Papers.arxiv_2410_08630.isRoot_charpoly_exp_smul_iff`), kinematic Floquet reduction $\mathbf{x}(t) = P(t)\mathbf{y}(t)$ to $\dot{\mathbf{y}} = B\mathbf{y}$ (`Papers.arxiv_2410_08630.hasDerivAt_floquetPeriodicFactor_mulVec_iff`), and the Liouville–Jacobi multiplier product and Floquet exponent sum congruence modulo $2\pi i/T$ (`Papers.arxiv_2410_08630.prod_roots_charpoly_monodromy_eq_exp_integral_trace`, `Papers.arxiv_2410_08630.exists_int_sum_roots_charpoly_floquetGen_eq`).
   - Single-period real Floquet representation for $T$-periodic $2 \times 2$ commuting systems with generator $B = \overline{A} = \frac{1}{T}\int_0^T A(s)\,ds$ (`Papers.arxiv_2410_08630.isFloquetRepresentation_planarCommMatrix`), explicit Floquet exponent formulas $\lambda_\pm = \overline{a_{11}} + \frac{\beta}{2}\overline{a_{12}} \pm \gamma\overline{a_{12}}$ (`Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_complex_iff`, `Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_real_iff`), qualitative divergence, damped sign-changing oscillation (`Papers.arxiv_2410_08630.exists_oscillating_zero_planarFundMatrix_mulVec_of_neg`), boundedness, real-$\gamma$ non-oscillation (`Papers.arxiv_2410_08630.forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_nonneg`), and $\alpha = 0$ triangular exponents.

4. **Benchmark examples, scalar second-order reductions, and oscillators (Section 5, Eqs. (37)–(47))**:
   - Grau–Peralta-Salas periodic system (`Papers.arxiv_2410_08630.grauMatrix`, `Papers.arxiv_2410_08630.grauDirMatrix`), its Floquet exponents (`Papers.arxiv_2410_08630.isRoot_charpoly_grauAverageMatrix_complex_iff`), uniform exponential decay and Lyapunov asymptotic stability for $\sigma_0 < 0$ and $\sigma_1\sigma_2 > 1$ (`Papers.arxiv_2410_08630.grau_asymptotically_stable_of_neg_of_one_lt`, strictly weakening $\sigma_0 < 0, \sigma_1 < 0, \sigma_2 < 0, \sigma_1\sigma_2 > 1$ in `Papers.arxiv_2410_08630.grau_stability_strictly_weakens`), and the closed-form trajectory `Papers.arxiv_2410_08630.grauParticularSol` bridged to the matrix-primitive and Dyson-series propagators (`Papers.arxiv_2410_08630.grauParticularSol_eq_exp_matrixPrimitive_mulVec`).
   - Equivalence between the planar commuting system and the eliminated scalar second-order ODE (`Papers.arxiv_2410_08630.forall_planarCommMatrix_mulVec_iff_secondOrder`), `Papers.arxiv_2410_08630.gaussianErfi` defined via upstream `Complex.erf` (`Papers.arxiv_2410_08630.gaussianErfi_eq_neg_I_mul_erf`, `Papers.arxiv_2410_08630.gaussianErfi_eq_integral`), exact verification of the closed-form imaginary error-function solution `Papers.arxiv_2410_08630.gaussianSecondOrderSol` (`Papers.arxiv_2410_08630.exists_hasDerivAt_gaussianSecondOrderSol`), and the parametric and damped harmonic oscillator specializations (`Papers.arxiv_2410_08630.forall_planarCommMatrix_parametricOscillator_iff`, `Papers.arxiv_2410_08630.forall_planarCommMatrix_dampedOscillator_iff`, `Papers.arxiv_2410_08630.tendsto_zero_of_dampedOscillator`).

Formula and statement discrepancies identified in `arXiv:2410.08630v1` are documented alongside their Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:2410.08630v1`) | Equations | Lean module |
|:--- |:--- |:--- |
| Umbrella export | (1)–(47) | `Papers/arxiv_2410_08630.lean` |
| Sections 1 & 2: Companion system, commuting primitive & planar family | (1)–(11) | `Papers/arxiv_2410_08630/CommutingSystem.lean` |
| Section 2: Spectral diagonalization & closed-form $\Phi(t)$ | (12)–(17) | `Papers/arxiv_2410_08630/PlanarSpectral.lean` |
| Subsection 2.1: Norm asymptotics, periodicity & variation of parameters | (18)–(20) | `Papers/arxiv_2410_08630/AsymptoticsAndPerturbation.lean` |
| Sections 3 & 4: Periodic Floquet reduction & time-average Floquet exponents | (21)–(36) | `Papers/arxiv_2410_08630/PeriodicFloquet.lean` |
| Section 5: Grau–Peralta-Salas system, `erfi` solution & oscillators | (37)–(47) | `Papers/arxiv_2410_08630/Examples.lean` |

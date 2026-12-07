# Formalization of *Random Batch Ewald Method for Dielectrically Confined Coulomb Systems* (`arXiv:2405.06333v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, exact summation
identities, contour-integral quadrature bounds, importance-sampling variance formulas, dielectric
image-reflection decompositions, and underdamped Langevin convergence theorems presented in
Zecheng Gan, Xuanzhao Gao, Jiuyang Liang, and Zhenli Xu, *"Random Batch Ewald Method for
Dielectrically Confined Coulomb Systems"* (`arXiv:2405.06333v1`).

All declarations reside in `namespace Papers.arxiv_2405_06333` (re-exported by
`Papers/arxiv_2405_06333.lean`) and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Empirical LAMMPS molecular dynamics wall-clock timings, cluster
benchmarks, and plotted simulation trajectories in Sections 4--5 (`new.tex:779--964`) are
computational experiments rather than deductive mathematical statements; the analytic benchmark
potentials and metrics defined in Section 4 (shifted-truncated Lennard-Jones potential Eq. (4.1),
Wasserstein-2 distance Eq. (4.2), and parallel strong scaling efficiency Eq. (4.3)) are formalized
in `NumericalObservables.lean`. Minor typographical slips and slab-boundary domain refinements,
each paired with a formal counterexample and amended statement under standard Lean axioms, are
documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

### Source Paper Notes and Formalization Adjustments (`arXiv:2405.06333v1`)

This document records minor typographical slips, implicit regularity/domain conditions, and
boundary-inequality refinements identified while formalizing:

- Zecheng Gan, Xuanzhao Gao, Jiuyang Liang, and Zhenli Xu,
  *"Random Batch Ewald Method for Dielectrically Confined Coulomb Systems"*,
  `arXiv:2405.06333v1` (SIAM Journal on Scientific Computing),
  https://arxiv.org/abs/2405.06333.

All counterexample and amended theorems listed below are proved in
`namespace Papers.arxiv_2405_06333` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Every adjustment below is local and leaves all main algorithmic formulas and
asymptotic convergence conclusions of the paper intact once stated with the repaired expressions.

---

### 1. Theorem 2.1 (Eqs. (2.14)--(2.16), `new.tex:319--335`): Strict Inequality $L_z > H$ at the Closed-Slab Boundary

- **Source statement** (`new.tex:320, 329, 333`, `arXiv:2405.06333v1`): Theorem 2.1 writes
  *"Assume $L_z \ge H$"* for charges confined to the closed slab $[0, H]$ (`new.tex:518`), with
  electrostatic layer correction (Eq. (2.15))
  $$U_{\mathrm{ELC}} := \frac{2\pi}{L_x L_y} \sum_{i, j} q_i q_j \sum_{\bm{h}}' \frac{e^{\mathsf{i} \bm{h} \cdot \bm{r}_{ij}}}{h} \frac{\cosh(h z_{ij})}{1 - e^{h L_z}}$$
  and decay rate (Eq. (2.16)) $\lvert U_{\mathrm{ELC}}\rvert \sim \mathcal{O}(e^{-2\pi(L_z - H)/\max\{L_x, L_y\}})$.
- **Mathematical note**: At the endpoint $L_z = H$, if two distinct confined charges lie on
  opposite slab walls ($z_0 = 0, z_1 = H$, so $\lvert z_{01}\rvert = H = L_z$), the factor
  $\cosh(h H) / (1 - e^{h H})$ approaches $-1/2$ rather than decaying exponentially as $h \to \infty$,
  so the $\bm{h}$-series for $U_{\mathrm{ELC}}$ fails to converge absolutely (and at $L_z = H$ both
  $e^{-2\pi(L_z - H)/\max\{L_x, L_y\}}$ and $e^{-\alpha^2(L_z - H)^2}$ equal $1$).
- **Formal counterexample**: `Papers.arxiv_2405_06333.not_summable_elc_at_boundary_Lz_eq_H`
  (`EwaldSplit.lean`) exhibits a charge-neutral $N = 2$ configuration in $[0, H]$ with $L_z = H = 1$,
  $L_x = L_y = 1$, $q = (1, -1)$, $\bm{r}_0 = (0, 0, 0)$, $\bm{r}_1 = (0, 0, 1)$ (pairwise distinct
  modulo 2D shifts) for which the $(i = 0, j = 1)$ $\bm{h}$-series of $U_{\mathrm{ELC}}$ is not
  summable.
- **Formal repair**: Assuming strict vacuum-layer thickness $L_z > H$ on the closed slab $[0, H]$
  (or $L_z \ge H$ on the open slab $(0, H)$), absolute summability, the exact Ewald3D + IBC + ELC +
  remainder decomposition, and both spectral decay bounds hold:
  `Papers.arxiv_2405_06333.ewald2DFourier_eq_ewald3D_add_corrections` (`EwaldSplit.lean`),
  `Papers.arxiv_2405_06333.thm_err_ewald2d_reformulation`, and
  `Papers.arxiv_2405_06333.thm_err_ewald2d_open_slab` (`EwaldReformulation.lean`).

---

### 2. Eq. (2.20) (`new.tex:379--392`) and Theorem 2.3 (Eq. (2.22), `new.tex:396--401`): Importance-Sampling Weight Factor and Bound Summation Index

- **Source statement** (`new.tex:381, 391, 399`, `arXiv:2405.06333v1`): Eq. (2.20) writes the
  random batch Fourier force estimator as
  $$\widetilde{\bm{F}}_i^{\mathrm{Fourier}} = -\sum_{\ell=1}^P \frac{S}{P} \frac{4\pi q_i \bm{k}_\ell}{V k_\ell^2} e^{-k_\ell^2 / (4\alpha^2)} \mathrm{Im}\!\left(e^{-\mathsf{i}\bm{k}_\ell \cdot \bm{r}_i} \rho(\bm{k}_\ell)\right)$$
  with wavevectors sampled from $\mathscr{P}(\bm{k}) = e^{-k^2/(4\alpha^2)} / S$, and Eq. (2.22)
  prints the unbound batch index $\bm{k}_\ell$ inside $\sum_{\bm{k} \neq \bm{0}}$.
- **Mathematical note**: Under importance sampling from $\mathscr{P}(\bm{k}) = e^{-k^2/(4\alpha^2)} / S$,
  dividing by $\mathscr{P}(\bm{k}_\ell)$ cancels $e^{-k_\ell^2/(4\alpha^2)}$ and introduces $S$
  (compare the dielectric estimator Eq. (3.26) at `new.tex:719`, which omits
  the exponential factor, as well as the $e^{-k^2/(4\alpha^2)}$ rather than $e^{-k^2/(2\alpha^2)}$
  weight in the variance sum Eq. (2.22)). Retaining $e^{-k_\ell^2/(4\alpha^2)}$ alongside $S$ squares
  the Gaussian weight in expectation, making $\mathbb{E}[\widetilde{\bm{F}}_i^{\mathrm{Fourier}}] \neq
  \bm{F}_i^{\mathrm{Fourier}}$ in general. In addition, in Eq. (2.22) (`new.tex:399`), $\bm{k}_\ell$
  inside $\sum_{\bm{k} \neq \bm{0}}$ is a typographical slip for the summation variable $\bm{k}$ (and
  similarly $e^{-k^2/(4\alpha)}$ in Algorithms 1 and 2 at `new.tex:482, 755` is $e^{-k^2/(4\alpha^2)}$).
- **Formal counterexample**: `Papers.arxiv_2405_06333.rbeForceEstimatorLiteral_biased`
  (`FourierForce.lean`) proves on a concrete charge-neutral $N = 2$ configuration in $(0, H)$ under
  $\mathscr{P}(\bm{k})$ (`Papers.arxiv_2405_06333.rbeWavevectorPMF`) that the literal Eq. (2.20)
  estimator has expectation strictly unequal to `ewald3DFourierForce`.
- **Formal repair**: Removing the duplicate $e^{-k_\ell^2/(4\alpha^2)}$ factor in
  `Papers.arxiv_2405_06333.rbeForceEstimator` (`FourierForce.lean`) and writing $\bm{k}$ as the
  bound summation variable in Eq. (2.22) yields exact unbiasedness and the exact $\mathcal{O}(1/P)$
  variance formula (with the $\bm{k}_\ell / k_\ell^2$ norm-squared factor $1/k^2$) in
  `Papers.arxiv_2405_06333.thm_rbe_unbiased_and_variance` (`RandomBatchEwald.lean`), instantiated
  jointly by `Papers.arxiv_2405_06333.rbe_iid_batch_nonvacuous`.

---

### 3. Proof of Theorem 2.3 (Eq. (2.24), `new.tex:406--416`): Small-$k_z$ Cancellation Needed for $L_z$-Uniformity

- **Source statement** (`new.tex:408--415`, `arXiv:2405.06333v1`): The proof bounds
  $\lvert \mathrm{Im}(e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i} \rho(\bm{k}))\rvert^2 \le C$ by a constant
  for all $\bm{k} \neq \bm{0}$ and replaces $\frac{1}{V} \sum_{\bm{k} \neq \bm{0}} \frac{e^{-k^2/(4\alpha^2)}}{k^2}$
  with a 1D integral $\propto \int_0^\infty e^{-k^2/(4\alpha^2)}\,dk$ independent of $L_z$.
- **Mathematical note**: Along the purely vertical modes $\bm{k} = (0, 0, 2\pi n_z / L_z)$ ($n_z \neq 0$),
  the summand $e^{-(2\pi n_z / L_z)^2 / (4\alpha^2)} / (2\pi n_z / L_z)^2$ grows as $L_z^2 / (4\pi^2 n_z^2)$,
  so $\frac{1}{V} \sum_{\bm{k} \neq \bm{0}} \frac{e^{-k^2/(4\alpha^2)}}{k^2}$ grows linearly with $L_z$
  as $L_z \to \infty$ rather than remaining bounded uniformly in $L_z$. Uniformity in $L_z$ holds
  because on $\bm{k} = (0, 0, k_z)$ with charges confined to $[0, H]$ (or under Debye--Hückel
  charge-correlation screening at small $k$), $\lvert \mathrm{Im}(e^{-\mathsf{i} k_z z_i} \rho(0, 0, k_z))\rvert
  \le \sum_j \lvert q_j\rvert \cdot \lvert\sin(k_z(z_j - z_i))\rvert = \mathcal{O}(\lvert k_z\rvert H)$,
  cancelling the $1/k_z^2$ singularity at small $k_z$.
- **Formal counterexample**: `Papers.arxiv_2405_06333.unscreened_eq32_sum_tendsto_atTop`
  (`FourierForce.lean`) proves that for every $L_x, L_y, \alpha > 0$,
  $\frac{1}{L_x L_y L_z} \sum_{\bm{k} \neq \bm{0}} \frac{e^{-k^2/(4\alpha^2)}}{k^2} \to +\infty$ as
  $L_z \to +\infty$.
- **Formal repair**: `Papers.arxiv_2405_06333.thm_rbe_variance_le_slab_uniform`
  (`RandomBatchEwald.lean`) proves an explicit $L_z$-independent $\mathcal{O}(1/P)$ variance bound
  for any configuration confined to $[0, H]$ via small-$k_z$ sine cancellation, and
  `Papers.arxiv_2405_06333.thm_rbe_variance_le_debye_huckel` proves an explicit $(N, L_z)$-independent
  $\mathcal{O}(1/P)$ variance bound under the small-$k$ Debye--Hückel structure-factor condition
  $\lvert \mathrm{Im}(e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}\rho(\bm{k}))\rvert^2 \le C \min(1, \ell_{\mathrm{DH}}^2 k^2)$.

---

### 4. Eq. (2.25) (`new.tex:418--422`): Lattice-to-Integral Upper Bound for $S$

- **Source statement** (`new.tex:420`, `arXiv:2405.06333v1`): Eq. (2.25) states
  $$S = \sum_{\bm{k} \neq \bm{0}} e^{-k^2 / (4\alpha^2)} \le \frac{V}{(2\pi)^3} \int_0^\infty 4\pi k^2 e^{-k^2 / (4\alpha^2)}\,dk = \frac{\alpha^3 V}{\pi^{3/2}}.$$
- **Mathematical note**: For a 1D Gaussian lattice sum, monotonicity on $[0, \infty)$ gives
  $\sum_{n \in \mathbb{Z}} e^{-\beta n^2} \le 1 + \int_{-\infty}^\infty e^{-\beta x^2}\,dx = 1 + \sqrt{\pi/\beta}$,
  so $1 + S = \prod_{d \in \{x, y, z\}} \sum_{n \in \mathbb{Z}} e^{-\pi^2 n^2 / (\alpha^2 L_d^2)} \le
  \prod_{d \in \{x, y, z\}} (1 + \alpha L_d / \sqrt{\pi})$. Dropping the $+1$ terms gives the
  leading continuum integral $\alpha^3 V / \pi^{3/2}$ only asymptotically for $\alpha L_d \gg 1$;
  when $\alpha L_x, \alpha L_y$ are small and $\alpha L_z$ is large, the $n_x = n_y = 0, n_z \neq 0$
  sub-sum alone is $\approx 2 \alpha L_z / \sqrt{\pi} - 1$, which exceeds $\alpha^3 L_x L_y L_z / \pi^{3/2}$
  whenever $\alpha^2 L_x L_y < \pi / 2$.
- **Formal counterexample**: `Papers.arxiv_2405_06333.rbeNormConst_gt_literal_eq_Sa`
  (`FourierForce.lean`) proves for $L_x = L_y = 1/2, L_z = 2\pi, \alpha = 1$ that
  $S > \alpha^3 (L_x L_y L_z) / \pi^{3/2}$.
- **Formal repair**: `Papers.arxiv_2405_06333.rbeNormConst_le_prod` (`FourierForce.lean`) proves
  the exact non-asymptotic bound $S \le (1 + \alpha L_x / \sqrt{\pi})(1 + \alpha L_y / \sqrt{\pi})(1 + \alpha L_z / \sqrt{\pi}) - 1$
  for all $L_x, L_y, L_z, \alpha > 0$, and `Papers.arxiv_2405_06333.rbeNormConst_le_eight_mul_vol`
  proves $S \le 8 \alpha^3 V / \pi^{3/2}$ in the macroscopic regime $\alpha L_x, \alpha L_y, \alpha L_z \ge \sqrt{\pi}$.

---

### 5. Lemma 3.1 (Eq. (3.4), `new.tex:550--556`): Periodicity Wording and $z$-Decay Regularity in Quasi-2D Poisson Summation

- **Source statement** (`new.tex:551--555`, `arXiv:2405.06333v1`): Lemma 3.1 writes *"Let
  $f(\bm{\rho}, z)$ be a function which is doubly-periodic in $\bm{\rho} = (x, y)$. Suppose that $f$
  has its Fourier transform $\widetilde{f}$ ... then $\sum_{\bm{n}} f(\bm{r} + \bm{\ell}) = \frac{1}{2\pi L_x L_y} \sum_{\bm{k}_{\bm{\rho}}} \int_{\mathbb{R}} \widetilde{f}(\bm{k}_{\bm{\rho}}, k_z) e^{\mathsf{i}\bm{k}_{\bm{\rho}}\cdot\bm{\rho}} e^{\mathsf{i} k_z z}\,dk_z$."*
- **Mathematical note**: Here it is the periodized sum $F(\bm{r}) = \sum_{\bm{n} \in \mathbb{Z}^2} f(\bm{r} + \bm{\ell})$
  that is doubly periodic in $(x, y)$, whereas the summand $f$ itself must decay in $\bm{\rho}$ (and
  possess integrable 3D Fourier modes) for both $\sum_{\bm{n}} f(\bm{r} + \bm{\ell})$ and $\widetilde{f}$
  to be classical functions; if $f$ itself is nonzero and doubly periodic in $(x, y)$, then
  $f(\bm{r} + \bm{\ell}) = f(\bm{r}) \neq 0$ for all $\bm{n} \in \mathbb{Z}^2$, so the lattice sum
  diverges.
- **Formal counterexample**: `Papers.arxiv_2405_06333.not_summable_quasi2D_of_periodic_nonzero`
  (`Quasi2DPoisson.lean`) proves that for any function $f$ doubly periodic with periods $(L_x, L_y)$
  and nonzero at $\bm{r}$, `fun n : ℤ × ℤ ↦ f (r + latticeShift2D Lx Ly n)` is not summable.
- **Formal repair**: `Papers.arxiv_2405_06333.quasi2D_poisson_summation` (`Quasi2DPoisson.lean`)
  establishes Eq. (3.4) (with the $1/(2\pi L_x L_y)$ normalization matching the physics 3D Fourier
  transform `physicsFourier3D`) under explicit $\mathbb{R}^3$ integrability, continuous lattice
  periodization domination, and partial-Fourier mode integrability.

---

### 6. Section 3.1 (`new.tex:523`) vs. Eq. (3.7) (`new.tex:570`): Odd-Layer Image-Charge Exponent Assignment

- **Source statement** (`new.tex:523` vs. `new.tex:570`, `arXiv:2405.06333v1`): Line 523 defines
  the $l$-th image factors as $\gamma_+^{(l)} = \gamma_{\mathrm{top}}^{\lfloor l/2\rfloor} \gamma_{\mathrm{bot}}^{\lceil l/2\rceil}$
  and $\gamma_-^{(l)} = \gamma_{\mathrm{top}}^{\lceil l/2\rceil} \gamma_{\mathrm{bot}}^{\lfloor l/2\rfloor}$,
  where $+$ denotes images in $\Omega_{\mathrm{top}}$ ($z_{j+}^{(1)} = 2H - z_j$, reflected across
  the top interface $z = H$) and $-$ denotes images in $\Omega_{\mathrm{bot}}$ ($z_{j-}^{(1)} = -z_j$,
  reflected across the bottom interface $z = 0$). Meanwhile, Eq. (3.7) (`new.tex:570`) evaluates the
  resulting series $\beta_{ij}(h)$ as
  $$\beta_{ij}(h) = \left[\gamma_{\mathrm{bot}} e^{-h\lvert z_i + z_j\rvert} + \gamma_{\mathrm{top}} e^{-h\lvert 2H - (z_i + z_j)\rvert} + \gamma_{\mathrm{top}}\gamma_{\mathrm{bot}}\left(e^{-h\lvert 2H - z_{ij}\rvert} + e^{-h\lvert 2H + z_{ij}\rvert}\right)\right] \zeta(h).$$
- **Mathematical note**: Physical reflection across the top interface $z = H$ at $l = 1$ carries
  factor $\gamma_{\mathrm{top}}$ (at $z_{j+}^{(1)} = 2H - z_j$), and reflection across the bottom
  interface $z = 0$ at $l = 1$ carries factor $\gamma_{\mathrm{bot}}$ (at $z_{j-}^{(1)} = -z_j$),
  which is what Eq. (3.7) uses. The inline exponents at `new.tex:523` swap $\lfloor l/2\rfloor$ and
  $\lceil l/2\rceil$ for odd $l$, giving $\gamma_+^{(1)} = \gamma_{\mathrm{bot}}$ and
  $\gamma_-^{(1)} = \gamma_{\mathrm{top}}$ whenever $\gamma_{\mathrm{top}} \neq \gamma_{\mathrm{bot}}$.
- **Formal counterexample**: `Papers.arxiv_2405_06333.dielectricBetaLiteralSeries_ne_closedForm`
  (`DielectricFourier.lean`) proves for $H = 1, h = 1, \gamma_{\mathrm{top}} = 1/2, \gamma_{\mathrm{bot}} = 0,
  z_i = z_j = 1/4$ that the $\beta_{ij}(h)$ series formed with the literal `new.tex:523` exponents
  (`imageFactorPlusLiteral`, `imageFactorMinusLiteral`) disagrees with the closed form Eq. (3.7).
- **Formal repair**: Defining $\gamma_+^{(l)} = \gamma_{\mathrm{top}}^{\lceil l/2\rceil} \gamma_{\mathrm{bot}}^{\lfloor l/2\rfloor}$
  and $\gamma_-^{(l)} = \gamma_{\mathrm{top}}^{\lfloor l/2\rfloor} \gamma_{\mathrm{bot}}^{\lceil l/2\rceil}$
  (`Papers.arxiv_2405_06333.imageFactorPlus`, `Papers.arxiv_2405_06333.imageFactorMinus` in
  `Defs.lean`) makes $\beta_{ij}(h)$ agree identically with Eq. (3.7) for all parameters in
  `Papers.arxiv_2405_06333.dielectricBetaSeries_eq_closedForm` (`DielectricFourier.lean`).
  (Additionally, in Theorem 3.2 Eq. (3.9) at `new.tex:581`, in the exceptional case $M = 0$
  where $M + 1 = 1$ and $\gamma_{\mathrm{bot}} = 0$ while $\gamma_{\mathrm{top}} \neq 0$, the first
  image layer has weight $\lvert\gamma_{\mathrm{top}}\rvert + \lvert\gamma_{\mathrm{bot}}\rvert = \lvert\gamma_{\mathrm{top}}\rvert$
  rather than $\lvert\gamma_{\mathrm{top}}\rvert^0 \lvert\gamma_{\mathrm{bot}}\rvert^1 = 0$, whereas
  for all $M \ge 1$ every omitted layer carries a factor of $\gamma_{\mathrm{top}}\gamma_{\mathrm{bot}}$;
  `Papers.arxiv_2405_06333.thm_imagetrun_dielectric_error` states the sharp symmetric $M \ge 1$
  bound in $\lvert\gamma_+^{(M+1)}\rvert + \lvert\gamma_-^{(M+1)}\rvert$, while
  `Papers.arxiv_2405_06333.thm_imagetrun_isBigO_literal` proves the literal Eq. (3.9) asymptotic
  `IsBigO atTop` bound for all $\lvert\gamma_{\mathrm{top}}\rvert, \lvert\gamma_{\mathrm{bot}}\rvert \le 1$.)

---

### 7. Eq. (3.14) (`new.tex:623`, in Eq. (3.13)) and Eq. (3.17) (`new.tex:637`): Summation Limit $M$ vs. $\infty$ in $\Gamma_{ij}(t)$ and Index $j$ in $\bar{\rho}_{\bm{k}}^M$

- **Source statement** (`new.tex:615--628, 637`, `arXiv:2405.06333v1`): After truncating the image
  series at reflection level $M$ (`new.tex:596, 600`), Eq. (3.13) expresses the
  truncated Fourier energy $U_{\mathrm{Fourier}}^{\mathrm{c}}$ using Eq. (3.14):
  $$\Gamma_{ij}(t) := e^{2\mathsf{i}\alpha z_{ij} t} + \sum_{l=1}^{\infty}\left[\gamma_+^{(l)} e^{2\mathsf{i}\alpha t(z_i - z_{j+}^{(l)})} + \gamma_-^{(l)} e^{2\mathsf{i}\alpha t(z_i - z_{j-}^{(l)})}\right],$$
  and Eq. (3.17) (`new.tex:637`) writes $e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}$ inside the $\sum_{j=1}^N q_j [\cdots]$
  definition of $\bar{\rho}_{\bm{k}}^M$.
- **Mathematical note**: Because $U_M^{\mathrm{c}} = U_{\mathrm{real}}^{\mathrm{c}} + U_{\mathrm{Fourier}}^{\mathrm{c}}$
  in Eq. (3.11) is the $M$-level truncated energy (and Theorem 3.3 discretizes Eq. (3.13) into the
  finite sum $\sum_{l=1}^M$ in $\bar{\rho}_{\bm{k}}^M$, $U_{\mathrm{IBC}}^M$, and $U_{\mathrm{ELC}}^M$),
  the upper limit $\infty$ in Eq. (3.14) is a typographical slip for $M$ (moreover, at
  $\lvert\gamma_{\mathrm{top}}\rvert = \lvert\gamma_{\mathrm{bot}}\rvert = 1$, which the paper
  explicitly includes at `new.tex:584, 688`, the $\sum_{l=1}^\infty$ series does not converge). In
  Eq. (3.17), $e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}$ inside $\sum_{j=1}^N q_j[\cdots]$ is an unbound
  index typo for $e^{-\mathsf{i}\bm{k}\cdot\bm{r}_j}$ (matching $\bar{\rho}_{\bm{k}}^0 = \overline{\rho_{\bm{k}}}$).
- **Formal counterexample**: `Papers.arxiv_2405_06333.dielectricGammaInfinite_ne_trunc`
  (`DielectricIntegral.lean`) proves for $H = 1, \gamma_{\mathrm{top}} = \gamma_{\mathrm{bot}} = 1/2,
  M = 1, t = 0$ that `dielectricGammaInfinite` strictly differs from the $M$-truncated factor
  `dielectricGammaTrunc`.
- **Formal repair**: Using the $M$-truncated factor `Papers.arxiv_2405_06333.dielectricGammaTrunc`
  and $\bm{r}_j$ in `Papers.arxiv_2405_06333.dielectricStructureFactorConj`, both the exact Ewald
  splitting $U_M^{\mathrm{c}} = U_{\mathrm{real}}^{\mathrm{c}} + U_{\mathrm{Fourier}}^{\mathrm{c}}$
  (`Papers.arxiv_2405_06333.coulombEnergyDielectricTrunc_eq_ewald`) and the integral representation
  Eq. (3.13) (`Papers.arxiv_2405_06333.ewaldDielectricFourier_eq_integral_form` in
  `DielectricIntegral.lean`) hold identically.

---

### 8. Theorem 3.3 (Eqs. (3.19)--(3.22), `new.tex:630--660`): Domain Condition $L_z > (M + 1) H$ and Absolute Values $\lvert\gamma_+^{(l)}\rvert + \lvert\gamma_-^{(l)}\rvert$

- **Source statement** (`new.tex:631, 654, 658`, `arXiv:2405.06333v1`): Theorem 3.3 opens with
  *"Assume $L_z > H$"* and states the decay bounds (Eqs. (3.21)--(3.22))
  $$\lvert U_{\mathrm{ELC}}^M\rvert \sim \mathcal{O}\!\left(e^{-\frac{2\pi(L_z - H)}{\max\{L_x, L_y\}}} + \sum_{l=1}^M \left[\gamma_+^{(l)} + \gamma_-^{(l)}\right] e^{-\frac{2\pi(L_z - (l+1)H)}{\max\{L_x, L_y\}}}\right),$$
  $$\lvert U_{\mathrm{err}}^M\rvert \sim \mathcal{O}\!\left(e^{-\alpha^2(L_z - H)^2} + \sum_{l=1}^M \left(\gamma_+^{(l)} + \gamma_-^{(l)}\right) e^{-\alpha^2(L_z - (l+1)H)^2}\right).$$
- **Mathematical note**:
  1. As the authors themselves note immediately after Theorem 3.3 (`new.tex:692--695`), $M$-th order
     image charges extend across $[-MH, (M+1)H]$, so $\lvert z_i - z_{j\pm}^{(l)}\rvert$ reaches up
     to $(l + 1) H \le (M + 1) H$. Consequently, when $M \ge 1$ and $H < L_z < (M + 1) H$, the
     $\cosh(h(z_i - z_{j\pm}^{(M)})) / (1 - e^{h L_z})$ terms in $U_{\mathrm{ELC}}^M$ grow
     exponentially in $h$ rather than converging, and the trapezoidal contour pole condition requires
     $L_z > (M + 1) H$.
  2. Because $\gamma_{\mathrm{top}}, \gamma_{\mathrm{bot}} \in [-1, 1]$ can be negative (for
     instance, Accuracy Test Case IV at `new.tex:941` sets $\gamma_{\mathrm{top}} = \gamma_{\mathrm{bot}} = -0.5$,
     or an asymmetric metal/air slab can have $\gamma_{\mathrm{top}} = -\gamma_{\mathrm{bot}} \neq 0$),
     the unsigned sum $\gamma_+^{(l)} + \gamma_-^{(l)}$ in Eqs. (3.21)--(3.22) can cancel the
     leading term identically or make the right-hand side of Eqs. (3.21)--(3.22) strictly negative
     even when $U_{\mathrm{ELC}}^M \neq 0$.
- **Formal counterexamples** (`DielectricLayerDecomp.lean`):
  - `Papers.arxiv_2405_06333.not_summable_dielectricELC_of_Lz_lt_two_H`: exhibits a charge-neutral
    $N = 2$ configuration in $(0, H)$ with $M = 1, H = 1, L_z = 3/2 \in (H, 2H), \gamma_{\mathrm{top}} = 1/2,
    \gamma_{\mathrm{bot}} = 0$ for which the $\bm{h}$-series in Eq. (3.19) diverges.
  - `Papers.arxiv_2405_06333.not_dielectricELCEnergy_isBigO_literal_unsigned`: proves for
    $M = 1$ with $\gamma_{\mathrm{top}} = \gamma_{\mathrm{bot}} = -\frac{1}{2} e^{-2\pi H / \max\{L_x, L_y\}}$
    (so the literal unsigned rate expression in Eq. (3.21) vanishes identically) on a charge-neutral
    $N = 2$ open-slab configuration that `dielectricELCEnergy` is not $\mathcal{O}(\cdot)$ of the
    literal unsigned Eq. (3.21) rate as $L_z \to \infty$.
  - `Papers.arxiv_2405_06333.dielectricErrRateLiteral_neg_testCaseIV`: proves that for the paper's
    Test Case IV parameters $\gamma_{\mathrm{top}} = \gamma_{\mathrm{bot}} = -1/2$ with $M = 1$ and
    arbitrary $H, \alpha > 0$, the literal unsigned rate expression in Eq. (3.22) is strictly
    negative for all sufficiently large $L_z$ (`∀ᶠ Lz in atTop`).
- **Formal repair**: Under $L_z > (M + 1) H$ and replacing $\gamma_+^{(l)} + \gamma_-^{(l)}$ with
  $\lvert\gamma_+^{(l)}\rvert + \lvert\gamma_-^{(l)}\rvert$, the exact decomposition Eq. (3.16) and
  explicit non-asymptotic and $\mathcal{O}(\cdot)$ bounds for both $U_{\mathrm{ELC}}^M$ and
  $U_{\mathrm{err}}^M$ are proved in `Papers.arxiv_2405_06333.thm_fourDie_reformulation`
  (`DielectricReformulation.lean`).

---

### 9. Eq. (3.27) (`new.tex:733--740`): Swapped $\overline{Y_{\mathrm{odd}}}$ and $\overline{Y_{\mathrm{even}}}$ Terms Between $\bm{k}$ and $\widehat{\bm{k}}$

- **Source statement** (`new.tex:706--709` vs. `new.tex:735--738`, `arXiv:2405.06333v1`): Eq. (3.25)
  correctly derives the exact gradient
  $$\nabla_{\bm{r}_i}[\rho_{\bm{k}}\bar{\rho}_{\bm{k}}^M] = q_i \bm{k}\,\mathrm{Im}\!\left[e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}(\rho_{\bm{k}} + \rho_{\bm{k}}^M) + \sum_{\substack{l=1 \\ \text{even}}}^M \left(\gamma_+^{(l)} e^{-\mathsf{i}\bm{k}\cdot\bm{r}_{i+}^{(l)}} + \gamma_-^{(l)} e^{-\mathsf{i}\bm{k}\cdot\bm{r}_{i-}^{(l)}}\right)\rho_{\bm{k}}\right] + q_i \widehat{\bm{k}}\,\mathrm{Im}\!\left[\sum_{\substack{l=1 \\ \text{odd}}}^M \left(\gamma_+^{(l)} e^{-\mathsf{i}\bm{k}\cdot\bm{r}_{i+}^{(l)}} + \gamma_-^{(l)} e^{-\mathsf{i}\bm{k}\cdot\bm{r}_{i-}^{(l)}}\right)\rho_{\bm{k}}\right],$$
  where $\widehat{\bm{k}} = (k_x, k_y, -k_z)$ arises because $\nabla_{\bm{r}_i}(\bm{k}\cdot\bm{r}_{i\pm}^{(l)}) = \bm{k}$
  for even $l$ (since $(-1)^l = +1$) and $\widehat{\bm{k}}$ for odd $l$ (since $(-1)^l = -1$).
  However, in the decoupled rewrite Eq. (3.27) (`new.tex:737`), the second and
  third terms are printed as
  $$+ q_i \bm{k}\,\mathrm{Im}\!\left[e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}\left(1 + e^{2\mathsf{i} k_z z_i}\overline{Y}_{\mathrm{odd}}(k_z)\right)\rho_{\bm{k}}\right] + q_i \widehat{\bm{k}}\,\mathrm{Im}\!\left[e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}\overline{Y}_{\mathrm{even}}(k_z)\rho_{\bm{k}}\right].$$
- **Mathematical note**: Because even-$l$ reflections multiply $\bm{k}$ and odd-$l$ reflections
  multiply $\widehat{\bm{k}}$ in Eq. (3.25), factoring out $e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}$ puts
  $\overline{Y_{\mathrm{even}}(k_z)}$ on $\bm{k}$ and $e^{2\mathsf{i} k_z z_i}\overline{Y_{\mathrm{odd}}(k_z)}$
  on $\widehat{\bm{k}}$; Eq. (3.27) inadvertently interchanged those two conjugate factors.
- **Formal counterexample**: `Papers.arxiv_2405_06333.rhorhoMGradLiteral56_ne_rhorhoMGrad`
  (`DielectricRBE.lean`) proves on a charge-neutral $N = 2$ configuration in $(0, H)$ satisfying
  $L_z > (M + 1) H$ ($H = 1, L_x = L_y = 1, L_z = 3, M = 1, \gamma_{\mathrm{top}} = 1/2,
  \gamma_{\mathrm{bot}} = 0$) that the literal Eq. (3.27) vector strictly differs from the true
  gradient `rhorhoMGrad` (proved equal to the Fréchet gradient of $\rho_{\bm{k}}\bar{\rho}_{\bm{k}}^M$
  in `Papers.arxiv_2405_06333.hasGradientAt_rhorhoM`).
- **Formal repair**: Placing $(1 + \overline{Y_{\mathrm{even}}(k_z)})$ on $\bm{k}$ and
  $e^{2\mathsf{i} k_z z_i} \overline{Y_{\mathrm{odd}}(k_z)}$ on $\widehat{\bm{k}}$ yields an exact
  $\mathcal{O}(M + N)$ decoupled identity for all configurations and parameters, proved in
  `Papers.arxiv_2405_06333.rhorhoMGrad_eq_decoupled` (`DielectricRBE.lean`).

## Source & Attribution

- **Title**: *Random Batch Ewald Method for Dielectrically Confined Coulomb Systems*
- **Author(s)**: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang, Zhenli Xu
- **Copyright**: Copyright © 2025 Zecheng Gan, Xuanzhao Gao, Jiuyang Liang, Zhenli Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06333 (`arXiv:2405.06333v1`); SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2405_06333.lean`: Root umbrella module exporting all 18 submodules below.
- `Defs.lean`: 3D Euclidean slab coordinates (`EuclideanSpace ℝ (Fin 3)`), 2D lattice shifts and
  2D/3D reciprocal vectors, charge neutrality (`IsChargeNeutral`), closed/open slab predicates
  (`InClosedSlab`, `InOpenSlab`), Ewald kernel split (Eqs. (2.3)--(2.4)), Ewald2D/Ewald3D/IBC/ELC
  energies (Eqs. (2.5)--(2.9), (2.14)--(2.15)), dielectric contrasts (Eq. (3.1)), image-charge
  reflection hierarchy (Eq. (3.3)), and Section 4 benchmark definitions (Eqs. (4.1), (4.3)).
- `LatticeSummability.lean`: 1D Jacobi-theta identity (`gaussian_theta_1D`) and absolute
  summability of 2D/3D Gaussian, Yukawa, and Ewald2D real/reciprocal lattice series.
- `Quasi2DPoisson.lean`: Quasi-2D Poisson summation formula (`quasi2D_poisson_summation`,
  Lemma 3.1, Eq. (3.4)) and necessity of decay (`not_summable_quasi2D_of_periodic_nonzero`).
- `TrapezoidalError.lean`: Erdélyi Gaussian-Fourier integral identities (`erdelyi_gaussian_cauchy_integral`,
  `ewald2DZeroMode_eq_integral`, Eqs. (2.10)--(2.11)) and Appendix A contour-integral trapezoidal
  quadrature decomposition and remainder bounds (`trapezoidalLimitRemainder_eq`,
  `norm_trapezoidalErrTerm_le`, `trapezoidalErrTerm_isBigO`, Appendix A, Eqs. (A.1)--(A.8)).
- `Ewald2DSummation.lean`: Absolute cell-sum convergence (`summable_coulombCellTermQ2D`) and exact
  quasi-2D Ewald identity $U = U_{\mathrm{real}} + U_{\mathrm{Fourier}}$ under charge neutrality
  (`coulombEnergyQ2D_eq_ewald2D`, Eqs. (2.1)--(2.9)).
- `EwaldSplit.lean`: Integral form of $U_{\mathrm{Fourier}}$ (`ewald2DFourier_eq_integral_form`,
  Eqs. (2.12)--(2.13)), divergence of $U_{\mathrm{ELC}}$ at $L_z = H$
  (`not_summable_elc_at_boundary_Lz_eq_H`), ELC decay (`abs_elcEnergy_le`, `elcEnergy_isBigO`,
  Eq. (2.16)), and exact Ewald3D + IBC + ELC + remainder identity
  (`ewald2DFourier_eq_ewald3D_add_corrections`, Eqs. (2.14)--(2.15)).
- `EwaldReformulation.lean`: Uniform Gaussian trapezoidal remainder bound
  (`abs_ewaldReformulationErr_le`, `ewaldReformulationErr_isBigO`, Eq. (2.16)), Theorem 2.1
  (`thm_err_ewald2d_reformulation`, `thm_err_ewald2d_open_slab`, Eqs. (2.14)--(2.18)), and vacuum
  layer selection criterion (`vacuum_layer_rate_le_iff`, Eq. (2.19), Remark 2.2).
- `FourierForce.lean`: Normalizing constant $S$ (`rbeNormConst`, Eq. (2.21)), upper bounds
  (`rbeNormConst_le_prod`, `rbeNormConst_le_eight_mul_vol`) and small-box counterexample to literal
  Eq. (2.25) (`rbeNormConst_gt_literal_eq_Sa`), wavevector distribution `rbeWavevectorPMF`, exact
  Fréchet gradient `hasGradientAt_ewald3DFourier`, unbiased estimator `rbeForceEstimator` vs.
  biased literal Eq. (2.20) (`rbeForceEstimatorLiteral_biased`), and divergence of the unscreened
  Eq. (2.24) sum (`unscreened_eq32_sum_tendsto_atTop`).
- `RandomBatchEwald.lean`: Theorem 2.3 (Eqs. (2.22)--(2.26)): exact unbiasedness and $\mathcal{O}(1/P)$
  variance identity (`thm_rbe_unbiased_and_variance`), $L_z$-uniform variance bound on $[0, H]$ via
  small-$k_z$ sine cancellation (`thm_rbe_variance_le_slab_uniform`), $(N, L_z)$-uniform variance
  bound under Debye--Hückel screening (`thm_rbe_variance_le_debye_huckel`), and i.i.d. batch
  non-vacuity (`rbe_iid_batch_nonvacuous`).
- `DielectricFourier.lean`: Geometric series $\zeta(h)$ (`dielectricZeta_eq_tsum`, Eq. (3.8)),
  closed-form evaluation of $\beta_{ij}(h)$ (`dielectricBetaSeries_eq_closedForm`, Eqs. (3.6)--(3.7))
  vs. swapped-exponent counterexample (`dielectricBetaLiteralSeries_ne_closedForm`), and Fourier
  identity for individual reflected image layers (`crossCoulombQ2D_eq_fourier`).
- `DielectricTruncation.lean`: Infinite dielectric polarization energy Eq. (3.2) and Fourier
  expansion Eq. (3.5) (`coulombEnergyDielectric_eq_fourier`), Theorem 3.2 image truncation error
  bound (`thm_imagetrun_dielectric_error`, `thm_imagetrun_isBigO_literal`, Eq. (3.9)), and
  reflection-level criterion (`dielectric_reflection_level_iff`, Eq. (3.10)).
- `DielectricIntegral.lean`: Truncated dielectric Ewald split $U_M^{\mathrm{c}} =
  U_{\mathrm{real}}^{\mathrm{c}} + U_{\mathrm{Fourier}}^{\mathrm{c}}$
  (`coulombEnergyDielectricTrunc_eq_ewald`, Eqs. (3.11)--(3.12)) and integral representation with
  truncated $\Gamma_{ij}^M(t)$ (`ewaldDielectricFourier_eq_integral_form`, Eqs. (3.13)--(3.15)) vs.
  infinite-limit typo (`dielectricGammaInfinite_ne_trunc`).
- `DielectricLayerDecomp.lean`: Dielectric structure factors $\rho_{\bm{k}}, \bar{\rho}_{\bm{k}}^M$
  (Eq. (3.17)), $U_{\mathrm{IBC}}^M$ (Eq. (3.18)), $U_{\mathrm{ELC}}^M$ (Eqs. (3.19)--(3.20)),
  $U_{\mathrm{err}}^M$, pairwise layer decomposition (`crossEwald2DFourier_decomp`), and Section 3.3
  counterexamples (`not_summable_dielectricELC_of_Lz_lt_two_H`,
  `not_dielectricELCEnergy_isBigO_literal_unsigned`, `dielectricErrRateLiteral_neg_testCaseIV`).
- `DielectricReformulation.lean`: Theorem 3.3 (`thm_fourDie_reformulation`, Eqs. (3.16)--(3.22)),
  complex product symmetry (`dielectric3DFourier_complex_eq`), and worst-case vacuum-layer
  thickness rule (`dielectric_vacuum_layer_rate_le_iff`, Eq. (3.23)).
- `DielectricFourierForce.lean`: Parity-split wavevector gradient `rhorhoMGrad` (Eq. (3.25)),
  Fréchet gradient proofs (`hasGradientAt_rhorhoM`, `hasGradientAt_dielectricIBCEnergy`,
  `hasGradientAt_dielectricMainEnergy`), and dielectric Fourier force `dielectricFourierForce`
  (Eq. (3.24)).
- `DielectricRBE.lean`: Counterexample to swapped Eq. (3.27) (`rhorhoMGradLiteral56_ne_rhorhoMGrad`),
  repaired $\mathcal{O}(M + N)$ decoupled gradient identity (`rhorhoMGrad_eq_decoupled`, Eq. (3.27)),
  dielectric RBE force estimator (`dielectricRBEForceEstimator`, Eq. (3.26)), and unbiasedness +
  $\mathcal{O}(1/P)$ variance identity (`thm_dielectric_rbe_unbiased_and_variance`, Section 3.4
  `new.tex:763--764`).
- `LangevinConvergence.lean`: Integral Grönwall inequality (`integral_gronwall_le`), underdamped
  Langevin SDE (`IsLangevinSolution`, Eq. (2.27)) and RBE2D dynamics (`IsRBELangevinSolution`),
  and Theorem 2.4 (`thm_langevin_rbe_convergence`, Eq. (2.28)).
- `NumericalObservables.lean`: $\mathcal{O}(\sqrt{\Delta t / P})$ batch-rate corollary
  (`cor_langevin_rbe2d_batch_rate`, `new.tex:461, 763--764`), joint non-vacuity witness
  `langevin_rbe_convergence_nonvacuous` on an interacting $N = 2$ Gaussian + RBE2D product
  probability space, plus Section 4 benchmark formulas: WCA Lennard-Jones potential
  (`shiftedLennardJones_nonneg`, `shiftedLennardJones_at_cutoff`, `continuousOn_shiftedLennardJones`,
  Eq. (4.1)), Wasserstein-2 coupling characterization on `TauCeti.wassersteinEDist 2`
  (`wassersteinEDist_two_real_eq`, Eq. (4.2)), and parallel strong scaling efficiency
  (`strongScalingEfficiency_properties`, Eq. (4.3)).

## Formalization Context

1. **Theorem 2.1 (Eqs. (2.14)--(2.16), `new.tex:320`)**: Closed-slab boundary $L_z = H$ diverges in
   $U_{\mathrm{ELC}}$ (`Papers.arxiv_2405_06333.not_summable_elc_at_boundary_Lz_eq_H`); repaired
   under $L_z > H$ on $[0, H]$ (`Papers.arxiv_2405_06333.thm_err_ewald2d_reformulation`) and
   $L_z \ge H$ on $(0, H)$ (`Papers.arxiv_2405_06333.thm_err_ewald2d_open_slab`).
2. **Eq. (2.20) (`new.tex:381`) & Eq. (2.22) (`new.tex:399`)**:
   Duplicate $e^{-k_\ell^2/(4\alpha^2)}$ factor alongside $S$ biases the estimator
   (`Papers.arxiv_2405_06333.rbeForceEstimatorLiteral_biased`), and $\bm{k}_\ell$ inside
   $\sum_{\bm{k}\neq\bm{0}}$ is $\bm{k}$; repaired in `Papers.arxiv_2405_06333.rbeForceEstimator`
   and `Papers.arxiv_2405_06333.thm_rbe_unbiased_and_variance`.
3. **Eq. (2.24) (`new.tex:414`)**: Unscreened sum $\frac{1}{V}\sum_{\bm{k}\neq\bm{0}}
   \frac{e^{-k^2/(4\alpha^2)}}{k^2}$ diverges as $L_z \to \infty$
   (`Papers.arxiv_2405_06333.unscreened_eq32_sum_tendsto_atTop`); $L_z$-uniformity proved via
   small-$k_z$ cancellation in `Papers.arxiv_2405_06333.thm_rbe_variance_le_slab_uniform` and
   $(N, L_z)$-uniformity under Debye--Hückel screening in
   `Papers.arxiv_2405_06333.thm_rbe_variance_le_debye_huckel`.
4. **Eq. (2.25) (`new.tex:420`)**: Continuum bound $S \le \alpha^3 V / \pi^{3/2}$
   fails for small $\alpha L_x, \alpha L_y$ (`Papers.arxiv_2405_06333.rbeNormConst_gt_literal_eq_Sa`);
   repaired by `Papers.arxiv_2405_06333.rbeNormConst_le_prod` and macroscopic
   `Papers.arxiv_2405_06333.rbeNormConst_le_eight_mul_vol`.
5. **Lemma 3.1 (Eq. (3.4), `new.tex:551`)**: Summand $f$ requires spatial decay rather than
   2D periodicity (`Papers.arxiv_2405_06333.not_summable_quasi2D_of_periodic_nonzero`); repaired
   in `Papers.arxiv_2405_06333.quasi2D_poisson_summation`.
6. **Section 3.1 (`new.tex:523`) vs. Eq. (3.7) (`new.tex:570`)**: Inline odd-$l$ floor/ceiling
   exponents in $\gamma_\pm^{(l)}$ swap top and bottom interfaces relative to Eq. (3.7)
   (`Papers.arxiv_2405_06333.dielectricBetaLiteralSeries_ne_closedForm`); repaired in
   `Papers.arxiv_2405_06333.imageFactorPlus`, `Papers.arxiv_2405_06333.imageFactorMinus`, and
   `Papers.arxiv_2405_06333.dielectricBetaSeries_eq_closedForm`.
7. **Eq. (3.14) (`new.tex:623`) & Eq. (3.17) (`new.tex:637`)**: Truncated Fourier integrand
   $\Gamma_{ij}(t)$ prints upper limit $\infty$ instead of $M$
   (`Papers.arxiv_2405_06333.dielectricGammaInfinite_ne_trunc`), and $\bar{\rho}_{\bm{k}}^M$
   prints $\bm{r}_i$ for $\bm{r}_j$; repaired in `Papers.arxiv_2405_06333.ewaldDielectricFourier_eq_integral_form`
   and `Papers.arxiv_2405_06333.dielectricStructureFactorConj`.
8. **Theorem 3.3 (Eqs. (3.19)--(3.22), `new.tex:631, 654, 658`)**: Requires $L_z > (M + 1) H$
   (`Papers.arxiv_2405_06333.not_summable_dielectricELC_of_Lz_lt_two_H`) and absolute values
   $\lvert\gamma_+^{(l)}\rvert + \lvert\gamma_-^{(l)}\rvert$
   (`Papers.arxiv_2405_06333.not_dielectricELCEnergy_isBigO_literal_unsigned`,
   `Papers.arxiv_2405_06333.dielectricErrRateLiteral_neg_testCaseIV`); repaired in
   `Papers.arxiv_2405_06333.thm_fourDie_reformulation`.
9. **Eq. (3.27) (`new.tex:737`)**: Conjugate factors $\overline{Y_{\mathrm{even}}}$
   and $e^{2\mathsf{i} k_z z_i}\overline{Y_{\mathrm{odd}}}$ are swapped between $\bm{k}$ and
   $\widehat{\bm{k}}$ (`Papers.arxiv_2405_06333.rhorhoMGradLiteral56_ne_rhorhoMGrad`); repaired in
   `Papers.arxiv_2405_06333.rhorhoMGrad_eq_decoupled`.

## Source-to-Lean Traceability Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Eqs. (2.1)--(2.4) (`new.tex:236--262`) | `Papers.arxiv_2405_06333.coulombEnergyQ2D`, `Papers.arxiv_2405_06333.IsChargeNeutral`, `Papers.arxiv_2405_06333.ewald_kernel_split` | Source assumes $L_x, L_y > 0$, $\alpha > 0$, $r \neq 0$ for kernel split, and $\sum_i q_i = 0$ with singular $(i=j, \bm{n}=\bm{0})$ omitted; Lean takes `(hα : 0 < α)` and `(hr : r ≠ 0)` with zero extra typeclasses. | Exact algebraic identity $1/r = \mathrm{erf}(\alpha r)/r + \mathrm{erfc}(\alpha r)/r$ and cell-grouped quasi-2D Coulomb sum excluding $(i=j, \bm{n}=\bm{0})$. | `EuclideanSpace ℝ (Fin 3)`, `Real.erf`, `Real.erfc`, `latticeShift2D`, `coulombCellTermQ2D`. | `hr : r ≠ 0` guards division by zero; $(i=j, \bm{n}=\bm{0})$ explicitly excluded by `if`-guard in `coulombCellTermQ2D`. | `FAITHFUL` |
| Eqs. (2.5)--(2.9) (`new.tex:265--285`) | `Papers.arxiv_2405_06333.summable_coulombCellTermQ2D`, `Papers.arxiv_2405_06333.coulombEnergyQ2D_eq_ewald2D`, `Papers.arxiv_2405_06333.ewald2DFourier_complex_eq` | Source assumes $L_x, L_y > 0$, $\alpha > 0$, charge neutrality $\sum_i q_i = 0$, and distinct particle positions modulo 2D shifts; Lean takes `hLx : 0 < Lx`, `hLy : 0 < Ly`, `hα : 0 < α`, `hq : IsChargeNeutral q`, `hr : PairwiseDistinctMod2D Lx Ly r`. | Proves absolute $\bm{n}$-summability of the cell-grouped Coulomb sum and exact equality $U = U_{\mathrm{real}} + U_{\mathrm{Fourier}}$ with complex phase equivalence. | `coulombEnergyQ2D`, `ewald2DReal`, `ewald2DFourier`, `ewald2DKernelG`, `ewald2DZeroMode`, `recipVec2D`. | Cell-grouped sum converges absolutely in 2D via quadrupole cancellation (`summable_inv_latticeShift2D_cube`); all $2\pi$ and self-energy $-\frac{\alpha}{\sqrt{\pi}}\sum q_i^2$ constants match verbatim. | `FAITHFUL` |
| Eqs. (2.10)--(2.13) (`new.tex:295--316`) | `Papers.arxiv_2405_06333.erdelyi_gaussian_cauchy_integral`, `Papers.arxiv_2405_06333.erdelyi_zero_mode_integral_cos`, `Papers.arxiv_2405_06333.ewald2DZeroMode_eq_integral`, `Papers.arxiv_2405_06333.ewald2DFourier_eq_integral_form` | Source assumes $\omega > 0, \nu \in \mathbb{R}$ for Eq. (2.10) and $L_x, L_y, \alpha > 0$ with $\sum_i q_i = 0$ for Eqs. (2.12)--(2.13); Lean takes exact positivity hypotheses `(hω : 0 < ω)` and `(hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)`. | Proves exact complex Bochner integral identities for $I(\omega, \nu)$, $I_0(\nu)$, $\mathcal{J}_0$, and $U_{\mathrm{Fourier}}$. | `MeasureTheory.integral` on `ℝ` and `ℂ`, `Real.erfc`, `Real.erf`, `ewald2DFourier`, `ewald2DZeroMode`. | Integrability of $\frac{e^{-t^2}e^{\mathsf{i} t\nu} - 1}{t^2}$ across $t = 0$ proved explicitly (`integrable_zero_mode_cos`); $\omega = h/(2\alpha) > 0$ verified for all $\bm{h} \neq \bm{0}$. | `FAITHFUL` |
| Theorem 2.1, Eqs. (2.14)--(2.18) (`new.tex:319--353`) | `Papers.arxiv_2405_06333.ewald2DFourier_eq_ewald3D_add_corrections`, `Papers.arxiv_2405_06333.thm_err_ewald2d_reformulation`, `Papers.arxiv_2405_06333.thm_err_ewald2d_open_slab`, `Papers.arxiv_2405_06333.not_summable_elc_at_boundary_Lz_eq_H` | Source writes $L_z \ge H$ on $[0, H]$; Lean proves boundary divergence at $L_z = H$ on $[0, H]$ and proves Theorem 2.1 under $L_z > H$ on `InClosedSlab H r` (and under $L_z \ge H$ on `InOpenSlab H r`) with $L_x, L_y, \alpha > 0, H \ge 0$, `IsChargeNeutral q`. | Exact identity $U_{\mathrm{Fourier}}(\Omega_{\mathrm{Q2D}}) = U_{\mathrm{Fourier}}(\Omega_{\mathrm{3D}}) + U_{\mathrm{IBC}} + U_{\mathrm{ELC}} + U_{\mathrm{err}}$ plus explicit non-asymptotic bounds and `IsBigO atTop` rates $\mathcal{O}(e^{-2\pi(L_z - H)/\max\{L_x, L_y\}})$ and $\mathcal{O}(e^{-\alpha^2(L_z - H)^2})$. | `ewald3DFourier`, `ibcEnergy`, `elcEnergy`, `ewaldReformulationErr`, `Asymptotics.IsBigO`. | Counterexample `not_summable_elc_at_boundary_Lz_eq_H` satisfies all standing closed-slab + neutrality + distinctness hypotheses; $1 - e^{h L_z} \neq 0$ verified for $h, L_z > 0$. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Eq. (2.19) & Remark 2.2 (`new.tex:360--369`) | `Papers.arxiv_2405_06333.vacuum_layer_rate_le_iff` | Source assumes $L_x, L_y, \alpha > 0$ and tolerance $\varepsilon \in (0, 1)$; Lean takes `(hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)` for arbitrary $H, L_z \in \mathbb{R}$. | Exact iff: both decay factors $e^{-2\pi(L_z - H)/\max\{L_x, L_y\}} \le \varepsilon$ and $e^{-\alpha^2(L_z - H)^2} \le \varepsilon$ (with $L_z \ge H$) hold iff $L_z - H \ge \max\{\frac{\max\{L_x, L_y\}}{2\pi}\log\frac{1}{\varepsilon}, \frac{1}{\alpha}\sqrt{\log\frac{1}{\varepsilon}}\}$, whose RHS depends only on $(L_x, L_y, \alpha, \varepsilon)$ and is independent of $H$. | `Real.exp`, `Real.log`, `Real.sqrt` on `ℝ`. | `0 < ε ≤ 1` ensures `0 ≤ log (1 / ε)`, guarding `Real.sqrt` against negative inputs; generalizes to $\varepsilon = 1$. | `GENERALIZES` |
| Eqs. (2.20)--(2.21) & Exact Fourier Force (`new.tex:378--391`) | `Papers.arxiv_2405_06333.rbeNormConst`, `Papers.arxiv_2405_06333.rbeWavevectorPMF`, `Papers.arxiv_2405_06333.ewald3DFourierForce`, `Papers.arxiv_2405_06333.hasGradientAt_ewald3DFourier`, `Papers.arxiv_2405_06333.rbeForceEstimator`, `Papers.arxiv_2405_06333.rbeForceEstimatorLiteral_biased` | Source defines $S$, $\mathscr{P}(\bm{k})$, $\bm{F}_i^{\mathrm{Fourier}} = -\nabla_{\bm{r}_i} U_{\mathrm{Fourier}}$, and $\widetilde{\bm{F}}_i^{\mathrm{Fourier}}$ for $L_x, L_y, L_z, \alpha > 0$; Lean proves Fréchet differentiability `HasGradientAt` for all $q, r, i$ and refutes literal Eq. (2.20) duplicate $e^{-k_\ell^2/(4\alpha^2)}$ factor. | Proves $\mathscr{P}(\bm{k})$ is a normalized `PMF` on $\{n : \mathbb{Z}^3 \mid n \neq 0\}$, $-\nabla_{\bm{r}_i} U_{\mathrm{Fourier}}(\Omega_{\mathrm{3D}}) = \bm{F}_i^{\mathrm{Fourier}}$, and literal Eq. (2.20) is biased while repaired `rbeForceEstimator` is unbiased. | `PMF`, `HasGradientAt` on `EuclideanSpace ℝ (Fin 3)`, `structureFactor`, `ewald3DFourier`. | `n ≠ 0` subtype avoids $\bm{k} = \bm{0}$ division by zero; `hasGradientAt_ewald3DFourier` differentiates term-by-term with verified locally uniform Gaussian domination. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Theorem 2.3, Eqs. (2.22)--(2.26) (`new.tex:396--428`) | `Papers.arxiv_2405_06333.thm_rbe_unbiased_and_variance`, `Papers.arxiv_2405_06333.thm_rbe_variance_le_slab_uniform`, `Papers.arxiv_2405_06333.thm_rbe_variance_le_debye_huckel`, `Papers.arxiv_2405_06333.rbeNormConst_le_prod`, `Papers.arxiv_2405_06333.rbeNormConst_le_eight_mul_vol`, `Papers.arxiv_2405_06333.unscreened_eq32_sum_tendsto_atTop`, `Papers.arxiv_2405_06333.rbeNormConst_gt_literal_eq_Sa`, `Papers.arxiv_2405_06333.rbe_iid_batch_nonvacuous` | Source assumes $P \ge 1$ i.i.d. samples from $\mathscr{P}(\bm{k})$ and Debye--Hückel screening; Lean takes `[IsProbabilityMeasure μ]`, `iIndepFun batch μ`, `Measure.map (batch l) μ = (rbeWavevectorPMF ...).toMeasure`, and proves both `InClosedSlab H r` ($L_z$-uniform) and explicit DH small-$k$ screening ($(N, L_z)$-uniform) bounds. | Proves $\mathbb{E}[\bm{\Xi}_{\bm{F}, i}] = 0$, exact $\mathcal{O}(1/P)$ variance identity (with amended bound index $\bm{k}$), non-asymptotic and macroscopic $S$ bounds, $L_z$-uniform slab variance bound, and $(N, L_z)$-uniform DH variance bound. | `ProbabilityTheory.iIndepFun`, `MeasureTheory.Integrable`, `MeasureTheory.integral`, `rbeForceFluctuation`, `rbeWavevectorPMF`. | Jointly inhabited on arbitrary $P \ge 1$ via `Measure.pi` (`rbe_iid_batch_nonvacuous`); both intermediate proof slips in Eqs. (2.24)--(2.25) have compiling counterexamples and repairs. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Theorem 2.4, Eqs. (2.27)--(2.28) & Batch Scaling (`new.tex:444--461, 763--764`) | `Papers.arxiv_2405_06333.IsLangevinSolution`, `Papers.arxiv_2405_06333.IsRBELangevinSolution`, `Papers.arxiv_2405_06333.thm_langevin_rbe_convergence`, `Papers.arxiv_2405_06333.cor_langevin_rbe2d_batch_rate`, `Papers.arxiv_2405_06333.integral_inner_eq_zero_of_indepFun`, `Papers.arxiv_2405_06333.langevin_rbe_convergence_nonvacuous` | Source assumes $N \ge 1, t_{\mathrm{MD}} > 0, m_i \ge m_{\min} > 0, \gamma \ge 0$, bounded Lipschitz $\bm{F}_i$, $\mathbb{E}[\bm{\Xi}] = 0$, $\mathbb{E}[\lVert\bm{\Xi}\rVert^2] \le \Lambda$, and step-wise non-anticipation; Lean takes these exact hypotheses with $C > 0$ quantified outside $(\Omega, \mu, K, \Lambda, T)$ so $C$ is manifestly independent of $K, \Delta t, \Lambda, N, T$. | Proves both pointwise $\forall t \in [0, t_{\mathrm{MD}}]$ and `sSup` root-mean-square trajectory error bounds $\le C(t_{\mathrm{MD}}) \sqrt{\Lambda \Delta t}$, plus $\mathcal{O}(\sqrt{\Delta t / P})$ scaling under $\Lambda = \Lambda_0 / P$. | `MeasureTheory.integral`, `intervalIntegral`, `EuclideanSpace ℝ (Fin 3)`, `sSup`. | Jointly inhabited by `langevin_rbe_convergence_nonvacuous` ($N=2, t_{\mathrm{MD}}=1, m_i=1, \gamma=1, T=1$, nonlinear $\sin(y_0 - y_1)$ force, 6D `gaussianReal` noise, and `rbeWavevectorPMF` fluctuation). | `FAITHFUL` |
| Section 3.1, Eqs. (3.1)--(3.3) (`new.tex:514--528`) | `Papers.arxiv_2405_06333.dielectricContrast`, `Papers.arxiv_2405_06333.abs_dielectricContrast_le_one`, `Papers.arxiv_2405_06333.imageZPlus`, `Papers.arxiv_2405_06333.imageZMinus`, `Papers.arxiv_2405_06333.imageFactorPlus`, `Papers.arxiv_2405_06333.imageFactorMinus`, `Papers.arxiv_2405_06333.coulombEnergyDielectric` | Source assumes $\varepsilon_{\mathrm{c}} > 0$ and $\varepsilon_{\mathrm{top}}, \varepsilon_{\mathrm{bot}} \ge 0$; Lean takes `(hεc : 0 < εc) (hεother : 0 ≤ εother)` and repairs the odd-$l$ floor/ceiling swap in `new.tex:523` to match Eq. (3.7). | Proves $\lvert\gamma_{\mathrm{top}}\rvert \le 1, \lvert\gamma_{\mathrm{bot}}\rvert \le 1$, exact reflection positions $z_{j\pm}^{(l)}$, and well-separated image layer energies for charges in $(0, H)$. | `dielectricContrast`, `imagePosPlus`, `imagePosMinus`, `dielectricLayerEnergy`, `coulombEnergyDielectric`. | `0 < εc` and `0 ≤ εother` ensure $\varepsilon_{\mathrm{c}} + \varepsilon_{\mathrm{other}} > 0$ (no division by zero); counterexample `dielectricBetaLiteralSeries_ne_closedForm` witnesses the odd-$l$ swap. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Lemma 3.1 & Eq. (3.4) (`new.tex:550--556`) | `Papers.arxiv_2405_06333.quasi2D_poisson_summation`, `Papers.arxiv_2405_06333.quasi2D_periodized_periodic`, `Papers.arxiv_2405_06333.not_summable_quasi2D_of_periodic_nonzero` | Source informally calls $f$ doubly periodic; Lean proves nonzero 2D-periodic $f$ has divergent lattice sum and proves Eq. (3.4) for $f \in L^1(\mathbb{R}^3)$ with locally dominated lattice sum and integrable partial Fourier modes ($L_x, L_y > 0$). | Proves double periodicity of $F(\bm{r}) = \sum_{\bm{n}} f(\bm{r} + \bm{\ell})$ and exact equality $\sum_{\bm{n}} f(\bm{r} + \bm{\ell}) = \frac{1}{2\pi L_x L_y} \sum_{\bm{k}_{\bm{\rho}}} \int_{\mathbb{R}} \widetilde{f}(\bm{k}_{\bm{\rho}}, k_z) e^{\mathsf{i}\bm{k}_{\bm{\rho}}\cdot\bm{\rho}} e^{\mathsf{i} k_z z}\,dk_z$. | `physicsFourier3D`, `MeasureTheory.Integrable`, `MeasureTheory.integral` on `EuclideanSpace ℝ (Fin 3)` and `ℝ`. | Instantiated downstream on Gaussian/Coulomb kernels in `Ewald2DSummation.lean` and `DielectricFourier.lean`; $1/(2\pi L_x L_y)$ matches `physicsFourier3D` convention $e^{-\mathsf{i}\bm{k}\cdot\bm{r}}$. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Eqs. (3.5)--(3.8) (`new.tex:558--576`) | `Papers.arxiv_2405_06333.dielectricZeta_eq_tsum`, `Papers.arxiv_2405_06333.dielectricBetaSeries_eq_closedForm`, `Papers.arxiv_2405_06333.coulombEnergyDielectric_eq_fourier`, `Papers.arxiv_2405_06333.dielectricBetaLiteralSeries_ne_closedForm` | Source assumes $L_x, L_y, H, h > 0$, $\lvert\gamma_{\mathrm{top}}\rvert, \lvert\gamma_{\mathrm{bot}}\rvert \le 1$, $\sum_i q_i = 0$, and charges in the slab; Lean takes `InOpenSlab H r`, `PairwiseDistinctMod2D Lx Ly r`, `IsChargeNeutral q`, $\lvert\gamma_{\mathrm{top}}\rvert, \lvert\gamma_{\mathrm{bot}}\rvert \le 1$. | Proves geometric identity $\zeta(h) = (1 - \gamma_{\mathrm{top}}\gamma_{\mathrm{bot}} e^{-2hH})^{-1}$, closed-form $\beta_{ij}(h)$ Eq. (3.7), absolute summability over $l \ge 1$, and exact Fourier expansion Eq. (3.5) of $U^{\mathrm{c}}$. | `dielectricZeta`, `dielectricBetaSeries`, `dielectricBetaClosedForm`, `coulombEnergyDielectric`. | For $h, H > 0$ and $\lvert\gamma\rvert \le 1$, $\lvert\gamma_{\mathrm{top}}\gamma_{\mathrm{bot}} e^{-2hH}\rvert \le e^{-2hH} < 1$, so $1 - \gamma_{\mathrm{top}}\gamma_{\mathrm{bot}} e^{-2hH} > 0$ even at $\lvert\gamma_{\mathrm{top}}\rvert = \lvert\gamma_{\mathrm{bot}}\rvert = 1$. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Theorem 3.2, Eqs. (3.9)--(3.10) (`new.tex:578--590`) | `Papers.arxiv_2405_06333.thm_imagetrun_dielectric_error`, `Papers.arxiv_2405_06333.thm_imagetrun_isBigO_literal`, `Papers.arxiv_2405_06333.dielectric_reflection_level_iff` | Source assumes $L_x, L_y, H > 0$, $\lvert\gamma_{\mathrm{top}}\rvert, \lvert\gamma_{\mathrm{bot}}\rvert \le 1$, $\sum_i q_i = 0$, confined charges; Lean proves explicit bound and literal `IsBigO` Eq. (3.9) for all $\lvert\gamma_{\mathrm{top}}\rvert, \lvert\gamma_{\mathrm{bot}}\rvert \le 1$, plus exact iff for Eq. (3.10). | Proves explicit upper bound on $\lvert U^{\mathrm{c}} - U_M^{\mathrm{c}}\rvert$ proportional to $(\lvert\gamma_+^{(M+1)}\rvert + \lvert\gamma_-^{(M+1)}\rvert) e^{-2\pi H(M-1)/\max\{L_x, L_y\}}$, literal Eq. (3.9) `IsBigO atTop`, and exact equivalence for $M$ in Eq. (3.10). | `coulombEnergyDielectric`, `coulombEnergyDielectricTrunc`, `Asymptotics.IsBigO`. | Handles both $\lvert\gamma_{\mathrm{top}}\gamma_{\mathrm{bot}}\rvert = 1$ (exponential decay via $e^{-2\pi H(M-1)/\max\{L_x, L_y\}}$) and single-interface $\gamma_{\mathrm{bot}} = 0$ edge cases cleanly. | `FAITHFUL` |
| Eqs. (3.11)--(3.15) (`new.tex:599--628`) | `Papers.arxiv_2405_06333.coulombEnergyDielectricTrunc_eq_ewald`, `Papers.arxiv_2405_06333.ewaldDielectricFourier_eq_integral_form`, `Papers.arxiv_2405_06333.dielectricGammaInfinite_ne_trunc` | Source writes upper limit $\infty$ in $\Gamma_{ij}(t)$ Eq. (3.14); Lean refutes $\infty$ vs. $M$ (`dielectricGammaInfinite_ne_trunc`) and proves Eqs. (3.11) and (3.13) with $M$-truncated `dielectricGammaTrunc` under $L_x, L_y, H, \alpha > 0$, `IsChargeNeutral q`, `InOpenSlab H r`, `PairwiseDistinctMod2D Lx Ly r`. | Proves exact Ewald decomposition $U_M^{\mathrm{c}} = U_{\mathrm{real}}^{\mathrm{c}} + U_{\mathrm{Fourier}}^{\mathrm{c}}$ and integral representation Eq. (3.13) with $\mathcal{J}_0$ Eq. (3.15). | `ewaldDielectricReal`, `ewaldDielectricFourier`, `dielectricGammaTrunc`, `MeasureTheory.integral`. | Open-slab hypothesis guarantees $\bm{r}_i \neq \bm{r}_{j\pm}^{(l)} + \bm{\ell}$ for all $l \ge 1$ and $\bm{n} \in \mathbb{Z}^2$ (no singular image denominator). | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Theorem 3.3, Eqs. (3.16)--(3.22) (`new.tex:630--661`) | `Papers.arxiv_2405_06333.thm_fourDie_reformulation`, `Papers.arxiv_2405_06333.dielectric3DFourier_complex_eq`, `Papers.arxiv_2405_06333.not_summable_dielectricELC_of_Lz_lt_two_H`, `Papers.arxiv_2405_06333.not_dielectricELCEnergy_isBigO_literal_unsigned`, `Papers.arxiv_2405_06333.dielectricErrRateLiteral_neg_testCaseIV` | Source writes $L_z > H$ and unsigned $\gamma_+^{(l)} + \gamma_-^{(l)}$; Lean proves 3 counterexamples for $L_z \in (H, (M+1)H)$ and negative $\gamma$, and proves Theorem 3.3 under $(M + 1) H < L_z$ with $\lvert\gamma_+^{(l)}\rvert + \lvert\gamma_-^{(l)}\rvert$. | Exact identity $U_{\mathrm{Fourier}}^{\mathrm{c}} = \frac{2\pi}{L_x L_y L_z}\sum_{\bm{k}}' \frac{e^{-k^2/(4\alpha^2)}}{k^2}\mathrm{Re}(\rho_{\bm{k}}\bar{\rho}_{\bm{k}}^M) - \frac{\alpha}{\sqrt{\pi}}\sum q_i^2 + U_{\mathrm{IBC}}^M + U_{\mathrm{ELC}}^M + U_{\mathrm{err}}^M$ (plus complex sum equality) and explicit + `IsBigO` bounds on $U_{\mathrm{ELC}}^M$ and $U_{\mathrm{err}}^M$. | `dielectricStructureFactor`, `dielectricStructureFactorConj`, `dielectricIBCEnergy`, `dielectricELCEnergy`, `dielectricReformulationErr`. | $(M + 1) H < L_z$ matches the authors' physical constraint Eq. (3.23) (`new.tex:690--695`); index $\bm{r}_j$ repaired in $\bar{\rho}_{\bm{k}}^M$. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Eq. (3.23) (`new.tex:688--692`) | `Papers.arxiv_2405_06333.dielectric_vacuum_layer_rate_le_iff` | Source considers worst-case $\lvert\gamma_{\mathrm{top}}\rvert = \lvert\gamma_{\mathrm{bot}}\rvert = 1$ with $L_x, L_y, \alpha > 0$ and $\varepsilon \in (0, 1)$; Lean proves for all $M \in \mathbb{N}, H, L_z \in \mathbb{R}, \varepsilon \in (0, 1]$. | Exact iff: $e^{-2\pi(L_z - (M+1)H)/\max\{L_x, L_y\}} \le \varepsilon$, $e^{-\alpha^2(L_z - (M+1)H)^2} \le \varepsilon$, and $(M + 1) H \le L_z$ hold iff $L_z \ge (M + 1) H + \max\{\frac{\max\{L_x, L_y\}}{2\pi}\log\frac{1}{\varepsilon}, \frac{1}{\alpha}\sqrt{\log\frac{1}{\varepsilon}}\}$. | `Real.exp`, `Real.log`, `Real.sqrt` on `ℝ`. | Generalizes $M = 0$ back to Eq. (2.19); `0 < ε ≤ 1` ensures nonnegativity inside `Real.sqrt`. | `GENERALIZES` |
| Eqs. (3.24)--(3.25) (`new.tex:701--710`) | `Papers.arxiv_2405_06333.rhorhoMGrad`, `Papers.arxiv_2405_06333.hasGradientAt_rhorhoM`, `Papers.arxiv_2405_06333.dielectricIBCForce`, `Papers.arxiv_2405_06333.hasGradientAt_dielectricIBCEnergy`, `Papers.arxiv_2405_06333.dielectricFourierForce`, `Papers.arxiv_2405_06333.hasGradientAt_dielectricMainEnergy` | Source differentiates the truncated dielectric Fourier + IBC energy w.r.t. $\bm{r}_i$ for $L_x, L_y, L_z, \alpha > 0$; Lean proves `HasGradientAt` for arbitrary $H, \gamma_{\mathrm{top}}, \gamma_{\mathrm{bot}}, M, q, r, i$. | Proves $\nabla_{\bm{r}_i}\mathrm{Re}(\rho_{\bm{k}}\bar{\rho}_{\bm{k}}^M) = \mathrm{rhorhoMGrad}$ (exact parity split into $\bm{k}$ and $\widehat{\bm{k}}$) and $-\nabla_{\bm{r}_i}(U_{\mathrm{3D}}^M - U_{\mathrm{self}} + U_{\mathrm{IBC}}^M) = \bm{F}_{\mathrm{Fourier}}^{\mathrm{c}}(\bm{r}_i)$. | `HasGradientAt` on `EuclideanSpace ℝ (Fin 3)`, `reflectZ`, `dielectricStructureFactor`, `structureFactor`. | Termwise differentiation across $\sum_{\bm{k} \neq \bm{0}}$ justified via uniform bound `norm_rhorhoMGrad_le` and Gaussian lattice summability; self-energy derivative is $0$. | `FAITHFUL` |
| Eqs. (3.26)--(3.27) & Section 3.4 Variance (`new.tex:718--740, 763--764`) | `Papers.arxiv_2405_06333.dielectricRBEForceEstimator`, `Papers.arxiv_2405_06333.rhorhoMGrad_eq_decoupled`, `Papers.arxiv_2405_06333.rhorhoMGradLiteral56_ne_rhorhoMGrad`, `Papers.arxiv_2405_06333.thm_dielectric_rbe_unbiased_and_variance` | Source states decoupled gradient Eq. (3.27), estimator Eq. (3.26), and $\mathcal{O}(1/P)$ unbiased fluctuation properties (`new.tex:763--764`); Lean refutes swapped $\overline{Y_{\mathrm{even}}}$ / $\overline{Y_{\mathrm{odd}}}$ in Eq. (3.27) and proves repaired decoupling + exact mean/variance for $P \ge 1$ i.i.d. samples from `rbeWavevectorPMF`. | Proves exact $\mathcal{O}(M + N)$ decoupled formula for `rhorhoMGrad`, $\mathbb{E}[\bm{\Xi}_{\bm{F}, i}^{\mathrm{c}}] = 0$, and exact $\mathcal{O}(1/P)$ variance identity for `dielectricRBEFluctuation`. | `dielectricYOdd`, `dielectricYEven`, `dielectricRBEForceEstimator`, `dielectricRBEFluctuation`, `rbeWavevectorPMF`. | Counterexample `rhorhoMGradLiteral56_ne_rhorhoMGrad` satisfies `IsChargeNeutral`, `InOpenSlab H r`, `PairwiseDistinctMod2D`, and $(M + 1) H < L_z$. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Section 4 Benchmark Potentials & Metrics: Eqs. (4.1), (4.2), (4.3) (`new.tex:796--801, 822--825, 888--891`) | `Papers.arxiv_2405_06333.shiftedLennardJones_nonneg`, `Papers.arxiv_2405_06333.shiftedLennardJones_at_cutoff`, `Papers.arxiv_2405_06333.continuousOn_shiftedLennardJones`, `Papers.arxiv_2405_06333.wassersteinEDist_two_real_eq`, `Papers.arxiv_2405_06333.strongScalingEfficiency_properties` | Source defines $U_{\mathrm{LJ}}$ ($\varepsilon_{\mathrm{LJ}} \ge 0, \sigma > 0$), $W_2(\mathscr{P}_r, \mathscr{P}_p)$ on $\mathbb{R}$, and $\eta(N_{\mathrm{cpu}})$ ($N_{\min}, N_{\mathrm{cpu}} > 0, T_{\min} > 0$); Lean matches exact domain hypotheses. | Proves $U_{\mathrm{LJ}} \ge 0$, $U_{\mathrm{LJ}}(2^{1/6}\sigma) = 0$, continuity on $(0, \infty)$, coupling infimum + Bochner integral + Dirac transport identities for `TauCeti.wassersteinEDist 2`, and $\eta(N_{\min}) = 1$ + ideal linear scaling $\eta = 1$. | `shiftedLennardJones`, `TauCeti.wassersteinEDist`, `TauCeti.IsCoupling`, `strongScalingEfficiency`. | Reuses canonical `TauCeti.wassersteinEDist 2` and `TauCeti.IsCoupling` directly rather than defining a duplicate Wasserstein carrier. | `FAITHFUL` |
| Appendix A, Eqs. (A.1)--(A.8) (`new.tex:991--1030`) | `Papers.arxiv_2405_06333.trapezoidalTargetIntegral_eq_erfc`, `Papers.arxiv_2405_06333.tendsto_trapezoidalRemainder_atTop`, `Papers.arxiv_2405_06333.trapezoidalLimitRemainder_eq`, `Papers.arxiv_2405_06333.trapezoidalErrTerm_eq_and_norm_le`, `Papers.arxiv_2405_06333.norm_trapezoidalErrTerm_le`, `Papers.arxiv_2405_06333.trapezoidalErrTerm_isBigO` | Source assumes $a > 0$ (for residue pole $\pm\mathsf{i} a$ and Eq. (A.5)), $b \in \mathbb{R}$, step size $\xi > 0$, and asymptotic regime $\pi/\xi - \lvert b\rvert / 2 > a$; Lean takes `(ha : 0 < a) (hξ : 0 < ξ)` and $a < \pi / \xi - \lvert b\rvert / 2$. | Proves $E_{M,\xi} \to E_{\infty,\xi}$ as $M \to \infty$, exact decomposition $E_{\infty,\xi} = \frac{\pi}{a}\frac{e^{-ab} + e^{ab}}{1 - e^{2\pi a/\xi}} + E_{\mathrm{err}}$, explicit upper bound on $\lvert E_{\mathrm{err}}\rvert$, and `IsBigO` rate $\mathcal{O}(e^{-(\pi/\xi - \lvert b\rvert/2)^2})$ as $\xi \to 0^+$. | `trapezoidalTargetIntegral`, `trapezoidalApproxSum`, `trapezoidalRemainder`, `trapezoidalLimitRemainder`, `trapezoidalResidueTerm`, `trapezoidalErrTerm`. | Guards $a > 0$ and $\xi > 0$ so $1 - e^{2\pi a/\xi} < 0$; when $\pi/\xi > \lvert b\rvert / 2$, $\mathrm{sign}(\pi/\xi - \lvert b\rvert/2)\lvert\pi/\xi - \lvert b\rvert/2\rvert^2 = (\pi/\xi - \lvert b\rvert/2)^2$. | `FAITHFUL` |

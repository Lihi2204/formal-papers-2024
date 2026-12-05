# Bounds on Unstable Spectrum for Dispersive Hamiltonian PDEs (`arXiv:2410.19113v1`)

## Formalization Notes

The notes below record mathematical inaccuracies and missing hypotheses identified in the compiled source `main.tex` (`arXiv:2410.19113v1`, Jared C. Bronski, Vera Mikyoung Hur, and Sarah E. Simpson, *"Bounds on unstable spectrum for dispersive Hamiltonian PDEs"*), together with the formal counterexamples and amended theorems committed in `Papers/arxiv-2410.19113/`.

---

### 1. Section 2, Corollary `cor: General disjoint disc condition` & eqs. `(2.7)`–`(2.8)` (lines 227–266)

#### Source Statement
In Section 2, Corollary `cor: General disjoint disc condition` assumes $\omega'(k), \omega''(k), \omega'''(k) \ge 0$ for all $k \in \mathbb{R}$, writes the midpoint Jensen bound on an interval of length $2\pi / T$ without the interval-width factor $2\pi / T$:
$$\int_{\frac{2\pi}{T}(k+\mu)}^{\frac{2\pi}{T}(k+\mu+1)} (\omega'(\kappa) + c)\,d\kappa \ge \omega'\!\left(\frac{2\pi}{T}(k + \tfrac{1}{2} + \mu)\right) + c,$$
and states the power-law threshold `(2.8)`:
$$k^* = \left(\frac{T}{2\pi}\right)^{\frac{d-1}{d-2}} \left(\frac{2\|\widehat{Q}\|_1 + \max(-c, 0)}{d}\right)^{\frac{1}{d-2}}$$
for $|k| > k^*$ and $\mu \in (-1/2, 1/2]$.

#### Note
1. **Omitted period width $2\pi / T$**: For a convex function $f$ on $[a, b]$ with $b - a = 2\pi / T$, Jensen's inequality gives $\int_a^b f(\kappa)\,d\kappa \ge (b - a)\, f\!\left(\frac{a+b}{2}\right) = \frac{2\pi}{T} f\!\left(\frac{a+b}{2}\right)$, not $f\!\left(\frac{a+b}{2}\right)$. Omitting $2\pi / T$ underestimates the threshold $k^*$ by a factor of $(T / (2\pi))^{1/(d-2)}$ whenever $T > 2\pi$ (note that `(2.8)` in `main.tex` already writes the exponent $(d-1)/(d-2)$, even though the proof's Jensen step omitted the factor $2\pi / T$).
2. **Global convexity vs. odd dispersion**: Because $\omega(-k) = -\omega(k)$ is odd, $\omega''(-k) = -\omega''(k)$, so $\omega''$ cannot be nonnegative on all of $\mathbb{R}$ unless $\omega'' \equiv 0$; convexity holds on $[0, \infty)$ (and concavity on $(-\infty, 0]$).
3. **Floquet straddling and Krein fold margins**: On the interval $[\xi_k, \xi_{k+1}]$ with midpoint $\xi_{k+1/2} = \frac{2\pi}{T}(k + \frac{1}{2} + \mu)$, the sum of disk radii is $\frac{2\pi}{T}(|k + \mu| + |k + 1 + \mu|)\|\widehat{Q}\|_1 \le 2\xi_{k+1/2}\|\widehat{Q}\|_1 + \frac{2\pi}{T}\|\widehat{Q}\|_1$ (with strict excess $\frac{2\pi}{T}\|\widehat{Q}\|_1$ when $k + \mu < 0 < k + 1 + \mu$), and when $c < 0$ non-adjacent disks $D_k(\mu)$ and $D_{-k}(\mu)$ can overlap unless $|k|$ clears the fold radius where $|\omega(\xi_k) + c\xi_k|$ exceeds the interior disk bounds.

#### Formal Counterexample and Repair
- **Counterexample** (`counterexample_unscaled_corollary23_part1` in `Papers/arxiv-2410.19113/AsymptoticDisjointness.lean`): For $\omega(\xi) = \xi^3$, $c = 1/100$, $T = 20\pi$, $\mu = 0$, $k^* = 1$, and $\|\widehat{Q}\|_1 = 3/20$ (realized by the zero-mean cosine potential $Q = \text{cosineHarmonicPotential}(20\pi, 1, 3/40)$), the unscaled inequality $2\kappa \|\widehat{Q}\|_1 < \omega'(\kappa) + c = 3\kappa^2 + \frac{1}{100}$ holds for every $\kappa \ge \frac{2\pi k^*}{T} = \frac{1}{10}$ (since $3\kappa^2 - \frac{3}{10}\kappa + \frac{1}{100} = 3(\kappa - \frac{1}{20})^2 + \frac{1}{400} > 0$), yet $0 \in D_2(0) \cap D_0(0)$ (with $|2| \ge k^* + 1$) because $D_2(0)$ has center $i\left((1/5)^3 + \frac{1}{100}\cdot\frac{1}{5}\right) = \frac{1}{100} i$ and radius $2\cdot\frac{2\pi}{20\pi}\cdot\frac{3}{20} = \frac{3}{100} \ge \frac{1}{100}$, while $D_0(0) = \{0\}$.
- **Repair** (`mul_le_integral_midpoint_of_convexOn`, `disjoint_gershgorinDisk_of_convex_deriv`, `powerDispersionKStar`, and `disjoint_gershgorinDisk_powerDispersion` in `Papers/arxiv-2410.19113/AsymptoticDisjointness.lean`): Restores the factor $2\pi / T$, restricts convexity of $\omega'$ to $[0, \infty)$ with odd symmetry, and incorporates the $+1/2$ Floquet-straddling and fold-clearing margins in `powerDispersionKStar`.

---

### 2. Section 2, Theorem `Thm: General disjoint disc condition` (lines 196–207)

#### Source Statement
Theorem `Thm: General disjoint disc condition` states that if adjacent disks $D_k(\mu)$ and $D_{k+1}(\mu)$ are disjoint for all $k > k^*$ and all $k < k_*$, then every eigenvalue outside $\left(\bigcup_{k=0}^{k^*} D_k(\mu)\right) \cup \left(\bigcup_{k=k_*}^0 D_k(\mu)\right)$ must be purely imaginary.

#### Note
Disjointness of adjacent disks $D_k(\mu) \cap D_{k+1}(\mu) = \emptyset$ on the tails $k > k^*$ and $k < k_*$ ensures that the tail disks are mutually disjoint among themselves whenever the disk intervals are monotone on each tail, but does not by itself preclude a tail disk $D_k(\mu)$ ($k > k^*$ or $k < k_*$) from intersecting an interior disk $D_j(\mu)$ ($k_* \le j \le k^*$) if the dispersion curve $\omega(\xi) + c\xi$ bends back (for instance when $c < 0$ or for the Kawahara dispersion $\xi^5 - \alpha\xi^3$ with $\alpha > 0$).

#### Formal Counterexample and Repair
- **Counterexample** (`counterexample_theorem22_fold_overlap` in `Papers/arxiv-2410.19113/AsymptoticDisjointness.lean`): For $\omega(\xi) = \xi^3$, $c = -13$, $T = 2\pi$, $\mu = 0$, and the zero-mean cosine potential $Q = \text{cosineHarmonicPotential}(2\pi, 1, 1/2)$ (which has $\|\widehat{Q}\|_1 = 1$), setting $k^* = 2$ and $k_* = -2$ gives adjacent tail disk separation $D_k(0) \cap D_{k+1}(0) = \emptyset$ for every $k > 2$ (where $(k+1)^3 - 13(k+1) - (k^3 - 13k) = 3k^2 + 3k - 12 > 2k + 1$) and every $k < -2$ (where $3k^2 + 3k - 12 > -2k - 1$), yet the interior disk $D_{-2}(0) = \overline{B}(18i, 2)$ ($-2 \in [-2, 2]$) and the upper-tail disk $D_4(0) = \overline{B}(12i, 4)$ ($4 > 2$) overlap at $16i \in D_{-2}(0) \cap D_4(0)$.
- **Repair** (`disjoint_generalGershgorinDisk_of_tail_ordered` in `Papers/arxiv-2410.19113/AsymptoticDisjointness.lean` and `tail_disjoint_unstable_count_and_jordan_bound` in `Papers/arxiv-2410.19113/DispersivePDEApplications.lean`): Explicitly adds the boundary separation hypothesis between the interior block $[k_*, k^*]$ and the first tail disks $k^* + 1$ and $k_* - 1$ (and verifies this separation unconditionally in `powerDispersionKStar`, `gKdVKStar`, `kawahara_asymptotic_disjoint`, and `bbm_asymptotic_disjoint`).

---

### 3. Section 3.1, Lemma `Lemma:KdVdisjointcondition`, eq. `(3.3)` (lines 298–301)

#### Source Statement
Lemma `Lemma:KdVdisjointcondition` asserts that for every $\mu \in (-1/2, 1/2]$, **all** gKdV Gershgorin disks $D_k(\mu)$ ($k \in \mathbb{Z}$) are mutually disjoint provided
$$\|\widehat{Q}\|_1^2 < 3 c \left(\frac{2\pi}{T}\right)^2.$$

#### Note
For $k \ge 0$ with $\mu \ge 0$, or $k \le -2$, or $k = -1$ with $\mu \le 0$, the adjacent wave numbers $k + \mu$ and $k + 1 + \mu$ have the same sign, so $|k + 1 + \mu| + |k + \mu| = 2|k + \frac{1}{2} + \mu|$ and the quadratic discriminant condition $\|\widehat{Q}\|_1^2 < 3c(2\pi/T)^2$ holds. However, when $k = -1$ and $\mu \in (0, 1/2]$ (or $k = 0$ and $\mu \in (-1/2, 0)$), the two wave numbers straddle $0$, giving $|k + 1 + \mu| + |k + \mu| = 1$ independent of $\mu$, so disjointness of $D_{-1}(\mu)$ and $D_0(\mu)$ requires
$$\|\widehat{Q}\|_1 < 3\left(\frac{2\pi}{T}\right)^2\!\left(k + \tfrac{1}{2} + \mu\right)^2 + c + \left(\frac{\pi}{T}\right)^2,$$
which at $\mu = 1/2$, $k = -1$ ($k + \frac{1}{2} + \mu = 0$) reduces to $\|\widehat{Q}\|_1 < c + (\pi/T)^2$.

#### Formal Counterexample and Repair
- **Counterexample** (`counterexample_gKdV_eq33_half` in `Papers/arxiv-2410.19113/PDEGershgorinCriteria.lean`): Taking $T = 2\pi$, $c = 1$, $\mu = 1/2$, and $\|\widehat{Q}\|_1 = 8/5$ gives $\|\widehat{Q}\|_1^2 = 64/25 < 3 = 3 c (2\pi / T)^2$, yet $0 \in D_{-1}(1/2) \cap D_0(1/2)$ because the centers $\pm \frac{5}{8} i$ lie at distance $5/8 \le 4/5 = \frac{1}{2}\|\widehat{Q}\|_1$ from $0$.
- **Repair** (`gKdV_periodic_all_disjoint`, `gKdV_floquet_all_disjoint` in `Papers/arxiv-2410.19113/PDEGershgorinCriteria.lean`, and `gKdV_all_eigenvalues_imag_periodic`, `gKdV_all_eigenvalues_imag_floquet` in `Papers/arxiv-2410.19113/DispersivePDEApplications.lean`): Proves global disjointness and imaginary-axis confinement under `(3.3)` alone for periodic boundary conditions ($\mu = 0$), and across all $\mu \in (-1/2, 1/2]$ under the sharp joint condition $\|\widehat{Q}\|_1^2 < 3c(2\pi/T)^2$ and $\|\widehat{Q}\|_1 < c + (\pi/T)^2$.

---

### 4. Section 3.2 Remark, Benjamin–Ono Overlap Ratio (lines 535–540)

#### Source Statement
In the Benjamin–Ono remark in Section 3.2, after substituting $\|\widehat{Q}\|_1$ into $T \|\widehat{Q}\|_1 / (4\pi) < 1$, the text writes
$$\frac{x}{1 - \sqrt{1 - x^2}} < 1, \qquad x = \frac{2\pi}{c T},$$
and remarks that this *"is impossible except potentially at one point where equality might hold."*

#### Mathematical Clarification
For every $x \in (0, 1)$, rationalizing the denominator yields
$$\frac{x}{1 - \sqrt{1 - x^2}} = \frac{1 + \sqrt{1 - x^2}}{x} > \frac{1}{x} > 1,$$
so strict inequality $> 1$ holds throughout $(0, 1)$ and equality is never attained on $(0, 1)$ (`one_lt_div_one_sub_sqrt_one_sub_sq` and `one_lt_benjaminOno_wienerNorm_div_four_pi` in `Papers/arxiv-2410.19113/FourierPotentials.lean`). Consequently, for every $c > 0$ and $T > 0$ with $2\pi < c T$, all sufficiently large adjacent Benjamin–Ono Gershgorin disks strictly overlap (`benjaminOno_disks_overlap_eventually` in `Papers/arxiv-2410.19113/PDEGershgorinCriteria.lean`).

---

### 5. Section 3.3, Equation `(3.11)` Strict vs. Closed Disk Boundary (lines 571–574)

#### Source Statement
In Section 3.3, display `(3.11)` writes the BBM Gershgorin disks using a strict inequality $<$, whereas display `(2.3)` defines Gershgorin disks as closed disks ($\le$).

#### Mathematical Clarification
When $Q = 0$ (or at the zero mode $k = 0, \mu = 0$), the unperturbed eigenvalue $\frac{2\pi i c (k + \mu)}{T}$ lies at distance $0$ from the disk center with radius $0$, so a strict inequality $<$ would yield an empty disk. Accordingly, `bbmGershgorinDisk` (`Papers/arxiv-2410.19113/QuasiperiodicOperator.lean`) uses `Metric.closedBall` ($\le$), matching `(2.3)`.

## Source & Attribution

- **Title**: *Bounds on unstable spectrum for dispersive Hamiltonian PDEs*
- **Author(s)**: Jared C Bronski, Vera Mikyoung Hur, Sarah E Simpson (Jared C. Bronski, Vera Mikyoung Hur, Sarah E. Simpson)
- **Copyright**: Copyright © 2024 Jared C Bronski, Vera Mikyoung Hur, Sarah E Simpson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19113 (`arXiv:2410.19113v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Jared C. Bronski, Vera Mikyoung Hur, and Sarah E. Simpson, *"Bounds on unstable spectrum for dispersive Hamiltonian PDEs"* (`arXiv:2410.19113v1`, compiled source `main.tex` lines 1–676), in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations reside in `namespace Papers.arxiv_2410_19113` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`AddCircle.HasAbsSummableFourier`, `AddCircle.wienerNorm`, `Lp ℂ 2 (AddCircle.haarAddCircle (T := T))`, `LinearPMap`, `LinearPMap.IsSpectralCycle`, `LinearPMap.IsIsolatedSpectralPoint`, `LinearPMap.IsSimpleSpectralPole`, `LinearPMap.rieszProjection`, `LinearPMap.pointRieszProjection`).

**Scope boundary**: The numerical spectral plots and Newton-continuation diagrams for specific Jacobi elliptic traveling waves (`cn`/`dn` potentials in Figures 1–3 of Sections 3.1–3.3) are numerical illustrations and are not formalized; every analytical theorem, corollary, lemma, remark, norm equality, strip bound, Jordan-block bound, and counterexample in `arXiv:2410.19113v1` is formalized and verified.

## Module Map

| Module | Role |
|:--- |:--- |
| `Papers/arxiv-2410.19113.lean` | Public root umbrella re-exporting all eight submodules |
| `Papers/arxiv-2410.19113/FourierPotentials.lean` | Wiener $\ell^1$ vs. $L^\infty$ bounds, fixed/alternating-sign norm equalities, cosine harmonics, and Benjamin–Ono traveling-wave Fourier coefficients and Wiener norms |
| `Papers/arxiv-2410.19113/QuasiperiodicOperator.lean` | Circle $L^2$ carrier, Floquet–Bloch wavenumbers and waves, unbounded modal operators, Gershgorin disk localization (`Theorem 2.1 Part 1`), reflection isolation, and Floquet conjugation symmetry |
| `Papers/arxiv-2410.19113/CompactResolventSymmetry.lean` | Dispersive relative compactness, Birman–Schwinger resolvent factorization, closedness, discrete pure-point spectrum, joint norm continuity of `(τ, z) ↦ R(z, A_τ)`, and full Hamiltonian quartet symmetry |
| `Papers/arxiv-2410.19113/AsymptoticDisjointness.lean` | Imaginary-axis disk separation, ordered tail disjointness (`Theorem 2.2`), midpoint Jensen inequalities, repaired convex-derivative criteria, unscaled-threshold counterexample, and power-law thresholds (`Corollary 2.3`) |
| `Papers/arxiv-2410.19113/PDEGershgorinCriteria.lean` | Disk separation and overlap criteria for gKdV (`Lemma 3.1`), Kawahara (`Lemma 3.2`), Benjamin–Ono (`Section 3.2`), and BBM (`Lemma 3.3`), plus the `μ = 1/2` gKdV counterexample |
| `Papers/arxiv-2410.19113/GershgorinMultiplicity.lean` | Local finiteness of Gershgorin disks, isolating contour cycles, Kato two-projection homotopy rank invariance (`Theorem 2.1 Part 2`), and single-disk simple-pole uniqueness (`Theorem 2.1 Part 3`) |
| `Papers/arxiv-2410.19113/ClusterSymmetryBounds.lean` | Birman–Schwinger adjoint anti-linear intertwining (`finrank` equality at `z` and `-conj z`), cluster algebraic multiplicity bounds, odd-cluster imaginary-eigenvalue parity, and concrete `[Nontrivial]` witness |
| `Papers/arxiv-2410.19113/DispersivePDEApplications.lean` | End-to-end PDE spectral theorems: single-disk imaginary confinement, tail-disjoint unstable mode bounds (`≤ 2 k*`), Section 4 Jordan-block (`≤ 2 k* + 1`) and gKdV imaginary-strip (`O(‖Q̂‖₁³)`) bounds, monotone superlinear group-velocity stability, and gKdV/Kawahara/Benjamin–Ono/BBM applications |

## Paper-to-Lean Correspondence

| Paper Location (`arXiv:2410.19113v1`) | Lean 4 Declaration(s) |
|:--- |:--- |
| Section 1, eq. `(1.1)` & quartet symmetry (`λ, -λ, conj λ, -conj λ`) | `hasModalEigenvalue_neg_conj_iff`, `hasModalEigenvalue_quartet_zero_floquet`, `hasModalEigenvalue_quartet_half_floquet`, `quartet_of_exists_floquet_hasModalEigenvalue` |
| Section 1, isolation near `iℝ` (`\|λ - iα\| < ε`, `\|λ - λ'\| > 2ε` ⇒ `λ ∈ iℝ`) | `re_eq_zero_of_isolated_near_imag`, `re_eq_zero_of_isolated_near_imag_strict`, `re_eq_zero_of_unique_in_neg_conj_symm` |
| Section 2, eqs. `(2.1)`–`(2.5)` & Theorem 2.1 Part 1 (disk localization) | `generalGershgorinDisk`, `gershgorinDisk`, `mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue`, `mem_iUnion_gershgorinDisk_reduced_of_hasModalEigenvalue` |
| Section 2, Theorem 2.1 Parts 2–3 (cluster multiplicity `n` & single-disk simple pole on `iℝ`) | `finrank_range_rieszProjection_eq_card_of_centers_disjoint`, `finrank_range_rieszProjection_eq_card_of_strictMono`, `existsUnique_eigenvalue_in_disjoint_generalGershgorinDisk`, `isSimpleSpectralPole_in_disjoint_generalGershgorinDisk`, `re_eq_zero_of_disjoint_generalGershgorinDisk` |
| Section 2, Theorem 2.2 & eq. `(2.6)` (tail-disjoint condition & imaginary confinement) | `disjoint_gershgorinDisk_succ_of_lt`, `disjoint_generalGershgorinDisk_of_tail_ordered`, `tail_disjoint_unstable_count_and_jordan_bound` |
| Section 2, Remark (monotone superlinear group velocity stability) | `monotone_superlinear_group_velocity_all_imag` |
| Section 2, Corollary 2.3 & eqs. `(2.7)`–`(2.12)` (convex derivative, power-law `d > 2`, count `≤ 2 k*`) | `mul_le_integral_midpoint_of_convexOn`, `disjoint_gershgorinDisk_of_convex_deriv`, `powerDispersionKStar`, `disjoint_gershgorinDisk_powerDispersion`, `powerDispersion_re_eq_zero_and_count` |
| Section 3.1, Lemma 3.1 & eqs. `(3.1)`–`(3.4)` (gKdV thresholds & global disjointness) | `gKdVKStar`, `disjoint_gershgorinDisk_gKdV`, `gKdV_periodic_all_disjoint`, `gKdV_floquet_all_disjoint`, `gKdV_asymptotic_eigenvalues_imag_and_count`, `gKdV_all_eigenvalues_imag_periodic`, `gKdV_all_eigenvalues_imag_floquet` |
| Section 3.2, Lemma 3.2 & eqs. `(3.8)`–`(3.9)` (Kawahara asymptotic stability) | `kawahara_disjoint_succ_of_lt`, `kawahara_asymptotic_disjoint`, `kawahara_asymptotic_eigenvalues_imag` |
| Section 3.2 Remark, eqs. `(3.10)`–`(3.12)` (Benjamin–Ono periodic traveling wave & disk overlap) | `benjaminOnoPotential`, `fourierCoeff_benjaminOnoPotential`, `wienerNorm_benjaminOnoPotential`, `one_lt_benjaminOno_wienerNorm_div_four_pi`, `benjaminOno_disks_overlap_eventually`, `benjaminOno_travelingWave_localization_and_overlap` |
| Section 3.3, Lemma 3.3 & eqs. `(3.10)`–`(3.13)` (BBM localization & stability) | `bbmGershgorinDisk`, `bbmOperator`, `mem_iUnion_bbmGershgorinDisk_of_hasModalEigenvalue`, `bbm_all_disjoint_of_lt`, `bbm_disjoint_succ_of_gt`, `bbm_disjoint_succ_of_lt`, `bbm_asymptotic_disjoint`, `bbm_all_eigenvalues_imag_of_lt`, `bbm_asymptotic_eigenvalues_imag` |
| Section 4, eqs. `(4.1)`–`(4.2)` & Jordan block bound (`‖Q‖_∞ ≤ ‖Q̂‖_1`, strip `O(‖Q̂‖_1³)`, `N ≤ 2 k* + 1`) | `norm_le_wienerNorm`, `norm_eq_wienerNorm_of_fourierCoeff_nonneg`, `norm_eq_wienerNorm_of_fourierCoeff_nonpos`, `norm_eq_wienerNorm_of_fourierCoeff_alternating`, `gKdV_off_imag_im_bound`, `tail_disjoint_unstable_count_and_jordan_bound` |

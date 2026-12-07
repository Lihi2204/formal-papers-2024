# Beurling Density Theorems for Sampling and Interpolation on the Flat Cylinder

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luís Daniel Abreu, Franz Luef, and Mohammed Ziyat, *"Beurling density
theorems for sampling and interpolation on the flat cylinder"*, `arXiv:2412.21094v2`.

## Source & Attribution

- **Title**: *Beurling density theorems for sampling and interpolation on the flat cylinder*
- **Author(s)**: Luis Daniel Abreu, Franz Luef, Mohammed Ziyat
- **Copyright**: Copyright © 2024–2026 Luis Daniel Abreu, Franz Luef, Mohammed Ziyat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.21094 (`arXiv:2412.21094`, formalized from version `arXiv:2412.21094v2`, `Manuscript_Quasi_Tori.tex`); DOI: https://doi.org/10.1016/j.bulsci.2026.103892; Bulletin des Sciences Mathématiques
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Scope (`arXiv:2412.21094v2`)**: Covers the full analytical and spectral development of Sections 1–4 of `Manuscript_Quasi_Tori.tex` (`L56`–`L1755`):
  - Quasi-periodic spaces $L^2_\nu(0, 1)$, Gabor periodization $\Sigma_\nu$, Jacobi theta representations (`jacobiThetaChar`), and cylindrical Bargmann–Fock spaces $\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})$ and $\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})$ with reproducing kernel bounds and unitary isomorphism $\mathcal{B}^\alpha$.
  - Fundamental strip geometry $\Lambda(\mathbb{Z}) = [0, 1) \times \mathbb{R}$, cylindrical separation, bounded strip counts / finite unions of separated sets (including exact equivalence with the weighted $\ell^2$ Bessel upper inequality), and lower/upper Beurling densities $D^-(Z)$, $D^+(Z)$.
  - Sampling definitions (Section 2.2, `Definition 1`) and optimal constants ($M_2^-$, $M_2^+$, $M_\infty$), Weyl invariance, sampling necessity (Section 3.1, `Lemmas 1–4`, `Proposition 1`, `Theorem 3`, `Theorem 4`), cylindrical Weierstrass products (`cylinderWeierstrassProd`, twisted `cylinderWeierstrassQuasiProd` for general $\nu \in \mathbb{R}$) and Lagrange sampling series (Section 3.2, `Lemma 5`, `Corollary 3`), and sampling sufficiency (`Theorem 5`).
  - Interpolation definitions (Section 2.2, `Definition 2`) and optimal constant ($N_2$), interpolation sufficiency via Lagrange-type interpolation series (Section 4, `Theorem 6`), separation (`Lemma 6`) and weak-limit lower semicontinuity stability (`Lemma 7`), repaired division/insertion estimates (`Lemmas 8–9`), and sharp interpolation necessity (`Theorem 7`).
  - Sharpness and statement discrepancies at the Nyquist threshold $\alpha / \pi$, in the untwisted product / Corollary 3 (`L1064`–`L1072`, `L1251`–`L1262`), and in Section 4 (`Lemmas 8–11`) are documented with compiling Lean counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map & Source Correspondence

| Module | Sections / Labels (`Manuscript_Quasi_Tori.tex`, `arXiv:2412.21094v2`) | Main Formalized Content |
| :--- | :--- | :--- |
| [QuasiPeriodicL2.lean](Papers/arxiv_2412_21094/QuasiPeriodicL2.lean) | §1.3 (quasi-periodicity, STFT pairing, theta-Gabor system) | $L^2_\nu(0, 1)$, exponential basis, $\Sigma_\nu$ from $W(L^\infty, \ell^1)$ and $S_0(\mathbb{R})$, `jacobiThetaChar`, `thetaGaborFamily` |
| [CylinderFock.lean](Papers/arxiv_2412_21094/CylinderFock.lean) | §2.1 (Eq. (1.1)) | `CylinderFockSpace`, reproducing kernel `cylinderFockKernel`, `MemCylinderFockInf`, Montel compactness, Weyl shifts |
| [CylinderBargmann.lean](Papers/arxiv_2412_21094/CylinderBargmann.lean) | §§1.1, 1.3 (Bargmann transform, frame duality) | Unitary $\mathcal{B}^\alpha$, kernel weight bounds, frame/sampling and Riesz/interpolation dualities |
| [StripGeometry.lean](Papers/arxiv_2412_21094/StripGeometry.lean) | §2.3 (fundamental strip, strip rectangles) | `cylinderStrip`, `stripRect`, `reduceStrip`, `IsCylinderSeparated`, `HasBoundedStripCounts` |
| [BeurlingDensity.lean](Papers/arxiv_2412_21094/BeurlingDensity.lean) | §§2.3, 3.2, 4 | `cylinderLowerBeurlingDensity`, `cylinderUpperBeurlingDensity`, vertical lattices, Beurling sub-/supersequences |
| [SamplingDefinitions.lean](Papers/arxiv_2412_21094/SamplingDefinitions.lean) | §§2.2, 3.1 (`L513`–`L533`, Definition 1, Lemma 3) | `IsCylinderFockInfSamplingSet`, `IsCylinderFockSamplingSet`, Definition 1 optimal constants ($M_2^-$, $M_2^+$, $M_\infty$), Weyl invariance, oscillation bound, Lemma 3 |
| [WeakLimits.lean](Papers/arxiv_2412_21094/WeakLimits.lean) | §3.1 (Lemma 1, Lemma 2) | Bounded strip counts from sampling, cylindrical weak convergence, Lemma 1 (`HasCylinderLowerSamplingConst` and $M_2^-$ liminf), Lemma 2 (sufficiency) |
| [SamplingInfApprox.lean](Papers/arxiv_2412_21094/SamplingInfApprox.lean) | §3.1 (`L758`–`L820`) | Cesàro finite-mode approximation, Lemma 2 (converse) |
| [SamplingInfNecessity.lean](Papers/arxiv_2412_21094/SamplingInfNecessity.lean) | §3.1 (Lemma 4, Theorem 4) | Lemma 4 (`α - ε` downward openness), Theorem 4 (`D⁻(Z) ≥ α/π`) |
| [SamplingNecessity.lean](Papers/arxiv_2412_21094/SamplingNecessity.lean) | §3.1 (Proposition 1, Theorem 3) | Proposition 1, sharp Theorem 3, critical-lattice counterexamples (`not_lemma4_add_epsilon`, `not_theorem3_strict_gt`, `not_theorem4_strict_gt`) |
| [WeierstrassProduct.lean](Papers/arxiv_2412_21094/WeierstrassProduct.lean) | §3.2 (`L1063`–`L1100`) | Cylindrical Weierstrass products `cylinderWeierstrassProd` and twisted `cylinderWeierstrassQuasiProd`, entireness, quasi-periodicity, zero locus, `not_isCylinderQuasiPeriodic_cylinderWeierstrassProd_of_not_int` |
| [WeierstrassEstimates.lean](Papers/arxiv_2412_21094/WeierstrassEstimates.lean) | §3.2 (Lemma 5) | Lemma 5 upper growth and separation-distance lower estimates |
| [LagrangeResidues.lean](Papers/arxiv_2412_21094/LagrangeResidues.lean) | §3.2 (`L1210`–`L1250`) | Contour residue calculations for cylindrical Lagrange coefficients (`cylinderWeierstrassLagrangeTerm`, general-$\nu$ `cylinderWeierstrassQuasiLagrangeTerm`) |
| [LagrangeSampling.lean](Papers/arxiv_2412_21094/LagrangeSampling.lean) | §3.2 (`L1251`–`L1262`, Corollary 3) | Corollary 3 general-$\nu$ Lagrange sampling series (`cylinderWeierstrass_sampling_series`) and counterexample `not_corollary3_unmodified_of_not_int` |
| [SamplingSufficiency.lean](Papers/arxiv_2412_21094/SamplingSufficiency.lean) | §3.2 (Theorem 5) | Theorem 5 (`D⁻(Z) > α/π` implies sampling) |
| [InterpolationSufficiency.lean](Papers/arxiv_2412_21094/InterpolationSufficiency.lean) | §§2.2, 4 (`L544`–`L561`, `L1329`–`L1417`, Definition 2, Theorem 6) | Definition 2 optimal constant `cylinderInterpolatingConst` ($N_2$), Weyl invariance, Theorem 6 (`D⁺(Z) < α/π` implies interpolation) |
| [InterpolationStability.lean](Papers/arxiv_2412_21094/InterpolationStability.lean) | §4 (`L1423`–`L1448`, Lemma 6, Lemma 7) | Lemma 6 (periodic separation), Lemma 7 ($N_2$ weak-limit lower semicontinuity), `cylinderInterpDist` |
| [InterpolationLowerBound.lean](Papers/arxiv_2412_21094/InterpolationLowerBound.lean) | §4 (Lemma 8) | Repaired Lemma 8 division positivity on finite and subcritical interpolating sets |
| [InterpolationInsertion.lean](Papers/arxiv_2412_21094/InterpolationInsertion.lean) | §4 (`L1464`–`L1474`, Lemma 9) | Repaired Lemma 9 (`N₂(Z ∪ {z₀}) ≤ (1 + 2 C(α) N₂(Z)) / ϱ₂(z₀, Z)`) and `α = 500` counterexample `not_lemma9_unweighted_const_two` |
| [InterpolationNecessity.lean](Papers/arxiv_2412_21094/InterpolationNecessity.lean) | §4 (`L1539`–`L1605`, Theorem 7) | Sharp Theorem 7 (`IsCylinderSeparated Z ∧ D⁺(Z) ≤ α/π`) |
| [CriticalLattice.lean](Papers/arxiv_2412_21094/CriticalLattice.lean) | §§2.2, 4 | Critical lattice Riesz basis, interpolation/uniqueness, `not_lemma8_*`, `not_theorem7_strict_upperBeurlingDensity` |
| [InterpolationErrata.lean](Papers/arxiv_2412_21094/InterpolationErrata.lean) | §4 (`L1476`–`L1537`, Lemma 10, Lemma 11) | Punctured critical-lattice counterexamples to Lemmas 10–11 |
| [MainTheorems.lean](Papers/arxiv_2412_21094/MainTheorems.lean) | §§1–2 (Theorem 1, Theorem 2, Corollaries 1–2) | Bessel upper equivalence, Theorems 1–2, Corollaries 1–2, counterexamples, and intended-domain witnesses |
| [arxiv-2412.21094.lean](Papers/arxiv_2412_21094/) | Full paper umbrella | Public export of all paper modules |

## Formalization Notes

This file documents mathematical statement discrepancies found in the compiled text of Luís
Daniel Abreu, Franz Luef, and Mohammed Ziyat, *"Beurling density theorems for sampling and
interpolation on the flat cylinder"*, `arXiv:2412.21094v2`
(`Manuscript_Quasi_Tori.tex`, `L56`–`L1755`), together with
the compiling Lean 4 counterexamples (on canonical carriers satisfying every standing assumption
of the paper) and the sharp repaired theorems proved in `Papers/arxiv-2412.21094/`.

### 1. Critical-Density Thresholds (`D = α / π`) in Theorems 1–4, Theorem 7, and Corollaries 1–2

- **Compiled source locations (`arXiv:2412.21094v2`)**:
  - Theorem 1 (`L592`–`L597`) and summary paragraph (`L628`–`L632`)
  - Theorem 2 (`L599`–`L603`)
  - Corollaries 1–2 (`L609`–`L626`)
  - Theorem 3 (`L668`–`L673`, `L1028`–`L1042`) and Theorem 4 (`L677`–`L682`, `L858`–`L983`)
  - Theorem 7 (`L1539`–`L1543`)
- **Discrepancy**: The necessary directions of the density theorems state strict inequalities
  $D^-(Z') > \alpha / \pi$ (sampling) and $D^+(Z) < \alpha / \pi$ (interpolation), and state
  `↔` characterizations using those strict inequalities. At criticality $\alpha = \pi$, $\nu = 0$
  on the canonical vertical lattice $Z_0 = \{i k : k \in \mathbb{Z}\}$ (`vertStripLattice 0 1`),
  `thetaGaborFamily 0 Z₀` is a Riesz basis of `QuasiPeriodicL2 0` (so $Z_0$ is simultaneously a
  sampling set and an interpolating set for `CylinderFockSpace Real.pi 0`), while $D^-(Z_0) =
  D^+(Z_0) = 1 = \pi / \pi$. Moreover, neither non-strict inequality ($D^-(Z) \ge \alpha / \pi$
  nor $D^+(Z) \le \alpha / \pi$) is sufficient on its own: removing $\{0\}$ leaves $D^- = 1$ yet
  destroys sampling, while inserting $1/2$ preserves separation and $D^+ = 1$ yet destroys
  interpolation. Separately, the summary sentence in `L628`–`L632` omits the requirement that $Z$
  be a finite union of separated sets alongside containing $Z' \subseteq Z$ with
  $D^-(Z') > \alpha / \pi$.
- **Lean counterexamples**:
  - `critical_lattice_isCylinderFockSamplingSet`, `not_theorem3_strict_gt`,
    `not_theorem4_strict_gt` (`SamplingNecessity.lean`)
  - `criticalLattice_isRieszBasis_thetaGabor`, `criticalLattice_isCylinderFockInterpolatingSet`,
    `not_theorem7_strict_upperBeurlingDensity` (`CriticalLattice.lean`)
  - `not_mainSampling_strict_iff`, `not_mainSampling_nonStrict_iff`,
    `not_sampling_of_omitted_finite_union`, `not_mainInterpolation_strict_iff`,
    `not_mainInterpolation_nonStrict_iff`, `not_corollary1_strict_iff`,
    `not_corollary2_strict_iff` (`MainTheorems.lean`)
- **Sharp repaired theorems**:
  - `IsCylinderFockInfSamplingSet.lowerBeurlingDensity_ge` and `.exists_separated_lowerBeurlingDensity_ge` (`SamplingInfNecessity.lean`)
  - `IsCylinderFockSamplingSet.lowerBeurlingDensity_ge` and `.exists_separated_lowerBeurlingDensity_ge` (`SamplingNecessity.lean`)
  - `IsCylinderFockInterpolatingSet.isCylinderSeparated_and_upperBeurlingDensity_le` (`InterpolationNecessity.lean`)
  - `mainSampling_sufficient`, `mainSampling_necessary`, `mainInterpolation_sufficient`,
    `mainInterpolation_necessary`, `corollary1_thetaGabor_frame_sufficient`,
    `corollary1_thetaGabor_frame_necessary`, `corollary2_thetaGabor_rieszSequence_sufficient`,
    `corollary2_thetaGabor_rieszSequence_necessary` (`MainTheorems.lean`)

### 2. Upward Parameter Openness in Lemma 4 (`L844`–`L848`)

- **Compiled source location (`arXiv:2412.21094v2`)**: Lemma 4 (`L844`–`L856`).
- **Discrepancy**: Lemma 4 asserts that if $Z$ is a sampling set for
  $\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})$, then it remains a sampling set for
  $\mathcal{F}_{\infty,\nu}^{\alpha \pm \varepsilon}(\mathbb{C}/\mathbb{Z})$ for sufficiently
  small $\varepsilon > 0$. While downward openness ($\alpha - \varepsilon$) holds, upward
  openness ($\alpha + \varepsilon$) fails at $Z_0 = \text{vertStripLattice } 0\; 1$, $\alpha = \pi$,
  $\nu = 0$, because $D^-(Z_0) = 1 < (\pi + \varepsilon)/\pi$ for every $\varepsilon > 0$.
- **Lean counterexamples**: `not_isCylinderFockInfSamplingSet_add_pi_critical_lattice`,
  `not_lemma4_add_epsilon` (`SamplingNecessity.lean`).
- **Sharp repaired theorem**: `IsCylinderFockInfSamplingSet.exists_sub_epsilon`
  (`SamplingInfNecessity.lean`, downward $\alpha - \varepsilon$ openness).

### 3. Overview Inequality Typo and Corollary 1 Explicit Theta Formula (`L337`, `L614`)

- **Compiled source locations (`arXiv:2412.21094v2`)**:
  - Section 1.1 overview (`L336`–`L338`): prints `D⁺(Z) > 1` for Riesz basic sequences (where
    Corollary 2 at `L625` states `D⁺(Z) < 1`).
  - Corollary 1 display (`L614`): prints `\{e^{2i\pi z_2 t} \theta_{\nu - z_2, z_1}(-t, i)\}`,
    omitting the normalization factor $2^{1/4}$ from $g_0(t) = 2^{1/4} e^{-\pi t^2}$ (`L611`) and
    reversing the characteristic sign (`z_2 - \nu` vs `\nu - z_2`; compare `L284`).
- **Lean counterexamples**: `not_overview_rieszSequence_gt_one` (at `vertStripLattice 0 2`,
  $D^+ = 1/2$) and `not_corollary1_unweighted_theta_display` (at $\nu = 0$, $z = 0$) in
  `MainTheorems.lean`.
- **Repaired statements**: `corollary2_thetaGabor_rieszSequence_sufficient` (`MainTheorems.lean`)
  and `coeFn_thetaGaborFamily` (`QuasiPeriodicL2.lean`).

### 4. Interpolation Lemma 8 (`L1449`–`L1462`)

- **Compiled source location (`arXiv:2412.21094v2`)**: Lemma 8 (`L1449`–`L1462`).
- **Discrepancy**: Lemma 8 states unconditionally that every interpolating set $Z$ for
  $\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})$ fails to be a uniqueness set and satisfies
  $\varrho_2(z_0, Z) > 0$ for $z_0 \notin Z$. At $\alpha = \pi$, $\nu = 0$,
  $Z_0 = \text{vertStripLattice } 0\; 1$ is interpolating (`thetaGaborFamily` is a Riesz basis)
  yet IS a uniqueness set, so $\varrho_2(1/2, Z_0) = 0$. (Additionally, the proof's division by a
  power of $e^{2i\pi z} - e^{2i\pi z_0}$ preserves membership in
  $\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})$ under $z_0 \notin Z + \mathbb{Z}$, which
  follows from $z_0 \notin Z$ once $z_0 \in \Lambda(\mathbb{Z})$.)
- **Lean counterexamples**: `criticalLattice_eq_zero_of_eq_zero_on`,
  `not_lemma8_uniqueness_at_criticalLattice`, `not_lemma8_interpDist_pos_at_criticalLattice`
  (`CriticalLattice.lean`).
- **Repaired statements**: `cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on`,
  `cylinderInterpDist_pos_of_finite`, `cylinderInterpDist_pos_of_insert_interpolating`, and
  `cylinderInterpDist_pos_of_upperBeurlingDensity_lt` (`InterpolationLowerBound.lean`).

### 5. Interpolation Lemma 9 (`L1464`–`L1470`)

- **Compiled source location (`arXiv:2412.21094v2`)**: Lemma 9 (`L1464`–`L1470`).
- **Discrepancy**: The one-point insertion bound is stated as $N_2(Z \cup \{z_0\}) \le
  (1 + 2 N_2(Z)) / \varrho_2(z_0, Z)$ without the pointwise reproducing-kernel bound
  $C(\alpha) = \text{cylinderFockPointwiseConst } \alpha$. Because $\|K_0\|_{\mathcal{F}_{2,0}^\alpha}$
  grows on the order of $(2\alpha/\pi)^{1/4}$ as $\alpha \to \infty$ (specifically $> 3$ at
  $\alpha = 500$), the unweighted numerator $1 + 2 N_2(Z)$ fails for $\alpha = 500$, $\nu = 0$,
  $Z = \{1/500\}$, $z_0 = 0$. Using the Definition 2 optimal constant $N_2(Z)$, the sharp form of
  the proof yields $N_2(Z \cup \{z_0\}) \le (1 + 2 C(\alpha) N_2(Z)) / \varrho_2(z_0, Z)$.
- **Lean counterexample**: `not_lemma9_unweighted_const_two` (`InterpolationInsertion.lean`).
- **Repaired statements**: `cylinderInterpolatingConst_insert_le`,
  `cylinderInterpolatingConst_insert_le_of_finite`, and
  `cylinderInterpolatingConst_insert_le_of_upperBeurlingDensity_lt` (`InterpolationInsertion.lean`).

### 6. Interpolation Lemma 10 (`L1476`–`L1525`)

- **Compiled source location (`arXiv:2412.21094v2`)**: Lemma 10 (`L1476`–`L1525`).
- **Discrepancy**: Lemma 10 asserts a uniform lower bound $\varrho_2(z, Z) \ge C(\delta_0, \ell_0,
  \alpha) > 0$ whenever $N_2(Z) \le \ell_0$ and $d(z, Z) \ge \delta_0$. Its proof relies on
  applying unrestricted Lemma 8 to a weak limit $Z'$ (`L1504`), which fails when $Z'$ is a
  critical uniqueness set. Indeed, for the fixed punctured critical lattice
  $Z' = \{i k : k \in \mathbb{Z} \setminus \{0\}\}$ ($\alpha = \pi$, $\nu = 0$), we have
  $N_2(Z') < \infty$ and $d(1/2 + i n, Z' + \mathbb{Z}) \ge 1/2$, yet $\varrho_2(1/2 + i n, Z')
  \to 0$ as $n \to \infty$ because the unique normalized extremal function `criticalExtremalFun`
  decays vertically.
- **Lean counterexample**: `eventually_cylinderInterpDist_criticalLatticePunctured_lt`,
  `not_lemma10_uniform_interpDist_lower_bound` (`InterpolationErrata.lean`).
- **Repaired replacement for Theorem 7**: `InterpolationNecessity.lean` proves sharp
  $D^+(Z) \le \alpha / \pi$ directly from diagonal Riesz-sequence Bessel bounds and Hilbert–Schmidt
  kernel decay (`not_upperBeurlingDensity_gt`), bypassing Lemmas 10–11.

### 7. Interpolation Lemma 11 (`L1529`–`L1537`)

- **Compiled source location (`arXiv:2412.21094v2`)**: Lemma 11 (`L1529`–`L1537`).
- **Discrepancy**: Lemma 11 asserts that if $N_2(Z, \alpha) \le \ell_0$, then $\iint_Q \log
  \varrho_2(z, Z)\,dx\,dy \ge -C(\ell_0, \alpha)|Q|^2$ for every square $Q$ with $|Q| \ge 1$.
  On $Z' = \{i k : k \in \mathbb{Z} \setminus \{0\}\}$ ($\alpha = \pi$, $\nu = 0$) and the unit
  squares $Q_n = [0, 1] \times [n, n + 1]$, $\log \varrho_2(z, Z')$ is integrable on every $Q_n$
  and $\iint_{Q_n} \log \varrho_2(z, Z')\,dx\,dy \to -\infty$ as $n \to \infty$, refuting any
  uniform lower bound in terms of $\ell_0$, $\alpha$, and $|Q|$.
- **Lean counterexample**: `integrableOn_log_interpDist_unitImSquare`,
  `not_lemma11_integral_log_interpDist_lower_bound` (`InterpolationErrata.lean`).

### 8. Untwisted Weierstrass Product Quasi-Periodicity (`L1064`–`L1072`) and Corollary 3 (`L1251`–`L1262`)

- **Compiled source locations (`arXiv:2412.21094v2`)**:
  - Cylindrical Weierstrass product (`L1064`–`L1072`)
  - Corollary 3 (`L1251`–`L1262`)
- **Discrepancy**: The product
  $$G(z) = e^{\frac{\alpha}{2}z^2} \prod_{k \ge 0}(1 - e^{2i\pi(z_k - z)}) \prod_{k < 0}(1 - e^{2i\pi(z - z_k)})$$
  satisfies $G(z + 1) = e^{\frac{\alpha}{2} + \alpha z} G(z)$, which matches the quasi-periodicity
  equation (1.1) ($G(z + 1) = e^{2i\pi\nu + \frac{\alpha}{2} + \alpha z} G(z)$)
  only when $\nu \in \mathbb{Z}$. Consequently, when $\nu \notin \mathbb{Z}$, $G$ fails
  Eq. (1.1), and substituting $G$ directly into the Corollary 3 sampling expansion for
  general $F \in \mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})$ produces a series whose
  terms have $\nu = 0$ horizontal periodicity rather than $e^{2i\pi\nu}$ quasi-periodicity (failing
  already for $\alpha = 1$, $\beta = 2$, $\nu = 1/2$, $z_k = 1/2 + i\frac{\pi}{2}k$, and
  $F(z) = e^{z^2/2 + i\pi z}$).
- **Lean counterexamples**:
  - `not_isCylinderQuasiPeriodic_cylinderWeierstrassProd_of_not_int` (`WeierstrassProduct.lean`)
  - `not_corollary3_unmodified_of_not_int` (`LagrangeSampling.lean`)
- **Repaired statements**:
  - `cylinderWeierstrassQuasiProd` ($G_\nu(z) = e^{2i\pi\nu z} G(z)$),
    `differentiable_cylinderWeierstrassQuasiProd`,
    `isCylinderQuasiPeriodic_cylinderWeierstrassQuasiProd`,
    `cylinderWeierstrassQuasiProd_eq_zero_iff`, and `deriv_cylinderWeierstrassQuasiProd_at_node`
    (`WeierstrassProduct.lean`)
  - `cylinderWeierstrassQuasiLagrangeTerm` (`LagrangeResidues.lean`) and the general-$\nu$
    sampling expansion `cylinderWeierstrass_sampling_series_hasSum` /
    `cylinderWeierstrass_sampling_series` (`LagrangeSampling.lean`).

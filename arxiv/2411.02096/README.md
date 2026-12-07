# Formalization of *Rod Structures and Patching Matrices: a review* (`arXiv:2411.02096`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Paul Tod, *Rod Structures and Patching
Matrices: a review* (`arXiv:2411.02096v2`, `math.DG`, 2024; rev. 2026), proved entirely **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external axioms.

## Scope and Verification

Every compiled section of `SomeRodStructuresRev.tex` (Sections 2–5
and Appendices 1–2) is formalized inside `namespace Papers.arxiv_2411_02096`, reusing canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix (Fin 2) (Fin 2) ℝ/ℂ`, `Polynomial ℝ`,
`EuclideanSpace ℝ (Fin 4)`, `ContinuousAlternatingMap`, `extDeriv`, `circleIntegral`,
`Asymptotics.IsBigO`, and `PaperLib.Geometry.SpecialHolonomy.GibbonsHawking`).

Nine minor algebraic/typographical discrepancies in the source preprint are documented with
explicit counterexample theorems and exact repairs in [Formalization Notes](#formalization-notes).

## Module Map

- **`Papers/arxiv_2411_02096.lean`**: Public entry point re-exporting all eight modules below.
- **`Papers/arxiv_2411_02096/Basic.lean`** (Sections 2.1, 2.2, 3.4):
  Lorentzian and Riemannian Gram (`J`) and Ernst (`J'`) matrices, determinants and symmetry,
  partial and Wirtinger derivatives, axisymmetric cylindrical Laplacian `Δ`, Yang's operator
  `(11)`, vacuum and conformal-factor equations `(7)`–`(10)`, twist potentials, patching matrices
  `(18)`, congruence actions `C P Cᵀ`, Fletcher–Woodhouse transformations `(58)`, and
  node-passing operators `passNode` / `passNodeInv` `(27)`.
- **`Papers/arxiv_2411_02096/YangErnst.lean`** (Section 2.1):
  Integrability of `(9)`–`(10)` from `(7)`–`(8)`, equivalence between Yang's matrix equation
  `(11)` and the Lorentzian/Riemannian vacuum equations, Bäcklund invariance of the Ernst
  potential `J'`, complex conformal-factor equation `(12)`, repaired equation `(14)`, and
  counterexample `erratum_eq12a_missing_r`.
- **`Papers/arxiv_2411_02096/RodAsymptotics.lean`** (Sections 3.1–3.4 and 4.1):
  Rod structures, kernel Killing vectors, and patching matrices for $\mathbb{E}^4$ and
  Lorentzian/Riemannian Schwarzschild (including node-passing transitions), AF/ALF asymptotics
  `(20)`, and AE/ALE linearised perturbations `(21)`–`(26)`.
- **`Papers/arxiv_2411_02096/KerrTaubNUT.lean`** (Sections 4.2–4.4):
  Riemannian and Lorentzian Kerr (Gram matrix, rod kernels, repaired twist potential `(34)`,
  patching matrices `(35)`/`(36)`/`(37)`, node-passing conjugation), Taub-NUT, self-dual
  Taub-NUT, repaired Taub-bolt `(49)`, conformal Kähler forms for Taub-NUT (`extDeriv = 0`),
  and Kerr–Taub-bolt (repaired `P_R`, determinant, axis matrix `(50)`, ansatz uniqueness `(51)`).
- **`Papers/arxiv_2411_02096/GibbonsHawkingWeyl.lean`** (Sections 4.5–4.6):
  Gibbons–Hawking hyper-Kähler equivalence wired to
  `PaperLib.Geometry.SpecialHolonomy.GibbonsHawking`, axisymmetric monopole equations and
  twist potential, harmonicity and axis evaluation of multi-Taub-NUT and multi-Eguchi-Hanson
  potentials, flat-space conjugation `(58)`/`(57)` (with repair), Bazaikin confocal-elliptic
  Gibbons–Hawking metric `(59)`–`(61)` (with normalization repair), static Weyl solutions, and
  double Schwarzschild harmonicity and 4-step node-passing consistency.
- **`Papers/arxiv_2411_02096/CMetricPDCT.lean`** (Sections 4.7–4.9):
  C-metric (existence of three real roots for $0 < \alpha^2 < 4/27$, closed Kähler 2-forms,
  node $z$-values, Möbius rod formula, equation `(66)`, 3-step node-passing, AE flat-space
  asymptotic limit with repair, and conicality impossibility), Plebański–Demiański (determinant,
  Möbius rod derivatives, node $z$-values, twist potential PDEs, and repaired rod kernels), and
  Chen–Teo (determinant, Möbius rod formulas, node ordering $z_3 > z_1$, and twist potential PDEs).
- **`Papers/arxiv_2411_02096/InverseProblem.lean`** (Sections 5.1–5.3 and Appendix 1):
  One-node AF/ALF and AE/ALE uniqueness (plus Erratum 7), two-node AF/ALF classification
  dichotomy (Gibbons–Hawking two-center branch vs. Kerr–Taub-bolt/Kerr branch), two-node AE/ALE
  classification and congruence with Bazaikin's patching matrix, three-node AF/ALF determinant
  system and three-node ALE quartic reduction for $A$, plus Appendix 1 extremal $\sigma \to 0$
  limits, harmonic dipole potential, and Tomimatsu–Sato $\delta = 2$ positivity, determinant, and
  AF asymptotics.
- **`Papers/arxiv_2411_02096/Splitting.lean`** (Appendix 2):
  Whittaker pointwise PDE, contour-integral harmonic representation `a₀(r, z)` (with axis
  condition `a₀(0, z) = F(z)` and cylindrical harmonicity `Δ a₀ = 0`), general Laurent-mode
  PDE for `a_n(r, z)`, and explicit Ward splitting for static Weyl and Gibbons–Hawking patching
  matrices recovering Yang solutions `J'(r, z)`.

## Source & Attribution

- **Title**: *Rod Structures and Patching Matrices: a review*
- **Author(s)**: Paul Tod
- **Copyright**: Copyright © 2024–2026 Paul Tod (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02096 (`arXiv:2411.02096v2`); arXiv math.DG (2024; rev. 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file records minor algebraic and typographical discrepancies found in the compiled LaTeX
source `SomeRodStructuresRev.tex` of Paul Tod, *Rod Structures
and Patching Matrices: a review* (`arXiv:2411.02096v2`, 2024; rev. 2026). Every discrepancy below
is locally repairable, is verified by an explicit counterexample theorem proved under standard Lean
axioms, and is accompanied by the repaired statement and all downstream results in
`Papers/arxiv_2411_02096/`.

1. **Missing factor of $r$ in equation `(14)` (`SomeRodStructuresRev.tex:240`)**
   - **Source statement**: $4 i k_w = \mathrm{Tr}(-J'^{-1} J'_w J'^{-1} J'_w)$.
   - **Discrepancy**: The right-hand side omits the radial factor $r$ (present in equation `(12)`).
     For the smooth exact vacuum solution $f(r, z) = e^z$, $\omega = 0$, $\psi = 0$,
     $k(r, z) = -r^2 / 8$ at $(r, z) = (2, 0)$ (which satisfies all Lorentzian and Riemannian
     vacuum, conformal-factor, and twist-potential equations), the left-hand side evaluates to $-1$
     while the literal right-hand side evaluates to $-1/2$.
   - **Counterexample**: `Papers.arxiv_2411_02096.erratum_eq12a_missing_r`
     (`Papers/arxiv_2411_02096/YangErnst.lean`).
   - **Repair**: $4 i k_w = r\,\mathrm{Tr}(-J'^{-1} J'_w J'^{-1} J'_w)$, proved in both Lorentzian
     and Riemannian signatures as `Papers.arxiv_2411_02096.lorentzian_eq12a_repaired` and
     `Papers.arxiv_2411_02096.riemannian_eq12a_repaired`.

2. **Missing $\cos\theta$ factor in the Kerr twist potential `(34)` (`SomeRodStructuresRev.tex:485`)**
   - **Source statement**: $\psi = \dfrac{2 m a}{R^2 - a^2 \cos^2\theta}$.
   - **Discrepancy**: Omitting $\cos\theta$ in the numerator violates the twist equation
     $d\psi = *(K \wedge dK)$ off the upper axis $\theta = 0$; at the regular Riemannian point
     $(m, a, R, \theta) = (1, 1, 3, \pi/2)$, $\partial_\theta \psi_{\mathrm{lit}} = 0$ whereas
     $-(f^2 / \sin\theta) \partial_R \omega \neq 0$.
   - **Counterexample**: `Papers.arxiv_2411_02096.erratum_k6_missing_cos`
     (`Papers/arxiv_2411_02096/KerrTaubNUT.lean`).
   - **Repair**: $\psi = \dfrac{2 m a \cos\theta}{R^2 - a^2 \cos^2\theta}$
     (`Papers.arxiv_2411_02096.kerrPsi`), which satisfies both $(R, \theta)$ twist PDEs
     (`Papers.arxiv_2411_02096.kerrPsi_twist_pdes`) and evaluates to `(35)` on the upper rod
     $\theta = 0$ (`Papers.arxiv_2411_02096.kerrPPlus_eq_riemannianErnst`).

3. **Off-diagonal denominator in the Taub-bolt patching matrix `(49)` (`SomeRodStructuresRev.tex:644–647`)**
   - **Source statement**: For $m = 5N/4$, $R_+ = 2N$, $\sigma = 3N/4$, the off-diagonal entry of
     $P_+$ is given as $-\dfrac{z - \sigma}{4(z + \sigma)}$.
   - **Discrepancy**: Substituting $m = 5N/4$, $R_+ = 2N$, $\sigma = 3N/4$ into `(44)` yields
     $-\dfrac{N(z - \sigma)}{2N(z + \sigma)} = -\dfrac{z - \sigma}{2(z + \sigma)}$ (denominator
     $2$, not $4$). With denominator $4$, the determinant at $\sigma = 1, z = 2$ is
     $-1 + 3/144 \neq -1$, and the matrix disagrees with `(44)`.
   - **Counterexample**: `Papers.arxiv_2411_02096.erratum_tn10_offdiag_factor`
     (`Papers/arxiv_2411_02096/KerrTaubNUT.lean`).
   - **Repair**: Replacing the off-diagonal denominator $4$ by $2$ gives
     `Papers.arxiv_2411_02096.taubBoltPPlus`, which agrees identically with `(44)`
     (`Papers.arxiv_2411_02096.taubNutPPlus_taubBolt`) and satisfies $\det P_+ = -1$
     (`Papers.arxiv_2411_02096.det_taubBoltPPlus`).

4. **Exponent of $N$ in the Kerr–Taub-bolt metric function $P_R$ and twist sign convention (`SomeRodStructuresRev.tex:676`)**
   - **Source statement**: $P_R = R^2 - a^2 - \dfrac{N^2}{N^2 - a^2}$ together with
     $P_\theta = -a\sin^2\theta + 2N\cos\theta - \dfrac{a N^2}{N^2 - a^2}$ and
     $r = (\det J)^{1/2} = \Delta^{1/2}\sin\theta$.
   - **Discrepancy**: With $N^2$ instead of $N^4$ in the numerator of the fraction,
     $P_R - a P_\theta = X + \dfrac{N^2(N^2 - 1)}{N^2 - a^2} \neq X$ whenever $N \notin \{0, \pm 1\}$,
     so $\det J = \Delta\sin^2\theta (P_R - a P_\theta)^2 / X^2 \neq \Delta\sin^2\theta$
     (demonstrated at the regular point $(m, a, N, R, \theta) = (2, 1, 2, 5, \pi/2)$).
   - **Counterexample**: `Papers.arxiv_2411_02096.erratum_ktb_PR_power`
     (`Papers/arxiv_2411_02096/KerrTaubNUT.lean`).
   - **Repair**: $P_R = R^2 - a^2 - \dfrac{N^4}{N^2 - a^2}$ (`Papers.arxiv_2411_02096.ktbPR`),
     which restores $P_R - a P_\theta = X$ (`Papers.arxiv_2411_02096.ktbPR_sub_mul_ktbPTheta`)
     and $\det J = \Delta\sin^2\theta$ (`Papers.arxiv_2411_02096.det_ktbGram`).
   - **Sign convention note**: The source twist potential `ktbPsi`
     $= \dfrac{2(N R - m(a \cos\theta + N))}{X}$ has the opposite sign relative to the
     convention in `(17)` and `(50)`; hence evaluating `riemannianErnst` on the upper axis
     $\theta = 0, R = z + m$ with `-ktbPsi` yields `ktbPPlus` (`ktbPPlus_eq_riemannianErnst_neg`),
     while using `+ktbPsi` yields `patchConj !![1, 0; 0, -1] (ktbPPlus)`
     (`riemannianErnst_ktb_eq_patchConj`).

5. **Sign error in the flat-space congruence formula (`SomeRodStructuresRev.tex:782–787`)**
   - **Source statement**: Conjugating $P_+ = \begin{pmatrix} 1/z & -1 \\ -1 & 0 \end{pmatrix}$
     by $C = \begin{pmatrix} \alpha^{-1} & 0 \\ \beta z + \gamma & \alpha \end{pmatrix}$ is written
     with off-diagonal entry $((\alpha + \beta)z + \gamma)/(\alpha z)$ and bottom-right entry
     $((2\alpha\beta + \beta^2)z^2 + 2\gamma(\alpha+\beta)z + \gamma^2)/z$, and setting
     $\gamma = 0, \alpha = -\beta = \sqrt{2}$ is claimed to produce `(28)`
     $\mathrm{diag}((2z)^{-1}, -2z)$.
   - **Discrepancy**: Because the off-diagonal entry of $P_+$ is $-1$ rather than $+1$, the
     exact product $C P_+ C^T$ has off-diagonal $((\beta - \alpha)z + \gamma)/(\alpha z)$ and
     bottom-right $((\beta^2 - 2\alpha\beta)z^2 + 2\gamma(\beta - \alpha)z + \gamma^2)/z$.
     At $\gamma = 0, \alpha = -\beta = \sqrt{2}$, $C P_+ C^T$ equals
     $\begin{pmatrix} (2z)^{-1} & -2 \\ -2 & 6z \end{pmatrix} \neq \mathrm{diag}((2z)^{-1}, -2z)$.
   - **Counterexample**: `Papers.arxiv_2411_02096.erratum_gh6_sign`
     (`Papers/arxiv_2411_02096/GibbonsHawkingWeyl.lean`).
   - **Repair**: The exact formula is proved in
     `Papers.arxiv_2411_02096.patchConj_ghTransformMat_ghFlatPPlus`, and setting
     $\gamma = 0, \alpha = \beta = \sqrt{2}$ recovers `(28)` identically
     (`Papers.arxiv_2411_02096.ghFlat_recovers_e4PPlus`).

6. **Normalization factor of $\sigma$ in the Bazaikin Gibbons–Hawking potential (`SomeRodStructuresRev.tex:807, 809, 819`)**
   - **Source statement**: Comparing `(59)` with `(52)` gives
     $V = \dfrac{f}{\sigma^2(\cosh^2\rho - \cos^2\theta)}$ (line 807), which with
     $a = \beta - \alpha, b = \alpha + \beta$ is equated to
     $V = \dfrac{\alpha}{\sigma(\cosh\rho - \cos\theta)} + \dfrac{\beta}{\sigma(\cosh\rho + \cos\theta)}$
     (eq. `(60)`, line 809) and axis entry $\dfrac{b z - a\sigma}{z^2 - \sigma^2}$ (eq. `(61)`, line 819).
   - **Discrepancy**: With $a = \beta - \alpha, b = \alpha + \beta$,
     $\dfrac{f}{\sigma^2(\cosh^2\rho - \cos^2\theta)} = \dfrac{1}{\sigma}\left(\dfrac{\alpha}{\sigma(\cosh\rho - \cos\theta)} + \dfrac{\beta}{\sigma(\cosh\rho + \cos\theta)}\right)$,
     which differs from `(60)` and `(61)` by a factor of $\sigma$ whenever $\sigma \neq 1$.
     Note that for the metric `(59)` as written, $g_{\phi\phi} = \sigma^2(\cosh^2\rho - \cos^2\theta)/f$
     so line 807 is exact for `(59)` itself, and the metric-consistent repair is
     $a = \sigma(\beta - \alpha), b = \sigma(\alpha + \beta)$ (or equivalently rescaling $f \mapsto \sigma f$ in `(59)`).
   - **Counterexample**: `Papers.arxiv_2411_02096.erratum_bazaikin_sigma_factor`
     (`Papers/arxiv_2411_02096/GibbonsHawkingWeyl.lean`).
   - **Repair**: Using $\dfrac{f}{\sigma(\cosh^2\rho - \cos^2\theta)}$ reconciles line 807 with
     `(60)` and `(61)` identically (`Papers.arxiv_2411_02096.bazaikinV_identities` and
     `Papers.arxiv_2411_02096.bazaikin_axis_patch`).

7. **Factor of $1/z$ pulled outside the self-dual Taub-NUT matrix in Section 5.1 (`SomeRodStructuresRev.tex:1121–1125`)**
   - **Source statement**: Rewrites `(47)` as
     $P_+ = \dfrac{1}{z}\begin{pmatrix} z + 2m & -1 \\ -1 & 0 \end{pmatrix}$ and claims that
     conjugating by $C = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ produces
     $\dfrac{1}{z}\begin{pmatrix} z + 2m & 2m \\ 2m & -z + 2m \end{pmatrix}$.
   - **Discrepancy**: Pulling $1/z$ outside divided the off-diagonal $-1$ entries by $z$, giving
     determinant $-1/z^2 \neq -1$ and breaking the conjugation identity for $z \neq 1$.
   - **Counterexample**: `Papers.arxiv_2411_02096.erratum_sec51_sdtn_typo`
     (`Papers/arxiv_2411_02096/InverseProblem.lean`).
   - **Repair**: Using the actual `(47)` matrix
     `Papers.arxiv_2411_02096.sdtnPPlus` $= \begin{pmatrix} 1 + 2m/z & -1 \\ -1 & 0 \end{pmatrix}$
     satisfies $\det P_+ = -1$ and conjugates via `unitLower 1` to the one-node AF/ALF ansatz
     (`Papers.arxiv_2411_02096.oneNodeALFAnsatz_eq_patchConj_sdtn`).

8. **Slope factor $k$ in the C-metric AE asymptotic limit (`SomeRodStructuresRev.tex:921–923`)**
   - **Source statement**: With $x = \beta_2 + \frac{c}{R^2}\cos^2(\theta/2)$,
     $y = -\beta_2 + \frac{c}{R^2}\sin^2(\theta/2)$, $k = G'(\beta_2) = F'(-\beta_2) > 0$,
     and $t = \alpha - \beta$, $\phi = \alpha + \beta$, the leading-order metric `(65)` is written
     as $\dfrac{4k}{A^2 c}\bigl(dR^2 + \frac14 R^2(d\theta^2 + \sin^2\theta\,d\beta^2 + (d\alpha + \cos\theta\,d\beta)^2)\bigr)$
     with $c = 4k / A^2$.
   - **Discrepancy**: Substituting $G(x) \approx k \frac{c}{R^2}\cos^2(\theta/2)$ and
     $F(y) \approx k \frac{c}{R^2}\sin^2(\theta/2)$ into `(65)` gives factor $\dfrac{4}{A^2 c k}$
     on the $(dR, d\theta)$ terms and $\dfrac{4k}{A^2 c}$ on the unrescaled $(dt, d\phi)$ terms,
     which disagree whenever $k \neq 1$ (e.g., at the regular C-metric root
     $\alpha = 36/125, \beta_2 = -5/4$, where $k = 23/20 \neq 1$).
   - **Counterexample**: `Papers.arxiv_2411_02096.erratum_cMetric_ae_k_factor`
     (`Papers/arxiv_2411_02096/CMetricPDCT.lean`).
   - **Repair**: Rescaling the Killing differentials by $t = (\alpha - \beta)/k$,
     $\phi = (\alpha + \beta)/k$ yields the exact leading-order metric
     $\dfrac{4}{A^2 c k}\bigl(dR^2 + \frac14 R^2(d\theta^2 + \sin^2\theta\,d\beta^2 + (d\alpha + \cos\theta\,d\beta)^2)\bigr)$,
     recovering flat $\mathbb{R}^4$ at $c = 4 / (A^2 k)$
     (`Papers.arxiv_2411_02096.cMetric_ae_flat_metric` and
     `Papers.arxiv_2411_02096.cMetric_ae_slope_pos`).

9. **Sign of the Plebański–Demiański rod kernel vectors (`SomeRodStructuresRev.tex:1034` vs `955–956`)**
   - **Source statement**: Line 1034 lists the vanishing Killing vectors on the four rods as
     $p_3^2 \partial_\tau - \partial_\phi$, $\partial_\tau - p_4^2 \partial_\phi$,
     $p_2^2 \partial_\tau - \partial_\phi$, $\partial_\tau - p_3^2 \partial_\phi$.
   - **Discrepancy**: Under the sign conventions $\alpha\beta < 0$ and $\lambda\mu < 0$ of lines
     955–956 (which also match the twist potential `(71)`–`(72)`), the Gram matrix has
     $V = (-q^2 P + p^2 Q) / ((p - q)^2(1 - p^2 q^2))$, so on $P(p) = 0$ the vector
     $p^2 \partial_\tau - \partial_\phi$ does not lie in $\ker J$ and on $Q(q) = 0$ the vector
     $\partial_\tau - q^2 \partial_\phi$ does not lie in $\ker J$ (demonstrated on the regular
     four-root quartic $P(t) = (t + 2)(t + 1/2)(t - 2/5)(t - 5/2)$).
   - **Counterexample**: `Papers.arxiv_2411_02096.erratum_pd_rod_kernel_sign`
     (`Papers/arxiv_2411_02096/CMetricPDCT.lean`).
   - **Repair**: The exact kernel vectors under $\alpha\beta < 0, \lambda\mu < 0$ are
     $p^2 \partial_\tau + \partial_\phi$ on $P(p) = 0$ and $\partial_\tau + q^2 \partial_\phi$
     on $Q(q) = 0$ (`Papers.arxiv_2411_02096.pdGram_mulVec_P_zero` and
     `Papers.arxiv_2411_02096.pdGram_mulVec_Q_zero`).

# Density Estimates and the Fractional Sobolev Inequality for Sets of Zero \(s\)-Mean Curvature (`arXiv:2406.04618v2`)

Lean 4 formalization of Jack Thompson, *"Density estimates and the fractional Sobolev inequality for
sets of zero \(s\)-mean curvature"*, `arXiv:2406.04618v2` (*Calculus of Variations and Partial
Differential Equations*, 2025, DOI: https://doi.org/10.1007/s00526-025-03137-9), formalized against
the compiled v2 source `Final.tex`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `MeasureTheory.FractionalStationaryMonotonicityHypothesis`
    (`PaperLib.Geometry.FractionalPerimeter.ExtensionMonotonicity`): represents Proposition 4.1
    (`Final.tex` lines 371–373), which cites Theorem 3.4 of the unrefereed preprint Michele
    Caselli, Enric Florit-Simon, and Joaquim Serra, *"Fractional Sobolev spaces on Riemannian
    manifolds"* (`arXiv:2402.04076`, 2024) without proof for the monotonicity of the
    Caffarelli–Silvestre half-ball energy functional $\Phi_{E, x}(R)$ on general $s$-stationary
    sets. Passed as an explicit hypothesis binder on Theorem 1.1
    (`Papers.arxiv_2406_04618.perimeter_ball_ge_of_isFractionalStationary`,
    `Papers.arxiv_2406_04618.perimeter_ball_origin_ge_of_isFractionalStationary`,
    `Papers.arxiv_2406_04618.exists_perimeter_ball_ge_uniform_of_isFractionalStationary`) and
    Corollary 1.2
    (`Papers.arxiv_2406_04618.exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary`,
    `Papers.arxiv_2406_04618.exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary_smooth`),
    and discharged unconditionally on half-spaces via `MeasureTheory.monotoneOn_csPhi_halfSpace`.

## Scope & Unconditional Results

All remaining results in `Final.tex` (`arXiv:2406.04618v2`) are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

- Section 2's nonlocal domain $\mathcal{Q}(\Omega)$, integral representations of $\mathrm{Per}_s(E;
  \Omega)$ (Eq. (2.1)), locally BV predicate `MemBVLoc`, and autonomous flow stationarity
  (Eq. (2.2)).
- Section 3's ball $L^1$–$\mathrm{BV}$ fractional interpolation inequality, Theorem 3.1 and
  Corollary 3.2 for $\varepsilon \in (0, 3^{-s})$ with radius $2 \varepsilon^{-1/s} R$ and
  $\min\{\lvert E \cap B \rvert, \lvert B \setminus E \rvert\}^{1-s} \mathrm{Per}^s(E; B)$.
- Section 4's Proposition 4.2 (both sharp $s^{-1}$ and literal $s^{-2}$ Caffarelli–Roquejoffre–Savin
  extension–trace estimates) and Eq. (4.4) in its proof (direct fractional Poincaré–Wirtinger
  inequality on balls), Proposition 4.3 (including Eq. (4.5), the blow-up limit
  $\lim_{R \to 0^+} \Phi_{E, x}(R) = \Phi_{\mathbb{R}^n_+, 0}(1) \ge C s / (1 - s)$), Lemma 4.4
  (local weighted $L^2$ gradient convergence of $U_{E_k}$), and Lemma 4.5 (closed-form Beta/Gamma
  evaluation of $\Phi_{\mathbb{R}^n_+, 0}(1)$, together with Eq. (4.6) in its proof giving the exact
  1D half-space profile with factor $2$).
- Section 5's monotonicity-input surface density estimate `perimeter_ball_ge_of_monotoneOn_csPhi`
  and uniform positive two-sided bounds on `surfaceDensityConst n s` as $s \to 1^-$.
- Four mathematical discrepancies in compiled `Final.tex`, each paired with a compiling Lean
  counterexample on genuine carriers, documented below in `## Formalization Notes`.

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled LaTeX source
`Final.tex` (`arXiv:2406.04618v2`, Jack Thompson, *"Density
estimates and the fractional Sobolev inequality for sets of zero \(s\)-mean curvature"*, *Calculus
of Variations and Partial Differential Equations*, 2025, DOI:
`https://doi.org/10.1007/s00526-025-03137-9`), together with the corresponding Lean 4 repairs and
counterexamples proved under standard Lean axioms in `Papers.arxiv_2406_04618`.

---

### 1. Theorem 1.1 (`Final.tex` lines 201–205): Centering of `B_R(x)` at `x ∈ ∂* E`

- **Compiled source statement**: Line 203 writes
  \[
    \mathrm{Per}(E; B_R) \ge C R^{n-1} \quad \text{for all } R > 0,
  \]
  where Section 4 (`Final.tex` line 352) uses origin-centered notation for uncentered balls,
  omitting the hypothesis $x \in \partial^* E$ on the ball center (whereas the abstract at lines
  173–174 writes $\mathrm{Per}(E; B_R(x)) \ge C R^{n-1}$ for all $R > 0$, $x \in \partial^* E$,
  and the first sentence of Section 5's proof at line 559 translates to $x = 0 \in \partial^* E$).
- **Counterexample on genuine carriers**: For the shifted open upper half-space
  $H_2 := \{y \in \mathbb{R}^{m+1} : y_{m+1} > 2\}$ and any $s \in (0, 1)$, $H_2$ has locally
  finite perimeter, is globally $s$-stationary, and has nonempty reduced boundary
  $\partial^* H_2 = \{y_{m+1} = 2\}$, yet $H_2 \cap B_1(0) = \emptyset$, so
  $\mathrm{Per}(H_2; B_1(0)) = 0 < C \cdot 1^m$. This is formalized in
  `Papers.arxiv_2406_04618.perimeter_ball_origin_shifted_halfSpace_eq_zero`
  (`Papers/arxiv_2406_04618/SurfaceDensity.lean`).
- **Formalized statement**: `Papers.arxiv_2406_04618.perimeter_ball_ge_of_isFractionalStationary`
  and `Papers.arxiv_2406_04618.exists_perimeter_ball_ge_uniform_of_isFractionalStationary` state
  $\mathrm{Per}(E_0; B_R(x)) \ge C R^{n-1}$ for every $x \in \partial^* E_0$ and $R > 0$ (with $C$
  uniform for $s \in [s_0, 1)$), with the origin specialization $0 \in \partial^* E_0$ given in
  `Papers.arxiv_2406_04618.perimeter_ball_origin_ge_of_isFractionalStationary`.

---

### 2. Corollary 1.2 (`Final.tex` lines 234–238): Dependence of the Sobolev Constant on `p`

- **Compiled source statement**: Lines 234–238 state that for $s, \alpha \in (0, 1)$,
  $1 \le p < n / \alpha$, $p^* = \frac{np}{n - \alpha p}$, and $E \subset \mathbb{R}^{n+1}$ of
  locally finite perimeter with $\mathrm{H}_{s, E} = 0$ on $\partial^* E$,
  $\|u\|_{L^{p^*}(\partial^* E)} \le C [u]_{W^{\alpha,p}(\partial^* E)}$ holds for all
  $u \in C_0^\infty(\partial^* E)$ with $C > 0$ depending only on $n$, $\alpha$, and $s$
  (omitting dependence on $p$).
- **Counterexample on genuine carriers**: On the flat upper half-space
  $H = \{x \in \mathbb{R}^{n+1} : x_{n+1} > 0\}$ ($n \ge 1$), which has locally finite perimeter
  (`Papers.arxiv_2406_04618.hasLocallyFinitePerimeterOn_upperHalfSpace`) and is globally
  $s$-stationary for every $s \in (0, 1)$
  (`Papers.arxiv_2406_04618.isFractionalStationary_upperHalfSpace`), the sum $u_N$ of $N$
  dyadically separated smooth compactly supported bumps on $\partial^* H \cong \mathbb{R}^n$ has
  $[u_N]_{W^{\alpha, p}(\partial^* H)}^p \le C_1 N$ uniformly over $p \in [1, n / \alpha)$,
  whereas taking $p \to (n / \alpha)^-$ forces $N \le C (C_1 N)^{\alpha / n}$ for all $N \ge 1$,
  a contradiction since $\alpha / n < 1$. This is formalized in
  `Papers.arxiv_2406_04618.not_exists_fractionalSobolev_const_independent_of_p`
  (`Papers/arxiv_2406_04618/SobolevCounterexample.lean`) and
  `Papers.arxiv_2406_04618.not_exists_fractionalSobolev_const_independent_of_p_stationary`
  (`Papers/arxiv_2406_04618/SurfaceDensity.lean`).
- **Formalized statement**:
  `Papers.arxiv_2406_04618.exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary`
  and `..._smooth` take independent exponents $s, \alpha \in (0, 1)$ and $1 \le p < n / \alpha$ and
  allow $C > 0$ to depend on $n$, $s$, $\alpha$, and $p$ (uniformly across all $s$-stationary sets
  $E_0 \subseteq \mathbb{R}^{n+1}$).

---

### 3. Theorem 3.1 (`Final.tex` lines 287–291): Swapped `(s, 1 - s)` Exponents in Display

- **Compiled source statement**: Line 289 prints the display
  \[
    \iint_{\mathcal{Q}(B_R)} \frac{\lvert u(x) - u(y) \rvert}{\lvert x - y \rvert^{n+s}} \dd y \dd x
      \le \frac{C}{s}\left(
        \frac{1}{1-s} \|u\|_{L^1(B_{2\varepsilon^{-1/s} R})}^{s}
          \lvert \nabla u \rvert^{1-s}(B_{2\varepsilon^{-1/s} R})
        + \varepsilon R^{n-s} \|u\|_{L^\infty(\mathbb{R}^n)}
      \right),
  \]
  swapping the exponents $(s, 1 - s)$ on the $L^1$ and $\mathrm{BV}$ factors relative to the
  $(1 - s, s)$ exponents actually proved on lines 317–341 via Brasco–Gómez-Castro–Vázquez
  Proposition 4.2 and stated in Corollary 3.2 (line 299).
- **Counterexample on genuine carriers**: For every $s \in (0, 1)$ with $s \neq 1 / 2$, testing on
  rescaled ball indicators $u_R = \chi_{B_{R/2}}$ shows the left-hand side scales as $R^{n - s}$,
  whereas $\|u_R\|_{L^1}^s \lvert \nabla u_R \rvert^{1-s}$ scales as $R^{n - 1 + s}$; since
  $2s - 1 \neq 0$, choosing $R$ so that $R^{2s - 1}$ is arbitrarily small and $\varepsilon$ small
  refutes any constant $C > 0$. This is formalized in
  `Papers.arxiv_2406_04618.not_setLIntegral_nonlocalDomain_ball_le_swapped_exponents`
  (`Papers/arxiv_2406_04618/Interpolation.lean`).
- **Formalized statement**: `Papers.arxiv_2406_04618.setLIntegral_nonlocalDomain_ball_le_interpolation`
  and `Papers.arxiv_2406_04618.setLIntegral_nonlocalDomain_ball_center_le_interpolation` prove
  Theorem 3.1 with the proved $(1 - s, s)$ exponents for all $\varepsilon \in (0, 3^{-s})$, matching
  lines 317–341 and directly implying Corollary 3.2 (`Final.tex` lines 297–301) verbatim.

---

### 4. Proposition 4.2 (`Final.tex` lines 377–381): Centering of `B_{2R}(x)` at `x`

- **Compiled source statement**: Line 379 writes
  \[
    \Phi_{E, x}(R) \le \frac{C s^{-2}}{R^{n - s}}\,\mathrm{Per}_s(E; B_{2R})
  \]
  for all $R > 0$ and $x \in \partial^* E$, writing $B_{2R}$ rather than $B_{2R}(x)$ (whereas the
  first sentence of the proof at line 386 translates and rescales to $x = 0$ and $R = 1$, matching
  Caffarelli, Roquejoffre, and Savin 2010, Proposition 7.1(a)).
- **Counterexample on genuine carriers**: For the family of translated half-spaces
  $H_c := \{y \in \mathbb{R}^{m+1} : y_{m+1} > c\}$ ($c > 0$, $s \in (0, 1)$) at boundary points
  $x_c = c e_{m+1} \in \partial^* H_c$ and radius $R = 1$, translation invariance gives
  $\Phi_{H_c, x_c}(1) = \Phi_{H_0, 0}(1) > 0$ independent of $c$, whereas
  $\lim_{c \to +\infty} \mathrm{Per}_s(H_c; B_2(0)) = 0$. This is formalized in
  `Papers.arxiv_2406_04618.not_exists_csPhi_le_origin_ball_fractionalPerimeter`
  (`Papers/arxiv_2406_04618/SurfaceDensity.lean`; see also
  `MeasureTheory.tendsto_fractionalPerimeter_shifted_ball_ball_zero` in
  `PaperLib/Geometry/FractionalPerimeter/ExtensionTrace.lean`).
- **Formalized statement**: `Papers.arxiv_2406_04618.exists_csPhi_le_fractionalPerimeter_ball_two_mul`
  (sharp $s^{-1}$ bound) and
  `Papers.arxiv_2406_04618.exists_csPhi_le_sq_inv_fractionalPerimeter_ball_two_mul` (literal
  $s^{-2}$ bound) center the right-hand ball at $x$, using `Metric.ball x (2 * R)`.

## Source & Attribution

- **Title**: *Density estimates and the fractional Sobolev inequality for sets of zero $s$-mean curvature*
- **Author(s)**: Jack Thompson
- **Copyright**: Copyright © 2025 Jack Thompson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04618 (`arXiv:2406.04618v2`); DOI: https://doi.org/10.1007/s00526-025-03137-9; Calculus of Variations and Partial Differential Equations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2406_04618`)

- [Papers/arxiv_2406_04618.lean](Papers/arxiv_2406_04618/): top-level umbrella exporting all eight
  paper modules.
- [Defs.lean](Papers/arxiv_2406_04618/Defs.lean): nonlocal domain $\mathcal{Q}(\Omega) = (\Omega^c \times \Omega^c)^c$,
  integral representations of $\mathrm{Per}_s(E_0; \Omega)$ (Eq. (2.1)), and locally BV functions
  `MemBVLoc`.
- [Interpolation.lean](Papers/arxiv_2406_04618/Interpolation.lean): ball $L^1$–$\mathrm{BV}$ fractional interpolation
  inequality, Theorem 3.1 and Corollary 3.2 on $\mathcal{Q}(B_R)$ for $\varepsilon \in (0, 3^{-s})$,
  and swapped-exponent counterexample for `Final.tex` line 289.
- [FractionalPoincareWirtinger.lean](Papers/arxiv_2406_04618/FractionalPoincareWirtinger.lean): direct fractional
  Poincaré–Wirtinger inequality on balls (Eq. (4.4) in the proof of Proposition 4.2, `Final.tex`
  lines 392–394).
- [HalfSpaceEnergy.lean](Papers/arxiv_2406_04618/HalfSpaceEnergy.lean): exact 1D profile formula for $U_{\mathbb{R}^n_+}$
  (Eq. (4.6) in the proof of Lemma 4.5), exact Beta/Gamma evaluation of $\Phi_{\mathbb{R}^n_+, 0}(1)$
  (Lemma 4.5), and uniform two-sided $s / (1 - s)$ bounds over $s \in (0, 1)$.
- [ExtensionConvergence.lean](Papers/arxiv_2406_04618/ExtensionConvergence.lean): local weighted $L^2$ gradient convergence
  of Caffarelli–Silvestre extensions $\nabla U_{E_k} \to \nabla U_E$ (Lemma 4.4) and a
  non-degenerate shifted half-space witness.
- [SobolevInequality.lean](Papers/arxiv_2406_04618/SobolevInequality.lean): fractional Sobolev inequality on Borel
  hypersurfaces and reduced boundaries satisfying a uniform lower surface density estimate via
  dyadic level-set decomposition.
- [SobolevCounterexample.lean](Papers/arxiv_2406_04618/SobolevCounterexample.lean): reduced boundary of the upper
  half-space and smooth bump-tower counterexample showing that the fractional Sobolev constant
  necessarily depends on $p$ as $p \to (n / \alpha)^-$.
- [SurfaceDensity.lean](Papers/arxiv_2406_04618/SurfaceDensity.lean): Proposition 4.2 and Proposition 4.3, Section 5 proof
  of Theorem 1.1 and uniform bounds on `surfaceDensityConst n s` as $s \to 1^-$, Corollary 1.2 for
  independent $s, \alpha \in (0, 1)$, half-space stationarity, formalization-note counterexamples,
  and joint intended-domain non-vacuity witness with $s \neq \alpha$.

### Reusable `PaperLib` Prerequisites (`PaperLib/Geometry/FractionalPerimeter/`)

- [Stationary.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/FractionalPerimeter/Stationary.lean): signed
  indicator $\widetilde{\chi}_E$, autonomous test-field ODE flows $\psi_T$, local and global
  $s$-stationarity (`IsFractionalStationaryOn`, `IsFractionalStationary`), and the
  Caffarelli–Silvestre half-ball energy functional `csPhi`.
- [HalfSpaceStationary.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/FractionalPerimeter/HalfSpaceStationary.lean):
  cross-space linear-isometry invariance of $s$-stationarity and global $s$-stationarity of open
  half-spaces for $s \in (0, 1)$.
- [ExtensionTrace.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/FractionalPerimeter/ExtensionTrace.lean):
  weighted Cauchy–Schwarz proof of the Caffarelli–Roquejoffre–Savin extension–trace energy
  estimate under standard Lean axioms and shifted-ball centering sharpness.
- [ExtensionMonotonicity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/FractionalPerimeter/ExtensionMonotonicity.lean):
  `FractionalStationaryMonotonicityHypothesis`, De Giorgi blow-up proof of
  `caffarelli_roquejoffre_savin_blowup_phi_limit` under standard Lean axioms, and half-ball lower
  bounds.

## Mathematical Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Theorem 1.1 (`Final.tex`:201–205, proved `Final.tex`:558–574) | `Papers.arxiv_2406_04618.surfaceDensityConst`, `Papers.arxiv_2406_04618.surfaceDensityConst_pos`, `Papers.arxiv_2406_04618.exists_surfaceDensityConst_bounds_near_one`, `Papers.arxiv_2406_04618.perimeter_ball_ge_of_monotoneOn_csPhi`, `Papers.arxiv_2406_04618.perimeter_ball_ge_of_isFractionalStationary`, `Papers.arxiv_2406_04618.perimeter_ball_origin_ge_of_isFractionalStationary`, `Papers.arxiv_2406_04618.exists_perimeter_ball_ge_uniform_of_isFractionalStationary`, `Papers.arxiv_2406_04618.perimeter_ball_origin_shifted_halfSpace_eq_zero` | Source assumes $s \in (0, 1)$, $E \subset \mathbb{R}^n$ measurable of locally finite perimeter and $s$-stationary, $R > 0$, omitting $x \in \partial^* E$ on line 203 (present in abstract lines 173–174 and proof line 559); Lean takes `1 ≤ n`, explicit `hmono : FractionalStationaryMonotonicityHypothesis` (for unrefereed `arXiv:2402.04076` Thm. 3.4), `0 < s`, `s < 1`, `HasLocallyFinitePerimeterOn volume ⊤ E₀`, `IsFractionalStationary s E₀`, `x ∈ reducedBoundary volume ⊤ E₀`, and `0 < R` (plus an unconditional `MonotoneOn` core) | Source concludes $\mathrm{Per}(E; B_R(x)) \ge C R^{n-1}$ with $C > 0$ depending only on $n$ and a lower bound for $s$; Lean proves `ENNReal.ofReal (surfaceDensityConst n s * R ^ (n - 1)) ≤ TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀`, strict positivity, two-sided uniform bounds `0 < c₁ ≤ surfaceDensityConst n s ≤ c₂` on `[s₀, 1)`, and uniform `exists_perimeter_ball_ge_uniform_of_isFractionalStationary` | `TauCeti.perimeter`, `TauCeti.HasLocallyFinitePerimeterOn`, `TauCeti.reducedBoundary`, `MeasureTheory.IsFractionalStationary`, `MeasureTheory.FractionalStationaryMonotonicityHypothesis` | Repaired $x \in \partial^* E$ binder backed by shifted half-space counterexample `perimeter_ball_origin_shifted_halfSpace_eq_zero`; joint satisfiability verified on the flat upper half-space in `upperHalfSpace_joint_nonvacuity` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Corollary 1.2 (`Final.tex`:234–238) | `Papers.arxiv_2406_04618.exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary`, `Papers.arxiv_2406_04618.exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_isFractionalStationary_smooth`, `Papers.arxiv_2406_04618.not_exists_fractionalSobolev_const_independent_of_p`, `Papers.arxiv_2406_04618.not_exists_fractionalSobolev_const_independent_of_p_stationary` | Source assumes independent $s, \alpha \in (0, 1)$, $1 \le p < n / \alpha$, $p^* = np / (n - \alpha p)$, $E \subset \mathbb{R}^{n+1}$ of locally finite perimeter and $s$-stationary, $u \in C_0^\infty(\partial^* E)$; Lean takes `1 ≤ n`, independent `{s α p : ℝ}` with `0 < s < 1`, `0 < α < 1`, `1 ≤ p`, `α * p < n`, `hmono : FractionalStationaryMonotonicityHypothesis`, `HasLocallyFinitePerimeterOn volume ⊤ E₀`, `IsFractionalStationary s E₀`, and smooth compactly supported (or bounded-support $L^\infty$ Borel) `u` | Source claims $\lVert u \rVert_{L^{p^*}(\partial^* E)} \le C [u]_{W^{\alpha, p}(\partial^* E)}$ with $C > 0$ depending only on $n, \alpha, s$; Lean proves existence of $C > 0$ depending on $n, s, \alpha, p$ (quantified before $E_0$ and $u$) and refutes $p$-independence via `not_exists_fractionalSobolev_const_independent_of_p_stationary` | `MeasureTheory.eLpNorm`, `Real.fractionalSobolevExp`, `MeasureTheory.gagliardoSeminorm`, `μHE[n]`, `TauCeti.reducedBoundary`, `MeasureTheory.IsFractionalStationary` | Independent exponents $s, \alpha \in (0, 1)$ preserved; necessary $p$-dependence proved on the flat upper half-space as $p \to (n / \alpha)^-$; joint non-vacuity verified with $s = 1/2 \neq 1/3 = \alpha$ in `upperHalfSpace_joint_nonvacuity` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 2 BV, `𝒬(Ω)`, `Per_s` Eq. (2.1), and `s`-stationarity Eq. (2.2) (`Final.tex`:250–281) | `Papers.arxiv_2406_04618.MemBVLoc`, `Papers.arxiv_2406_04618.nonlocalDomain`, `Papers.arxiv_2406_04618.nonlocalDomain_eq_union`, `Papers.arxiv_2406_04618.fractionalPerimeter_eq_half_lintegral_nonlocalDomain`, `MeasureTheory.testFieldFlow`, `MeasureTheory.IsFractionalStationaryOn`, `MeasureTheory.IsFractionalStationary` | Source defines $\mathrm{BV}_{\mathrm{loc}}$, $\mathcal{Q}(\Omega)$, restricted $s$-perimeter on measurable $E, \Omega \subset \mathbb{R}^n$, and $s$-stationarity along smooth compactly supported flows $\psi_T$; Lean generalizes to any finite-dimensional real inner product space $E$ and null-measurable $E_0, \Omega$ | Exact set decomposition $\mathcal{Q}(\Omega) = (\Omega \times \Omega) \cup (\Omega \times \Omega^c) \cup (\Omega^c \times \Omega)$, factor-$1/2$ and factor-$1/8$ integral identities for $\mathrm{Per}_s(E_0; \Omega)$, global autonomous ODE flow $\psi_T(x, 0) = x$, and half-space stationarity in `MeasureTheory.isFractionalStationary_halfSpace_gt` | `TauCeti.totalVariationOn`, `MeasureTheory.fractionalPerimeter`, `MeasureTheory.signedIndicator`, `TauCeti.globalSolution` | Canonical `TauCeti` BV and `PaperLib` fractional-perimeter carriers reused directly; `1 / 2` and `1 / 8` constants verified via `sq_sub_signedIndicator`; inhabited on open half-spaces | `GENERALIZES` |
| Theorem 3.1 (`Final.tex`:287–291, proved `Final.tex`:305–343) | `Papers.arxiv_2406_04618.setLIntegral_ball_prod_ball_le_interpolation`, `Papers.arxiv_2406_04618.setLIntegral_nonlocalDomain_ball_le_interpolation`, `Papers.arxiv_2406_04618.setLIntegral_nonlocalDomain_ball_center_le_interpolation`, `Papers.arxiv_2406_04618.not_setLIntegral_nonlocalDomain_ball_le_swapped_exponents` | Source assumes $s \in (0, 1)$, $R > 0$, $u \in \mathrm{BV}_{\mathrm{loc}}(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$, $\varepsilon \in (0, 3^{-s})$; Lean generalizes to any finite-dimensional real inner product space $E$, arbitrary ball center $x_0 \in E$, `s ∈ Ioo 0 1`, `R > 0`, `MemBVLoc volume u`, `ε ∈ Ioo 0 (3 ^ (-s))` | Display line 289 prints swapped exponents $\lVert u \rVert_{L^1}^s \lvert \nabla u \rvert^{1-s}$ while lines 317–341 prove $\lVert u \rVert_{L^1}^{1-s} \lvert \nabla u \rvert^{s}$; Lean proves the $(1 - s, s)$ interpolation inequality on `B_{2 ε^{-1/s} R}` with `C(n) / s` and refutes the swapped $(s, 1 - s)$ display for every $s \neq 1/2$ | `Papers.arxiv_2406_04618.MemBVLoc`, `Papers.arxiv_2406_04618.nonlocalDomain`, `TauCeti.totalVariationOn`, `MeasureTheory.eLpNorm` | Full parameter domain $\varepsilon \in (0, 3^{-s})$ and $L^1$–$\mathrm{BV}$ interpolation proved under standard Lean axioms; swapped display refuted by rescaled ball indicators | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Corollary 3.2 (`Final.tex`:297–301) | `Papers.arxiv_2406_04618.fractionalPerimeter_ball_le_interpolation`, `Papers.arxiv_2406_04618.fractionalPerimeter_ball_center_le_interpolation` | Source assumes $s \in (0, 1)$, $R > 0$, $E \subset \mathbb{R}^n$ of locally finite perimeter, $\varepsilon \in (0, 3^{-s})$; Lean generalizes to any finite-dimensional real inner product space $E$ and arbitrary ball center $x_0 \in E$ | Source and Lean both prove $\mathrm{Per}_s(E_0; B_R(x_0)) \le \frac{C(n)}{s} \bigl( \frac{1}{1-s} \min\{\lvert E_0 \cap B_{2 \varepsilon^{-1/s} R}(x_0) \rvert, \lvert B_{2 \varepsilon^{-1/s} R}(x_0) \setminus E_0 \rvert\}^{1-s} \mathrm{Per}^s(E_0; B_{2 \varepsilon^{-1/s} R}(x_0)) + \varepsilon R^{n-s} \bigr)$ | `MeasureTheory.fractionalPerimeter`, `TauCeti.perimeter`, `TauCeti.HasLocallyFinitePerimeterOn` | Direct specialization of Theorem 3.1 to $u = \chi_{E_0}$ and $u = \chi_{E_0^c}$ matching line 299 verbatim; used directly in Section 5 | `GENERALIZES` |
| Section 4 Extension Definitions Eqs. (4.1)–(4.2) (`Final.tex`:348–369) | `MeasureTheory.signedIndicator`, `MeasureTheory.upperHalfBall`, `MeasureTheory.csSetExtension`, `MeasureTheory.csEnergyDensity`, `MeasureTheory.csExtensionEnergyBall`, `MeasureTheory.csPhi` | Source defines $\widetilde{\chi}_E$, $P_{s/2}$, $U_E$, and $\Phi_{E, x}(R)$ on $\mathbb{R}^n$ for $s \in (0, 1)$; Lean defines them on any finite-dimensional real inner product space $E$ | Exact match of normalizing constant $a(n, s) = \Gamma((n+s)/2) / (\pi^{n/2} \Gamma(s/2))$ (`fracPoissonConst n (s / 2)`), half-ball $\widetilde{B}_R^+(x, 0)$, and scaling $R^{s - n} \int_{\widetilde{B}_R^+(x, 0)} t^{1-s} \lvert \nabla U_E \rvert^2$ | `TauCeti.RealFracSobolev.fracPoissonConst`, `TauCeti.RealFracSobolev.fracPoissonKernel`, `TauCeti.RealFracSobolev.csPoissonExtension` | Built directly on `TauCeti.RealFracSobolev` Poisson extension; blow-up scaling `csPhi_eq_blowup` and half-space constancy verified | `GENERALIZES` |
| Proposition 4.1 (`Final.tex`:371–373) | `MeasureTheory.FractionalStationaryMonotonicityHypothesis`, `MeasureTheory.monotoneOn_csPhi_halfSpace` | Source cites Theorem 3.4 of unrefereed preprint `arXiv:2402.04076` without proof for $s \in (0, 1)$, $E \subset \mathbb{R}^n$ $s$-stationary, $x \in \partial^* E$ | Represented as the explicit external preprint hypothesis predicate `MeasureTheory.FractionalStationaryMonotonicityHypothesis` (passed to Theorem 1.1 and Corollary 1.2, with no vacuous `P → P` wrapper theorem); unconditionally proved on all half-spaces via `MeasureTheory.monotoneOn_csPhi_halfSpace` | `MeasureTheory.IsFractionalStationary`, `TauCeti.reducedBoundary`, `MeasureTheory.csPhi` | Unrefereed preprint isolated as explicit `Prop` hypothesis binder (not a kernel axiom and not claimed as a proved theorem) | `EXTERNAL_PREPRINT_HYPOTHESIS` |
| Proposition 4.2 (`Final.tex`:377–381) and Eq. (4.4) in its proof (`Final.tex`:392–394) | `MeasureTheory.csExtensionEnergyBall_le_setLIntegral_gagliardo`, `MeasureTheory.caffarelli_roquejoffre_savin_extension_trace`, `Papers.arxiv_2406_04618.exists_csPhi_le_fractionalPerimeter_ball_two_mul`, `Papers.arxiv_2406_04618.exists_csPhi_le_sq_inv_fractionalPerimeter_ball_two_mul`, `Papers.arxiv_2406_04618.not_exists_csPhi_le_origin_ball_fractionalPerimeter`, `Papers.arxiv_2406_04618.exists_fractionalPoincareWirtinger_ball_two` | Source assumes $s \in (0, 1)$, $E \subset \mathbb{R}^n$ of locally finite perimeter, $x \in \partial^* E$, $R > 0$, writing $B_{2R}$ on line 379 instead of $B_{2R}(x)$; Lean proves the bound for all $1 \le n$ with `Metric.ball x (2 * R)` | Source states $\Phi_{E_0, x}(R) \le C(n) s^{-2} R^{s - n} \mathrm{Per}_s(E_0; B_{2R}(x))$; Lean proves both the sharper $s^{-1}$ estimate and the literal $s^{-2}$ bound, plus the direct fractional Poincaré–Wirtinger inequality Eq. (4.4) | `MeasureTheory.csPhi`, `MeasureTheory.fractionalPerimeter`, `TauCeti.HasLocallyFinitePerimeterOn`, `TauCeti.reducedBoundary` | Proved unconditionally under standard Lean axioms; centering at $x$ justified by `not_exists_csPhi_le_origin_ball_fractionalPerimeter` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Proposition 4.3 (`Final.tex`:429–437, including Eq. (4.5); proved `Final.tex`:537–547) | `MeasureTheory.caffarelli_roquejoffre_savin_blowup_phi_limit`, `Papers.arxiv_2406_04618.tendsto_csPhi_nhdsGT_zero_eq_csHalfSpacePhiConst_and_ge`, `Papers.arxiv_2406_04618.exists_csHalfSpacePhiConst_ge` | Source assumes $s \in (0, 1)$, $E \subset \mathbb{R}^n$ of locally finite perimeter, $x \in \partial^* E$; Lean proves the blow-up limit under standard Lean axioms on any finite-dimensional real inner product space $E$ (`1 ≤ n` for the $\mathbb{R}^n$ constant evaluation) | Source and Lean prove Eq. (4.5) $\lim_{R \to 0^+} \Phi_{E_0, x}(R) = \Phi_{\mathbb{R}^n_+, 0}(1) > 0$ with closed-form Gamma value `csHalfSpacePhiConst n s ≥ C(n) s / (1 - s)` | `MeasureTheory.csPhi`, `Papers.arxiv_2406_04618.csHalfSpacePhiConst`, `TauCeti.HasLocallyFinitePerimeterOn`, `TauCeti.reducedBoundary` | Proved unconditionally under standard Lean axioms combining De Giorgi blow-up with `ExtensionTrace`; sharpness of $x \in \partial^* E$ witnessed on $\emptyset$ | `GENERALIZES` |
| Lemma 4.4 (`Final.tex`:446–468) | `Papers.arxiv_2406_04618.csSetExtension_sub_eq_csPoissonExtension`, `Papers.arxiv_2406_04618.tendsto_csExtension_grad_sub_of_tendsto_symmDiff`, `Papers.arxiv_2406_04618.tendsto_csExtension_grad_sub_euclidean`, `Papers.arxiv_2406_04618.tendsto_csExtension_grad_sub_shiftedHalfSpace_witness` | Source assumes $s \in (0, 1)$, Borel sets $E_k \to E$ in $L^1_{\mathrm{loc}}(\mathbb{R}^n)$, and $\mathrm{Per}(E_k \setminus E; B), \mathrm{Per}(E \setminus E_k; B)$ uniformly bounded in $k$ on every ball $B$; Lean proves the Euclidean Borel statement and generalizes to null-measurable sets in any finite-dimensional real inner product space $E$ with `1 ≤ finrank ℝ E` | Source and Lean prove $\lim_{k \to +\infty} \int_{\widetilde{B}_R^+(x, 0)} y_{n+1}^{1-s} \lvert \nabla(U_{E_k} - U_E)(Y) \rvert^2 \dd Y = 0$ for all $x \in \mathbb{R}^n$ and $R > 0$ | `MeasureTheory.csSetExtension`, `MeasureTheory.upperHalfBall`, `TauCeti.perimeter`, `symmDiff` | Proved directly following lines 451–468 via `csExtensionEnergyBall_le_setLIntegral_gagliardo` + Theorem 3.1; non-degenerate shifted half-space witness proved | `GENERALIZES` |
| Lemma 4.5 (`Final.tex`:472–476) and Eq. (4.6) in its proof (`Final.tex`:482–530) | `Papers.arxiv_2406_04618.stdHalfSpace`, `Papers.arxiv_2406_04618.csHalfSpaceProfile`, `Papers.arxiv_2406_04618.csHalfSpacePhiConst`, `Papers.arxiv_2406_04618.csSetExtension_stdHalfSpace_eq`, `Papers.arxiv_2406_04618.csEnergyDensity_stdHalfSpace_eq`, `Papers.arxiv_2406_04618.csPhi_stdHalfSpace_eq`, `Papers.arxiv_2406_04618.csPhi_halfSpace_eq` | Source assumes $s \in (0, 1)$ on $\mathbb{R}^n_+ = \{x_n > 0\}$; Lean proves Eq. (4.6) for all $s > 0$, $m \in \mathbb{N}$ ($n = m + 1 \ge 1$) and the half-ball energy for $s \in (0, 1)$ on arbitrary unit-normal half-spaces and radii $R > 0$ | Source and Lean match verbatim both Eq. (4.6) $U_{\mathbb{R}^n_+}(X) = -\frac{2 \Gamma((s+1)/2)}{\pi^{1/2} \Gamma(s/2)} h(x_n / x_{n+1})$ and $\Phi_{\mathbb{R}^n_+, 0}(1) = \frac{2 \pi^{n/2 - 1} \Gamma((s+1)/2) \Gamma((1-s)/2)}{\Gamma(s/2) \Gamma((n-s)/2 + 1)}$ | `Papers.arxiv_2406_04618.stdHalfSpace`, `MeasureTheory.csSetExtension`, `MeasureTheory.csPhi`, `Real.Gamma` | Exact match of `Final.tex` lines 474 and 482 under standard Lean axioms | `GENERALIZES` |

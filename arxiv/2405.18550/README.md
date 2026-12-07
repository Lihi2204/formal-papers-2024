# Unisolvence of Unsymmetric Random Kansa Collocation (`arXiv:2405.18550v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alvise Sommariva and Marco Vianello, *Unisolvence of unsymmetric random Kansa collocation by Gaussians and other analytic RBF vanishing at infinity* (`arXiv:2405.18550v1`, 2024-05-28), based on the staged source `main.tex`.

## Source & Attribution

- **Title**: *Unisolvence of unsymmetric random Kansa collocation by Gaussians and other analytic RBF vanishing at infinity*
- **Author(s)**: Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2024 Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: [`https://arxiv.org/abs/2405.18550`](https://arxiv.org/abs/2405.18550) (`arXiv:2405.18550v1`, 2024-05-28; arXiv math.NA)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules ([`Papers/arxiv_2405_18550.lean`](Papers/arxiv_2405_18550/) and `Papers/arxiv_2405_18550/*.lean`) and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint (with the three intermediate proof repairs documented under [`## Formalization Notes`](#formalization-notes) and [`Counterexamples.lean`](Papers/arxiv_2405_18550/Counterexamples.lean)). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For any dimension `d ≥ 2`, shape parameter `ε > 0`, and radial profile `φ : ℝ → ℝ` that belongs to `C²([0, ∞))`, is real-analytic on `(0, ∞)`, vanishes together with `ℓ(r) = φ''(r) + φ'(r)/r` as `r → ∞`, has finite nonzero origin limit `L = lim_{r → 0⁺} ℓ(r) ≠ 0`, and yields nonsingular radial-basis interpolation matrices on distinct node sets:

- [`Setup.lean`](Papers/arxiv_2405_18550/Setup.lean) formalizes the unsymmetric Kansa block matrix `kansaMatrix`, its equivalence with the discretized Dirichlet–Poisson collocation system for `kansaTrial`, the `n = 0` determinant reduction `det_kansaMatrix_zero`, the bordered matrix `borderKansaMatrix` for the inductive step `n → n + 1`, its joint continuity, its real-analyticity on `(Set.range P ∪ Set.range Q)ᶜ`, and its limit along `Filter.cocompact`.
- [`Theorem1.lean`](Papers/arxiv_2405_18550/Theorem1.lean) proves Theorem 1 (`kansaMatrix_nonsingular_ae_of_absolutelyContinuous`, `kansaMatrix_nonsingular_ae`, `kansaCollocation_existsUnique_ae`) establishing almost-sure nonsingularity of `K_n` and almost-sure unique solvability of the collocation system for every `n : ℕ` and every injective boundary tuple `Q`, together with a canonical countably infinite product-space realization via `Measure.infinitePi` (`infinitePi_densityMeasure_kansaMatrix_nonsingular_ae`).
- [`Corollary1.lean`](Papers/arxiv_2405_18550/Corollary1.lean) proves Corollary 1 for Gaussian RBFs (`φ(r) = exp(-r^2)`), Generalized Inverse Multiquadrics (`φ(r) = (c^2 + r^2)^β` for `β < 0`, `c ≠ 0`, including unit shift `c = 1`, standard IMQ `β = -1/2`, and Inverse Quadratic `β = -1`), and Matérn RBFs (`ν > 1`, including half-integer smoothness `ν = k + 1/2` for `k ≥ 1`), along with a joint intended-domain inhabitation witness (`intended_domain_kansa_unisolvence_witness`) on the open unit ball `Metric.ball 0 1 ⊂ ℝ²`.
- [`Counterexamples.lean`](Papers/arxiv_2405_18550/Counterexamples.lean) provides compiling non-degenerate counterexamples and repaired statements for three intermediate proof discrepancies in the source preprint documented in [`## Formalization Notes`](#formalization-notes).

## Module Structure and Source Correspondence

Root module: [`Papers/arxiv_2405_18550.lean`](Papers/arxiv_2405_18550/) (`'Papers.arxiv_2405_18550'`, all declarations in `namespace Papers.arxiv_2405_18550`).

| Module | Source section (`main.tex`) | Key Lean declarations |
| :--- | :--- | :--- |
| [`Setup.lean`](Papers/arxiv_2405_18550/Setup.lean) | Section 1 (`\label{poisson}`, lines 70–136) & Section 2 setup (lines 143–196) | `kansaBasis`, `kansaTrial`, `kansaMatrix`, `kansaMatrix_mulVec_elim`, `kansaCollocation_existsUnique_of_det_ne_zero`, `rbfInterpMatrix`, `det_kansaMatrix_zero`, `borderKansaMatrix`, `det_kansaMatrix_snoc_eq_det_borderKansaMatrix`, `continuous_det_borderKansaMatrix_prod`, `analyticOnNhd_det_borderKansaMatrix`, `tendsto_det_borderKansaMatrix_cocompact` |
| [`Theorem1.lean`](Papers/arxiv_2405_18550/Theorem1.lean) | Section 2, Theorem 1 (lines 143–216) | `densityMeasure`, `isProbabilityMeasure_densityMeasure`, `kansaMatrix_nonsingular_ae_of_absolutelyContinuous`, `kansaMatrix_nonsingular_ae`, `kansaCollocation_existsUnique_ae`, `infinitePi_densityMeasure_ae_mem`, `infinitePi_densityMeasure_kansaMatrix_nonsingular_ae` |
| [`Corollary1.lean`](Papers/arxiv_2405_18550/Corollary1.lean) | Section 2, Corollary 1 (lines 222–246) & joint non-vacuity witness | `kansaMatrix_nonsingular_ae_gaussian`, `kansaCollocation_existsUnique_ae_gaussian`, `kansaMatrix_nonsingular_ae_gimq`, `kansaMatrix_nonsingular_ae_gimq_one`, `kansaMatrix_nonsingular_ae_imq`, `kansaMatrix_nonsingular_ae_iq`, `kansaMatrix_nonsingular_ae_matern`, `kansaMatrix_nonsingular_ae_matern_one`, `kansaMatrix_nonsingular_ae_matern_halfInt`, `intended_domain_kansa_unisolvence_witness` |
| [`Counterexamples.lean`](Papers/arxiv_2405_18550/Counterexamples.lean) | Repaired formulas and counterexamples for [`## Formalization Notes`](#formalization-notes) | `kansaBasis_laplacian_eq_off_center`, `kansaBasis_laplacian_self_eq_dim_div_two`, `erratum1_radialLaplacian_dim_three_counterexample`, `erratum1_limit_det_dim_three_counterexample`, `erratum2_gaussian_origin_limit_sign`, `erratum3_singular_set_boundary_counterexample` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2405_18550'
lake exe axioms --module 'Papers.arxiv_2405_18550'
```

## Formalization Notes

The items below record intermediate statement discrepancies encountered while formalizing Alvise Sommariva and Marco Vianello, *Unisolvence of unsymmetric random Kansa collocation by Gaussians and other analytic RBF vanishing at infinity* (`arXiv:2405.18550v1`, staged 2024-05-28 source in `main.tex`). None of these discrepancies affect the validity of Theorem 1 or Corollary 1 once the intermediate formulas and domains are repaired.

### 1. Two-dimensional radial Laplacian formulas stated in general dimension `d ≥ 2`

- **Source location (`arXiv:2405.18550v1`, 2024-05-28)**: Section 2, proof of Theorem 1 (lines 161, 176, 187, and 190).
- **Statement discrepancy**: For $\phi_A(P) = \phi(\varepsilon \|P - A\|_2)$ on $\mathbb{R}^d$ ($d \ge 2$), the proof writes
  $$\Delta \phi_A(P) = \varepsilon^2 \bigl(\phi''(\varepsilon\|P-A\|_2) + \phi'(\varepsilon\|P-A\|_2)/(\varepsilon\|P-A\|_2)\bigr) = \varepsilon^2 \ell(\varepsilon\|P-A\|_2),$$
  $\Delta \phi_A(A) = \varepsilon^2 \ell(0)$, and $\det(L) = \varepsilon^2 \ell(0)\det(K_n)$ for general $d \ge 2$. In dimension $d$, the radial Laplacian carries an angular factor $(d - 1)$ off the center and a factor $d / 2$ at the center:
  $$\Delta \phi_A(P) = \varepsilon^2 \left(\phi''(\varepsilon\|P-A\|_2) + (d - 1)\frac{\phi'(\varepsilon\|P-A\|_2)}{\varepsilon\|P-A\|_2}\right) \quad (P \ne A), \qquad \Delta \phi_A(A) = \varepsilon^2 \frac{d}{2} L,$$
  where $L = \lim_{r \to 0^+} (\phi''(r) + \phi'(r)/r)$, so $\det(L) = \varepsilon^2 (d / 2) L \det(K_n)$. The two-dimensional formulas coincide with the $d$-dimensional ones only when $d = 2$.
- **Counterexample ([`Counterexamples.lean`](Papers/arxiv_2405_18550/Counterexamples.lean))**: In [`Papers.arxiv_2405_18550.erratum1_radialLaplacian_dim_three_counterexample`](Papers/arxiv_2405_18550/Counterexamples.lean) and [`Papers.arxiv_2405_18550.erratum1_limit_det_dim_three_counterexample`](Papers/arxiv_2405_18550/Counterexamples.lean), on `EuclideanSpace ℝ (Fin 3)` (`d = 3 ≥ 2`) with the unit Gaussian profile $\phi(r) = e^{-r^2}$ (satisfying all assumptions of Theorem 1) and $\varepsilon = 1$:
  1. at the center $0$, $\Delta \phi_0(0) = -6$, whereas $\varepsilon^2 \ell(0) = -4 \ne -6$;
  2. off the center at $P = (1, 0, 0)$, $\Delta \phi_0(P) = -2 e^{-1}$, whereas $\varepsilon^2 \ell(1) = 4 e^{-1}(1^2 - 1) = 0 \ne -2 e^{-1}$;
  3. on $\Omega = B(0, 1) \subset \mathbb{R}^3$ with $n = 1$, $m = 1$, $P_0 = 0 \in \Omega$, and $Q_0 = (1, 0, 0) \in \partial\Omega$, $\det(K_1) = 2 e^{-2} - 6 \ne 0$ and $\lim_{\|x\| \to \infty} \det K(x) = -6 \det(K_1)$, which differs from both $-4 \det(K_1)$ and $4 \det(K_1)$.
- **Repaired formalization**: [`Papers.arxiv_2405_18550.kansaBasis_laplacian_eq_off_center`](Papers/arxiv_2405_18550/Counterexamples.lean), [`Papers.arxiv_2405_18550.kansaBasis_laplacian_self_eq_dim_div_two`](Papers/arxiv_2405_18550/Counterexamples.lean), and [`Papers.arxiv_2405_18550.tendsto_det_borderKansaMatrix_cocompact`](Papers/arxiv_2405_18550/Setup.lean) carry the exact $(d - 1)$ and $d / 2$ dimension factors for every $d \ge 2$ (and every finite-dimensional real inner-product space $E$). Because $d / 2 > 0$ for all $d \ge 2$, the nonvanishing $\varepsilon^2 (d / 2) L \ne 0$ still holds whenever $L \ne 0$.

### 2. Sign of `ℓ(0)` for Gaussian radial basis functions

- **Source location (`arXiv:2405.18550v1`, 2024-05-28)**: Section 2, proof of Corollary 1, Gaussian item (line 230).
- **Statement discrepancy**: For $\phi(r) = e^{-r^2}$, the text writes $\ell(r) = 4 e^{-r^2}(r^2 - 1)$ and $\ell(0) = 4$, whereas evaluating at $r = 0$ gives $\ell(0) = 4 e^0 (0 - 1) = -4$.
- **Counterexample ([`Counterexamples.lean`](Papers/arxiv_2405_18550/Counterexamples.lean))**: [`Papers.arxiv_2405_18550.erratum2_gaussian_origin_limit_sign`](Papers/arxiv_2405_18550/Counterexamples.lean) proves both $4 e^{-0^2}(0^2 - 1) = -4 \ne 4$ and $\lim_{r \to 0^+} (\phi''(r) + \phi'(r)/r) = -4$ (and hence non-convergence to $4$).
- **Repaired formalization**: [`Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_gaussian`](Papers/arxiv_2405_18550/Corollary1.lean) uses the origin limit $L = -4 \ne 0$.

### 3. Singular set of `F(P) = det K(P)` omits boundary collocation centers

- **Source location (`arXiv:2405.18550v1`, 2024-05-28)**: Section 2, proof of Theorem 1 (line 196).
- **Statement discrepancy**: Line 196 asserts that $F(P) = \det(K(P))$ belongs to $H(\mathbb{R}^d \setminus \{P_1, \dots, P_n\})$. However, the bordered row and column of $K(P)$ also contain $\psi_k(P) = \phi_\varepsilon(\|P - Q_k\|_2)$ and $\Delta\psi_k(P)$ for each boundary center $Q_k \in \partial\Omega$ ($1 \le k \le m$), which need not be smooth across $P = Q_k$. Thus $F(P)$ is real-analytic on the open connected set $\mathbb{R}^d \setminus (\{P_1, \dots, P_n\} \cup \{Q_1, \dots, Q_m\})$, and the finite union $\{P_1, \dots, P_n\} \cup \{Q_1, \dots, Q_m\}$ still has Lebesgue measure zero.
- **Counterexample ([`Counterexamples.lean`](Papers/arxiv_2405_18550/Counterexamples.lean))**: In [`Papers.arxiv_2405_18550.erratum3_singular_set_boundary_counterexample`](Papers/arxiv_2405_18550/Counterexamples.lean), on $\Omega = B(0, 1) \subset \mathbb{R}^2$ with $n = 1$, $m = 1$, interior point $P_0 = (0, 0) \in \Omega$, boundary point $Q_0 = (1, 0) \in \partial\Omega$, $\varepsilon = 1$, and the Matérn-$3/2$ profile $\phi(r) = (1 + r)e^{-r}$ (satisfying all hypotheses of Theorem 1 with $\nu = 3/2 > 1$), $\det(K_1) = 2 e^{-2} - 2 \ne 0$ and $Q_0 \notin \{P_0\}$, yet along the ray $x(t) = Q_0 + t Q_0$, $t \mapsto \det K(x(t))$ has right derivative $6 - 12 e^{-2}$ and left derivative $-6$ at $t = 0$, so $x \mapsto \det K(x)$ is neither differentiable nor real-analytic at $Q_0$.
- **Repaired formalization**: [`Papers.arxiv_2405_18550.analyticOnNhd_det_borderKansaMatrix`](Papers/arxiv_2405_18550/Setup.lean) proves real-analyticity of $x \mapsto \det K(x)$ on `(Set.range P ∪ Set.range Q)ᶜ`, and [`Papers.arxiv_2405_18550.kansaMatrix_nonsingular_ae_of_absolutelyContinuous`](Papers/arxiv_2405_18550/Theorem1.lean) subtracts the finite set `Set.range P ∪ Set.range Q` of Lebesgue measure zero.

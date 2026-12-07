# Unisolvence of Random Kansa Collocation by Thin-Plate Splines (`arXiv:2403.06646v1`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), of Francesco Dell'Accio, Alvise Sommariva, and Marco Vianello, *"Unisolvence of
random Kansa collocation by Thin-Plate Splines for the Poisson equation"* (`arXiv:2403.06646v1`,
submitted 2024-03-11; updated as `arXiv:2403.06646v2` on 2024-03-26).

## Source & Attribution

- **Title**: *Unisolvence of random Kansa collocation by Thin-Plate Splines for the Poisson equation*
- **Author(s)**: Francesco Dell'Accio, Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2024 Francesco Dell'Accio, Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06646 (`arXiv:2403.06646v2`, submitted 2024-03-11; `v2` updated 2024-03-26); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, equations, and theorems in Sections 1–2 of
`main.tex` are formalized without `sorry` or extra axioms:

1. **Thin-Plate Spline (TPS) kernel, Laplacian, and Kansa collocation system** (`Defs.lean`):
   - Radial TPS kernel $\phi_A(P) = \|P - A\|_2^{2\nu} \log \|P - A\|_2$ ($\nu \ge 1$), symmetry,
     diagonal vanishing, global continuity, and off-center real analyticity.
   - Radial TPS Laplacian kernel $\Delta\phi_A(P) = 4\nu \|P - A\|_2^{2(\nu-1)}(\nu \log \|P - A\|_2
     + 1)$ off the center and $0$ on the diagonal, off-center real analyticity, and exact
     agreement with the Euclidean Laplacian `Δ` (`laplacian_tpsKernel_of_ne` for all $\nu \ge 1$ and
     $P \neq A$; `laplacian_tpsKernel_eq` everywhere for $\nu \ge 2$).
   - Kansa collocation ansatz `tpsAnsatz` and block matrix `kansaMatrix`, equivalence between the
     collocation PDE system and `kansaMatrix ν P Q *ᵥ Sum.elim c d = Sum.elim f g`
     (`kansaMatrix_mulVec_iff`), and unique solvability when `(kansaMatrix ν P Q).det ≠ 0`
     (`kansaCollocation_existsUnique_of_det_ne_zero`).
   - Planar domains `AnalyticBoundaryDomain` ($\Omega \subset \mathbb{R}^2$ open, connected,
     bounded, with boundary $\partial\Omega = \gamma([a, b])$ parametrized by a regular closed
     real-analytic curve $\gamma$), equipped with the normalized uniform domain probability measure
     `uniformDomainMeasure` and normalized arclength boundary probability measure `arclengthMeasure`.
2. **Bordered matrix quadratic formula and base cases $N = 2, 3$** (`BaseCases.lean`):
   - Exact quadratic determinant identity `det_bordered_eq_quadratic` and entrywise analyticity of
     determinants `analyticAt_det_of_entries`.
   - Zero product Lebesgue measure of the singular locus `singularConfigSet D ν n m` for all $N = 2$
     configurations `(2, 0)`, `(1, 1)`, `(0, 2)` and all $N = 3$ configurations `(3, 0)`, `(0, 3)`,
     `(2, 1)`, `(1, 2)`.
3. **Inductive step and complete induction** (`InductiveStep.lean`):
   - Inductive step from $N \ge 3$ to $N + 1$ (`volume_singularConfigSet_succ_left`,
     `volume_singularConfigSet_succ_right`) and complete induction `volume_singularConfigSet_eq_zero`
     for all $N = n + m \ge 2$ and $\nu \ge 1$.
4. **Main Theorems 1 and 2, and joint-hypothesis witnesses** (`MainTheorems.lean`):
   - **Theorem 2**: Almost-sure nonsingularity, invertibility (`IsUnit`), and unique solvability of
     `kansaMatrix` under independent sampling from any $L^1_+(\Omega)$ probability density $\sigma$
     (integrable and almost-everywhere nonnegative on $\Omega$) and any $L^1_+(a, b)$ probability
     density $w$ (integrable and almost-everywhere nonnegative on $(a, b)$)
     (`kansaMatrix_ae_nonsingular_of_density`, `kansaMatrix_ae_isUnit_of_density`,
     `kansaCollocation_ae_existsUnique_of_density`, `kansaCollocation_ae_existsUnique_of_density_fun`).
   - **Theorem 1**: Almost-sure nonsingularity, invertibility (`IsUnit`), and unique solvability of
     `kansaMatrix` under independent uniform interior sampling on $\Omega$ and arclength boundary
     sampling on $\partial\Omega$ (`kansaMatrix_ae_nonsingular_uniform`,
     `kansaMatrix_ae_isUnit_uniform`, `kansaCollocation_ae_existsUnique_uniform`,
     `kansaCollocation_ae_existsUnique_uniform_fun`).
   - Concrete intended-domain joint-hypothesis witnesses `witness_kansaCollocation_ae_existsUnique_uniform`
     and `witness_kansaCollocation_ae_existsUnique_of_density`.
5. **Intended-domain witnesses, tilt densities, and proof-step counterexamples** (`Witnesses.lean`):
   - Explicit `AnalyticBoundaryDomain` instances for the open unit disk (`unitDiskDomain`) and an
     ellipse (`ellipseDomain`), concrete nonsingular collocation configurations
     (`unitDiskDomain_two_point_nonsingular`), non-constant $L^1_+$ probability densities
     (`unitDiskTiltDensity`, `intervalTiltDensity`), and compiling counterexamples for the two
     proof-step discrepancies recorded under `## Formalization Notes`.

## Formalization Notes

While Theorems 1 and 2 of `main.tex` (`arXiv:2403.06646v1`,
submitted 2024-03-11; `v2` updated 2024-03-26) hold unconditionally for all $\nu \ge 1$ and
$N = n + m \ge 2$, formalizing Section 2 in detail surfaced two proof-step discrepancies in the
source argument:

1. **Inductive-step minor and index boundary at $N = 2 \to N = 3$**
   (`main.tex`, Section 2, lines 175–177 and 274–342, equations
   `\label{F}` and `\label{G}`, `arXiv:2403.06646v1`):
   - *Observation*: The proof of Theorem 1 inducts on $N = n + m$ starting from the base case
     $N = 2$ and invokes the bordered-matrix representations (7) for adding a boundary
     point and (8) for adding an interior point, asserting at line 298 that
     $\det(K_{N-1}) \neq 0$ holds almost surely by the inductive hypothesis and at line 342 that
     $\delta_{N-1} \neq 0$ holds almost surely by the inductive hypothesis. When $N = 2$, $N - 1 = 1$,
     and the $1 \times 1$ Kansa matrix $K_1 = (0)$ (for one interior node or one boundary node) has
     $\det(K_1) = 0$ identically for every configuration on every domain $\Omega$. In addition,
     adding a boundary point when $m = 0$ (`(2, 0) → (2, 1)`) has no index $\ell \in \{1, \dots, m\}$
     in `\label{F}`, and adding an interior point when $n = 0$ (`(0, 2) → (1, 2)`) has no index
     $n \ge 1$ in `\label{G}`.
   - *Lean counterexamples*: `Papers.arxiv_2403_06646.erratum_kansaMatrix_one_interior_det_zero`,
     `Papers.arxiv_2403_06646.erratum_kansaMatrix_one_boundary_det_zero`, and
     `Papers.arxiv_2403_06646.unitDiskDomain_one_node_singular_witness` in
     `Papers/arxiv_2403_06646/Witnesses.lean` establish that
     `(kansaMatrix ν ![P₁] ![]).det = 0` and `(kansaMatrix ν ![] ![unitDiskDomain.γ t₁]).det = 0`
     identically, including for $P_1 = 0 \in \mathrm{unitDiskDomain}.\Omega$ and
     $t_1 = \pi \in (0, 2\pi)$.
   - *Repaired proof*: All four configurations at $N = 3$ — `(3, 0)`, `(0, 3)`, `(2, 1)`, and
     `(1, 2)` — are proved directly in `Papers/arxiv_2403_06646/BaseCases.lean`
     (`volume_singularConfigSet_three_zero`, `volume_singularConfigSet_zero_three`,
     `volume_singularConfigSet_two_one`, `volume_singularConfigSet_one_two`). For $N + 1 \ge 4$,
     $n + m \ge 4$ guarantees $\max(n, m) \ge 2$, so `volume_singularConfigSet_succ_left` (when
     $n \ge 2$) and `volume_singularConfigSet_succ_right` (when $m \ge 2$) in
     `Papers/arxiv_2403_06646/InductiveStep.lean` always reduce to $N - 1 \ge 2$ with a valid minor
     index.

2. **Unit-circle zero locus of $\phi_1(Q_1)$ in the $N = 2, n = m = 1$ base case**
   (`main.tex`, Section 2, line 205, `arXiv:2403.06646v1`):
   - *Observation*: In the $N = 2$, $n = 1, m = 1$ case, $\det(K_2) = -\phi_1(Q_1)\Delta\psi_1(P_1)$,
     and line 205 states that $\phi_1(Q_1) \neq 0$ because $P_1 \neq Q_1$. However,
     $\phi_1(Q_1) = \|P_1 - Q_1\|_2^{2\nu}\log(\|P_1 - Q_1\|_2)$ also vanishes whenever
     $\|P_1 - Q_1\|_2 = 1$, even for distinct $P_1 \in \Omega$ and $Q_1 \in \partial\Omega$.
   - *Lean counterexample*: `Papers.arxiv_2403_06646.erratum_tpsKernel_unit_dist_zero` in
     `Papers/arxiv_2403_06646/Witnesses.lean` constructs $P_1 = (0, 0) \in \mathrm{unitDiskDomain}.\Omega$
     and $Q_1 = \mathrm{unitDiskDomain}.\gamma(0) = (1, 0) \in \partial(\mathrm{unitDiskDomain}.\Omega)$,
     proving $P_1 \neq Q_1$, $\|P_1 - Q_1\|_2 = 1$, `tpsKernel ν P₁ Q₁ = 0`, and
     `(kansaMatrix ν ![P₁] ![Q₁]).det = 0`.
   - *Repaired proof*: Because the unit circle around $Q_1$ has 2D Lebesgue measure zero and
     $P \mapsto \Phi_\nu(P, Q_1)\Delta\Phi_\nu(P, Q_1)$ is real-analytic on
     $\mathbb{R}^2 \setminus \{Q_1\}$ and nonzero at $P_0 = Q_1 + e^{-2/\nu}(1, 0)$, the almost-sure
     nonsingularity of $K_2$ holds unconditionally
     (`Papers.arxiv_2403_06646.volume_singularConfigSet_one_one` in
     `Papers/arxiv_2403_06646/BaseCases.lean`).

## Module Map

| Source Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Root umbrella | `Papers/arxiv_2403_06646.lean` | Re-exports `Defs`, `BaseCases`, `InductiveStep`, `Witnesses`, `MainTheorems` |
| Section 1–2 definitions, Eq. (1)–(6) | `Papers/arxiv_2403_06646/Defs.lean` | `tpsKernel`, `tpsLaplacianKernel`, `tpsAnsatz`, `kansaMatrix`, `kansaMatrix_mulVec_iff`, `AnalyticBoundaryDomain`, `uniformDomainMeasure`, `arclengthMeasure`, `singularConfigSet` |
| Section 2 bordered expansion & $N = 2, 3$ base cases | `Papers/arxiv_2403_06646/BaseCases.lean` | `det_bordered_eq_quadratic`, `analyticAt_det_of_entries`, `volume_singularConfigSet_two_zero`, `volume_singularConfigSet_one_one`, `volume_singularConfigSet_zero_two`, `volume_singularConfigSet_three_zero`, `volume_singularConfigSet_zero_three`, `volume_singularConfigSet_two_one`, `volume_singularConfigSet_one_two` |
| Section 2 inductive step & complete induction ($N \ge 2$) | `Papers/arxiv_2403_06646/InductiveStep.lean` | `volume_singularConfigSet_succ_left`, `volume_singularConfigSet_succ_right`, `volume_singularConfigSet_eq_zero` |
| Section 2 Main Theorems 1 and 2 | `Papers/arxiv_2403_06646/MainTheorems.lean` | `KansaSample`, `kansaPiEquivProd`, `kansaMatrix_ae_nonsingular_of_absolutelyContinuous`, `kansaMatrix_ae_nonsingular_of_density`, `kansaMatrix_ae_isUnit_of_density`, `kansaMatrix_ae_nonsingular_uniform`, `kansaMatrix_ae_isUnit_uniform`, `kansaCollocation_ae_existsUnique_uniform`, `kansaCollocation_ae_existsUnique_of_density`, `witness_kansaCollocation_ae_existsUnique_uniform`, `witness_kansaCollocation_ae_existsUnique_of_density` |
| Concrete domains, tilt densities & proof-step counterexamples | `Papers/arxiv_2403_06646/Witnesses.lean` | `unitDiskDomain`, `ellipseDomain`, `unitDiskDomain_two_point_nonsingular`, `erratum_kansaMatrix_one_interior_det_zero`, `erratum_kansaMatrix_one_boundary_det_zero`, `unitDiskDomain_one_node_singular_witness`, `erratum_tpsKernel_unit_dist_zero`, `unitDiskTiltDensity`, `intervalTiltDensity` |

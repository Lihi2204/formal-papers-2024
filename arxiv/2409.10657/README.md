# Underapproximating Safe Domains of Attraction for Discrete-Time Systems (`arXiv:2409.10657`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Serry and Jun Liu, *"Underapproximating Safe Domains of Attraction for Discrete-Time Systems Using Implicit Representations of Backward Reachable Sets"* (`arXiv:2409.10657`).

## Formalization Notes

The notes below record two minor positivity boundary conditions in Section VI (*Initial Safe Region of Attraction*) of Mohamed Serry and Jun Liu, *"Underapproximating Safe Domains of Attraction for Discrete-Time Systems Using Implicit Representations of Backward Reachable Sets"* (`arXiv:2409.10657`, https://arxiv.org/abs/2409.10657). All numbered results in Sections II–V (Lemma 1 and Theorems 2–6) hold as stated without modification.

---

### 1. Coordinatewise Positivity of the Hyper-Rectangle Radius $R_{\mathcal{B}}$ (Section VI, `main.tex` lines 433, 472–476)

- **Source text (`arXiv:2409.10657`, `main.tex` lines 433 and 472–476)**:
  Section VI selects a hyper-rectangle $\mathcal{B} = \llbracket -R_{\mathcal{B}}, R_{\mathcal{B}} \rrbracket \subseteq \mathcal{X}$ with vector radius $R_{\mathcal{B}} \in \mathbb{R}_+^n \setminus \{0_n\}$, defines
  $$c_2 := \min_{i \in [1; n]} \frac{R_{\mathcal{B}, i}^2}{P_{i,i}^{-1}}, \qquad c = \min\{c_1, c_2\},$$
  and requires $c \in \mathbb{R}_+ \setminus \{0\}$ so that the $1$-sublevel set $\mathcal{V} = \{x \in \mathbb{R}^n \mid x^\intercal P x / c \le 1\}$ is a safe region of attraction within $\mathcal{X}$.
- **Note**:
  For $n \ge 2$, the condition $R_{\mathcal{B}} \in \mathbb{R}_+^n \setminus \{0_n\}$ permits some coordinate $R_{\mathcal{B}, i}$ to be zero while another coordinate is positive (for instance, $R_{\mathcal{B}} = (1, 0)^\intercal \in \mathbb{R}_+^2 \setminus \{0_2\}$). Whenever $R_{\mathcal{B}, i} = 0$ for at least one coordinate $i$, the minimum $c_2$ equals $0$, forcing $c = \min\{c_1, c_2\} \le 0$ and collapsing $\{x \in \mathbb{R}^n \mid x^\intercal P x \le c\}$ to at most $\{0_n\}$, which has empty interior in $\mathbb{R}^n$ and therefore cannot be a safe region of attraction.
- **Formal witness satisfying all standing assumptions**:
  `Papers.arxiv_2409_10657.ellipsoidal_zero_coord_radius_counterexample` (`Papers/arxiv_2409_10657/EllipsoidalROA.lean`) constructs the smooth nonlinear system $f(x_1, x_2) = (x_1 / 2 + x_1^2 / 4,\; x_2 / 2 + x_2^2 / 4)$ on $\mathcal{X} = [-1, 1]^2 \subseteq \mathbb{R}^2$ with $Q = I_2$ and $P = \frac{4}{3} I_2$, verifies Assumptions 1, 2, 3, and 5 together with $(Df(0))^\intercal P Df(0) - P = -Q$, and shows that $R_{\mathcal{B}} = (1, 0)^\intercal \in \mathbb{R}_+^2 \setminus \{0_2\}$ satisfies $\llbracket -R_{\mathcal{B}}, R_{\mathcal{B}} \rrbracket \subseteq \mathcal{X}$ while giving $c_2 = 0$ and $\neg\,\mathrm{IsSafeROA}\ f\ \mathcal{X}\ \{x \mid x^\intercal P x \le c\}$ for every $c \le c_2$.
- **Resolution in Lean**:
  In `Papers.arxiv_2409_10657.isSafeROA_ellipsoidal` and `Papers.arxiv_2409_10657.exists_pos_hyperRect_subset`, $R_{\mathcal{B}}$ is taken in $(\mathbb{R}_+ \setminus \{0\})^n$ (coordinatewise strict positivity $\forall i,\, 0 < R_{\mathcal{B}, i}$), which always exists whenever $0_n \in \mathrm{int}(\mathcal{X})$ and guarantees $c_2 > 0$.

---

### 2. Nonzero Remainder Bound $\eta_{\mathcal{B}}$ in the Quadratic Threshold $c_1$ (Section VI, `main.tex` lines 434–436, 464–465)

- **Source text (`arXiv:2409.10657`, `main.tex` lines 434–436 and 464–465)**:
  Section VI chooses $\eta_{\mathcal{B}} \in \mathbb{R}_+^n$ satisfying $|h(x)| \le \frac{\|x\|^2}{2} \eta_{\mathcal{B}}$ on $\mathcal{B}$ (where $h(x) = f(x) - Df(0) x$) and defines
  $$c_1 := \frac{(-\beta + \sqrt{\beta^2 + 4\alpha d})^2}{(2\alpha)^2}, \qquad \alpha := \frac{\|P\|\,\|\eta_{\mathcal{B}}\|^2}{4\,\underline{\lambda}(P)}.$$
- **Note**:
  When $f$ coincides with its linearization $Df(0)$ on $\mathcal{B}$, the remainder $h$ and the Hessian of $f$ vanish identically on $\mathcal{B}$, so $\eta_{\mathcal{B}} = 0_n \in \mathbb{R}_+^n$ satisfies $|h(x)| \le \frac{\|x\|^2}{2}\eta_{\mathcal{B}}$ on $\mathcal{B}$ while giving $\alpha = 0$ and vanishing denominator $(2\alpha)^2 = 0$ in the quadratic-root formula for $c_1$.
- **Formal witness satisfying all standing assumptions**:
  `Papers.arxiv_2409_10657.ellipsoidal_zero_hessian_bound_alpha_eq_zero` (`Papers/arxiv_2409_10657/EllipsoidalROA.lean`) verifies on $\mathbb{R}^2$ with $f(x) = \frac{1}{2} x$, $\mathcal{X} = [-1, 1]^2$, $R_{\mathcal{B}} = (1, 1)^\intercal$, $Q = I_2$, and $P = \frac{4}{3} I_2$ that Assumptions 1, 2, 3, and 5 hold, $\eta_{\mathcal{B}} = 0_2 \in \mathbb{R}_+^2$ satisfies $|h(x)| \le \frac{\|x\|^2}{2}\eta_{\mathcal{B}}$ on $\mathcal{B}$, and $(2\alpha)^2 = 0$.
- **Resolution in Lean**:
  `Papers.arxiv_2409_10657.isSafeROA_ellipsoidal` requires $\eta_{\mathcal{B}} \ne 0_n$ (which can always be chosen strictly positive on any compact box $\mathcal{B}$, as proved in `exists_quadratic_rem_bound_on_hyperRect` and `exists_ellipsoidal_safeROA`), while `Papers.arxiv_2409_10657.isSafeROA_ellipsoidal_of_eta_eq_zero` handles the zero-remainder linear case directly for any $0 < c \le c_2$.

## Source & Attribution

- **Title**: *Underapproximating Safe Domains of Attraction for Discrete-Time Systems Using Implicit Representations of Backward Reachable Sets*
- **Author(s)**: Mohamed Serry, Jun Liu
- **Copyright**: Copyright © 2025 Mohamed Serry, Jun Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10657 (`arXiv:2409.10657v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Overview

All definitions, lemmas, and theorems in this directory live in `namespace Papers.arxiv_2409_10657` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Euclidean state spaces `EuclideanSpace ℝ (Fin n)` and real matrices `Matrix (Fin n) (Fin m) ℝ`, with zero custom axioms or `megatheorem` assumptions.

- **Analytical theory (Sections II–VI)**: Every analytical definition, lemma, theorem, algorithm, and remark in Sections II–VI — sublevel-set preimage intersections (Lemma 1), safe domains and regions of attraction (Definition 1, Problem 1), safe any-time backward reachable sets and monotonic safe-ROA exhaustion of $\mathcal{D}_0^{\mathcal{X}}$ (Definition 2, Theorems 2–5, Remark 1), recursive and closed-form implicit level representations $v_k$ together with Algorithm 1 and bounding-function underapproximations (Theorem 6, Algorithm 1, Remark 2), controlled-to-closed-loop constraint reduction (Remark 3), compact safe-set convergence via level decay (Footnote 4), and quadratic Lyapunov initial safe-ROA construction for $C^2$ systems with open-unit-disk Jacobian spectrum at the origin (Section VI) — is formalized in full.
- **Benchmark nonlinear systems (Section VII)**: Both benchmark systems from Section VII — the two-dimensional Euler-discretized two-machine power system ($n = 2$) and the four-dimensional state-and-input-constrained controlled cart-pole system ($n = 4$) — are formalized on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 4)` together with exact Fréchet derivatives at the origin, exact rational $\mathrm{LDL}^\intercal$ Stein Lyapunov certificates establishing open-unit-disk Jacobian spectra, end-to-end instantiation of the monotonic implicit backward-reachable-set safe-ROA sequences, and rigorous trajectory-exit proofs certifying $x_0^{(3)} \notin \mathcal{V}_{80}$ (exiting $\mathcal{X}$ at $k = 8$) for the two-machine system and $x_0^{(2)} \notin \mathcal{V}_{60}$ (exiting $\mathcal{X}$ at $k = 2$) for the cart-pole system. External MATLAB/CORA floating-point figure generation and positive 60-/80-step trigonometric rollout checks ($x_0^{(1)}, x_0^{(2)} \in \mathcal{V}_{80}$ in Section VII.A and $x_0^{(1)} \in \mathcal{V}_{60}$ in Section VII.B) are numerical simulation illustrations and are outside the scope of formal proof.

## Section-to-Module Mapping

| Paper Section | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section II (Vector & Sublevel Preliminaries, Lemma 1) | `Papers/arxiv_2409_10657/SafeDOA.lean` | `vecLe`, `vecLt`, `hyperRect`, `linftyVecNorm`, `sublevelSet`, `preimage_sublevelSet_inter` |
| Section II (Matrix Norms, Eigenvalues, $A^{1/2}$) | `Papers/arxiv_2409_10657/MatrixPrelims.lean` | `matVec`, `quadForm`, `l2OpNorm`, `linftyOpNorm`, `minEigenvalue`, `maxEigenvalue`, `posDefSqrt`, `posDefInvSqrt`, Rayleigh & support bounds |
| Section III (Problem Setup, Definition 1, Problem 1) | `Papers/arxiv_2409_10657/SafeDOA.lean` | `trajectory`, `safeDOA`, `IsSafeROA` |
| Section IV (Safe BRS, Theorems 2–5, Remark 1) | `Papers/arxiv_2409_10657/SafeDOA.lean` | `safeBRS`, `iterBRS`, `safeBRS_eq_iUnion`, `subset_and_isSafeROA_preimage_inter`, `safeBRS_eq_safeDOA`, `iterativeSafeROA`, `iterativeSafeROA_spec`, `subset_safeDOA_of_subset_safeROA` |
| Section V (Implicit BRS, Theorem 6, Algorithm 1, Remark 2) | `Papers/arxiv_2409_10657/SafeDOA.lean` | `implicitLevel`, `iterativeSafeROA_eq_sublevelSet`, `implicitLevel_succ_eq_max_sup`, `evalVkAlgo`, `evalVkAlgo_eq_implicitLevel`, `sublevelSet_subset_iterativeSafeROA_of_le`, `implicitLevel_le_iff` |
| Section VI (Initial Ellipsoidal Safe ROA) | `Papers/arxiv_2409_10657/MatrixPrelims.lean`, `Papers/arxiv_2409_10657/EllipsoidalROA.lean` | `HasUnitDiskSpectrum`, `existsUnique_posDef_discreteLyapunov`, `jacobianAtZero`, `nonlinearRem`, `exists_quadratic_rem_bound_on_hyperRect`, `ellipsoidalC1`, `ellipsoidalC2`, `ellipsoidalLevel`, `isSafeROA_ellipsoidal`, `isSafeROA_ellipsoidal_of_eta_eq_zero`, `exists_ellipsoidal_safeROA` |
| Section VII & Remark 3 & Footnote 4 (Benchmarks & Synthesis) | `Papers/arxiv_2409_10657/BenchmarkSystems.lean`, `Papers/arxiv_2409_10657/SystemSynthesis.lean` | `closedLoopTheta`, `sublevelSet_closedLoopTheta_eq`, `tendsto_zero_of_tendsto_level_zero`, `twoMachineStep`, `exists_twoMachine_implicit_safeROA_sequence`, `twoMachineInit3_notMem_iterativeSafeROA_80`, `cartPoleClosedLoop`, `exists_cartPole_implicit_safeROA_sequence`, `cartPoleInit2_notMem_iterativeSafeROA_60` |
| Umbrella Export | `Papers/arxiv_2409_10657.lean` | Public re-export of all paper modules |

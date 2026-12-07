# Formalization of *Projected Gradient Descent Algorithm for Ab Initio Crystal Structure Relaxation Under a Fixed Unit Cell Volume* (`arXiv:2405.02934v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to the compiled LaTeX source `PANBB_maintext_v1.tex` (`arXiv:2405.02934v1`).

---

### 1. Negative Unclipped Backtracking Ceiling in Appendix A, Eq. `\eqref{eqn:constants}`

- **Source location**: `PANBB_maintext_v1.tex` (`arXiv:2405.02934v1`), Appendix A, Eq. `\eqref{eqn:constants}`, Lemma `\ref{lem:successfully generation}`, and Theorem `\ref{thm:convergence}` (Eq. `\eqref{eqn:suff reduce nonmonotone}`):
  $$\bar{\ell} := \left\lceil \max\left\{ \frac{\log \frac{L_{\nabla E}\bar{\alpha}_{\mathrm{atom}}}{2(1-\eta)}}{\log \frac{1}{\delta_{\mathrm{atom}}}},\, \frac{\log \frac{(L_{\nabla E}+2\bar{M})\bar{\alpha}_{\mathrm{latt}}}{2(1-\eta)}}{\log \frac{1}{\delta_{\mathrm{latt}}}},\, \frac{\log(2 M \bar{\alpha}_{\mathrm{latt}})}{\log \frac{1}{\delta_{\mathrm{latt}}}} \right\} \right\rceil.$$
- **Note**: None of the three logarithm arguments is clamped below by $1$. When $L_{\nabla E} \bar{\alpha}_{\mathrm{atom}} < 2(1-\eta)$, $(L_{\nabla E} + 2\bar{M})\bar{\alpha}_{\mathrm{latt}} < 2(1-\eta)$, and $2 M \bar{\alpha}_{\mathrm{latt}} < 1$, all three logarithms are strictly negative and $\bar{\ell} < 0$. Consequently, $\ell \ge \bar{\ell}$ is no longer a tight nonnegative iteration count in Lemma `\ref{lem:successfully generation}`, and a negative $\bar{\ell}$ does not satisfy the step-size lower bound $\alpha_{\mathrm{atom}}^{(k)} \ge \underline{\alpha}_{\mathrm{atom}} \delta_{\mathrm{atom}}^{\bar{\ell}}$ in Theorem `\ref{thm:convergence}` (Eq. `\eqref{eqn:suff reduce nonmonotone}`): when $\alpha_{\mathrm{atom}}^{(k-1,0)} = \underline{\alpha}_{\mathrm{atom}}$ and $\ell = 0$ is accepted ($\alpha_{\mathrm{atom}}^{(k)} = \underline{\alpha}_{\mathrm{atom}}$), $\bar{\ell} \le -1$ with $\delta_{\mathrm{atom}} \in (0, 1)$ gives $\underline{\alpha}_{\mathrm{atom}} \delta_{\mathrm{atom}}^{\bar{\ell}} > \underline{\alpha}_{\mathrm{atom}} = \alpha_{\mathrm{atom}}^{(k)}$.
- **Formal Lean counterexample**: `Papers.arxiv_2405_02934.erratum_rawBacktrackingBound_neg` (with `flatCrystalEnergy`, `isLocallyLipschitzGrad_flatCrystalEnergy`, `isCoerciveOnFeasible_flatCrystalEnergy`, `flatCrystalEnergy_sublevel_uniform_bound`, `gradLipschitzOnBall_flatCrystalEnergy_le`, and `latticeEnergyLipschitzOnBall_flatCrystalEnergy_le`) in [`Witnesses.lean`](Papers/arxiv_2405_02934/Witnesses.lean). On the smooth, coercive $N = 1$, $V = 1$ quadratic crystal potential `flatCrystalEnergy` over `sublevelFeasibleSet flatCrystalEnergy 1 (flatCrystalEnergy 0 1)` with uniform sublevel bound $M = 2$, local Lipschitz bounds $L_{\nabla E} = \frac{1}{5000}$ and $L_{\mathrm{latt}} \le \frac{12}{10000}$, and the paper's exact Section II.D defaults (`panbbAtomStepMax = 10`, `panbbLattStepMax = 1 / 10`, `panbbDefaultDeltaAtom = 1 / 10`, `panbbDefaultDeltaLatt = 1 / 2`, `panbbDefaultEta = 1 / 10000`), `rawBacktrackingBound` is strictly negative (`< 0`, bounded above by $-1$) and satisfies `panbbAtomStepMin < panbbAtomStepMin * panbbDefaultDeltaAtom ^ rawBacktrackingBound ...`.
- **Amended formalization**: `Papers.arxiv_2405_02934.backtrackingBound` and `backtrackingBound_le_spec` in [`ConvergenceBounds.lean`](Papers/arxiv_2405_02934/ConvergenceBounds.lean), which clamp each logarithm argument via $\max(1, \cdot)$ and take `Nat.ceil`, evaluating to $0 \in \mathbb{N}$ on this system so $\alpha_{\mathrm{atom}}^{(k)} \ge \underline{\alpha}_{\mathrm{atom}} \delta_{\mathrm{atom}}^0 = \underline{\alpha}_{\mathrm{atom}}$ holds unconditionally.

---

### 2. Omitted Nonsingularity Guard on Early Backtracking Trials $\ell < \bar{\ell}$ in Section II.B–II.C and Theorem `\ref{thm:convergence}`

- **Source location**: `PANBB_maintext_v1.tex` (`arXiv:2405.02934v1`), Section II.B–II.C, Eqs. `\eqref{eqn:block update}` and `\eqref{eqn:nonmonotone termination criterion}`, and Theorem `\ref{thm:convergence}`.
- **Note**: At outer iteration $k$, the backtracking loop tests $\ell = 0, 1, \dots$ and accepts the smallest $\ell$ satisfying Eq. `\eqref{eqn:nonmonotone termination criterion}`:
  $$E_{\mathrm{trial}}^{(k,\ell)} \le \bar{E}^{(k)} - \eta\left(\alpha_{\mathrm{atom}}^{(k-1,\ell)} \|F_{\mathrm{atom}}^{(k)}\|_F^2 + \alpha_{\mathrm{latt}}^{(k-1,\ell)} \|\tilde{F}_{\mathrm{latt}}^{(k)}\|_F^2\right), \qquad A_{\mathrm{trial}}^{(k,\ell)} := \sqrt[3]{\frac{V}{\det(A_{\mathrm{inter}}^{(k,\ell)})}} A_{\mathrm{inter}}^{(k,\ell)}.$$
  While Lemma `\ref{lem:successfully generation}` guarantees $\det(A_{\mathrm{inter}}^{(k,\ell)}) \in [\frac{1}{8}V, \frac{27}{8}V]$ for every $\ell \ge \bar{\ell}$, no determinant or invertibility check is stated for early trials $0 \le \ell < \bar{\ell}$. Even under all standing assumptions and the paper's exact Section II.D defaults ($\alpha_{\mathrm{atom}}^{(-1,0)} = 4.8 \times 10^{-2}$, $\alpha_{\mathrm{latt}}^{(-1,0)} = 10^{-6}$, $\delta_{\mathrm{atom}} = 0.1$, $\delta_{\mathrm{latt}} = 0.5$, $\eta = 10^{-4}$, $\mu_k \equiv 0.05$), the $\ell = 0$ trial can produce $\det(A_{\mathrm{inter}}^{(0,0)}) = 0$, causing Eq. `\eqref{eqn:block update}` to divide by zero ($V / 0$); under totalized division ($0^{-1} = 0$), the unguarded acceptance rule accepts $\ell = 0$ and leaves $\{A : \det A = V\}$ with $A^{(1)} = 0$ and nonzero deviatoric stress.
- **Formal Lean counterexample**: `Papers.arxiv_2405_02934.erratum_earlyTrial_singular_interLatticeMat` (with `quadCrystalEnergy`, `quadCrystalStress`, `quadInitAtoms`, `quadInitLattice`, `quadInitLattice_det`, `isLocallyLipschitzGrad_quadCrystalEnergy`, `continuous_quadCrystalStress`, `latticeForce_eq_stress_quadCrystalEnergy`, and `isCoerciveOnFeasible_quadCrystalEnergy`) in [`Witnesses.lean`](Papers/arxiv_2405_02934/Witnesses.lean). On the smooth, coercive $N = 1$, $V = 1$ quadratic crystal potential `quadCrystalEnergy` with globally continuous polynomial virial stress `quadCrystalStress` and feasible starting configuration `(quadInitAtoms, quadInitLattice)` ($\det(\mathrm{diag}(2, 1, \frac{1}{2})) = 1$), the unguarded deterministic sequence `panbbIterateSeq` with default Section II.D parameters hits $\det(A_{\mathrm{inter}}^{(0,0)}) = 0$ at $k = 0, \ell = 0$, accepts $\ell = 0$ under `scaleLattice 1`, and produces `(seq 1).A = 0`, `(seq 1).A.det = 0 ≠ 1`, `((seq 1).R, (seq 1).A) ∉ sublevelFeasibleSet quadCrystalEnergy 1 (quadCrystalEnergy quadInitAtoms quadInitLattice)`, and `Elasticity.deviatoric (quadCrystalStress (seq 1).R (seq 1).A) ≠ 0`, whereas `panbbNonsingTrialAccepts` rejects $\ell = 0$ and `panbbNonsingIterateSeq` converges globally via `panbbSeq_convergence`.
- **Amended formalization**: `Papers.arxiv_2405_02934.panbbNonsingTrialAccepts`, `panbbNonsingIterateSeq`, and the global convergence theorems `panbb_convergence`, `panbbSeq_convergence`, and `panbb_convergence_of_nonsing` in [`Convergence.lean`](Papers/arxiv_2405_02934/Convergence.lean).

---

### 3. Sign Typo in the Inner-Product Identities of Appendix A, Eq. `\eqref{eqn:optimality}`

- **Source location**: `PANBB_maintext_v1.tex` (`arXiv:2405.02934v1`), Appendix A, proof of Lemma `\ref{lem:successfully generation}` (Step 1), Eq. `\eqref{eqn:optimality}`:
  $$\langle F_{\mathrm{atom}}^{(k)}, \tilde{R}^{(k,\ell)} - R^{(k)} \rangle = -\frac{1}{\alpha_{\mathrm{atom}}^{(k-1,\ell)}} \|\tilde{R}^{(k,\ell)} - R^{(k)}\|_F^2, \qquad \langle F_{\mathrm{latt}}^{(k)}, \tilde{A}_{\mathrm{inter}}^{(k,\ell)} - A^{(k)} \rangle = -\frac{1}{\alpha_{\mathrm{latt}}^{(k-1,\ell)}} \|\tilde{A}_{\mathrm{inter}}^{(k,\ell)} - A^{(k)}\|_F^2.$$
- **Note**: Since $\tilde{R}^{(k,\ell)} - R^{(k)} = \alpha_{\mathrm{atom}}^{(k-1,\ell)} F_{\mathrm{atom}}^{(k)}$ and $\tilde{A}_{\mathrm{inter}}^{(k,\ell)} - A^{(k)} = \alpha_{\mathrm{latt}}^{(k-1,\ell)} \tilde{F}_{\mathrm{latt}}^{(k)}$ with $\alpha_{\mathrm{atom}}^{(k-1,\ell)}, \alpha_{\mathrm{latt}}^{(k-1,\ell)} > 0$, both inner products are nonnegative (and strictly positive when $F_{\mathrm{atom}}^{(k)} \neq 0$, $\tilde{F}_{\mathrm{latt}}^{(k)} \neq 0$), equal to $+\frac{1}{\alpha_{\mathrm{atom}}^{(k-1,\ell)}} \|\tilde{R}^{(k,\ell)} - R^{(k)}\|_F^2$ and $+\frac{1}{\alpha_{\mathrm{latt}}^{(k-1,\ell)}} \|\tilde{A}_{\mathrm{inter}}^{(k,\ell)} - A^{(k)}\|_F^2$, respectively. Because $\nabla_R E = -F_{\mathrm{atom}}$ and $\nabla_A E = -F_{\mathrm{latt}}$, substituting into $\langle \nabla E, \cdot \rangle$ cancels the sign typo and leaves Eq. `\eqref{eqn:estimate one}` and all subsequent bounds valid.
- **Formal Lean counterexample**: `Papers.arxiv_2405_02934.erratum_optimality_sign_counterexample` in [`Witnesses.lean`](Papers/arxiv_2405_02934/Witnesses.lean), showing $\langle F_{\mathrm{atom}}, \tilde{R} - R \rangle = 7 \neq -7 = -\frac{1}{\alpha}\|\tilde{R} - R\|_F^2$ on a concrete crystal configuration.

## Source & Attribution

- **Title**: *Projected gradient descent algorithm for $\textit{ab initio}$ crystal structure relaxation under a fixed unit cell volume*
- **Author(s)**: Yukuan Hu, Junlei Yin, Xingyu Gao, Xin Liu, Haifeng Song
- **Copyright**: Copyright © 2024 Yukuan Hu, Junlei Yin, Xingyu Gao, Xin Liu, Haifeng Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02934 (`arXiv:2405.02934v1`); DOI: https://doi.org/10.1103/PhysRevB.109.224108; *Physical Review B* **109**, 224108 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`PANBB_maintext_v1.tex`, `arXiv:2405.02934v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization establishes in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)—with zero `sorry`s and zero domain-specific or external axioms—the mathematical theory of the **PANBB** (Projected Alternating Barzilai–Borwein) algorithm for fixed-volume crystal structure relaxation:

1. **Differential-Geometric & Algebraic Structure (`Geometry.lean`)**:
   - Constant-determinant feasible region $\mathcal{F} = \{A \in \mathbb{R}^{3 \times 3} : \det(A) = V\}$, tangent space $\mathcal{T} = \{D \in \mathbb{R}^{3 \times 3} : \langle B, D \rangle = 0\}$ where $B = A^{-\top}$, and closed-form orthogonal tangent-space projection $\tilde{F}_{\mathrm{latt}} = F_{\mathrm{latt}} - \frac{\langle B, F_{\mathrm{latt}} \rangle}{\|B\|_F^2} B$.
   - Characterization of equilibrium stress $\tilde{F}_{\mathrm{latt}} = 0 \iff \Sigma_{\mathrm{dev}} = 0$ (`Elasticity.deviatoric`) when $F_{\mathrm{atom}} = 0$ and $\det(A) = V \neq 0$ (`projectLatticeForce_eq_zero_iff_deviatoric_eq_zero`).
   - Multiplicative factorization $A + \alpha \tilde{F}_{\mathrm{latt}} = A(I + \alpha \tilde{D}_{\mathrm{latt}})$ with $\mathrm{Tr}(\tilde{D}_{\mathrm{latt}}) = 0$, determinant bounds $\det(A_{\mathrm{inter}}) \in [\frac{1}{8}V, \frac{27}{8}V]$ when $\alpha \|\tilde{D}_{\mathrm{latt}}\|_2 \le \frac{1}{2}$, and quadratic volume-restoring scaling bound $\|\mathrm{scaleLattice}_V(A_{\mathrm{inter}}) - A_{\mathrm{inter}}\|_F \le \frac{48}{7} M^3 \|A_{\mathrm{inter}} - A\|_F^2$ via `Real.signedCbrt`.

2. **PANBB Algorithm & Nonmonotone Line Minimization (`Algorithm.lean`)**:
   - Atomic and lattice alternating Barzilai–Borwein (`ABB`) step sizes $\alpha_{\mathrm{atom},\mathrm{ABB}}^{(k)}$, $\alpha_{\mathrm{latt},\mathrm{ABB}}^{(k)}$ (`InnerProductSpace.bb1Stepsize`, `InnerProductSpace.bb2Stepsize`), least-squares optimality characterization, logarithmic curvature-aware truncation upper bounds $\tau^{(k)}$, safeguarded box projection onto $[\underline{\alpha}, \bar{\alpha}]$, and adaptive $\gamma^{(k)}$ update rule (Case I / Case II).
   - Nonmonotone Grippo-type surrogate energy sequence $\bar{E}^{(k)}$ with monotonicity and energy upper-bound invariants ($E^{(k)} \le \bar{E}^{(k)}$), plus deterministic and safeguarded `PANBB` trajectories.

3. **Analytical Bounds, Backtracking Termination & Global Convergence (`ConvergenceBounds.lean`, `Convergence.lean`)**:
   - Product Hilbert space `ConfigProd N`, gradient splitting $\nabla E(R, A) = (-F_{\mathrm{atom}}(R, A), -F_{\mathrm{latt}}(R, A))$, local Lipschitz gradient and coercivity assumptions, and equivalence between Frobenius-norm and spectral-norm coercivity (`isCoerciveOnFeasible_iff_l2_opNorm`).
   - Minimum singular value lower bound `A.minSingularValue ≥ V / M ^ 2` (`Matrix.minSingularValue`) on $\{A : \det(A) = V,\, \|A\|_F \le M\}$ and uniform sublevel bounds (`sublevel_uniform_bound`).
   - Uniform finite termination of nonmonotone backtracking (`backtracking_terminates`, `exists_backtrackIndex_le`) with repaired nonnegative ceiling bound `backtrackingBound` (`backtrackingBound_le_spec`).
   - Global convergence (`panbb_convergence`, `panbbSeq_convergence`, `panbb_convergence_of_nonsing`) showing $F_{\mathrm{atom}}^{(k)} \to 0$, $\tilde{F}_{\mathrm{latt}}^{(k)} \to 0$, existence of cluster points, and $F_{\mathrm{atom}}^{\star} = 0$, $\Sigma_{\mathrm{dev}}^{\star} = 0$ at every cluster point.

4. **Physical EOS Models & Spin-Up Integer Program (`PhysicalModels.lean`)**:
   - Third-order Birch–Murnaghan (`BM3`) static energy and pressure with exact thermodynamic derivative identity $P(V) = -\mathrm{d}E/\mathrm{d}V$ (`hasDerivAt_birchMurnaghanEnergy`).
   - Mean-field Curie temperature formula and $\mathrm{AlCoCrFeNi}$ interval verification $T_C \in [200, 400]\text{ K}$ (`curieTemperature_alCoCrFeNi_mem_Icc`).
   - Modified mean field potential (`MMFP`) anharmonic vibrational free energy, harmonic reduction, free-volume positivity, and cutoff monotonicity (`mmfpFreeVolume_monotone_in_rMax`, `mmfpVibrationalEnergy_antitone_in_rMax`).
   - Binary integer program for paramagnetic spin-up site assignment (`IsSpinUpFeasible`, `spinUpObjective`, `IsSpinUpOptimal`), global existence of optimal solutions (`exists_isSpinUpOptimal_of_nonempty`), and an explicit optimal assignment for the $4 \times 4 \times 5$ BCC supercell (`exists_isSpinUpOptimal_supercell445`).

5. **Non-Degenerate Benchmark Witness & Formalization notes Counterexamples (`Witnesses.lean`)**:
   - Complete $N = 2$, $V = 2$ harmonic crystal relaxation witness (`panbbSeq_convergence_witness`) verifying joint satisfiability of every hypothesis of `panbbSeq_convergence` and `panbb_convergence`.
   - Formal Lean counterexamples for the three compiled-source discrepancies in `PANBB_maintext_v1.tex` (detailed in `## Formalization Notes`).

### Scope Notes

- **Nonsingularity guard on early line-search trials**: In Section II.B–II.C of the paper, the line-search acceptance rule omits an explicit $\det(A_{\mathrm{inter}}^{(k,\ell)}) \neq 0$ check for early trials $\ell < \bar{\ell}$ (whereas Lemma 2 proves $\det(A_{\mathrm{inter}}^{(k,\ell)}) \in [\frac{1}{8}V, \frac{27}{8}V]$ for all $\ell \ge \bar{\ell}$). The convergence theorems in `Convergence.lean` incorporate this explicit nonsingularity guard (`panbbNonsingTrialAccepts`, `panbb_convergence`, `panbbSeq_convergence`, `panbb_convergence_of_nonsing`).
- **DFT/AIMD numerical benchmarks**: Plane-wave Kohn–Sham DFT and *ab initio* molecular dynamics simulations reported in Section III on the 223-system benchmark set and $\mathrm{AlCoCrFeNi}$ are computational experiments rather than mathematical theorems; all mathematical definitions, equations of state, thermodynamic identities, and discrete optimization formulations in Section III.C and Appendix B are formalized in `PhysicalModels.lean`.

---

## Fidelity & Verification Summary

| Source Reference | Mathematical Content | Lean Declaration(s) | Module | Axiom Footprint | Status |
|:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. I, Eq. (1) | Virial stress–lattice force identity $F_{\mathrm{latt}} = V\Sigma B - F_{\mathrm{atom}}R^\top B$ | `latticeForceFromStress`, `projectLatticeForce_eq_zero_iff_deviatoric_eq_zero` | `Geometry.lean` | Standard Lean axioms | Exact |
| Sec. II.A, Eqs. (2)–(3) | Tangent space $\mathcal{T}$ and orthogonal projection $\tilde{F}_{\mathrm{latt}}$ | `tangentSpace`, `projectLatticeForce`, `projectLatticeForce_mem_tangentSpace`, `norm_projectLatticeForce_le` | `Geometry.lean` | Standard Lean axioms | Exact |
| Sec. II.B, Eqs. (4)–(5) | Atomic and lattice ABB step sizes and least-squares optimality | `abbStepsize`, `abbStepsize_even`, `abbStepsize_odd`, `isMinOn_bb1Stepsize`, `isMinOn_bb2Stepsize` | `Algorithm.lean` | Standard Lean axioms | Exact |
| Sec. II.B–D, Eqs. (6)–(10) | Trial updates, nonmonotone criterion, surrogate recursion, truncation & adaptive $\gamma$ | `trialAtomPos`, `interLatticeMat`, `scaleLattice`, `panbbTrialAccepts`, `surrogateEnergy`, `updateAdaptiveGamma`, `panbbIterateSeq` | `Geometry.lean`, `Algorithm.lean` | Standard Lean axioms | Exact (with nonsing. guard) |
| App. A, Assump. 1–2 | Local Lipschitz gradient and coercivity on $\{A : \det A = V\}$ | `IsLocallyLipschitzGrad`, `IsCoerciveOnFeasible`, `isCoerciveOnFeasible_iff_l2_opNorm`, `isCompact_sublevelFeasibleSet` | `ConvergenceBounds.lean` | Standard Lean axioms | Exact |
| App. A, Lemma 1 | Minimum singular value lower bound and uniform sublevel bounds | `min_singularValue_ge_of_det_eq`, `sublevel_uniform_bound` | `ConvergenceBounds.lean` | Standard Lean axioms | Exact |
| App. A, Eq. (A4) (`eqn:constants`) | Local Lipschitz constants $L_{\nabla E}, L_{\mathrm{latt}}$, scaling constant $\bar{M}$, backtracking bound $\bar{\ell}$ | `gradBall`, `gradLipschitzOnBall`, `latticeEnergyLipschitzOnBall`, `scalingErrorConst`, `backtrackingBound`, `backtrackingBound_le_spec` | `ConvergenceBounds.lean` | Standard Lean axioms | Repaired (`Nat.ceil` + `max 1`) |
| App. A, Lemma 2 | Uniform finite termination of nonmonotone backtracking within $\bar{\ell}$ steps | `panbbNonsingTrialAccepts`, `panbbTrialAccepts_of_uniform_bound`, `backtracking_terminates`, `exists_backtrackIndex_le` | `Convergence.lean` | Standard Lean axioms | Exact (with nonsing. guard) |
| App. A, Theorem 1 | Global convergence $F_{\mathrm{atom}}^{(k)} \to 0$, $\tilde{F}_{\mathrm{latt}}^{(k)} \to 0$, and $F_{\mathrm{atom}}^{\star}=0, \Sigma_{\mathrm{dev}}^{\star}=0$ at cluster points | `panbb_convergence`, `panbbSeq_convergence`, `panbb_convergence_of_nonsing`, `panbbSeq_convergence_witness` | `Convergence.lean`, `Witnesses.lean` | Standard Lean axioms | Exact (with nonsing. guard) |
| Sec. III.C unnumbered EOS / MMFP / $T_C$ | BM3 static EOS & $P = -\mathrm{d}E/\mathrm{d}V$, Curie temperature on AlCoCrFeNi, MMFP vibrational free energy | `birchMurnaghanEnergy`, `birchMurnaghanPressure`, `hasDerivAt_birchMurnaghanEnergy`, `curieTemperature`, `mmfpFreeVolume`, `mmfpVibrationalEnergy`, `mmfpVibrationalEnergy_antitone_in_rMax` | `PhysicalModels.lean` | Standard Lean axioms | Exact |
| App. B, Eq. (B1) (`eqn:ip spinup`) | Binary integer program for paramagnetic spin-up site distribution & $4 \times 4 \times 5$ supercell solution | `IsSpinUpFeasible`, `spinUpObjective`, `IsSpinUpOptimal`, `exists_isSpinUpOptimal_of_nonempty`, `exists_isSpinUpOptimal_supercell445` | `PhysicalModels.lean` | Standard Lean axioms | Exact ($N_{\mathrm{mag}} = 128$) |

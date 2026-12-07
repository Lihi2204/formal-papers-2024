# Opinion Dynamics of Two Populations with Time-Delayed Coupling (`arXiv:2404.07007v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chiara Cicolani and Cristina Pignotti, *"Opinion dynamics of two populations with time-delayed coupling"* (`arXiv:2404.07007v1`).

## Source & Attribution

- **Title**: *Opinion dynamics of two populations with time-delayed coupling*
- **Authors**: Chiara Cicolani and Cristina Pignotti (Dipartimento di Ingegneria e Scienze dell'Informazione e Matematica, Università degli Studi di L'Aquila)
- **Copyright**: Copyright © 2024 Chiara Cicolani and Cristina Pignotti, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2404.07007v1 (formalized version: `arXiv:2404.07007v1`, posted 2024-04-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2404_07007.lean` and `Papers/arxiv_2404_07007/*.lean`, together with `README.md`, constitute an AI-generated machine-checked formalization adapted from `arXiv:2404.07007v1` by translating and proving its mathematical definitions, lemmas, and theorems in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, and theorems in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems, and zero unproved conjecture hypotheses.

- **Model (Section 1)**: Two finite populations of $N \ge 2$ and $M \ge 2$ agents in Euclidean space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), partitioned into $k$ leaders and $N - k$ followers in the first population ($0 < k < N$) and $h$ leaders and $M - h$ followers in the second population ($0 < h < M$). Intra-population interactions are instantaneous via continuous, strictly positive, bounded influence kernels $\psi, \psi^* : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, while inter-population interactions occur between the two leader subgroups with constant delay $\tau > 0$ via continuous, strictly positive, bounded kernels $\phi, \phi^* : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ (coupled ODE system, weights, initial conditions, and Definition 1.1). The paper's without-loss-of-generality ordering $M \le N$ is removed by replacing $N$ with $\max(N, M)$ in the contraction factor, generalizing all results symmetrically to arbitrary $N, M \ge 2$.
- **Invariant Projections & State Bounds (Section 2, Lemmas 2.1–2.2 & Remark 2.3)**: Directional inner-product invariance $m_0 \le \langle x_i(t), v \rangle, \langle y_j(t), v \rangle \le M_0$ (Lemma 2.1), step-$n$ invariance from $t = 6n\tau$, uniform Euclidean norm bound $\lVert x_i(t) \rVert, \lVert y_j(t) \rVert \le C_0$ (Lemma 2.2), and the uniform positive lower bound $\Gamma > 0$ on all four interaction kernels along trajectories (Remark 2.3).
- **Four-Hop Delay-Window Contraction (Section 2, Lemma 2.4)**: Four-step defect propagation across followers and delayed cross-population leaders over intervals of length $6\tau$, establishing Lemma 2.4 on $[5\tau, 6\tau]$ together with the uniform step-$n$ contraction inequality $D_{n+1} \le (1 - \tilde{\Gamma}_1(D_n)) D_n$ for all $n \ge 1$.
- **Asymptotic Consensus (Section 3, Definition 3.1 & Theorem 3.2)**: Monotonicity of $m_n$, $M_n$, and $D_n = M_n - m_n$ (Definition 3.1), convergence $D_n \to 0$ as $n \to \infty$, asymptotic decay of the global diameter $\lim_{t \to \infty} d(t) = 0$ (Theorem 3.2), and convergence of all agent trajectories $(x_i(t), y_j(t))$ to a common consensus vector $c_\infty \in \mathbb{R}^d$.
- **Concrete Kernels, Non-Vacuity & Sharpness (Section 4)**: Verification of `IsInfluenceKernel` and asymptotic consensus for the concrete shifted-Gaussian intra-population kernel $\tilde{\psi}(r) = e^{-(r-1)^2}$ and positive constant cross-population leader kernels from Section 4 (`opinion_10_April_2024.tex:794–806`), a closed-form non-stationary delayed global solution matching continuous initial data with strictly positive intra- and inter-population diameters for arbitrary $(d \ge 1,\, 0 < k < N,\, 0 < h < M,\, \tau > 0)$, and a sharpness counterexample showing that consensus fails whenever $k = 0$ or $h = 0$. (As in Section 1 of the paper, general functional differential equation existence for arbitrary initial histories is cited as background context from Halanay 1966 and Hale–Verduyn Lunel 1993 rather than stated as a paper theorem, and the numerical plots and ecological commentary in Section 4 are narrative illustrations.)

## Module Overview

All declarations live in `namespace Papers.arxiv_2404_07007` and are re-exported by `Papers/arxiv_2404_07007.lean`:

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_07007/Defs.lean` | Section 1 (ODE system, weights, initial data, Definition 1.1), Section 2 ($m_0$, $M_0$, $C_0$, $\Gamma$), Section 3 (Definition 3.1) | `IsInfluenceKernel`, `weightA`, `weightB`, `weightEps`, `weightEta`, `maxWeight`, `rhsX`, `rhsY`, `MatchesInitialData`, `IsGlobalSolution`, `popDiam`, `crossDiam`, `globalDiam`, `ConvergesToConsensus`, `minProj`, `maxProj`, `initNormBound`, `minWeight`, `gronwall_upper_affine`, `gronwall_lower_affine` |
| `Papers/arxiv_2404_07007/InvariantBounds.lean` | Section 2: Lemma 2.1, Lemma 2.2, Remark 2.3 | `inner_x_mem_Icc_initProj`, `inner_y_mem_Icc_initProj`, `inner_x_mem_Icc_stepProj`, `inner_y_mem_Icc_stepProj`, `norm_x_le_initNormBound`, `norm_y_le_initNormBound`, `psi_ge_minWeight`, `psiStar_ge_minWeight`, `phi_ge_minWeight`, `phiStar_ge_minWeight` |
| `Papers/arxiv_2404_07007/Contraction.lean` | Section 2: symmetries and Lemma 2.4 ($\sigma$, $\Gamma_1$) | `contractionSigma`, `contractionFactor`, `stepSigma`, `isGlobalSolution_swap`, `isGlobalSolution_translate`, `isGlobalSolution_timeShift`, `exists_contraction_on_window`, `step_contraction_uniform` |
| `Papers/arxiv_2404_07007/Consensus.lean` | Section 3: Definition 3.1 and Theorem 3.2 | `projDiam`, `tendsto_projDiam_zero`, `convergesToConsensus_of_isGlobalSolution`, `exists_consensus_limit` |
| `Papers/arxiv_2404_07007/Examples.lean` | Section 4 (`opinion_10_April_2024.tex:794–806`), intended-domain non-vacuity, leader-count sharpness | `shiftedGaussianKernel`, `constKernel`, `isInfluenceKernel_shiftedGaussianKernel`, `isInfluenceKernel_constKernel`, `convergesToConsensus_shiftedGaussian_const`, `exists_nontrivial_delayed_globalSolution`, `exists_nonconsensus_solution_of_zero_leaders` |

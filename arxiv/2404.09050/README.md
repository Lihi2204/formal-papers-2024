# Efficient discretization of the Laplacian on complex geometries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gustav Eriksson, *Efficient discretization of the Laplacian on complex geometries* (`arXiv:2404.09050v1`).

## Formalization Notes

The items below document two statement discrepancies found while formalizing Gustav Eriksson, *Efficient discretization of the Laplacian on complex geometries* (`arXiv:2404.09050v1`, `report.tex`), together with machine-checked Lean 4 counterexamples on genuine conforming domains and verified amended theorems.

---

### 1. Singular Gram Matrix for $L = e_{\partial \Omega_1}$ in the Dirichlet Projection

- **Source location**: `arXiv:2404.09050v1`, `report.tex:454–461`, Section 4, eqs. `(42)–(43)`, together with eq. `(23)` (`report.tex:249–253`) and eq. `(30)` (`report.tex:351–353`).
- **Source statement**: For the conforming two-block domain $\Omega = \Omega^{(l)} \cup \Omega^{(r)}$ with northern boundary $\partial \Omega_1 = \partial \Omega_n^{(l)} \cup \partial \Omega_n^{(r)}$, eq. `(23)` defines
  $$e_{\partial \Omega_1} = \begin{bmatrix} e_n^{(l)} \\ e_n^{(r)} \end{bmatrix} E,$$
  eq. `(42)` defines the projection operator
  $$P = I_{\hat N} - H_\Omega^{-1} L^\top (L H_\Omega^{-1} L^\top)^{-1} L,$$
  and eq. `(43)` sets $L = e_{\partial \Omega_1}$.
- **Note**: Because the two blocks conform along the interface $\partial \Omega_I$, the embedding operator $E$ identifies the east–north corner node of $\Omega^{(l)}$ with the west–north corner node of $\Omega^{(r)}$. Consequently, rows $m - 1$ and $m$ of $e_{\partial \Omega_1} \in \mathbb{R}^{2m \times \hat N}$ are identical for every conforming two-block domain ($m \ge 2$). Hence $L = e_{\partial \Omega_1}$ does not have full row rank, so the $2m \times 2m$ matrix $L H_\Omega^{-1} L^\top$ is strictly singular ($\det(L H_\Omega^{-1} L^\top) = 0$) for every norm matrix $H_\Omega$, and $(L H_\Omega^{-1} L^\top)^{-1}$ does not exist. Under totalized matrix inversion (where singular matrices map to $0$), the resulting matrix $P$ equals $I_{\hat N}$ and fails $L P = 0$.
- **Lean counterexamples** (`Papers/arxiv_2404_09050/ErrataWitnesses.lean`):
  - `bdry1Extract_northCorner_eq`: proves row equality on `D.bdry1Extract` for every conforming `TwoBlockDomain` with $m \ge 2$.
  - `not_injective_bdry1Extract_transpose_mulVec`: proves `¬ Function.Injective D.bdry1Extractᵀ.mulVec` for every conforming `TwoBlockDomain`.
  - `weightedGram_bdry1Extract_det_eq_zero`: proves `(weightedGram H D.bdry1Extract).det = 0` for every conforming `TwoBlockDomain` and every matrix `H`.
  - `bdry1Extract_mul_sbpProjection_ne_zero`: proves on the non-affine curved `P = 2` Gauss–Lobatto–Legendre (GLL) two-block mesh `twoBlockCurvedDomain` that `bdry1Extract * sbpProjection H_Ω bdry1Extract ≠ 0`.
- **Amended formulation** (`WaveStability.lean`, `ErrataWitnesses.lean`): Replace $L = e_{\partial \Omega_1}$ by any full-row-rank constraint matrix $L \in \mathbb{R}^{r \times \hat N}$ (`Function.Injective Lᵀ.mulVec`) satisfying $\ker L \subseteq \ker e_{\partial \Omega_1}$. On `twoBlockCurvedDomain`, dropping the duplicate corner row gives the $5 \times 15$ selector `repairedDirichletL` with unique north-boundary columns `![2, 5, 8, 11, 14]`, verified to satisfy `repairedDirichletL_injective`, `repairedDirichletL_ker_bdry1`, and positive definiteness `twoBlockCurved_weightedGram_posDef`.

---

### 2. Omitted Wave-Speed Factors $c^2$ and $c$ in the Semi-Discrete Energy Estimate

- **Source location**: `arXiv:2404.09050v1`, `report.tex:471–492`, Section 4, Lemma 4.1 and eq. `(47)` (within the proof of Lemma 4.1).
- **Source statement**: For the homogeneous semi-discrete acoustic wave system $\mathbf{v}_{tt} = A \mathbf{v} + B \mathbf{v}_t$ with $A = c^2 P (D_L + SAT_{\partial \Omega_2} + SAT_{\partial \Omega_3}^{(A)}) P$ and $B = c P SAT_{\partial \Omega_3}^{(B)} P$ (eq. `(40)`), the proof derives eq. `(46)` (`report.tex:480–485`) with factors $c^2$ on the spatial gradient pairings and $-c$ on the boundary dissipation term, and then concludes in eq. `(47)`:
  $$\frac{d}{dt}\left(\|\mathbf{v}_t\|_{H_\Omega}^2 + \|D_x^+ E \tilde{\mathbf{v}}\|_{H_\Omega^+}^2 + \|D_y^+ E \tilde{\mathbf{v}}\|_{H_\Omega^+}^2\right) = -2 \|e_{\partial \Omega_3} \tilde{\mathbf{v}}_t\|_{H_{\partial \Omega_3}}^2 \le 0,$$
  where $\tilde{\mathbf{v}} = P \mathbf{v}$.
- **Note**: Eq. `(47)` omits the factor $c^2$ multiplying $\|D_x^+ E \tilde{\mathbf{v}}\|_{H_\Omega^+}^2 + \|D_y^+ E \tilde{\mathbf{v}}\|_{H_\Omega^+}^2$ on the left-hand side (which is present in both the continuous energy eq. `(37)` and the preceding eq. `(46)`), and omits the factor $c$ multiplying $-2 \|e_{\partial \Omega_3} \tilde{\mathbf{v}}_t\|_{H_{\partial \Omega_3}}^2$ on the right-hand side (together with the physical assumption $c \ge 0$ needed for the non-positivity inequality $\le 0$). For $c \notin \{0, 1\}$, both sides of eq. `(47)` fail on genuine conforming solutions even after fixing the Dirichlet constraint $L$.
- **Lean counterexamples** (`Papers/arxiv_2404_09050/ErrataWitnesses.lean`):
  - `erratum2_unscaledEnergy_counterexample`: On `twoBlockCurvedDomain` at $c = 2$ using the repaired constraint `repairedDirichletL`, constructs a nonzero homogeneous wave trajectory `(v, v')` satisfying `repairedDirichletL *ᵥ v 0 = 0` and `repairedDirichletL *ᵥ v' 0 = 0` whose unscaled energy `paperUnscaledWaveEnergy` (the exact quantity on the left-hand side of eq. `(47)`) has strictly positive derivative `d > 0` at `t = 0` and strictly increases (`E_unscaled(0) < E_unscaled(t)`) for some `t > 0`, giving a counterexample to both the equality and the `≤ 0` bound of eq. `(47)`.
  - `erratum2_boundaryDissipation_counterexample`: On `twoBlockCurvedDomain` at $c = 2$ with $\mathbf{v}(0) = 0$ and $\mathbf{v}'(0)$ supported on a west outflow boundary node in $\partial \Omega_3$ (so the gradient derivative vanishes at $t = 0$), proves $0 < \|e_{\partial \Omega_3} P \mathbf{v}'(0)\|_{H_{\partial \Omega_3}}^2$ and exact derivative $-4 \|e_{\partial \Omega_3} P \mathbf{v}'(0)\|_{H_{\partial \Omega_3}}^2 \ne -2 \|e_{\partial \Omega_3} P \mathbf{v}'(0)\|_{H_{\partial \Omega_3}}^2$, giving a counterexample to the omitted $c$ factor on the right-hand side of eq. `(47)`.
- **Amended formulation** (`WaveStability.lean`, `ErrataWitnesses.lean`): Defining the weighted energy `paperWaveEnergy` with $c^2$ on the spatial gradient norms restores exact energy differentiation `paperWave_hasDerivAt_energy` with right-hand side `-2 * c * sbpNormSq D.bdry3Norm (D.bdry3Extract *ᵥ (P *ᵥ v'(t)))`, energy monotonicity `paperWave_energy_antitone` for `0 ≤ c`, uniqueness from zero initial data `paperWave_eq_zero_of_zero_init`, and the concrete nonzero trajectory witness `twoBlockCurved_wave_antitone` on `twoBlockCurvedDomain`.

## Source & Attribution

- **Title**: *Efficient discretization of the Laplacian on complex geometries*
- **Author(s)**: Gustav Eriksson
- **Copyright**: Copyright © 2024 Gustav Eriksson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09050 (`arXiv:2404.09050v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Repairs

This formalization covers all discrete definitions, operator identities, remarks, and semi-discrete stability results in Sections 2–4 of `report.tex` (`arXiv:2404.09050v1`, prior to `\end{document}` on line 611). Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no additional axioms or conjectures are assumed.

Two statement discrepancies identified in Section 4 of `arXiv:2404.09050v1` are shown not to hold as stated by formal Lean counterexamples on genuine conforming domains and repaired in the formalized theorems (details in `## Formalization Notes`):

1. **Dirichlet projection constraint matrix (Section 4, eqs. 42–43)**: Choosing $L = e_{\partial\Omega_1}$ repeats the north interface corner node row (shared between the two conforming blocks), making $L H_\Omega^{-1} L^\top$ strictly singular for every conforming two-block domain (`weightedGram_bdry1Extract_det_eq_zero`). The repaired stability theorem replaces $L = e_{\partial\Omega_1}$ with an arbitrary full-row-rank matrix $L$ satisfying $\ker L \subseteq \ker e_{\partial\Omega_1}$, explicitly instantiated on the non-affine curved `P = 2` Gauss–Lobatto–Legendre (GLL) two-block mesh `twoBlockCurvedDomain` by `repairedDirichletL`.
2. **Semi-discrete acoustic wave energy balance (Section 4, Lemma 4.1 and eq. 47, `report.tex:471–492`)**: Eq. `(47)` omits $c^2$ on the two spatial gradient energy terms and omits $c$ (requiring $c \ge 0$ for energy decay) on the boundary dissipation term. Both omissions are shown not to hold as stated by explicit trajectories on `twoBlockCurvedDomain` at $c = 2$ (`erratum2_unscaledEnergy_counterexample`, `erratum2_boundaryDissipation_counterexample`) and repaired in `paperWaveEnergy`, `paperWave_hasDerivAt_energy`, `paperWave_energy_antitone`, and `paperWave_eq_zero_of_zero_init`.

**Minor typographical notes in `report.tex` (`arXiv:2404.09050v1`)**:
- Eqs. `(1)` and `(37)` write $\nabla \cdot u$ inside the scalar gradient inner product/norm where $\nabla u$ is intended; the continuous PDE heuristics are outside the formalization scope.
- Eq. `(18)` contains a stray alignment ampersand `$v_{m_i}^{(i)} &$` and subscript $m_i$ in place of $N_i$.
- Eq. `(32)` (`report.tex:368`) writes $d_k^{(l)} \mathbf{v}^{(r)}$ in the second boundary sum where block $(r)$ uses $d_k^{(r)}$; the discrete identity and Lean proof of Lemma 3.1 (`twoBlock_lemma1`) use $d_k^{(r)}$ on block $(r)$.

**Source material not formalized**:
- Continuous PDE statements and energy motivation: eqs. `(1)–(2)` (Section 2) and eqs. `(35)–(38)` (Section 4).
- External figure files referenced as `figs/*.pdf`: the `figs/` directory is not included in the source archive, while the two-block boundary decomposition illustrated in Figure 1 is specified directly in prose at `report.tex:311` and `report.tex:428` and captured in `TwoBlockDomain`.
- Section 5 (`Numerical results`, eqs. `48–50`, HOHQMesh meshes, MATLAB timing benchmarks, Tables and Figures 2–5) and Section 6 (`Conclusions`).

## Module Structure and Source Correspondence

| Module | Paper Section | Key Declarations | Source Correspondence (`arXiv:2404.09050v1`) |
|:--- |:--- |:--- |:--- |
| [`SingleBlock.lean`](Papers/arxiv_2404_09050/SingleBlock.lean) | Section 2 | `sbpInner`, `sbpNormSq`, `IsPaperFirstDerivSBP`, `isPaperFirstDerivSBP_iff_isFirstDerivSBP`, `gll_poly_exact`, `varCoeffSecondDeriv1D`, `tensor2D_eqs`, `physLaplacian_eq_paper`, `physVolumeNorm_eq_paper`, `faceNorm*_eq_matrixProd`, `unitNormal*`, `unitNormal*_unit_orthog`, `normalDeriv*_eq_paper`, `singleBlock_greensFirstIdentity` | Eqs. `(3)–(6)`, Definition 1, eqs. `(7)–(15)` |
| [`MultiBlock.lean`](Papers/arxiv_2404_09050/MultiBlock.lean) | Section 3 | `stackedCoords`, `stackedCoords_eq_embedding_mul`, `remark1_non_gll_sbp`, `TwoBlockDomain`, `IsTwoBlockConforming`, `TwoBlockDomain.interfaceQuadrature_eq`, `TwoBlockDomain.bdry{1,2,3}*`, `TwoBlockDomain.oneSidedModifiedLaplacian`, `TwoBlockDomain.oneSidedSAT_eq_fromBlocks`, `TwoBlockDomain.oneSidedReducedLaplacian_eq_reducedLaplacian`, `TwoBlockDomain.twoBlock_lemma1`, `TwoBlockDomain.generalMultiBlock_greensFirstIdentity` | Eqs. `(16)–(24)`, Remark 1, Remark 2, Lemma 3.1 (eqs. `25–28`), eq. `(34)` |
| [`WaveStability.lean`](Papers/arxiv_2404_09050/WaveStability.lean) | Section 4 | `satNeumann`, `satOutflowA`, `satOutflowB`, `paperWaveA`, `paperWaveB`, `diracSource`, `sbpInner_diracSource`, `paperWaveF`, `paperWaveEnergy`, `paperWave_constraint_invariance`, `paperWave_hasDerivAt_energy`, `paperWave_energy_antitone`, `paperWave_eq_zero_of_zero_init` | Eqs. `(39)–(47)`, Lemma 4.1 (`report.tex:471–492`, repaired) |
| [`ErrataWitnesses.lean`](Papers/arxiv_2404_09050/ErrataWitnesses.lean) | Section 4 | `twoBlockCurvedDomain`, `twoBlockCurvedDomain_conforming`, `repairedDirichletL`, `repairedDirichletL_injective`, `repairedDirichletL_ker_bdry1`, `twoBlockCurved_weightedGram_posDef`, `twoBlockCurved_wave_antitone`, `bdry1Extract_northCorner_eq`, `not_injective_bdry1Extract_transpose_mulVec`, `weightedGram_bdry1Extract_det_eq_zero`, `bdry1Extract_mul_sbpProjection_ne_zero`, `paperUnscaledWaveEnergy`, `erratum2_unscaledEnergy_counterexample`, `erratum2_boundaryDissipation_counterexample` | Joint non-vacuity benchmark, `repairedDirichletL` repair, and formal counterexamples to eqs. `(42)–(43)` and eq. `(47)` |
| [`../arxiv_2404_09050.lean`](Papers/arxiv_2404_09050/) | All | Re-exports `SingleBlock`, `MultiBlock`, `WaveStability`, `ErrataWitnesses` | Umbrella module for `Papers.arxiv_2404_09050` |

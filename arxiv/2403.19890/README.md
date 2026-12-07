# Formalization of `arXiv:2403.19890v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems* by Kevin D. Stubbs, Simon Becker, and Lin Lin (`arXiv:2403.19890v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled LaTeX source (`generalized_gs.tex`) of Kevin D. Stubbs, Simon Becker, and Lin Lin, *On the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems*, `arXiv:2403.19890v1`.

### 1. Non-Degenerate Momentum-Grid Condition in Theorems 1, 2, and 3

- **Source locations (`arXiv:2403.19890v1`)**:
  - Theorem 1 (Section 5.1, `generalized_gs.tex`, lines 586–598)
  - Theorem 2 (Section 5.2, `generalized_gs.tex`, lines 692–705)
  - Theorem 3 (Section 5.2, `generalized_gs.tex`, lines 833–846)
- **Note**: Under the standing definitions of Section 2, the finite Brillouin-zone grid is $\mathcal{K} \cong (\mathbb{Z} / n_{k_x} \mathbb{Z}) \times (\mathbb{Z} / n_{k_y} \mathbb{Z})$ with $n_{k_x}, n_{k_y} \ge 1$ (`eq:mcK`, lines 151–158), subject to Assumption 1 (`assume:grid`, lines 160–164). Theorems 1–3 do not explicitly state a non-degeneracy hypothesis on $\mathcal{K}$; the paper's proofs select $k_0 \in \mathcal{K}$ with $k_0 \neq -k_0$ modulo $\Gamma^*$ (equivalently, $\max(n_{k_x}, n_{k_y}) \ge 3$) both to shift $(k, -k)$ to $(k + q', -k + q')$ with $k + q' \neq -(-k + q')$ (lines 632–638) and to obtain $k_* \in \mathcal{K}$ with $\|u_{k_*}(r)\| \neq \|u_{k_*}(-r)\|$ for some $r \in \Omega$ (lines 640–641, 709).
  When $n_{k_x} = n_{k_y} = 1$, the single-point grid $\mathcal{K} = \{0\}$ satisfies Assumption 1 automatically (via length-$0$ paths), and the reflection symmetry $\|u_0(-r)\| = \|u_0(r)\|$ together with the trace sum rule (`eq:sum-rule`) implies that the form factor matrix $\Lambda_0(q')$ is a scalar multiple of the identity for every $q' \in \Gamma^*$. Consequently, every half-filled Hermitian orthogonal projection $P_0$—including projections that mix opposite Chern sectors—yields a valid Hartree-Fock ground state outside the classifications stated in Theorems 1–3.
  By contrast, whenever $|\mathcal{K}| = n_{k_x} n_{k_y} > 1$—including the $2$-torsion grids $2 \times 1$, $1 \times 2$, and $2 \times 2$ where every $k = -k$—there exists a nonzero $k_1 \in \mathcal{K}$, and the off-diagonal momentum-transfer commutator $P(0, 0)\Lambda_0(k_1 + G) = \Lambda_0(k_1 + G)P(k_1, k_1)$ for all $G \in \Gamma^*$, combined with 2D Fourier uniqueness and the pole asymptotics of $F_{k_1}(r)$ near $r = 0$, still forces Chern-sector decoupling (`tbgSpinlessBloch_formFactor_offdiag_kill`). Hence $1 < n_{k_x} n_{k_y}$ ($\neg(n_{k_x} = 1 \wedge n_{k_y} = 1)$) is the sharp necessary-and-sufficient grid condition for Theorems 1–3.
- **Formalized counterexamples (on `exampleTBG2ZeroMode` and `exampleCoulombPotential`, satisfying `GridAssumption` and all standing assumptions)**:
  - `Papers.arxiv_2403_19890.tbg2_spinless_counterexample_1x1` (`Papers/arxiv_2403_19890/BoundaryAndErrata.lean`): for $n_{k_x} = n_{k_y} = 1$, the Chern-mixing projection $P_0 = \frac{1}{2} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ is a half-filled Hartree-Fock ground state distinct from $\mathrm{diag}(1, 0)$ and $\mathrm{diag}(0, 1)$.
  - `Papers.arxiv_2403_19890.tbg2_valley_counterexample_1x1` (`Papers/arxiv_2403_19890/BoundaryAndErrata.lean`): for $n_{k_x} = n_{k_y} = 1$, the block-diagonal Chern-mixing projection $P_0 = \frac{1}{2} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \oplus \frac{1}{2} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ is a half-filled Hartree-Fock ground state lying outside all three $\mathrm{U}(2) \times \mathrm{U}(2)$ orbits of Theorem 2.
  - `Papers.arxiv_2403_19890.tbg2_valley_spin_counterexample_1x1` (`Papers/arxiv_2403_19890/BoundaryAndErrata.lean`): for $n_{k_x} = n_{k_y} = 1$, an $8 \times 8$ Chern-mixing orthogonal projection of trace $4$ is a half-filled Hartree-Fock ground state lying outside all five $\mathrm{U}(4) \times \mathrm{U}(4)$ orbits of Theorem 3.
- **Amended statements**: Adding the sharp necessary-and-sufficient non-degeneracy hypothesis `hnt : 1 < nkx * nky` (`¬(nkx = 1 ∧ nky = 1)`) — ruling out only the single-point $1 \times 1$ grid above — restores Theorems 1–3 verbatim:
  - `Papers.arxiv_2403_19890.tbg2_spinless_ground_states` (`Papers/arxiv_2403_19890/TBGManifold.lean`)
  - `Papers.arxiv_2403_19890.tbg2_valley_ground_states` (`Papers/arxiv_2403_19890/TBGValley.lean`)
  - `Papers.arxiv_2403_19890.tbg2_valley_spin_ground_states` (`Papers/arxiv_2403_19890/TBGValleySpin.lean`)

### 2. Minor Basis-Ordering and Index Clarifications

- **Pair-product second momentum index** (`generalized_gs.tex`, line 530 vs. line 537): Line 530 writes $\langle u_{m\mathbf k}(\mathbf r), u_{n\mathbf k}(\mathbf r)\rangle$ for $[\rho_{\mathbf k,\mathbf k'}(\mathbf r)]_{m,n}$; matching line 537 (`eq:rho-fourier-transform`), `pairProduct` uses $\langle u_{m\mathbf k}(\mathbf r), u_{n\mathbf k'}(\mathbf r)\rangle$.
- **Kronecker factor order in Theorem 3** (`generalized_gs.tex`, line 687 vs. line 845): Theorem 3 lists the five $8 \times 8$ diagonal generators in spin-outer order $I_2 \otimes \rho_{\mathbf k,\mathbf k}^{\mathrm{V}}(\mathbf r)$ (line 845), whereas the display on line 687 reverses the Kronecker factors as $\rho_{\mathbf k,\mathbf k}^{\mathrm{V}}(\mathbf r) \otimes I_2$; `tbgValleySpinBloch` adopts the spin-outer convention matching line 845.

## Source & Attribution

- **Title**: *On the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems*
- **Author(s)**: Kevin D. Stubbs, Simon Becker, Lin Lin
- **Copyright**: Copyright © 2024 Kevin D. Stubbs, Simon Becker, Lin Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19890 (`arXiv:2403.19890v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All theorems, propositions, lemmas, corollaries, and remarks of `arXiv:2403.19890v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms. Every declaration in `Papers/arxiv_2403_19890/` resides inside `namespace Papers.arxiv_2403_19890`.

- **Many-body Fock space & Wick's theorem**: Built on the reusable finite-dimensional fermionic Fock space module `PaperLib.LinearAlgebra.QuantumInformation.FermionicFock`, proving the canonical anticommutation relations (CAR), Slater determinant 1-RDMs, two-body Wick's theorem, quadratic density-operator expectations, and realization of every Hermitian idempotent matrix of trace $r$ as the 1-RDM of an orthonormal $r$-particle Slater determinant.
- **Chiral TBG-2 Bloch construction**: Following Section 5.1 of the paper (which quotes the magic-angle zero-mode spinor $u_{\mathbf 0}$ of Becker–Humbert–Zworski 2022 and builds $u_{\mathbf k}(r) = F_{\mathbf k}(r) u_{\mathbf 0}(r)$ via the odd Jacobi theta function $\theta$), `TBG2ZeroMode` captures a continuous $\Gamma$-periodic spinor $u_{\mathbf 0} \in C(\mathbb{T}^2, \mathbb{C}^2)$ with a unique simple zero at the origin and $\mathcal{L}$-symmetry norm invariance $\|u_{\mathbf 0}(-r)\| = \|u_{\mathbf 0}(r)\|$. The odd Jacobi theta function `theta1` and Bloch factor `tbgFactor` are constructed explicitly from `TauCeti.qTheta`, yielding the normalized continuous Bloch families `tbgSpinlessBloch`, `tbgValleyBloch`, and `tbgValleySpinBloch`, the trace sum rule (`eq:sum-rule`), and fine-grid satisfaction of `GridAssumption` (`exists_gridAssumption_tbg`). An explicit non-degenerate witness `exampleTBG2ZeroMode` and radial potential `exampleCoulombPotential` establish joint satisfiability of all hypotheses of Theorems 1–3 (`exists_tbg2_intended_domain_witness`).
- **Open conjecture & grid non-degeneracy**: The Section 1.2 many-body ground-state span conjecture is formalized as the named predicate `ManyBodyGroundStatesSpanConjecture`. Theorems 1–3 (Sections 5.1–5.2) include the sharp necessary-and-sufficient momentum-grid non-degeneracy condition `1 < nkx * nky` (`¬(nkx = 1 ∧ nky = 1)`), covering both grids with `∃ k₀, k₀ ≠ -k₀` and `2`-torsion grids (`2 × 1`, `1 × 2`, `2 × 2`); explicit `1 × 1` grid counterexamples showing necessity are proved in `BoundaryAndErrata.lean` and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`sec:flat-band-inter`), Appendix A (`lem:form-factor-identities`) | `Papers/arxiv_2403_19890/Defs.lean` | `KGrid`, `ModeIndex`, `FlatBandSystem`, `GridAssumption`, `formFactor`, `formFactor_conjTranspose`, `formFactor_shift`, `densityOp`, `adjoint_densityOp`, `CoulombPotential`, `fbiHamiltonian`, `IsManyBodyGroundState`, `IsHFGroundState` |
| Finite-dimensional fermionic Fock space, CAR, Slater determinants, Wick's theorem | `PaperLib/LinearAlgebra/QuantumInformation/FermionicFock.lean` | `FermionicFock`, `fermionCreate_anticomm`, `fermionCreate_annihilate_anticomm`, `slaterDet`, `oneRDM_slaterDet`, `wick_slaterDet`, `quadratic_expectation_slaterDet`, `exists_slaterDet_oneRDM_eq` |
| Section 2 (`prop:half-filling`), Section 3 (`lem:trace-lemma`, `eq:hf-energy2`, `eq:hf-energy`, `eq:hf-energy-commutator`), Appendix B | `Papers/arxiv_2403_19890/HartreeFockEnergy.lean` | `manyBodyGroundState_half_filling`, `re_trace_mul_conjTranspose_mul`, `hfEnergy_eq_block_form`, `hfEnergy_eq_matrix_form`, `hfEnergy_eq_commutator_form`, `isHFGroundState_iff_trace_and_comm`, `comm_formFactor_recip_of_isHFGroundState` |
| Section 4 (`lem:full-rank`, `prop:pseudo-ferromagnetism`, `coro:uniform-filling`) | `Papers/arxiv_2403_19890/Ferromagnetism.lean` | `exists_recip_formFactor_isUnit`, `ferromagnetic_step`, `ferromagnetic_path_transport`, `pseudo_ferromagnetism_diag`, `pseudo_ferromagnetism`, `rank_block_shift_eq`, `uniform_filling`, `trace_block_diag_eq_M` |
| Section 5 (`lem:sylvester`, `prop:no-translation-breaking`) & Section 5.3 (`prop:translation-breaking-alg`) | `Papers/arxiv_2403_19890/SylvesterAlgorithm.lean` | `sylvester_zero_solution`, `sylvester_unique_zero`, `no_translation_breaking`, `sylvMat`, `sylvMat_mulVec_vec`, `sylvGram`, `sylvGram_posSemidef`, `sylvGram_mulVec_eq_zero_iff`, `tendsto_sylvGramTrunc`, `tendsto_tail_formFactor_normSq` |
| Section 5.1 (`eq:identity`, odd Jacobi theta function $\theta$, Bloch factor $F_{\mathbf k}(r)$) | `Papers/arxiv_2403_19890/JacobiTheta.lean` | `omega`, `qOmega`, `theta1`, `theta1_neg`, `theta1_eq_zero_iff`, `deriv_theta1_zero_ne_zero`, `tbgFactor`, `tbgFactor_eq_paper_formula`, `tbgFactor_neg`, `tbgFactor_zero_iff` |
| Section 5.1 (`eq:rho-fourier-transform`, `eq:commutator-q0-real`, `eq:symmetries`, `eq:pair-product-tbg2`) | `Papers/arxiv_2403_19890/TorusFourier.lean` | `Torus2`, `torus2Measure`, `fourierCoeff2`, `eq_zero_of_forall_fourierCoeff2_eq_zero`, `ContinuousBlochSystem`, `pairProduct`, `comm_pairProduct_iff_comm_formFactorRecip`, `symQ`, `symL`, `symQ_symL_comm`, `norm_symL2` |
| Section 5.1–5.2 (chiral TBG-2 spinless/valley/spin Bloch systems, `eq:sum-rule`, fine-grid connectivity) | `Papers/arxiv_2403_19890/TBGSystems.lean` | `TBG2ZeroMode`, `exampleTBG2ZeroMode`, `tbgBlochGrid`, `tbgSpinlessBloch`, `tbgSpinlessBloch_sum_rule`, `tbgSpinlessBloch_formFactor_offdiag_kill`, `tbgValleyBloch`, `tbgValleySpinBloch`, `exists_gridAssumption_tbg`, `exampleCoulombPotential` |
| Section 5.1 (Theorem 1) & shared Chern-decoupling engine | `Papers/arxiv_2403_19890/TBGManifold.lean` | `exists_unitary_conj_diagonal_of_hermitian_idempotent`, `block_diag_const_isHFGroundState_iff`, `tbg_translation_invariant_and_chern_comm`, `tbg_translation_invariant_and_chern_comm_of_nontrivial`, `tbg2_spinless_ground_states` |
| Section 5.2 (Theorem 2, Remark 2(1)–(3)) | `Papers/arxiv_2403_19890/TBGValley.lean` | `valleyPerm`, `valleySymGroup`, `chernOpValley`, `comm_chernOpValley_iff`, `tbg2_valley_ground_states`, `valleySymGroup_preserves_isHFGroundState`, `valley_qh_orbit_pos`, `valley_qh_orbit_neg`, `valley_ivc_orbit_nontrivial` |
| Section 5.2 (Theorem 3, Remark 2(2) `U(4) × U(4)` symmetry) | `Papers/arxiv_2403_19890/TBGValleySpin.lean` | `valleySpinPerm`, `valleySpinSymGroup`, `chernOpValleySpin`, `tbg2_valley_spin_ground_states`, `valleySpinSymGroup_preserves_isHFGroundState` |
| Section 1.2 (Conjecture), boundary counterexamples, non-vacuity witness | `Papers/arxiv_2403_19890/BoundaryAndErrata.lean` | `ManyBodyGroundStatesSpanConjecture`, `tbg2_spinless_counterexample_1x1`, `tbg2_valley_counterexample_1x1`, `tbg2_valley_spin_counterexample_1x1`, `exists_tbg2_intended_domain_witness` |

## Verification

Build the paper entry point and its reusable Fock space dependency with:

```bash
lake build --no-ansi -q PaperLib.LinearAlgebra.QuantumInformation.FermionicFock Papers_arxiv_2403_19890
```

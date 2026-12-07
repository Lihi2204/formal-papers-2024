# Solving the $KP$ Problem with the Global Cartan Decomposition (`arXiv:2404.02358v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elija Perrier and Christopher S. Jackson, *"Solving the $KP$ problem with the Global Cartan Decomposition"* (`arXiv:2404.02358v1`, `main.tex`).

## Source & Attribution

- **Title**: *Solving the $KP$ problem with the Global Cartan Decomposition*
- **Author(s)**: Elija Perrier, Christopher S. Jackson
- **Copyright**: Copyright © 2024 Elija Perrier, Christopher S. Jackson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02358 (`arXiv:2404.02358v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and disproof in `Papers/arxiv_2404_02358/` is verified in `namespace Papers.arxiv_2404_02358` with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical shared carriers are used throughout: `LieAlgebra.IsSymmetricDecomposition` and involutive Lie automorphisms (`PaperLib.Geometry.Lie.SymmetricPair`), `LieAlgebra.Unitary.su` and `traceBilinForm` (`PaperLib.Algebra.Lie.Unitary`), `Matrix.expSU` and `specialUnitaryGroup` (`PaperLib.Analysis.Matrix.SpecialUnitaryExp`), Pauli matrices and `SU(2)` torus (`TauCeti.LinearAlgebra.Matrix.Pauli`, `TauCeti.RepresentationTheory.SU2.Basic`), and operator adjoint exponentials (`TauCeti.Geometry.Lie.Adjoint.OperatorExponential`).
- The paper's optimality conjecture (`L334`, `L367`) is formalized as a named `Prop` definition `Papers.arxiv_2404_02358.ConstantThetaOptimalityConjecture`, paired with verified joint non-vacuity witnesses on `su (Fin 2)` (`nonvacuous_constantThetaOptimalityConjecture_su2`) and `su (Fin 3)` (`nonvacuous_constantThetaOptimalityConjecture_su3`) via `constTheta_control_realizes_cost`.
- Local sign, index, and non-abelian holonomy discrepancies identified in `arXiv:2404.02358v1` are repaired in the main development, formally refuted by explicit counterexamples under standard Lean axioms in `Papers/arxiv_2404_02358/ErrataDisproofs.lean`, and documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`CartanDecomposition.lean`](Papers/arxiv_2404_02358/CartanDecomposition.lean) | Sec. 2.3, 2.4, 2.7; App. A, B, C | `cartanProj`, `cartanProj_kak_exp`, `matrixCartanChi`, `adCosh`, `adSinh`, `adCos`, `adSin`, `exp_I_smul_conj`, `adCos_of_commutator_sq`, `adSin_of_commutator_sq`, `hasDerivAt_exp_of_commute`, `hasDerivAt_kak_maurerCartan_I_smul`, `kak_maurerCartan_proj_decomp` |
| [`ConstantThetaControl.lean`](Papers/arxiv_2404_02358/ConstantThetaControl.lean) | Sec. 2.2, 2.4–2.7; App. A, C | `bilinForm_eq_zero_of_isSymmetricDecomposition`, `lineElement_pythagoras`, `minimalConnection_optimality`, `constThetaTurnRate`, `constThetaDriftP`, `constThetaHamGen`, `constThetaKAKTraj`, `constThetaJurdjevicTraj`, `constThetaKAK_eq_jurdjevic`, `hasDerivAt_constThetaKAK`, `hasDerivAt_geodesicFrame_minimalConnection`, `constThetaTraj_commutant_holonomy`, `constThetaTraj_mem_specialUnitary`, `constTheta_control_realizes_cost`, `cwSpeedSq`, `cwLagrangian`, `cwLagrangian_hasDerivAt_*`, `constTheta_action_reduction`, `ConstantThetaOptimalityConjecture` |
| [`SU2Control.lean`](Papers/arxiv_2404_02358/SU2Control.lean) | Sec. 3.1 ($SU(2)$ control & Boozer bridge) | `su2J`, `su2CartanS`, `su2K`, `su2P`, `su2_isSymmetricDecomposition`, `su2_bracketSpan_eq_top`, `su2_kak_cartanProj`, `su2_adCos`, `su2_I_smul_adSin`, `hasDerivAt_su2_kak_maurerCartan`, `su2_lineElement`, `su2_commutant_iff`, `su2_winding_min_n_one`, `su2OptimalTime`, `su2OptimalTurnRate`, `su2OptimalTheta`, `su2OptimalKAK_spec`, `su2_boozer_bridge`, `nonvacuous_constantThetaOptimalityConjecture_su2` |
| [`SU3BasisAndTable.lean`](Papers/arxiv_2404_02358/SU3BasisAndTable.lean) | Sec. 3.2 (Gell-Mann basis & Table 1) | `su3Lam`, `su3HIII`, `su3HIIIPerp`, `su3HIIIPerpPP`, `su3HIIIPP`, `su3TableGen`, `su3TableEntry`, `bracket_su3TableGen`, `bracket_I_smul_su3Lam_root` |
| [`SU3Control.lean`](Papers/arxiv_2404_02358/SU3Control.lean) | Sec. 3.2 ($SU(3)$ & Hadamard synthesis) | `exp_smul_I_of_cube_eq_self`, `su3K`, `su3P`, `su3_isSymmetricDecomposition`, `su3_bracketSpan_eq_top`, `su3_commutant_m_iff`, `su3_adCos_*`, `su3_I_smul_adSin_*`, `su3_general_target_and_norm`, `nonvacuous_constantThetaOptimalityConjecture_su3`, `su3DalK`, `su3DalP`, `su3Dal_isSymmetricDecomposition`, `su3Dal_bracketSpan_eq_top`, `hadamardGateSU3`, `dal_hamiltonian_conj`, `su3_hadamard_constTheta_spec`, `su3_hadamard_dal_realizes_cost` |
| [`ErrataDisproofs.lean`](Papers/arxiv_2404_02358/ErrataDisproofs.lean) | Counterexamples to source discrepancies | `errata_nonabelian_commutant_holonomy`, `errata_table1_*`, `errata_L822_*` .. `errata_L1780_*` (all 19 items in [Formalization Notes](#formalization-notes)) |
| [`../arxiv-2404.02358.lean`](Papers/arxiv_2404_02358/) | Umbrella export | Re-exports all modules above |

## Formalization Notes

This note documents local mathematical discrepancies observed in Elija Perrier and Christopher S. Jackson, *"Solving the $KP$ problem with the Global Cartan Decomposition"* (`arXiv:2404.02358v1`, `main.tex`). Each item below is paired with a formal counterexample or disproof proved strictly under standard Lean axioms in [`ErrataDisproofs.lean`](Papers/arxiv_2404_02358/ErrataDisproofs.lean) and with the repaired statement in the main formalization modules.

### 1. Non-Abelian Commutant Holonomy Identity

- **Source location**: `main.tex:362`, `main.tex:380` (`eqn:main-x=1-cosadthetabigphi`), `main.tex:1167`, `main.tex:1720–1728`, `main.tex:1740` (`eqn:general:optimaltimeconstraints`), `arXiv:2404.02358v1`.
- **Source statement**: For general $(K, P)$ and constant-$\Theta$ paths with $\exp(\Phi) \in M$ (commuting with $e^{i\Theta}$), the holonomy $U(T) U(0)^{-1}$ is equated with $e^{\pm(1 - \cos\mathrm{ad}_\Theta)(\Phi)}$ via $X = (1 - \cos\mathrm{ad}_\Theta)(\Phi)$, collapsing products of exponentials $\exp(-\cos(\mathrm{ad}_\Theta)\Phi)\exp(\Phi)$ into $\exp(\Phi - \cos(\mathrm{ad}_\Theta)\Phi)$ even when $K$ is non-abelian.
- **Disproof & repair**: In general non-abelian $K$, `constThetaKAKTraj T Θ Φ T * exp (-(I • Θ))` equals `exp (-(adCos Θ Φ)) * exp Φ` (`ConstantThetaControl.constThetaTraj_commutant_holonomy`), and collapses to `exp (Φ - adCos Θ Φ)` under the additional commutativity hypothesis `Commute (adCos Θ Φ) Φ` (satisfied in $SU(2)$ and single-root $SU(3)$ examples, e.g., D'Alessandro--Albertini). Theorem `Papers.arxiv_2404_02358.errata_nonabelian_commutant_holonomy` gives an explicit `SU(3)` counterexample with `Θ = (π/2) • λ₅` (`I • Θ ∈ su3P_mat`) and `Φ = -i (2√2 π λ₁ + 2π H_III^⊥) ∈ su3K_mat` where `exp Φ = 1` (hence `Commute (exp Φ) (exp (I • Θ))`) and `exp (-(adCos Θ Φ)) * exp Φ = 1`, while both `exp (Φ - adCos Θ Φ)` and `exp (-(Φ - adCos Θ Φ))` have trace $1 + 2\cos(2\sqrt{3}\pi) \neq 3$ and therefore are not equal to $1$.

### 2. Table 1 Commutator Sign Flips

- **Source location**: `main.tex:789` and `main.tex:797` (Table 1, ), `arXiv:2404.02358v1`.
- **Source statement**: Table 1 prints `[-iλ₅, -iλ₇] = +iλ₂` (`main.tex:789`) and `[-iλ₇, -iλ₅] = -iλ₂` (`main.tex:797`).
- **Disproof & repair**: By direct matrix multiplication of the Gell-Mann matrices (`main.tex:728–746`), `[-iλ₅, -iλ₇] = -iλ₂` and `[-iλ₇, -iλ₅] = +iλ₂`. Formalized in `Papers.arxiv_2404_02358.errata_table1_lam5_lam7` and `Papers.arxiv_2404_02358.errata_table1_lam7_lam5`; repaired in the full 64-entry relation `SU3BasisAndTable.bracket_su3TableGen`.

### 3. $SU(3)$ Basis Signs, $\mathrm{ad}_\Theta^2$ Action, and Commutant Parameterization

1. **Missing $i$ in $\mathrm{ad}_\Theta^2(-i H_{\mathrm{III}}^\perp)$ (`main.tex:822`)**:
   - The right-hand side prints `(-2θ)^2 (-H_III^⊥)`, omitting the factor `i` (true value `(-2θ)^2 (-i H_III^⊥)` for $\Theta = \theta\lambda_5$). Disproved for all $\theta \neq 0$ by `Papers.arxiv_2404_02358.errata_L822_ad_sq_missing_I`.
2. **Sign flip in $H_{\mathrm{III}}^{\perp''}$ (`main.tex:842`)**:
   - The definition $-(\sqrt{3} H_{\mathrm{III}} + H_{\mathrm{III}}^\perp)/2$ evaluates to $\mathrm{diag}(0, -1, 1)$, not the printed $\mathrm{diag}(0, 1, -1)$. Disproved by `Papers.arxiv_2404_02358.errata_L842_HIIIPerpPP_diag`; exact diagonal matrix proved in `SU3BasisAndTable.su3HIIIPerpPP_eq_diagonal`.
3. **Sign/entry discrepancy in $H_{\mathrm{III}}''$ (`main.tex:850`)**:
   - The definition $(-3 H_{\mathrm{III}}^\perp - \sqrt{3} H_{\mathrm{III}})/2$ evaluates to $\mathrm{diag}(-1, -1, 2)$, not the printed $\mathrm{diag}(-2, 1, 1)$. Disproved by `Papers.arxiv_2404_02358.errata_L850_HIIIPP_diag`; exact diagonal matrix proved in `SU3BasisAndTable.su3HIIIPP_eq_diagonal`.
4. **$\cos(\mathrm{ad}_\Theta)$ eigenvalue claim on $-i H_{\mathrm{III}}^{\perp''}$ (`main.tex:1162`, `eqn:su3:cosalphaexpansion`, and downstream `L1168`, `L1218`)**:
   - Because $H_{\mathrm{III}}^{\perp''} = -(\sqrt{3} H_{\mathrm{III}} + H_{\mathrm{III}}^\perp)/2$ mixes the $0$-eigenvalue direction $H_{\mathrm{III}}$ and the $2\theta$-eigenvalue direction $H_{\mathrm{III}}^\perp$, $-i H_{\mathrm{III}}^{\perp''}$ is not an eigenvector of $\cos(\mathrm{ad}_\Theta)$ with eigenvalue $\cos(2\theta)$ (unlike $-i H_{\mathrm{III}}^\perp$). Disproved at $\theta = \pi/2$ by `Papers.arxiv_2404_02358.errata_L1162_cos_ad_HIIIPerpPP`; exact action and repaired basis decomposition (`H_III^⊥` replacing `H_III^{\perp''}`) proved in `SU3Control.su3_adCos_HIIIPerpPP` and `SU3Control.su3_general_target_and_norm`.
5. **Generic $2\pi k$-quantized commutant membership (`main.tex:1222`)**:
   - Elements $\Phi = -i\phi_3 \sqrt{3} H_{\mathrm{III}} - i 2\pi k (n^x \lambda_1 + n^y \lambda_2 + n^z H_{\mathrm{III}}^{\perp''})$ with arbitrary unit vector $\hat{n}$ and $k \in \mathbb{Z}$ do not in general exponentiate into the commutant $M$. Disproved at $\hat{n} = (\sqrt{105}/13, 0, 8/13)$, $k = 1$, $\phi_3 = 0$, $\theta = \pi/2$ (both with $H_{\mathrm{III}}^{\perp''}$ and with $\mathrm{diag}(0, 1, -1)$) by `Papers.arxiv_2404_02358.errata_L1222_commutant_membership`.
6. **Root-space commutator equations with $i\lambda_5$ (`main.tex:1231`)**:
   - Prints `[iλ₅, iλ₄] = 2iλ₃` and `[iλ₅, iλ₃] = -2iλ₄`, whereas the true commutators are `[iλ₅, iλ₄] = 2i H_III^⊥` and `[iλ₅, iλ₃] = -iλ₄`. Disproved by `Papers.arxiv_2404_02358.errata_L1231_commutator_lam5_lam4_lam3`; true brackets proved in `SU3BasisAndTable.bracket_I_smul_su3Lam_root`.

### 4. D'Alessandro--Albertini Hadamard Gate and Hamiltonian Signs

1. **Hadamard exponential sign (`main.tex:1290`)**:
   - The displayed Hadamard matrix `hadamardGateSU3` (`main.tex:1286–1289`) equals $\exp(+\frac{i\pi}{4}\lambda_6)$ (consistent with `main.tex:1356–1360`), not the printed $\exp(-\frac{i\pi}{4}\lambda_6)$. Disproved by `Papers.arxiv_2404_02358.errata_L1290_hadamard_exp_sign`; repaired in `SU3Control.hadamardGateSU3_eq_exp`.
2. **Conjugated Hamiltonian sine generator (`main.tex:1429`)**:
   - For $A = -\frac{7}{\sqrt{15}}(i\lambda_6)$ and $P = i\lambda_1$, $\exp(t A) P \exp(-t A)$ evaluates to $\cos(\omega t)(i\lambda_1) - \sin(\omega t)(i\lambda_5)$ ($\omega = 7/\sqrt{15}$), not $\cos(\omega t)(i\lambda_1) \pm \sin(\omega t)(i\lambda_6)$. Disproved at $t = \pi/(2\omega)$ by `Papers.arxiv_2404_02358.errata_L1429_hamiltonian_sin_term`; repaired identity proved in `SU3Control.dal_hamiltonian_conj`.

### 5. General, $SU(2)$, and Appendix Discrepancies

1. **Jurdjevic product order and ODE (`main.tex:283–284`, `eqn:jurdgeodesicsolutions`)**:
   - The curve $\gamma(t) = e^{(-A+P)t} e^{-At}$ satisfies $\gamma'(0) = -2A + P$, rather than $\gamma(0)(e^{Kt} P e^{-At})|_{t=0} = P$ (using the opposite factor ordering to $e^{-At} e^{(A+P)t}$). Disproved on $SU(2)$ by `Papers.arxiv_2404_02358.errata_L284_jurdjevic_ode`; repaired ODE and equivalence proved in `ConstantThetaControl.constThetaKAK_eq_jurdjevic` and `hasDerivAt_constThetaJurdjevic`.
2. **Alternative $KAK$ conjugation sign (`main.tex:307`, `eqn-u-kak`)**:
   - Prints $k e^{i\Theta} c = q e^{-i c^{-1}\Theta c}$ instead of $q e^{+i c^{-1}\Theta c}$ (as correctly written at `L470`, `L1453`, `L1703`). Disproved by `Papers.arxiv_2404_02358.errata_L307_kak_conj_sign`; repaired in `CartanDecomposition.kak_eq_mul_exp_conj`.
3. **Missing factor $i$ in $\sinh(\mathrm{ad}_{i\Theta})$ (`main.tex:433`)**:
   - Prints $\sinh(\mathrm{ad}_{i\Theta}) = \sin(\mathrm{ad}_\Theta)$, omitting the factor $i$ on the right-hand side (`i sin(ad_Θ)`). Disproved by `Papers.arxiv_2404_02358.errata_L433_adSinh_missing_I`; repaired in `CartanDecomposition.I_smul_adSin_eq_adSinh_I_smul`.
4. **Variational derivative sum (`main.tex:571`)**:
   - Prints $dS = \frac{\dot\phi}{\dot t} + \frac{\dot\theta}{\dot t} = 0$ instead of the separate stationarity conditions $\frac{\partial T}{\partial\dot\phi} \propto \frac{\dot\phi}{\dot t} = \text{const}$ and $\frac{\partial T}{\partial\dot\theta} \propto \frac{\dot\theta}{\dot t} = 0$. Disproved whenever $\dot\phi > 0$, $\dot t > 0$, $\dot\theta = 0$ by `Papers.arxiv_2404_02358.errata_L571_dS_sum_nonzero`.
5. **Missing `1 -` in $\sin^2\theta$ (`main.tex:629`)**:
   - Prints $\sin^2\theta = (1 - \eta/(n\pi))^2 = 2\eta/(n\pi) - (\eta/(n\pi))^2$, omitting `1 -` before $(1 - \eta/(n\pi))^2$. Disproved at $\eta = \pi/2, n = 1$ by `Papers.arxiv_2404_02358.errata_L629_sin_sq_identity`; exact arc-length identity proved in `SU2Control.su2_winding_arcLength`.
6. **Half-angle factor in $SU(2)$ Hamiltonian conjugation (`main.tex:649`)**:
   - Prints $\Omega e^{-i J_z \lambda t / 2} J_x e^{i J_z \lambda t / 2}$ instead of $\Omega e^{-i J_z \lambda t} J_x e^{i J_z \lambda t}$ (already normalized at `L645` and yielding `L679`, since $J_z = \sigma_z/2$). Disproved at $\Omega = 1, \lambda = 1, t = \pi/2$ by `Papers.arxiv_2404_02358.errata_L649_hamiltonian_half_angle`.
7. **Missing $T^{-1}$ in Appendix A optimal Hamiltonian (`main.tex:1745`, `eqn:general:timeoptimalhamiltonian`)**:
   - Omits the factor $1/T$ present in $\Lambda = \cos(\mathrm{ad}_{\Theta_*})\Phi_* / T$ (`L1753`) and required for unit normalization $|H(t)| = \Omega$ (`L867`, `L1420`, `L1748` noting $\dot\Phi = \Phi/T$). Disproved on $SU(2)$ by `Papers.arxiv_2404_02358.errata_L1745_hamiltonian_missing_T_inv`.
8. **Appendix B typo writing $\Theta \in \mathfrak{k}$ (`main.tex:1780`)**:
   - Prints $\Theta \in \mathfrak{k}$ instead of $\Theta \in \mathfrak{p}$ (or $i\Theta \in \mathfrak{p}$) in stating $[\Theta, \mathfrak{k}] \subseteq \mathfrak{p}$. Disproved on `SU(3)` by `Papers.arxiv_2404_02358.errata_L1780_theta_in_k`.

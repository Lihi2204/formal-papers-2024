# Formalization of `arXiv:2407.01451v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Penghua Chen, Bowen Yan, and Shawn X. Cui, *Representing arbitrary ground states of the toric code by a restricted Boltzmann machine* (`arXiv:2407.01451v3`, Phys. Rev. B 111, 045101 (2025)), inside `namespace Papers.arxiv_2407_01451`.

## Formalization Notes

Formal counterexamples and sharp mathematical repairs for the four mathematical misstatements identified in Penghua Chen, Bowen Yan, and Shawn X. Cui, *Representing arbitrary ground states of the toric code by a restricted Boltzmann machine*, `arXiv:2407.01451v3` (`main.tex`), compiled and verified under standard Lean axioms in `Papers/arxiv_2407_01451/Errata.lean`.

### 1. Modular period $\pmod{\pi}$ vs. $\pmod{\pi i}$ in Section 5 and Appendix A

- **Compiled location (`arXiv:2407.01451v3`)**: `main.tex`, Section 5 (lines 249 and 259) and Appendix A (line 540).
- **Statement in source**: The paper states the face and vertex parameter solutions as
  - $b_f = 0 \pmod{\pi}$ and $w_{f,j} = \frac{\pi}{4} i, \frac{3\pi}{4} i \pmod{\pi}$ (with an even number equal), and
  - $b_v = 0 \pmod{\pi}$ and $w_{v,j} = 0, \frac{\pi}{2} i \pmod{\pi}$ (or three in $\{0, \frac{\pi}{2}\} \pmod{\pi}$ and one free),
  while using the unrescaled hyperbolic factors $\Gamma_f = 2\cosh(b_f + \sum_{j \in s(f)} w_{f,j}\sigma_j^z)$ and $\Gamma_v = 2\cosh(b_v + \sum_{j \in s(v)} w_{v,j}\sigma_j^z)$ rather than the $1/i$-rescaled cosine convention of Appendix B.
- **Why it fails literally**: Because $\cosh(z + \pi)$ does not share the zeros or modulus of $\cosh(z)$, shifting any parameter by $\pi$ (along the real axis) destroys the stabilizer conditions. Specifically, $\cosh(\pi + \frac{\pi}{2}i) \neq 0$ breaks face-stabilizer vanishing on odd-parity plaquettes, and shifting vertex parameters by $\pi$ strictly decreases $|\Gamma_v|$ under vertex flips on the all-up state.
- **Formal counterexamples (`Papers.arxiv_2407_01451`)**:
  - `erratum_face_real_pi_bias_counterexample`: $(b_f, w_{f,j}) = (\pi, \frac{\pi}{4}i)$ satisfies $b_f \equiv 0 \pmod{\pi}$ yet fails `IsFaceStabilizerParams` and violates $B_f |\Psi\rangle = |\Psi\rangle$ on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$).
  - `erratum_face_real_pi_weight_counterexample`: $(b_f, w_{f,0}, w_{f,1..3}) = (0, \frac{\pi}{4}i + \pi, \frac{\pi}{4}i)$ satisfies $w_{f,j} \equiv \frac{\pi}{4}i \pmod{\pi}$ yet fails `IsFaceStabilizerParams` and violates $B_f |\Psi\rangle = |\Psi\rangle$ on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$).
  - `erratum_vertex_real_pi_bias_counterexample`: $(b_v, w_{v,j}) = (\pi, \pi)$ satisfies $b_v \equiv w_{v,j} \equiv 0 \pmod{\pi}$ yet strictly alters $|\Psi(h_{(0,0)}(S_0))| < |\Psi(S_0)|$ and fails `IsToricGroundState` on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$).
- **Sharp mathematical repairs (`Papers.arxiv_2407_01451`)**:
  - `erratum_face_mod_pi_I_repair`: for the unrescaled hyperbolic face weights, the modular period is $\pi i$ (along the imaginary axis).
  - `erratum_face_rescaled_cosine_repair`: after dividing $(b_f, w_{f,j})$ by $i$ (matching Appendix B's cosine convention), the modular period is $\pi$.
  - `erratum_face_stabilizer_of_isFaceStabilizerParams`: every pair $(b_f, w_{f,j})$ satisfying `IsFaceStabilizerParams` yields exact face-stabilizer invariance $B_f |\Psi\rangle = |\Psi\rangle$ on any torus.
  - `erratum_vertex_mod_pi_I_repair`: for the unrescaled hyperbolic vertex weights $(b_v, w_{v,j})$, shifting $b_v$ and each $w_{v,j}$ by arbitrary integer multiples of $\pi i$ preserves both `VertexCriteriaSystem` and exact 2D toric code ground-state invariance `IsToricGroundState` on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$).

### 2. Unmultiplied hidden bias $b$ in Section 8, Equation (25)

- **Compiled location (`arXiv:2407.01451v3`)**: `main.tex`, Section 8, Equation (25) (line 464).
- **Statement in source**: Equation (25) writes
  $$\sum_{u=0}^{N-1} \exp\Bigl(b + \sum_i u w_i v_i\Bigr) = \frac{1 - \exp(2\pi i (b + \sum_i v_i))}{1 - \exp(2\pi i (b + \sum_i v_i)/N)} = \begin{cases} N & \text{if } b + \sum_i v_i = 0 \pmod N, \\ 0 & \text{otherwise}, \end{cases}$$
  with $w_i = \frac{2\pi i}{N}$.
- **Why it fails literally**: Because $b$ is added outside the factor of $u$, $e^b$ pulls out of the sum as a global prefactor (`znLiteralEq25Lhs_eq_exp_mul`) and does not shift the modulo-$N$ Kronecker delta condition on $\sum_i v_i$.
- **Formal counterexamples (`Papers.arxiv_2407_01451`)**:
  - `erratum_zn_eq25_nonzero_bias_counterexample`: for $N = 2$, $b = 2$, and $\sum_i v_i = 0$ (so $b + \sum_i v_i = 2 \equiv 0 \pmod 2$), the literal left-hand side `znLiteralEq25Lhs 2 2 0` evaluates to $2 e^2 \neq 2$.
  - `erratum_zn_eq25_odd_bias_counterexample`: for $N = 2$, $b = 1$, and $\sum_i v_i = 1$ (so $b + \sum_i v_i = 2 \equiv 0 \pmod 2$), `znLiteralEq25Lhs 2 1 1` evaluates to $0 \neq 2$.
- **Sharp mathematical repairs (`Papers.arxiv_2407_01451`)**:
  - `erratum_zn_eq25_repair` and `erratum_zn_eq25_repair_zmod`: multiplying the hidden bias $b$ by the hidden qudit variable $u \in \{0, \dots, N-1\}$ with weight $w_0 = \frac{2\pi i}{N}$ (giving $\sum_{u=0}^{N-1} \exp(u \frac{2\pi i}{N} (b + \sum_i a_i v_i))$) yields $N$ if $b + \sum_i a_i v_i \equiv 0 \pmod N$ and $0$ otherwise.

### 3. $\mathbb{Z}_N$ self-inverses and unsigned face flux in Section 8, Equation (24)

- **Compiled location (`arXiv:2407.01451v3`)**: `main.tex`, Section 8, lines 439–442, Equation (24).
- **Statement in source**: After noting that the oriented group flux around a plaquette is $p_g = \prod_i v_i^{a_i}$ with orientation signs $a_i = \pm 1$, the paper writes for $G = \mathbb{Z}_N$: *"the group product is arithmetic summation, the identity element $1_g$ is $0$, and each element is its own inverse. Then the action of $B_f$ is significantly simplified: $B_f |v_1 \; v_2 \; v_3 \; v_4\rangle = \delta_{\sum_i v_i, 0} |v_1 \; v_2 \; v_3 \; v_4\rangle$."*
- **Why it fails literally**: Elements of $\mathbb{Z}_N$ are self-inverse only when $N \le 2$; for $N \ge 3$ ($1 \neq -1$), the signs $a_i = \pm 1$ cannot be dropped. Replacing the oriented face sum by the unsigned sum `znUnsignedFluxSum` $= v_1 + v_2 + v_3 + v_4$ destroys both closed-torus flux neutrality $\sum_f \Phi_f(v) = 0$ and vertex gauge invariance under $A_v^g$ (and hence commutativity $[B_f, A_v^g] = 0$).
- **Formal counterexamples (`Papers.arxiv_2407_01451`)**:
  - `erratum_zn_self_inverse_counterexample`: $(1 : \mathrm{ZMod}\,3) \neq -(1 : \mathrm{ZMod}\,3)$, and $\forall N \ge 3,\, \neg(\forall x \in \mathbb{Z}_N,\, x = -x)$.
  - `erratum_zn_unsigned_flux_nonneutral_counterexample`: on a $2 \times 2$ $\mathbb{Z}_3$ torus, the uniform configuration $v \equiv 1$ has `znUnsignedFluxSum (0, 0) v = 1` and global sum $\sum_f \mathrm{znUnsignedFluxSum}\, f\, v = 1 \neq 0$, whereas `∑ f, znFaceFluxSum f v = 0`.
  - `erratum_zn_unsigned_flux_gauge_counterexample`: on a $3 \times 3$ $\mathbb{Z}_3$ torus, applying the vertex gauge `znVertexGauge (0, 0) 1` to the zero configuration changes `znUnsignedFluxSum (0, 0)` from $0$ to $1 \neq 0$.
- **Sharp mathematical repair (`Papers.arxiv_2407_01451`)**:
  - `erratum_zn_oriented_flux_repair`: retaining the oriented plaquette flux `znFaceFluxSum f v = v_S + v_E - v_N - v_W` restores global torus neutrality `∑ f, znFaceFluxSum f w = 0`, vertex gauge invariance `znFaceFluxSum f (znVertexGauge u g w) = znFaceFluxSum f w`, and projector commutativity $B_f A_u^g = A_u^g B_f$ for every $N \ge 1$ and $L_x, L_y \ge 1$.

### 4. $A_+$ vs. $A_-$ ambiguity in Appendix B, lines 661–665 and Equation (49)

- **Compiled location (`arXiv:2407.01451v3`)**: `main.tex`, Appendix B, lines 661–669 and Equation (49).
- **Statement in source**: To analyze $b \neq 0$ via the Extra Configuration (`Figure 16`), Appendix B instructs the reader to *"incorporate $b$ into Equation (38). By re-deriving Equations (39) through (42) and substituting them into Equation (49), one can obtain Equation (50)"*, writing a single symbol $A^{12}$ on the right-hand side of Equation (49) without distinguishing the all-$+1$ flipped central vertex phase $A_+ = \cos(b + \sum_j w_j)$ from the all-$-1$ background vertex phase $A_- = \cos(b - \sum_j w_j)$.
- **Why it fails literally**: When $b \neq 0$, $A_+$ and $A_-$ can be distinct ($A_+ = 1 \neq -1 = A_-$ on the paper's $b = \frac{\pi}{2}$ solution `(b, w) = (π/2, (0, π/2, π/2, π/2))`). In Selected Configurations 1–3, the flipped central vertex contributes $A_+$ while the unflipped background contributes $A_-^5$ (Eq. (39)) or $A_-^3$ (Eqs. (40)–(41)). Conflating $A_+$ and $A_-$ as a single $A$ breaks Selected Configuration 1's 4-factor relation ($P_4 = -1 \neq 1 = A_+^4$) and Selected Configuration 2's $A^3$ relation ($A_+ P_{21} = A_-^3 = -1 \neq 1 = A_+^3$), whereas $A_-^{12} = 1 = A_+^{12}$ in Equation (49).
- **Formal counterexample (`Papers.arxiv_2407_01451`)**:
  - `erratum_extra_config_Ap_counterexample`: proves on `halfPiBiasParams` that `IsToricGroundState 4 4 (frrbmState halfPiBiasParams 4 4)` holds with $A_+ = 1$ and $A_- = -1$, verifies $P_4 = -1 \neq A_+^4$ and $A_+ P_{21} = A_-^3 \neq A_+^3$, and shows that the 12-factor Extra Configuration product equals $A_-^{12} = 1 = A_+^{12}$.
- **Sharp mathematical repair (`Papers.arxiv_2407_01451`)**:
  - `erratum_extra_config_Ap_Am_repair` (via `vertexBiasRestriction_of_isToricGroundState`): keeping $A_+ = \cos(b + \sum_j w_j)$ distinct from $A_- = \cos(b - \sum_j w_j)$ across Selected Configurations 1–3 and the Extra Configuration yields Equation (50) $A_-^4 = A_+^4$ unconditionally whenever $A_- \neq 0$, and hence $A_-^{12} = A_+^{12}$ in Equation (49).

## Source & Attribution

- **Title**: *Representing arbitrary ground states of toric code by a restricted Boltzmann machine*
- **Author(s)**: Penghua Chen, Bowen Yan, Shawn X. Cui
- **Copyright**: Copyright © 2024 Penghua Chen, Bowen Yan, Shawn X. Cui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.01451 (`arXiv:2407.01451v3`); DOI: https://doi.org/10.1103/PhysRevB.111.045101; Phys. Rev. B 111, 045101 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_01451.lean` | Root export | Exports all 17 formalization modules |
| `Papers/arxiv_2407_01451/ToricCode.lean` | Section 2 | Periodic $L_x \times L_y$ lattice on canonical `QuantumInformation.QubitSpace`, stabilizers $A_v, B_f$, Hamiltonian $H$, logical loop operators, sector representatives $S_1 \dots S_4$ |
| `Papers/arxiv_2407_01451/LogicalOperators.lean` | Section 2, Appendix D | Commuting ground-state projector $\prod_v \frac{1+A_v}{2} \prod_f \frac{1+B_f}{2}$, spectral energy equivalence, logical Pauli algebra $(X_v, X_h, Z_v, Z_h)$, orthogonality of $|00\rangle, |01\rangle, |10\rangle, |11\rangle$ |
| `Papers/arxiv_2407_01451/GroundSpaceDecomposition.lean` | Section 2 | Vertex-flip orbit invariance, constructive $\mathbb{Z}_2$ gauge fixing, linear independence, four-fold ground-space decomposition |
| `Papers/arxiv_2407_01451/RBMAnsatz.lean` | Sections 3–5 | General two-layer RBM wave function, hidden-spin trace-out identity, translation-invariant FRRBM ansatz, Deng–Das Sarma–Li isotropic ground state |
| `Papers/arxiv_2407_01451/FaceSolutions.lean` | Section 5, Appendix A | Complete analytical classification of face weights $(b_f, w_{f,1\dots 4})$ and rescaled cosine equivalence |
| `Papers/arxiv_2407_01451/VertexCriteriaBasic.lean` | Section 5, Appendix B | Rescaled vertex weights, $A/A_+/A_-$ phase factors, `VertexCriteriaSystem`, active-region torus product identities |
| `Papers/arxiv_2407_01451/VertexSelectedConfigs.lean` | Appendix B | Direct torus derivation of Selected Configurations 1–4 equations from `IsToricGroundState` (Figures 11–14, Equations (39)–(44)) |
| `Papers/arxiv_2407_01451/VertexCriteria.lean` | Section 5, Appendix B | Selected Configuration 5, Extra Configuration, derivation of `VertexCriteriaSystem` and the $b_v$-restriction $\cos^4(b-\sum w_j) = \cos^4(b+\sum w_j)$ (Equations (49)–(50)) |
| `Papers/arxiv_2407_01451/VertexScenarioA.lean` | Section 5, Appendix B | Squared-condition branch dichotomy up to $S_4$ permutation and complete Scenario A classification |
| `Papers/arxiv_2407_01451/VertexClassification.lean` | Section 5, Appendix B | Complete Scenario B classification, unified `VertexCriteriaSystem` iff theorem, and general torus ground-state sufficiency for Scenarios A & B and $b_v \in \frac{\pi}{2}\mathbb{Z}$ |
| `Papers/arxiv_2407_01451/VertexSolutions.lean` | Sections 5–6, 8, Appendix B | Concrete parameter instantiations (`trivialFRRBMParams`, `anisotropicScenarioAParams`, `dengScenarioA_isToricGroundState`, `mixedScenarioBParams`, `halfPiBiasParams`) |
| `Papers/arxiv_2407_01451/FRRBMLimitation.lean` | Sections 6 & 8, Appendix C | Odd vs. even lattice parity signs for isotropic FRRBM, anisotropic/trivial ground-state sectors, $\pm 1$ sign-factor and modulus limitation (`frrbm_sector_sign_ratio`) |
| `Papers/arxiv_2407_01451/NonLocalRBM.lean` | Section 6 | Three non-local hidden neurons $(h_x, h_y, h_z)$ on loops $E_h, E_v$, exact ground-state invariance, closed-form sector amplitudes on $(4k+3) \times (4m+3)$ tori |
| `Papers/arxiv_2407_01451/ArbitraryGroundState.lean` | Section 6, Appendix D | Individual basis solutions $|00\rangle\dots|11\rangle$, explicit $\coth^{-1}$ weights for $1:2:3:4$, exact non-degenerate solvability, universal projective ray approximation in `QubitSpace` (including zero-amplitude targets such as Figure 23) |
| `Papers/arxiv_2407_01451/ZnGeneralization.lean` | Sections 7–8 | Stabilizer & amplitude training cost functions, $\mathbb{Z}_N$ quantum double face flux sum, global neutrality, commuting $B_f$ projectors, unbiased and biased $\mathbb{Z}_N$ RBM fluxons with $\sum_f b_f = 0$, $A_v^g$ gauge invariance, generalized Pauli $(X_e, Z_e)$ Weyl algebra, and dual/primal excitation strings |
| `Papers/arxiv_2407_01451/ZnNonLocalBasis.lean` | Section 8 | Constructive $\mathbb{Z}_N$ gauge-orbit fixing, complete $N^2$-dimensional orthogonal ground-state basis, and exact non-local $\mathbb{Z}_N$ RBM realization of all basis states $|a, b\rangle$ |
| `Papers/arxiv_2407_01451/Errata.lean` | Sections 5 & 8, Appendices A–B | Compiling genuine-carrier counterexamples and adjusted formulations for the four formalization notes in `arXiv:2407.01451v3` |

## Verification & Scope

- **Axiom footprint**: Verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only; no custom axioms or external theorem declarations are used.
- **Formalization scope**: All compiled mathematical definitions, analytical face and vertex weight classifications, torus derivations of Selected Configurations 1–5 and the Extra Configuration, sector/parity/sign-only theorems, exact and arbitrary-precision ground-state representation theorems, training cost-function properties, and $\mathbb{Z}_N$ quantum double RBM results (unbiased, fluxon-biased, visible-coupled excitation strings, and non-local basis) in `arXiv:2407.01451v3` are formalized. Empirical SGD optimization trajectories and barren-plateau loss plots in Section 7 and Appendices C–D (Figures 6–7, 17–19, 21–23) are numerical experiment plots rather than mathematical theorems and are out of scope.
- **Formalization notes**: See `## Formalization Notes` for four mathematical statements in `arXiv:2407.01451v3` that do not hold literally as written, together with formal counterexamples and verified repairs in `Papers/arxiv_2407_01451/Errata.lean`.

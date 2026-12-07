# Green's Function Estimates for Quasi-Periodic Operators on $\mathbb{Z}^d$ with Power-Law Long-Range Hopping

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yunfeng Shi and Li Wen, *Green's function estimates for quasi-periodic operators on $\mathbb{Z}^d$ with power-law long-range hopping*, *Advances in Mathematics* (2025), DOI `10.1016/j.aim.2025.110661`, `arXiv:2408.01913v2`.

## Scope & Verification

- **Verification**: Every theorem in `Papers/arxiv_2408_01913/` is proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero megatheorems.
- **Namespace**: All declarations live in `namespace Papers.arxiv_2408_01913` and are exported through `Papers/arxiv_2408_01913.lean`.
- **Carriers**: Quasi-periodic Hamiltonians, hopping operators, Green's functions, and Aubry dual operators are formalized as bounded linear operators on the canonical Hilbert spaces `lp (fun _ : Fin d → ℤ ↦ ℂ) 2` and `lp (fun _ : ℤ ↦ ℂ) 2`, using Mathlib/TauCeti spectral theory (`realSpectralPVM`, `schrodingerGroup`, `HilbertBasis`, `Matrix.IsHermitian.eigenvalues₀`), complex analysis (analyticity, Rouché's theorem, Schur complements), and measure theory (Borel–Cantelli, Lebesgue measure).
- **Joint intended-domain non-vacuity**: `amo_joint_main_theorems_witness` (`ModelInstantiation.lean`) simultaneously instantiates all six main theorems (`theorem_ind`, `theorem_ge`, `theorem_apl`, `theorem_adl`, `theorem_tids`, `theorem_aps`) on the concrete $d = 1$ cosine-potential / power-law hopping model `(amoPotential, amoOmega, amoHopping 5005)`.
- **Formalization notes**: Six minor locally repairable source discrepancies in `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`) are documented in [Formalization Notes](#formalization-notes) below together with compiling intended-domain counterexample theorems and sharp repairs; all downstream results hold in full.

## Main Theorem Map

| Paper Result (`ShiWen-manuscript.tex`) | Lean Declaration (`Papers.arxiv_2408_01913`) | Module |
|---|---|---|
| Theorem 1.1 (`\ref{ge}`, L215–252) | `theorem_ge` | `MainGreen.lean` |
| Theorem 4.2 (`\ref{ind}`, L780–782) | `theorem_ind` | `MainGreen.lean` |
| Theorem 1.2 (`\ref{apl}`, L273–280, §5) | `theorem_apl` | `PowerLawLoc.lean` |
| Theorem 1.3 (`\ref{adl}`, L286–300, §6) | `theorem_adl` | `DynamicalLoc.lean` |
| Theorem 1.4 (`\ref{tids}`, L318–324, §7) | `theorem_tids` | `IdsMain.lean` |
| Lemma 8.1 (`\ref{0e}`, L3028–3030) | `lemma_0e` | `AbsenceEigenvalues.lean` |
| Theorem 1.5 (`\ref{aps}`, L351–353, §8) | `theorem_aps` | `AbsenceEigenvalues.lean` |
| Joint $d=1$ Model Witness (Remark 1.1 / `\ref{v1}`) | `amo_joint_main_theorems_witness` | `ModelInstantiation.lean` |

## Formalization Notes

All six items below are minor, locally repairable discrepancies in the compiled source manuscript (`ShiWen-manuscript.tex`, `arXiv:2408.01913v2`); every downstream theorem of the paper is proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) once the sharp local repair is applied.

### 1. Multiplicity factor in the perturbation constant (Lemma 3.5 / `\label{pa}`)

- **Location**: `ShiWen-manuscript.tex`, lines 529, 534, and 544–545 (`arXiv:2408.01913v2`).
- **Discrepancy**: In the proof of Lemma 3.5, the tame inequality (Lemma 3.1 / `\label{tp}`, `\eqref{tame}`) is applied to the $2i$-fold product $(-\mathcal{N}\mathcal{P})^i$ without the multiplicity factor $i$ coming from the $2i$-term sum in `\eqref{tame}`. Consequently, the stated constant $B_2(\alpha) = K(2, \alpha)\left(3 + \sum_{i=1}^{\infty} \frac{K(2i, \alpha)}{2^{i-1}}\right)$ (`paperPertConst`) is strictly too small for $\alpha \ge 2$.
- **Counterexample**: `Papers.arxiv_2408_01913.perturbation_paperPertConst_counterexample` (`OperatorBridge.lean`) constructs explicit shift operators on $\ell^2(\mathbb{Z})$ violating the stated bound with `paperPertConst` at $\alpha = 2$.
- **Repair**: Including the factor $i$ in the Neumann-series constant (`pertConst` in `SobolevNorm.lean`, corresponding to $K(2, \alpha)\left(3 + \sum_{i=1}^{\infty} \frac{i\, K(2i, \alpha)}{2^{i-1}}\right)$, with `pertConst_lt_top` proving finiteness for every $\alpha \ge 0$) restores Lemma 3.5 (`\label{pa}`, `perturbation_leftInverse`) for all $\alpha \ge 0$.

### 2. Inner box radius in Case $(\mathbf{C2})_{s-1}$ (Statement 4.1 / `\mathscr{P}_s`)

- **Location**: `ShiWen-manuscript.tex`, line 691 vs. lines 1008 and 1975 (`arXiv:2408.01913v2`).
- **Discrepancy**: Statement 4.1 (`\mathscr{P}_s`, line 691) states $\Lambda_{N_s^3}(\bm k) \subset \Omega_{\bm k}^s \subset \Lambda_{N_s^3 + 50 N_{s-1}^5}(\bm k)$ in Case $(\mathbf{C2})_{s-1}$, whereas the actual block constructions on lines 1008 and 1975 use inner radius $100 N_s^3$ to absorb resonant pairs separated by distance in $(2 N_s^3, 100 N_s^3]$.
- **Counterexample**: `Papers.arxiv_2408_01913.errata_c2_inner_box_counterexample` (`ScaleBlocks.lean`) exhibits resonant points in Case $(\mathbf{C2})_0$ whose midpoint lies at distance strictly exceeding $N_1^3 + 50 N_0^5$ from the pair, so the block cannot lie inside $\Lambda_{N_1^3 + 50 N_0^5}(\bm k)$.
- **Repair**: `ScalePropA.caseC2` (`ScaleHierarchy.lean`) uses the radius $100 N_s^3$ from lines 1008 and 1975, matching the inductive enlargement and collar separation estimates throughout Sections 4–7.

### 3. Floor of $1$ in the $0$-Sobolev supremum on $s$-good sets (Theorem 1.1 / `\ref{ge}` and Statement 4.1 / `\mathscr{P}_s`)

- **Location**: `ShiWen-manuscript.tex`, lines 226, 766, 1481, and 2594 (`arXiv:2408.01913v2`).
- **Discrepancy**: The $0$-Sobolev upper bound on an $s$-good set $\Lambda$ writes $\delta_s^{-2/15} \sup_{\bm k \in P_s,\, \tilde{\Omega}_{\bm k}^s \subset \Lambda} \cdots$ without a floor of $1$ when the index set $\{\bm k \in P_s : \tilde{\Omega}_{\bm k}^s \subset \Lambda\}$ is empty (for instance, when $\Lambda = \{0\}$ is $1$-good and contains no enlarged $1$-block).
- **Counterexample**: `Papers.arxiv_2408_01913.errata_empty_sup_sGood_counterexample` (`ScaleBlocks.lean`) exhibits a $1$-good singleton $\Lambda = \{0\}$ on the concrete $d = 1$ cosine/power-law model where the empty supremum equals $0$ while $\|\mathcal{T}_{\{0\}}^{-1}\|_0 = 1 > 0$.
- **Repair**: `ScalePropE.good_set` (`ScaleHierarchy.lean`) and `theorem_ge` (`MainGreen.lean`) take `max 1 (goodResonantSup H ω θ s Λ)`, which agrees with the supremum whenever any enlarged block is contained in $\Lambda$ and remains valid when the index set is empty.

### 4. Scale $s = 0$ diameter $\zeta_0 = 0$ in Theorem 1.1 (`\ref{ge}`, `\eqref{pwdec}`)

- **Location**: `ShiWen-manuscript.tex`, lines 226 and 230 (`arXiv:2408.01913v2`).
- **Discrepancy**: At scale $s = 0$, the block template is the singleton $\{0\}$ with diameter $\zeta_0 = \mathrm{diam}(\{0\}) = 0$, so the literal expression $\zeta_0^\alpha \delta_0^{-14/3}$ equals $0$ for every $\alpha > 0$.
- **Counterexample**: `Papers.arxiv_2408_01913.errata_s0_zetaSeq_zero_counterexample` (`MainGreen.lean`) verifies on the concrete $d = 1$ cosine/power-law model that $\{0\}$ is $0$-good at $\theta = 1/4$, $E = 1$, with $\zeta_0^\alpha \delta_0^{-14/3} = 0$ while $\|\mathcal{T}_{\{0\}}^{-1}\|_\alpha = 1$.
- **Repair**: `theorem_ge` (`MainGreen.lean`) states the $\alpha$-Sobolev bound with `(max 1 (zetaSeq H s)) ^ α * (deltaSeq γ ε₀ s) ^ (-14 / 3)`, which equals `zetaSeq H s ^ α * (deltaSeq γ ε₀ s) ^ (-14 / 3)` identically for all $s \ge 1$ (`1 ≤ zetaSeq H s`).

### 5. Set-complement inversion in the statement of Theorem 1.2 (`\ref{apl}`)

- **Location**: `ShiWen-manuscript.tex`, lines 276 and 279 vs. line 2684 (`\eqref{4.1}`) and line 2818 (`arXiv:2408.01913v2`).
- **Discrepancy**: Line 276 defines $\Theta_{\tau_1} = \{\theta \in \mathbb{T} : \|2\theta + \bm n \cdot \bm\omega\|_{\mathbb{T}} \le \|\bm n\|^{-\tau_1} \text{ holds for finitely many } \bm n \in \mathbb{Z}^d\}$ (a full-measure set for $\tau_1 > d$), and line 279 states Theorem 1.2 (`\ref{apl}`) for $\theta \in \mathbb{T} \setminus \Theta_{\tau_1}$ (which is the measure-zero set of infinitely many resonances). In the proof on line 2684 (`\eqref{4.1}`), the authors use the opposite condition: $\|2\theta + \bm n \cdot \bm\omega\|_{\mathbb{T}} > \|\bm n\|^{-\tau_1}$ for all $\|\bm n\| \ge N_{\tilde s}$ (finitely many resonances, i.e., $\theta \in \Theta_{\tau_1}$ as defined on line 276).
- **Counterexample**: `Papers.arxiv_2408_01913.errata_apl_complement_counterexample` (`ScaleBlocks.lean`) and `Papers.arxiv_2408_01913.volume_infinite_doublePhase_amoOmega_eq_zero` (`ModelWitness.lean`) confirm that $\mathbb{T} \setminus \Theta_{\tau_1}$ fails `\eqref{4.1}` (and has Lebesgue measure $0$), whereas the finitely-many resonance set has full Lebesgue measure.
- **Repair**: `theorem_apl` (`PowerLawLoc.lean`) states the conclusion for all phases $\theta \in \mathbb{R}$ with `{n : Fin d → ℤ | torusRealNorm (2 * θ + dotOmega n ω) ≤ 1 / ‖n‖ ^ τ₁}.Finite`, matching `\eqref{4.1}` verbatim.

### 6. Intermediate decay exponent in proofs of Theorems 1.2 (`\ref{apl}`) and 1.5 (`\ref{aps}`) (and minor notation typos)

- **Location**: `ShiWen-manuscript.tex`, lines 2719, 2724, 3122, and 3127 (also line 1541) (`arXiv:2408.01913v2`).
- **Discrepancy**: Lines 2719 and 2724 (Theorem 1.2 / `\ref{apl}`, exponent $-\alpha_1 + 2d$) and lines 3122 and 3127 (Theorem 1.5 / `\ref{aps}`, exponent $-\alpha_1 + d$) bound the two-zone Poisson sums $(I)$ and $(II)$ by $\delta_s^{\alpha_1 / 36}$ solely to conclude convergence to $0$ as $s \to \infty$. Because $N_s \approx (\gamma / \delta_s)^{1/(900\tau)}$ carries a factor of $1 / \tau$ in the exponent, the left-hand side behaves like $\delta_s^{(24\alpha_1 - 58d)/(900\tau) - 14/3}$ (respectively $\delta_s^{(24\alpha_1 - 29d)/(900\tau) - 14/3}$ on lines 3122 and 3127). Since $24 / (900\tau) \le 24 / 900 = 2 / 75 < 1 / 36$ for every $\tau \ge 1$, the stated $\delta_s^{\alpha_1 / 36}$ inequality already fails for every $\tau \ge 1$ (and for all sufficiently small $\varepsilon_0 > 0$ and all $s \in \mathbb{N}$). Separately, line 1541 writes $\|\bm l - \bm l'\| \ge \zeta_1 / 2$ before immediately applying $\tilde{\zeta}_1^{-\alpha_1 + \alpha_0}$ on line 1543 (matching $\tilde{\zeta}_t / 2$ on line 2413).
- **Counterexample**: `Papers.arxiv_2408_01913.errata_loc_decay_bound_counterexample` (`Parameters.lean`) proves that for all $d \ge 1$, $\tau \ge 1$, $\alpha_1 > 2200\tau$, $\gamma > 0$, and $C > 0$, there exists $\varepsilon_{\mathrm{bound}} > 0$ such that for every $0 < \varepsilon_0 \le \varepsilon_{\mathrm{bound}}$ and every $s \in \mathbb{N}$, $\delta_{s+1}^{\alpha_1 / 36}$ is strictly smaller than both the $-\alpha_1 + 2d$ expression (lines 2719 and 2724) and the $-\alpha_1 + d$ expression (lines 3122 and 3127, Theorem 1.5 / `\ref{aps}`), because $24 / 900 = 2 / 75 < 1 / 36$; `Papers.arxiv_2408_01913.errata_loc_decay_bound_amo_counterexample` (`Parameters.lean`) instantiates this failure at the concrete AMO parameters $d = 1$, $\tau = 2$, $\gamma = 1 / 4$, $\alpha_1 = 5000$, and $C = 1$.
- **Repair**: Replacing $\delta_s^{\alpha_1 / 36}$ with $\delta_s^{\alpha_1 / (45\tau)}$ (`loc_decay_bound` in `Parameters.lean`) restores the strict inequality for all $0 < d < \alpha_0 < \tau$, $\alpha_1 > 2200\tau$ while preserving the vanishing limit as $s \to \infty$ in `PowerLawLoc.lean` and `AbsenceCore.lean`.

## Module Structure

- **Preliminaries & Operator Theory (§2–§3, Appendix)**:
  - `SobolevNorm.lean` — operator Sobolev norms $\|\cdot\|_\alpha$, tame property (`\ref{tp}`), smoothing (`\ref{spl}`), rows estimate (`\ref{re}`), perturbation argument (`\ref{pa}`), and Lemma `\ref{ee}`.
  - `Potential.lean` — cosine-type potentials $\mathscr{V}_R$, Diophantine frequencies $DC_{\tau,\gamma}$, torus metrics, and Remark `\ref{v1}` (`amoPotential` witness).
  - `MatrixTools.lean` — Hadamard estimate (`\ref{chi}`), Schur complement (`\ref{scl}`), even-symmetry lemma (`\ref{ef}`), and determinant perturbation (`\ref{det1}`).
  - `Parameters.lean` — multiscale sequences $\delta_s, N_s$ and quantitative threshold inequalities for Sections 4–8.
  - `OperatorBridge.lean` — quasi-periodic Hamiltonians, finite-volume restrictions, Green's functions, Poisson identity (`\ref{poi}`), initial $0$-good step (`\ref{dt}`), and `perturbation_paperPertConst_counterexample`.
  - `ShnolTheorem.lean` — generalized eigenpairs, Shnol's pure-point criterion, eigenbasis Schrödinger evolution expansion, and uniform Weyl equidistribution bounds.
- **Multiscale Green's Function Induction (§4)**:
  - `BlockEnlargement.lean`, `GluingEngine.lean`, `ConstructiveInverse.lean` — nested block enlargements, three-zone gluing, and constructive left-inverse machinery.
  - `SchurAnalytic.lean`, `SchurRouche.lean` — analytic Schur complement determinant, symmetry/Rouché zero-tracking, and Cartan-type lower bounds.
  - `ScaleHierarchy.lean`, `ScaleResonance.lean`, `ScaleBlocks.lean` — Statement `\mathscr{P}_s` (`SatisfiesPAtScale`), Case $(\mathbf{C1})/(\mathbf{C2})$ block constructions, and formalization-note counterexamples (`errata_c2_inner_box_counterexample`, `errata_empty_sup_sGood_counterexample`, `errata_apl_complement_counterexample`).
  - `Step1Helpers.lean`, `Step1Base.lean`, `Step1IndPack.lean`, `Step1IndBounds.lean`, `Step1IndC1.lean`, `Step1IndC2.lean`, `Step1Induction.lean` — base scale $s = 1$ and inductive step $s \to s + 1$ for properties `(d)_s` and `(f)_s`.
  - `Step23Patch.lean`, `Step23Assembly.lean`, `Step23Theorems.lean` — Theorems `\ref{psq1}`, `\ref{1g}`, `\ref{psqs}`, `\ref{s+1gt}` and Lemmas `\ref{mn}`, `\ref{tz}`, `\ref{t'v1}`, `\ref{mn2}`, `\ref{tz2}`, `\ref{t'v2}`.
  - `MainGreen.lean` — `theorem_ind`, `theorem_ge`, and `errata_s0_zetaSeq_zero_counterexample`.
- **Spectral & Dynamical Localization (§5–§6)**:
  - `LocCore.lean` — complex-strip energy bridge, two-zone Poisson decay, and near-origin resonance detection.
  - `PowerLawLoc.lean` — parameterized annulus decay, `theorem_apl`, and `amo_theorem_apl_witness`.
  - `DynamicalLoc.lean` — pure-point spectrum on $\Theta_{\tau_1, A}^*$, Hilbert–Schmidt cardinality bounds, and `theorem_adl`.
- **$\left(\frac{1}{2}-\right)$-Hölder Continuity of the IDS (§7)**:
  - `IdsFoundation.lean`, `IdsInterlacing.lean`, `IdsTraceAsymptotics.lean`, `IdsInfiniteVolume.lean` — finite-volume eigenvalue counting, Cauchy interlacing, trace-moment asymptotics, infinite-volume IDS limit, and global Hölder continuity.
  - `IdsCollarGluing.lean`, `IdsFiniteGluing.lean`, `IdsMain.lean` — off-strip/right-collar gluing, finite-volume $\Lambda''_N$ Green's function estimate, Weyl counting ratio, and `theorem_tids`.
- **Absence of Eigenvalues for the Aubry Dual Operator (§8) & Model Instantiation**:
  - `AubryDual.lean`, `AbsenceCore.lean`, `AbsenceEigenvalues.lean` — Fourier/Aubry duality, Borel–Cantelli resonance exclusion (`lemma_0e`), and `theorem_aps`.
  - `ModelWitness.lean`, `ModelInstantiation.lean` — explicit $d = 1$ model data and joint instantiation `amo_joint_main_theorems_witness`.

## Source & Attribution

- **Title**: *Green's function estimates for quasi-periodic operators on $\mathbb{Z}^d$ with power-law long-range hopping*
- **Author(s)**: Yunfeng Shi, Li Wen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.01913 (`arXiv:2408.01913v2`); DOI: https://doi.org/10.1016/j.aim.2025.110661; *Advances in Mathematics* (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

# Formalization of `arXiv:2407.15971v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Well-posedness of the Stokes problem under modified pressure Dirichlet boundary conditions*
- **Author(s)**: Igor Tominec, Josefin Ahlkrona, Malte Braack
- **Copyright**: Copyright © 2025 Igor Tominec, Josefin Ahlkrona, Malte Braack (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15971 (`arXiv:2407.15971v2`); DOI: https://doi.org/10.1007/s10543-025-01068-7; BIT Numerical Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, Hilbert-space and operator-theoretic lemmas, Babuška–Brezzi well-posedness framework, extended Nečas inequality, weak Stokes well-posedness and a priori estimates, divergence bounds, optimal constant analysis ($C_\Delta = \sqrt{|\Delta|/|\Omega|}$), and limiting degeneration ($C_\Delta^{-1} \to +\infty$ as $|\Delta| \to 0$) from `main.tex` (`arXiv:2407.15971v2`), all proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms and no `sorry`s.

## Scope & Verification

- **Formalized mathematical content**: All compiled mathematical definitions, lemmas, and theorems in Sections 1–3, the exact $C_\Delta$ and piecewise-constant scaling analysis in Section 4.1 (including Taylor–Hood spaces $\bm V_h, Q_h$ from Section 2.1 and example pressure functions $q_1 \equiv 10^6, q_2 \equiv 10^{-6}$ from Section 4.1), and the uniqueness breakdown / $C_\Delta^{-1} \to +\infty$ asymptotics motivating the guidelines in Section 5 of `main.tex`.
- **Numerical simulation plots**: Empirical FEniCS finite-element experiments and condition-number/convergence figures in Sections 4.1–4.4 (`6.pdf`–`47.pdf`) are computational plots outside the scope of mathematical theorem formalization.
- **Root module**: [`Papers/arxiv-2407.15971.lean`](Papers/arxiv_2407_15971/) exports all nine submodules below.

## Module Map

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`PressureSpaces.lean`](Papers/arxiv_2407_15971/PressureSpaces.lean) | §2.1, §2.3, §3.1 | Closed Hilbert space `l2VanishingOnSubmodule` ($L^2_\Delta(\Omega)$), `essSupp`, isometric equivalence `l2VanishingOnEquivL2Diff` ($L^2_\Delta(\Omega) \simeq L^2(\Omega \setminus \Delta)$), constants vs $\partial\Omega$, and equality-support counterexample `not_l2VanishingOn_eq_exactEssSupp_disk`. |
| [`TaylorHoodSpaces.lean`](Papers/arxiv_2407_15971/TaylorHoodSpaces.lean) | §2.1 | $P_2/P_1$ Taylor–Hood finite element subspaces `taylorHoodVelocitySpace`, `taylorHoodPressureSpace`, `taylorHoodPressureVanishingOn`, `taylorHoodPressureZeroMean`, and nontrivial unit-disk witnesses. |
| [`MixedSaddlePoint.lean`](Papers/arxiv_2407_15971/MixedSaddlePoint.lean) | §2.1, §2.2 | Dual-norm supremum identities (`strongDual_norm_eq_iSup_div`), abstract mixed problem `IsMixedSolution`, repaired Babuška–Brezzi well-posedness (`babuska_brezzi`, `babuska_brezzi_clm`), continuous Stokes forms `stokesFormA`, `stokesFormB`, `IsStokesSolution`, and coercivity/inf–sup discrepancy counterexamples. |
| [`AverageOperators.lean`](Papers/arxiv_2407_15971/AverageOperators.lean) | §3.2 (Def. 1, Lemma 1) | Projection `projVanishingOnL` ($P$), average map `avgMapL` ($M$), average-subtracting map `subAvgOpL` ($T$), continuity, injectivity for $|\Delta| > 0$, failure when $|\Omega \cap \Delta| = 0$, and Hilbert adjoint `adjoint_subAvgOpL_eq` ($T^* = P$). |
| [`OperatorRange.lean`](Papers/arxiv_2407_15971/OperatorRange.lean) | §3.2 (Lemmas 2–3) | Kernel $N(P)$ and orthogonal complement $N(P)^\perp$, range characterization `range_subAvgOpL_eq_orthogonal_ker`, closedness `isClosed_range_subAvgOpL`, lower bound `sqrt_div_mul_norm_le_subAvgOpL`, and omitted-$|\Omega|^{1/2}$ counterexample `not_mean_bound_without_omega_sqrt`. |
| [`BandConstant.lean`](Papers/arxiv_2407_15971/BandConstant.lean) | §4.1 | Optimal constant `cDeltaInf`, totalized `sInf ∅ = 0` guard when $|\Omega \setminus \Delta| = 0$, exact formula `cDeltaInf_eq_sqrt_div`, piecewise-constant attainment `subAvgOpL_const_attains_cDeltaInf`, and unit-disk annulus scaling `cDeltaInf_unitDisk_annulus` ($\sqrt{1 - r^2}$). |
| [`ExtendedNecas.lean`](Papers/arxiv_2407_15971/ExtendedNecas.lean) | §3.3 (Theorem 3.1) | Distributional gradient `distributionalGradL`, zero-mean Nečas inequality `necas_zeroMean`, extended Nečas inequality `extended_necas` and `extended_necas_cDeltaInf`, inf–sup stability `exists_stokesFormB_infsup`, and counterexamples for null $\Delta$ and disconnected $\Omega$ (`not_extended_necas_disconnected`). |
| [`StokesDivergence.lean`](Papers/arxiv_2407_15971/StokesDivergence.lean) | §3.3 (Lemma 4) | Sharp bound `norm_sobolevDivH10L_le_grad` ($\|\nabla \cdot \bm u\|_2 \le \|\nabla \bm u\|_2$), `stokesFormB_norm_le_one`, vanishing mean divergence `abs_integral_sobolevDivH10L_eq_zero`, divergence localization to $\Delta$, Lipschitz annulus witness `isBoundedLipschitzDomain_annulus`, repaired $L^1$ estimates `div_l1_le_sqrt_cp_inv_of_isStokesSolution` and `div_l1_le_cp_inv_of_isStokesSolution`, and counterexample `not_div_l1_le_cp_mul_sqrt_volume_mul_dual`. |
| [`StokesWellPosedness.lean`](Papers/arxiv_2407_15971/StokesWellPosedness.lean) | §3.3 (Theorem 3.2), §4.1, §5 | Main Stokes well-posedness and stability estimates (`stokes_well_posedness`, `stokes_well_posedness_band`, `stokes_well_posedness_cDeltaInf`), joint unit-disk annulus witness `stokes_well_posedness_nonvacuous_unitDisk`, uniqueness breakdown at $\Delta = \emptyset$, and blowup limits `cDeltaInf_inv_unitDisk_annulus_tendsto` and `cDeltaInf_inv_unitDisk_interiorBall_tendsto`. |

## Formalization Notes

All line and label references below refer to the compiled LaTeX source `main.tex` (`arXiv:2407.15971v2`, DOI `10.1007/s10543-025-01068-7`). For each minor statement or proof discrepancy below, a compiling counterexample on genuine mathematical carriers satisfying all stated assumptions is formalized under standard Lean axioms alongside the sharp repaired statement and all downstream consequences.

### 1. Essential-Support Equality in the Definition of $L^2_\Delta(\Omega)$ (`main.tex:220-223`)

- **Compiled source**: Section 2.1 (definition of $L^2_\Delta(\Omega)$) writes
  $$L^2_\Delta(\Omega) = \{ q \in L^2(\Omega) \mid \mathrm{ess\,supp}(q) = \overline{\Omega \setminus \Delta} \}.$$
- **Note**: Requiring equality rather than inclusion $\mathrm{ess\,supp}(q) \subseteq \overline{\Omega \setminus \Delta}$ prevents $L^2_\Delta(\Omega)$ from being a vector space: $q = 0$ has $\mathrm{ess\,supp}(0) = \emptyset$, and any nonzero $q \in L^2(\Omega)$ supported strictly inside $\Omega \setminus \Delta$ has $\mathrm{ess\,supp}(q) \subsetneq \overline{\Omega \setminus \Delta}$.
- **Counterexample (`PressureSpaces.lean`)**: `Papers.arxiv_2407_15971.not_l2VanishingOn_eq_exactEssSupp_disk` exhibits on the unit disk $\Omega = B(0, 1) \subseteq \mathbb{R}^2$ with $\Delta = B(0, 1) \setminus \overline{B}(0, 1/2)$ both $q = 0$ and $q_0 = \mathbf{1}_{B(0, 1/4)}$ as functions vanishing a.e. on $\Delta$ whose essential support differs strictly from $\overline{\Omega \setminus \Delta}$.
- **Repair**: Replacing `=` by `⊆` restores equivalence with vanishing Lebesgue-a.e. on open $\Delta \subseteq \Omega$ (`Papers.arxiv_2407_15971.mem_l2VanishingOnSubmodule_iff_essSupp_subset`).

### 2. Babuška–Brezzi Coercivity and Inf–Sup Notation (`main.tex:282-293`)

- **Compiled source**: Section 2.2 (Theorem 2.1, coercivity and inf–sup conditions) writes
  $$a(\bm u, \bm u) \ge C_A \|\bm u\|_{\bm V}, \qquad \sup_{\bm v \in \bm V} \frac{b(\bm u, q)}{\|\bm u\|_{\bm V}} \ge C_D \|q\|_Q,$$
  without explicitly stating $C_A > 0$ and $C_D > 0$, omitting the exponent $2$ on $\|\bm u\|_{\bm V}$, and writing $\bm u$ instead of the supremum variable $\bm v$ in the inf–sup quotient.
- **Note**:
  1. For any continuous bilinear form $a$ on a nontrivial real normed space $\bm V$, scaling $\bm u \mapsto t \bm u$ ($t \to 0^+$) shows $C_A \|\bm u\| \le a(\bm u, \bm u)$ cannot hold for any $C_A > 0$.
  2. Allowing $C_A = 0$ satisfies all four literal inequalities with $a = 0$ while breaking both uniqueness and existence.
  3. Fixing a primal vector $\bm u$ instead of taking $\sup_{\bm v \in \bm V} b(\bm v, q) / \|\bm v\|_{\bm V}$ makes $C_D \|q\| \le b(\bm u, q) / \|\bm u\|$ impossible for all $q$ whenever $Q$ is nontrivial and $C_D > 0$ (since $q \mapsto -q$ negates the right-hand side).
- **Counterexamples (`MixedSaddlePoint.lean`)**: `Papers.arxiv_2407_15971.not_linear_coercive_of_continuousBilin`, `Papers.arxiv_2407_15971.stokesFormA_not_linear_coercive`, `Papers.arxiv_2407_15971.exists_zero_coercive_saddlePoint_not_wellPosed`, and `Papers.arxiv_2407_15971.not_exists_fixed_primal_infsup`.
- **Repair**: Explicit positivity $C_A > 0, C_D > 0$, quadratic coercivity $C_A \|\bm u\|^2 \le a(\bm u, \bm u)$, and supremum over $\bm v \in \bm V$ yield existence, uniqueness, and sharp stability (`Papers.arxiv_2407_15971.babuska_brezzi`, `Papers.arxiv_2407_15971.babuska_brezzi_clm`).

### 3. Missing $|\Omega|^{1/2}$ Factor in the Intermediate Mean Bound of Lemma 3 (`main.tex:496-498`) and Positive-Measure Side Conditions (`main.tex:416-420`, `466-475`)

- **Compiled source**: In the proof of Lemma 3 (`main.tex:496-498`), the intermediate chain writes
  $$|\Omega| |Mf| \le \|f\|_{L^1(\Omega \setminus \Delta)} \le (|\Omega| - |\Delta|)^{1/2} \|f\|_{L^2(\Omega \setminus \Delta)} \le (1 - |\Delta|/|\Omega|)^{1/2} \|f\|_{L^2(\Omega)},$$
  dropping a factor of $|\Omega|^{1/2}$ on the right-hand side. In addition, Lemma 1 (`main.tex:416-420`) states injectivity of $T : L^2_\Delta(\Omega) \to L^2_0(\Omega)$ under the standing condition $|\Delta| > 0$, which fails when $|\Omega \cap \Delta| = 0$.
- **Note**: When $|\Omega| > 1$ (e.g. $\Omega = B(0, 2) \subseteq \mathbb{R}^2$ and $\Delta = B(0, 2) \setminus \overline{B}(0, 1)$), taking $f = \mathbf{1}_{\overline{B}(0, 1)} \in L^2_\Delta(\Omega)$ yields $|\Omega| |Mf| = |\Omega \setminus \Delta| > (1 - |\Delta|/|\Omega|)^{1/2} \|f\|_{L^2(\Omega)} = |\Omega \setminus \Delta| / |\Omega|^{1/2}$. When $|\Omega \cap \Delta| = 0$ and $|\Omega| > 0$, nonzero constants lie in $L^2_\Delta(\Omega) \cap \ker T$.
- **Counterexamples**: `Papers.arxiv_2407_15971.not_mean_bound_without_omega_sqrt` (`OperatorRange.lean`) and `Papers.arxiv_2407_15971.not_subAvgOpL_injective_of_measure_zero` (`AverageOperators.lean`), plus the totalized empty-infimum boundary lemma `Papers.arxiv_2407_15971.cDeltaInf_eq_zero_of_measure_diff_zero` (`BandConstant.lean`).
- **Repair**: Retaining $|\Omega|^{1/2}$ yields $|\Omega|^{1/2} |Mf| \le \|f\|_{L^2(\Omega \setminus \Delta)} \le \|f\|_{L^2(\Omega)}$ (`Papers.arxiv_2407_15971.abs_avgRealL_mul_sqrt_le`) and $(|\Delta|/|\Omega|)^{1/2} \|f\|_{L^2(\Omega)} \le \|Tf\|_{L^2(\Omega)}$ unconditionally for measurable $\Delta \subseteq \Omega$ (`Papers.arxiv_2407_15971.sqrt_div_mul_norm_le_subAvgOpL`), with $T$ injective under $0 < |\Omega \cap \Delta|$ (`Papers.arxiv_2407_15971.subAvgOpL_injective`) and $C_\Delta = (|\Delta|/|\Omega|)^{1/2}$ for $0 < |\Omega \setminus \Delta|$ (`Papers.arxiv_2407_15971.cDeltaInf_eq_sqrt_div`).

### 4. Connectedness Hypothesis in Extended Nečas (`main.tex:517-532`) and Proof Notation Slips (`main.tex:566-581`)

- **Compiled source**: Section 3.3 (Theorem 3.1, `main.tex:517-532`) states the extended Nečas inequality assuming only that $\Omega$ is a bounded Lipschitz domain (omitting connectedness of $\Omega$ and measurability / $\Delta \subseteq \Omega$ / $|\Delta| > 0$). In the proof of Theorem 3.2 (`main.tex:566`, `570`, `576`, `580`), the intermediate steps print $\gamma$ in place of $\gamma^{-1}$, $\|\bm f\|_{L^2(\Omega)}$ in place of $\|\bm f\|_{H^{-1}(\Omega)}$, and $C_p$ in place of $C_p^{-1}$ (`main.tex:580`).
- **Note**: On a disconnected bounded Lipschitz domain $\Omega = B_1 \cup B_2$ (two disjoint unit balls) with bounded Lipschitz subdomain $\Delta = B_1$ ($|\Delta| > 0$ and $|\Omega \setminus \Delta| > 0$), the indicator function $\mathbf{1}_{B_2} \in L^2_\Delta(\Omega)$ is nonzero yet satisfies $\nabla \mathbf{1}_{B_2} = 0$ in $H^{-1}(\Omega)^d$, refuting the extended Nečas inequality without connectedness. Theorem 3.2 itself imposes $\partial\Omega \subset \overline{\Delta}$ with $\Delta$ a bounded Lipschitz domain, which rules out $\Delta = B_1$ on $B_1 \cup B_2$, though its proof invokes Theorem 3.1 directly. When $|\Omega \cap \Delta| = 0$ (e.g. $\Delta = \emptyset$), constants violate uniqueness as well.
- **Counterexamples**: `Papers.arxiv_2407_15971.not_extended_necas_disconnected`, `Papers.arxiv_2407_15971.not_extended_necas_measure_zero`, and `Papers.arxiv_2407_15971.not_extended_necas_empty_band` (`ExtendedNecas.lean`), plus `Papers.arxiv_2407_15971.not_stokes_well_posedness_empty_band` (`StokesWellPosedness.lean`).
- **Repair**: Adding `IsConnected Ω` alongside `MeasurableSet Δ`, `Δ ⊆ Ω`, and `0 < volume Δ` yields the sharp extended Nečas inequality (`Papers.arxiv_2407_15971.extended_necas`) and full Stokes well-posedness and stability bounds (`Papers.arxiv_2407_15971.stokes_well_posedness`, `Papers.arxiv_2407_15971.stokes_well_posedness_band`, `Papers.arxiv_2407_15971.stokes_well_posedness_cDeltaInf`), restoring the factors $\gamma^{-1}$, $\|\bm f\|_{H^{-1}(\Omega)}$, and $C_p^{-1}$ in the proof.

### 5. Coercivity Factor $C_p$ vs $C_p^{-1/2}$ / $C_p^{-1}$ in the $L^1$ Divergence Estimate (`main.tex:605-609`, `632`)

- **Compiled source**: Section 3.3 (Lemma 4, `main.tex:605-609`, `632`) states
  $$\|\nabla \cdot \bm u\|_{L^1(\Omega)} \le C_p |\Delta|^{1/2} \|\bm f\|_{H^{-1}(\Omega)},$$
  where $C_p > 0$ is the Poincaré/coercivity constant from Theorem 3.2 (where $\|\bm u\|_{H^1_0} \le C_p^{-1} \|\bm f\|_{H^{-1}}$).
- **Note**: For the Stokes coercivity inequality $C_p \|\bm v\|_{H^1_0}^2 \le \|\nabla \bm v\|_{L^2}^2$, scaling $\Omega_R = B(0, R) \subseteq \mathbb{R}^2$ and $\Delta_R = B(0, R) \setminus \overline{B}(0, R/2)$ with a smooth rescaled bump $\bm u_R(x) = (\beta(R^{-1} x), 0)$ and pressure $p_R = 0$ gives $\|\bm u_R\|_{H^1_0} \ge c_0 R$, $\|\bm f_R\|_{H^{-1}} \le c_1$ (independent of $R$), $|\Delta_R|^{1/2} = c_\Delta R$, and $\|\nabla \cdot \bm u_R\|_{L^1(\Omega_R)} = c_2 R$. Any $C_p > 0$ satisfying $\|\bm u\|_{H^1_0} \le C_p^{-1} \|\bm f\|_{H^{-1}}$ (or coercivity) satisfies $C_p \le c_1 / (c_0 R)$, forcing $C_p |\Delta_R|^{1/2} \|\bm f_R\|_{H^{-1}} \le c_1^2 c_\Delta / c_0$ bounded independently of $R$ while $\|\nabla \cdot \bm u_R\|_{L^1(\Omega_R)} = c_2 R \to \infty$. Since $\|\nabla \bm v\|_{L^2} \le \|\bm v\|_{H^1_0}$, coercivity forces $C_p \le 1$, whereas Cauchy–Schwarz on $(\nabla \bm u, \nabla \bm u) = (\bm f, \bm u) \le \|\bm f\|_{H^{-1}} \|\bm u\|_{H^1_0}$ gives $\|\nabla \bm u\|_{L^2} \le C_p^{-1/2} \|\bm f\|_{H^{-1}} \le C_p^{-1} \|\bm f\|_{H^{-1}}$.
- **Counterexamples (`StokesDivergence.lean`)**: `Papers.arxiv_2407_15971.not_div_l1_le_cp_mul_sqrt_volume_mul_dual` (for every $C_p > 0$ satisfying the velocity stability bound) and `Papers.arxiv_2407_15971.not_div_l1_le_cp_mul_sqrt_volume_mul_dual_of_coercive` (for every coercivity constant $C_p > 0$).
- **Repair**: Combining the sharp bound $\|\nabla \cdot \bm u\|_{L^2(\Omega)} \le \|\nabla \bm u\|_{L^2(\Omega)}$ (`Papers.arxiv_2407_15971.norm_sobolevDivH10L_le_grad`) with the energy bound yields both `Papers.arxiv_2407_15971.div_l1_le_sqrt_cp_inv_of_isStokesSolution` (factor $C_p^{-1/2}$) and `Papers.arxiv_2407_15971.div_l1_le_cp_inv_of_isStokesSolution` (factor $C_p^{-1}$).

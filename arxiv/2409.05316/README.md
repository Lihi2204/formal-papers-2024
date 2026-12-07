# Continuous Relaxation of Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of `arXiv:2409.05316v4` (published in *IEEE Open
Journal of Signal Processing*, 2025) inside `namespace Papers.arxiv_2409_05316`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two constant-shift and threshold refinements encountered while formalizing
Masahiro Yukawa, *"Continuous Relaxation of Discontinuous Shrinkage Operator: Proximal Inclusion
and Conversion"*, `arXiv:2409.05316v4` (`paper_ojsp_accept.tex`, *IEEE Open Journal of Signal
Processing*, 2025), followed by three historical remarks from the earlier preprint revision
that are already resolved in the pinned v4/OJSP manuscript. In each case, the core
mathematical mechanism of the paper holds and is formalized together with both a compiling witness
on genuine carriers satisfying the paper's standing assumptions and the sharp amended theorem under
standard Lean axioms.

---

### 1. Additive-Constant Freedom for Simultaneous Primal-Dual Potentials (Fact 5 & Proposition 1)

- **Source location**: `paper_ojsp_accept.tex`, Section II-C (Fact 5, *MoL-Grad Denoiser*) and
  Section III-A (Proposition 1), `arXiv:2409.05316v4`.
- **Statement in source**: Fact 5 states that for $\eta \in [0, 1)$, $T = \mathrm{s\text{-}Prox}_\varphi$
  with $\varphi + \frac{\eta}{2}\|\cdot\|^2 \in \Gamma_0(\mathcal{H})$ is equivalent to $T =
  \nabla\psi$ for a Fréchet-differentiable convex $\psi \in \Gamma_0(\mathcal{H})$ with
  $(1 - \eta)^{-1}$-Lipschitz gradient, and adds: *"If (C1), or equivalently (C2), is satisfied,
  then it holds that $\varphi = \psi^* - (1/2)\|\cdot\|^2$ ($\Leftrightarrow \psi = (\varphi +
  (1/2)\|\cdot\|^2)^*$)."* Proposition 1 makes the analogous assertion for set-valued operators
  $\mathsf{T} = \partial\psi = \mathbf{Prox}_\phi$ with $\psi \in \Gamma_0(\mathcal{H})$ and
  $\phi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(\mathcal{H})$.
- **Note**: Adding any real constant $c \in \mathbb{R}$ to $\varphi$ (or $\phi$) leaves
  $\mathbf{Prox}_\varphi$ and $\mathrm{s\text{-}Prox}_\varphi$ unchanged, and adding $c \in
  \mathbb{R}$ to $\psi$ leaves $\nabla\psi$ and $\partial\psi$ unchanged while shifting $\psi^*$ by
  $-c$. Given $\varphi$, defining $\psi := (\varphi + \frac{1}{2}\|\cdot\|^2)^*$ (or conversely
  defining $\varphi := \psi^* - \frac{1}{2}\|\cdot\|^2$ from $\psi$) satisfies the zero-constant
  identity; however, arbitrary *simultaneous* witnesses $(\varphi, \psi)$ for the same operator only
  satisfy $\varphi = \psi^* - \frac{1}{2}\|\cdot\|^2 + c$ and $\psi = (\varphi +
  \frac{1}{2}\|\cdot\|^2)^* + c$ for some $c \in \mathbb{R}$ (for instance, $\mathcal{H} =
  \mathbb{R}$, $\varphi = 0$, and $\psi(x) = \frac{1}{2}x^2 + 1$ represent $T = \mathrm{id}$, while
  $\psi^*(0) - 0 = -1 \ne 0 = \varphi(0)$).
- **Lean witnesses**:
  - `Papers.arxiv_2409_05316.exists_sProx_hasLipschitzGrad_ne_fenchelConjugate_sub_halfNormSq`
    (`Papers/arxiv_2409_05316/Defs.lean`)
  - `Papers.arxiv_2409_05316.exists_subdifferential_eq_proxSet_ne_fenchelConjugate_sub`
    (`Papers/arxiv_2409_05316/ProximalInclusion.lean`)
- **Sharp amended statements**:
  - Canonical zero-constant witness constructions and mutual conjugate inversion:
    `Papers.arxiv_2409_05316.exists_sProx_iff_exists_hasLipschitzGrad`,
    `Papers.arxiv_2409_05316.exists_sProx_iff_exists_inGamma0_hasGradientAt`,
    `Papers.arxiv_2409_05316.subdifferential_eq_proxSet_fenchelConjugate_sub`,
    `Papers.arxiv_2409_05316.proxSet_eq_subdifferential_fenchelConjugate_add`,
    `Papers.arxiv_2409_05316.eq_fenchelConjugate_sub_halfNormSq_iff`.
  - Uniqueness up to an additive constant for arbitrary simultaneous witnesses:
    `Papers.arxiv_2409_05316.exists_const_eq_fenchelConjugate_sub_halfNormSq_of_sProx_of_hasLipschitzGrad`
    (`Papers/arxiv_2409_05316/Defs.lean`) and
    `Papers.arxiv_2409_05316.exists_add_const_of_subdifferential_eq_proxSet`
    (`Papers/arxiv_2409_05316/ProximalInclusion.lean`).

---

### 2. Threshold $x_1 = x_2 \ge w_2$ in the Diagonal $\delta \downarrow 0$ Limit of eROWL Shrinkage

- **Source location**: `paper_ojsp_accept.tex`, Section IV-B (*eROWL Shrinkage: Continuous Relaxation
  of ROWL Shrinkage Operator*), `arXiv:2409.05316v4`.
- **Statement in source**: Section IV-B states: *"For every $\mathbf{x} \in \mathbb{R}^2$, it
  holds that $\lim_{\delta \downarrow 0} R_\delta(\mathbf{x}) \in \mathsf{R}(\mathbf{x})$, where
  $\lim_{\delta \downarrow 0} R_\delta(\mathbf{x}) = \mathbf{x} - \mathbf{w}_{1/2}$ over
  $\{\mathbf{x} \in \mathbb{R}_+^2 \mid x_1 = x_2\}$."*
- **Note**: For $0 \le w_1 < w_2$ and $\mathbf{x} = [t, t]^\top \in \mathbb{R}_+^2$ ($t \ge 0$),
  $\lim_{\delta \downarrow 0} R_\delta([t, t]^\top)$ is always the midpoint
  $\frac{1}{2}(([t, t]^\top - \mathbf{w})_+ + ([t, t]^\top - \mathbf{w}_\downarrow)_+) \in
  \mathsf{R}([t, t]^\top)$. Because of the positive-part operator $(\cdot)_+$, this midpoint equals
  $\mathbf{0}$ for $0 \le t \le w_1$ (where $[t, t]^\top$ lies in the zero region as $\delta
  \downarrow 0$), $[\frac{t - w_1}{2}, \frac{t - w_1}{2}]^\top$ for $w_1 < t < w_2$ (where
  $[t, t]^\top$ lies in $\mathcal{C}_1$ for small $\delta > 0$), and $[t, t]^\top -
  \mathbf{w}_{1/2}$ if and only if $t \ge w_2$.
- **Lean witnesses**:
  - `Papers.arxiv_2409_05316.not_tendsto_erowlShrinkage_zero_sub_weightHalf` ($\mathbf{x} =
    \mathbf{0}$)
  - `Papers.arxiv_2409_05316.not_tendsto_erowlShrinkage_mid_diag_sub_weightHalf`
    ($\mathbf{x} = [\frac{w_1 + w_2}{2}, \frac{w_1 + w_2}{2}]^\top$ with $x_1 = x_2 > 0$)
    (`Papers/arxiv_2409_05316/RowlRelaxation.lean`)
- **Sharp amended statements**:
  - `Papers.arxiv_2409_05316.tendsto_erowlShrinkage` (global pointwise convergence on
    $\mathbb{R}^2$ to `erowlZeroLimit w x ∈ rowlRelaxedOp w x`),
  - `Papers.arxiv_2409_05316.erowlZeroLimit_diag_eq`,
  - `Papers.arxiv_2409_05316.erowlZeroLimit_diag_eq_sub_weightHalf_iff` (equality with
    $[t, t]^\top - \mathbf{w}_{1/2}$ holds iff $t \ge w_2$), and
  - `Papers.arxiv_2409_05316.tendsto_erowlShrinkage_diag_of_ge`
    (`Papers/arxiv_2409_05316/RowlRelaxation.lean`).

---

#### Historical Notes on the Earlier Preprint Revision (Already Resolved in v4 / OJSP)

The following three boundary remarks arose in the initial preprint revision and are
**already resolved** in the pinned `arXiv:2409.05316v4` / OJSP manuscript (`paper_ojsp_accept.tex`).
The formalization proves the exact v4 statements (and, in Corollary 1(2), also removes assumption
(ii) via Brøndsted–Rockafellar, confirming the footnote in Corollary 1(2)), while retaining the
earlier boundary witnesses as companion lemmas:

1. **Corollary 1(2) weak-convexity threshold and existential strict inclusion (Section III-B)**:
   In `arXiv:2409.05316v4`, Corollary 1(2) already restricts to $f + \frac{1}{2}\|\cdot\|^2 \notin
   \Gamma_0(\mathcal{H})$ and states existential strict inclusion
   $\mathbf{Prox}_f(\hat{x}) \subsetneq \mathbf{Prox}_{\widetilde{f}}(\hat{x})$ at $\hat{x}$,
   implying that $\mathbf{Prox}_f$ is not maximally monotone (with a footnote noting that
   assumption (ii) might be removable). Our Lean theorems
   `Papers.arxiv_2409_05316.not_isMaximalMonotone_proxSet`,
   `Papers.arxiv_2409_05316.not_isMaximalCyclicallyMonotone_proxSet`,
   `Papers.arxiv_2409_05316.exists_ssubset_proxSet_weaklyConvexEnv`,
   `Papers.arxiv_2409_05316.not_isMaximalMonotone_and_exists_ssubset_of_gt_one`, and
   `Papers.arxiv_2409_05316.exists_ssubset_and_not_isMaximalMonotone_of_gt_one`
   (`Papers/arxiv_2409_05316/ProximalInclusion.lean`) establish this without assumption (ii).
   Companion witnesses illustrating why the earlier phrasing (requiring only $f +
   (\varrho/2)\|\cdot\|^2 \in \Gamma_0(\mathcal{H})$ with $\varrho > 1$ and asserting strict
   inclusion at every $x \in \mathcal{H}$) was tightened in v4 are recorded in
   `Papers.arxiv_2409_05316.corollary_1b_nonminimal_modulus_counterexample`,
   `Papers.arxiv_2409_05316.corollary_1b_pointwise_strict_counterexample`
   (`Papers/arxiv_2409_05316/ProximalInclusion.lean`), and
   `Papers.arxiv_2409_05316.proxSet_l0Penalty_zero_eq_proxSet_weaklyConvexEnv`
   (`Papers/arxiv_2409_05316/HardFirmShrinkage.lean`).
2. **Breakpoint behavior at $\pm\tau$ in the pointwise $\delta \downarrow 0$ limit of firm
   shrinkage (Section IV-A)**:
   In `arXiv:2409.05316v4`, Section IV-A develops the general threshold $\tau > 0$ with
   $g_\tau(x) = \frac{\tau^2}{2}\|x\|_0$ (`scaledL0Penalty`) and identifies the pointwise limit as
   $\lim_{\delta \downarrow 0} \mathrm{firm}_{\tau/(\delta+1),\tau}(x) =
   \widehat{\mathrm{hard}}_\tau(x) = x\mathbf{1}(|x| \ge \tau) \in \mathbf{Prox}_{g_\tau}(x)$
   for every $x \in \mathbb{R}$, resolving the earlier preprint statement that used the
   lower-threshold selection $\mathrm{hard}_{\sqrt{2}}(\pm\sqrt{2}) = 0$. The general $\tau > 0$
   limit and off-breakpoint convergence are formalized in
   `Papers.arxiv_2409_05316.tendsto_firmShrinkage_ite_lt` and
   `Papers.arxiv_2409_05316.tendsto_firmShrinkage_hardShrinkage_of_abs_ne'`, with threshold
   discontinuity lemmas `Papers.arxiv_2409_05316.not_tendsto_firmShrinkage_hardShrinkage_at_threshold`
   and `Papers.arxiv_2409_05316.not_tendsto_firmShrinkage_hardShrinkage_at_neg_threshold`
   (together with their $\tau = \sqrt{2}$ specializations for `l0Penalty`,
   `tendsto_firmShrinkage_ite_lt_sqrt_two`, `tendsto_firmShrinkage_hardShrinkage_of_abs_ne`,
   `not_tendsto_firmShrinkage_hardShrinkage_sqrt_two`, and
   `not_tendsto_firmShrinkage_hardShrinkage_neg_sqrt_two` in
   `Papers/arxiv_2409_05316/HardFirmShrinkage.lean`).
3. **Inner $\ell_1$-diamond regime $|x_1| + |x_2| < w_2 - w_1$ of the envelope
   $\widetilde{\Omega}_{\mathbf{w}}$ (Section IV-B)**:
   In `arXiv:2409.05316v4`, the display for $\widetilde{\Omega}_{\mathbf{w}}$ in Section IV-B
   already includes the third branch $\mathcal{K}_3$ ($|x_1| + |x_2| < w_2 - w_1$), where
   $\widetilde{\Omega}_{\mathbf{w}}(\mathbf{x}) = w_1(|x_1| + |x_2|) + |x_1||x_2|$, matching our
   three-piece closed form `rowlEnvExact`
   (`Papers.arxiv_2409_05316.weaklyConvexEnv_rowlPenalty_eq_exact`). This resolves the earlier
   two-piece display (for $\mathbf{w} = [1, 5]^\top$, plotted in Figure 4 of
   `paper_ojsp_accept.tex`, $\widetilde{\Omega}_{[1,5]}(\mathbf{0}) = 0$, whereas the two-piece
   display gave $-4$). Companion lemmas comparing the exact formula against the two-piece display
   are retained in `Papers.arxiv_2409_05316.weaklyConvexEnv_rowlPenalty_eq_paperDisplay_of_sum_ge`,
   `Papers.arxiv_2409_05316.rowlEnvExact_eq_paperDisplay_iff`,
   `Papers.arxiv_2409_05316.weaklyConvexEnv_rowlPenalty_zero_ne_paperDisplay`, and
   `Papers.arxiv_2409_05316.weaklyConvexEnv_rowlPenalty_fig3_zero`
   (`Papers/arxiv_2409_05316/RowlEnvelope.lean`).

## Source & Attribution

- **Title**: *Continuous Relaxation of Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion*
- **Author(s)**: Masahiro Yukawa
- **Copyright**: Copyright © 2025 Masahiro Yukawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05316 (`arXiv:2409.05316v4`); DOI: https://doi.org/10.1109/OJSP.2025.3579646; IEEE Open Journal of Signal Processing, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized sections**: Sections II, III (Subsections III-A through III-D), IV (Subsections IV-A
  and IV-B), and the planar polyhedral derivation of the extended ROWL shrinkage operator $R_\delta$
  of `arXiv:2409.05316v4`.
- **Omitted empirical section**: Section V (*Numerical Examples*) consists exclusively of empirical
  Monte Carlo sparse-regression simulation plots and contains no mathematical definitions, lemmas,
  propositions, or theorems.
- **General shared library addition**: Rockafellar's maximal cyclic monotonicity theorem and
  subdifferential potential uniqueness up to an additive constant on real Hilbert spaces
  (`MonotoneOperator.IsMaximalCyclicallyMonotone`,
  `MonotoneOperator.isMaximalCyclicallyMonotone_iff_exists_inGamma0_subdifferential_eq`,
  `MonotoneOperator.subdifferential_eq_iff_exists_add_const`) are provided in
  `PaperLib/Optimization/MonotoneOperator/MaximalCyclicMonotone.lean` (building on
  `MonotoneOperator.IsCyclicallyMonotone` from `Fitzpatrick.lean`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2409.05316v4`) | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section II (Preliminaries, Facts 1–5, Lemma 1) | `Papers/arxiv_2409_05316/Defs.lean` | Operator selections (`IsSelection`), $\rho$-weak convexity (`IsWeaklyConvexExt`), set-valued and single-valued proximity operators (`proxSet`, `sProx`), $1$-weakly-convex envelope (`weaklyConvexEnv`), Fenchel–Moreau biconjugation, resolvent decomposition $\mathbf{Prox}_{\gamma f} = [\partial(f + \frac{\gamma^{-1}}{2}\|\cdot\|^2)]^{-1} \circ (\gamma^{-1}\mathrm{Id})$, $(1-\eta)^{-1}$-Lipschitz continuity of $\mathrm{s\text{-}Prox}_f$, and smooth convex-gradient duality (`exists_sProx_iff_exists_hasLipschitzGrad` for $\beta > 0$, `exists_sProx_iff_exists_hasLipschitzGrad_eta` for $\eta \in [0, 1)$) |
| Sections III-A & III-B (Proposition 1, Remark 1, Theorem 1, Corollary 1, Remark 2) | `Papers/arxiv_2409_05316/ProximalInclusion.lean` | Equivalence between $\mathsf{T} = \partial\psi$ ($\psi \in \Gamma_0(\mathcal{H})$) and $\mathsf{T} = \mathbf{Prox}_\varphi$ ($\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(\mathcal{H})$), characterization of maximal cyclic monotonicity, proximal inclusion $\mathbf{Prox}_f(x) \subseteq \mathbf{Prox}_{\widetilde{f}}(x)$, maximal lower-semicontinuous $1$-weakly-convex minorant property of $\widetilde{f}$, and the weak-convexity trichotomy ($\eta \le 1$, $\eta < 1$, and $f + \frac{1}{2}\|\cdot\|^2 \notin \Gamma_0(\mathcal{H})$ with `not_isMaximalMonotone_proxSet` and `exists_ssubset_and_not_isMaximalMonotone_of_gt_one`) |
| Sections III-C & III-D (Theorem 2, Remark 3, Lemma 2, Proposition 2) | `Papers/arxiv_2409_05316/ProximalConversion.lean` | Proximal conversion $\mathrm{s\text{-}Prox}_{\varphi / (\delta + 1)} = [\mathbf{Prox}_\varphi^{-1} + \delta\,\mathrm{Id}]^{-1} \circ (\delta + 1)\,\mathrm{Id}$, continuous $(1 + 1/\delta)$-Lipschitz convex-gradient relaxation of discontinuous proximity selections, equivalence between $\mathrm{dom}\,\partial f = \mathcal{H}$ and global convexity and continuity of $f$, and surjectivity criteria for proximity operators |
| Section IV-A (Hard & Firm Shrinkage) | `Papers/arxiv_2409_05316/HardFirmShrinkage.lean` | Scaled $\ell_0$ pseudo-norm $g_\tau = \frac{\tau^2}{2}\|\cdot\|_0$ (`scaledL0Penalty`, with $\tau = \sqrt{2}$ recovering `l0Penalty`), hard shrinkage (`hardShrinkage`), MC penalty (`mcPenalty`), envelope identity $\widetilde{g}_\tau = \tau\,\varphi_\tau^{\mathrm{MC}}$, unique maximally monotone extension $\mathbf{Prox}_{\widetilde{g}_\tau}$, selection non-surjectivity, conversion to firm shrinkage (`firmShrinkage`), and $\delta \downarrow 0$ pointwise convergence |
| Section IV-B, Part 1 (ROWL Penalty & Eq. 23) | `Papers/arxiv_2409_05316/RowlPenalty.lean` | $N$-dimensional ROWL penalty $\Omega_{\mathbf{w}}$ (`rowlPenalty`) on `EuclideanSpace ℝ (Fin N)`, OWL convexity for nonincreasing weights, failure of $\rho$-weak convexity when $w_1 < w_2$, exact nonconvex proximity operator Eq. (23), and closed-convex-hull relaxed operator $\mathsf{R}$ (`rowlRelaxedOp`, Eq. 24) |
| Section IV-B, Part 2 (ROWL Envelope & Eq. 24) | `Papers/arxiv_2409_05316/RowlEnvelope.lean` | Explicit Fenchel conjugate of $\Omega_{\mathbf{w}} + \frac{1}{2}\|\cdot\|^2$, envelope proximity identity $\mathbf{Prox}_{\widetilde{\Omega}_{\mathbf{w}}} = \mathsf{R}$ (Eq. 24), and exact three-piece closed form and continuity of $\widetilde{\Omega}_{\mathbf{w}}$ (`rowlEnvExact`) |
| Section IV-B, Part 3 (eROWL Shrinkage & Eq. 31) | `Papers/arxiv_2409_05316/RowlShrinkage.lean` | Extended ROWL shrinkage $R_\delta$ (`erowlShrinkage`), proximal conversion identities, planar polyhedral regions $\mathcal{C}_1, \mathcal{C}_2$ and hyperslab $\mathcal{S}$, geometric preimage derivations under $\mathsf{R}^{-1} + \delta\,\mathrm{Id}$, sign equivariance, and global closed-form formula on $\mathbb{R}^2$ (`erowlShrinkage_eq_formula`) |
| Section IV-B, Part 4 (Asymptotics & Corollary 2) | `Papers/arxiv_2409_05316/RowlRelaxation.lean` | Pointwise $\delta \downarrow 0$ limit (`tendsto_erowlShrinkage`), diagonal limit threshold characterization, non-surjectivity of selections of $\mathsf{R}$, surjectivity $\mathrm{ran}\,R_\delta = \mathbb{R}^2$, $(1 + 1/\delta)$-Lipschitz convex-gradient representation of $R_\delta$ (Corollary 2), diagonal displacement alignment, and $(\eta, \widetilde{\mathbf{w}})$ reparameterization |

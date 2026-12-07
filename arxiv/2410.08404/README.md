# Noise Removal in One-Dimensional Signals using Iterative Shrinkage Total Variation Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the variational formulation, Fenchel–Rockafellar duality, and Algorithm 1
convergence theory from Joyce Oliveira dos Santos and Francisco Márcio Barboza, *"Noise Removal in
One-Dimensional Signals using Iterative Shrinkage Total Variation Algorithm"* (`arXiv:2410.08404`).

## Source & Attribution

- **Title**: *Noise Removal in One-Dimensional Signals using Iterative Shrinkage Total Variation Algorithm*
- **Author(s)**: Joyce Oliveira dos Santos, Francisco Márcio Barboza
- **Copyright**: Copyright © 2024 Joyce Oliveira dos Santos, Francisco Márcio Barboza (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2410.08404> (`arXiv:2410.08404v1`, submitted 2024-10-10); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2410.08404` (sole compiled source `templateArxiv.tex`, strictly before `\end{document}`; `templatePRIME.tex` is an unused template file).
- **Mathematical scope vs. empirical evaluation**:
  - **Fully formalized (Sections 1–3)**: The discrete 1D total variation denoising model
    $J(x) = \|y - x\|_2^2 + \lambda \|D x\|_1$ for $\lambda \ge 0$, sharp spectral bounds
    $\|D\| \le 2$ and $\|D^{\mathsf{T}}\| \le 2$ ($\|D^{\mathsf{T}} D\| \le 4$), strong convexity
    and unique primal minimizer existence, Fenchel–Rockafellar strong duality and KKT conditions
    over the dual box $[-\lambda/2, \lambda/2]^{N-1}$, proximal-gradient identification of
    Algorithm 1, $(2 / (4 - 4\alpha^{-1}))$-averagedness for $\alpha > 2$ ($(2/3)$-averagedness at
    $\alpha = 4$), strong convergence of the dual iterates, primal reconstructions, and primal
    objectives, and sublinear $O(1/k)$ primal–dual convergence rates for $\alpha \ge 4$.
  - **Empirical experiments (Section 4)**: Section 4 reports numerical experiments on a synthetic
    step signal with 10% Gaussian noise, a square wave / Laplace signal, and a 30-second football
    audio clip with vuvuzela noise using L-curve tuning. The numerical datasets and image files
    are absent from the arXiv source and contain no formal mathematical theorems, so those empirical
    plots and audio experiments are not formalized; instead, `algorithm1_step_signal_witness` in
    [Convergence.lean](Papers/arxiv_2410_08404/Convergence.lean) gives an exact synthetic step-signal witness satisfying all
    primal–dual optimality and convergence guarantees.
- **Formalization notes**: `None.` (see `## Formalization Notes`). Note that Section 4 uses $\alpha$ for
  the L-curve regularization parameter (denoted $\lambda$ in Sections 2–3), whereas Algorithm 1 uses
  $\alpha = 4$ as the dual step-size scaling factor; the formalization keeps the Section 2–3
  notation ($\lambda \ge 0$ for regularization and $\alpha$ for the step divisor).

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2410_08404`.

| Module | Source sections & labels | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2410_08404/Defs.lean) | §§2.2–2.3, §3 | `firstDiffMatrix`, `diffOp`, `diffAdjoint`, `discreteTV`, `tvDenoiseObj`, `dualBox`, `primalFromDual`, `dualHalfObj`, `tvDualObj`, `clipTVStep`, `clipTVIter`, `algorithm1Iter`, `clipTVObjSeq` |
| [Duality.lean](Papers/arxiv_2410_08404/Duality.lean) | §§2.2–2.3, §3 (operator bounds & Fenchel–Rockafellar duality) | `norm_diffOp_sq_le`, `opNorm_diffOp_le_two`, `exists_norm_diffOp_sq_gt`, `strongConvexOn_tvDenoiseObj`, `existsUnique_isMinOn_tvDenoiseObj`, `isCompact_dualBox`, `tvDenoiseObj_sub_tvDualObj_eq`, `tvDenoiseObj_eq_tvDualObj_iff`, `norm_primalFromDual_sub_sq_le_of_eq`, `exists_mem_dualBox_tvDualObj_eq_tvDenoiseObj` |
| [Convergence.lean](Papers/arxiv_2410_08404/Convergence.lean) | §3, §4.1 | `hasGradientAt_dualHalfObj`, `hasLipschitzGrad_dualHalfObj`, `diffAdjoint_injective`, `clipTVStep_eq_proxGradStep`, `isFixedPt_clipTVStep_iff_isMaxOn_tvDualObj`, `isAveraged_clipTVStep`, `isAveraged_clipTVStep_four`, `tendsto_clipTVIter`, `tendsto_primalFromDual_clipTVIter`, `tendsto_clipTVObjSeq`, `antitone_dualHalfObj_clipTVIter`, `dualHalfObj_clipTVIter_sub_le`, `norm_primalFromDual_clipTVIter_sub_sq_le`, `algorithm1_converges`, `algorithm1_step_signal_witness` |
| [../arxiv-2410.08404.lean](Papers/arxiv_2410_08404/) | Umbrella module | Publicly exports `Defs`, `Duality`, and `Convergence` |

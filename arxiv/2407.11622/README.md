# Sideward Contact Tracing in an Epidemic Model with Mixing Groups

Formalization in Lean 4 of Dongni Zhang and Martina Favero, *Sideward contact tracing in an epidemic model with mixing groups* (`arXiv:2407.11622v1`). All formalized definitions and theorems compile without `sorry` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Sideward contact tracing in an epidemic model with mixing groups*
- **Author(s)**: Dongni Zhang, Martina Favero
- **Copyright**: Copyright © 2025 Dongni Zhang, Martina Favero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.11622 (`arXiv:2407.11622v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers the mathematical model, the discrete-time sibling-group Markov jump chain, the macro-process and individual effective reproduction numbers, the extinction-probability formulas and epidemic threshold theorem, and the analytical results for the parametric families and comparison remarks in Sections 2–6 of `main.tex` (`arXiv:2407.11622v1`).

Specifically excluded from formalization are:
- the heuristic large-population coupling convergence justification of the epidemic process to the limiting branching processes $\mathcal{B}$ and $\mathcal{B}_{CT}$ (citing Ball, Mollison, and Scalia-Tomba / Ball and Sirl in Section 3);
- Monte Carlo numerical simulations and plotted heatmaps/curves (Figures 6.1–6.3 and Appendix B heatmaps);
- the informal Malthusian growth-rate and Crump–Mode–Jagers total-characteristic discussion in Appendix A.

## Module Map

| Module | Source Sections | Main Formalized Content |
|:--- |:--- |:--- |
| [Papers/arxiv_2407_11622.lean](Papers/arxiv_2407_11622/) | Overview | Root module importing all paper modules |
| [MixingGroup.lean](Papers/arxiv_2407_11622/MixingGroup.lean) | §§2.1, 3 | Finite-population pairwise rate, `MixingGroup` $(C, \pi)$, size-biased law $\tilde{C}$, mixed-binomial offspring $\tilde{Z}$, geometric birth-event counts $G$ / $J$, basic reproduction numbers $R_0$ and $R_0^{(\mathrm{diag})}$ |
| [MacroChain.lean](Papers/arxiv_2407_11622/MacroChain.lean) | §§4, 5.1–5.2 | Continuous-time jump rates $q_{i,j}$, discrete-time sibling-group kernel $p_{i,j}$, conditional absorption steps $m_{i0}$, recurrence (`eq:m_k0`), $p=0$/$p=1$ closed forms, monotonicity/antitonicity, absorption-step law $N$ |
| [MacroProcess.lean](Papers/arxiv_2407_11622/MacroProcess.lean) | §§3, 5.1–5.2 | Holding-time scale invariance (`eq:EX`), macro offspring law $H$, `effectiveReprodNumber` $R_e$, Wald and double-series formulas (Theorem 5.1 / `eq:R_e_explicit`), tagged sibling-group chain $G_{CT}$, identity $R_e^{(\mathrm{ind})} = R_e$ (Proposition 5.2) |
| [Extinction.lean](Papers/arxiv_2407_11622/Extinction.lean) | §5.3 | Macro PGF $f_H(s) = \mathbb{E}[f_X(s)^N]$, macro extinction probability $z_{\mathcal{M}}$, single/multi-ancestor extinction probabilities $z_{\mathcal{B}_{CT}}$ and $z_{\mathcal{B}_{CT}}^m$ (`eq:extinction_prob`), sharp threshold dichotomy (Theorem 5.3 / `\label{thm:extinction}`) |
| [NumericalExamples.lean](Papers/arxiv_2407_11622/NumericalExamples.lean) | §§2.2, 6 | $C \equiv 2$ invariance, inverse-size law $\pi_c = 2/c$, fixed/geometric/logarithmic event-size families, fair-comparison probability (Remark 6.1 / `\label{rem:choice_pi}`), fixed-size invariance (Remark 6.2 / `\label{rem:R_fix_size}`), relative reduction $r$, Section 6 baseline checks |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2407_11622'
lake exe axioms --module 'Papers.arxiv_2407_11622'
```

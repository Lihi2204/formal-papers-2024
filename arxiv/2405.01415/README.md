# Formalization of `arXiv:2405.01415`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dimension-free estimates for positivity-preserving Riesz transforms related to Schrödinger operators with certain potentials*
- **Author(s)**: Maciej Kucharski
- **Copyright**: Copyright © 2024 Maciej Kucharski (retained under CC BY 4.0).
- **Source**: Maciej Kucharski, *Dimension-free estimates for positivity-preserving Riesz transforms related to Schrödinger operators with certain potentials*, [arXiv:2405.01415v1](https://arxiv.org/abs/2405.01415) (`v1`, 2024); DOI: https://doi.org/10.4064/sm250507-8-1 (*Studia Mathematica*).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Maciej Kucharski's paper proving dimension-free $L^\infty(\mathbb{R}^d)$ and $L^1(\mathbb{R}^d)$ estimates for the positivity-preserving Riesz transforms
$$R_V^a f(x) = \frac{V(x)^a}{\Gamma(a)} \int_0^\infty e^{-tL} f(x) \, t^{a-1} \, dt$$
associated with the Schrödinger operator $L = -\frac{1}{2}\Delta + V$ on $\mathbb{R}^d$, where $V(x) = \sum_{i=1}^d V_i(x)$ is a coordinate-separable potential satisfying $m |x_i|^\alpha \le V_i(x) \le M |x_i|^\alpha$ for $0 < \alpha \le 2$ and $m > 0$.

- **Axiom footprint**: The entire formalization (`Papers.arxiv_2405_01415`) is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
- **Unconditional background lemma**: The large-time one-dimensional exponential decay cited as Lemma 4.1 of Kucharski–Wróbel in Section 4 (Equation (4.1)) is proved unconditionally from the small-time estimate and Brownian-shift submultiplicativity in `LInfEstimate.lean`.
- **Standing assumptions**: As in the paper, $0 < m$ is made explicit (needed for $A = 2^\alpha M / m$ in Section 3). Both main bounds (Theorem 1.1 / Theorem 2.2 and Theorem 1.2 / Theorem 5.1) are proved for all dimensions $d \in \mathbb{N}$ (extending the Section 1 Remark $d \ge 3$ to $d = 0, 1, 2$ unconditionally), with all dimension-free constants `C > 0` quantified before the dimension `d` and the potential `Vᵢ`.

## Formalization Notes

- **Generalization to all dimensions**: The Section 1 Remark in the paper assumes $d \ge 3$ for technical convenience; the Lean formalization establishes all main estimates (`rieszTransform_one_pointwise_le`, `rieszTransform_LInf_bounded`, `adjointRieszPotential_one_pointwise_le`, and `rieszTransform_L1_bounded`) uniformly for all $d \in \mathbb{N}$, including $d = 0, 1, 2$.
- **Unconditional 1D large-time decay**: Equation (4.1) (`oneDimSemigroup_decay_large_t`, `semigroup_one_decay_tail`) is derived directly from `oneDimSemigroup_decay_small_t` and Brownian-shift submultiplicativity (`schrodingerSemigroup1D_add_one_le`) without external axioms.

## Section-to-Module Map

| Paper Section | Compiled Labels / Statements | Lean Module | Key Declarations (`Papers.arxiv_2405_01415.*`) |
|:--- |:--- |:--- |:--- |
| Sec. 1–2 | Eqs. (1.1)–(1.3), (2.2)–(2.3), (2.6) | [Definitions.lean](Papers/arxiv_2405_01415/Definitions.lean) | `IsCoordPotential`, `totalPotential`, `schrodingerSemigroup`, `schrodingerSemigroup1D`, `rieszTransform`, `adjointRieszPotential`, `abs_schrodingerSemigroup_le_eLpNorm_mul` |
| Sec. 2, 5 | Lemma 2.1, Eqs. (2.4)–(2.5), (5.3) | [Factorization.lean](Papers/arxiv_2405_01415/Factorization.lean) | `prodSemigroup1D`, `schrodingerSemigroup_eq_prodSemigroup1D`, `schrodingerSemigroup_one_eq_prod`, `schrodingerSemigroupCompl`, `schrodingerSemigroup_totalPotential_eq_sum`, `schrodingerSemigroup_rpow_totalPotential_le`, `schrodingerSemigroup1D_add_one_le` |
| Sec. 3 | Lemma 3.1, Eqs. (3.1)–(3.2), (3.7) | [OneDimEstimate.lean](Papers/arxiv_2405_01415/OneDimEstimate.lean) | `oneDimSemigroup_decay_small_t`, `schrodingerSemigroup1D_one_taylor_le`, `probReal_abs_gluedWienerProcess_exit_le` |
| Sec. 5 (Duality) | $L^1$–$L^\infty$ duality via Brownian time reversal | [Duality.lean](Papers/arxiv_2405_01415/Duality.lean) | `timeReversedBM`, `isIndepBrownian_piTimeReversedBM`, `lintegral_mul_schrodingerSemigroupENN_symm`, `aestronglyMeasurable_rieszTransform`, `eLpNorm_rieszTransform_le_of_adjoint_le` |
| Sec. 1, 2, 4 | Eqs. (4.1)–(4.2), Theorem 2.2, Theorem 1.1 | [LInfEstimate.lean](Papers/arxiv_2405_01415/LInfEstimate.lean) | `oneDimSemigroup_decay_large_t`, `semigroup_one_decay_tail`, `rieszTransform_one_pointwise_le`, `rieszTransform_one_norm_le`, `rieszTransform_LInf_bounded`, `harmonicOscillator_LInf_witness` |
| Sec. 1, 5 | Eqs. (5.1)–(5.2), (5.4)–(5.5), Theorem 5.1, Theorem 1.2 | [L1Estimate.lean](Papers/arxiv_2405_01415/L1Estimate.lean) | `schrodingerSemigroup1D_Vᵢ_rpow_le`, `adjointRieszPotentialReg`, `tendsto_adjointRieszPotentialReg`, `adjointRieszPotential_one_norm_le`, `rieszTransform_L1_bounded`, `harmonicOscillator_L1_witness` |

## Intended-Domain Witnesses

Both main theorems are instantiated on the 3-dimensional harmonic oscillator $V(x) = |x|^2$ (`V_i(x) = x_i^2`, $m = M = 1$, $\alpha = 2$, $d = 3$, $a = 1/2$) in `harmonicOscillator_LInf_witness` and `harmonicOscillator_L1_witness`.

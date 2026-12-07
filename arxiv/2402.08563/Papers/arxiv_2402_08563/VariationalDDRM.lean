module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v2),
   https://arxiv.org/abs/2402.08563v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08563.VariationalForward
public import Papers.arxiv_2402_08563.VariationalInverse

/-!
# Variational and Sampling Distributions for Forward and Inverse Laplace DDRM

This module re-exports the linear-Gaussian marginalization engine and the forward and inverse
Laplace DDRM variational and sampling transition distributions from
`Papers.arxiv_2402_08563.VariationalForward` and `Papers.arxiv_2402_08563.VariationalInverse`
under standard Lean axioms.

## Re-exported modules

* `Papers.arxiv_2402_08563.VariationalForward`: linear-Gaussian pushforward, convolution,
  `Measure.bind`, and `HasLaw` marginalization lemmas; forward DDRM spectral projections,
  variational and sampling distributions (`eq:forward_dst_u`, `eq:forward_dst_f`,
  `eq:variational_forward_1`, `eq:variational_forward_t`), tractability bounds, Gaussian marginal
  consistency (`prop:variational_forward`, `app:pf_variational_forward`), and main-text variance
  discrepancy counterexamples.
* `Papers.arxiv_2402_08563.VariationalInverse`: inverse DDRM spectral projections, variational
  and sampling distributions (`eq:inverse_dst_u`, `eq:inverse_dst_f`, `eq:variational_inverse_1`,
  `eq:variational_inverse_t`), Gaussian marginal consistency (`prop:variational_inverse`,
  `app:pf_variational_inverse`), and main-text variance and signed-eigenvalue threshold
  counterexamples.
-/

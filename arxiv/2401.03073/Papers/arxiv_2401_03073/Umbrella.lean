module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roxane Atchekzai, Xavier Claeys,
   "Accelerating non-local exchange in generalized optimized Schwarz methods", arXiv:2401.03073v1,
   https://arxiv.org/abs/2401.03073v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03073.HelmholtzDDM
public import Papers.arxiv_2401_03073.SkeletonFormulation
public import Papers.arxiv_2401_03073.PreconditionedCG
public import Papers.arxiv_2401_03073.ConvergenceAnalysis
public import Papers.arxiv_2401_03073.TwoSubdomainExamples

/-!
# Accelerating Non-Local Exchange in Generalized Optimized Schwarz Methods (`arXiv:2401.03073v1`)

Formalization in Lean 4 of Sections 1–5 and Section 7 of Roxane Atchekzai and Xavier Claeys,
*"Accelerating non-local exchange in generalized optimized Schwarz methods"*
(`arXiv:2401.03073v1`, submitted 2024-01-05; Section 6 reports numerical experiments), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Helmholtz variational problem and domain decomposition**
  (`Papers.arxiv_2401_03073.HelmholtzDDM`):
  `Papers.arxiv_2401_03073.h1KappaNormSq`, `Papers.arxiv_2401_03073.helmholtzForm`,
  `Papers.arxiv_2401_03073.IsDiscreteHelmholtzSol`,
  `Papers.arxiv_2401_03073.im_helmholtzForm_self_nonpos`,
  `Papers.arxiv_2401_03073.ComplexLagrangeFE`,
  `Papers.arxiv_2401_03073.MultiVolumeSpace`, `Papers.arxiv_2401_03073.MultiTraceSpace`,
  `Papers.arxiv_2401_03073.isDiscreteHelmholtzSol_iff_multiVolume`.
- **Non-local exchange operator, skeleton formulation, and exact Richardson iteration**
  (`Papers.arxiv_2401_03073.SkeletonFormulation`):
  `Papers.arxiv_2401_03073.impedanceNorm`, `Papers.arxiv_2401_03073.dualImpedanceNorm`,
  `Papers.arxiv_2401_03073.galerkinImpedance`, `Papers.arxiv_2401_03073.impedanceProjector`,
  `Papers.arxiv_2401_03073.exchangeOp`, `Papers.arxiv_2401_03073.scatteringOp`,
  `Papers.arxiv_2401_03073.skeleton_formulation_iff`,
  `Papers.arxiv_2401_03073.coercivity_skeleton_operator`,
  `Papers.arxiv_2401_03073.decomposedRichardsonSeq_snd_eq_exactRichardsonSeq`,
  `Papers.arxiv_2401_03073.richardsonContractionModulus_le_sqrt`.
- **Preconditioned Conjugate Gradient approximation and coupled error recursion**
  (`Papers.arxiv_2401_03073.PreconditionedCG`):
  `Papers.arxiv_2401_03073.splitPrecondGalerkinOp`, `Papers.arxiv_2401_03073.pcgIterate`,
  `Papers.arxiv_2401_03073.pcgContractionFactor`,
  `Papers.arxiv_2401_03073.isLeast_energyNorm_pcgIterate_sub`,
  `Papers.arxiv_2401_03073.energyNorm_pcgIterate_sub_le_chebyshev`,
  `Papers.arxiv_2401_03073.approxRichardsonSeq`,
  `Papers.arxiv_2401_03073.pcg_error_step_bound`,
  `Papers.arxiv_2401_03073.approxRichardson_diff_bound`.
- **Coupled $2 \times 2$ error recursion and zero-consistency-error convergence**
  (`Papers.arxiv_2401_03073.ConvergenceAnalysis`):
  `Papers.arxiv_2401_03073.coupledErrorMatrix`,
  `Papers.arxiv_2401_03073.coupledErrorVec_step_le`,
  `Papers.arxiv_2401_03073.coupledErrorMatrix_opNorm_le`,
  `Papers.arxiv_2401_03073.approxRichardson_converges_of_opNorm_lt_one`,
  `Papers.arxiv_2401_03073.pcg_threshold_implies_rate_lt_one`,
  `Papers.arxiv_2401_03073.approxRichardson_geometric_rate_of_pcg_threshold`.
- **Two-subdomain non-vacuity, Lemma 7.1–7.2 witnesses, and discrepancy counterexamples**
  (`Papers.arxiv_2401_03073.TwoSubdomainExamples`):
  `Papers.arxiv_2401_03073.twoSubdomainHelmholtz_nonvacuity`,
  `Papers.arxiv_2401_03073.lemma7_1_twoDof_witness`,
  `Papers.arxiv_2401_03073.lemma7_2_twoDof_witness`,
  `Papers.arxiv_2401_03073.erratum_prop4_skeleton_rhs_counterexample`,
  `Papers.arxiv_2401_03073.erratum_lemma7_initial_guess_zero_counterexample`,
  `Papers.arxiv_2401_03073.erratum_lemma7_initial_guess_zero_counterexample_forall_k`,
  `Papers.arxiv_2401_03073.erratum_section7_contraction_rate_counterexample`.

## Source correspondence

- `draft.tex` (`arXiv:2401.03073v1`, Sections 1–5 and 7).
-/

@[expose] public section

namespace Papers.arxiv_2401_03073

end Papers.arxiv_2401_03073

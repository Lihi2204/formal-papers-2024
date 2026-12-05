module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v1),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19389.SubmodelMasks
public import Papers.arxiv_2407_19389.BiasedGradient
public import Papers.arxiv_2407_19389.PartialAveraging
public import Papers.arxiv_2407_19389.ConvergenceLemmas
public import Papers.arxiv_2407_19389.UpdateSecondMoment
public import Papers.arxiv_2407_19389.ConvergenceTheorem
public import Papers.arxiv_2407_19389.ConvergenceCorollary
public import Papers.arxiv_2407_19389.LemmaCounterexamples
public import Papers.arxiv_2407_19389.UpdateSecondMomentCounterexample
public import Papers.arxiv_2407_19389.TheoremCounterexamplesAndWitness

/-!
# FIARSE: Model-Heterogeneous Federated Learning via Importance-Aware Submodel Extraction

Formalization in Lean 4 of Feijie Wu, Xingchen Wang, Yaqing Wang, Tianci Liu, Lu Su, and
Jing Gao, *"FIARSE: Model-Heterogeneous Federated Learning via Importance-Aware Submodel
Extraction"*, `arXiv:2407.19389v1` (2024), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope & Module Overview

- `Papers.«arxiv-2407.19389».SubmodelMasks`: Hadamard masking, orthogonal block restriction,
  top-`K` and threshold submodel extraction masks (`Section 4.1`, Eq. (2) `\label{eq:fp}`),
  capacity-budgeted submodels, sharding-wise top-`K` masks (`Appendix D.1`,
  `\label{appendix:threshold}`), and global/masked federated objectives (`Section 3`, Eq. (1)
  `\label{eq:problem}`).
- `Papers.«arxiv-2407.19389».BiasedGradient`: Straight-through estimator (STE) surrogate
  probability and calculus derivation (`Appendix B`, `\label{apdx:derivation}`, Eqs. (6)–(11)),
  threshold-controlled biased gradient `tcbGrad` (`Section 4.1`, Eq. (3) `\label{eq:bp}`), and
  local TCB-GD update sequences (`Algorithm 1` `\label{algo}`, lines 6–10).
- `Papers.«arxiv-2407.19389».PartialAveraging`: Coordinate-wise and block-wise partial model
  aggregation (`Section 3`, `Appendix C.1`, Eq. (12) `\label{eq:pt_avg}`), binomial inclusion
  probability bounds (`Appendix C.1`, Lemma C.2 `\label{lemma2: 2}`, Eqs. (18)–(27)
  `\label{eq2:18}`, `\label{eq2:23}`), and exact unbiasedness and second-moment bounds under
  `ProbabilityTheory.uniformSubsetMeasure` (`Appendix C.1`, Lemma C.1 `\label{lemma:1}`).
- `Papers.«arxiv-2407.19389».ConvergenceLemmas`: Global gradient, masked `L`-smoothness
  (Assumption 5.1 `\label{ass:l-smooth}`), bounded global variance (Assumption 5.2
  `\label{ass:variance}`), masked reduction (Assumption 5.3 `\label{ass:mask_reduction}`),
  block-mask alignment, block-gradient consistency, repaired Lemma C.3 client drift bounds
  (`Appendix C.2`, `\label{lemma:2}`, Eq. (28) `\label{eq:12}`), and repaired Lemma C.4
  weighted block-gradient error bounds (`Appendix C.2`, `\label{lemma:3}`, Eqs. (47)–(48)
  `\label{eq2:47}`, `\label{eq:27}`).
- `Papers.«arxiv-2407.19389».UpdateSecondMoment`: One-round global update vector `roundUpdateVec`
  (`Algorithm 1`, line 13) and repaired Lemma C.5 expected squared update norm bound
  (`Appendix C.2`, `\label{lemma:4}`, Eqs. (64)–(92)).
- `Papers.«arxiv-2407.19389».ConvergenceTheorem`: Expected inner product bound (`Appendix C.3`,
  Eq. (107) `\label{eq:57}`), one-round descent inequality (`Appendix C.3`, Eq. (109)
  `\label{eq:60}`), causal filtration independence for `T`-round trajectories, and repaired
  Theorem 5.4 non-convex convergence (`Section 5`, `\label{theo:algo}`, Eq. (4)
  `\label{eq:theorem_main}`).
- `Papers.«arxiv-2407.19389».ConvergenceCorollary`: Minimum over rounds `minExpectedGradNormSq`,
  repaired Corollary 5.5 (`Section 5`, `\label{theorem}`, Eq. (5) `\label{eq:corollary}`) in
  explicit non-asymptotic and `Asymptotics.IsBigO` forms (both time-averaged and minimum over
  rounds), and Remark 5.6 zero-masking (`δ_t = 0`, `θ_i = 0`) and full-participation (`A = N`)
  specializations.
- `Papers.«arxiv-2407.19389».LemmaCounterexamples`: Compiling Lean counterexamples to the
  un-repaired source statements of Lemmas C.3 and C.4 (`Appendix C.2`, `\label{lemma:2}`,
  `\label{lemma:3}`), documented in `README.md#formalization-notes`.
- `Papers.«arxiv-2407.19389».UpdateSecondMomentCounterexample`: Compiling Lean counterexample to
  the un-repaired source statement of Lemma C.5 (`Appendix C.2`, `\label{lemma:4}`, Eq. (64)),
  documented in `README.md#formalization-notes`.
- `Papers.«arxiv-2407.19389».TheoremCounterexamplesAndWitness`: Compiling Lean counterexamples
  to the un-repaired explicit Theorem 5.4 (`Section 5`, `\label{theo:algo}`, Eq. (4)) bound
  upon which Corollary 5.5 relies, and a joint non-convex intended-domain witness satisfying all
  hypotheses of the repaired convergence theorem simultaneously.
-/

namespace Papers.arxiv_2407_19389

end Papers.arxiv_2407_19389

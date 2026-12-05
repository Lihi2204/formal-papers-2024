module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Duc Anh, Tran Anh Tuan, Tran Ngoc Thang,
   Nguyen Thi Ngoc Anh, "A Novel Approach in Solving Stochastic Generalized Linear Regression
   via Nonconvex Programming", arXiv:2401.08488 (v1), https://arxiv.org/abs/2401.08488v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GeneralizedLinear.BinaryChoice
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Convexity Preliminaries and Logistic Loss Convexity

This module formalizes Section 2 (`Preliminaries`, lines 132–278) and the log-partition
reformulation (lines 313–315) of Vu Duc Anh, Tran Anh Tuan, Tran Ngoc Thang, and Nguyen Thi Ngoc
Anh, *A Novel Approach in Solving Stochastic Generalized Linear Regression via Nonconvex
Programming* (`arXiv:2401.08488v1`, `templateArxiv.tex`),
unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_08488.crossEntropyLoss`,
  `Papers.arxiv_2401_08488.crossEntropyLoss_def`,
  `Papers.arxiv_2401_08488.crossEntropyLoss_apply`,
  `Papers.arxiv_2401_08488.logisticLoss`,
  `Papers.arxiv_2401_08488.logisticLoss_def`,
  `Papers.arxiv_2401_08488.logisticLoss_apply`,
  `Papers.arxiv_2401_08488.logisticLoss_eq_crossEntropyLoss`,
  `Papers.arxiv_2401_08488.logisticLoss_eq_sum_bernoulliNLL`,
  `Papers.arxiv_2401_08488.neg_log_sigmoid`,
  `Papers.arxiv_2401_08488.neg_log_one_sub_sigmoid`,
  `Papers.arxiv_2401_08488.bernoulliNLL_eq_neg_sub_log_exp_add_one`,
  `Papers.arxiv_2401_08488.logisticLoss_eq_neg_sum_sub_log_exp_add_one`,
  `Papers.arxiv_2401_08488.logisticLoss_neg_features`:
  cross-entropy and logistic sigmoid negative log-likelihood objectives, bridge to
  `ProbabilityTheory.bernoulliNLL`, and exact log-partition identities.
- `Papers.arxiv_2401_08488.convexOn_iff_forall_segment`,
  `Papers.arxiv_2401_08488.concaveOn_iff_neg_convexOn`,
  `Papers.arxiv_2401_08488.IsSemiStrictlyQuasiconvexOn`,
  `Papers.arxiv_2401_08488.isSemiStrictlyQuasiconvexOn_def`,
  `Papers.arxiv_2401_08488.IsSemiStrictlyQuasiconcaveOn`,
  `Papers.arxiv_2401_08488.isSemiStrictlyQuasiconcaveOn_def`,
  `Papers.arxiv_2401_08488.isSemiStrictlyQuasiconcaveOn_iff`,
  `Papers.arxiv_2401_08488.upperLevelSet`,
  `Papers.arxiv_2401_08488.upperLevelSet_def`,
  `Papers.arxiv_2401_08488.mem_upperLevelSet_iff`,
  `Papers.arxiv_2401_08488.lowerLevelSet`,
  `Papers.arxiv_2401_08488.lowerLevelSet_def`,
  `Papers.arxiv_2401_08488.mem_lowerLevelSet_iff`,
  `Papers.arxiv_2401_08488.convex_lowerLevelSet_of_convexOn`,
  `Papers.arxiv_2401_08488.convex_upperLevelSet_of_concaveOn`,
  `Papers.arxiv_2401_08488.quasiconvexOn_of_isSemiStrictlyQuasiconvexOn`,
  `Papers.arxiv_2401_08488.quasiconvexOn_iff_forall_convex_lowerLevelSet`:
  convexity, concavity, semistrict quasiconvexity/quasiconcavity, upper and lower level sets, and
  convexity of sublevel sets for convex and continuous semistrictly quasiconvex functions.
- `Papers.arxiv_2401_08488.ratioProdRpow`,
  `Papers.arxiv_2401_08488.ratioProdRpow_def`,
  `Papers.arxiv_2401_08488.ratioProdRpow_apply`,
  `Papers.arxiv_2401_08488.isSemiStrictlyQuasiconcaveOn_ratioProdRpow`:
  semistrict quasiconcavity of ratios `(∏ i, (Φ i x) ^ (a i)) / (Φ₀ x) ^ b` of nonnegative
  concave powers over a positive convex power when `∑ i, a i ≤ b`.
- `Papers.arxiv_2401_08488.quadFormVec`,
  `Papers.arxiv_2401_08488.quadFormVec_def`,
  `Papers.arxiv_2401_08488.quadFormVec_apply`,
  `Papers.arxiv_2401_08488.posSemidef_iff_forall_quadFormVec_nonneg`,
  `Papers.arxiv_2401_08488.convexOn_univ_quadFormVec_iff_posSemidef`,
  `Papers.arxiv_2401_08488.hessianMatrix`,
  `Papers.arxiv_2401_08488.hessianMatrix_def`,
  `Papers.arxiv_2401_08488.hessianMatrix_apply`,
  `Papers.arxiv_2401_08488.isSymm_hessianMatrix`,
  `Papers.arxiv_2401_08488.quadFormVec_hessianMatrix_eq`,
  `Papers.arxiv_2401_08488.convexOn_univ_iff_forall_posSemidef_hessianMatrix`:
  positive semidefiniteness characterization of global quadratic convexity and second-order
  Hessian characterization of global convexity for `C²` functions on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2401_08488.convexOn_nonneg_linear_comb`,
  `Papers.arxiv_2401_08488.convexOn_sum_nonneg_linear_comb`,
  `Papers.arxiv_2401_08488.convexOn_comp_of_monotone`,
  `Papers.arxiv_2401_08488.convexOn_comp_of_monotone_real`,
  `Papers.arxiv_2401_08488.logisticTerm`,
  `Papers.arxiv_2401_08488.logisticTerm_def`,
  `Papers.arxiv_2401_08488.logisticTerm_apply`,
  `Papers.arxiv_2401_08488.logisticTerm_eq_log_one_add_exp`,
  `Papers.arxiv_2401_08488.logisticTermCompl`,
  `Papers.arxiv_2401_08488.logisticTermCompl_def`,
  `Papers.arxiv_2401_08488.logisticTermCompl_apply`,
  `Papers.arxiv_2401_08488.logisticTermCompl_eq_inner_add_log_one_add_exp`,
  `Papers.arxiv_2401_08488.contDiff_logisticTerm`,
  `Papers.arxiv_2401_08488.contDiff_logisticTermCompl`,
  `Papers.arxiv_2401_08488.fderiv_fderiv_logisticTerm_apply`,
  `Papers.arxiv_2401_08488.fderiv_fderiv_logisticTerm_nonneg`,
  `Papers.arxiv_2401_08488.fderiv_fderiv_logisticTermCompl_apply`,
  `Papers.arxiv_2401_08488.fderiv_fderiv_logisticTermCompl_nonneg`,
  `Papers.arxiv_2401_08488.posSemidef_hessianMatrix_logisticTerm`,
  `Papers.arxiv_2401_08488.posSemidef_hessianMatrix_logisticTermCompl`,
  `Papers.arxiv_2401_08488.convexOn_univ_logisticTerm`,
  `Papers.arxiv_2401_08488.convexOn_univ_logisticTermCompl`,
  `Papers.arxiv_2401_08488.convexOn_univ_logisticLoss`,
  `Papers.arxiv_2401_08488.convexOn_univ_logisticLoss_real`:
  nonnegative linear combinations, coordinatewise-monotone convex compositions, second-order
  Hessian nonnegativity of the logistic log-loss terms, and global convexity of `logisticLoss`.

## Source correspondence

Anchored to `templateArxiv.tex` (`arXiv:2401.08488v1`):
- Equation (`\eqref{ojt1}`, lines 140–149): `crossEntropyLoss`, `crossEntropyLoss_def`,
  `crossEntropyLoss_apply`.
- Equation (`\eqref{obj2}`, lines 151–162) and log-partition identities (lines 246–247, 263–264,
  313–315): `logisticLoss`, `logisticLoss_def`, `logisticLoss_apply`,
  `logisticLoss_eq_crossEntropyLoss`, `logisticLoss_eq_sum_bernoulliNLL`, `neg_log_sigmoid`,
  `neg_log_one_sub_sigmoid`, `bernoulliNLL_eq_neg_sub_log_exp_add_one`,
  `logisticLoss_eq_neg_sum_sub_log_exp_add_one`, `logisticLoss_neg_features`.
- Definition (`\label{df1}`, lines 170–176): `convexOn_iff_forall_segment`,
  `concaveOn_iff_neg_convexOn`.
- Definition (semistrict quasiconvexity and semistrict quasiconcavity, lines 177–183):
  `IsSemiStrictlyQuasiconvexOn`, `isSemiStrictlyQuasiconvexOn_def`,
  `IsSemiStrictlyQuasiconcaveOn`, `isSemiStrictlyQuasiconcaveOn_def`,
  `isSemiStrictlyQuasiconcaveOn_iff`.
- Definition (upper and lower level sets, lines 184–190): `upperLevelSet`, `upperLevelSet_def`,
  `mem_upperLevelSet_iff`, `lowerLevelSet`, `lowerLevelSet_def`, `mem_lowerLevelSet_iff`.
- Corollary (`\label{c1}`, lines 191–193): `convex_lowerLevelSet_of_convexOn`,
  `convex_upperLevelSet_of_concaveOn`.
- Theorem (`\label{tr1}`, first occurrence, lines 194–196):
  `quasiconvexOn_of_isSemiStrictlyQuasiconvexOn`, `quasiconvexOn_iff_forall_convex_lowerLevelSet`.
- Theorem (`\label{tr2}`, lines 204–210): `ratioProdRpow`, `ratioProdRpow_def`,
  `ratioProdRpow_apply`, `isSemiStrictlyQuasiconcaveOn_ratioProdRpow`.
- Definition (`\label{df2.4}`, lines 211–216): `quadFormVec`, `quadFormVec_def`,
  `quadFormVec_apply`, `posSemidef_iff_forall_quadFormVec_nonneg`,
  `convexOn_univ_quadFormVec_iff_posSemidef`.
- Theorem (`\label{tr1}`, second occurrence, lines 217–224): `hessianMatrix`, `hessianMatrix_def`,
  `hessianMatrix_apply`, `isSymm_hessianMatrix`, `quadFormVec_hessianMatrix_eq`,
  `convexOn_univ_iff_forall_posSemidef_hessianMatrix`.
- Proposition (`\label{pr1}`, lines 225–231): `convexOn_nonneg_linear_comb`,
  `convexOn_sum_nonneg_linear_comb`.
- Proposition (`\label{p2.3}`, lines 232–234): `convexOn_comp_of_monotone`,
  `convexOn_comp_of_monotone_real`.
- Lemma (`\label{lm2}`, lines 235–278): `logisticTerm`, `logisticTerm_def`, `logisticTerm_apply`,
  `logisticTerm_eq_log_one_add_exp`, `logisticTermCompl`, `logisticTermCompl_def`,
  `logisticTermCompl_apply`, `logisticTermCompl_eq_inner_add_log_one_add_exp`,
  `contDiff_logisticTerm`, `contDiff_logisticTermCompl`, `fderiv_fderiv_logisticTerm_apply`,
  `fderiv_fderiv_logisticTerm_nonneg`, `fderiv_fderiv_logisticTermCompl_apply`,
  `fderiv_fderiv_logisticTermCompl_nonneg`, `posSemidef_hessianMatrix_logisticTerm`,
  `posSemidef_hessianMatrix_logisticTermCompl`, `convexOn_univ_logisticTerm`,
  `convexOn_univ_logisticTermCompl`, `convexOn_univ_logisticLoss`,
  `convexOn_univ_logisticLoss_real`.

## Formalization Notes

Three statement discrepancies in Section 2 of `arXiv:2401.08488v1`
(`templateArxiv.tex`) are formalized in their sound repaired forms:
1. **Composition monotonicity (Proposition `\label{p2.3}`, line 233)**: the source prose states
   that the inner map `l` is non-decreasing rather than the outer convex function `v` (for `k = 1`,
   `v(u) = -u` and `l(x) = x^2` give `v ∘ l(x) = -x^2`, which is concave rather than convex).
   `convexOn_comp_of_monotone` and `convexOn_comp_of_monotone_real` place coordinatewise
   monotonicity on the outer convex function `v`.
2. **Converse of sublevel convexity (Theorem `\label{tr1}`, line 195)**: under the source
   definition of semistrict quasiconvexity (lines 178–181, written with non-strict inequalities
   and without requiring `J(w₁) ≠ J(w₂)`), the reverse implication from convex lower-level sets
   does not hold in general (for `J(x) = min(0, x)`, every sublevel set is convex, whereas
   `w₁ = 1`, `w₂ = -1`, `λ = 1/2` violates the implication).
   `quasiconvexOn_of_isSemiStrictlyQuasiconvexOn` establishes the forward implication on any real
   topological vector space, and `quasiconvexOn_iff_forall_convex_lowerLevelSet` characterizes
   convex sublevel sets via `QuasiconvexOn`.
3. **Domain of quadratic-form convexity (Definition `\label{df2.4}`, lines 212–215)**: the
   equivalence between convexity of `ξ(w) = wᵀ Q w` on `Ω`, positive semidefiniteness of `Q`, and
   `ξ(w) ≥ 0` on `Ω` holds on `Ω = ℝⁿ` (`convexOn_univ_quadFormVec_iff_posSemidef` and
   `posSemidef_iff_forall_quadFormVec_nonneg`), whereas on proper convex subsets `Ω ⊂ ℝⁿ` (such as
   `{0}` or `[1, 2]`) a quadratic form with indefinite or negative-definite `Q` can be nonnegative
   or convex on `Ω`.
-/

@[expose] public section

namespace Papers.arxiv_2401_08488

open Matrix

/-! ### Cross-entropy and logistic sigmoid loss functions -/

section LogisticLoss

/-- Empirical cross-entropy loss `- ∑ i, (y i * log (yHat i) + (1 - y i) * log (1 - yHat i))`
between target labels `y` and predicted probabilities `yHat`. -/
noncomputable def crossEntropyLoss {N : ℕ} (y yHat : Fin N → ℝ) : ℝ :=
  - ∑ i : Fin N, (y i * Real.log (yHat i) + (1 - y i) * Real.log (1 - yHat i))

/-- Definitional expansion of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {N : ℕ} (y yHat : Fin N → ℝ) :
    crossEntropyLoss y yHat =
      - ∑ i : Fin N, (y i * Real.log (yHat i) + (1 - y i) * Real.log (1 - yHat i)) :=
  rfl

@[simp, grind =]
theorem crossEntropyLoss_apply {N : ℕ} (y yHat : Fin N → ℝ) :
    crossEntropyLoss y yHat =
      - ∑ i : Fin N, (y i * Real.log (yHat i) + (1 - y i) * Real.log (1 - yHat i)) :=
  rfl

/-- Empirical logistic sigmoid loss
`- ∑ i, (y i * log (σ ⟪w, X i⟫) + (1 - y i) * log (1 - σ ⟪w, X i⟫))` for covariate vectors
`X : Fin N → EuclideanSpace ℝ (Fin d)`, labels `y : Fin N → ℝ`, and weight vector `w`. -/
noncomputable def logisticLoss {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  - ∑ i : Fin N, (y i * Real.log (Real.sigmoid (inner ℝ w (X i))) +
    (1 - y i) * Real.log (1 - Real.sigmoid (inner ℝ w (X i))))

/-- Definitional expansion of `logisticLoss`. -/
theorem logisticLoss_def {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss X y w =
      - ∑ i : Fin N, (y i * Real.log (Real.sigmoid (inner ℝ w (X i))) +
        (1 - y i) * Real.log (1 - Real.sigmoid (inner ℝ w (X i)))) :=
  rfl

@[simp, grind =]
theorem logisticLoss_apply {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss X y w =
      - ∑ i : Fin N, (y i * Real.log (Real.sigmoid (inner ℝ w (X i))) +
        (1 - y i) * Real.log (1 - Real.sigmoid (inner ℝ w (X i)))) :=
  rfl

/-- `logisticLoss X y w` is `crossEntropyLoss` evaluated at the sigmoid predictions
`i ↦ Real.sigmoid (inner ℝ w (X i))`. -/
theorem logisticLoss_eq_crossEntropyLoss {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss X y w = crossEntropyLoss y (fun i ↦ Real.sigmoid (inner ℝ w (X i))) :=
  rfl

/-- `logisticLoss X y w` equals the sum of samplewise Bernoulli negative log-likelihoods
`PaperLib.ProbabilityTheory.bernoulliNLL (y i) (inner ℝ w (X i))`. -/
theorem logisticLoss_eq_sum_bernoulliNLL {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss X y w =
      ∑ i : Fin N, PaperLib.ProbabilityTheory.bernoulliNLL (y i) (inner ℝ w (X i)) := by
  rw [logisticLoss_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PaperLib.ProbabilityTheory.bernoulliNLL_def]
  ring

/-- Log-partition identity `- log (σ z) = log (1 + exp (-z))` for the logistic sigmoid `σ`. -/
theorem neg_log_sigmoid (z : ℝ) :
    - Real.log (Real.sigmoid z) = Real.log (1 + Real.exp (-z)) := by
  rw [Real.sigmoid_def, Real.log_inv, neg_neg]

/-- Complement log-partition identity `- log (1 - σ z) = z + log (1 + exp (-z))` for the
logistic sigmoid `σ`. -/
theorem neg_log_one_sub_sigmoid (z : ℝ) :
    - Real.log (1 - Real.sigmoid z) = z + Real.log (1 + Real.exp (-z)) := by
  have h1 : 1 - Real.sigmoid z = Real.sigmoid (-z) := (Real.sigmoid_neg z).symm
  have hpos : 0 < 1 + Real.exp (-z) := by positivity
  have hexp : 1 + Real.exp z = Real.exp z * (1 + Real.exp (-z)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  rw [h1, neg_log_sigmoid, neg_neg, hexp, Real.log_mul (Real.exp_ne_zero z) hpos.ne',
    Real.log_exp]

/-- Log-sum-exp identity `bernoulliNLL y z = -(y * z - log (exp z + 1))`. -/
theorem bernoulliNLL_eq_neg_sub_log_exp_add_one (y z : ℝ) :
    PaperLib.ProbabilityTheory.bernoulliNLL y z = -(y * z - Real.log (Real.exp z + 1)) := by
  rw [PaperLib.ProbabilityTheory.bernoulliNLL_eq_neg_mul_add_log_one_add_exp,
    add_comm 1 (Real.exp z)]
  ring

/-- Log-partition sum representation of `logisticLoss`:
`logisticLoss X y w = - ∑ i, (y i * ⟪w, X i⟫ - log (exp ⟪w, X i⟫ + 1))`. -/
theorem logisticLoss_eq_neg_sum_sub_log_exp_add_one {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss X y w =
      - ∑ i : Fin N, (y i * inner ℝ w (X i) - Real.log (Real.exp (inner ℝ w (X i)) + 1)) := by
  rw [logisticLoss_eq_sum_bernoulliNLL, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bernoulliNLL_eq_neg_sub_log_exp_add_one]

/-- Negating the feature vectors `X i ↦ -X i` expresses the negated-logit logistic loss
`- ∑ i, (y i * log (σ (-⟪w, X i⟫)) + (1 - y i) * log (1 - σ (-⟪w, X i⟫)))`. -/
theorem logisticLoss_neg_features {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss (fun i ↦ -X i) y w =
      - ∑ i : Fin N, (y i * Real.log (Real.sigmoid (-inner ℝ w (X i))) +
        (1 - y i) * Real.log (1 - Real.sigmoid (-inner ℝ w (X i)))) := by
  simp only [logisticLoss_apply, inner_neg_right]

end LogisticLoss

/-! ### Convexity, semistrict quasiconvexity, and level sets -/

section QuasiconvexityAndLevelSets

/-- Segment characterization of convexity of a real-valued function on a set `Ω`. -/
theorem convexOn_iff_forall_segment {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} {J : E → ℝ} :
    ConvexOn ℝ Ω J ↔ Convex ℝ Ω ∧
      ∀ ⦃w₁ w₂ : E⦄, w₁ ∈ Ω → w₂ ∈ Ω → ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ 1 →
        J (α • w₁ + (1 - α) • w₂) ≤ α * J w₁ + (1 - α) * J w₂ := by
  refine ⟨fun h ↦ ⟨h.1, fun w₁ w₂ hw₁ hw₂ α hα0 hα1 ↦ ?_⟩,
    fun ⟨hΩ, h⟩ ↦ ⟨hΩ, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩⟩
  · simpa only [smul_eq_mul] using h.2 hw₁ hw₂ hα0 (sub_nonneg.mpr hα1) (add_sub_cancel α 1)
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    simpa only [smul_eq_mul] using h hw₁ hw₂ ha (by linarith)

/-- A real-valued function `J` is concave on `Ω` if and only if `-J` is convex on `Ω`. -/
theorem concaveOn_iff_neg_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} {J : E → ℝ} :
    ConcaveOn ℝ Ω J ↔ ConvexOn ℝ Ω (-J) :=
  neg_convexOn_iff.symm

/-- A function `J : E → ℝ` is semistrictly quasiconvex on `Ω` (in the segment-endpoint sense) if
for all distinct `w₁, w₂ ∈ Ω` and `lam ∈ (0, 1)`, `J (lam • w₁ + (1 - lam) • w₂) ≥ J w₁` implies
`J w₂ ≥ J w₁`. -/
def IsSemiStrictlyQuasiconvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) (J : E → ℝ) : Prop :=
  ∀ ⦃w₁ w₂ : E⦄, w₁ ∈ Ω → w₂ ∈ Ω → w₁ ≠ w₂ → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
    J (lam • w₁ + (1 - lam) • w₂) ≥ J w₁ → J w₂ ≥ J w₁

/-- Definitional expansion of `IsSemiStrictlyQuasiconvexOn`. -/
theorem isSemiStrictlyQuasiconvexOn_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) (J : E → ℝ) :
    IsSemiStrictlyQuasiconvexOn Ω J ↔
      ∀ ⦃w₁ w₂ : E⦄, w₁ ∈ Ω → w₂ ∈ Ω → w₁ ≠ w₂ → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
        J (lam • w₁ + (1 - lam) • w₂) ≥ J w₁ → J w₂ ≥ J w₁ :=
  Iff.rfl

/-- A function `J : E → ℝ` is semistrictly quasiconcave on `Ω` when `-J` is semistrictly
quasiconvex on `Ω`. -/
def IsSemiStrictlyQuasiconcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) (J : E → ℝ) : Prop :=
  IsSemiStrictlyQuasiconvexOn Ω (-J)

/-- Definitional expansion of `IsSemiStrictlyQuasiconcaveOn`. -/
theorem isSemiStrictlyQuasiconcaveOn_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) (J : E → ℝ) :
    IsSemiStrictlyQuasiconcaveOn Ω J ↔ IsSemiStrictlyQuasiconvexOn Ω (-J) :=
  Iff.rfl

/-- Unfolded inequality characterization of `IsSemiStrictlyQuasiconcaveOn`. -/
theorem isSemiStrictlyQuasiconcaveOn_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) (J : E → ℝ) :
    IsSemiStrictlyQuasiconcaveOn Ω J ↔
      ∀ ⦃w₁ w₂ : E⦄, w₁ ∈ Ω → w₂ ∈ Ω → w₁ ≠ w₂ → ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
        J (lam • w₁ + (1 - lam) • w₂) ≤ J w₁ → J w₂ ≤ J w₁ := by
  simp only [IsSemiStrictlyQuasiconcaveOn, IsSemiStrictlyQuasiconvexOn, Pi.neg_apply, ge_iff_le,
    neg_le_neg_iff]

/-- The `α`-upper level set `{w ∈ Ω | α ≤ J w}` of `J` on `Ω`. -/
def upperLevelSet {E : Type*} (Ω : Set E) (J : E → ℝ) (α : ℝ) : Set E :=
  {w ∈ Ω | α ≤ J w}

/-- Definitional expansion of `upperLevelSet`. -/
theorem upperLevelSet_def {E : Type*} (Ω : Set E) (J : E → ℝ) (α : ℝ) :
    upperLevelSet Ω J α = {w ∈ Ω | α ≤ J w} :=
  rfl

@[simp, grind =]
theorem mem_upperLevelSet_iff {E : Type*} {Ω : Set E} {J : E → ℝ} {α : ℝ} {w : E} :
    w ∈ upperLevelSet Ω J α ↔ w ∈ Ω ∧ α ≤ J w :=
  Iff.rfl

/-- The `α`-lower level set `{w ∈ Ω | J w ≤ α}` of `J` on `Ω`. -/
def lowerLevelSet {E : Type*} (Ω : Set E) (J : E → ℝ) (α : ℝ) : Set E :=
  {w ∈ Ω | J w ≤ α}

/-- Definitional expansion of `lowerLevelSet`. -/
theorem lowerLevelSet_def {E : Type*} (Ω : Set E) (J : E → ℝ) (α : ℝ) :
    lowerLevelSet Ω J α = {w ∈ Ω | J w ≤ α} :=
  rfl

@[simp, grind =]
theorem mem_lowerLevelSet_iff {E : Type*} {Ω : Set E} {J : E → ℝ} {α : ℝ} {w : E} :
    w ∈ lowerLevelSet Ω J α ↔ w ∈ Ω ∧ J w ≤ α :=
  Iff.rfl

/-- Every lower level set of a convex function on `Ω` is convex. -/
theorem convex_lowerLevelSet_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} {J : E → ℝ} (hJ : ConvexOn ℝ Ω J) (α : ℝ) :
    Convex ℝ (lowerLevelSet Ω J α) :=
  hJ.convex_le α

/-- Every upper level set of a concave function on `Ω` is convex. -/
theorem convex_upperLevelSet_of_concaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} {J : E → ℝ} (hJ : ConcaveOn ℝ Ω J) (α : ℝ) :
    Convex ℝ (upperLevelSet Ω J α) :=
  hJ.convex_ge α

/-- On a convex subset `Ω` of a real topological vector space, every continuous semistrictly
quasiconvex function has convex lower level sets for all `α : ℝ`. -/
theorem quasiconvexOn_of_isSemiStrictlyQuasiconvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {Ω : Set E} {J : E → ℝ} (hΩ : Convex ℝ Ω) (hcont : ContinuousOn J Ω)
    (hss : IsSemiStrictlyQuasiconvexOn Ω J) :
    ∀ α : ℝ, Convex ℝ (lowerLevelSet Ω J α) := by
  intro α w₁ hw₁ w₂ hw₂ a b ha hb hab
  rcases hw₁ with ⟨hw₁Ω, hJw₁⟩
  rcases hw₂ with ⟨hw₂Ω, hJw₂⟩
  set z : E := a • w₁ + b • w₂
  have hzΩ : z ∈ Ω := hΩ hw₁Ω hw₂Ω ha hb hab
  refine ⟨hzΩ, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa [z] using hJw₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa [z] using hJw₁
  rcases eq_or_ne w₁ w₂ with rfl | hne
  · have hz_eq : z = w₁ := by
      simp only [z, ← add_smul, hab, one_smul]
    rw [hz_eq]
    exact hJw₁
  by_contra! hJz_gt
  let c : ℝ := (α + J z) / 2
  have hc_gt : α < c := by dsimp only [c]; linarith
  have hc_lt : c < J z := by dsimp only [c]; linarith
  let γ : ℝ → E := fun t ↦ (1 - t) • w₁ + t • z
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) Ω := fun t ht ↦
    hΩ hw₁Ω hzΩ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hJγ_cont : ContinuousOn (J ∘ γ) (Set.Icc (0 : ℝ) 1) :=
    hcont.comp hγ_cont.continuousOn hγ_maps
  have hγ0 : (J ∘ γ) 0 = J w₁ := by simp [γ]
  have hγ1 : (J ∘ γ) 1 = J z := by simp [γ]
  have hmem : c ∈ (J ∘ γ) '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc zero_le_one hJγ_cont
      ⟨by rw [hγ0]; linarith, by rw [hγ1]; linarith⟩
  obtain ⟨t₀, ht₀, hJt₀⟩ := hmem
  rw [Function.comp_apply] at hJt₀
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
    · rw [Function.comp_apply] at hγ0
      linarith
    · exact hpos
  have ht₀_lt : t₀ < 1 := by
    rcases eq_or_lt_of_le ht₀.2 with rfl | hlt
    · rw [Function.comp_apply] at hγ1
      linarith
    · exact hlt
  have ha_lt_one : a < 1 := by linarith
  set μ : ℝ := 1 - t₀ + t₀ * a
  have hμ_pos : 0 < μ := by
    have : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt
    positivity
  have ha_lt_μ : a < μ := by
    have hprod : 0 < (1 - t₀) * (1 - a) := mul_pos (sub_pos.mpr ht₀_lt) (sub_pos.mpr ha_lt_one)
    linarith [show μ - a = (1 - t₀) * (1 - a) by ring]
  set θ : ℝ := a / μ
  have hθ_pos : 0 < θ := div_pos ha_pos hμ_pos
  have hθ_lt : θ < 1 := (div_lt_one hμ_pos).mpr ha_lt_μ
  have hcomb : θ • γ t₀ + (1 - θ) • w₂ = z := by
    have hb_eq : b = 1 - a := by linarith
    have hγ_exp : γ t₀ = μ • w₁ + (t₀ * (1 - a)) • w₂ := by
      simp only [γ, z, hb_eq, μ, smul_add, smul_smul, add_smul, add_assoc]
    have hθμ : θ * μ = a := div_mul_cancel₀ a hμ_pos.ne'
    have hθ_rem : θ * (t₀ * (1 - a)) + (1 - θ) = 1 - a := by
      have hnum : a * (t₀ * (1 - a)) + (μ - a) = μ * (1 - a) := by
        simp only [μ]
        ring
      calc
        θ * (t₀ * (1 - a)) + (1 - θ)
            = (a * (t₀ * (1 - a)) + (μ - a)) / μ := by
              simp only [θ]
              field_simp [hμ_pos.ne']
        _ = (μ * (1 - a)) / μ := by rw [hnum]
        _ = 1 - a := mul_div_cancel_left₀ (1 - a) hμ_pos.ne'
    calc
      θ • γ t₀ + (1 - θ) • w₂
          = (θ * μ) • w₁ + (θ * (t₀ * (1 - a)) + (1 - θ)) • w₂ := by
            rw [hγ_exp, smul_add, smul_smul, smul_smul, add_smul, add_assoc]
      _ = a • w₁ + (1 - a) • w₂ := by rw [hθμ, hθ_rem]
      _ = z := by simp only [z, hb_eq]
  have hγt₀_ne : γ t₀ ≠ w₂ := by
    intro heq
    have : J (γ t₀) = J w₂ := congrArg J heq
    linarith
  have hJw₂_ge : J w₂ ≥ J (γ t₀) :=
    hss (hγ_maps ht₀) hw₂Ω hγt₀_ne hθ_pos hθ_lt (by rw [hcomb, hJt₀]; exact hc_lt.le)
  linarith

/-- Quasiconvexity of `J` on `Ω` is equivalent to convexity of all lower level sets
`lowerLevelSet Ω J α` (`α : ℝ`). -/
theorem quasiconvexOn_iff_forall_convex_lowerLevelSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Ω : Set E) (J : E → ℝ) :
    QuasiconvexOn ℝ Ω J ↔ ∀ α : ℝ, Convex ℝ (lowerLevelSet Ω J α) :=
  Iff.rfl

end QuasiconvexityAndLevelSets

/-! ### Semistrict quasiconcavity of power-product ratios -/

section RatioProdRpow

/-- Power-product ratio `(∏ i : Fin k, (Φ i x) ^ (a i)) / (Φ₀ x) ^ b`. -/
noncomputable def ratioProdRpow {E : Type*} (k : ℕ) (Φ₀ : E → ℝ) (Φ : Fin k → E → ℝ)
    (a : Fin k → ℝ) (b : ℝ) (x : E) : ℝ :=
  (∏ i : Fin k, (Φ i x) ^ (a i)) / (Φ₀ x) ^ b

/-- Definitional expansion of `ratioProdRpow`. -/
theorem ratioProdRpow_def {E : Type*} (k : ℕ) (Φ₀ : E → ℝ) (Φ : Fin k → E → ℝ)
    (a : Fin k → ℝ) (b : ℝ) (x : E) :
    ratioProdRpow k Φ₀ Φ a b x = (∏ i : Fin k, (Φ i x) ^ (a i)) / (Φ₀ x) ^ b :=
  rfl

@[simp, grind =]
theorem ratioProdRpow_apply {E : Type*} (k : ℕ) (Φ₀ : E → ℝ) (Φ : Fin k → E → ℝ)
    (a : Fin k → ℝ) (b : ℝ) (x : E) :
    ratioProdRpow k Φ₀ Φ a b x = (∏ i : Fin k, (Φ i x) ^ (a i)) / (Φ₀ x) ^ b :=
  rfl

private lemma convexOn_log_convexCombo_exp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.log (lam + (1 - lam) * Real.exp u)) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  let aff : ℝ →ᵃ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun u ↦ ![Real.log lam, Real.log (1 - lam) + u]
      linear :=
        { toFun := fun u ↦ ![0, u]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
      map_vadd' := fun p u ↦ by
        ext i
        fin_cases i <;> simp
        ring }
  have hlse :
      ConvexOn ℝ Set.univ (fun u : ℝ ↦ Finset.logSumExp Finset.univ (aff u)) := by
    have hcomp :=
      (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := Fin 2))).comp_affineMap aff
    simpa only [Set.preimage_univ, Function.comp_def] using hcomp
  refine hlse.congr fun u _ ↦ ?_
  dsimp only [aff, AffineMap.coe_mk]
  rw [Finset.logSumExp_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.exp_log hlam0, Real.exp_add, Real.exp_log h1lam]

private lemma strictMono_log_convexCombo_exp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    StrictMono (fun u : ℝ ↦ Real.log (lam + (1 - lam) * Real.exp u)) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  intro u v huv
  have hpos : 0 < lam + (1 - lam) * Real.exp u := by positivity
  refine Real.log_lt_log hpos ?_
  gcongr

private lemma mul_le_of_convexOn_zero {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0)
    {c : ℝ} (hc : 1 ≤ c) (x : ℝ) :
    c * g x ≤ g (c * x) := by
  have hc_pos : 0 < c := by linarith
  have ht0 : 0 ≤ 1 / c := by positivity
  have ht1 : 0 ≤ 1 - 1 / c := sub_nonneg.mpr ((div_le_one hc_pos).mpr hc)
  have hsum : 1 / c + (1 - 1 / c) = 1 := add_sub_cancel (1 / c) 1
  have hx : x = (1 / c) • (c * x) + (1 - 1 / c) • (0 : ℝ) := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp [hc_pos.ne']
  have hconv := hg.2 (Set.mem_univ (c * x)) (Set.mem_univ (0 : ℝ)) ht0 ht1 hsum
  rw [← hx, hg0] at hconv
  simp only [smul_eq_mul, mul_zero, add_zero] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hc_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul] at hmul

/-- A ratio `(∏ i : Fin k, (Φ i x) ^ (a i)) / (Φ₀ x) ^ b` of nonnegative concave functions
`Φ i` raised to positive powers `a i` over a positive convex function `Φ₀` raised to `b ≥ ∑ i, a i`
is semistrictly quasiconcave on `Ω`. -/
theorem isSemiStrictlyQuasiconcaveOn_ratioProdRpow {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} {k : ℕ} {Φ₀ : E → ℝ} {Φ : Fin k → E → ℝ} {a : Fin k → ℝ} {b : ℝ}
    (hΦ₀ : ConvexOn ℝ Ω Φ₀) (hΦ₀_pos : ∀ x ∈ Ω, 0 < Φ₀ x)
    (hΦ : ∀ i : Fin k, ConcaveOn ℝ Ω (Φ i)) (hΦ_nonneg : ∀ i : Fin k, ∀ x ∈ Ω, 0 ≤ Φ i x)
    (ha : ∀ i : Fin k, 0 < a i) (hab : ∑ i : Fin k, a i ≤ b) :
    IsSemiStrictlyQuasiconcaveOn Ω (ratioProdRpow k Φ₀ Φ a b) := by
  rw [isSemiStrictlyQuasiconcaveOn_iff]
  intro x y hx hy _ lam hlam0 hlam1 hFz
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hsum_lam : lam + (1 - lam) = 1 := add_sub_cancel lam 1
  set z : E := lam • x + (1 - lam) • y
  have hz : z ∈ Ω := hΦ₀.1 hx hy hlam0.le h1lam.le hsum_lam
  have hnonneg : ∀ w ∈ Ω, 0 ≤ ratioProdRpow k Φ₀ Φ a b w := fun w hw ↦
    div_nonneg
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hΦ_nonneg i w hw) _)
      (Real.rpow_pos_of_pos (hΦ₀_pos w hw) b).le
  by_cases hy_zero : ∃ i : Fin k, Φ i y = 0
  · obtain ⟨i₀, hi₀⟩ := hy_zero
    have hprod_zero : ∏ i : Fin k, (Φ i y) ^ (a i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, Real.zero_rpow (ha i₀).ne'])
    rw [ratioProdRpow_apply, hprod_zero, zero_div]
    exact hnonneg x hx
  push Not at hy_zero
  have hy_pos : ∀ i : Fin k, 0 < Φ i y := fun i ↦
    lt_of_le_of_ne (hΦ_nonneg i y hy) (Ne.symm (hy_zero i))
  by_cases hx_zero : ∃ i : Fin k, Φ i x = 0
  · obtain ⟨i₀, hi₀⟩ := hx_zero
    have hFx_zero : ratioProdRpow k Φ₀ Φ a b x = 0 := by
      rw [ratioProdRpow_apply,
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, Real.zero_rpow (ha i₀).ne']),
        zero_div]
    have hz_pos : ∀ i : Fin k, 0 < Φ i z := fun i ↦ by
      have hconc := (hΦ i).2 hx hy hlam0.le h1lam.le hsum_lam
      simp only [smul_eq_mul] at hconc
      have hterm1 : 0 ≤ lam * Φ i x := mul_nonneg hlam0.le (hΦ_nonneg i x hx)
      have hterm2 : 0 < (1 - lam) * Φ i y := mul_pos h1lam (hy_pos i)
      linarith
    have hFz_pos : 0 < ratioProdRpow k Φ₀ Φ a b z :=
      div_pos
        (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hz_pos i) _)
        (Real.rpow_pos_of_pos (hΦ₀_pos z hz) b)
    linarith
  push Not at hx_zero
  have hx_pos : ∀ i : Fin k, 0 < Φ i x := fun i ↦
    lt_of_le_of_ne (hΦ_nonneg i x hx) (Ne.symm (hx_zero i))
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [ratioProdRpow_apply, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
      at hFz hab ⊢
    rcases eq_or_lt_of_le hab with rfl | hb_pos
    · simp
    · have hΦ₀x := hΦ₀_pos x hx
      have hΦ₀y := hΦ₀_pos y hy
      have hΦ₀z := hΦ₀_pos z hz
      have hpow_le : (Φ₀ x) ^ b ≤ (Φ₀ z) ^ b :=
        (one_div_le_one_div (Real.rpow_pos_of_pos hΦ₀z b) (Real.rpow_pos_of_pos hΦ₀x b)).mp hFz
      have hbase_le : Φ₀ x ≤ Φ₀ z :=
        (Real.rpow_le_rpow_iff hΦ₀x.le hΦ₀z.le hb_pos).mp hpow_le
      have hconv := hΦ₀.2 hx hy hlam0.le h1lam.le hsum_lam
      simp only [smul_eq_mul] at hconv
      have hxy_le : Φ₀ x ≤ Φ₀ y := by nlinarith
      have hpow_xy : (Φ₀ x) ^ b ≤ (Φ₀ y) ^ b :=
        Real.rpow_le_rpow hΦ₀x.le hxy_le hb_pos.le
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hΦ₀x b) hpow_xy
  · set s : ℝ := ∑ i : Fin k, a i
    have hs_pos : 0 < s :=
      Finset.sum_pos (fun i _ ↦ ha i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩)
    have hb_pos : 0 < b := lt_of_lt_of_le hs_pos hab
    let u : Fin k → ℝ := fun i ↦ Real.log (Φ i y / Φ i x)
    let u₀ : ℝ := Real.log (Φ₀ y / Φ₀ x)
    let g : ℝ → ℝ := fun t ↦ Real.log (lam + (1 - lam) * Real.exp t)
    have h_exp_u : ∀ i : Fin k, Real.exp (u i) = Φ i y / Φ i x := fun i ↦
      Real.exp_log (div_pos (hy_pos i) (hx_pos i))
    have h_exp_u₀ : Real.exp u₀ = Φ₀ y / Φ₀ x :=
      Real.exp_log (div_pos (hΦ₀_pos y hy) (hΦ₀_pos x hx))
    have harg_pos : ∀ t : ℝ, 0 < lam + (1 - lam) * Real.exp t := fun t ↦ by positivity
    have hnum_ge :
        (∏ i : Fin k, (Φ i x) ^ (a i)) *
            ∏ i : Fin k, (lam + (1 - lam) * Real.exp (u i)) ^ (a i) ≤
          ∏ i : Fin k, (Φ i z) ^ (a i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀
        (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx_pos i).le _)
          (Real.rpow_nonneg (harg_pos (u i)).le _))
        fun i _ ↦ ?_
      rw [← Real.mul_rpow (hx_pos i).le (harg_pos (u i)).le]
      refine Real.rpow_le_rpow (mul_nonneg (hx_pos i).le (harg_pos (u i)).le) ?_ (ha i).le
      have hconc := (hΦ i).2 hx hy hlam0.le h1lam.le hsum_lam
      simp only [smul_eq_mul] at hconc
      have hlin :
          Φ i x * (lam + (1 - lam) * Real.exp (u i)) = lam * Φ i x + (1 - lam) * Φ i y := by
        rw [h_exp_u i]
        field_simp [(hx_pos i).ne']
      linarith
    have hden_le :
        (Φ₀ z) ^ b ≤ (Φ₀ x) ^ b * (lam + (1 - lam) * Real.exp u₀) ^ b := by
      rw [← Real.mul_rpow (hΦ₀_pos x hx).le (harg_pos u₀).le]
      refine Real.rpow_le_rpow (hΦ₀_pos z hz).le ?_ hb_pos.le
      have hconv := hΦ₀.2 hx hy hlam0.le h1lam.le hsum_lam
      simp only [smul_eq_mul] at hconv
      have hlin :
          Φ₀ x * (lam + (1 - lam) * Real.exp u₀) = lam * Φ₀ x + (1 - lam) * Φ₀ y := by
        rw [h_exp_u₀]
        field_simp [(hΦ₀_pos x hx).ne']
      linarith
    have hden_z_pos : 0 < (Φ₀ z) ^ b := Real.rpow_pos_of_pos (hΦ₀_pos z hz) b
    have hFx_pos : 0 < ratioProdRpow k Φ₀ Φ a b x :=
      div_pos
        (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx_pos i) _)
        (Real.rpow_pos_of_pos (hΦ₀_pos x hx) b)
    have hratio_le :
        ratioProdRpow k Φ₀ Φ a b x *
            ((∏ i : Fin k, (lam + (1 - lam) * Real.exp (u i)) ^ (a i)) /
              (lam + (1 - lam) * Real.exp u₀) ^ b) ≤
          ratioProdRpow k Φ₀ Φ a b z := by
      have h1 :
          ((∏ i : Fin k, (Φ i x) ^ (a i)) *
              ∏ i : Fin k, (lam + (1 - lam) * Real.exp (u i)) ^ (a i)) /
            ((Φ₀ x) ^ b * (lam + (1 - lam) * Real.exp u₀) ^ b) ≤
            (∏ i : Fin k, (Φ i z) ^ (a i)) / (Φ₀ z) ^ b :=
        div_le_div₀
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hΦ_nonneg i z hz) _)
          hnum_ge hden_z_pos hden_le
      simpa only [ratioProdRpow_apply, div_mul_div_comm] using h1
    have hprod_div_le :
        (∏ i : Fin k, (lam + (1 - lam) * Real.exp (u i)) ^ (a i)) /
            (lam + (1 - lam) * Real.exp u₀) ^ b ≤ 1 :=
      (mul_le_iff_le_one_right hFx_pos).mp (hratio_le.trans hFz)
    have hprod_le :
        ∏ i : Fin k, (lam + (1 - lam) * Real.exp (u i)) ^ (a i) ≤
          (lam + (1 - lam) * Real.exp u₀) ^ b :=
      (div_le_one (Real.rpow_pos_of_pos (harg_pos u₀) b)).mp hprod_div_le
    have hlog_le : ∑ i : Fin k, a i * g (u i) ≤ b * g u₀ := by
      have hlog := Real.log_le_log
        (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (harg_pos (u i)) _) hprod_le
      rw [Real.log_prod (fun i _ ↦ (Real.rpow_pos_of_pos (harg_pos (u i)) _).ne'),
        Real.log_rpow (harg_pos u₀)] at hlog
      simpa only [g, Real.log_rpow (harg_pos _)] using hlog
    have hg_conv : ConvexOn ℝ Set.univ g := convexOn_log_convexCombo_exp hlam0 hlam1
    have hg0 : g 0 = 0 := by simp [g]
    have hjensen : g (∑ i : Fin k, (a i / s) * u i) ≤ ∑ i : Fin k, (a i / s) * g (u i) := by
      simpa only [smul_eq_mul] using
        hg_conv.map_sum_le (fun i _ ↦ div_nonneg (ha i).le hs_pos.le)
          (by rw [← Finset.sum_div, div_self hs_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
    have hsum_div_eq : ∑ i : Fin k, (a i / s) * g (u i) = (∑ i : Fin k, a i * g (u i)) / s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum_u_eq : ∑ i : Fin k, (a i / s) * u i = (∑ i : Fin k, a i * u i) / s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have h1_le_bs : 1 ≤ b / s := (one_le_div hs_pos).mpr hab
    have hg_chain : g ((∑ i : Fin k, a i * u i) / s) ≤ g ((b / s) * u₀) := by
      calc
        g ((∑ i : Fin k, a i * u i) / s)
            = g (∑ i : Fin k, (a i / s) * u i) := by rw [hsum_u_eq]
        _ ≤ ∑ i : Fin k, (a i / s) * g (u i) := hjensen
        _ = (∑ i : Fin k, a i * g (u i)) / s := hsum_div_eq
        _ ≤ (b * g u₀) / s := div_le_div_of_nonneg_right hlog_le hs_pos.le
        _ = (b / s) * g u₀ := by ring
        _ ≤ g ((b / s) * u₀) := mul_le_of_convexOn_zero hg_conv hg0 h1_le_bs u₀
    have hu_le : (∑ i : Fin k, a i * u i) / s ≤ (b / s) * u₀ :=
      (strictMono_log_convexCombo_exp hlam0 hlam1).le_iff_le.mp hg_chain
    have hau_le : ∑ i : Fin k, a i * u i ≤ b * u₀ := by
      have hmul := mul_le_mul_of_nonneg_left hu_le hs_pos.le
      have hlhs : s * ((∑ i : Fin k, a i * u i) / s) = ∑ i : Fin k, a i * u i :=
        mul_div_cancel₀ _ hs_pos.ne'
      have hrhs : s * ((b / s) * u₀) = b * u₀ := by
        rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne']
      linarith
    have hexp_le : Real.exp (∑ i : Fin k, a i * u i) ≤ Real.exp (b * u₀) :=
      Real.exp_le_exp.mpr hau_le
    have hexp_lhs :
        Real.exp (∑ i : Fin k, a i * u i) =
          (∏ i : Fin k, (Φ i y) ^ (a i)) / (∏ i : Fin k, (Φ i x) ^ (a i)) := by
      rw [Real.exp_sum, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      calc
        Real.exp (a i * u i)
            = Real.exp (Real.log (Real.exp (u i)) * a i) := by rw [Real.log_exp, mul_comm]
        _ = (Real.exp (u i)) ^ (a i) := (Real.rpow_def_of_pos (Real.exp_pos (u i)) (a i)).symm
        _ = (Φ i y / Φ i x) ^ (a i) := by rw [h_exp_u i]
        _ = (Φ i y) ^ (a i) / (Φ i x) ^ (a i) := Real.div_rpow (hy_pos i).le (hx_pos i).le (a i)
    have hexp_rhs : Real.exp (b * u₀) = (Φ₀ y) ^ b / (Φ₀ x) ^ b := by
      calc
        Real.exp (b * u₀)
            = Real.exp (Real.log (Real.exp u₀) * b) := by rw [Real.log_exp, mul_comm]
        _ = (Real.exp u₀) ^ b := (Real.rpow_def_of_pos (Real.exp_pos u₀) b).symm
        _ = (Φ₀ y / Φ₀ x) ^ b := by rw [h_exp_u₀]
        _ = (Φ₀ y) ^ b / (Φ₀ x) ^ b := Real.div_rpow (hΦ₀_pos y hy).le (hΦ₀_pos x hx).le b
    rw [hexp_lhs, hexp_rhs] at hexp_le
    have hpx_pos : 0 < ∏ i : Fin k, (Φ i x) ^ (a i) :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx_pos i) _
    have hΦ₀x_b : 0 < (Φ₀ x) ^ b := Real.rpow_pos_of_pos (hΦ₀_pos x hx) b
    have hΦ₀y_b : 0 < (Φ₀ y) ^ b := Real.rpow_pos_of_pos (hΦ₀_pos y hy) b
    rw [ratioProdRpow_apply, ratioProdRpow_apply, div_le_div_iff₀ hΦ₀y_b hΦ₀x_b]
    have hcross := (div_le_div_iff₀ hpx_pos hΦ₀x_b).mp hexp_le
    linarith

end RatioProdRpow

/-! ### Quadratic forms and Hessian characterization of convexity -/

section QuadraticAndHessian

/-- The real quadratic form `wᵀ Q w` associated to a square matrix `Q : Matrix (Fin n) (Fin n) ℝ`
on `w : EuclideanSpace ℝ (Fin n)`. -/
def quadFormVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  w.ofLp ⬝ᵥ (Q *ᵥ w.ofLp)

/-- Definitional expansion of `quadFormVec`. -/
theorem quadFormVec_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    quadFormVec Q w = w.ofLp ⬝ᵥ (Q *ᵥ w.ofLp) :=
  rfl

@[simp, grind =]
theorem quadFormVec_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    quadFormVec Q w = w.ofLp ⬝ᵥ (Q *ᵥ w.ofLp) :=
  rfl

/-- A symmetric real matrix `Q` is positive semidefinite if and only if `0 ≤ quadFormVec Q w` for
all `w : EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_iff_forall_quadFormVec_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) :
    Q.PosSemidef ↔ ∀ w : EuclideanSpace ℝ (Fin n), 0 ≤ quadFormVec Q w := by
  have hHerm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ w ↦ ?_, fun h ↦ ⟨hHerm, fun x ↦ ?_⟩⟩
  · simpa only [quadFormVec_apply, star_trivial] using h w.ofLp
  · simpa only [quadFormVec_apply, star_trivial] using h (WithLp.toLp 2 x)

private lemma dotProduct_mulVec_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (u v : Fin n → ℝ) :
    u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]

/-- A symmetric real quadratic form `quadFormVec Q` is globally convex on `EuclideanSpace ℝ (Fin n)`
if and only if `Q` is positive semidefinite. -/
theorem convexOn_univ_quadFormVec_iff_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) :
    ConvexOn ℝ Set.univ (quadFormVec Q) ↔ Q.PosSemidef := by
  rw [posSemidef_iff_forall_quadFormVec_nonneg hQ]
  refine ⟨fun hconv w ↦ ?_, fun hpsd ↦ ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩⟩
  · have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
    have h0 : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • (-w) = 0 := by
      rw [smul_neg, add_neg_cancel]
    have hneg : quadFormVec Q (-w) = quadFormVec Q w := by
      simp only [quadFormVec_apply, WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg,
        neg_dotProduct, neg_neg]
    have h0_val : quadFormVec Q 0 = 0 := by simp [quadFormVec_apply]
    have h := hconv.2 (Set.mem_univ w) (Set.mem_univ (-w)) (by norm_num) (by norm_num) hhalf
    rw [h0, h0_val, hneg] at h
    simp only [smul_eq_mul] at h
    linarith
  · have hquad_id :
        a * quadFormVec Q u + b * quadFormVec Q v - quadFormVec Q (a • u + b • v) =
          a * b * quadFormVec Q (u - v) := by
      have hsym := dotProduct_mulVec_symm hQ u.ofLp v.ofLp
      have hcomb :
          quadFormVec Q (a • u + b • v) =
            a ^ 2 * quadFormVec Q u + 2 * a * b * (u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) +
              b ^ 2 * quadFormVec Q v := by
        simp only [quadFormVec_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
        ring
      have hdiff :
          quadFormVec Q (u - v) =
            quadFormVec Q u - 2 * (u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) + quadFormVec Q v := by
        simp only [quadFormVec_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub,
          sub_dotProduct, hsym]
        ring
      rw [hcomb, hdiff]
      calc
        a * quadFormVec Q u + b * quadFormVec Q v -
            (a ^ 2 * quadFormVec Q u + 2 * a * b * (u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) +
              b ^ 2 * quadFormVec Q v)
            = a * (a + b) * quadFormVec Q u + b * (a + b) * quadFormVec Q v -
                (a ^ 2 * quadFormVec Q u + 2 * a * b * (u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) +
                  b ^ 2 * quadFormVec Q v) := by rw [hab, mul_one, mul_one]
        _ = a * b * (quadFormVec Q u - 2 * (u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) + quadFormVec Q v) := by
              ring
    have hnonneg : 0 ≤ a * b * quadFormVec Q (u - v) :=
      mul_nonneg (mul_nonneg ha hb) (hpsd (u - v))
    simp only [smul_eq_mul]
    linarith

/-- The Hessian matrix of second partial derivatives of `J : EuclideanSpace ℝ (Fin n) → ℝ` at `w`,
defined via the second Fréchet derivative on standard basis vectors. -/
noncomputable def hessianMatrix {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ J) w (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional expansion of `hessianMatrix`. -/
theorem hessianMatrix_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix J w =
      fun i j ↦ fderiv ℝ (fderiv ℝ J) w (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

@[simp, grind =]
theorem hessianMatrix_apply {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix J w i j =
      fderiv ℝ (fderiv ℝ J) w (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- For any `C²` function `J : EuclideanSpace ℝ (Fin n) → ℝ`, `hessianMatrix J w` is symmetric. -/
theorem isSymm_hessianMatrix {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : ContDiff ℝ 2 J) (w : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix J w).IsSymm := by
  ext i j
  exact (hJ.contDiffAt.isSymmSndFDerivAt (by simp) _ _).symm

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := by
  ext k
  simp [Pi.single_apply]

/-- The quadratic form `quadFormVec (hessianMatrix J w) v` equals the second Fréchet derivative
`fderiv ℝ (fderiv ℝ J) w v v`. -/
theorem quadFormVec_hessianMatrix_eq {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (w v : EuclideanSpace ℝ (Fin n)) :
    quadFormVec (hessianMatrix J w) v = fderiv ℝ (fderiv ℝ J) w v v := by
  let B := fderiv ℝ (fderiv ℝ J) w
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := euclideanSpace_eq_sum_single v
  have h1 :
      quadFormVec (hessianMatrix J w) v =
        ∑ i : Fin n, ∑ j : Fin n,
          v i * (v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    rw [quadFormVec_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hessianMatrix_apply]
    dsimp only [B]
    ring
  have h2 :
      B (∑ i : Fin n, v i • EuclideanSpace.single i 1)
          (∑ j : Fin n, v j • EuclideanSpace.single j 1) =
        ∑ i : Fin n, ∑ j : Fin n,
          v i * (v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    rw [map_sum]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, ← h2]
  conv_rhs =>
    change B v v
    rw [hv]

private lemma hasDerivAt_line_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → ℝ} {w v : E} {t : ℝ} (hJ : DifferentiableAt ℝ J (w + t • v)) :
    HasDerivAt (fun s : ℝ ↦ J (w + s • v)) (fderiv ℝ J (w + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ w + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add w
  exact hJ.hasFDerivAt.comp_hasDerivAt t hline

private lemma hasDerivAt_line_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → ℝ} {w v : E} {t : ℝ} (hJ' : DifferentiableAt ℝ (fderiv ℝ J) (w + t • v)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ J (w + s • v) v)
      (fderiv ℝ (fderiv ℝ J) (w + t • v) v v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ w + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add w
  have hdf : HasDerivAt (fun s : ℝ ↦ fderiv ℝ J (w + s • v))
      (fderiv ℝ (fderiv ℝ J) (w + t • v) v) t :=
    hJ'.hasFDerivAt.comp_hasDerivAt t hline
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hdf

/-- A `C²` function `J : EuclideanSpace ℝ (Fin n) → ℝ` is globally convex on `Set.univ` if and
only if its Hessian matrix `hessianMatrix J w` is positive semidefinite at every `w`. -/
theorem convexOn_univ_iff_forall_posSemidef_hessianMatrix {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : ContDiff ℝ 2 J) :
    ConvexOn ℝ Set.univ J ↔ ∀ w : EuclideanSpace ℝ (Fin n), (hessianMatrix J w).PosSemidef := by
  have hJ_diff : Differentiable ℝ J := hJ.differentiable (by simp)
  have hJ'_diff : Differentiable ℝ (fderiv ℝ J) :=
    (hJ.fderiv_right le_rfl).differentiable one_ne_zero
  have hiff : ∀ w, (hessianMatrix J w).PosSemidef ↔
      ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ J) w v v := fun w ↦ by
    rw [posSemidef_iff_forall_quadFormVec_nonneg (isSymm_hessianMatrix hJ w)]
    simp only [quadFormVec_hessianMatrix_eq]
  simp_rw [hiff]
  refine ⟨fun hconv w v ↦ ?_, fun hpsd ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · let φ : ℝ → ℝ := fun t ↦ J (w + t • v)
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
      have hvec : w + (a • t₁ + b • t₂) • v = a • (w + t₁ • v) + b • (w + t₂ • v) := by
        simp only [smul_eq_mul, add_smul, mul_smul, smul_add]
        calc
          w + (a • (t₁ • v) + b • (t₂ • v))
              = (a + b) • w + (a • (t₁ • v) + b • (t₂ • v)) := by rw [hab, one_smul]
          _ = (a • w + a • (t₁ • v)) + (b • w + b • (t₂ • v)) := by
                rw [add_smul]
                abel
      change J (w + (a • t₁ + b • t₂) • v) ≤ a • J (w + t₁ • v) + b • J (w + t₂ • v)
      rw [hvec]
      exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hφ₁ : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ J (w + t • v) v) t := fun t ↦
      hasDerivAt_line_eval (hJ_diff (w + t • v))
    have hmono : Monotone (deriv φ) :=
      monotoneOn_univ.mp (hφ_conv.monotoneOn_deriv fun t _ ↦ (hφ₁ t).differentiableAt)
    have hderiv_eq : deriv φ = fun t : ℝ ↦ fderiv ℝ J (w + t • v) v :=
      funext fun t ↦ (hφ₁ t).deriv
    have hφ₂ : HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ J) w v v) 0 := by
      rw [hderiv_eq]
      simpa only [zero_smul, add_zero] using hasDerivAt_line_fderiv (hJ'_diff (w + (0 : ℝ) • v))
    have h0 := hmono.deriv_nonneg (x := 0)
    rwa [hφ₂.deriv] at h0
  · let φ : ℝ → ℝ := fun t ↦ J (y + t • (x - y))
    have hφ₁ : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ J (y + t • (x - y)) (x - y)) t := fun t ↦
      hasDerivAt_line_eval (hJ_diff (y + t • (x - y)))
    have hderiv_eq : deriv φ = fun t : ℝ ↦ fderiv ℝ J (y + t • (x - y)) (x - y) :=
      funext fun t ↦ (hφ₁ t).deriv
    have hφ₂ : ∀ t : ℝ,
        HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ J) (y + t • (x - y)) (x - y) (x - y)) t :=
      fun t ↦ by
        rw [hderiv_eq]
        exact hasDerivAt_line_fderiv (hJ'_diff (y + t • (x - y)))
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine convexOn_univ_of_deriv2_nonneg (fun t ↦ (hφ₁ t).differentiableAt)
        (fun t ↦ (hφ₂ t).differentiableAt) fun t ↦ ?_
      change 0 ≤ deriv (deriv φ) t
      rw [(hφ₂ t).deriv]
      exact hpsd (y + t • (x - y)) (x - y)
    have h10 := hφ_conv.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) ha hb hab
    have hcomb_t : a • (1 : ℝ) + b • (0 : ℝ) = a := by simp
    have hvec : y + a • (x - y) = a • x + b • y := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq, smul_sub, sub_smul, one_smul]
      abel
    have hφ1 : φ 1 = J x := by simp [φ]
    have hφ0 : φ 0 = J y := by simp [φ]
    change φ (a • (1 : ℝ) + b • (0 : ℝ)) ≤ a • φ 1 + b • φ 0 at h10
    rw [hcomb_t, hφ1, hφ0] at h10
    simpa only [φ, hvec] using h10

end QuadraticAndHessian

/-! ### Combinations, monotone compositions, and logistic loss convexity -/

section CompositionAndLogisticConvexity

/-- A nonnegative linear combination `w ↦ c₁ * J w + c₂ * G w` of two convex functions `J` and `G`
on `Ω` is convex on `Ω`. -/
theorem convexOn_nonneg_linear_comb {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} {J G : E → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hJ : ConvexOn ℝ Ω J) (hG : ConvexOn ℝ Ω G) :
    ConvexOn ℝ Ω (fun w ↦ c₁ * J w + c₂ * G w) :=
  (hJ.smul hc₁).add (hG.smul hc₂)

/-- A finite nonnegative linear combination `w ↦ ∑ i ∈ s, c i * f i w` of convex functions on a
convex set `Ω` is convex on `Ω`. -/
theorem convexOn_sum_nonneg_linear_comb {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) (s : Finset ι) {c : ι → ℝ} {f : ι → E → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf : ∀ i ∈ s, ConvexOn ℝ Ω (f i)) :
    ConvexOn ℝ Ω (fun w ↦ ∑ i ∈ s, c i * f i w) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) hΩ
  | insert i t hi ih =>
    have heq : (fun w ↦ ∑ j ∈ insert i t, c j * f j w) =
        fun w ↦ c i * f i w + ∑ j ∈ t, c j * f j w := by
      ext w
      exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).smul (hc i (Finset.mem_insert_self i t)) |>.add
      (ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Composition `v ∘ l` of a globally convex, coordinatewise non-decreasing function
`v : EuclideanSpace ℝ (Fin k) → ℝ` with a coordinatewise convex map
`l : E → EuclideanSpace ℝ (Fin k)` on a convex set `Ω` is convex on `Ω`. -/
theorem convexOn_comp_of_monotone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {k : ℕ}
    {v : EuclideanSpace ℝ (Fin k) → ℝ} (hv_conv : ConvexOn ℝ Set.univ v)
    (hv_mono : ∀ x y : EuclideanSpace ℝ (Fin k), (∀ j : Fin k, x j ≤ y j) → v x ≤ v y)
    {l : E → EuclideanSpace ℝ (Fin k)} (hl : ∀ j : Fin k, ConvexOn ℝ Ω (fun x ↦ l x j)) :
    ConvexOn ℝ Ω (v ∘ l) := by
  refine ⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcoord : ∀ j : Fin k, l (a • x + b • y) j ≤ (a • l x + b • l y) j := fun j ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (hl j).2 hx hy ha hb hab
  calc
    (v ∘ l) (a • x + b • y) = v (l (a • x + b • y)) := rfl
    _ ≤ v (a • l x + b • l y) := hv_mono _ _ hcoord
    _ ≤ a • v (l x) + b • v (l y) :=
      hv_conv.2 (Set.mem_univ (l x)) (Set.mem_univ (l y)) ha hb hab

/-- Scalar version of convex-monotone composition: if `v : ℝ → ℝ` is globally convex and
monotone, and `l : E → ℝ` is convex on `Ω`, then `v ∘ l` is convex on `Ω`. -/
theorem convexOn_comp_of_monotone_real {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} {v : ℝ → ℝ} (hv_conv : ConvexOn ℝ Set.univ v) (hv_mono : Monotone v)
    {l : E → ℝ} (hl : ConvexOn ℝ Ω l) :
    ConvexOn ℝ Ω (v ∘ l) := by
  refine ⟨hl.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc
    (v ∘ l) (a • x + b • y) = v (l (a • x + b • y)) := rfl
    _ ≤ v (a • l x + b • l y) := hv_mono (hl.2 hx hy ha hb hab)
    _ ≤ a • v (l x) + b • v (l y) :=
      hv_conv.2 (Set.mem_univ (l x)) (Set.mem_univ (l y)) ha hb hab

/-- Single-sample positive-class logistic loss `w ↦ - log (σ ⟪w, x⟫)`. -/
noncomputable def logisticTerm {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  - Real.log (Real.sigmoid (inner ℝ w x))

/-- Definitional expansion of `logisticTerm`. -/
theorem logisticTerm_def {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    logisticTerm x w = - Real.log (Real.sigmoid (inner ℝ w x)) :=
  rfl

@[simp, grind =]
theorem logisticTerm_apply {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    logisticTerm x w = - Real.log (Real.sigmoid (inner ℝ w x)) :=
  rfl

/-- Log-partition formula `logisticTerm x w = log (1 + exp (-⟪w, x⟫))`. -/
theorem logisticTerm_eq_log_one_add_exp {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    logisticTerm x w = Real.log (1 + Real.exp (-inner ℝ w x)) :=
  neg_log_sigmoid (inner ℝ w x)

/-- Single-sample negative-class logistic loss `w ↦ - log (1 - σ ⟪w, x⟫)`. -/
noncomputable def logisticTermCompl {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  - Real.log (1 - Real.sigmoid (inner ℝ w x))

/-- Definitional expansion of `logisticTermCompl`. -/
theorem logisticTermCompl_def {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    logisticTermCompl x w = - Real.log (1 - Real.sigmoid (inner ℝ w x)) :=
  rfl

@[simp, grind =]
theorem logisticTermCompl_apply {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    logisticTermCompl x w = - Real.log (1 - Real.sigmoid (inner ℝ w x)) :=
  rfl

/-- Log-partition formula `logisticTermCompl x w = ⟪w, x⟫ + log (1 + exp (-⟪w, x⟫))`. -/
theorem logisticTermCompl_eq_inner_add_log_one_add_exp {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    logisticTermCompl x w = inner ℝ w x + Real.log (1 + Real.exp (-inner ℝ w x)) :=
  neg_log_one_sub_sigmoid (inner ℝ w x)

/-- `logisticTerm x` is `C²` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_logisticTerm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (logisticTerm x) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ x
  have heq : logisticTerm x = fun w ↦ Real.log (1 + Real.exp (-L w)) := by
    ext w
    rw [logisticTerm_eq_log_one_add_exp, innerSL_apply_apply, real_inner_comm]
  rw [heq]
  exact (contDiff_const.add L.contDiff.neg.exp).log fun w ↦
    (by positivity : 0 < 1 + Real.exp (-L w)).ne'

/-- `logisticTermCompl x` is `C²` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_logisticTermCompl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (logisticTermCompl x) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ x
  have heq : logisticTermCompl x = fun w ↦ L w + logisticTerm x w := by
    ext w
    rw [logisticTermCompl_eq_inner_add_log_one_add_exp, logisticTerm_eq_log_one_add_exp,
      innerSL_apply_apply, real_inner_comm]
  rw [heq]
  exact L.contDiff.add (contDiff_logisticTerm x)

private lemma hasDerivAt_neg_log_sigmoid (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) (Real.sigmoid z - 1) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) z := hasDerivAt_neg z
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)))
      (Real.sigmoid (-z) * (-1)) z :=
    (Real.hasDerivAt_log_one_add_exp (-z)).comp z h1
  rw [Real.sigmoid_neg] at hcomp
  convert hcomp using 1
  ring

private lemma fderiv_logisticTerm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (logisticTerm x) =
      fun w ↦ (Real.sigmoid (inner ℝ w x) - 1) • innerSL ℝ x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ x
  have heq : logisticTerm x = (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) ∘ L := by
    ext w
    rw [logisticTerm_eq_log_one_add_exp, Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  ext w v
  have hdf : HasFDerivAt (logisticTerm x) ((Real.sigmoid (L w) - 1) • L) w := by
    rw [heq]
    exact (hasDerivAt_neg_log_sigmoid (L w)).comp_hasFDerivAt w L.hasFDerivAt
  rw [hdf.fderiv, smul_apply, smul_apply, innerSL_apply_apply, real_inner_comm]

/-- Second Fréchet derivative quadratic form of `logisticTerm x`:
`fderiv ℝ (fderiv ℝ (logisticTerm x)) w v v = σ ⟪w, x⟫ * (1 - σ ⟪w, x⟫) * ⟪x, v⟫ ^ 2`. -/
theorem fderiv_fderiv_logisticTerm_apply {d : ℕ} (x w v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (logisticTerm x)) w v v =
      Real.sigmoid (inner ℝ w x) * (1 - Real.sigmoid (inner ℝ w x)) * (inner ℝ x v) ^ 2 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ x
  have hLw : L w = inner ℝ w x := by
    rw [innerSL_apply_apply, real_inner_comm]
  have hf1 : fderiv ℝ (logisticTerm x) = fun u ↦ (Real.sigmoid (L u) - 1) • L := by
    rw [fderiv_logisticTerm x]
    ext u z
    simp only [L, innerSL_apply_apply, real_inner_comm]
  have hscalar : HasDerivAt (fun t : ℝ ↦ Real.sigmoid t - 1)
      (Real.sigmoid (L w) * (1 - Real.sigmoid (L w))) (L w) :=
    (Real.hasDerivAt_sigmoid (L w)).sub_const 1
  have hcomp : HasFDerivAt ((fun t : ℝ ↦ Real.sigmoid t - 1) ∘ L)
      ((Real.sigmoid (L w) * (1 - Real.sigmoid (L w))) • L) w :=
    hscalar.comp_hasFDerivAt w L.hasFDerivAt
  have hdf2 : HasFDerivAt (fderiv ℝ (logisticTerm x))
      (((Real.sigmoid (L w) * (1 - Real.sigmoid (L w))) • L).smulRight L) w := by
    rw [hf1]
    exact hcomp.smul_const L
  rw [hdf2.fderiv, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, hLw, innerSL_apply_apply]
  ring

/-- Nonnegativity of the second Fréchet derivative quadratic form of `logisticTerm x`. -/
theorem fderiv_fderiv_logisticTerm_nonneg {d : ℕ} (x w v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fderiv ℝ (fderiv ℝ (logisticTerm x)) w v v := by
  rw [fderiv_fderiv_logisticTerm_apply]
  exact mul_nonneg
    (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _)))
    (sq_nonneg _)

/-- Second Fréchet derivative quadratic form of `logisticTermCompl x`:
`fderiv ℝ (fderiv ℝ (logisticTermCompl x)) w v v = σ ⟪w, x⟫ * (1 - σ ⟪w, x⟫) * ⟪x, v⟫ ^ 2`. -/
theorem fderiv_fderiv_logisticTermCompl_apply {d : ℕ} (x w v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (logisticTermCompl x)) w v v =
      Real.sigmoid (inner ℝ w x) * (1 - Real.sigmoid (inner ℝ w x)) * (inner ℝ x v) ^ 2 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ x
  have hdiff_term : Differentiable ℝ (logisticTerm x) :=
    (contDiff_logisticTerm x).differentiable (by simp)
  have hf1 : fderiv ℝ (logisticTermCompl x) = fun u ↦ L + fderiv ℝ (logisticTerm x) u := by
    ext u z
    have heq : logisticTermCompl x = (L : EuclideanSpace ℝ (Fin d) → ℝ) + logisticTerm x := by
      ext y
      rw [Pi.add_apply, logisticTermCompl_eq_inner_add_log_one_add_exp,
        logisticTerm_eq_log_one_add_exp, innerSL_apply_apply, real_inner_comm]
    rw [heq, fderiv_add L.differentiableAt (hdiff_term u), L.fderiv]
  have hdf1_term : DifferentiableAt ℝ (fderiv ℝ (logisticTerm x)) w :=
    ((contDiff_logisticTerm x).fderiv_right le_rfl).differentiable one_ne_zero w
  have hf2 :
      fderiv ℝ (fderiv ℝ (logisticTermCompl x)) w = fderiv ℝ (fderiv ℝ (logisticTerm x)) w := by
    have hsum : HasFDerivAt (fun u ↦ L + fderiv ℝ (logisticTerm x) u)
        ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) +
          fderiv ℝ (fderiv ℝ (logisticTerm x)) w) w :=
      (hasFDerivAt_const L w).add hdf1_term.hasFDerivAt
    rw [hf1, hsum.fderiv, zero_add]
  rw [hf2, fderiv_fderiv_logisticTerm_apply]

/-- Nonnegativity of the second Fréchet derivative quadratic form of `logisticTermCompl x`. -/
theorem fderiv_fderiv_logisticTermCompl_nonneg {d : ℕ} (x w v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fderiv ℝ (fderiv ℝ (logisticTermCompl x)) w v v := by
  rw [fderiv_fderiv_logisticTermCompl_apply]
  exact mul_nonneg
    (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _)))
    (sq_nonneg _)

/-- Positive semidefiniteness of the Hessian matrix of `logisticTerm x` at every weight `w`. -/
theorem posSemidef_hessianMatrix_logisticTerm {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix (logisticTerm x) w).PosSemidef := by
  rw [posSemidef_iff_forall_quadFormVec_nonneg (isSymm_hessianMatrix (contDiff_logisticTerm x) w)]
  intro v
  rw [quadFormVec_hessianMatrix_eq]
  exact fderiv_fderiv_logisticTerm_nonneg x w v

/-- Positive semidefiniteness of the Hessian matrix of `logisticTermCompl x` at every weight `w`. -/
theorem posSemidef_hessianMatrix_logisticTermCompl {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix (logisticTermCompl x) w).PosSemidef := by
  rw [posSemidef_iff_forall_quadFormVec_nonneg
    (isSymm_hessianMatrix (contDiff_logisticTermCompl x) w)]
  intro v
  rw [quadFormVec_hessianMatrix_eq]
  exact fderiv_fderiv_logisticTermCompl_nonneg x w v

/-- Global convexity of `logisticTerm x` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_univ_logisticTerm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (logisticTerm x) :=
  (convexOn_univ_iff_forall_posSemidef_hessianMatrix (contDiff_logisticTerm x)).mpr
    (posSemidef_hessianMatrix_logisticTerm x)

/-- Global convexity of `logisticTermCompl x` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_univ_logisticTermCompl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (logisticTermCompl x) :=
  (convexOn_univ_iff_forall_posSemidef_hessianMatrix (contDiff_logisticTermCompl x)).mpr
    (posSemidef_hessianMatrix_logisticTermCompl x)

/-- Global convexity of the logistic sigmoid loss `logisticLoss X y` on `EuclideanSpace ℝ (Fin d)`
when all response labels `y i` lie in `[0, 1]`. -/
theorem convexOn_univ_logisticLoss {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    {y : Fin N → ℝ} (hy : ∀ i : Fin N, y i ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (logisticLoss X y) := by
  have heq : logisticLoss X y = fun w ↦
      ∑ i : Fin N, (y i * logisticTerm (X i) w + (1 - y i) * logisticTermCompl (X i) w) := by
    ext w
    rw [logisticLoss_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [logisticTerm_apply, logisticTermCompl_apply]
    ring
  rw [heq]
  have h1 : ConvexOn ℝ Set.univ (fun w ↦ ∑ i : Fin N, (1 : ℝ) *
      (y i * logisticTerm (X i) w + (1 - y i) * logisticTermCompl (X i) w)) := by
    refine convexOn_sum_nonneg_linear_comb convex_univ Finset.univ (fun _ _ ↦ zero_le_one) ?_
    intro i _
    exact convexOn_nonneg_linear_comb (hy i).1 (sub_nonneg.mpr (hy i).2)
      (convexOn_univ_logisticTerm (X i)) (convexOn_univ_logisticTermCompl (X i))
  simpa only [one_mul] using h1

/-- Global convexity of `logisticLoss X y` on `EuclideanSpace ℝ (Fin d)` for arbitrary real-valued
labels `y : Fin N → ℝ`. -/
theorem convexOn_univ_logisticLoss_real {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (logisticLoss X y) := by
  have heq : logisticLoss X y =
      fun w ↦ ∑ i : Fin N,
        (1 : ℝ) * PaperLib.ProbabilityTheory.bernoulliNLL (y i) (inner ℝ (X i) w) := by
    ext w
    rw [logisticLoss_eq_sum_bernoulliNLL]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_mul, real_inner_comm]
  rw [heq]
  exact convexOn_sum_nonneg_linear_comb convex_univ Finset.univ (fun _ _ ↦ zero_le_one)
    fun i _ ↦ PaperLib.ProbabilityTheory.convexOn_univ_bernoulliNLL_inner (y i) (X i)

end CompositionAndLogisticConvexity

end Papers.arxiv_2401_08488

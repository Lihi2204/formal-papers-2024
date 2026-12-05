module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Thomas B. Schön, Dave
   Zachariah, Francis Bach, "Efficient Optimization Algorithms for Linear Adversarial Training",
   arXiv:2410.12677 (v1), https://arxiv.org/abs/2410.12677. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2410_12677.AdversarialReformulation
public import Papers.arxiv_2410_12677.Defs
public import Papers.arxiv_2410_12677.Projection
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Classification Reformulation, FGSM Optimality, and Optimization Algorithms

Formalization of Section 3 and Appendix B (Sections B.2 and B.3) of *Efficient Optimization
Algorithms for Linear Adversarial Training* (`arXiv:2410.12677v1`), covering the smooth
constrained extended formulation for adversarial binary classification, closed-form FGSM
inner-maximization optimality, and the projected gradient, accelerated projected gradient (FISTA),
backtracking line search, projected SGD, and projected SAGA algorithms.

## Main declarations

* `liftToClassifCone`, `liftToClassifCone_mem`, `classifObj_liftToClassifCone`,
  `advClassifObj_le_classifObj_of_mem`, `isMinOn_advClassifObj_iff_classifObj`,
  `isMinOn_advClassifObj_fst_of_isMinOn_classifObj`,
  `isMinOn_advEmpiricalRisk_margin_iff_classifObj`: exact equivalence between min-max margin
  classification and constrained minimization of `classifObj` over `classifCone`
  (`\label{thm:advtrain-classif-closeform}`).
* `convexOn_classifObj`, `hasFDerivAt_classifObj`, `avg_sq_inner_le_eigenvalues₀_mul_norm_sq`,
  `hasLipschitzGrad_classifObj`, `hasLipschitzGrad_classifObj_of_sq_le`,
  `hasLipschitzGrad_classifObj_logistic`: joint convexity, Fréchet differentiability, and
  coordinate-free `HasLipschitzGrad` smoothness bounds (`2 * M * max lamMax (ρ ^ 2)` for general
  `M`-smooth `h`, reducing to `(1 / 2) * lamMax` for `(1 / 4)`-smooth `logisticLoss`).
* `fgsmPerturb`, `hasFDerivAt_marginSampleLoss`, `advSampleLoss_linf_attained_neg_sign`,
  `fgsmPerturb_eq_neg_sign`, `fgsmPerturb_attains_advSampleLoss`,
  `fgsmPerturb_logistic_attains_advSampleLoss`: closed-form FGSM attack optimality under
  $\ell_\infty$ perturbations (`\label{thm:fgsm}`).
* `proximalMap_erealIndicator_eq_convexProj`, `pgdStep`, `pgdIter`, `pgdIter_eq_proxGradIter`,
  `classifObj_pgdIter_sub_le`, `apgdIter`, `apgdExtrap`, `apgdIter_succ`, `apgdExtrap_succ`,
  `classifObj_apgdIter_sub_le`: proximal-to-projection bridge and `O(L / k)` / `O(L / k ^ 2)`
  convergence rates for projected GD (`\label{alg:pgd}`) and accelerated projected GD
  (`\label{alg:apgd}`).
* `quadApprox`, `classifObj_le_quadApprox_of_le_inv`, `exists_backtrack_accept`,
  `classifObj_backtrack_decrease`: finite acceptance and sufficient decrease of Beck–Teboulle
  backtracking line search (`\label{alg:pgd-with-ls}`).
* `sampleClassifObj`, `sampleClassifGrad`, `classifObj_eq_avg_sampleClassifObj`,
  `classifGrad_eq_avg_sampleClassifGrad`, `psgdStep`, `sagaGradEstimate`, `sagaUpdateTable`,
  `sagaUpdateAvg`, `sagaStep`, `sagaAvg_invariant`, `sagaGradEstimate_unbiased`,
  `sagaGradEstimate_zero_variance_at_table`: per-sample decompositions, projected SGD
  (`\label{alg:psgd}`), and variance-reduced projected SAGA (`\label{alg:psaga}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.12677v1`), Section 3.1
(`\label{thm:advtrain-classif-closeform}`, `\label{alg:pgd}`), Section 3.3
(`\label{sec:improvements}`), Section 3.4 (`\label{sec:deep-learning-comparison}`), Appendix B.2
(`\label{thm:fgsm}`), and Appendix B.3 (`\label{alg:pgd-with-ls}`, `\label{alg:psgd}`,
`\label{alg:apgd}`, `\label{alg:psaga}`).

* In Proposition `\label{thm:advtrain-classif-closeform}` (`main.tex:213-221`), the text states
  `L ≤ (1 / 2) * lamMax` for arbitrary `1`-smooth `h` when `ρ ^ 2 ≤ lamMax`, while the proof
  (`main.tex:250-262`) implicitly uses the `(1 / 4)`-smoothness of `logisticLoss`. For general
  `M`-smooth `h`, the tight upper bound is `2 * M * max lamMax (ρ ^ 2)` (hence `2 * M * lamMax`
  when `ρ ^ 2 ≤ lamMax`, and `(1 / 2) * lamMax` when `M = 1 / 4` as for `logisticLoss`).
* In Proposition `\label{thm:fgsm}` (`main.tex:1120-1130`), FGSM uses `sign(h'(y_i x_iᵀ β) y_i β)`.
  If `h'(y_i x_iᵀ β) = 0`, then `sign(0) = 0` yields the zero perturbation rather than
  `-δ y_i sign(β)`; strict negativity `h'(y_i x_iᵀ β) < 0` (which holds everywhere for
  `logisticLoss`) ensures exact attainment.
-/

public section

noncomputable section

open Finset PaperLib Set
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2410_12677

/-! ### Per-Sample Classification Objective and Gradient -/

section SampleDecomp

variable {n p : ℕ}

/-- Per-sample augmented classification loss `h (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd)`. -/
def sampleClassifObj (ρ : ℝ) (h : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (i : Fin n) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) : ℝ :=
  h (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd)

/-- Definitional formula for `sampleClassifObj`. -/
lemma sampleClassifObj_def (ρ : ℝ) (h : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (i : Fin n) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    sampleClassifObj ρ h x y i w = h (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) := by rw [sampleClassifObj]

/-- Per-sample gradient of `sampleClassifObj` in `WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)`. -/
def sampleClassifGrad (ρ : ℝ) (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (i : Fin n) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  WithLp.toLp 2 ((h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * y i) • x i,
    h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * (-ρ))

/-- Definitional formula for `sampleClassifGrad`. -/
lemma sampleClassifGrad_def (ρ : ℝ) (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (i : Fin n) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    sampleClassifGrad ρ h' x y i w = WithLp.toLp 2
      ((h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * y i) • x i,
       h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * (-ρ)) := by rw [sampleClassifGrad]

/-- First component of `sampleClassifGrad`. -/
@[simp, grind =] lemma sampleClassifGrad_fst (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (i : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    (sampleClassifGrad ρ h' x y i w).fst =
      (h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * y i) • x i := by rw [sampleClassifGrad_def]; rfl

/-- Second component of `sampleClassifGrad`. -/
@[simp, grind =] lemma sampleClassifGrad_snd (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (i : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    (sampleClassifGrad ρ h' x y i w).snd = h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * (-ρ) := by
  rw [sampleClassifGrad_def]; rfl

/-- Empirical `classifObj` is the uniform average of `sampleClassifObj`. -/
theorem classifObj_eq_avg_sampleClassifObj (ρ : ℝ) (h : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    classifObj ρ h x y w = (n : ℝ)⁻¹ * ∑ i : Fin n, sampleClassifObj ρ h x y i w := by
  rw [classifObj_def]; simp only [sampleClassifObj_def]

/-- Empirical `classifGrad` is the uniform average of `sampleClassifGrad`. -/
theorem classifGrad_eq_avg_sampleClassifGrad (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    classifGrad ρ h' x y w = (n : ℝ)⁻¹ • ∑ i : Fin n, sampleClassifGrad ρ h' x y i w := by
  let fstHom : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) →+ EuclideanSpace ℝ (Fin p) :=
    { toFun := WithLp.fst, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let sndHom : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) →+ ℝ :=
    { toFun := WithLp.snd, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · change (classifGrad ρ h' x y w).fst =
      (n : ℝ)⁻¹ • fstHom (∑ i : Fin n, sampleClassifGrad ρ h' x y i w)
    rw [classifGrad_fst, map_sum]; rfl
  · change (classifGrad ρ h' x y w).snd =
      (n : ℝ)⁻¹ * sndHom (∑ i : Fin n, sampleClassifGrad ρ h' x y i w)
    rw [classifGrad_snd, map_sum]; rfl

private def sampleFeatureVec (ρ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (i : Fin n) : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  WithLp.toLp 2 (y i • x i, -ρ)

private lemma inner_sampleFeatureVec (ρ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (i : Fin n) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    ⟪sampleFeatureVec ρ x y i, w⟫_ℝ = y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd := by
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
    WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial]
  change ⟪y i • x i, w.fst⟫_ℝ + w.snd * (-ρ) = y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd
  rw [real_inner_smul_left]; ring

private lemma sampleClassifGrad_eq_smul_sampleFeatureVec (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (i : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    sampleClassifGrad ρ h' x y i w =
      h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) • sampleFeatureVec ρ x y i := by
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · change (sampleClassifGrad ρ h' x y i w).fst =
      h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) • (y i • x i)
    rw [sampleClassifGrad_fst, smul_smul]
  · change (sampleClassifGrad ρ h' x y i w).snd = h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * (-ρ)
    rw [sampleClassifGrad_snd]

/-- Fréchet derivative of `sampleClassifObj ρ h x y i` at `w` is given by `sampleClassifGrad`. -/
lemma hasFDerivAt_sampleClassifObj (ρ : ℝ) {h h' : ℝ → ℝ} (hh : ∀ z : ℝ, HasDerivAt h (h' z) z)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (i : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    HasFDerivAt (sampleClassifObj ρ h x y i) (innerSL ℝ (sampleClassifGrad ρ h' x y i w)) w := by
  let u := sampleFeatureVec ρ x y i
  have hfun : sampleClassifObj ρ h x y i = fun w' ↦ h ⟪u, w'⟫_ℝ :=
    funext fun w' ↦ by rw [sampleClassifObj_def, inner_sampleFeatureVec]
  rw [hfun, sampleClassifGrad_eq_smul_sampleFeatureVec, ← inner_sampleFeatureVec]
  have hcomp := (hh ⟪u, w⟫_ℝ).comp_hasFDerivAt w (innerSL ℝ u).hasFDerivAt
  rwa [← map_smul (innerSL ℝ) (h' ⟪u, w⟫_ℝ) u] at hcomp

end SampleDecomp

/-! ### Smooth Constrained Reformulation -/

section SmoothReformulation

variable {n p : ℕ}

/-- Canonical boundary lift `β ↦ (β, (δ / ρ) * dualNorm ν β)` into `classifCone ν δ ρ`. -/
def liftToClassifCone (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  WithLp.toLp 2 (β, (δ / ρ) * dualNorm ν β)

/-- Definitional formula for `liftToClassifCone`. -/
lemma liftToClassifCone_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    liftToClassifCone ν δ ρ β = WithLp.toLp 2 (β, (δ / ρ) * dualNorm ν β) := by
  rw [liftToClassifCone]

/-- First component of `liftToClassifCone`. -/
@[simp, grind =] lemma liftToClassifCone_fst (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (δ ρ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : (liftToClassifCone ν δ ρ β).fst = β := by
  rw [liftToClassifCone_def]; rfl

/-- Second component of `liftToClassifCone`. -/
@[simp, grind =] lemma liftToClassifCone_snd (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (δ ρ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    (liftToClassifCone ν δ ρ β).snd = (δ / ρ) * dualNorm ν β := by rw [liftToClassifCone_def]; rfl

/-- For `0 < ρ`, `liftToClassifCone ν δ ρ β` belongs to `classifCone ν δ ρ`. -/
lemma liftToClassifCone_mem (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (β : EuclideanSpace ℝ (Fin p)) :
    liftToClassifCone ν δ ρ β ∈ classifCone ν δ ρ := by
  rw [mem_classifCone_iff, liftToClassifCone_fst, liftToClassifCone_snd]
  exact le_of_eq (by field_simp [hρ.ne'])

/-- Evaluating `classifObj` on `liftToClassifCone ν δ ρ β` recovers `advClassifObj` (`0 < ρ`). -/
lemma classifObj_liftToClassifCone (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (h : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    classifObj ρ h x y (liftToClassifCone ν δ ρ β) = advClassifObj ν δ h x y β := by
  rw [classifObj_def, advClassifObj_def, liftToClassifCone_fst, liftToClassifCone_snd]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by
    rw [show ρ * ((δ / ρ) * dualNorm ν β) = δ * dualNorm ν β by field_simp [hρ.ne']])

/-- For antitone `h` and any feasible `w ∈ classifCone ν δ ρ`, `advClassifObj` at `w.fst` lower
bounds `classifObj` at `w`. -/
lemma advClassifObj_le_classifObj_of_mem (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    {h : ℝ → ℝ} (hh : Antitone h) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    {w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)} (hw : w ∈ classifCone ν δ ρ) :
    advClassifObj ν δ h x y w.fst ≤ classifObj ρ h x y w := by
  rw [mem_classifCone_iff] at hw; rw [advClassifObj_def, classifObj_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hh (by linarith)) (by positivity)

/-- Exact equivalence between unconstrained minimization of `advClassifObj` and constrained
minimization of `classifObj` over `classifCone`. -/
theorem isMinOn_advClassifObj_iff_classifObj (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ → ℝ} (hh : Antitone h)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (βStar : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (advClassifObj ν δ h x y) univ βStar ↔
      IsMinOn (classifObj ρ h x y) (classifCone ν δ ρ) (liftToClassifCone ν δ ρ βStar) := by
  rw [isMinOn_univ_iff, isMinOn_iff]
  refine ⟨fun hmin w hw ↦ ?_, fun hmin β ↦ ?_⟩
  · rw [classifObj_liftToClassifCone ν δ hρ h x y βStar]
    exact (hmin w.fst).trans (advClassifObj_le_classifObj_of_mem ν δ ρ hh x y hw)
  · rw [← classifObj_liftToClassifCone ν δ hρ h x y βStar,
      ← classifObj_liftToClassifCone ν δ hρ h x y β]
    exact hmin (liftToClassifCone ν δ ρ β) (liftToClassifCone_mem ν δ hρ β)

/-- Every constrained minimizer `wStar ∈ classifCone ν δ ρ` of `classifObj` projects via `wStar.fst`
to a global minimizer of `advClassifObj` with the exact same optimal objective value. -/
theorem isMinOn_advClassifObj_fst_of_isMinOn_classifObj
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ → ℝ}
    (hh : Antitone h) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    {wStar : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)} (hwStar : wStar ∈ classifCone ν δ ρ)
    (hmin : IsMinOn (classifObj ρ h x y) (classifCone ν δ ρ) wStar) :
    IsMinOn (advClassifObj ν δ h x y) univ wStar.fst ∧
      classifObj ρ h x y wStar = advClassifObj ν δ h x y wStar.fst := by
  rw [isMinOn_iff] at hmin
  have hval : classifObj ρ h x y wStar = advClassifObj ν δ h x y wStar.fst := by
    refine le_antisymm ?_ (advClassifObj_le_classifObj_of_mem ν δ ρ hh x y hwStar)
    rw [← classifObj_liftToClassifCone ν δ hρ h x y wStar.fst]
    exact hmin (liftToClassifCone ν δ ρ wStar.fst) (liftToClassifCone_mem ν δ hρ wStar.fst)
  refine ⟨isMinOn_univ_iff.mpr fun β ↦ ?_, hval⟩
  rw [← hval, ← classifObj_liftToClassifCone ν δ hρ h x y β]
  exact hmin (liftToClassifCone ν δ ρ β) (liftToClassifCone_mem ν δ hρ β)

/-- Direct equivalence between min-max margin `advEmpiricalRisk` and constrained minimization of
`classifObj` over `classifCone`. -/
theorem isMinOn_advEmpiricalRisk_margin_iff_classifObj
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ z, ν z = 0 → z = 0)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) {h : ℝ → ℝ} (hh : Antitone h)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (βStar : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (advEmpiricalRisk ν δ (fun y' z ↦ h (y' * z)) x y) univ βStar ↔
      IsMinOn (classifObj ρ h x y) (classifCone ν δ ρ) (liftToClassifCone ν δ ρ βStar) := by
  rw [funext (advEmpiricalRisk_margin_eq_advClassifObj ν hν hδ hh x hy)]
  exact isMinOn_advClassifObj_iff_classifObj ν δ hρ hh x y βStar

/-- Joint convexity of `classifObj ρ h x y` on `WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)` when `h`
is convex. -/
theorem convexOn_classifObj (ρ : ℝ) {h : ℝ → ℝ} (hh : ConvexOn ℝ univ h)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) :
    ConvexOn ℝ univ (classifObj ρ h x y) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  rw [classifObj_def, classifObj_def, classifObj_def]; simp only [smul_eq_mul]
  rw [show a * ((n : ℝ)⁻¹ * ∑ i : Fin n, h (y i * ⟪x i, w₁.fst⟫_ℝ - ρ * w₁.snd)) +
        b * ((n : ℝ)⁻¹ * ∑ i : Fin n, h (y i * ⟪x i, w₂.fst⟫_ℝ - ρ * w₂.snd)) =
      (n : ℝ)⁻¹ * (a * ∑ i : Fin n, h (y i * ⟪x i, w₁.fst⟫_ℝ - ρ * w₁.snd) +
        b * ∑ i : Fin n, h (y i * ⟪x i, w₂.fst⟫_ℝ - ρ * w₂.snd)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : y i * ⟪x i, (a • w₁ + b • w₂).fst⟫_ℝ - ρ * (a • w₁ + b • w₂).snd =
      a • (y i * ⟪x i, w₁.fst⟫_ℝ - ρ * w₁.snd) + b • (y i * ⟪x i, w₂.fst⟫_ℝ - ρ * w₂.snd) := by
    simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd,
      inner_add_right, real_inner_smul_right, smul_eq_mul]; ring
  rw [hlin]; simpa only [smul_eq_mul] using hh.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Fréchet derivative of `classifObj ρ h x y` is represented by `classifGrad ρ h' x y`. -/
theorem hasFDerivAt_classifObj (ρ : ℝ) {h h' : ℝ → ℝ} (hh : ∀ z : ℝ, HasDerivAt h (h' z) z)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    HasFDerivAt (classifObj ρ h x y) (innerSL ℝ (classifGrad ρ h' x y w)) w := by
  rw [funext (classifObj_eq_avg_sampleClassifObj ρ h x y), classifGrad_eq_avg_sampleClassifGrad]
  have hsum := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    hasFDerivAt_sampleClassifObj ρ hh x y i w).const_mul (n : ℝ)⁻¹
  rwa [← map_sum, ← map_smul] at hsum

/-- Quadratic-form spectral upper bound:
`(n : ℝ)⁻¹ * ∑ i, ⟪x i, u⟫_ℝ ^ 2 ≤ lamMax(empiricalCov x) * ‖u‖ ^ 2`. -/
lemma avg_sq_inner_le_eigenvalues₀_mul_norm_sq [NeZero p]
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, u⟫_ℝ ^ 2 ≤
      (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖u‖ ^ 2 := by
  let B := empiricalCov x
  have hquad : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, u⟫_ℝ ^ 2 = ⟪u, B.toEuclideanLin u⟫_ℝ := by
    have hcov : B = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i) (x i) := empiricalCov_def x
    rw [hcov, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      real_inner_smul_right, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvec : ∀ j : Fin p,
        (Matrix.vecMulVec (x i) (x i)).toEuclideanLin u j = x i j * ⟪x i, u⟫_ℝ := fun j ↦ by
      change ((Matrix.vecMulVec (x i) (x i)).mulVec u.ofLp) j = x i j * ⟪x i, u⟫_ℝ
      rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
      simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial, mul_assoc,
        ← Finset.mul_sum]
      exact congrArg (x i j * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    calc ⟪x i, u⟫_ℝ ^ 2 = (∑ j : Fin p, u j * x i j) * ⟪x i, u⟫_ℝ := by
            rw [sq]; conv_lhs => arg 1; rw [PiLp.inner_apply]
            simp only [RCLike.inner_apply, conj_trivial]
      _ = ∑ j : Fin p, (x i j * ⟪x i, u⟫_ℝ) * u j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ⟪u, (Matrix.vecMulVec (x i) (x i)).toEuclideanLin u⟫_ℝ := by
            conv_rhs => rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hvec j, RCLike.inner_apply, conj_trivial]
  let T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin p)).trans
      LinearMap.toContinuousLinearMap B
  have hT_norm : ‖T‖ = ‖B‖ := (Matrix.l2_opNorm_def B).symm
  have hB_eig : ‖B‖ = (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    (posSemidef_empiricalCov x).l2_opNorm_eq_eigenvalues₀_zero
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, u⟫_ℝ ^ 2
      = ⟪u, T u⟫_ℝ := hquad
    _ ≤ ‖u‖ * ‖T u‖ := real_inner_le_norm u (T u)
    _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg u)
    _ = (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖u‖ ^ 2 := by
        rw [hT_norm, hB_eig]; ring

private lemma avg_sq_sampleFeatureVec_le [NeZero n] [NeZero p] (ρ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) {y : Fin n → ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    (Δ : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪sampleFeatureVec ρ x y i, Δ⟫_ℝ ^ 2 ≤
      2 * max ((posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)
        (ρ ^ 2) * ‖Δ‖ ^ 2 := by
  let lamMax := (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hpt : ∀ i : Fin n,
      ⟪sampleFeatureVec ρ x y i, Δ⟫_ℝ ^ 2 ≤ 2 * ⟪x i, Δ.fst⟫_ℝ ^ 2 + 2 * ρ ^ 2 * Δ.snd ^ 2 := by
    intro i; rw [inner_sampleFeatureVec]
    have hy_sq : (y i) ^ 2 = 1 := by rcases hy i with h | h <;> simp [h]
    nlinarith [sq_nonneg (y i * ⟪x i, Δ.fst⟫_ℝ + ρ * Δ.snd),
      show (y i * ⟪x i, Δ.fst⟫_ℝ) ^ 2 = (y i) ^ 2 * ⟪x i, Δ.fst⟫_ℝ ^ 2 by ring]
  have havg_const : (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * ρ ^ 2 * Δ.snd ^ 2) = 2 * ρ ^ 2 * Δ.snd ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hnorm_sq : ‖Δ‖ ^ 2 = ‖Δ.fst‖ ^ 2 + Δ.snd ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hcov := avg_sq_inner_le_eigenvalues₀_mul_norm_sq x Δ.fst
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪sampleFeatureVec ρ x y i, Δ⟫_ℝ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * ⟪x i, Δ.fst⟫_ℝ ^ 2 + 2 * ρ ^ 2 * Δ.snd ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
    _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x i, Δ.fst⟫_ℝ ^ 2) + 2 * (ρ ^ 2 * Δ.snd ^ 2) := by
        rw [Finset.sum_add_distrib, mul_add, havg_const, ← Finset.mul_sum]; ring
    _ ≤ 2 * (lamMax * ‖Δ.fst‖ ^ 2) + 2 * (ρ ^ 2 * Δ.snd ^ 2) := by gcongr
    _ ≤ 2 * (max lamMax (ρ ^ 2) * ‖Δ.fst‖ ^ 2) + 2 * (max lamMax (ρ ^ 2) * Δ.snd ^ 2) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = 2 * max lamMax (ρ ^ 2) * ‖Δ‖ ^ 2 := by rw [hnorm_sq]; ring

/-- Coordinate-free `HasLipschitzGrad` smoothness of `classifObj` for general `M`-smooth scalar
margin loss `h`: `classifGrad` is `(2 * M * max lamMax (ρ ^ 2))`-Lipschitz. -/
theorem hasLipschitzGrad_classifObj [NeZero n] [NeZero p] (ρ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {h h' : ℝ → ℝ} (hh : ∀ z : ℝ, HasDerivAt h (h' z) z)
    (hlip : ∀ a b : ℝ, |h' a - h' b| ≤ M * |a - b|)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) {y : Fin n → ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) :
    let lamMax := (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    TauCeti.HasLipschitzGrad (2 * M * max lamMax (ρ ^ 2))
      (classifObj ρ h x y) (classifGrad ρ h' x y) := by
  intro lamMax
  have hK_nn : 0 ≤ 2 * max lamMax (ρ ^ 2) :=
    mul_nonneg zero_le_two ((sq_nonneg ρ).trans (le_max_right lamMax (ρ ^ 2)))
  have hL_nn : 0 ≤ 2 * M * max lamMax (ρ ^ 2) := by nlinarith
  refine ⟨hL_nn, hasFDerivAt_classifObj ρ hh x y, fun w₁ w₂ ↦ ?_⟩
  let g := classifGrad ρ h' x y w₁ - classifGrad ρ h' x y w₂
  by_cases hg0 : ‖g‖ = 0
  · rw [hg0]; positivity
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    let u := sampleFeatureVec ρ x y
    let d : Fin n → ℝ := fun i ↦ h' ⟪u i, w₁⟫_ℝ - h' ⟪u i, w₂⟫_ℝ
    have hg_eq : g = (n : ℝ)⁻¹ • ∑ i : Fin n, d i • u i := by
      dsimp only [g]
      rw [classifGrad_eq_avg_sampleClassifGrad, classifGrad_eq_avg_sampleClassifGrad,
        ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sampleClassifGrad_eq_smul_sampleFeatureVec, sampleClassifGrad_eq_smul_sampleFeatureVec,
        ← inner_sampleFeatureVec, ← inner_sampleFeatureVec, ← sub_smul]
    have hgg : ‖g‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, d i * ⟪u i, g⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, congrArg (fun v ↦ ⟪v, g⟫_ℝ) hg_eq,
        real_inner_smul_left, sum_inner]
      exact congrArg ((n : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left (u i) g (d i))
    have hsum_le : ‖g‖ ^ 2 ≤ M * ((n : ℝ)⁻¹ * ∑ i : Fin n, |⟪u i, w₁ - w₂⟫_ℝ| * |⟪u i, g⟫_ℝ|) := by
      rw [hgg, mul_left_comm M, Finset.mul_sum Finset.univ _ M]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      have hd_i : |d i| ≤ M * |⟪u i, w₁ - w₂⟫_ℝ| := by
        simpa only [← inner_sub_right] using hlip ⟪u i, w₁⟫_ℝ ⟪u i, w₂⟫_ℝ
      calc d i * ⟪u i, g⟫_ℝ ≤ |d i| * |⟪u i, g⟫_ℝ| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ M * (|⟪u i, w₁ - w₂⟫_ℝ| * |⟪u i, g⟫_ℝ|) := by nlinarith [abs_nonneg ⟪u i, g⟫_ℝ]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ |⟪u i, w₁ - w₂⟫_ℝ|) (fun i ↦ |⟪u i, g⟫_ℝ|)
    simp only [sq_abs] at hcs
    have havg_cs : ((n : ℝ)⁻¹ * ∑ i : Fin n, |⟪u i, w₁ - w₂⟫_ℝ| * |⟪u i, g⟫_ℝ|) ^ 2 ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u i, w₁ - w₂⟫_ℝ ^ 2) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u i, g⟫_ℝ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (n : ℝ)⁻¹)
      linarith [show ((n : ℝ)⁻¹ * ∑ i : Fin n, |⟪u i, w₁ - w₂⟫_ℝ| * |⟪u i, g⟫_ℝ|) ^ 2 =
          (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, |⟪u i, w₁ - w₂⟫_ℝ| * |⟪u i, g⟫_ℝ|) ^ 2 by ring,
        show (n : ℝ)⁻¹ ^ 2 * ((∑ i : Fin n, ⟪u i, w₁ - w₂⟫_ℝ ^ 2) * ∑ i : Fin n, ⟪u i, g⟫_ℝ ^ 2) =
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u i, w₁ - w₂⟫_ℝ ^ 2) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u i, g⟫_ℝ ^ 2) by ring]
    have hb1 := avg_sq_sampleFeatureVec_le ρ x hy (w₁ - w₂)
    have hb2 := avg_sq_sampleFeatureVec_le ρ x hy g
    have hprod_le := mul_le_mul hb1 hb2
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hK_nn (sq_nonneg _))
    have hpow4 : (‖g‖ ^ 2) ^ 2 ≤ (2 * M * max lamMax (ρ ^ 2) * ‖w₁ - w₂‖) ^ 2 * ‖g‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (sq_nonneg ‖g‖) hsum_le 2
      have h2 := mul_le_mul_of_nonneg_left (havg_cs.trans hprod_le) (sq_nonneg M)
      linarith [show (M * ((n : ℝ)⁻¹ * ∑ i : Fin n, |⟪u i, w₁ - w₂⟫_ℝ| * |⟪u i, g⟫_ℝ|)) ^ 2 =
          M ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |⟪u i, w₁ - w₂⟫_ℝ| * |⟪u i, g⟫_ℝ|) ^ 2 by ring,
        show M ^ 2 * ((2 * max lamMax (ρ ^ 2) * ‖w₁ - w₂‖ ^ 2) *
          (2 * max lamMax (ρ ^ 2) * ‖g‖ ^ 2)) =
          (2 * M * max lamMax (ρ ^ 2) * ‖w₁ - w₂‖) ^ 2 * ‖g‖ ^ 2 by ring]
    have hsq_le : ‖g‖ ^ 2 ≤ (2 * M * max lamMax (ρ ^ 2) * ‖w₁ - w₂‖) ^ 2 := by
      nlinarith [sq_pos_of_pos hg_pos]
    nlinarith [mul_nonneg hL_nn (norm_nonneg (w₁ - w₂)),
      sq_nonneg (‖g‖ + 2 * M * max lamMax (ρ ^ 2) * ‖w₁ - w₂‖)]

/-- Smoothness specialization when `ρ ^ 2 ≤ lamMax(empiricalCov x)`: `classifObj` is
`(2 * M * lamMax)`-smooth. -/
theorem hasLipschitzGrad_classifObj_of_sq_le [NeZero n] [NeZero p] {ρ M : ℝ} (hM : 0 ≤ M)
    {h h' : ℝ → ℝ} (hh : ∀ z : ℝ, HasDerivAt h (h' z) z)
    (hlip : ∀ a b : ℝ, |h' a - h' b| ≤ M * |a - b|)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) {y : Fin n → ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    (hρ : ρ ^ 2 ≤ (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    let lamMax := (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    TauCeti.HasLipschitzGrad (2 * M * lamMax) (classifObj ρ h x y) (classifGrad ρ h' x y) := by
  intro lamMax
  have h := hasLipschitzGrad_classifObj ρ hM hh hlip x hy
  dsimp only at h; rwa [max_eq_left hρ] at h

/-- Smoothness specialization to `logisticLoss` (`M = 1 / 4`): when
`ρ ^ 2 ≤ lamMax(empiricalCov x)`, `classifObj ρ logisticLoss x y` is `((1 / 2) * lamMax)`-smooth. -/
theorem hasLipschitzGrad_classifObj_logistic [NeZero n] [NeZero p] {ρ : ℝ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) {y : Fin n → ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    (hρ : ρ ^ 2 ≤ (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    let lamMax := (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    TauCeti.HasLipschitzGrad ((1 / 2) * lamMax)
      (classifObj ρ logisticLoss x y) (classifGrad ρ (fun z ↦ -Real.sigmoid (-z)) x y) := by
  intro lamMax
  have h := hasLipschitzGrad_classifObj_of_sq_le (ρ := ρ) (M := 1 / 4) (by norm_num)
    hasDerivAt_logisticLoss lipschitzWith_deriv_logisticLoss x hy hρ
  dsimp only at h; convert h using 1; ring

end SmoothReformulation

/-! ### Closed-Form Fast Gradient Sign Method -/

section FGSM

variable {n p : ℕ}

/-- Fast Gradient Sign Method perturbation `j ↦ δ * Real.sign (h' (y * ⟪x, β⟫_ℝ) * y * β j)`. -/
def fgsmPerturb (δ : ℝ) (h' : ℝ → ℝ) (x β : EuclideanSpace ℝ (Fin p)) (y : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun j : Fin p ↦ δ * Real.sign (h' (y * ⟪x, β⟫_ℝ) * y * β j))

/-- Definitional formula for `fgsmPerturb`. -/
lemma fgsmPerturb_def (δ : ℝ) (h' : ℝ → ℝ) (x β : EuclideanSpace ℝ (Fin p)) (y : ℝ) :
    fgsmPerturb δ h' x β y =
      WithLp.toLp 2 (fun j : Fin p ↦ δ * Real.sign (h' (y * ⟪x, β⟫_ℝ) * y * β j)) := by
  rw [fgsmPerturb]

/-- Coordinate evaluation of `fgsmPerturb`. -/
@[simp, grind =] lemma fgsmPerturb_apply (δ : ℝ) (h' : ℝ → ℝ)
    (x β : EuclideanSpace ℝ (Fin p)) (y : ℝ) (j : Fin p) :
    fgsmPerturb δ h' x β y j = δ * Real.sign (h' (y * ⟪x, β⟫_ℝ) * y * β j) := by
  rw [fgsmPerturb_def]

/-- Input-space Fréchet derivative of `x' ↦ h (y * ⟪x', β⟫_ℝ)` is `(h' (y * ⟪x, β⟫_ℝ) * y) • β`. -/
lemma hasFDerivAt_marginSampleLoss {h h' : ℝ → ℝ} (x β : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (hh : HasDerivAt h (h' (y * ⟪x, β⟫_ℝ)) (y * ⟪x, β⟫_ℝ)) :
    HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin p) ↦ h (y * ⟪x', β⟫_ℝ))
      (innerSL ℝ ((h' (y * ⟪x, β⟫_ℝ) * y) • β)) x := by
  have harg : ∀ x' : EuclideanSpace ℝ (Fin p), ⟪y • β, x'⟫_ℝ = y * ⟪x', β⟫_ℝ := fun x' ↦ by
    rw [real_inner_smul_left, real_inner_comm]
  have hh' : HasDerivAt h (h' ⟪y • β, x⟫_ℝ) ⟪y • β, x⟫_ℝ := by rwa [harg x]
  rw [show (fun x' : EuclideanSpace ℝ (Fin p) ↦ h (y * ⟪x', β⟫_ℝ)) = fun x' ↦ h ⟪y • β, x'⟫_ℝ
    from funext fun x' ↦ by rw [harg x'], ← harg x]
  have hcomp := hh'.comp_hasFDerivAt x (innerSL ℝ (y • β)).hasFDerivAt
  rwa [← map_smul, smul_smul] at hcomp

/-- Under $\ell_\infty$ perturbations, `j ↦ -(δ * y * Real.sign (β j))` is feasible in
`{d | linfSeminorm p d ≤ δ}` and attains the worst-case margin sample loss `advSampleLoss`. -/
theorem advSampleLoss_linf_attained_neg_sign {δ : ℝ} (hδ : 0 ≤ δ) {h : ℝ → ℝ} (hh : Antitone h)
    (x β : EuclideanSpace ℝ (Fin p)) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    let dStar : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 (fun j : Fin p ↦ -(δ * y * Real.sign (β j)))
    linfSeminorm p dStar ≤ δ ∧
      h (y * ⟪x + dStar, β⟫_ℝ) =
        advSampleLoss (linfSeminorm p) δ (fun y' z ↦ h (y' * z)) x β y := by
  intro dStar
  have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hy_sq : y ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  refine ⟨(linfSeminorm_le_iff p hδ).mpr fun j ↦ ?_, ?_⟩
  · change |-(δ * y * Real.sign (β j))| ≤ δ
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hδ, hy_abs, mul_one]
    refine mul_le_of_le_one_right hδ ?_
    rcases lt_trichotomy (β j) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · simp [heq]
    · rw [Real.sign_of_pos hgt]; norm_num
  · rw [advSampleLoss_margin (linfSeminorm p) (fun _ ↦ (linfSeminorm_eq_zero_iff p).mp)
      hδ hh x β hy, dualNorm_linfSeminorm, l1Seminorm_apply]
    congr 1; rw [inner_add_left, mul_add]
    have hd_inner : y * ⟪dStar, β⟫_ℝ = -(δ * ∑ j : Fin p, |β j|) := by
      rw [PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change y * (β j * -(δ * y * Real.sign (β j))) = -(δ * |β j|)
      have hsign_mul : Real.sign (β j) * β j = |β j| := by
        rcases lt_trichotomy (β j) 0 with hlt | heq | hgt
        · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
        · simp [heq]
        · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
      rw [show y * (β j * -(δ * y * Real.sign (β j))) =
        -(δ * y ^ 2 * (Real.sign (β j) * β j)) by ring, hy_sq, mul_one, hsign_mul]
    rw [hd_inner, sub_eq_add_neg]

/-- When `h' (y * ⟪x, β⟫_ℝ) < 0` and `y ∈ {1, -1}`, `fgsmPerturb` reduces to
`j ↦ -(δ * y * Real.sign (β j))`. -/
lemma fgsmPerturb_eq_neg_sign (δ : ℝ) (h' : ℝ → ℝ) (x β : EuclideanSpace ℝ (Fin p))
    {y : ℝ} (hy : y = 1 ∨ y = -1) (hh' : h' (y * ⟪x, β⟫_ℝ) < 0) :
    fgsmPerturb δ h' x β y = WithLp.toLp 2 (fun j : Fin p ↦ -(δ * y * Real.sign (β j))) := by
  ext j; rw [fgsmPerturb_apply]
  change δ * Real.sign (h' (y * ⟪x, β⟫_ℝ) * y * β j) = -(δ * y * Real.sign (β j))
  rcases hy with rfl | rfl
  · rcases lt_trichotomy (β j) 0 with hlt | heq | hgt
    · rw [Real.sign_of_pos (by nlinarith), Real.sign_of_neg hlt]; ring
    · simp [heq]
    · rw [Real.sign_of_neg (by nlinarith), Real.sign_of_pos hgt]; ring
  · rcases lt_trichotomy (β j) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg (by nlinarith), Real.sign_of_neg hlt]; ring
    · simp [heq]
    · rw [Real.sign_of_pos (by nlinarith), Real.sign_of_pos hgt]; ring

/-- Closed-form FGSM optimality: when `0 ≤ δ`, `h` is antitone, `y ∈ {1, -1}`, and
`h' (y * ⟪x, β⟫_ℝ) < 0`, `fgsmPerturb` is feasible and achieves the exact worst-case $\ell_\infty$
adversarial sample loss. -/
theorem fgsmPerturb_attains_advSampleLoss {δ : ℝ} (hδ : 0 ≤ δ) {h h' : ℝ → ℝ} (hh : Antitone h)
    (x β : EuclideanSpace ℝ (Fin p)) {y : ℝ} (hy : y = 1 ∨ y = -1)
    (hh' : h' (y * ⟪x, β⟫_ℝ) < 0) :
    linfSeminorm p (fgsmPerturb δ h' x β y) ≤ δ ∧
      h (y * ⟪x + fgsmPerturb δ h' x β y, β⟫_ℝ) =
        advSampleLoss (linfSeminorm p) δ (fun y' z ↦ h (y' * z)) x β y := by
  rw [fgsmPerturb_eq_neg_sign δ h' x β hy hh']
  exact advSampleLoss_linf_attained_neg_sign hδ hh x β hy

/-- Empirical outer objective induced by FGSM inner perturbations equals the non-smooth $\ell_1$
penalized objective `(n : ℝ)⁻¹ * ∑ i, h (y i * ⟪x i, β⟫_ℝ - δ * l1Seminorm p β)`. -/
theorem avg_fgsmPerturb_eq_advClassifObj {δ : ℝ} (hδ : 0 ≤ δ) {h h' : ℝ → ℝ} (hh : Antitone h)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (β : EuclideanSpace ℝ (Fin p))
    (hh' : ∀ i : Fin n, h' (y i * ⟪x i, β⟫_ℝ) < 0) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, h (y i * ⟪x i + fgsmPerturb δ h' (x i) β (y i), β⟫_ℝ) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, h (y i * ⟪x i, β⟫_ℝ - δ * l1Seminorm p β) := by
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(fgsmPerturb_attains_advSampleLoss hδ hh (x i) β (hy i) (hh' i)).2,
    advSampleLoss_margin (linfSeminorm p) (fun _ ↦ (linfSeminorm_eq_zero_iff p).mp)
      hδ hh (x i) β (hy i), dualNorm_linfSeminorm]

/-- Unconditional FGSM optimality for `logisticLoss` (since `-Real.sigmoid (-z) < 0` everywhere). -/
theorem fgsmPerturb_logistic_attains_advSampleLoss {δ : ℝ} (hδ : 0 ≤ δ)
    (x β : EuclideanSpace ℝ (Fin p)) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    let d := fgsmPerturb δ (fun z ↦ -Real.sigmoid (-z)) x β y
    linfSeminorm p d ≤ δ ∧
      logisticLoss (y * ⟪x + d, β⟫_ℝ) =
        advSampleLoss (linfSeminorm p) δ (fun y' z ↦ logisticLoss (y' * z)) x β y :=
  fgsmPerturb_attains_advSampleLoss hδ antitone_logisticLoss x β hy
    (neg_lt_zero.mpr (Real.sigmoid_pos _))

end FGSM

/-! ### Proximal-to-Projection Bridge and Projected Gradient Rates -/

section ProximalProjectionAlgorithms

/-- In a complete real inner product space, the proximal map of `TauCeti.erealIndicator C` for a
nonempty closed convex set `C` and step `0 < γ` coincides with `Optimization.convexProj C`. -/
theorem proximalMap_erealIndicator_eq_convexProj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : H) :
    TauCeti.proximalMap (TauCeti.erealIndicator C) γ x = Optimization.convexProj C x := by
  have hproper : TauCeti.IsProper (TauCeti.erealIndicator C) :=
    TauCeti.isProper_erealIndicator_iff.mpr hCne
  have hconv_epi : Convex ℝ {p : H × ℝ | TauCeti.erealIndicator C p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr hC
  have hlsc : LowerSemicontinuous (TauCeti.erealIndicator C) :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr hCcl
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hproper hconv_epi hlsc hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hproper hconv_epi hγ]
  set p := Optimization.convexProj C x
  have hp_ind : TauCeti.erealIndicator C p = ((0 : ℝ) : EReal) :=
    TauCeti.erealIndicator_of_mem (Optimization.convexProj_mem hCne hCcl hC x)
  rw [TauCeti.subdifferential_eq_iInter (innerₗ H) hp_ind, Set.mem_iInter]
  intro z
  change (((0 : ℝ) + (innerₗ H (z - p)) ((γ : ℝ)⁻¹ • (x - p)) : ℝ) : EReal) ≤
    TauCeti.erealIndicator C z
  by_cases hz : z ∈ C
  · rw [TauCeti.erealIndicator_of_mem hz, zero_add, innerₗ_apply_apply,
      real_inner_smul_right, real_inner_comm]
    exact EReal.coe_le_coe_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (NNReal.coe_nonneg γ))
      (Optimization.inner_sub_convexProj_le_zero hCne hCcl hC x hz))
  · rw [TauCeti.erealIndicator_of_notMem hz]; exact le_top

variable {n p : ℕ}

/-- One step of projected gradient descent on `classifCone ν δ ρ`. -/
def pgdStep (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  Optimization.convexProj (classifCone ν δ ρ) (w - γ • classifGrad ρ h' x y w)

/-- Definitional formula for `pgdStep`. -/
lemma pgdStep_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    pgdStep ν δ ρ h' x y γ w =
      Optimization.convexProj (classifCone ν δ ρ) (w - γ • classifGrad ρ h' x y w) := by
  rw [pgdStep]

/-- Iterates of projected gradient descent on `classifCone ν δ ρ`. -/
def pgdIter (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  (pgdStep ν δ ρ h' x y γ)^[k] w0

/-- Definitional formula for `pgdIter`. -/
lemma pgdIter_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    pgdIter ν δ ρ h' x y γ w0 k = (pgdStep ν δ ρ h' x y γ)^[k] w0 := by rw [pgdIter]

/-- Initial iterate of `pgdIter`. -/
@[simp, grind =] lemma pgdIter_zero (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) : pgdIter ν δ ρ h' x y γ w0 0 = w0 := by
  rw [pgdIter_def]; rfl

/-- Successor step of `pgdIter`. -/
@[simp, grind =] lemma pgdIter_succ (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    pgdIter ν δ ρ h' x y γ w0 (k + 1) =
      pgdStep ν δ ρ h' x y γ (pgdIter ν δ ρ h' x y γ w0 k) := by
  rw [pgdIter_def, pgdIter_def, Function.iterate_succ_apply']

/-- Every output of `pgdStep` is feasible in `classifCone ν δ ρ`. -/
lemma pgdStep_mem_classifCone (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ z, ν z = 0 → z = 0) {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    pgdStep ν δ ρ h' x y γ w ∈ classifCone ν δ ρ := by
  rw [pgdStep_def]
  exact Optimization.convexProj_mem (classifCone_nonempty ν δ ρ)
    (isClosed_classifCone ν hν δ ρ) (convex_classifCone ν hν hδ ρ) _

/-- `pgdIter` agrees identically with `TauCeti.proxGradIter` for `TauCeti.erealIndicator` of
`classifCone ν δ ρ` whenever `0 < γ`. -/
theorem pgdIter_eq_proxGradIter (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ z, ν z = 0 → z = 0) {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) {γ : ℝ≥0} (hγ : 0 < γ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    pgdIter ν δ ρ h' x y (γ : ℝ) w0 k =
      TauCeti.proxGradIter (classifGrad ρ h' x y)
        (TauCeti.erealIndicator (classifCone ν δ ρ)) γ w0 k := by
  induction k with
  | zero => simp [TauCeti.proxGradIter_zero]
  | succ k ih =>
    rw [pgdIter_succ, TauCeti.proxGradIter_succ, ih, pgdStep_def, TauCeti.proxGradStep_def,
      proximalMap_erealIndicator_eq_convexProj (classifCone_nonempty ν δ ρ)
        (isClosed_classifCone ν hν δ ρ) (convex_classifCone ν hν hδ ρ) hγ]

private lemma compositeObj_classifCone_eq_of_mem (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (δ ρ : ℝ) (h : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    {w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)} (hw : w ∈ classifCone ν δ ρ) :
    TauCeti.compositeObj (classifObj ρ h x y)
      (TauCeti.erealIndicator (classifCone ν δ ρ)) w = classifObj ρ h x y w := by
  rw [TauCeti.compositeObj_def, TauCeti.erealIndicator_of_mem hw, EReal.toReal_zero, add_zero]

/-- Sublinear `O(L / k)` convergence rate of `pgdIter` at step size `γ = 1 / L` against any
feasible point `wStar ∈ classifCone ν δ ρ` (`1 ≤ k`). -/
theorem classifObj_pgdIter_sub_le (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ z, ν z = 0 → z = 0) {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L) (ρ : ℝ)
    {h h' : ℝ → ℝ} (hh : ConvexOn ℝ univ h) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (hsmooth : TauCeti.HasLipschitzGrad L (classifObj ρ h x y) (classifGrad ρ h' x y))
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    {wStar : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)} (hwStar : wStar ∈ classifCone ν δ ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    classifObj ρ h x y (pgdIter ν δ ρ h' x y (1 / L) w0 k) - classifObj ρ h x y wStar ≤
      L * ‖w0 - wStar‖ ^ 2 / (2 * (k : ℝ)) := by
  let C := classifCone ν δ ρ
  let γnn : ℝ≥0 := Real.toNNReal (1 / L)
  have hγ_pos : 0 < γnn := Real.toNNReal_pos.mpr (one_div_pos.mpr hL)
  have hγ_coe : (γnn : ℝ) = 1 / L := Real.coe_toNNReal (1 / L) (one_div_nonneg.mpr hL.le)
  have hγL : (γnn : ℝ) * L ≤ 1 := by rw [hγ_coe, one_div_mul_cancel hL.ne']
  have hmem_k : pgdIter ν δ ρ h' x y (1 / L) w0 k ∈ C := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pgdIter_succ]; exact pgdStep_mem_classifCone ν hν hδ ρ h' x y (1 / L) _
  have hwStar_ne_top : TauCeti.erealIndicator C wStar ≠ ⊤ := by
    rw [TauCeti.erealIndicator_of_mem hwStar]; exact EReal.zero_ne_top
  have hrate := TauCeti.compositeObj_proxGradIter_sub_le
    (TauCeti.isProper_erealIndicator_iff.mpr (classifCone_nonempty ν δ ρ))
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr (isClosed_classifCone ν hν δ ρ))
    (TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_classifCone ν hν hδ ρ))
    hγ_pos hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun w z ↦ (convexOn_classifObj ρ hh x y).add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt w) z)
    hγL w0 hwStar_ne_top hk
  have heq_iter : TauCeti.proxGradIter (classifGrad ρ h' x y) (TauCeti.erealIndicator C) γnn w0 k =
      pgdIter ν δ ρ h' x y (1 / L) w0 k := by
    rw [← pgdIter_eq_proxGradIter ν hν hδ ρ h' x y hγ_pos w0 k, hγ_coe]
  rw [heq_iter, compositeObj_classifCone_eq_of_mem ν δ ρ h x y hmem_k,
    compositeObj_classifCone_eq_of_mem ν δ ρ h x y hwStar, hγ_coe] at hrate
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk))
  exact hrate.trans_eq (by field_simp [hL.ne', hk_pos.ne'])

/-- Primal iterates of accelerated projected gradient descent (FISTA) on `classifCone ν δ ρ`. -/
def apgdIter (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  TauCeti.fistaX (classifGrad ρ h' x y) (TauCeti.erealIndicator (classifCone ν δ ρ))
    (Real.toNNReal γ) TauCeti.nesterovWeight w0 k

/-- Extrapolated momentum iterates of accelerated projected gradient descent on
`classifCone ν δ ρ`. -/
def apgdExtrap (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  TauCeti.fistaY (classifGrad ρ h' x y) (TauCeti.erealIndicator (classifCone ν δ ρ))
    (Real.toNNReal γ) TauCeti.nesterovWeight w0 k

/-- Definitional formula for `apgdIter`. -/
lemma apgdIter_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    apgdIter ν δ ρ h' x y γ w0 k =
      TauCeti.fistaX (classifGrad ρ h' x y) (TauCeti.erealIndicator (classifCone ν δ ρ))
        (Real.toNNReal γ) TauCeti.nesterovWeight w0 k := by rw [apgdIter]

/-- Definitional formula for `apgdExtrap`. -/
lemma apgdExtrap_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    apgdExtrap ν δ ρ h' x y γ w0 k =
      TauCeti.fistaY (classifGrad ρ h' x y) (TauCeti.erealIndicator (classifCone ν δ ρ))
        (Real.toNNReal γ) TauCeti.nesterovWeight w0 k := by rw [apgdExtrap]

/-- Initial iterate `apgdIter ... 0 = w0`. -/
@[simp, grind =] lemma apgdIter_zero (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) : apgdIter ν δ ρ h' x y γ w0 0 = w0 := by
  rw [apgdIter_def, TauCeti.fistaX_zero]

/-- Initial extrapolated iterate `apgdExtrap ... 0 = w0`. -/
@[simp, grind =] lemma apgdExtrap_zero (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) : apgdExtrap ν δ ρ h' x y γ w0 0 = w0 := by
  rw [apgdExtrap_def, TauCeti.fistaY_zero]

/-- Explicit projected gradient update for `apgdIter (k + 1)` from `apgdExtrap k`. -/
theorem apgdIter_succ (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ z, ν z = 0 → z = 0) {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    apgdIter ν δ ρ h' x y γ w0 (k + 1) =
      Optimization.convexProj (classifCone ν δ ρ)
        (apgdExtrap ν δ ρ h' x y γ w0 k -
          γ • classifGrad ρ h' x y (apgdExtrap ν δ ρ h' x y γ w0 k)) := by
  rw [apgdIter_def, apgdExtrap_def, TauCeti.fistaX_succ, TauCeti.proxGradStep_def,
    proximalMap_erealIndicator_eq_convexProj (classifCone_nonempty ν δ ρ)
      (isClosed_classifCone ν hν δ ρ) (convex_classifCone ν hν hδ ρ) (Real.toNNReal_pos.mpr hγ),
    Real.coe_toNNReal γ hγ.le]

/-- Explicit Nesterov momentum extrapolation recurrence for `apgdExtrap (k + 1)`. -/
@[simp, grind =] lemma apgdExtrap_succ (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    apgdExtrap ν δ ρ h' x y γ w0 (k + 1) =
      apgdIter ν δ ρ h' x y γ w0 (k + 1) +
        ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
          (apgdIter ν δ ρ h' x y γ w0 (k + 1) - apgdIter ν δ ρ h' x y γ w0 k) := by
  rw [apgdExtrap_def, apgdIter_def, apgdIter_def, TauCeti.fistaY_succ]

/-- Accelerated `O(L / k ^ 2)` convergence rate of `apgdIter` at step size `γ = 1 / L` against any
feasible point `wStar ∈ classifCone ν δ ρ`. -/
theorem classifObj_apgdIter_sub_le (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ z, ν z = 0 → z = 0) {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L) (ρ : ℝ)
    {h h' : ℝ → ℝ} (hh : ConvexOn ℝ univ h) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (hsmooth : TauCeti.HasLipschitzGrad L (classifObj ρ h x y) (classifGrad ρ h' x y))
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    {wStar : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)} (hwStar : wStar ∈ classifCone ν δ ρ)
    (k : ℕ) :
    classifObj ρ h x y (apgdIter ν δ ρ h' x y (1 / L) w0 (k + 1)) - classifObj ρ h x y wStar ≤
      2 * L * ‖w0 - wStar‖ ^ 2 / ((k : ℝ) + 2) ^ 2 := by
  let C := classifCone ν δ ρ
  let γnn : ℝ≥0 := Real.toNNReal (1 / L)
  have hγ_pos : 0 < γnn := Real.toNNReal_pos.mpr (one_div_pos.mpr hL)
  have hγ_coe : (γnn : ℝ) = 1 / L := Real.coe_toNNReal (1 / L) (one_div_nonneg.mpr hL.le)
  have hγL : (γnn : ℝ) * L ≤ 1 := by rw [hγ_coe, one_div_mul_cancel hL.ne']
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista (classifGrad ρ h' x y)
    (TauCeti.erealIndicator C) γnn TauCeti.isNesterovWeightSeq_nesterovWeight w0
  have hwStar_ne_top : TauCeti.erealIndicator C wStar ≠ ⊤ := by
    rw [TauCeti.erealIndicator_of_mem hwStar]; exact EReal.zero_ne_top
  have hmem_succ : apgdIter ν δ ρ h' x y (1 / L) w0 (k + 1) ∈ C := by
    rw [apgdIter_succ ν hν hδ ρ h' x y (one_div_pos.mpr hL) w0 k]
    exact Optimization.convexProj_mem (classifCone_nonempty ν δ ρ)
      (isClosed_classifCone ν hν δ ρ) (convex_classifCone ν hν hδ ρ) _
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    (TauCeti.isProper_erealIndicator_iff.mpr (classifCone_nonempty ν δ ρ))
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr (isClosed_classifCone ν hν δ ρ))
    (TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_classifCone ν hν hδ ρ))
    hγ_pos (fun w z ↦ hsmooth.apply_le_add_inner_add_div_norm_sq z w)
    (fun w z ↦ (convexOn_classifObj ρ hh x y).add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt w) z)
    hγL htraj hwStar_ne_top (Nat.le_add_left 1 k)
  rw [← apgdIter_def ν δ ρ h' x y (1 / L) w0 (k + 1), TauCeti.fistaX_zero,
    compositeObj_classifCone_eq_of_mem ν δ ρ h x y hmem_succ,
    compositeObj_classifCone_eq_of_mem ν δ ρ h x y hwStar, hγ_coe, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hrate
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  exact hrate.trans_eq (by field_simp [hL.ne', hk2.ne'])

end ProximalProjectionAlgorithms

/-! ### Backtracking Line Search -/

section BacktrackingLineSearch

variable {n p : ℕ}

/-- Beck–Teboulle quadratic upper-model approximation around `w` at step size `γ`. -/
def quadApprox (ρ : ℝ) (h h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (w wPlus : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (γ : ℝ) : ℝ :=
  classifObj ρ h x y w + ⟪classifGrad ρ h' x y w, wPlus - w⟫_ℝ + (2 * γ)⁻¹ * ‖wPlus - w‖ ^ 2

/-- Definitional formula for `quadApprox`. -/
lemma quadApprox_def (ρ : ℝ) (h h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (w wPlus : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (γ : ℝ) :
    quadApprox ρ h h' x y w wPlus γ =
      classifObj ρ h x y w + ⟪classifGrad ρ h' x y w, wPlus - w⟫_ℝ +
        (2 * γ)⁻¹ * ‖wPlus - w‖ ^ 2 := by rw [quadApprox]

/-- Whenever `classifObj` is `L`-smooth (`0 < L`) and `0 < γ ≤ L⁻¹`, the quadratic model
`quadApprox` globally majorizes `classifObj`. -/
theorem classifObj_le_quadApprox_of_le_inv (ρ : ℝ) {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ)
    (hle : γ ≤ L⁻¹) {h h' : ℝ → ℝ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (hsmooth : TauCeti.HasLipschitzGrad L (classifObj ρ h x y) (classifGrad ρ h' x y))
    (w wPlus : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    classifObj ρ h x y wPlus ≤ quadApprox ρ h h' x y w wPlus γ := by
  rw [quadApprox_def]
  have hLinv : L ≤ γ⁻¹ := (le_inv_comm₀ hγ hL).mp hle
  have hcoeff : L / 2 ≤ (2 * γ)⁻¹ := by rw [mul_inv_rev]; linarith
  linarith [hsmooth.apply_le_add_inner_add_div_norm_sq w wPlus,
    mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖wPlus - w‖)]

/-- Finite termination of backtracking halving: for any initial step size `0 < γ0` and smoothness
constant `0 < L`, there exists `m : ℕ` with `γ0 / 2 ^ m ≤ L⁻¹` satisfying the acceptance bound. -/
theorem exists_backtrack_accept (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    {L γ0 : ℝ} (hL : 0 < L) (hγ0 : 0 < γ0) {h h' : ℝ → ℝ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (hsmooth : TauCeti.HasLipschitzGrad L (classifObj ρ h x y) (classifGrad ρ h' x y))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    ∃ m : ℕ, γ0 / 2 ^ m ≤ L⁻¹ ∧
      classifObj ρ h x y (pgdStep ν δ ρ h' x y (γ0 / 2 ^ m) w) ≤
        quadApprox ρ h h' x y w (pgdStep ν δ ρ h' x y (γ0 / 2 ^ m) w) (γ0 / 2 ^ m) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (γ0 * L)
  have hm_lt_pow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hstep_le : γ0 / 2 ^ m ≤ L⁻¹ := by
    rw [div_le_iff₀ hpow_pos]
    calc γ0 = (γ0 * L) * L⁻¹ := by field_simp [hL.ne']
      _ ≤ (2 : ℝ) ^ m * L⁻¹ :=
          mul_le_mul_of_nonneg_right (hm.trans hm_lt_pow).le (inv_nonneg.mpr hL.le)
      _ = L⁻¹ * (2 : ℝ) ^ m := mul_comm _ _
  exact ⟨m, hstep_le,
    classifObj_le_quadApprox_of_le_inv ρ hL (div_pos hγ0 hpow_pos) hstep_le x y hsmooth w _⟩

/-- Sufficient objective decrease of any accepted backtracking step: if `w ∈ classifCone ν δ ρ`,
`0 < γ`, and `wPlus = pgdStep ν δ ρ h' x y γ w` satisfies the quadratic majorization bound, then
`classifObj ρ h x y wPlus ≤ classifObj ρ h x y w - (2 * γ)⁻¹ * ‖wPlus - w‖ ^ 2`. -/
theorem classifObj_backtrack_decrease (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ z, ν z = 0 → z = 0) {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (h h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    {w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)} (hw : w ∈ classifCone ν δ ρ)
    (hacc : classifObj ρ h x y (pgdStep ν δ ρ h' x y γ w) ≤
      quadApprox ρ h h' x y w (pgdStep ν δ ρ h' x y γ w) γ) :
    let wPlus := pgdStep ν δ ρ h' x y γ w
    classifObj ρ h x y wPlus ≤ classifObj ρ h x y w - (2 * γ)⁻¹ * ‖wPlus - w‖ ^ 2 := by
  intro wPlus
  have hvi : ⟪(w - γ • classifGrad ρ h' x y w) - wPlus, w - wPlus⟫_ℝ ≤ 0 := by
    dsimp only [wPlus]; rw [pgdStep_def]
    exact Optimization.inner_sub_convexProj_le_zero (classifCone_nonempty ν δ ρ)
      (isClosed_classifCone ν hν δ ρ) (convex_classifCone ν hν hδ ρ)
      (w - γ • classifGrad ρ h' x y w) hw
  have hexp : ⟪(w - γ • classifGrad ρ h' x y w) - wPlus, w - wPlus⟫_ℝ =
      ‖wPlus - w‖ ^ 2 + γ * ⟪classifGrad ρ h' x y w, wPlus - w⟫_ℝ := by
    rw [show (w - γ • classifGrad ρ h' x y w) - wPlus =
        (w - wPlus) - γ • classifGrad ρ h' x y w by abel,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left, norm_sub_rev w wPlus,
      show w - wPlus = -(wPlus - w) by abel, inner_neg_right]; ring
  rw [hexp] at hvi
  have hinner_le : ⟪classifGrad ρ h' x y w, wPlus - w⟫_ℝ ≤ -γ⁻¹ * ‖wPlus - w‖ ^ 2 := by
    have hdiv := (le_div_iff₀' hγ).mpr (by linarith :
      γ * ⟪classifGrad ρ h' x y w, wPlus - w⟫_ℝ ≤ -(‖wPlus - w‖ ^ 2))
    linarith [show -(‖wPlus - w‖ ^ 2) / γ = -γ⁻¹ * ‖wPlus - w‖ ^ 2 by ring]
  rw [quadApprox_def] at hacc
  linarith [show -γ⁻¹ * ‖wPlus - w‖ ^ 2 + (2 * γ)⁻¹ * ‖wPlus - w‖ ^ 2 =
    -((2 * γ)⁻¹ * ‖wPlus - w‖ ^ 2) by field_simp [hγ.ne']; ring]

end BacktrackingLineSearch

/-! ### Projected SGD and Variance-Reduced Projected SAGA -/

section StochasticAndSAGA

variable {n p : ℕ}

/-- One step of projected stochastic gradient descent on `classifCone ν δ ρ`. -/
def psgdStep (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ) (i : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  Optimization.convexProj (classifCone ν δ ρ) (w - γ • sampleClassifGrad ρ h' x y i w)

/-- Definitional formula for `psgdStep`. -/
lemma psgdStep_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ) (i : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    psgdStep ν δ ρ h' x y γ i w =
      Optimization.convexProj (classifCone ν δ ρ) (w - γ • sampleClassifGrad ρ h' x y i w) := by
  rw [psgdStep]

/-- Every output of `psgdStep` is feasible in `classifCone ν δ ρ`. -/
lemma psgdStep_mem_classifCone (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ z, ν z = 0 → z = 0) {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ) (i : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    psgdStep ν δ ρ h' x y γ i w ∈ classifCone ν δ ρ := by
  rw [psgdStep_def]
  exact Optimization.convexProj_mem (classifCone_nonempty ν δ ρ)
    (isClosed_classifCone ν hν δ ρ) (convex_classifCone ν hν hδ ρ) _

/-- Trajectory of projected SGD driven by step-size schedule `γ : ℕ → ℝ` and sample index sequence
`idx : ℕ → Fin n`. -/
def psgdIter (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℕ → ℝ) (idx : ℕ → Fin n)
    (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)
  | 0 => w0
  | k + 1 => psgdStep ν δ ρ h' x y (γ k) (idx k) (psgdIter ν δ ρ h' x y γ idx w0 k)

/-- Initial iterate of `psgdIter`. -/
@[simp, grind =] lemma psgdIter_zero (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℕ → ℝ)
    (idx : ℕ → Fin n) (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    psgdIter ν δ ρ h' x y γ idx w0 0 = w0 := by rw [psgdIter]

/-- Successor step of `psgdIter`. -/
@[simp, grind =] lemma psgdIter_succ (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ)
    (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℕ → ℝ)
    (idx : ℕ → Fin n) (w0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) (k : ℕ) :
    psgdIter ν δ ρ h' x y γ idx w0 (k + 1) =
      psgdStep ν δ ρ h' x y (γ k) (idx k) (psgdIter ν δ ρ h' x y γ idx w0 k) := by rw [psgdIter]

/-- SAGA variance-reduced gradient estimator `gNew - v i + gBar`. -/
def sagaGradEstimate {W : Type*} [AddCommGroup W] (v : Fin n → W) (gBar gNew : W) (i : Fin n) : W :=
  gNew - v i + gBar

/-- Definitional formula for `sagaGradEstimate`. -/
lemma sagaGradEstimate_def {W : Type*} [AddCommGroup W] (v : Fin n → W) (gBar gNew : W)
    (i : Fin n) : sagaGradEstimate v gBar gNew i = gNew - v i + gBar := by rw [sagaGradEstimate]

/-- SAGA gradient-table single-slot update replacing `v i` by `gNew`. -/
def sagaUpdateTable {W : Type*} (v : Fin n → W) (gNew : W) (i j : Fin n) : W :=
  if j = i then gNew else v j

/-- Definitional formula for `sagaUpdateTable`. -/
lemma sagaUpdateTable_def {W : Type*} (v : Fin n → W) (gNew : W) (i j : Fin n) :
    sagaUpdateTable v gNew i j = if j = i then gNew else v j := by rw [sagaUpdateTable]

/-- Evaluating `sagaUpdateTable` at the updated index `i` returns `gNew`. -/
@[simp, grind =] lemma sagaUpdateTable_same {W : Type*} (v : Fin n → W) (gNew : W) (i : Fin n) :
    sagaUpdateTable v gNew i i = gNew := by simp [sagaUpdateTable_def]

/-- Evaluating `sagaUpdateTable` at `j ≠ i` preserves `v j`. -/
lemma sagaUpdateTable_of_ne {W : Type*} (v : Fin n → W) (gNew : W) {i j : Fin n} (h : j ≠ i) :
    sagaUpdateTable v gNew i j = v j := by simp [sagaUpdateTable_def, h]

/-- SAGA running table-average update `gBar + (n : ℝ)⁻¹ • (gNew - v i)`. -/
def sagaUpdateAvg {W : Type*} [AddCommGroup W] [Module ℝ W] (v : Fin n → W) (gBar gNew : W)
    (i : Fin n) : W :=
  gBar + (n : ℝ)⁻¹ • (gNew - v i)

/-- Definitional formula for `sagaUpdateAvg`. -/
lemma sagaUpdateAvg_def {W : Type*} [AddCommGroup W] [Module ℝ W] (v : Fin n → W)
    (gBar gNew : W) (i : Fin n) :
    sagaUpdateAvg v gBar gNew i = gBar + (n : ℝ)⁻¹ • (gNew - v i) := by rw [sagaUpdateAvg]

/-- Coupled state transition `(w, v, gBar) ↦ (wNext, vNext, gBarNext)` of projected SAGA. -/
def sagaStep (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ) (i : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    (v : Fin n → WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    (gBar : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) ×
      (Fin n → WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  let gNew := sampleClassifGrad ρ h' x y i w
  (Optimization.convexProj (classifCone ν δ ρ) (w - γ • sagaGradEstimate v gBar gNew i),
   sagaUpdateTable v gNew i, sagaUpdateAvg v gBar gNew i)

/-- Definitional formula for `sagaStep`. -/
lemma sagaStep_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (γ : ℝ) (i : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    (v : Fin n → WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    (gBar : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    sagaStep ν δ ρ h' x y γ i w v gBar =
      (Optimization.convexProj (classifCone ν δ ρ)
        (w - γ • sagaGradEstimate v gBar (sampleClassifGrad ρ h' x y i w) i),
       sagaUpdateTable v (sampleClassifGrad ρ h' x y i w) i,
       sagaUpdateAvg v gBar (sampleClassifGrad ρ h' x y i w) i) := by rw [sagaStep]

/-- Exact running-average invariant of SAGA: if `gBar` is the average of `v`, then
`sagaUpdateAvg v gBar gNew i` is the exact average of `sagaUpdateTable v gNew i`. -/
theorem sagaAvg_invariant {W : Type*} [AddCommGroup W] [Module ℝ W]
    (v : Fin n → W) (gBar gNew : W) (i : Fin n)
    (hgBar : gBar = (n : ℝ)⁻¹ • ∑ j : Fin n, v j) :
    sagaUpdateAvg v gBar gNew i = (n : ℝ)⁻¹ • ∑ j : Fin n, sagaUpdateTable v gNew i j := by
  rw [sagaUpdateAvg_def, hgBar, ← smul_add]; congr 1
  have hdiff : ∑ j : Fin n, (sagaUpdateTable v gNew i j - v j) = gNew - v i := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [sagaUpdateTable_of_ne v gNew hji, sub_self])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), sagaUpdateTable_same]
  rw [Finset.sum_sub_distrib] at hdiff; rw [← hdiff, add_sub_cancel]

/-- Exact unbiasedness of the SAGA gradient estimator: under uniform sampling over `Fin n`, the
uniform average of `sagaGradEstimate` equals the full gradient `classifGrad`. -/
theorem sagaGradEstimate_unbiased [NeZero n] (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (v : Fin n → WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    (gBar w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    (hgBar : gBar = (n : ℝ)⁻¹ • ∑ j : Fin n, v j) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, sagaGradEstimate v gBar (sampleClassifGrad ρ h' x y i w) i =
      classifGrad ρ h' x y w := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [sagaGradEstimate_def]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_add, smul_sub, ← hgBar, ← Nat.cast_smul_eq_nsmul ℝ n gBar, smul_smul,
    inv_mul_cancel₀ hn_ne, one_smul, sub_add_cancel, ← classifGrad_eq_avg_sampleClassifGrad]

/-- Zero-variance property of SAGA at a stationary table: when every table slot stores
`sampleClassifGrad ρ h' x y j wStar` and `gBar` is the table average, `sagaGradEstimate` equals
the exact full gradient `classifGrad ρ h' x y wStar` deterministically for every sample `i`. -/
theorem sagaGradEstimate_zero_variance_at_table (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (v : Fin n → WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    (gBar wStar : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))
    (hv : ∀ j : Fin n, v j = sampleClassifGrad ρ h' x y j wStar)
    (hgBar : gBar = (n : ℝ)⁻¹ • ∑ j : Fin n, v j) (i : Fin n) :
    sagaGradEstimate v gBar (sampleClassifGrad ρ h' x y i wStar) i =
      classifGrad ρ h' x y wStar := by
  rw [sagaGradEstimate_def, hv i, sub_self, zero_add, hgBar, classifGrad_eq_avg_sampleClassifGrad]
  exact congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ ↦ hv j)

end StochasticAndSAGA

end Papers.arxiv_2410_12677

end

end

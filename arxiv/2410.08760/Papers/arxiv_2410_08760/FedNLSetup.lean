module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Burlachenko, Peter Richtárik,
   "Unlocking FedNL: Self-Contained Compute-Optimized Implementation", arXiv:2410.08760 (v1),
   https://arxiv.org/abs/2410.08760. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# FedNL Problem Setup, Assumptions, and Algorithm Variants

Formalizes Eq. (1) (`finiteSumObj`), Assumptions 1.1–1.2 (`StrongConvexOn` and Hessian
Lipschitzness via `Matrix.l2OpNorm`, Frobenius `Matrix.Norms.Frobenius`, and `Matrix.entryMaxNorm`),
spectral clamping `[H]_μ`, Option 2(b) regularization, and baseline algorithms `FedNL`
(Algorithm 1), `FedNL-LS` (Algorithm 2), and `FedNL-PP` (Algorithm 3) from Konstantin Burlachenko
and Peter Richtárik, *"Unlocking FedNL: Self-Contained Compute-Optimized Implementation"*
(`arXiv:2410.08760v1`).

## Main declarations

- `finiteSumObj`, `hasGradientAt_finiteSumObj`, `gradient_finiteSumObj`, `contDiff_finiteSumObj`,
  `euclidHessian_finiteSumObj`, `strongConvexOn_finiteSumObj`, `strongConvexOn_finiteSumObj_const`.
- `euclidHessian_isHermitian`, `strongConvexOn_iff_hessian_sub_posSemidef`.
- `entryMaxNorm_le_l2OpNorm`, `l2OpNorm_le_frobeniusNorm`, `entryMaxNorm_le_frobeniusNorm`,
  `HasHessianLipschitzConstants`, `hasHessianLipschitzConstants_of_frob`.
- `symmEigenClamp`, `symmEigenClamp_sub_posSemidef`, `symmEigenClamp_posDef`,
  `isUnit_symmEigenClamp`, `symmEigenClamp_eq_self`, `posDef_hessShift_add_frobErr`.
- `FedNLIterate`, `FedNLOption`, `FedNLStep`, `fedNLStep_preserves_HServer`,
  `fedNLStep_preserves_isHermitian`, `fedNLStep_exists`.
- `fedNLLSDir`, `FedNLLSStep`, `fedNLLSStep_preserves_HServer`,
  `fedNLLSStep_preserves_isHermitian`, `armijo_backtrack_terminates`, `fedNLLSStep_exists`,
  `alg_FedNL_LS_unnegated_dir_fails`.
- `FedNLPPIterate`, `fedNLPPInit`, `fedNLPPStep`, `FedNLPPIterate.HasServerInvariants`,
  `FedNLPPIterate.HasLocalHessianInvariants`, `fedNLPPInit_hasServerInvariants`,
  `fedNLPPStep_preserves_serverInvariants`, `FedNLPPTransition`, `fedNLPPTransition_sound`,
  `fedNLPPSeq`, `fedNLPPSeq_hasServerInvariants`, `fedNLPPSeq_init_hasServerInvariants`,
  `fedNLPPSeq_posDef_hessShift`.

## Source correspondence

Anchored to `fednl-in-practice.tex` (`arXiv:2410.08760v1`):
Section 1 (Eq. (1), Assumptions 1.1–1.2), Section 2 (Algorithm 1, `FedNL`), and Appendix A
(Algorithm 2, `FedNL-LS`; Algorithm 3, `FedNL-PP`). See `README.md` (`Formalization Notes`)
for the Algorithm 2 search-direction sign repair (`fedNLLSDir`, `alg_FedNL_LS_unnegated_dir_fails`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_08760

open Filter Matrix Optimization PaperLib.Optimization.FirstOrder Set TauCeti.PDE Topology
open scoped InnerProductSpace

/-! ### Section 1: Finite-Sum Objective (`finiteSumObj`, Eq. 1) -/

section FiniteSumObjective

/-- Finite-sum objective `f(x) = n⁻¹ ∑ i, f_i(x)` (Eq. 1). -/
def finiteSumObj {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Definitional unfolding of `finiteSumObj`. -/
theorem finiteSumObj_def {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (x : E) :
    finiteSumObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by rfl

/-- Gradient of `finiteSumObj f` as the average of local gradients. -/
theorem hasGradientAt_finiteSumObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} {f : Fin n → E → ℝ}
    {g : Fin n → E} {x : E} (hg : ∀ i : Fin n, HasGradientAt (f i) (g i) x) :
    HasGradientAt (finiteSumObj f) ((n : ℝ)⁻¹ • ∑ i : Fin n, g i) x := by
  have hsum : HasFDerivAt (finiteSumObj f)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (g i)) x := by
    rw [show finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y from
      funext (finiteSumObj_def f)]
    exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg i)).const_mul (n : ℝ)⁻¹
  rw [show (n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (g i) =
    innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, g i) by ext v; simp] at hsum
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsum

/-- Gradient formula for `finiteSumObj f` for locally differentiable `f i`. -/
theorem gradient_finiteSumObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} {f : Fin n → E → ℝ} {x : E}
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (f i) x) :
    gradient (finiteSumObj f) x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x :=
  (hasGradientAt_finiteSumObj fun i ↦ (hf i).hasGradientAt).gradient

/-- Smoothness transfer to `finiteSumObj f`. -/
theorem contDiff_finiteSumObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {n : ℕ} {f : Fin n → E → ℝ} (hf : ∀ i : Fin n, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (finiteSumObj f) := by
  rw [show finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y from
    funext (finiteSumObj_def f)]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ hf i)

/-- Hessian of `finiteSumObj f` as the average of local Hessians for `C^2` local costs. -/
theorem euclidHessian_finiteSumObj {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i)) (x : EuclideanSpace ℝ (Fin d)) :
    euclidHessian (finiteSumObj f) x = (n : ℝ)⁻¹ • ∑ i : Fin n, euclidHessian (f i) x := by
  have hfd : ∀ y, fderiv ℝ (finiteSumObj f) y =
      (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) y := fun y ↦ by
    rw [show finiteSumObj f = fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z from
      funext (finiteSumObj_def f)]
    exact ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hf i).differentiable (by norm_num) y).hasFDerivAt).const_mul (n : ℝ)⁻¹).fderiv
  have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fderiv ℝ (f i)) x := fun i ↦
    ((hf i).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  ext a b; simp only [euclidHessian_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single b (1 : ℝ)
  rw [show (fun y ↦ fderiv ℝ (finiteSumObj f) y ej) =
    fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, fderiv ℝ (f i) y ej by ext y; simp [hfd y]]
  simpa [smul_apply, sum_apply, ej] using DFunLike.congr_fun ((HasFDerivAt.fun_sum
    (u := Finset.univ) fun i _ ↦ ((hdiff i).clm_apply
      (differentiableAt_const ej)).hasFDerivAt).const_mul (n : ℝ)⁻¹).fderiv
    (EuclideanSpace.single a (1 : ℝ))

/-- Strong convexity of `finiteSumObj f` from strong convexity parameters `m i` on `f i`. -/
theorem strongConvexOn_finiteSumObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : Fin n → E → ℝ} {m : Fin n → ℝ}
    (hf : ∀ i : Fin n, StrongConvexOn Set.univ (m i) (f i)) :
    StrongConvexOn Set.univ ((n : ℝ)⁻¹ * ∑ i : Fin n, m i) (finiteSumObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    by simpa [smul_eq_mul] using (hf i).2 (mem_univ x) (mem_univ y) ha hb hab)
    (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  simp only [finiteSumObj_def, smul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hmul ⊢
  linarith

/-- If `1 ≤ n` and each `f i` is `μ`-strongly convex, `finiteSumObj f` is `μ`-strongly convex. -/
theorem strongConvexOn_finiteSumObj_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) {f : Fin n → E → ℝ} {μ : ℝ}
    (hf : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i)) :
    StrongConvexOn Set.univ μ (finiteSumObj f) := by
  simpa [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)] using
    strongConvexOn_finiteSumObj hf

end FiniteSumObjective

/-! ### Section 2: Assumption 1 (`asm:1`) — Strong Convexity and Hessian PSD Equivalence -/

section AssumptionOne
variable {d : ℕ}

private lemma isHermitian_smul_one (r : ℝ) :
    (r • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian]; ext a b; by_cases hab : a = b <;> simp [hab, eq_comm]

private lemma dotProduct_self_eq_norm_sq (v : Fin d → ℝ) : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v i * v i = ‖v i‖ ^ 2; rw [Real.norm_eq_abs, sq_abs, sq]

private lemma isHermitian_finSum {k r : ℕ} {M : Fin k → Matrix (Fin r) (Fin r) ℝ}
    (hM : ∀ i : Fin k, (M i).IsHermitian) : (∑ i : Fin k, M i).IsHermitian := by
  rw [Matrix.IsHermitian]; ext a b; simp only [Matrix.conjTranspose_apply, Matrix.sum_apply,
    star_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hM i).apply a b

/-- Symmetry (Hermitianness) of `euclidHessian f x` for any `C^2` function. -/
theorem euclidHessian_isHermitian {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) : (euclidHessian f x).IsHermitian := by
  have hsymm := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : ∀ v w : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := fun v w ↦ by
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hcomp := (ev.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    dsimp only [Function.comp_def] at hcomp; exact DFunLike.congr_fun hcomp w
  ext i j; rw [Matrix.conjTranspose_apply, star_trivial, euclidHessian_apply,
    euclidHessian_apply, heq, heq, hsymm.eq]

/-- **Assumption 1 equivalence**: for `f ∈ C^2`, `StrongConvexOn Set.univ μ f` holds iff
`∇² f(x) - μ I` is positive semidefinite at every `x ∈ ℝ^d`. -/
theorem strongConvexOn_iff_hessian_sub_posSemidef {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        (euclidHessian f x - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have hdiff : ∀ z, DifferentiableAt ℝ f z := fun z ↦ hf.differentiable (by norm_num) z
  constructor
  · intro hsc x
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((euclidHessian_isHermitian hf x).sub (isHermitian_smul_one μ)) fun v ↦ ?_
    let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ (hdiff z).hasGradientAt)).mp hsc
    have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        μ * ‖ξ‖ ^ 2 ≤ slope (fun s : ℝ ↦ fderiv ℝ f (x + s • ξ) ξ) 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : (0 : ℝ) < t := mem_Ioi.mp ht
      have hg : ∀ z, ⟪gradient f z, ξ⟫_ℝ = fderiv ℝ f z ξ := fun z ↦ by
        rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
      have hsub := hmono x (mem_univ x) (x + t • ξ) (mem_univ _)
      rw [add_sub_cancel_left, inner_sub_left, inner_smul_right, inner_smul_right, hg, hg,
        ← mul_sub, norm_smul, Real.norm_of_nonneg htpos.le, mul_pow] at hsub
      rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff₀ htpos,
        show μ * ‖ξ‖ ^ 2 * t = (μ * (t ^ 2 * ‖ξ‖ ^ 2)) / t by field_simp [htpos.ne'],
        div_le_iff₀ htpos]; linarith
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]
    exact sub_nonneg.mpr <| ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
      (second_deriv_line_eq_quadForm isOpen_univ (mem_univ x) hf.contDiffOn ξ).2).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t ht ↦ ne_of_gt (mem_Ioi.mp ht))) hge
  · intro hpsd; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let v := y - x
    let g : ℝ → ℝ := fun t ↦ fderiv ℝ f (x + t • v) v
    let g' : ℝ → ℝ := fun t ↦ v.ofLp ⬝ᵥ (euclidHessian f (x + t • v) *ᵥ v.ofLp)
    have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f ((x + t • v) + s • v) v)
          (g' t) (t - t) := by simpa only [sub_self] using
        (second_deriv_line_eq_quadForm isOpen_univ (mem_univ (x + t • v)) hf.contDiffOn v).2
      convert hline.comp (h := fun s : ℝ ↦ s - t) t ((hasDerivAt_id t).sub_const t) using 1
      · ext s; dsimp [g, Function.comp_def]
        rw [show x + t • v + (s - t) • v = x + s • v by module]
      · simp
    have hconv := (strongConvexOn_of_deriv2_ge convex_univ (m := μ * ‖v‖ ^ 2)
      (fun t _ ↦ (hdiff (x + t • v)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const v).const_add x))
      (fun t _ ↦ hg' t) fun t _ ↦ by
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd (x + t • v))).2 v.ofLp
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq,
          WithLp.toLp_ofLp] at hq
        dsimp only [g']; linarith).2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
    have hcomb : x + (a • (0 : ℝ) + b • (1 : ℝ)) • v = a • x + b • y := by
      have ha1 : a = 1 - b := by linarith
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, v, ha1]; module
    dsimp only [Function.comp_def] at hconv; rw [hcomb] at hconv
    simp only [zero_smul, add_zero, one_smul, v, add_sub_cancel, smul_eq_mul, zero_sub,
      norm_neg, norm_one, one_pow, mul_one] at hconv
    rw [norm_sub_rev x y]; simpa only [smul_eq_mul] using hconv.trans_eq (by ring)

end AssumptionOne

/-! ### Section 3: Matrix Norms and Assumption 2 (`asm:2`) -/

section MatrixNormsAndAssumptionTwo

open scoped Matrix.Norms.Frobenius

/-- Entrywise max norm `Matrix.entryMaxNorm` is bounded above by `Matrix.l2OpNorm`. -/
theorem entryMaxNorm_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix.entryMaxNorm A ≤ Matrix.l2OpNorm A :=
  (Matrix.entryMaxNorm_le_iff A).mpr ⟨Matrix.l2OpNorm_nonneg A, fun i j ↦ by
    simpa [Real.norm_eq_abs] using Matrix.norm_entry_le_l2OpNorm A i j⟩

/-- Spectral norm `Matrix.l2OpNorm` is bounded above by the canonical Frobenius norm. -/
theorem l2OpNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix.l2OpNorm A ≤ ‖A‖ := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  have hsq : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]
  rw [EuclideanSpace.norm_sq_eq, mul_pow, hsq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show (Matrix.toEuclideanRectCLM A x).ofLp i = ∑ j : n, A i j * x.ofLp j from rfl,
    Real.norm_eq_abs, sq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j)
    (fun j ↦ x.ofLp j)).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]

/-- Entrywise max norm `Matrix.entryMaxNorm` is bounded above by the Frobenius norm. -/
theorem entryMaxNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : Matrix.entryMaxNorm A ≤ ‖A‖ :=
  (Matrix.entryMaxNorm_le_iff A).mpr ⟨norm_nonneg A, fun i j ↦ by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm A i j⟩

/-- Assumption 2 (`asm:2`): local costs are `C^2` and their Hessians satisfy nonnegative
Lipschitz bounds `(LStar, LF, LInf)` in spectral, Frobenius, and entrywise max norms. -/
def HasHessianLipschitzConstants {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (LStar LF LInf : ℝ) : Prop :=
  0 ≤ LStar ∧ 0 ≤ LF ∧ 0 ≤ LInf ∧ (∀ i : Fin n, ContDiff ℝ 2 (f i)) ∧
  ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
    let D := euclidHessian (f i) x - euclidHessian (f i) y
    Matrix.l2OpNorm D ≤ LStar * ‖x - y‖ ∧ ‖D‖ ≤ LF * ‖x - y‖ ∧
      Matrix.entryMaxNorm D ≤ LInf * ‖x - y‖

@[simp, grind =] theorem hasHessianLipschitzConstants_iff {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (LStar LF LInf : ℝ) :
    HasHessianLipschitzConstants f LStar LF LInf ↔
      0 ≤ LStar ∧ 0 ≤ LF ∧ 0 ≤ LInf ∧ (∀ i : Fin n, ContDiff ℝ 2 (f i)) ∧
      ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
        Matrix.l2OpNorm (euclidHessian (f i) x - euclidHessian (f i) y) ≤ LStar * ‖x - y‖ ∧
        ‖euclidHessian (f i) x - euclidHessian (f i) y‖ ≤ LF * ‖x - y‖ ∧
        Matrix.entryMaxNorm (euclidHessian (f i) x - euclidHessian (f i) y) ≤
          LInf * ‖x - y‖ := by rfl

/-- Frobenius Hessian Lipschitz continuity with `0 ≤ LF` yields `(LF, LF, LF)` in
Assumption 2. -/
theorem hasHessianLipschitzConstants_of_frob {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {LF : ℝ} (hLF : 0 ≤ LF)
    (hf_smooth : ∀ i : Fin n, ContDiff ℝ 2 (f i))
    (hf : ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
      ‖euclidHessian (f i) x - euclidHessian (f i) y‖ ≤ LF * ‖x - y‖) :
    HasHessianLipschitzConstants f LF LF LF := by
  rw [hasHessianLipschitzConstants_iff]
  exact ⟨hLF, hLF, hLF, hf_smooth, fun i x y ↦
    ⟨(l2OpNorm_le_frobeniusNorm _).trans (hf i x y), hf i x y,
      (entryMaxNorm_le_frobeniusNorm _).trans (hf i x y)⟩⟩

end MatrixNormsAndAssumptionTwo

/-! ### Section 4a: Spectral Clamping `[H]_μ` and Option 2(b) Regularization -/

section MatrixRegularization

open scoped Matrix.Norms.Frobenius

variable {d : ℕ}

/-- Spectral eigenvalue clamping `[H]_μ` of a symmetric matrix `H` to `[μ, ∞)`. -/
def symmEigenClamp (μ : ℝ) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hH.eigenvectorUnitary
    (Matrix.diagonal fun i ↦ max (hH.eigenvalues i) μ)

theorem symmEigenClamp_def (μ : ℝ) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    symmEigenClamp μ hH = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
      hH.eigenvectorUnitary (Matrix.diagonal fun i ↦ max (hH.eigenvalues i) μ) := by rfl

private lemma smul_one_eq_conjDiag (μ : ℝ) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    μ • (1 : Matrix (Fin d) (Fin d) ℝ) = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
      hH.eigenvectorUnitary (Matrix.diagonal fun _ ↦ μ) := by
  have hdiag : μ • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ ↦ μ := by
    ext i j; simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [← hdiag, map_smul, map_one]

/-- The spectrally clamped matrix `[H]_μ` is Hermitian. -/
theorem symmEigenClamp_isHermitian (μ : ℝ) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    (symmEigenClamp μ hH).IsHermitian := by
  rw [symmEigenClamp_def, Unitary.conjStarAlgAut_apply, Matrix.IsHermitian]
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, mul_assoc]

/-- The shifted clamped matrix `[H]_μ - μ I` is positive semidefinite. -/
theorem symmEigenClamp_sub_posSemidef (μ : ℝ) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    (symmEigenClamp μ hH - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  rw [symmEigenClamp_def, smul_one_eq_conjDiag μ hH, ← map_sub,
    show Matrix.diagonal (fun i ↦ max (hH.eigenvalues i) μ) - Matrix.diagonal (fun _ ↦ μ) =
      Matrix.diagonal (fun i ↦ max (hH.eigenvalues i) μ - μ) by
      ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp,
    Unitary.conjStarAlgAut_apply]
  exact Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff.mpr
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (le_max_right _ _))

/-- For `0 < μ`, `[H]_μ` is positive definite. -/
theorem symmEigenClamp_posDef {μ : ℝ} (hμ : 0 < μ) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : (symmEigenClamp μ hH).PosDef := by
  rw [symmEigenClamp_def, Unitary.conjStarAlgAut_apply]
  exact Unitary.isUnit_coe.posDef_star_right_conjugate_iff.mpr
    (Matrix.posDef_diagonal_iff.mpr fun i ↦ lt_of_lt_of_le hμ (le_max_right _ _))

/-- For `0 < μ`, `[H]_μ` is invertible. -/
theorem isUnit_symmEigenClamp {μ : ℝ} (hμ : 0 < μ) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : IsUnit (symmEigenClamp μ hH) := (symmEigenClamp_posDef hμ hH).isUnit

/-- If `H - μ I` is already positive semidefinite, then `[H]_μ = H`. -/
theorem symmEigenClamp_eq_self {μ : ℝ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (hpsd : (H - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    symmEigenClamp μ hH = H := by
  have hspec : H = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hH.eigenvectorUnitary
      (Matrix.diagonal hH.eigenvalues) := by simpa [Function.comp_def] using hH.spectral_theorem
  have hsub : H - μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hH.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ hH.eigenvalues i - μ) := by
    conv_lhs => rw [hspec, smul_one_eq_conjDiag μ hH, ← map_sub]
    congr 1; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  rw [hsub, Unitary.conjStarAlgAut_apply] at hpsd
  have heig : ∀ i, μ ≤ hH.eigenvalues i := fun i ↦ sub_nonneg.mp <|
    Matrix.posSemidef_diagonal_iff.mp
      (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff.mp hpsd) i
  rw [symmEigenClamp_def]; conv_rhs => rw [hspec]
  congr 2; ext i; exact max_eq_left (heig i)

private lemma abs_dotProduct_mulVec_le_l2OpNorm (E : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    |v ⬝ᵥ (E *ᵥ v)| ≤ Matrix.l2OpNorm E * (v ⬝ᵥ v) := by
  let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hinner : v ⬝ᵥ (E *ᵥ v) = ⟪ξ, Matrix.toEuclideanRectCLM E ξ⟫_ℝ := by
    rw [PiLp.inner_apply]; simp only [dotProduct, Matrix.mulVec, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_comm]; rfl
  have hop := (Matrix.toEuclideanRectCLM E).le_opNorm ξ
  rw [← Matrix.l2OpNorm_def] at hop; rw [hinner, dotProduct_self_eq_norm_sq]
  calc |⟪ξ, Matrix.toEuclideanRectCLM E ξ⟫_ℝ|
      ≤ ‖ξ‖ * ‖Matrix.toEuclideanRectCLM E ξ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (Matrix.l2OpNorm E * ‖ξ‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
    _ = Matrix.l2OpNorm E * ‖ξ‖ ^ 2 := by ring

private lemma posSemidef_add_frobenius_norm_smul_one {H A : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (hA : A.IsHermitian) :
    (H - A + ‖H - A‖ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  set E := H - A
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((hH.sub hA).add (isHermitian_smul_one _)) fun v ↦ ?_
  have hle := (abs_le.mp (abs_dotProduct_mulVec_le_l2OpNorm E v)).1
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j)
  have hmul := mul_le_mul_of_nonneg_right (l2OpNorm_le_frobeniusNorm E) hvv
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith

/-- **Option 2(b) regularization positivity**: averaging Hermitian local estimates `H_i` and
Frobenius errors `l_i = ‖H_i - ∇² f_i(x)‖` around a `μ`-strongly convex objective (`0 < μ`)
yields `H + l I - μ I ⪰ 0`, `H + l I ≻ 0`, and invertibility. -/
theorem posDef_hessShift_add_frobErr {n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i)) {HLocal : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hHLocal : ∀ i : Fin n, (HLocal i).IsHermitian) {x : EuclideanSpace ℝ (Fin d)}
    {μ : ℝ} (hμ : 0 < μ) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H = (n : ℝ)⁻¹ • ∑ i : Fin n, HLocal i) {l : ℝ}
    (hl : l = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖HLocal i - euclidHessian (f i) x‖)
    (hSC : (euclidHessian (finiteSumObj f) x -
      μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    (H + l • (1 : Matrix (Fin d) (Fin d) ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
    (H + l • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
    IsUnit (H + l • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let D := euclidHessian (finiteSumObj f) x
  have hdiff : (H + l • (1 : Matrix (Fin d) (Fin d) ℝ) - D).PosSemidef := by
    rw [show H + l • (1 : Matrix (Fin d) (Fin d) ℝ) - D = (n : ℝ)⁻¹ • ∑ i : Fin n,
        (HLocal i - euclidHessian (f i) x + ‖HLocal i - euclidHessian (f i) x‖ •
          (1 : Matrix (Fin d) (Fin d) ℝ)) by
      rw [hH, hl, show D = (n : ℝ)⁻¹ • ∑ i : Fin n, euclidHessian (f i) x from
        euclidHessian_finiteSumObj hf x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul (s := Finset.univ)]
      simp only [smul_add, smul_sub, smul_smul]; abel]
    exact (Matrix.posSemidef_sum Finset.univ fun i _ ↦
      posSemidef_add_frobenius_norm_smul_one (hHLocal i)
        (euclidHessian_isHermitian (hf i) x)).smul (by positivity)
  have hsub : (H + l • (1 : Matrix (Fin d) (Fin d) ℝ) -
      μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    rw [show H + l • (1 : Matrix (Fin d) (Fin d) ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (H + l • 1 - D) + (D - μ • 1) by abel]; exact hdiff.add hSC
  have hpd : (H + l • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
    rw [show H + l • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (H + l • 1 - μ • 1) + μ • (1 : Matrix (Fin d) (Fin d) ℝ) by abel]
    exact Matrix.PosDef.posSemidef_add hsub (Matrix.PosDef.one.smul hμ)
  exact ⟨hsub, hpd, hpd.isUnit⟩

end MatrixRegularization

/-! ### Section 4b: Algorithm 1 (`FedNL`) and Algorithm 2 (`FedNL-LS`) -/

section FedNLAndLineSearch

open scoped Matrix.Norms.Frobenius

/-- Iterate data of Algorithms 1 (`FedNL`) and 2 (`FedNL-LS`). -/
@[ext] structure FedNLIterate (n d : ℕ) where
  /-- Current global iterate `x^k`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Local Hessian estimates `H_i^k` at clients `i : Fin n`. -/
  HLocal : Fin n → Matrix (Fin d) (Fin d) ℝ
  /-- Server aggregate Hessian estimate `H^k`. -/
  HServer : Matrix (Fin d) (Fin d) ℝ

/-- Choice of Hessian regularization in Algorithm 1 (`alg:FedNL` line 11). -/
inductive FedNLOption : Type
  /-- Option 1(a): spectral eigenvalue clamping `[H^k]_μ`. -/
  | eigenClamp (μ : ℝ)
  /-- Option 2(b): Frobenius error shift `H^k + l^k I`. -/
  | frobShift

/-- One-step transition predicate for Algorithm 1 (`alg:FedNL`, L343–360) with standing domain,
parameter (`1 ≤ n`, `0 ≤ α`, `0 < μ`), `C^2` smoothness, Hermitian, and `StrongConvexOn`
non-singularity guards. -/
def FedNLStep {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (opt : FedNLOption) (prev next : FedNLIterate n d) : Prop :=
  1 ≤ n ∧ 0 ≤ α ∧ (∀ i : Fin n, ContDiff ℝ 2 (f i)) ∧
  (∀ i : Fin n, (prev.HLocal i).IsHermitian) ∧
  prev.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, prev.HLocal i ∧
  (∀ i, next.HLocal i =
    prev.HLocal i + α • C i (euclidHessian (f i) prev.x - prev.HLocal i)) ∧
  next.HServer = prev.HServer + α • ((n : ℝ)⁻¹ •
    ∑ i, C i (euclidHessian (f i) prev.x - prev.HLocal i)) ∧
  match opt with
  | .eigenClamp μ => 0 < μ ∧ ∃ hH : prev.HServer.IsHermitian, next.x = prev.x - WithLp.toLp 2
      ((symmEigenClamp μ hH)⁻¹ *ᵥ (gradient (finiteSumObj f) prev.x).ofLp)
  | .frobShift =>
      (∃ μ : ℝ, 0 < μ ∧ StrongConvexOn Set.univ μ (finiteSumObj f)) ∧
      let l := (n : ℝ)⁻¹ * ∑ i, ‖prev.HLocal i - euclidHessian (f i) prev.x‖
      next.x = prev.x - WithLp.toLp 2 ((prev.HServer +
        l • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ (gradient (finiteSumObj f) prev.x).ofLp)

@[simp, grind =] theorem fedNLStep_iff {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (opt : FedNLOption) (prev next : FedNLIterate n d) :
    FedNLStep f α C opt prev next ↔
      (1 ≤ n ∧ 0 ≤ α ∧ (∀ i : Fin n, ContDiff ℝ 2 (f i)) ∧
      (∀ i : Fin n, (prev.HLocal i).IsHermitian) ∧
      prev.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, prev.HLocal i ∧
      (∀ i, next.HLocal i =
        prev.HLocal i + α • C i (euclidHessian (f i) prev.x - prev.HLocal i)) ∧
      next.HServer = prev.HServer + α • ((n : ℝ)⁻¹ •
        ∑ i, C i (euclidHessian (f i) prev.x - prev.HLocal i)) ∧
      match opt with
      | .eigenClamp μ => 0 < μ ∧ ∃ hH : prev.HServer.IsHermitian,
          next.x = prev.x - WithLp.toLp 2 ((symmEigenClamp μ hH)⁻¹ *ᵥ
            (gradient (finiteSumObj f) prev.x).ofLp)
      | .frobShift =>
          (∃ μ : ℝ, 0 < μ ∧ StrongConvexOn Set.univ μ (finiteSumObj f)) ∧
          let l := (n : ℝ)⁻¹ * ∑ i, ‖prev.HLocal i - euclidHessian (f i) prev.x‖
          next.x = prev.x - WithLp.toLp 2 ((prev.HServer + l • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
            *ᵥ (gradient (finiteSumObj f) prev.x).ofLp)) := by rfl

/-- `FedNLStep` preserves `H^k = n⁻¹ ∑ H_i^k`. -/
theorem fedNLStep_preserves_HServer {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ} {C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {opt : FedNLOption} {prev next : FedNLIterate n d}
    (hstep : FedNLStep f α C opt prev next) :
    next.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, next.HLocal i := by
  rcases (fedNLStep_iff f α C opt prev next).mp hstep with
    ⟨_, _, _, _, hinv, hloc, hsrv, _⟩
  rw [hsrv, hinv, Finset.sum_congr rfl fun i _ ↦ hloc i, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, smul_smul, smul_smul, mul_comm α (n : ℝ)⁻¹]

/-- If the compression operators `C i` preserve Hermitianness, then `FedNLStep` preserves
local Hermitian estimates `H_i`. -/
theorem fedNLStep_preserves_isHermitian {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ} {C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hC : ∀ (i : Fin n) (M : Matrix (Fin d) (Fin d) ℝ), M.IsHermitian → (C i M).IsHermitian)
    {opt : FedNLOption} {prev next : FedNLIterate n d}
    (hstep : FedNLStep f α C opt prev next) :
    ∀ i : Fin n, (next.HLocal i).IsHermitian := by
  rcases (fedNLStep_iff f α C opt prev next).mp hstep with
    ⟨_, _, hf, hHLocal, _, hloc, _, _⟩
  intro i; rw [hloc i]
  exact (hHLocal i).add ((hC i _ ((euclidHessian_isHermitian (hf i) prev.x).sub
    (hHLocal i))).smul (star_trivial α))

/-- **Algorithm 1 step existence and matrix invertibility**: under the standing guards, there
exists `next : FedNLIterate n d` satisfying `FedNLStep`, and the inverted matrix (`[H^k]_μ` or
`H^k + l^k I`) is `IsUnit` (`PosDef` for Option 2(b)). -/
theorem fedNLStep_exists {n d : ℕ} (hn : 1 ≤ n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i))
    {α : ℝ} (hα : 0 ≤ α)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (opt : FedNLOption)
    (hopt : match opt with
      | .eigenClamp μ => 0 < μ
      | .frobShift => ∃ μ : ℝ, 0 < μ ∧ StrongConvexOn Set.univ μ (finiteSumObj f))
    (prev : FedNLIterate n d) (hHLocal : ∀ i : Fin n, (prev.HLocal i).IsHermitian)
    (hHSrv : prev.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, prev.HLocal i) :
    ∃ next : FedNLIterate n d, FedNLStep f α C opt prev next ∧
      match opt with
      | .eigenClamp μ => ∃ hH : prev.HServer.IsHermitian, IsUnit (symmEigenClamp μ hH)
      | .frobShift =>
          let l := (n : ℝ)⁻¹ * ∑ i, ‖prev.HLocal i - euclidHessian (f i) prev.x‖
          (prev.HServer + l • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
            IsUnit (prev.HServer + l • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hH : prev.HServer.IsHermitian := by
    rw [hHSrv]; exact (isHermitian_finSum hHLocal).smul (star_trivial (n : ℝ)⁻¹)
  cases opt with
  | eigenClamp μ =>
    have hμ : 0 < μ := hopt
    let next : FedNLIterate n d :=
      { x := prev.x - WithLp.toLp 2
          ((symmEigenClamp μ hH)⁻¹ *ᵥ (gradient (finiteSumObj f) prev.x).ofLp)
        HLocal := fun i ↦
          prev.HLocal i + α • C i (euclidHessian (f i) prev.x - prev.HLocal i)
        HServer := prev.HServer + α • ((n : ℝ)⁻¹ •
          ∑ i, C i (euclidHessian (f i) prev.x - prev.HLocal i)) }
    exact ⟨next, ⟨hn, hα, hf, hHLocal, hHSrv, fun _ ↦ rfl, rfl, hμ, hH, rfl⟩,
      ⟨hH, isUnit_symmEigenClamp hμ hH⟩⟩
  | frobShift =>
    rcases hopt with ⟨μ, hμ, hsc⟩
    let l : ℝ := (n : ℝ)⁻¹ * ∑ i, ‖prev.HLocal i - euclidHessian (f i) prev.x‖
    let next : FedNLIterate n d :=
      { x := prev.x - WithLp.toLp 2 ((prev.HServer + l • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ
          (gradient (finiteSumObj f) prev.x).ofLp)
        HLocal := fun i ↦
          prev.HLocal i + α • C i (euclidHessian (f i) prev.x - prev.HLocal i)
        HServer := prev.HServer + α • ((n : ℝ)⁻¹ •
          ∑ i, C i (euclidHessian (f i) prev.x - prev.HLocal i)) }
    have hinv := posDef_hessShift_add_frobErr hf hHLocal hμ hHSrv rfl
      ((strongConvexOn_iff_hessian_sub_posSemidef (contDiff_finiteSumObj hf)).mp hsc prev.x)
    exact ⟨next, ⟨hn, hα, hf, hHLocal, hHSrv, fun _ ↦ rfl, rfl, ⟨μ, hμ, hsc⟩, rfl⟩,
      ⟨hinv.2.1, hinv.2.2⟩⟩

/-- Corrected Newton-type descent direction `d^k = -[H^k]_μ^{-1} ∇ f(x^k)` for `FedNL-LS`. -/
def fedNLLSDir {d : ℕ} (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    EuclideanSpace ℝ (Fin d) :=
  -WithLp.toLp 2 ((symmEigenClamp μ hH)⁻¹ *ᵥ (gradient f x).ofLp)

theorem fedNLLSDir_def {d : ℕ} (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    fedNLLSDir μ f x hH =
      -WithLp.toLp 2 ((symmEigenClamp μ hH)⁻¹ *ᵥ (gradient f x).ofLp) := by rfl

/-- One-step transition predicate for corrected Algorithm 2 (`alg:FedNL-LS`, L856–876) with
parameter (`1 ≤ n`, `0 ≤ α`, `0 < μ`, `c ∈ (0, 1/2]`, `γ ∈ (0, 1)`), `C^2` smoothness, and
Hermitian guards. -/
def FedNLLSStep {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α μ c γ : ℝ)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (prev next : FedNLIterate n d) : Prop :=
  1 ≤ n ∧ 0 ≤ α ∧ 0 < μ ∧ c ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
  (∀ i : Fin n, ContDiff ℝ 2 (f i)) ∧
  (∀ i : Fin n, (prev.HLocal i).IsHermitian) ∧
  prev.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, prev.HLocal i ∧
  ∃ (hH : prev.HServer.IsHermitian) (s : ℕ),
    let dir := fedNLLSDir μ (finiteSumObj f) prev.x hH
    let φ : ℝ → ℝ := fun t ↦ finiteSumObj f (prev.x + t • dir)
    SatisfiesArmijo φ c (γ ^ s) ∧ (∀ s' < s, ¬ SatisfiesArmijo φ c (γ ^ s')) ∧
    next.x = prev.x + (γ ^ s) • dir ∧
    (∀ i, next.HLocal i = prev.HLocal i + α • C i (euclidHessian (f i) prev.x - prev.HLocal i)) ∧
    next.HServer = prev.HServer + α • ((n : ℝ)⁻¹ •
      ∑ i, C i (euclidHessian (f i) prev.x - prev.HLocal i))

@[simp, grind =] theorem fedNLLSStep_iff {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α μ c γ : ℝ)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (prev next : FedNLIterate n d) :
    FedNLLSStep f α μ c γ C prev next ↔
      1 ≤ n ∧ 0 ≤ α ∧ 0 < μ ∧ c ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ i : Fin n, ContDiff ℝ 2 (f i)) ∧
      (∀ i : Fin n, (prev.HLocal i).IsHermitian) ∧
      prev.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, prev.HLocal i ∧
      ∃ (hH : prev.HServer.IsHermitian) (s : ℕ),
        let dir := fedNLLSDir μ (finiteSumObj f) prev.x hH
        let φ : ℝ → ℝ := fun t ↦ finiteSumObj f (prev.x + t • dir)
        SatisfiesArmijo φ c (γ ^ s) ∧ (∀ s' < s, ¬ SatisfiesArmijo φ c (γ ^ s')) ∧
        next.x = prev.x + (γ ^ s) • dir ∧
        (∀ i, next.HLocal i =
          prev.HLocal i + α • C i (euclidHessian (f i) prev.x - prev.HLocal i)) ∧
        next.HServer = prev.HServer + α • ((n : ℝ)⁻¹ •
          ∑ i, C i (euclidHessian (f i) prev.x - prev.HLocal i)) := by rfl

/-- `FedNLLSStep` preserves `H^k = n⁻¹ ∑ H_i^k`. -/
theorem fedNLLSStep_preserves_HServer {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {α μ c γ : ℝ} {C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {prev next : FedNLIterate n d} (hstep : FedNLLSStep f α μ c γ C prev next) :
    next.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, next.HLocal i := by
  rcases (fedNLLSStep_iff f α μ c γ C prev next).mp hstep with
    ⟨_, _, _, _, _, _, _, hinv, _, _, _, _, _, hloc, hsrv⟩
  rw [hsrv, hinv, Finset.sum_congr rfl fun i _ ↦ hloc i, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, smul_smul, smul_smul, mul_comm α (n : ℝ)⁻¹]

/-- If `C i` preserves Hermitianness, then `FedNLLSStep` preserves local Hermitian estimates. -/
theorem fedNLLSStep_preserves_isHermitian {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {α μ c γ : ℝ} {C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hC : ∀ (i : Fin n) (M : Matrix (Fin d) (Fin d) ℝ), M.IsHermitian → (C i M).IsHermitian)
    {prev next : FedNLIterate n d} (hstep : FedNLLSStep f α μ c γ C prev next) :
    ∀ i : Fin n, (next.HLocal i).IsHermitian := by
  rcases (fedNLLSStep_iff f α μ c γ C prev next).mp hstep with
    ⟨_, _, _, _, _, hf, hHLocal, _, _, _, _, _, _, hloc, _⟩
  intro i; rw [hloc i]
  exact (hHLocal i).add ((hC i _ ((euclidHessian_isHermitian (hf i) prev.x).sub
    (hHLocal i))).smul (star_trivial α))

/-- **Armijo backtracking termination for `FedNL-LS`**: for `0 < c ≤ 1/2`, `0 < γ < 1`,
`0 < μ`, and `f ∈ C^1` with Lipschitz gradient and `gradient f x ≠ 0`, Armijo backtracking
along `fedNLLSDir μ f x hH` terminates at some `s : ℕ`. -/
theorem armijo_backtrack_terminates {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hL : ∀ u v : EuclideanSpace ℝ (Fin d), ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {μ c γ : ℝ} (hμ : 0 < μ) (hc₀ : 0 < c) (hc₁ : c ≤ 1 / 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : gradient f x ≠ 0) :
    ∃ s : ℕ, SatisfiesArmijo (fun t : ℝ ↦ f (x + t • fedNLLSDir μ f x hH)) c (γ ^ s) := by
  let dir := fedNLLSDir μ f x hH; let φ : ℝ → ℝ := fun t ↦ f (x + t • dir)
  have hdiff : ∀ z, DifferentiableAt ℝ f z := fun z ↦ hf.differentiable (by norm_num) z
  have hinner_neg : ⟪gradient f x, dir⟫_ℝ < 0 := by
    have hquad := (symmEigenClamp_posDef hμ hH).inv.dotProduct_mulVec_pos
      (fun h0 ↦ hgrad (WithLp.ofLp_injective 2 h0))
    have heq : ⟪gradient f x, dir⟫_ℝ =
        -((gradient f x).ofLp ⬝ᵥ ((symmEigenClamp μ hH)⁻¹ *ᵥ (gradient f x).ofLp)) := by
      rw [PiLp.inner_apply, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dir, fedNLLSDir_def, PiLp.neg_apply, RCLike.inner_apply, conj_trivial]
      change (-((symmEigenClamp μ hH)⁻¹ *ᵥ (gradient f x).ofLp) i) * (gradient f x).ofLp i =
        -((gradient f x).ofLp i * ((symmEigenClamp μ hH)⁻¹ *ᵥ (gradient f x).ofLp) i); ring
    rw [star_trivial] at hquad; linarith
  have hderiv0 : HasDerivAt φ ⟪gradient f x, dir⟫_ℝ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • dir) dir 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add x
    have hfd : HasFDerivAt f (innerSL ℝ (gradient f x)) (x + (0 : ℝ) • dir) := by
      simpa only [zero_smul, add_zero] using
        hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff x).hasGradientAt
    simpa [φ, Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivAt 0 hpath
  let M : ℝ := max (L / 2 * ‖dir‖ ^ 2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε : ℝ := (1 - c) * (-⟪gradient f x, dir⟫_ℝ) / M
  have hε_pos : 0 < ε := div_pos (mul_pos (by linarith) (by linarith)) hM_pos
  obtain ⟨s, hs⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).eventually
    (Iio_mem_nhds hε_pos)).exists
  refine ⟨s, (satisfiesArmijo_iff_of_hasDerivAt hderiv0).mpr ⟨pow_pos hγ₀ s, ?_⟩⟩
  have ht_pos : 0 < γ ^ s := pow_pos hγ₀ s
  have hdesc := le_add_fderiv_add_div_two convex_univ (f' := fun z ↦ innerSL ℝ (gradient f z))
    (fun z _ ↦
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff z).hasGradientAt).hasFDerivWithinAt)
    (fun u _ v _ ↦ by
      rw [show innerSL ℝ (gradient f u) - innerSL ℝ (gradient f v) =
        innerSL ℝ (gradient f u - gradient f v) by ext w; simp]
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_).trans (hL u v)
      rw [innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    (mem_univ (x + γ ^ s • dir)) (mem_univ x)
  rw [add_sub_cancel_left, innerSL_apply_apply, inner_smul_right, norm_smul,
    Real.norm_of_nonneg ht_pos.le, mul_pow] at hdesc
  have hquad_le :
      L / 2 * ((γ ^ s) ^ 2 * ‖dir‖ ^ 2) ≤ (1 - c) * (γ ^ s * (-⟪gradient f x, dir⟫_ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_left _ _)
      ht_pos.le).trans ((le_div_iff₀' hM_pos).mp hs.le)) ht_pos.le]
  dsimp only [φ]; simp only [zero_smul, add_zero]; linarith

/-- **Algorithm 2 (`FedNL-LS`) step existence**: under `1 ≤ n`, `0 ≤ α`, `0 < μ`,
`c ∈ (0, 1/2]`, `γ ∈ (0, 1)`, `C^2` local costs, Lipschitz-gradient `finiteSumObj f`,
and Hermitian aggregate estimates, there exists a valid `FedNLLSStep` transition selecting the
minimal `s : ℕ` satisfying Armijo (taking `s = 0` when `gradient = 0`). -/
theorem fedNLLSStep_exists {n d : ℕ} (hn : 1 ≤ n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i)) {L : ℝ}
    (hL : ∀ u v : EuclideanSpace ℝ (Fin d),
      ‖gradient (finiteSumObj f) u - gradient (finiteSumObj f) v‖ ≤ L * ‖u - v‖)
    {α μ c γ : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hc : c ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (prev : FedNLIterate n d) (hHLocal : ∀ i : Fin n, (prev.HLocal i).IsHermitian)
    (hHSrv : prev.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, prev.HLocal i) :
    ∃ next : FedNLIterate n d, FedNLLSStep f α μ c γ C prev next := by
  classical
  have hH : prev.HServer.IsHermitian := by
    rw [hHSrv]; exact (isHermitian_finSum hHLocal).smul (star_trivial (n : ℝ)⁻¹)
  let dir := fedNLLSDir μ (finiteSumObj f) prev.x hH
  let φ : ℝ → ℝ := fun t ↦ finiteSumObj f (prev.x + t • dir)
  have hex : ∃ s : ℕ, SatisfiesArmijo φ c (γ ^ s) := by
    by_cases hgrad : gradient (finiteSumObj f) prev.x = 0
    · refine ⟨0, ?_⟩
      have hdir0 : dir = 0 := by simp [dir, fedNLLSDir_def, hgrad]
      have hderiv0 : HasDerivAt φ 0 0 := by
        rw [show φ = fun _ ↦ finiteSumObj f prev.x from
          funext fun t ↦ by simp [φ, hdir0]]
        exact hasDerivAt_const 0 _
      exact (satisfiesArmijo_iff_of_hasDerivAt hderiv0).mpr
        ⟨by norm_num, by simp [φ, hdir0]⟩
    · exact armijo_backtrack_terminates ((contDiff_finiteSumObj hf).of_le (by norm_num))
        hL hH hμ hc.1 hc.2 hγ.1 hγ.2 hgrad
  let s : ℕ := Nat.find hex
  let next : FedNLIterate n d :=
    { x := prev.x + (γ ^ s) • dir
      HLocal := fun i ↦
        prev.HLocal i + α • C i (euclidHessian (f i) prev.x - prev.HLocal i)
      HServer := prev.HServer + α • ((n : ℝ)⁻¹ •
        ∑ i, C i (euclidHessian (f i) prev.x - prev.HLocal i)) }
  exact ⟨next, hn, hα, hμ, hc, hγ, hf, hHLocal, hHSrv, hH, s,
    Nat.find_spec hex, fun s' hs' ↦ Nat.find_min hex hs', rfl, fun _ ↦ rfl, rfl⟩

private lemma hasFDerivAt_half_norm_sq_local {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (innerSL ℝ x) x := by
  have hL : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _)) =
      innerSL ℝ x := by ext v; simp [two_smul]; ring
  exact hL ▸ ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)

/-- **Counterexample to the literal un-negated direction in `alg:FedNL-LS` (L871)**:
taking `d^k = +[H^k]_μ^{-1} ∇ f(x^k)` on `f(x) = (1/2)‖x‖²` in dimension `d = 1` at `x = 1`
with `H = 1`, `μ = 1` fails Armijo for every `s : ℕ`. -/
theorem alg_FedNL_LS_unnegated_dir_fails {c γ : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2))
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hH : H.IsHermitian := Matrix.isHermitian_one
    let dir : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 ((symmEigenClamp 1 hH)⁻¹ *ᵥ (gradient f x).ofLp)
    ∀ s : ℕ, ¬ SatisfiesArmijo (fun t : ℝ ↦ f (x + t • dir)) c (γ ^ s) := by
  intro f x H hH dir s harm
  have hγ0 : 0 < γ := hγ.1; have hc1 : c ≤ 1 / 2 := hc.2
  have hclamp : symmEigenClamp 1 hH = 1 := symmEigenClamp_eq_self hH
    (by simpa [H] using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef))
  have hdir_eq : dir = x := by
    dsimp only [dir]; rw [hclamp, inv_one, Matrix.one_mulVec,
      (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_half_norm_sq_local x)).gradient]
  have hxnorm : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [x]
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ f (x + t • dir)) 1 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • dir) dir 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add x
    have hfd : HasFDerivAt f (innerSL ℝ x) (x + (0 : ℝ) • dir) := by
      simpa only [zero_smul, add_zero] using hasFDerivAt_half_norm_sq_local x
    rw [show (1 : ℝ) = (innerSL ℝ x) dir by simp [hdir_eq, hxnorm]]
    exact hfd.comp_hasDerivAt 0 hpath
  have harm' := (satisfiesArmijo_iff_of_hasDerivAt hderiv0).mp harm
  have hft : f (x + γ ^ s • dir) = (1 / 2 : ℝ) * (1 + γ ^ s) ^ 2 := by
    dsimp only [f]
    rw [hdir_eq, show x + γ ^ s • x = (1 + γ ^ s) • x by module, norm_smul, mul_pow,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + γ ^ s), hxnorm, mul_one]
  have hf0 : f (x + (0 : ℝ) • dir) = 1 / 2 := by simp [f, hxnorm]
  rw [hft, hf0, mul_one] at harm'
  nlinarith [pow_pos hγ0 s, sq_pos_of_pos (pow_pos hγ0 s)]

end FedNLAndLineSearch

/-! ### Section 4c: Algorithm 3 (`FedNL-PP`), Aggregate Invariants, and Invertibility -/

section FedNLPP

open scoped Matrix.Norms.Frobenius

/-- Iterate data of Algorithm 3 (`alg:FedNL-PP`, L892–921) under partial client participation. -/
@[ext] structure FedNLPPIterate (n d : ℕ) where
  /-- Global model iterate `x^k`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Last iterate `w_i^k` observed by client `i : Fin n`. -/
  w : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Local Hessian estimate `H_i^k` at client `i : Fin n`. -/
  HLocal : Fin n → Matrix (Fin d) (Fin d) ℝ
  /-- Local Frobenius Hessian error `l_i^k = ‖H_i^k - ∇² f_i(w_i^k)‖`. -/
  lLocal : Fin n → ℝ
  /-- Hessian-corrected local vector `g_i^k = (H_i^k + l_i^k I) w_i^k - ∇ f_i(w_i^k)`. -/
  gLocal : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Server aggregate Hessian estimate `H^k`. -/
  HServer : Matrix (Fin d) (Fin d) ℝ
  /-- Server aggregate scalar shift `l^k`. -/
  lServer : ℝ
  /-- Server aggregate gradient-corrected vector `g^k`. -/
  gServer : EuclideanSpace ℝ (Fin d)

/-- Initialization of `FedNL-PP` (`alg:FedNL-PP` line 2). -/
def fedNLPPInit {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (H0 : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    FedNLPPIterate n d :=
  let l0 : Fin n → ℝ := fun i ↦ ‖H0 i - euclidHessian (f i) x0‖
  let g0 : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
    WithLp.toLp 2 ((H0 i + l0 i • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x0.ofLp) - gradient (f i) x0
  { x := x0, w := fun _ ↦ x0, HLocal := H0, lLocal := l0, gLocal := g0
    HServer := (n : ℝ)⁻¹ • ∑ i : Fin n, H0 i, lServer := (n : ℝ)⁻¹ * ∑ i : Fin n, l0 i
    gServer := (n : ℝ)⁻¹ • ∑ i : Fin n, g0 i }

/-- One iteration of `FedNL-PP` (`alg:FedNL-PP`, L4–19) for subset `S : Finset (Fin n)`. -/
def fedNLPPStep {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (S : Finset (Fin n)) (st : FedNLPPIterate n d) : FedNLPPIterate n d :=
  let xNext := WithLp.toLp 2
    ((st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ st.gServer.ofLp)
  let compDiff := fun i ↦ C i (euclidHessian (f i) xNext - st.HLocal i)
  let HLocalNext := fun i ↦ if i ∈ S then st.HLocal i + α • compDiff i else st.HLocal i
  let lLocalNext := fun i ↦
    if i ∈ S then ‖HLocalNext i - euclidHessian (f i) xNext‖ else st.lLocal i
  let gLocalNext := fun i ↦ if i ∈ S then
    WithLp.toLp 2 ((HLocalNext i + lLocalNext i • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ xNext.ofLp) -
      gradient (f i) xNext else st.gLocal i
  { x := xNext, w := fun i ↦ if i ∈ S then xNext else st.w i
    HLocal := HLocalNext, lLocal := lLocalNext, gLocal := gLocalNext
    HServer := st.HServer + (α / (n : ℝ)) • ∑ i ∈ S, compDiff i
    lServer := st.lServer + (n : ℝ)⁻¹ * ∑ i ∈ S, (lLocalNext i - st.lLocal i)
    gServer := st.gServer + (n : ℝ)⁻¹ • ∑ i ∈ S, (gLocalNext i - st.gLocal i) }

/-- Server aggregate invariants for `FedNL-PP`: `g^k = n⁻¹ ∑ g_i^k`, `l^k = n⁻¹ ∑ l_i^k`,
and `H^k = n⁻¹ ∑ H_i^k` (`alg:FedNL-PP` lines 17–19). -/
def FedNLPPIterate.HasServerInvariants {n d : ℕ} (st : FedNLPPIterate n d) : Prop :=
  st.gServer = (n : ℝ)⁻¹ • ∑ i : Fin n, st.gLocal i ∧
  st.lServer = (n : ℝ)⁻¹ * ∑ i : Fin n, st.lLocal i ∧
  st.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, st.HLocal i

@[simp, grind =] theorem hasServerInvariants_iff {n d : ℕ} (st : FedNLPPIterate n d) :
    st.HasServerInvariants ↔
      st.gServer = (n : ℝ)⁻¹ • ∑ i : Fin n, st.gLocal i ∧
      st.lServer = (n : ℝ)⁻¹ * ∑ i : Fin n, st.lLocal i ∧
      st.HServer = (n : ℝ)⁻¹ • ∑ i : Fin n, st.HLocal i := by rfl

/-- Local Hermitian and Frobenius-error invariants along `FedNL-PP`: each `H_i^k` is Hermitian
and `l_i^k = ‖H_i^k - ∇² f_i(w_i^k)‖`. -/
def FedNLPPIterate.HasLocalHessianInvariants {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (st : FedNLPPIterate n d) : Prop :=
  (∀ i : Fin n, (st.HLocal i).IsHermitian) ∧
  (∀ i : Fin n, st.lLocal i = ‖st.HLocal i - euclidHessian (f i) (st.w i)‖)

@[simp, grind =] theorem hasLocalHessianInvariants_iff {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (st : FedNLPPIterate n d) :
    st.HasLocalHessianInvariants f ↔
      (∀ i : Fin n, (st.HLocal i).IsHermitian) ∧
      (∀ i : Fin n, st.lLocal i = ‖st.HLocal i - euclidHessian (f i) (st.w i)‖) := by rfl

/-- `fedNLPPInit` satisfies all three server invariants. -/
theorem fedNLPPInit_hasServerInvariants {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (H0 : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    (fedNLPPInit f x0 H0).HasServerInvariants := ⟨by rfl, by rfl, by rfl⟩

/-- `fedNLPPInit` satisfies `HasLocalHessianInvariants` whenever every `H0 i` is Hermitian. -/
theorem fedNLPPInit_hasLocalHessianInvariants {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) {H0 : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hH0 : ∀ i : Fin n, (H0 i).IsHermitian) :
    (fedNLPPInit f x0 H0).HasLocalHessianInvariants f := ⟨hH0, fun _ ↦ rfl⟩

/-- One step of `fedNLPPStep` preserves `HasServerInvariants` for any subset `S` and step size
`α`. -/
theorem fedNLPPStep_preserves_serverInvariants {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (S : Finset (Fin n)) {st : FedNLPPIterate n d} (hst : st.HasServerInvariants) :
    (fedNLPPStep f α C S st).HasServerInvariants := by
  rcases hst with ⟨hg, hl, hH⟩; rw [hasServerInvariants_iff]; refine ⟨?_, ?_, ?_⟩
  · change st.gServer + (n : ℝ)⁻¹ • ∑ i ∈ S, ((fedNLPPStep f α C S st).gLocal i - st.gLocal i) = _
    rw [hg, Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
        change (if i ∈ S then _ else st.gLocal i) - st.gLocal i = 0; simp [hi],
      ← smul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by abel
  · change st.lServer + (n : ℝ)⁻¹ * ∑ i ∈ S, ((fedNLPPStep f α C S st).lLocal i - st.lLocal i) = _
    rw [hl, Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
        change (if i ∈ S then _ else st.lLocal i) - st.lLocal i = 0; simp [hi],
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · change st.HServer + (α / (n : ℝ)) • ∑ i ∈ S,
        C i (euclidHessian (f i) (fedNLPPStep f α C S st).x - st.HLocal i) = _
    have hsub : α • ∑ i ∈ S, C i (euclidHessian (f i) (fedNLPPStep f α C S st).x - st.HLocal i) =
        ∑ i : Fin n, ((fedNLPPStep f α C S st).HLocal i - st.HLocal i) := by
      rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hif : (fedNLPPStep f α C S st).HLocal i = st.HLocal i +
            α • C i (euclidHessian (f i) (fedNLPPStep f α C S st).x - st.HLocal i) := by
          change (if i ∈ S then _ else _) = _; simp [hi]; rfl
        rw [hif, add_sub_cancel_left]
      · intro i _ hi
        have hif : (fedNLPPStep f α C S st).HLocal i = st.HLocal i := by
          change (if i ∈ S then _ else st.HLocal i) = _; simp [hi]
        rw [hif, sub_self]
    rw [hH, show α / (n : ℝ) = (n : ℝ)⁻¹ * α by ring, ← smul_smul, hsub, ← smul_add,
      ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by abel

/-- One step of `fedNLPPStep` preserves `HasLocalHessianInvariants` whenever local costs are
`C^2` and `C` preserves Hermitian matrices. -/
theorem fedNLPPStep_preserves_localHessianInvariants {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i)) (α : ℝ)
    {C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hC : ∀ (i : Fin n) (M : Matrix (Fin d) (Fin d) ℝ), M.IsHermitian → (C i M).IsHermitian)
    (S : Finset (Fin n)) {st : FedNLPPIterate n d} (hst : st.HasLocalHessianInvariants f) :
    (fedNLPPStep f α C S st).HasLocalHessianInvariants f := by
  rcases hst with ⟨hH, hl⟩; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i ∈ S
    · change (if i ∈ S then _ else st.HLocal i).IsHermitian; simp only [hi, ↓reduceIte]
      exact (hH i).add ((hC i _ ((euclidHessian_isHermitian (hf i) _).sub
        (hH i))).smul (star_trivial α))
    · change (if i ∈ S then _ else st.HLocal i).IsHermitian; simp only [hi, ↓reduceIte]
      exact hH i
  · by_cases hi : i ∈ S
    · change (if i ∈ S then _ else st.lLocal i) =
        ‖(if i ∈ S then _ else st.HLocal i) - euclidHessian (f i)
          (if i ∈ S then _ else st.w i)‖
      simp only [hi, ↓reduceIte]
    · change (if i ∈ S then _ else st.lLocal i) =
        ‖(if i ∈ S then _ else st.HLocal i) - euclidHessian (f i)
          (if i ∈ S then _ else st.w i)‖
      simp only [hi, ↓reduceIte]; exact hl i

/-- Positivity and invertibility of `st.HServer + st.lServer • 1` from `FedNL-PP` invariants
under `1 ≤ n` and clientwise `μ`-strong convexity (`0 < μ`). -/
theorem fedNLPPIterate_posDef_hessShift {n d : ℕ} (hn : 1 ≤ n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i))
    {μ : ℝ} (hμ : 0 < μ)
    (hSC : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    {st : FedNLPPIterate n d} (hsrv : st.HasServerInvariants)
    (hloc : st.HasLocalHessianInvariants f) :
    (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
      IsUnit (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hclient : ∀ i : Fin n, (st.HLocal i + st.lLocal i • (1 : Matrix (Fin d) (Fin d) ℝ) -
      μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := fun i ↦ by
    have h1 := posSemidef_add_frobenius_norm_smul_one (hloc.1 i)
      (euclidHessian_isHermitian (hf i) (st.w i))
    have h2 := (strongConvexOn_iff_hessian_sub_posSemidef (hf i)).mp (hSC i) (st.w i)
    rw [← hloc.2 i] at h1
    rw [show st.HLocal i + st.lLocal i • (1 : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (st.HLocal i - euclidHessian (f i) (st.w i) +
        st.lLocal i • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      (euclidHessian (f i) (st.w i) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)) by abel]
    exact h1.add h2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ) -
      μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    rw [show st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (st.HLocal i + st.lLocal i • (1 : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)) by
      rw [hsrv.2.2, hsrv.2.1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.sum_smul (s := Finset.univ)]
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel_left₀ hn0]]
    exact (Matrix.posSemidef_sum Finset.univ fun i _ ↦ hclient i).smul (by positivity)
  have hpd : (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
    rw [show st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (st.HServer + st.lServer • 1 - μ • 1) + μ • (1 : Matrix (Fin d) (Fin d) ℝ) by abel]
    exact Matrix.PosDef.posSemidef_add hsub (Matrix.PosDef.one.smul hμ)
  exact ⟨hsub, hpd, hpd.isUnit⟩

/-- Guarded one-step transition predicate for Algorithm 3 (`alg:FedNL-PP`, L892–921) encoding
parameter (`1 ≤ n`, `0 < α`, `1 ≤ τ ≤ n`, `S.card = τ`), `C^2` smoothness, clientwise
`StrongConvexOn`, and invariant guards. -/
def FedNLPPTransition {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (τ : ℕ)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (S : Finset (Fin n)) (prev next : FedNLPPIterate n d) : Prop :=
  1 ≤ n ∧ 0 < α ∧ 1 ≤ τ ∧ τ ≤ n ∧ S.card = τ ∧ (∀ i : Fin n, ContDiff ℝ 2 (f i)) ∧
  (∃ μ : ℝ, 0 < μ ∧ ∀ i : Fin n, StrongConvexOn Set.univ μ (f i)) ∧
  prev.HasServerInvariants ∧ prev.HasLocalHessianInvariants f ∧
  next = fedNLPPStep f α C S prev

@[simp, grind =] theorem fedNLPPTransition_iff {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (τ : ℕ)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (S : Finset (Fin n)) (prev next : FedNLPPIterate n d) :
    FedNLPPTransition f α τ C S prev next ↔
      1 ≤ n ∧ 0 < α ∧ 1 ≤ τ ∧ τ ≤ n ∧ S.card = τ ∧ (∀ i : Fin n, ContDiff ℝ 2 (f i)) ∧
      (∃ μ : ℝ, 0 < μ ∧ ∀ i : Fin n, StrongConvexOn Set.univ μ (f i)) ∧
      prev.HasServerInvariants ∧ prev.HasLocalHessianInvariants f ∧
      next = fedNLPPStep f α C S prev := by rfl

/-- Any valid `FedNLPPTransition` inverts a positive definite `H^k + l^k I` matrix and, when `C`
preserves Hermitianness, preserves both `HasServerInvariants` and `HasLocalHessianInvariants`. -/
theorem fedNLPPTransition_sound {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ} {τ : ℕ} {C : Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hC : ∀ (i : Fin n) (M : Matrix (Fin d) (Fin d) ℝ), M.IsHermitian → (C i M).IsHermitian)
    {S : Finset (Fin n)} {prev next : FedNLPPIterate n d}
    (htr : FedNLPPTransition f α τ C S prev next) :
    (prev.HServer + prev.lServer • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
      IsUnit (prev.HServer + prev.lServer • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      next.HasServerInvariants ∧ next.HasLocalHessianInvariants f := by
  rcases (fedNLPPTransition_iff f α τ C S prev next).mp htr with
    ⟨hn, _, _, _, _, hf, ⟨μ, hμ, hSC⟩, hsrv, hloc, rfl⟩
  have hpd := fedNLPPIterate_posDef_hessShift hn hf hμ hSC hsrv hloc
  exact ⟨hpd.2.1, hpd.2.2, fedNLPPStep_preserves_serverInvariants f α C S hsrv,
    fedNLPPStep_preserves_localHessianInvariants hf α hC S hloc⟩

section Seq
variable {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
  (C : ℕ → Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
  (S : ℕ → Finset (Fin n))

/-- Sequence of `FedNL-PP` iterates generated from an initial state `init`. -/
def fedNLPPSeq (init : FedNLPPIterate n d) : ℕ → FedNLPPIterate n d
  | 0 => init
  | k + 1 => fedNLPPStep f α (C k) (S k) (fedNLPPSeq init k)

@[simp, grind =] theorem fedNLPPSeq_zero (init : FedNLPPIterate n d) :
    fedNLPPSeq f α C S init 0 = init := by rfl

@[simp, grind =] theorem fedNLPPSeq_succ (init : FedNLPPIterate n d) (k : ℕ) :
    fedNLPPSeq f α C S init (k + 1) =
      fedNLPPStep f α (C k) (S k) (fedNLPPSeq f α C S init k) := by rfl

/-- Inductive preservation of the `FedNL-PP` server invariants across all rounds `k : ℕ`. -/
theorem fedNLPPSeq_hasServerInvariants {init : FedNLPPIterate n d}
    (hinit : init.HasServerInvariants) (k : ℕ) :
    (fedNLPPSeq f α C S init k).HasServerInvariants := by
  induction k with
  | zero => simpa using hinit
  | succ k ih => exact fedNLPPStep_preserves_serverInvariants f α (C k) (S k) ih

/-- From `fedNLPPInit`, every `FedNL-PP` iterate `k : ℕ` satisfies the server invariants. -/
theorem fedNLPPSeq_init_hasServerInvariants (x0 : EuclideanSpace ℝ (Fin d))
    (H0 : Fin n → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    (fedNLPPSeq f α C S (fedNLPPInit f x0 H0) k).HasServerInvariants :=
  fedNLPPSeq_hasServerInvariants f α C S (fedNLPPInit_hasServerInvariants f x0 H0) k

/-- **Algorithm 3 (`FedNL-PP`) uniform positivity and invertibility**: under `1 ≤ n`, `C^2` and
clientwise `μ`-strongly convex costs (`0 < μ`), Hermitian `H0 i`, and Hermitian-preserving
compressors `C k i`, every round `k : ℕ` of `fedNLPPSeq` preserves server and local Hessian
invariants and guarantees `H^k + l^k I ≻ 0` (`IsUnit (H^k + l^k I)`) for every `α : ℝ`. -/
theorem fedNLPPSeq_posDef_hessShift (hn : 1 ≤ n) (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i))
    {μ : ℝ} (hμ : 0 < μ) (hSC : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    (x0 : EuclideanSpace ℝ (Fin d)) {H0 : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hH0 : ∀ i : Fin n, (H0 i).IsHermitian)
    (hC : ∀ (k : ℕ) (i : Fin n) (M : Matrix (Fin d) (Fin d) ℝ),
      M.IsHermitian → (C k i M).IsHermitian) (k : ℕ) :
    let st := fedNLPPSeq f α C S (fedNLPPInit f x0 H0) k
    st.HasServerInvariants ∧ st.HasLocalHessianInvariants f ∧
      (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ) -
          μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
        (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
        IsUnit (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hloc : (fedNLPPSeq f α C S (fedNLPPInit f x0 H0) k).HasLocalHessianInvariants f := by
    induction k with
    | zero => exact fedNLPPInit_hasLocalHessianInvariants f x0 hH0
    | succ k ih =>
      exact fedNLPPStep_preserves_localHessianInvariants hf α (hC k) (S k) ih
  have hsrv : (fedNLPPSeq f α C S (fedNLPPInit f x0 H0) k).HasServerInvariants :=
    fedNLPPSeq_init_hasServerInvariants f α C S x0 H0 k
  exact ⟨hsrv, hloc, fedNLPPIterate_posDef_hessShift hn hf hμ hSC hsrv hloc⟩

end Seq

end FedNLPP

end Papers.arxiv_2410_08760

end

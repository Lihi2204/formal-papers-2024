module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.SelfConcordant.Defs
public import PaperLib.Probability.Martingale.Transform.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ConditionalExpectation

/-!
# Definitions, Oracles, Algorithm, and Finite-Product Probability Space (`arxiv-2404.14758`)

Foundational definitions for the formalization of Garg–Berahas–Dereziński,
*Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced Gradients*
(`arXiv:2404.14758`):

1. `FiniteSumProblem`: finite-sum objective $f(x) = \frac{1}{n} \sum_{i=1}^n \psi_i(x)$ on
   `EuclideanSpace ℝ ι` under Assumption 1 ($\lambda$-smooth convex components $\psi_i$, $C^2$ and
   $\mu$-strongly convex objective $f$, $L$-Lipschitz Hessian).
2. `IsHessianApprox`: $\alpha$-approximate Hessian oracle
   $\frac{1}{\sqrt{\alpha}} \nabla^2 f(x) \preceq \hat{H} \preceq \sqrt{\alpha} \nabla^2 f(x)$.
3. `paperNeighborhood` vs `localNeighborhood`: the paper's squared-norm neighborhood
   $\mathcal{U}_f(\varepsilon_0)$ and the repaired linear-norm neighborhood
   $\mathcal{U}_f'(\varepsilon_0)$.
4. `batchGrad`, `svrgGrad`, `svrnStep`, `approxNewtonStep`, `innerIterate`, `outerIterate`: exact
   dynamics of Mini-batch Stochastic Variance-Reduced Newton (`Mb-SVRN`, Algorithm 1).
5. `uniformFin`, `uniformBatch`, `epochMeasure`, `multiEpochMeasure`, `epochFiltration`: finite
   product probability spaces and natural coordinate filtrations for inner and outer loops, with
   pointwise exact conditional-expectation formulas over `uniformBatch`.
6. `stoppingTime`, `resumeTime`, `remark2a_first_stop_time_pathwise`: alternating stopping and
   resume times $(T_i, L_i)$ (`\eqref{random_times}`) and unconditional pathwise upper bound
   `‖Δ_t‖_H² ≤ e² ‖Δ̃‖_H²` for `L_0 ≤ t < T_0` (`\eqref{first_stop_time}`, Remark 2(a)).
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2404_14758

section ProblemSetup

/-- Finite-sum convex optimization problem $f(x) = \frac{1}{n} \sum_{i=1}^n \psi_i(x)$ on
`EuclideanSpace ℝ ι`, where each $\psi_i$ is convex and $\lambda$-smooth, and $f$ is $C^2$,
$\mu$-strongly convex ($\mu > 0$), with $L$-Lipschitz Hessian operator ($L > 0$). -/
structure FiniteSumProblem (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) [NeZero n] where
  /-- Component functions `ψ i : EuclideanSpace ℝ ι → ℝ`. -/
  ψ : Fin n → EuclideanSpace ℝ ι → ℝ
  /-- Component smoothness constant `λ`. -/
  lam : ℝ
  /-- Strong convexity constant `μ` of `f`. -/
  mu : ℝ
  /-- Hessian Lipschitz constant `L` of `f`. -/
  L : ℝ
  /-- Nonnegativity of `λ`. -/
  hlam_nn : 0 ≤ lam
  /-- Strict positivity of `μ`. -/
  hmu_pos : 0 < mu
  /-- Strict positivity of `L`. -/
  hL_pos : 0 < L
  /-- Convexity of each component `ψ i`. -/
  ψ_convex : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)
  /-- `λ`-smoothness of each component `ψ i`. -/
  ψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ψ i) (gradient (ψ i))
  /-- Twice continuous differentiability of the average objective `f`. -/
  f_contDiff : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ψ i x)
  /-- `μ`-strong convexity of the average objective `f`. -/
  f_strongConvex :
    StrongConvexOn Set.univ mu (fun x : EuclideanSpace ℝ ι ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ψ i x)
  /-- `L`-Lipschitz continuity of the Hessian operator of `f`. -/
  hessian_lip : ∀ x y : EuclideanSpace ℝ ι,
    ‖TauCeti.hessianOperator (fun z : EuclideanSpace ℝ ι ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ψ i z) x -
      TauCeti.hessianOperator (fun z : EuclideanSpace ℝ ι ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ψ i z) y‖ ≤
        L * ‖x - y‖

namespace FiniteSumProblem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- Finite-sum objective $f(x) = \frac{1}{n} \sum_{i=1}^n \psi_i(x)$. -/
noncomputable def obj (P : FiniteSumProblem ι n) (x : EuclideanSpace ℝ ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, P.ψ i x

/-- Definitional unfolding of `FiniteSumProblem.obj`. -/
theorem obj_def (P : FiniteSumProblem ι n) (x : EuclideanSpace ℝ ι) :
    P.obj x = (n : ℝ)⁻¹ * ∑ i : Fin n, P.ψ i x := rfl

/-- Condition number $\kappa = \lambda / \mu$. -/
noncomputable def kappa (P : FiniteSumProblem ι n) : ℝ := P.lam / P.mu

/-- Definitional unfolding of `FiniteSumProblem.kappa`. -/
theorem kappa_def (P : FiniteSumProblem ι n) : P.kappa = P.lam / P.mu := rfl

/-- Exact gradient $g(x) = \nabla f(x)$. -/
noncomputable def grad (P : FiniteSumProblem ι n) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  gradient P.obj x

/-- Definitional unfolding of `FiniteSumProblem.grad`. -/
theorem grad_def (P : FiniteSumProblem ι n) (x : EuclideanSpace ℝ ι) :
    P.grad x = gradient P.obj x := rfl

/-- Exact Hessian matrix $\nabla^2 f(x)$ in the standard Euclidean basis. -/
noncomputable def hess (P : FiniteSumProblem ι n) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Optimization.hessianMat P.obj x

/-- Definitional unfolding of `FiniteSumProblem.hess`. -/
theorem hess_def (P : FiniteSumProblem ι n) (x : EuclideanSpace ℝ ι) :
    P.hess x = Optimization.hessianMat P.obj x := rfl

/-- Local Mahalanobis norm $\|v\|_x = \sqrt{v^\top \nabla^2 f(x) v}$. -/
noncomputable def localNorm (P : FiniteSumProblem ι n) (x v : EuclideanSpace ℝ ι) : ℝ :=
  Optimization.hessianLocalNorm P.obj x v

/-- Definitional unfolding of `FiniteSumProblem.localNorm`. -/
theorem localNorm_def (P : FiniteSumProblem ι n) (x v : EuclideanSpace ℝ ι) :
    P.localNorm x v = Optimization.hessianLocalNorm P.obj x v := rfl

/-- Twice continuous differentiability of `P.obj`. -/
theorem obj_contDiff (P : FiniteSumProblem ι n) : ContDiff ℝ 2 P.obj := P.f_contDiff

/-- `P.mu`-strong convexity of `P.obj` on `Set.univ`. -/
theorem obj_strongConvex (P : FiniteSumProblem ι n) : StrongConvexOn Set.univ P.mu P.obj :=
  P.f_strongConvex

/-- Convexity of `P.obj` on `Set.univ`. -/
theorem obj_convex (P : FiniteSumProblem ι n) : ConvexOn ℝ Set.univ P.obj :=
  P.f_strongConvex.convexOn (fun r ↦ mul_nonneg (half_pos P.hmu_pos).le (sq_nonneg r))

/-- Symmetry of the exact Hessian matrix `P.hess x`. -/
theorem isSymm_hess (P : FiniteSumProblem ι n) (x : EuclideanSpace ℝ ι) :
    (P.hess x).IsSymm :=
  Optimization.isSymm_hessianMat (P.obj_contDiff.contDiffAt (x := x))

/-- Strict positivity of `(n : ℝ)`. -/
theorem n_pos (_P : FiniteSumProblem ι n) : (0 : ℝ) < (n : ℝ) :=
  Nat.cast_pos.mpr (NeZero.pos n)

/-- Fréchet derivative of `P.obj` as the average component gradient inner product. -/
theorem hasFDerivAt_obj (P : FiniteSumProblem ι n) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt P.obj (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (P.ψ i) x)) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, P.ψ i y)
      (∑ i : Fin n, innerSL ℝ (gradient (P.ψ i) x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (P.ψ_smooth i).hasFDerivAt x
  have hmul := hsum.const_mul (n : ℝ)⁻¹
  refine hmul.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  rw [sum_inner]

/-- Exact gradient `P.grad x` equals the average of component gradients. -/
theorem grad_eq_avg (P : FiniteSumProblem ι n) (x : EuclideanSpace ℝ ι) :
    P.grad x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (P.ψ i) x :=
  (toDual ℝ (EuclideanSpace ℝ ι)).injective (by
    rw [grad, toDual_gradient, (P.hasFDerivAt_obj x).fderiv]
    ext v
    simp)

/-- `P.lam`-Lipschitz gradient continuity of `P.obj`. -/
theorem obj_hasLipschitzGrad (P : FiniteSumProblem ι n) :
    TauCeti.HasLipschitzGrad P.lam P.obj P.grad := by
  refine ⟨P.hlam_nn, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [P.grad_eq_avg x]
    exact P.hasFDerivAt_obj x
  · rw [P.grad_eq_avg x, P.grad_eq_avg y, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr P.n_pos.le)]
    have hsum : ‖∑ i : Fin n, (gradient (P.ψ i) x - gradient (P.ψ i) y)‖ ≤
        ∑ i : Fin n, (P.lam * ‖x - y‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (P.ψ_smooth i).lipschitz x y)
    have hcard : ∑ _i : Fin n, (P.lam * ‖x - y‖) = (n : ℝ) * (P.lam * ‖x - y‖) := by
      simp
    calc
      (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradient (P.ψ i) x - gradient (P.ψ i) y)‖
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (P.lam * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left (hsum.trans_eq hcard) (inv_nonneg.mpr P.n_pos.le)
      _ = P.lam * ‖x - y‖ := by field_simp [P.n_pos.ne']

/-- Strong convexity constant `P.mu` is at most component smoothness `P.lam`. -/
theorem mu_le_lam (P : FiniteSumProblem ι n) : P.mu ≤ P.lam :=
  P.obj_strongConvex.le_of_hasLipschitzGrad P.obj_hasLipschitzGrad

/-- Strict positivity of component smoothness `P.lam`. -/
theorem lam_pos (P : FiniteSumProblem ι n) : 0 < P.lam :=
  P.hmu_pos.trans_le P.mu_le_lam

/-- Condition number `P.kappa` is at least `1`. -/
theorem one_le_kappa (P : FiniteSumProblem ι n) : 1 ≤ P.kappa := by
  rw [kappa_def, one_le_div P.hmu_pos]
  exact P.mu_le_lam

/-- Strict positivity of condition number `P.kappa`. -/
theorem kappa_pos (P : FiniteSumProblem ι n) : 0 < P.kappa :=
  lt_of_lt_of_le zero_lt_one P.one_le_kappa

end FiniteSumProblem

/-- $\alpha$-approximate Hessian oracle condition: $\alpha \ge 1$, $\hat{H}$ is symmetric, and
$\frac{1}{\sqrt{\alpha}} \nabla^2 f(x) \preceq \hat{H} \preceq \sqrt{\alpha} \nabla^2 f(x)$. -/
def IsHessianApprox {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]
    (P : FiniteSumProblem ι n) (alpha : ℝ) (x : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) : Prop :=
  1 ≤ alpha ∧ Hhat.IsSymm ∧
    (1 / Real.sqrt alpha) • P.hess x ≤ Hhat ∧ Hhat ≤ Real.sqrt alpha • P.hess x

/-- Quadratic-norm local neighborhood
$\mathcal{U}_f(r) = \{ x : \|x - x^*\|_H^2 < \frac{\mu^{3/2}}{L} r \}$
(not scaling-invariant under problem rescaling). -/
def paperNeighborhood {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]
    (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι) (r : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | P.localNorm xStar (x - xStar) ^ 2 < (P.mu ^ ((3 : ℝ) / 2) / P.L) * r}

/-- Linearized local neighborhood
$\mathcal{U}_f'(r) = \{ x : \|x - x^*\|_H < \frac{\mu^{3/2}}{L} r \}$,
which preserves two-sided Hessian Loewner stability under problem rescaling. -/
def localNeighborhood {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]
    (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι) (r : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | P.localNorm xStar (x - xStar) < (P.mu ^ ((3 : ℝ) / 2) / P.L) * r}

/-- Membership characterization of `localNeighborhood`. -/
theorem mem_localNeighborhood_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} [NeZero n] (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι) (r : ℝ)
    (x : EuclideanSpace ℝ ι) :
    x ∈ localNeighborhood P xStar r ↔
      P.localNorm xStar (x - xStar) < (P.mu ^ ((3 : ℝ) / 2) / P.L) * r := Iff.rfl

/-- Center `xStar` belongs to `localNeighborhood P xStar r` whenever `0 < r`. -/
theorem mem_localNeighborhood_self {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} [NeZero n] (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    {r : ℝ} (hr : 0 < r) : xStar ∈ localNeighborhood P xStar r := by
  rw [mem_localNeighborhood_iff, sub_self, FiniteSumProblem.localNorm,
    Optimization.hessianLocalNorm_zero]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos P.hmu_pos _) P.hL_pos) hr

/-- Convexity of `localNeighborhood P xStar r`: any convex combination of two points inside
remains inside `localNeighborhood P xStar r`. -/
theorem mem_localNeighborhood_segment {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} [NeZero n] (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι) {r : ℝ}
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ localNeighborhood P xStar r)
    (hy : y ∈ localNeighborhood P xStar r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    x + θ • (y - x) ∈ localNeighborhood P xStar r := by
  rw [mem_localNeighborhood_iff] at hx hy ⊢
  set H := P.hess xStar
  have hH_psd : H.PosSemidef :=
    Optimization.posSemidef_hessianMat P.obj_contDiff P.obj_convex xStar
  have hcomb : x + θ • (y - x) - xStar = (1 - θ) • (x - xStar) + θ • (y - xStar) := by module
  set u := (1 - θ) • (x - xStar)
  set v := θ • (y - xStar)
  rw [hcomb, FiniteSumProblem.localNorm, Optimization.hessianLocalNorm_def]
  change Real.sqrt ((u + v).ofLp ⬝ᵥ (H *ᵥ (u + v).ofLp)) < (P.mu ^ ((3 : ℝ) / 2) / P.L) * r
  have hnorm_eq : ∀ w : EuclideanSpace ℝ ι,
      Real.sqrt (w.ofLp ⬝ᵥ (H *ᵥ w.ofLp)) = P.localNorm xStar w := fun _ ↦ rfl
  have hinner_cs :
      (u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) ^ 2 ≤
        (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)) * (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := by
    let S : Matrix ι ι ℝ := CFC.sqrt H
    have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH_psd.nonneg
    have hST : Sᵀ = S :=
      Matrix.isHermitian_iff_isSymm.mp
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
    let su : EuclideanSpace ℝ ι := WithLp.toLp 2 (S *ᵥ u.ofLp)
    let sv : EuclideanSpace ℝ ι := WithLp.toLp 2 (S *ᵥ v.ofLp)
    have hsqrt_eq (a b : EuclideanSpace ℝ ι) :
        a.ofLp ⬝ᵥ (H *ᵥ b.ofLp) = (S *ᵥ a.ofLp) ⬝ᵥ (S *ᵥ b.ofLp) := by
      have h1 : a.ofLp ⬝ᵥ (H *ᵥ b.ofLp) = a.ofLp ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ b.ofLp)) := by
        rw [hST, Matrix.mulVec_mulVec, hSS]
      rw [h1, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    have hdot_uv : u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = ⟪su, sv⟫_ℝ := by
      rw [hsqrt_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hdot_uu : u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) = ‖su‖ ^ 2 := by
      rw [hsqrt_eq, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
    have hdot_vv : v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = ‖sv‖ ^ 2 := by
      rw [hsqrt_eq, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
    rw [hdot_uv, hdot_uu, hdot_vv]
    have habs : |⟪su, sv⟫_ℝ| ≤ ‖su‖ * ‖sv‖ := abs_real_inner_le_norm su sv
    have hsq := pow_le_pow_left₀ (abs_nonneg ⟪su, sv⟫_ℝ) habs 2
    rw [sq_abs] at hsq
    nlinarith [norm_nonneg su, norm_nonneg sv]
  have hu_nn : 0 ≤ u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) := by
    simpa only [star_trivial] using hH_psd.dotProduct_mulVec_nonneg u.ofLp
  have hv_nn : 0 ≤ v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := by
    simpa only [star_trivial] using hH_psd.dotProduct_mulVec_nonneg v.ofLp
  have huv_expand :
      (u + v).ofLp ⬝ᵥ (H *ᵥ (u + v).ofLp) =
        u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) + 2 * (u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) + v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := by
    have hsym : u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (H *ᵥ u.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, (P.isSymm_hess xStar).eq,
        dotProduct_comm]
    rw [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]
    ring
  have hsqrt_le : Real.sqrt ((u + v).ofLp ⬝ᵥ (H *ᵥ (u + v).ofLp)) ≤
      Real.sqrt (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)) + Real.sqrt (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hprod_le : u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) ≤
        Real.sqrt (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)) * Real.sqrt (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) := by
      rw [← Real.sqrt_mul hu_nn]
      exact Real.le_sqrt_of_sq_le hinner_cs
    rw [huv_expand, add_pow_two, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
    linarith
  have hu_eq : Real.sqrt (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)) = (1 - θ) * P.localNorm xStar (x - xStar) := by
    rw [hnorm_eq, show u = (1 - θ) • (x - xStar) from rfl, FiniteSumProblem.localNorm,
      Optimization.hessianLocalNorm_smul, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
    rfl
  have hv_eq : Real.sqrt (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) = θ * P.localNorm xStar (y - xStar) := by
    rw [hnorm_eq, show v = θ • (y - xStar) from rfl, FiniteSumProblem.localNorm,
      Optimization.hessianLocalNorm_smul, abs_of_nonneg hθ.1]
    rfl
  have hbound : (1 - θ) * P.localNorm xStar (x - xStar) + θ * P.localNorm xStar (y - xStar) <
      (P.mu ^ ((3 : ℝ) / 2) / P.L) * r := by
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    rcases eq_or_lt_of_le h1θ with h0 | hpos
    · have hθ1 : θ = 1 := by linarith
      subst hθ1
      simpa using hy
    · have h1 := mul_lt_mul_of_pos_left hx hpos
      have h2 := mul_le_mul_of_nonneg_left hy.le hθ.1
      linarith
  exact hsqrt_le.trans_lt (by rw [hu_eq, hv_eq]; exact hbound)

end ProblemSetup

section AlgorithmDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- A gradient mini-batch of `b` indices drawn from `Fin n`. -/
abbrev Batch (n b : ℕ) := Fin b → Fin n

/-- Mini-batch gradient $\hat{g}(x) = \frac{1}{b} \sum_{j=1}^b \nabla \psi_{i_j}(x)$. -/
noncomputable def batchGrad (P : FiniteSumProblem ι n) {b : ℕ} (batch : Batch n b)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (b : ℝ)⁻¹ • ∑ j : Fin b, gradient (P.ψ (batch j)) x

/-- Definitional unfolding of `batchGrad`. -/
theorem batchGrad_def (P : FiniteSumProblem ι n) {b : ℕ} (batch : Batch n b)
    (x : EuclideanSpace ℝ ι) :
    batchGrad P batch x = (b : ℝ)⁻¹ • ∑ j : Fin b, gradient (P.ψ (batch j)) x := rfl

/-- Variance-reduced gradient
$\bar{g}(x) = \hat{g}(x) - \hat{g}(\tilde{x}) + \nabla f(\tilde{x})$. -/
noncomputable def svrgGrad (P : FiniteSumProblem ι n) {b : ℕ} (batch : Batch n b)
    (xtilde x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  batchGrad P batch x - batchGrad P batch xtilde + P.grad xtilde

/-- Definitional unfolding of `svrgGrad`. -/
theorem svrgGrad_def (P : FiniteSumProblem ι n) {b : ℕ} (batch : Batch n b)
    (xtilde x : EuclideanSpace ℝ ι) :
    svrgGrad P batch xtilde x =
      batchGrad P batch x - batchGrad P batch xtilde + P.grad xtilde := rfl

/-- Variance-reduced gradient at the snapshot point `x` equals the exact gradient `P.grad x`. -/
theorem svrgGrad_self (P : FiniteSumProblem ι n) {b : ℕ} (batch : Batch n b)
    (x : EuclideanSpace ℝ ι) :
    svrgGrad P batch x x = P.grad x := by
  rw [svrgGrad_def, sub_self, zero_add]

/-- Single `Mb-SVRN` inner step $x - \eta \hat{H}^{-1} \bar{g}(x)$. -/
noncomputable def svrnStep (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b : ℕ} (batch : Batch n b)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P batch xtilde x).ofLp)

/-- Definitional unfolding of `svrnStep`. -/
theorem svrnStep_def (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b : ℕ} (batch : Batch n b)
    (x : EuclideanSpace ℝ ι) :
    svrnStep P Hhat eta xtilde batch x =
      x - eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P batch xtilde x).ofLp) := rfl

/-- Approximate Newton step with exact gradient: $x_{\mathrm{AN}} = x - \eta \hat{H}^{-1} g(x)$. -/
noncomputable def approxNewtonStep (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad x).ofLp)

/-- Definitional unfolding of `approxNewtonStep`. -/
theorem approxNewtonStep_def (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (x : EuclideanSpace ℝ ι) :
    approxNewtonStep P Hhat eta x =
      x - eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad x).ofLp) := rfl

/-- Continuity of a single `Mb-SVRN` step as a function of the current iterate. -/
theorem continuous_svrnStep (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b : ℕ} (β : Batch n b) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ svrnStep P Hhat eta xtilde β x) := by
  unfold svrnStep svrgGrad batchGrad
  have hgrad : ∀ j : Fin b, Continuous fun x ↦ gradient (P.ψ (β j)) x := fun j ↦
    (P.ψ_smooth (β j)).continuous_grad
  have hsum : Continuous fun x ↦ ∑ j : Fin b, gradient (P.ψ (β j)) x :=
    continuous_finsetSum Finset.univ fun j _ ↦ hgrad j
  have hbg : Continuous fun x ↦ (b : ℝ)⁻¹ • ∑ j : Fin b, gradient (P.ψ (β j)) x :=
    hsum.const_smul (b : ℝ)⁻¹
  have hof : Continuous fun x : EuclideanSpace ℝ ι ↦
      WithLp.toLp 2 (Hhat⁻¹ *ᵥ
        (((b : ℝ)⁻¹ • ∑ j : Fin b, gradient (P.ψ (β j)) x -
          batchGrad P β xtilde + P.grad xtilde).ofLp)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp ?_
    have hlin : Continuous (fun v : ι → ℝ ↦ Hhat⁻¹ *ᵥ v) :=
      Matrix.toLin' Hhat⁻¹ |>.continuous_of_finiteDimensional
    refine hlin.comp ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp ?_)
    exact (hbg.sub continuous_const).add continuous_const
  exact continuous_id.sub (hof.const_smul eta)

/-- Continuity of the squared local Mahalanobis norm `P.localNorm xStar (x - xStar) ^ 2`. -/
theorem continuous_localNorm_sub_sq (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xStar) ^ 2) := by
  have hquad : (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xStar) ^ 2) =
      fun x ↦ (x - xStar).ofLp ⬝ᵥ (P.hess xStar *ᵥ (x - xStar).ofLp) := by
    ext x
    exact Optimization.sq_hessianLocalNorm_of_posSemidef
      (Optimization.posSemidef_hessianMat P.obj_contDiff P.obj_convex xStar) _
  rw [hquad]
  have hlin : Continuous (fun v : ι → ℝ ↦ P.hess xStar *ᵥ v) :=
    Matrix.toLin' (P.hess xStar) |>.continuous_of_finiteDimensional
  have hsub : Continuous (fun x : EuclideanSpace ℝ ι ↦ (x - xStar).ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_id.sub continuous_const)
  exact Continuous.dotProduct hsub (hlin.comp hsub)

/-- Continuity of the local Mahalanobis norm `P.localNorm xStar (x - xStar)`. -/
theorem continuous_localNorm_sub (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xStar)) := by
  have hrew : (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xStar)) =
      fun x ↦ Real.sqrt (P.localNorm xStar (x - xStar) ^ 2) := by
    ext x
    exact (Real.sqrt_sq (Optimization.hessianLocalNorm_nonneg P.obj xStar (x - xStar))).symm
  rw [hrew]
  exact (continuous_localNorm_sub_sq P xStar).sqrt

/-- Mini-batch sequence for one outer epoch of `tMax` inner steps. -/
abbrev EpochSample (n b tMax : ℕ) := Fin tMax → Batch n b

/-- Mini-batch sequence for `s` outer iterations, each of `tMax` inner steps. -/
abbrev MultiEpochSample (n b tMax s : ℕ) := Fin s → EpochSample n b tMax

/-- Inner-loop iterates $x_t$ of `Mb-SVRN` (frozen for `t ≥ tMax`). -/
noncomputable def innerIterate (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ} (ω : EpochSample n b tMax) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => xtilde
  | t + 1 =>
    if h : t < tMax then
      svrnStep P Hhat eta xtilde (ω ⟨t, h⟩) (innerIterate P Hhat eta xtilde ω t)
    else innerIterate P Hhat eta xtilde ω t

/-- Initial inner iterate at step `0` equals the snapshot `xtilde`. -/
@[simp]
theorem innerIterate_zero (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ} (ω : EpochSample n b tMax) :
    innerIterate P Hhat eta xtilde ω 0 = xtilde := rfl

/-- Unfolding of `innerIterate` for an active step `t < tMax`. -/
theorem innerIterate_succ_of_lt (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ} (ω : EpochSample n b tMax)
    {t : ℕ} (ht : t < tMax) :
    innerIterate P Hhat eta xtilde ω (t + 1) =
      svrnStep P Hhat eta xtilde (ω ⟨t, ht⟩) (innerIterate P Hhat eta xtilde ω t) := by
  simp [innerIterate, ht]

/-- `innerIterate` remains frozen after the epoch horizon `tMax ≤ t`. -/
theorem innerIterate_succ_of_le (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ} (ω : EpochSample n b tMax)
    {t : ℕ} (ht : tMax ≤ t) :
    innerIterate P Hhat eta xtilde ω (t + 1) = innerIterate P Hhat eta xtilde ω t := by
  simp [innerIterate, not_lt.mpr ht]

/-- Outer-loop iterates $\tilde{x}_s$ of `Mb-SVRN` using Hessian oracle `H_oracle`,
frozen for `k ≥ s`. -/
noncomputable def outerIterate (P : FiniteSumProblem ι n)
    (H_oracle : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : ℕ) (eta : ℝ) (tMax s : ℕ)
    (x0 : EuclideanSpace ℝ ι) (ω : MultiEpochSample n b tMax s) : ℕ → EuclideanSpace ℝ ι
  | 0 => x0
  | k + 1 =>
    if h : k < s then
      let xk := outerIterate P H_oracle b eta tMax s x0 ω k
      innerIterate P (H_oracle xk) eta xk (ω ⟨k, h⟩) tMax
    else outerIterate P H_oracle b eta tMax s x0 ω k

/-- Initial outer iterate equals the starting point `x0`. -/
@[simp]
theorem outerIterate_zero (P : FiniteSumProblem ι n)
    (H_oracle : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : ℕ) (eta : ℝ) (tMax s : ℕ)
    (x0 : EuclideanSpace ℝ ι) (ω : MultiEpochSample n b tMax s) :
    outerIterate P H_oracle b eta tMax s x0 ω 0 = x0 := rfl

/-- Unfolding of `outerIterate` for an active outer step `k < s`. -/
theorem outerIterate_succ_of_lt (P : FiniteSumProblem ι n)
    (H_oracle : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : ℕ) (eta : ℝ) (tMax s : ℕ)
    (x0 : EuclideanSpace ℝ ι) (ω : MultiEpochSample n b tMax s) {k : ℕ} (hk : k < s) :
    outerIterate P H_oracle b eta tMax s x0 ω (k + 1) =
      innerIterate P (H_oracle (outerIterate P H_oracle b eta tMax s x0 ω k)) eta
        (outerIterate P H_oracle b eta tMax s x0 ω k) (ω ⟨k, hk⟩) tMax := by
  simp [outerIterate, hk]

end AlgorithmDefs

section ProbabilitySetup

/-- Uniform probability measure on `Fin n`. -/
noncomputable def uniformFin (n : ℕ) : Measure (Fin n) :=
  Measure.uniformOfFinset Finset.univ

/-- Product uniform probability measure on mini-batches `Batch n b = Fin b → Fin n`. -/
noncomputable def uniformBatch (n b : ℕ) : Measure (Batch n b) :=
  Measure.pi (fun _ : Fin b ↦ uniformFin n)

/-- Product probability measure over an epoch of `tMax` independent mini-batches. -/
noncomputable def epochMeasure (n b tMax : ℕ) : Measure (EpochSample n b tMax) :=
  Measure.pi (fun _ : Fin tMax ↦ uniformBatch n b)

/-- Product probability measure over `s` outer iterations. -/
noncomputable def multiEpochMeasure (n b tMax s : ℕ) : Measure (MultiEpochSample n b tMax s) :=
  Measure.pi (fun _ : Fin s ↦ epochMeasure n b tMax)

/-- `uniformFin n` is a probability measure whenever `n ≠ 0`. -/
instance instIsProbabilityMeasureUniformFin (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformFin n) where
  measure_univ := by
    rw [uniformFin, Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self, NeZero.ne n]

/-- `uniformBatch n b` is a probability measure whenever `n ≠ 0`. -/
instance instIsProbabilityMeasureUniformBatch (n b : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformBatch n b) :=
  Measure.pi.instIsProbabilityMeasure _

/-- `epochMeasure n b tMax` is a probability measure whenever `n ≠ 0`. -/
instance instIsProbabilityMeasureEpochMeasure (n b tMax : ℕ) [NeZero n] :
    IsProbabilityMeasure (epochMeasure n b tMax) :=
  Measure.pi.instIsProbabilityMeasure _

/-- `multiEpochMeasure n b tMax s` is a probability measure whenever `n ≠ 0`. -/
instance instIsProbabilityMeasureMultiEpochMeasure (n b tMax s : ℕ) [NeZero n] :
    IsProbabilityMeasure (multiEpochMeasure n b tMax s) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Every singleton has positive mass under `uniformFin n`. -/
theorem uniformFin_singleton_ne_zero {n : ℕ} (i : Fin n) :
    uniformFin n {i} ≠ 0 := by
  rw [uniformFin, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i),
    Finset.card_fin]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)

/-- Every singleton batch has positive mass under `uniformBatch n b`. -/
theorem uniformBatch_singleton_ne_zero {n b : ℕ} [NeZero n] (β : Batch n b) :
    uniformBatch n b {β} ≠ 0 := by
  rw [uniformBatch, Measure.pi_singleton, Finset.prod_ne_zero_iff]
  intro j _
  exact uniformFin_singleton_ne_zero (β j)

/-- Every singleton epoch sample has positive mass under `epochMeasure n b tMax`. -/
theorem epochMeasure_singleton_ne_zero {n b tMax : ℕ} [NeZero n] (ω : EpochSample n b tMax) :
    epochMeasure n b tMax {ω} ≠ 0 := by
  rw [epochMeasure, Measure.pi_singleton, Finset.prod_ne_zero_iff]
  intro t _
  exact uniformBatch_singleton_ne_zero (ω t)

/-- Almost everywhere equivalence on `epochMeasure n b tMax` coincides with pointwise validity. -/
theorem ae_iff_forall_epochMeasure {n b tMax : ℕ} [NeZero n] {P : EpochSample n b tMax → Prop} :
    (∀ᵐ ω ∂epochMeasure n b tMax, P ω) ↔ ∀ ω, P ω := by
  refine ⟨fun h ω ↦ ?_, fun h ↦ ae_of_all _ h⟩
  by_contra hnot
  have hsub : ({ω} : Set (EpochSample n b tMax)) ⊆ {ω' | ¬ P ω'} := by
    intro ω' hω'
    simpa [Set.mem_singleton_iff.mp hω'] using hnot
  have hzero : epochMeasure n b tMax {ω' | ¬ P ω'} = 0 := ae_iff.mp h
  exact epochMeasure_singleton_ne_zero ω (le_antisymm (hzero ▸ measure_mono hsub) bot_le)

/-- Expectation formula over `uniformFin n`: average of `g i` over `Fin n`. -/
theorem integral_uniformFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} [NeZero n] (g : Fin n → E) :
    ∫ i : Fin n, g i ∂(uniformFin n) = (n : ℝ)⁻¹ • ∑ i : Fin n, g i := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Measure.real_def, uniformFin,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i), Finset.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Marginal expectation formula for coordinate `j` of a uniform mini-batch. -/
theorem integral_uniformBatch_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n b : ℕ} [NeZero n] (j : Fin b) (g : Fin n → E) :
    ∫ β : Batch n b, g (β j) ∂(uniformBatch n b) = (n : ℝ)⁻¹ • ∑ i : Fin n, g i := by
  have hmp : MeasurePreserving (fun β : Batch n b ↦ β j) (uniformBatch n b) (uniformFin n) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin b ↦ uniformFin n) j
  have hmeas : AEStronglyMeasurable g ((uniformBatch n b).map (fun β : Batch n b ↦ β j)) := by
    rw [hmp.map_eq]
    exact (Integrable.of_finite (μ := uniformFin n) (f := g)).aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply j).aemeasurable hmeas, hmp.map_eq, integral_uniformFin]

/-- Natural filtration on `EpochSample n b tMax` generated by the first `k` mini-batch choices. -/
def epochFiltration (n b tMax : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (EpochSample n b tMax)) where
  seq k :=
    ⨆ (t : Fin tMax) (_ : (t : ℕ) < k), MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω t)
      inferInstance
  mono' k l hkl := by
    refine iSup_le fun t ↦ iSup_le fun htk ↦ ?_
    exact le_iSup₂_of_le t (htk.trans_le hkl) le_rfl
  le' k := by
    refine iSup_le fun t ↦ iSup_le fun _ ↦ ?_
    exact (measurable_pi_apply t).comap_le

/-- Definitional unfolding of `epochFiltration`. -/
theorem epochFiltration_apply (n b tMax k : ℕ) :
    epochFiltration n b tMax k =
      ⨆ (t : Fin tMax) (_ : (t : ℕ) < k),
        MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω t) inferInstance := rfl

/-- Coordinate projection `ω ↦ ω t` is measurable with respect to `epochFiltration n b tMax k`
for `(t : ℕ) < k`. -/
theorem measurable_coord_epochFiltration {n b tMax k : ℕ} {t : Fin tMax} (ht : (t : ℕ) < k) :
    Measurable[epochFiltration n b tMax k] (fun ω : EpochSample n b tMax ↦ ω t) := by
  have hle : MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω t) inferInstance ≤
      epochFiltration n b tMax k := le_iSup₂_of_le t ht le_rfl
  exact (comap_measurable (fun ω : EpochSample n b tMax ↦ ω t)).mono hle le_rfl

/-- Inner iterate `ω ↦ innerIterate ... ω k` is strongly measurable with respect to
`epochFiltration n b tMax k`. -/
theorem stronglyMeasurable_innerIterate {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} [NeZero n] (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) (b tMax k : ℕ) :
    StronglyMeasurable[epochFiltration n b tMax k]
      (fun ω : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω k) := by
  induction k with
  | zero =>
    simpa only [innerIterate_zero] using stronglyMeasurable_const
  | succ k ih =>
    have ih' : StronglyMeasurable[epochFiltration n b tMax (k + 1)]
        (fun ω : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω k) :=
      ih.mono ((epochFiltration n b tMax).mono (Nat.le_succ k))
    by_cases hk : k < tMax
    · have hcoord : Measurable[epochFiltration n b tMax (k + 1)]
          (fun ω : EpochSample n b tMax ↦ ω ⟨k, hk⟩) :=
        measurable_coord_epochFiltration (by simp)
      have hstep : StronglyMeasurable[epochFiltration n b tMax (k + 1)]
          (fun ω : EpochSample n b tMax ↦
            svrnStep P Hhat eta xtilde (ω ⟨k, hk⟩) (innerIterate P Hhat eta xtilde ω k)) := by
        have hcont : ∀ β : Batch n b,
            Continuous (fun x : EuclideanSpace ℝ ι ↦ svrnStep P Hhat eta xtilde β x) := fun β ↦
          continuous_svrnStep P Hhat eta xtilde β
        have hsplit : (fun ω : EpochSample n b tMax ↦
            svrnStep P Hhat eta xtilde (ω ⟨k, hk⟩) (innerIterate P Hhat eta xtilde ω k)) =
            ∑ β : Batch n b, ({ω' : EpochSample n b tMax | ω' ⟨k, hk⟩ = β}).indicator
              (fun ω ↦ svrnStep P Hhat eta xtilde β (innerIterate P Hhat eta xtilde ω k)) := by
          ext ω
          rw [Finset.sum_apply, Finset.sum_eq_single (ω ⟨k, hk⟩)]
          · simp
          · intro β _ hβ
            simp [Set.indicator_of_notMem, Ne.symm hβ]
          · simp
        rw [hsplit]
        refine Finset.stronglyMeasurable_sum _ fun β _ ↦ ?_
        have hmeas_set : MeasurableSet[epochFiltration n b tMax (k + 1)]
            {ω' : EpochSample n b tMax | ω' ⟨k, hk⟩ = β} :=
          hcoord (MeasurableSet.of_discrete (s := ({β} : Set (Batch n b))))
        exact ((hcont β).comp_stronglyMeasurable ih').indicator hmeas_set
      have heq : (fun ω : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω (k + 1)) =
          fun ω ↦ svrnStep P Hhat eta xtilde (ω ⟨k, hk⟩) (innerIterate P Hhat eta xtilde ω k) :=
        funext fun ω ↦ innerIterate_succ_of_lt _ _ _ _ _ hk
      rwa [heq]
    · have heq : (fun ω : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω (k + 1)) =
          fun ω ↦ innerIterate P Hhat eta xtilde ω k :=
        funext fun ω ↦ innerIterate_succ_of_le _ _ _ _ _ (not_lt.mp hk)
      rwa [heq]

/-- Coordinate `ω ⟨k, hk⟩` is independent of `epochFiltration n b tMax k` under `epochMeasure`. -/
theorem indep_coord_epochFiltration {n b tMax k : ℕ} [NeZero n] (hk : k < tMax) :
    Indep (MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω ⟨k, hk⟩) inferInstance)
      (epochFiltration n b tMax k) (epochMeasure n b tMax) := by
  have hind : iIndep (fun t : Fin tMax ↦
      MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω t) inferInstance)
      (epochMeasure n b tMax) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin tMax ↦ uniformBatch n b)
      (fun _ ↦ measurable_id.aemeasurable)
  have hle : ∀ t : Fin tMax,
      MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω t) inferInstance ≤
        (MeasurableSpace.pi : MeasurableSpace (EpochSample n b tMax)) := fun t ↦
    (measurable_pi_apply t).comap_le
  have hdisj : Disjoint ({⟨k, hk⟩} : Set (Fin tMax)) {t : Fin tMax | (t : ℕ) < k} := by
    rw [Set.disjoint_singleton_left]
    simp
  have hsup := ProbabilityTheory.indep_iSup_of_disjoint hle hind hdisj
  have hleft :
      (⨆ i ∈ ({⟨k, hk⟩} : Set (Fin tMax)),
        MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω i) inferInstance) =
        MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω ⟨k, hk⟩) inferInstance := by
    simp
  have hright :
      (⨆ t ∈ {t : Fin tMax | (t : ℕ) < k},
        MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω t) inferInstance) =
        epochFiltration n b tMax k := by
    simp [epochFiltration_apply, Set.mem_ofPred_eq]
  rw [hleft, hright] at hsup
  exact hsup

/-- Exact conditional expectation over `epochFiltration n b tMax k` of a `k`-th step observable
`ω ↦ Φ ω (ω ⟨k, hk⟩)` equals the integral of `Φ ω ·` over `uniformBatch n b`. -/
theorem condExp_epochFiltration_step {n b tMax k : ℕ} [NeZero n] (hk : k < tMax)
    (Φ : EpochSample n b tMax → Batch n b → ℝ)
    (hΦ : ∀ β, StronglyMeasurable[epochFiltration n b tMax k] (fun ω ↦ Φ ω β)) :
    (epochMeasure n b tMax)[fun ω ↦ Φ ω (ω ⟨k, hk⟩) | epochFiltration n b tMax k] =ᵐ[
        epochMeasure n b tMax]
      fun ω ↦ ∫ β : Batch n b, Φ ω β ∂(uniformBatch n b) := by
  set μ := epochMeasure n b tMax
  have hℱk_le : epochFiltration n b tMax k ≤ MeasurableSpace.pi := (epochFiltration n b tMax).le k
  have hind := indep_coord_epochFiltration hk (n := n) (b := b)
  let term : Batch n b → EpochSample n b tMax → ℝ :=
    fun β ω ↦ Φ ω β * Set.indicator {ω' | ω' ⟨k, hk⟩ = β} (fun _ ↦ 1) ω
  have hsplit : (fun ω : EpochSample n b tMax ↦ Φ ω (ω ⟨k, hk⟩)) = ∑ β : Batch n b, term β := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (ω ⟨k, hk⟩)]
    · simp [term]
    · intro β _ hβ
      simp [term, Set.indicator_of_notMem, Ne.symm hβ]
    · simp
  rw [hsplit]
  have hint_term : ∀ β : Batch n b, Integrable (term β) μ := fun _ ↦ Integrable.of_finite
  have hsum := condExp_finsetSum (μ := μ) (s := Finset.univ) (fun β _ ↦ hint_term β)
    (epochFiltration n b tMax k)
  have hterm : ∀ β : Batch n b,
      μ[term β | epochFiltration n b tMax k] =ᵐ[μ]
        fun ω ↦ (uniformBatch n b {β}).toReal * Φ ω β := fun β ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hΦ β) (hint_term β) Integrable.of_finite
    have hind_meas : StronglyMeasurable[
        MeasurableSpace.comap (fun ω : EpochSample n b tMax ↦ ω ⟨k, hk⟩) inferInstance]
        (Set.indicator {ω' : EpochSample n b tMax | ω' ⟨k, hk⟩ = β} (fun _ ↦ (1 : ℝ))) := by
      refine stronglyMeasurable_const.indicator ?_
      exact ⟨{β}, MeasurableSet.of_discrete, rfl⟩
    have hce_ind := MeasureTheory.condExp_indep_eq
      ((measurable_pi_apply ⟨k, hk⟩).comap_le) hℱk_le hind_meas hind
    have hint_eq : μ[Set.indicator {ω' : EpochSample n b tMax | ω' ⟨k, hk⟩ = β} (fun _ ↦ (1 : ℝ))] =
        (uniformBatch n b {β}).toReal := by
      have hpre : {ω' : EpochSample n b tMax | ω' ⟨k, hk⟩ = β} =
          (fun ω' ↦ ω' ⟨k, hk⟩) ⁻¹' {β} := rfl
      have hmeas_pre : MeasurableSet
          ((fun ω' : EpochSample n b tMax ↦ ω' ⟨k, hk⟩) ⁻¹' {β}) :=
        (measurable_pi_apply (⟨k, hk⟩ : Fin tMax)) (MeasurableSet.singleton β)
      have hmp : MeasurePreserving (fun ω : EpochSample n b tMax ↦ ω ⟨k, hk⟩)
          μ (uniformBatch n b) :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin tMax ↦ uniformBatch n b)
          (⟨k, hk⟩ : Fin tMax)
      rw [hpre, integral_indicator hmeas_pre, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, hmp.measure_preimage (MeasurableSet.singleton β).nullMeasurableSet]
    filter_upwards [hpull, hce_ind] with ω h1 h2
    rw [show term β = (fun ω ↦ Φ ω β) *
      Set.indicator {ω' : EpochSample n b tMax | ω' ⟨k, hk⟩ = β} (fun _ ↦ 1) from rfl, h1]
    simp only [Pi.mul_apply]
    rw [h2, hint_eq, mul_comm]
  filter_upwards [hsum, ae_all_iff.mpr hterm] with ω hsumω htermω
  rw [hsumω, Finset.sum_apply, Finset.sum_congr rfl fun β _ ↦ htermω β,
    MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Measure.real_def, smul_eq_mul]

end ProbabilitySetup

section StoppingTimes

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- Stopping criterion at step `t`: either `‖Δ_t‖_H² > e² ‖Δ̃‖_H²` or
`‖Δ_t‖_H² < (κ α² γ / n) ‖Δ̃‖_H²`. -/
noncomputable def stopPred (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (t : ℕ) : Prop :=
  let xt := innerIterate P Hhat eta xtilde ω t
  P.localNorm xStar (xt - xStar) ^ 2 > Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 ∨
    P.localNorm xStar (xt - xStar) ^ 2 <
      (P.kappa * alpha ^ 2 * gamma / n) * P.localNorm xStar (xtilde - xStar) ^ 2

/-- Characterization of `stopPred` as exiting the `[κ α² γ / n, e²]` squared-error band. -/
theorem stopPred_iff (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (t : ℕ) :
    stopPred P xStar Hhat eta xtilde alpha gamma ω t ↔
      P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 >
          Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 ∨
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / n) *
            P.localNorm xStar (xtilde - xStar) ^ 2 := Iff.rfl

/-- Resume criterion at step `t`: `(κ α² γ / n) ‖Δ̃‖_H² ≤ ‖Δ_t‖_H² ≤ e² ‖Δ̃‖_H²`. -/
noncomputable def resumePred (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (t : ℕ) : Prop :=
  let xt := innerIterate P Hhat eta xtilde ω t
  (P.kappa * alpha ^ 2 * gamma / n) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
      P.localNorm xStar (xt - xStar) ^ 2 ∧
    P.localNorm xStar (xt - xStar) ^ 2 ≤ Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2

/-- Characterization of `resumePred` as membership in the `[κ α² γ / n, e²]` squared-error band. -/
theorem resumePred_iff (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (t : ℕ) :
    resumePred P xStar Hhat eta xtilde alpha gamma ω t ↔
      (P.kappa * alpha ^ 2 * gamma / n) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 ∧
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 ≤
          Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := Iff.rfl

/-- First index `t ∈ (a, tMax]` satisfying `p t`, or `tMax` if none exists. -/
noncomputable def firstAfter (p : ℕ → Prop) (a tMax : ℕ) : ℕ := by
  classical
  exact if h : ∃ t ∈ Finset.Ioc a tMax, p t then
    (Finset.Ioc a tMax |>.filter p).min'
      (let ⟨t, ht1, ht2⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨ht1, ht2⟩⟩)
  else tMax

/-- `firstAfter p a tMax` never exceeds the horizon `tMax`. -/
lemma firstAfter_le (p : ℕ → Prop) (a tMax : ℕ) : firstAfter p a tMax ≤ tMax := by
  classical
  unfold firstAfter
  split_ifs with h
  · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).2
  · exact le_rfl

/-- Strict progress `a < firstAfter p a tMax` whenever `a < tMax`. -/
lemma lt_firstAfter (p : ℕ → Prop) {a tMax : ℕ} (ha : a < tMax) :
    a < firstAfter p a tMax := by
  classical
  unfold firstAfter
  split_ifs with h
  · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).1
  · exact ha

/-- Minimality of `firstAfter`: `¬ p t` for every `t` strictly between `a` and `firstAfter`. -/
lemma not_pred_of_lt_firstAfter {p : ℕ → Prop} {a tMax t : ℕ}
    (hat : a < t) (ht : t < firstAfter p a tMax) : ¬ p t := by
  classical
  have hle_max : t ≤ tMax := ht.le.trans (firstAfter_le p a tMax)
  unfold firstAfter at ht
  split_ifs at ht with h
  · intro hp
    have hmem : t ∈ (Finset.Ioc a tMax).filter p :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hat, hle_max⟩, hp⟩
    have hmin := Finset.min'_le _ _ hmem
    omega
  · intro hp
    exact h ⟨t, Finset.mem_Ioc.mpr ⟨hat, hle_max⟩, hp⟩

/-- When `firstAfter p a tMax < tMax`, the predicate `p` holds at `firstAfter p a tMax`. -/
lemma pred_firstAfter_of_lt {p : ℕ → Prop} {a tMax : ℕ}
    (h : firstAfter p a tMax < tMax) : p (firstAfter p a tMax) := by
  classical
  unfold firstAfter at h ⊢
  split_ifs at h ⊢ with hex
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  · exact absurd h (lt_irrefl _)

/-- At the boundary `a = tMax`, `firstAfter p tMax tMax = tMax`. -/
lemma firstAfter_self_eq (p : ℕ → Prop) (tMax : ℕ) :
    firstAfter p tMax tMax = tMax := by
  classical
  unfold firstAfter
  split_ifs with hex
  · rcases hex with ⟨t, ht, _⟩
    simp at ht
  · rfl

/-- Beyond the horizon (`tMax ≤ a`), `firstAfter p a tMax = tMax`. -/
lemma firstAfter_of_ge (p : ℕ → Prop) {a tMax : ℕ} (ha : tMax ≤ a) :
    firstAfter p a tMax = tMax := by
  classical
  unfold firstAfter
  split_ifs with hex
  · rcases hex with ⟨t, ht, _⟩
    simp only [Finset.mem_Ioc] at ht
    omega
  · rfl

/-- Joint non-mutual recursion for the alternating resume and stopping times `(L_i, T_i)`,
bounded by `tMax`. -/
noncomputable def stoppingPair (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) : ℕ → ℕ × ℕ
  | 0 => (0, firstAfter (stopPred P xStar Hhat eta xtilde alpha gamma ω) 0 tMax)
  | i + 1 =>
    let Lnext := firstAfter (resumePred P xStar Hhat eta xtilde alpha gamma ω)
      (stoppingPair P xStar Hhat eta xtilde alpha gamma ω i).2 tMax
    (Lnext, firstAfter (stopPred P xStar Hhat eta xtilde alpha gamma ω) Lnext tMax)

/-- Resume times $L_i$: `L_0 = 0`, and `L_{i+1}` is the first `t > T_i` up to `tMax` where
`resumePred` holds (defaulting to `tMax`). -/
noncomputable def resumeTime (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) : ℕ :=
  (stoppingPair P xStar Hhat eta xtilde alpha gamma ω i).1

/-- Stopping times $T_i$: first `t > L_i` up to `tMax` where `stopPred` holds
(defaulting to `tMax`). -/
noncomputable def stoppingTime (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) : ℕ :=
  (stoppingPair P xStar Hhat eta xtilde alpha gamma ω i).2

/-- Initial resume time `L_0 = 0`. -/
theorem resumeTime_zero (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) :
    resumeTime P xStar Hhat eta xtilde alpha gamma ω 0 = 0 := rfl

/-- First stopping time `T_0` as `firstAfter stopPred 0 tMax`. -/
theorem stoppingTime_zero (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) :
    stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 =
      firstAfter (stopPred P xStar Hhat eta xtilde alpha gamma ω) 0 tMax := rfl

/-- Step recurrence `L_{i+1} = firstAfter resumePred T_i tMax`. -/
theorem resumeTime_succ (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) :
    resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) =
      firstAfter (resumePred P xStar Hhat eta xtilde alpha gamma ω)
        (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) tMax := rfl

/-- Step recurrence `T_{i+1} = firstAfter stopPred L_{i+1} tMax`. -/
theorem stoppingTime_succ (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) :
    stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) =
      firstAfter (stopPred P xStar Hhat eta xtilde alpha gamma ω)
        (resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) tMax := rfl

/-- Every stopping time `T_i` is bounded above by `tMax`. -/
theorem stoppingTime_le (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) :
    stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤ tMax := by
  cases i with
  | zero => exact firstAfter_le _ _ _
  | succ i => exact firstAfter_le _ _ _

/-- Every resume time `L_i` is bounded above by `tMax`. -/
theorem resumeTime_le (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) :
    resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ tMax := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact firstAfter_le _ _ _

/-- Ordering `L_i ≤ T_i` between each resume time and its paired stopping time. -/
theorem resumeTime_le_stoppingTime (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) :
    resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤
      stoppingTime P xStar Hhat eta xtilde alpha gamma ω i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rcases eq_or_lt_of_le (resumeTime_le P xStar Hhat eta xtilde alpha gamma ω (i + 1)) with
      h | h
    · rw [stoppingTime_succ, h, firstAfter_self_eq]
    · rw [stoppingTime_succ]
      exact (lt_firstAfter _ h).le

/-- Ordering `T_i ≤ L_{i+1}` between each stopping time and the next resume time. -/
theorem stoppingTime_le_resumeTime_succ (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) :
    stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤
      resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) := by
  rcases eq_or_lt_of_le (stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω i) with h | h
  · rw [resumeTime_succ, h, firstAfter_self_eq]
  · rw [resumeTime_succ]
    exact (lt_firstAfter _ h).le

/-- Either `L_i < T_i` or `T_i = tMax`. -/
theorem stoppingTime_lt_or_eq (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) :
    resumeTime P xStar Hhat eta xtilde alpha gamma ω i <
        stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ∨
      stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = tMax := by
  rcases eq_or_lt_of_le (resumeTime_le P xStar Hhat eta xtilde alpha gamma ω i) with h | h
  · right
    cases i with
    | zero =>
      rw [resumeTime_zero] at h
      rw [stoppingTime_zero, firstAfter_of_ge _ h.ge]
    | succ i =>
      rw [stoppingTime_succ, h, firstAfter_self_eq]
  · left
    cases i with
    | zero => exact lt_firstAfter _ h
    | succ i => exact lt_firstAfter _ h

/-- Whenever `T_i < tMax`, `stopPred` holds at `T_i`. -/
theorem stopPred_of_stoppingTime_lt (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ)
    (h : stoppingTime P xStar Hhat eta xtilde alpha gamma ω i < tMax) :
    stopPred P xStar Hhat eta xtilde alpha gamma ω
      (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) := by
  cases i with
  | zero => exact pred_firstAfter_of_lt h
  | succ i => exact pred_firstAfter_of_lt h

/-- Whenever `L_{i+1} < tMax`, `resumePred` holds at `L_{i+1}`. -/
theorem resumePred_of_resumeTime_succ_lt (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ)
    (h : resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) < tMax) :
    resumePred P xStar Hhat eta xtilde alpha gamma ω
      (resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) :=
  pred_firstAfter_of_lt h

/-- `stopPred` fails strictly between `L_i` and `T_i`. -/
theorem not_stopPred_between (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i t : ℕ)
    (ht1 : resumeTime P xStar Hhat eta xtilde alpha gamma ω i < t)
    (ht2 : t < stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) :
    ¬ stopPred P xStar Hhat eta xtilde alpha gamma ω t := by
  cases i with
  | zero => exact not_pred_of_lt_firstAfter ht1 ht2
  | succ i => exact not_pred_of_lt_firstAfter ht1 ht2

/-- Unconditional pathwise upper bound `‖Δ_t‖_H² ≤ e² ‖Δ̃‖_H²` for all `L_0 ≤ t < T_0`. -/
theorem remark2a_first_stop_time_pathwise (P : FiniteSumProblem ι n)
    (xStar : EuclideanSpace ℝ ι) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b tMax : ℕ} (alpha gamma : ℝ)
    (ω : EpochSample n b tMax) (t : ℕ)
    (ht : t < stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0) :
    P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [innerIterate_zero]
    have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    nlinarith [sq_nonneg (P.localNorm xStar (xtilde - xStar))]
  · have hns := not_stopPred_between P xStar Hhat eta xtilde alpha gamma ω 0 t
      (by rw [resumeTime_zero]; exact ht_pos) ht
    rw [stopPred_iff] at hns
    push Not at hns
    exact hns.1

/-- `resumePred` fails strictly between `T_i` and `L_{i+1}`. -/
theorem not_resumePred_between (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i t : ℕ)
    (ht1 : stoppingTime P xStar Hhat eta xtilde alpha gamma ω i < t)
    (ht2 : t < resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) :
    ¬ resumePred P xStar Hhat eta xtilde alpha gamma ω t :=
  not_pred_of_lt_firstAfter ht1 ht2

/-- Strict linear growth `min (2 * i + 1) tMax ≤ T_i` and `min (2 * i + 2) tMax ≤ L_{i+1}`
bounding the total number of distinct stopping/resume realizations by `tMax`. -/
theorem stoppingTime_ge_add (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (ω : EpochSample n b tMax) (i : ℕ) :
    min (2 * i + 1) tMax ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ∧
      min (2 * i + 2) tMax ≤ resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) := by
  induction i with
  | zero =>
    set T0 := stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0
    set L1 := resumeTime P xStar Hhat eta xtilde alpha gamma ω 1
    have hT0 : min 1 tMax ≤ T0 := by
      rcases eq_or_lt_of_le (Nat.zero_le tMax) with ht | ht
      · exact le_trans (by omega : min 1 tMax ≤ 0) (Nat.zero_le _)
      · have hlt : 0 < T0 := by
          change 0 < stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0
          rw [stoppingTime_zero]
          exact lt_firstAfter _ ht
        exact min_le_of_left_le (Nat.succ_le_of_lt hlt)
    have hL1 : min 2 tMax ≤ L1 := by
      rcases eq_or_lt_of_le (stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω 0) with ht | ht
      · have hL1_eq : L1 = tMax := by
          change resumeTime P xStar Hhat eta xtilde alpha gamma ω 1 = tMax
          rw [resumeTime_succ, ht, firstAfter_self_eq]
        rw [hL1_eq]
        exact min_le_right _ _
      · have hlt : T0 < L1 := by
          change stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 <
            resumeTime P xStar Hhat eta xtilde alpha gamma ω 1
          rw [resumeTime_succ]
          exact lt_firstAfter _ ht
        rcases min_le_iff.mp hT0 with h1 | h2
        · exact min_le_of_left_le (by omega)
        · exact min_le_of_right_le (by omega)
    exact ⟨hT0, hL1⟩
  | succ i ih =>
    set Li1 := resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)
    set Ti1 := stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)
    set Li2 := resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 2)
    have hih2 : min (2 * i + 2) tMax ≤ Li1 := ih.2
    have hTi : min (2 * (i + 1) + 1) tMax ≤ Ti1 := by
      rcases eq_or_lt_of_le (resumeTime_le P xStar Hhat eta xtilde alpha gamma ω (i + 1)) with
        ht | ht
      · have hTi_eq : Ti1 = tMax := by
          change stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) = tMax
          rw [stoppingTime_succ, ht, firstAfter_self_eq]
        rw [hTi_eq]
        exact min_le_right _ _
      · have hlt : Li1 < Ti1 := by
          change resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) <
            stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)
          rw [stoppingTime_succ]
          exact lt_firstAfter _ ht
        rcases min_le_iff.mp hih2 with h1 | h2
        · exact min_le_of_left_le (by omega)
        · exact min_le_of_right_le (by omega)
    have hLi : min (2 * (i + 1) + 2) tMax ≤ Li2 := by
      rcases eq_or_lt_of_le (stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω (i + 1)) with
        ht | ht
      · have hLi_eq : Li2 = tMax := by
          change resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 2) = tMax
          rw [resumeTime_succ, ht, firstAfter_self_eq]
        rw [hLi_eq]
        exact min_le_right _ _
      · have hlt : Ti1 < Li2 := by
          change stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) <
            resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 2)
          rw [resumeTime_succ]
          exact lt_firstAfter _ ht
        rcases min_le_iff.mp hTi with h1 | h2
        · exact min_le_of_left_le (by omega)
        · exact min_le_of_right_le (by omega)
    exact ⟨hTi, hLi⟩

end StoppingTimes

end Papers.arxiv_2404_14758

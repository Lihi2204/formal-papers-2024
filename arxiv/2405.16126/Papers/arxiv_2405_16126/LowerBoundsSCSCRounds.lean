module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.DFOBatchTrace
public import Papers.arxiv_2405_16126.LowerBoundsCC
public import Papers.arxiv_2405_16126.LowerBoundsCCRounds
public import Papers.arxiv_2405_16126.LowerBoundsSCSC

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SCSC Lower Bounds on Communication Rounds (Theorem 6) and Local Gradient Calls

Formalization of Theorem 6 (`\label{thm:lowerboundKscsc}`, communication-round lower bound
$\Omega((\delta/\mu)\log(1/\varepsilon))$ via a 3-group even/odd row split of $A$, in both
deterministic `DFOTrace` form `thm_lowerboundKscsc` and randomized batch-DFO form
`thm_lowerboundKscsc_batch`) and Appendix F.2 (`\label{lem:zero-chain3}`, local gradient-call lower
bound $\Omega((L/\mu)\log(1/\varepsilon))$ in both deterministic `DFOTrace` form
`lem_lowerboundG2scsc` and randomized batch-DFO form `lem_lowerboundG2scsc_batch`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`, lines 601–603,
1720–1722, 1766–1802).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Note 7): requires
$L \ge 2\mu$ (at $L = \mu$, $F(z) = \mu(z - z^*)$ is solved in 1 call / 1 round) and uses
upper-bidiagonal $A$ with scaling $(L - \mu)/2$ in `\label{eq123-badf}` instead of anti-diagonal
$\tilde{A}$ with scaling $L/2$.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Bilinear-Quadratic SCSC Objective Calculus -/

section QuadBilinearSCSC

/-- Bilinear-quadratic SCSC objective
$\langle x, M y \rangle + \frac{\mu}{2}\|x\|^2 - \frac{\mu}{2}\|y\|^2 + b\langle e_0, y \rangle$. -/
noncomputable def quadBilinearObj {d : ℕ} (M : Vec d →L[ℝ] Vec d) (μ b : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) : ℝ :=
  inner ℝ z.fst (M z.snd) + (μ / 2) * ‖z.fst‖ ^ 2 - (μ / 2) * ‖z.snd‖ ^ 2 +
    b * inner ℝ (stdBasis0 d) z.snd
theorem quadBilinearObj_def {d : ℕ} (M : Vec d →L[ℝ] Vec d) (μ b : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) :
    quadBilinearObj M μ b z = inner ℝ z.fst (M z.snd) + (μ / 2) * ‖z.fst‖ ^ 2 -
      (μ / 2) * ‖z.snd‖ ^ 2 + b * inner ℝ (stdBasis0 d) z.snd := rfl
/-- Linear gradient part $(x, y) \mapsto (M y + \mu x, M^\top x - \mu y)$. -/
noncomputable def quadBilinearGradMap {d : ℕ} (M Mt : Vec d →L[ℝ] Vec d) (μ : ℝ) :
    SaddleSpace (Vec d) (Vec d) →L[ℝ] SaddleSpace (Vec d) (Vec d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkZ (M z.snd + μ • z.fst) (Mt z.fst - μ • z.snd)
      map_add' := fun z₁ z₂ ↦ saddleSpace_ext
        (by change M (z₁.snd + z₂.snd) + μ • (z₁.fst + z₂.fst) =
              (M z₁.snd + μ • z₁.fst) + (M z₂.snd + μ • z₂.fst); rw [map_add, smul_add]; abel)
        (by change Mt (z₁.fst + z₂.fst) - μ • (z₁.snd + z₂.snd) =
              (Mt z₁.fst - μ • z₁.snd) + (Mt z₂.fst - μ • z₂.snd); rw [map_add, smul_add]; abel)
      map_smul' := fun c z ↦ saddleSpace_ext
        (by change M (c • z.snd) + μ • (c • z.fst) = c • (M z.snd + μ • z.fst)
            rw [map_smul, smul_add, smul_comm])
        (by change Mt (c • z.fst) - μ • (c • z.snd) = c • (Mt z.fst - μ • z.snd)
            rw [map_smul, smul_sub, smul_comm]) }
theorem quadBilinearGradMap_apply {d : ℕ} (M Mt : Vec d →L[ℝ] Vec d) (μ : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) :
    quadBilinearGradMap M Mt μ z = mkZ (M z.snd + μ • z.fst) (Mt z.fst - μ • z.snd) := rfl

private theorem norm_mkZ_le_mul {d : ℕ} {C : ℝ} (hC : 0 ≤ C) {u v : Vec d}
    {z : SaddleSpace (Vec d) (Vec d)} (hu : ‖u‖ ≤ C * ‖z.snd‖) (hv : ‖v‖ ≤ C * ‖z.fst‖) :
    ‖mkZ u v‖ ≤ C * ‖z‖ := by
  have hsq : ‖mkZ u v‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    rw [norm_mkZ_sq, mul_pow, norm_sq_eq z]; nlinarith [norm_nonneg u, norm_nonneg v]
  nlinarith [norm_nonneg (mkZ u v), mul_nonneg hC (norm_nonneg z)]

/-- Exact gradient of `quadBilinearObj M μ b` when `Mt` is the adjoint of `M`. -/
theorem hasGradientAt_quadBilinear {d : ℕ} {M Mt : Vec d →L[ℝ] Vec d}
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (Mt x) y) (μ b : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) :
    HasGradientAt (quadBilinearObj M μ b)
      (quadBilinearGradMap M Mt μ z + mkZ 0 (b • stdBasis0 d)) z := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨c / (‖M‖ + |μ| + 1), by positivity, fun h hh ↦ ?_⟩; rw [dist_zero_right] at hh
  have hrem : quadBilinearObj M μ b (z + h) - quadBilinearObj M μ b z -
      InnerProductSpace.toDual ℝ (SaddleSpace (Vec d) (Vec d))
        (quadBilinearGradMap M Mt μ z + mkZ 0 (b • stdBasis0 d)) h =
      inner ℝ h.fst (M h.snd) + (μ / 2) * (‖h.fst‖ ^ 2 - ‖h.snd‖ ^ 2) := by
    simp only [InnerProductSpace.toDual_apply_apply, quadBilinearObj_def,
      quadBilinearGradMap_apply, mkZ_add, add_zero, inner_eq, mkZ_fst, mkZ_snd]
    rw [show (z + h).fst = z.fst + h.fst from rfl, show (z + h).snd = z.snd + h.snd from rfl,
      map_add, inner_add_left, inner_add_right, inner_add_right, norm_add_sq_real, norm_add_sq_real,
      inner_add_right, inner_add_left, inner_add_left, inner_sub_left]
    simp only [inner_smul_left, conj_trivial]
    rw [real_inner_comm (M z.snd) h.fst, hadj z.fst h.snd]; ring
  rw [hrem, Real.norm_eq_abs]
  have hf : ‖h.fst‖ ≤ ‖h‖ := by
    nlinarith [norm_sq_eq h, sq_nonneg ‖h.snd‖, norm_nonneg h.fst, norm_nonneg h]
  have hs : ‖h.snd‖ ≤ ‖h‖ := by
    nlinarith [norm_sq_eq h, sq_nonneg ‖h.fst‖, norm_nonneg h.snd, norm_nonneg h]
  have h1 : |inner ℝ h.fst (M h.snd)| ≤ ‖M‖ * ‖h‖ ^ 2 :=
    calc |inner ℝ h.fst (M h.snd)| ≤ ‖h.fst‖ * ‖M h.snd‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖h‖ * (‖M‖ * ‖h‖) := mul_le_mul hf (le_trans (M.le_opNorm h.snd)
          (mul_le_mul_of_nonneg_left hs (norm_nonneg M))) (norm_nonneg _) (norm_nonneg _)
      _ = ‖M‖ * ‖h‖ ^ 2 := by ring
  have h2 : |(μ / 2) * (‖h.fst‖ ^ 2 - ‖h.snd‖ ^ 2)| ≤ |μ| * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have : |‖h.fst‖ ^ 2 - ‖h.snd‖ ^ 2| ≤ ‖h‖ ^ 2 := abs_le.mpr
      ⟨by nlinarith [norm_sq_eq h, sq_nonneg ‖h.fst‖],
       by nlinarith [norm_sq_eq h, sq_nonneg ‖h.snd‖]⟩
    nlinarith [abs_nonneg μ]
  nlinarith [abs_add_le (inner ℝ h.fst (M h.snd)) ((μ / 2) * (‖h.fst‖ ^ 2 - ‖h.snd‖ ^ 2)),
    (lt_div_iff₀ (by positivity : 0 < ‖M‖ + |μ| + 1)).mp hh, norm_nonneg h]
/-- Explicit formula for `gradient (quadBilinearObj M μ b)`. -/
theorem gradient_quadBilinear {d : ℕ} {M Mt : Vec d →L[ℝ] Vec d}
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (Mt x) y) (μ b : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) :
    gradient (quadBilinearObj M μ b) z = quadBilinearGradMap M Mt μ z + mkZ 0 (b • stdBasis0 d) :=
  (hasGradientAt_quadBilinear hadj μ b z).gradient
/-- Differentiability of `quadBilinearObj` and its gradient, and its constant Hessian operator. -/
theorem quadBilinear_hessian {d : ℕ} {M Mt : Vec d →L[ℝ] Vec d}
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (Mt x) y) (μ b : ℝ) :
    Differentiable ℝ (quadBilinearObj M μ b) ∧ Differentiable ℝ (gradient (quadBilinearObj M μ b)) ∧
    ∀ z, hessianOp (quadBilinearObj M μ b) z = quadBilinearGradMap M Mt μ := by
  have hg : gradient (quadBilinearObj M μ b) = fun w ↦
      quadBilinearGradMap M Mt μ w + mkZ 0 (b • stdBasis0 d) :=
    funext (gradient_quadBilinear hadj μ b)
  exact ⟨fun z ↦ (hasGradientAt_quadBilinear hadj μ b z).differentiableAt,
    by rw [hg]; exact (quadBilinearGradMap M Mt μ).differentiable.add (differentiable_const _),
    fun z ↦ by rw [hessianOp_def, hg]
               exact ((quadBilinearGradMap M Mt μ).hasFDerivAt.add_const _).fderiv⟩
/-- Explicit formula for `canonicalSaddleOp (quadBilinearObj M μ b)`. -/
theorem canonicalSaddleOp_quadBilinear {d : ℕ} {M Mt : Vec d →L[ℝ] Vec d}
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (Mt x) y) (μ b : ℝ)
    (z : SaddleSpace (Vec d) (Vec d)) :
    canonicalSaddleOp (quadBilinearObj M μ b) z =
      mkZ (M z.snd + μ • z.fst) (-(Mt z.fst) + μ • z.snd - b • stdBasis0 d) := by
  rw [canonicalSaddleOp_def, gradient_quadBilinear hadj μ b, signFlip_def]
  exact saddleSpace_ext (by simp [quadBilinearGradMap_apply])
    (by simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_snd]; abel)
/-- Difference formula for `canonicalSaddleOp (quadBilinearObj M μ b)` (linear term cancels). -/
theorem canonicalSaddleOp_quadBilinear_sub {d : ℕ} {M Mt : Vec d →L[ℝ] Vec d}
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (Mt x) y) (μ b : ℝ)
    (z₁ z₂ : SaddleSpace (Vec d) (Vec d)) :
    canonicalSaddleOp (quadBilinearObj M μ b) z₁ - canonicalSaddleOp (quadBilinearObj M μ b) z₂ =
      mkZ (M (z₁.snd - z₂.snd)) (-(Mt (z₁.fst - z₂.fst))) + μ • (z₁ - z₂) := by
  rw [canonicalSaddleOp_quadBilinear hadj, canonicalSaddleOp_quadBilinear hadj]
  exact saddleSpace_ext
    (by change (M z₁.snd + μ • z₁.fst) - (M z₂.snd + μ • z₂.fst) =
          M (z₁.snd - z₂.snd) + μ • (z₁.fst - z₂.fst); rw [map_sub, smul_sub]; abel)
    (by change (-(Mt z₁.fst) + μ • z₁.snd - b • stdBasis0 d) -
          (-(Mt z₂.fst) + μ • z₂.snd - b • stdBasis0 d) =
          -(Mt (z₁.fst - z₂.fst)) + μ • (z₁.snd - z₂.snd); rw [map_sub, smul_sub]; abel)
/-- Smoothness of `canonicalSaddleOp (quadBilinearObj M μ b)`. -/
theorem isSmoothOp_quadBilinear {d : ℕ} {M Mt : Vec d →L[ℝ] Vec d}
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (Mt x) y) {μ b C L : ℝ} (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (hCL : C + μ ≤ L) (hM : ∀ y, ‖M y‖ ≤ C * ‖y‖) (hMt : ∀ x, ‖Mt x‖ ≤ C * ‖x‖) :
    IsSmoothOp (canonicalSaddleOp (quadBilinearObj M μ b)) L := fun z₁ z₂ ↦ by
  rw [canonicalSaddleOp_quadBilinear_sub hadj]
  have hb : ‖mkZ (M (z₁.snd - z₂.snd)) (-(Mt (z₁.fst - z₂.fst)))‖ ≤ C * ‖z₁ - z₂‖ :=
    norm_mkZ_le_mul hC (hM _) (by rw [norm_neg]; exact hMt _)
  have htri := norm_add_le (mkZ (M (z₁.snd - z₂.snd)) (-(Mt (z₁.fst - z₂.fst)))) (μ • (z₁ - z₂))
  rw [norm_smul, Real.norm_of_nonneg hμ] at htri; nlinarith [norm_nonneg (z₁ - z₂)]
/-- Exact $\mu$-strong-convexity-$\mu$-strong-concavity of `quadBilinearObj M μ b`. -/
theorem isStronglyConvexConcave_quadBilinear {d : ℕ} {M Mt : Vec d →L[ℝ] Vec d}
    (hadj : ∀ x y, inner ℝ x (M y) = inner ℝ (Mt x) y) (μ b : ℝ) :
    IsStronglyConvexConcave (quadBilinearObj M μ b)
      (canonicalSaddleOp (quadBilinearObj M μ b)) μ := by
  refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩ <;>
    (rw [quadBilinearObj_def, quadBilinearObj_def, canonicalSaddleOp_quadBilinear hadj]
     simp only [mkZ_fst, mkZ_snd, inner_sub_left, inner_add_left, inner_neg_left,
       inner_smul_left, conj_trivial, inner_sub_right, real_inner_self_eq_norm_sq])
  · rw [norm_sub_sq_real, real_inner_comm x x', real_inner_comm (M y) x, real_inner_comm (M y) x']
    linarith
  · rw [norm_sub_sq_real, real_inner_comm y y', hadj x y, hadj x y']; linarith
/-- Operator-norm bound for differences of `quadBilinearGradMap` with shared curvature `μ`. -/
theorem norm_quadBilinearGradMap_sub_le {d : ℕ} {M₁ Mt₁ M₂ Mt₂ : Vec d →L[ℝ] Vec d} {μ C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ y, ‖(M₁ - M₂) y‖ ≤ C * ‖y‖) (hMt : ∀ x, ‖(Mt₁ - Mt₂) x‖ ≤ C * ‖x‖) :
    ‖quadBilinearGradMap M₁ Mt₁ μ - quadBilinearGradMap M₂ Mt₂ μ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z ↦ ?_
  have heq : (quadBilinearGradMap M₁ Mt₁ μ - quadBilinearGradMap M₂ Mt₂ μ) z =
      mkZ ((M₁ - M₂) z.snd) ((Mt₁ - Mt₂) z.fst) := saddleSpace_ext
    (by change (M₁ z.snd + μ • z.fst) - (M₂ z.snd + μ • z.fst) = M₁ z.snd - M₂ z.snd; abel)
    (by change (Mt₁ z.fst - μ • z.snd) - (Mt₂ z.fst - μ • z.snd) = Mt₁ z.fst - Mt₂ z.fst; abel)
  rw [heq]; exact norm_mkZ_le_mul hC (hM z.snd) (hMt z.fst)
/-- Existence of `b₀ > 0` normalizing `‖y^*‖ = 1` for the bidiagonal SCSC saddle point. -/
theorem exists_unit_tridiag_b0 {d : ℕ} (hd : 0 < d) {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ‖tridiagSaddleY d (μ ^ 2 / c ^ 2) (μ * b₀ / c ^ 2)‖ = 1 := by
  set y₁ := tridiagSaddleY d (μ ^ 2 / c ^ 2) 1
  have hy₁ : 0 < ‖y₁‖ := tridiagSaddleY_norm_pos hd (by positivity) one_ne_zero
  refine ⟨c ^ 2 / (μ * ‖y₁‖), by positivity, ?_⟩
  have hsmul : tridiagSaddleY d (μ ^ 2 / c ^ 2) (μ * (c ^ 2 / (μ * ‖y₁‖)) / c ^ 2) = ‖y₁‖⁻¹ • y₁ :=
    WithLp.ofLp_injective 2 <| funext fun j ↦ by
      simp only [y₁, tridiagSaddleY_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hc.ne', hμ.ne', hy₁.ne']
  rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy₁.le), inv_mul_cancel₀ hy₁.ne']
/-- Non-vanishing of `mkZ x y` whenever `‖y‖ = 1`. -/
theorem mkZ_ne_zero_of_norm_snd_eq_one {d : ℕ} {x y : Vec d} (hy : ‖y‖ = 1) : mkZ x y ≠ 0 :=
  fun h0 ↦ by
    have : y = 0 := congrArg (fun z : SaddleSpace (Vec d) (Vec d) ↦ z.snd) h0
    rw [this, norm_zero] at hy; norm_num at hy
/-- Exponential lower bound on `tridiagDecayRate α ^ (2 * M)` from `2 * log(q(α)⁻¹) ≤ R`. -/
theorem exp_neg_mul_le_tridiagDecayRate_pow {α R : ℝ} (hα : 0 < α) (M : ℕ)
    (hR : 2 * Real.log (tridiagDecayRate α)⁻¹ ≤ R) :
    Real.exp (-(R * (M : ℝ))) ≤ tridiagDecayRate α ^ (2 * M) := by
  have hq := (tridiagDecayRate_mem_Ioo hα).1; rw [Real.log_inv] at hR
  calc Real.exp (-(R * (M : ℝ)))
      ≤ Real.exp ((2 * M : ℕ) * Real.log (tridiagDecayRate α)) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) M])
    _ = tridiagDecayRate α ^ (2 * M) := by rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
/-- Logarithmic complexity lower bound from zero-chain containment and `‖y^*‖ = 1`. -/
theorem tridiag_zeroChain_rate_ge {d M L₀ : ℕ} {α r R ε : ℝ} (hα : 0 < α) (hL₀ : 0 < L₀)
    (hd : M + 2 * L₀ ≤ d) (hqL : tridiagDecayRate α ^ (2 * L₀) ≤ 1 / 2)
    (hR : 2 * Real.log (tridiagDecayRate α)⁻¹ ≤ R) {xHat xStar yHat : Vec d}
    (hy_unit : ‖tridiagSaddleY d α r‖ = 1) (hyHat : inZeroChain M yHat)
    (herr : ‖mkZ xHat yHat - mkZ xStar (tridiagSaddleY d α r)‖ ^ 2 ≤ ε) :
    Real.log (1 / (8 * ε)) ≤ R * (M : ℝ) := by
  have htail := tridiagSaddleY_zeroChain_dist_sq_ge hα hL₀ hd hqL hyHat (r := r)
  rw [hy_unit, one_pow, mul_one] at htail
  have hdist : ‖yHat - tridiagSaddleY d α r‖ ^ 2 ≤ ε := le_trans
    (by rw [mkZ_sub, norm_mkZ_sq]; linarith [sq_nonneg ‖xHat - xStar‖]) herr
  have hexp := exp_neg_mul_le_tridiagDecayRate_pow hα M hR
  have h2 : -(R * (M : ℝ)) ≤ Real.log (8 * ε) := by
    rw [← Real.log_exp (-(R * (M : ℝ)))]; exact Real.log_le_log (Real.exp_pos _) (by linarith)
  rw [one_div, Real.log_inv]; linarith

end QuadBilinearSCSC

/-! ### Continuous Linear Bidiagonal and Coordinate-Masked Operators -/

section MaskedBidiag

/-- Scaled adjoint identity $\langle x, c A y \rangle = \langle c A^\top x, y \rangle$. -/
theorem inner_smul_upperBidiagCLM {d : ℕ} (c : ℝ) (x y : Vec d) :
    inner ℝ x ((c • upperBidiagCLM d) y) = inner ℝ ((c • lowerBidiagCLM d) x) y := by
  simp only [smul_apply, upperBidiagCLM_apply, lowerBidiagCLM_apply, inner_smul_right,
    inner_smul_left, conj_trivial]
  rw [real_inner_comm (upperBidiagMul y) x, ← inner_lowerBidiagMul, real_inner_comm]
/-- Stationarity of the closed-form bidiagonal SCSC saddle point. -/
theorem canonicalSaddleOp_tridiag_zero {d : ℕ} (hd : 0 < d) {c μ b₀ : ℝ}
    (hc : 0 < c) (hμ : 0 < μ) :
    canonicalSaddleOp (quadBilinearObj (c • upperBidiagCLM d) μ b₀)
      (mkZ (tridiagSaddleX d c μ b₀) (tridiagSaddleY d (μ ^ 2 / c ^ 2) (μ * b₀ / c ^ 2))) = 0 := by
  rw [canonicalSaddleOp_quadBilinear (inner_smul_upperBidiagCLM c)]
  obtain ⟨hsx, hsy⟩ := tridiagSaddle_isStationary hd hc hμ (b₀ := b₀)
  apply saddleSpace_ext <;> simpa using ‹_›
/-- Coordinate projection onto indices satisfying `p : ℕ → Prop`. -/
noncomputable def coordMask (p : ℕ → Prop) [DecidablePred p] (d : ℕ) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun j : Fin d ↦ if p j.val then v.ofLp j else 0
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 <| funext fun j ↦ by
        change (if p j.val then u.ofLp j + v.ofLp j else 0) =
          (if p j.val then u.ofLp j else 0) + (if p j.val then v.ofLp j else 0); split_ifs <;> ring
      map_smul' := fun c v ↦ WithLp.ofLp_injective 2 <| funext fun j ↦ by
        change (if p j.val then c * v.ofLp j else 0) = c * (if p j.val then v.ofLp j else 0)
        split_ifs <;> ring }
@[simp, grind =] theorem coordMask_apply {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (v : Vec d) (j : Fin d) : (coordMask p d v).ofLp j = if p j.val then v.ofLp j else 0 := rfl

private theorem norm_coordMask_le {p : ℕ → Prop} [DecidablePred p] {d : ℕ} (v : Vec d) :
    ‖coordMask p d v‖ ≤ ‖v‖ := by
  have hsq : ‖coordMask p d v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, coordMask_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs <;> [exact le_rfl; simpa using sq_nonneg _]
  nlinarith [norm_nonneg (coordMask p d v), norm_nonneg v]

/-- Row-masked upper-bidiagonal operator $P_p A$. -/
noncomputable def maskedUpperBidiag (p : ℕ → Prop) [DecidablePred p] (d : ℕ) :
    Vec d →L[ℝ] Vec d := (coordMask p d).comp (upperBidiagCLM d)
/-- Transpose of row-masked upper-bidiagonal operator $(P_p A)^\top = A^\top P_p$. -/
noncomputable def maskedLowerBidiag (p : ℕ → Prop) [DecidablePred p] (d : ℕ) :
    Vec d →L[ℝ] Vec d := (lowerBidiagCLM d).comp (coordMask p d)
@[simp, grind =] theorem maskedUpperBidiag_apply {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (y : Vec d) : maskedUpperBidiag p d y = coordMask p d (upperBidiagMul y) := rfl
@[simp, grind =] theorem maskedLowerBidiag_apply {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (x : Vec d) : maskedLowerBidiag p d x = lowerBidiagMul (coordMask p d x) := rfl
/-- Adjoint identity for `maskedUpperBidiag` and `maskedLowerBidiag`. -/
theorem inner_maskedUpperBidiag {p : ℕ → Prop} [DecidablePred p] {d : ℕ} (x y : Vec d) :
    inner ℝ x (maskedUpperBidiag p d y) = inner ℝ (maskedLowerBidiag p d x) y := by
  have hcm : inner ℝ x (coordMask p d (upperBidiagMul y)) =
      inner ℝ (coordMask p d x) (upperBidiagMul y) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, coordMask_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [maskedUpperBidiag_apply, maskedLowerBidiag_apply, hcm, real_inner_comm,
    ← inner_lowerBidiagMul, real_inner_comm]
/-- Norm bound `‖maskedUpperBidiag p d y‖ ≤ 2 * ‖y‖`. -/
theorem norm_maskedUpperBidiag_le {p : ℕ → Prop} [DecidablePred p] {d : ℕ} (y : Vec d) :
    ‖maskedUpperBidiag p d y‖ ≤ 2 * ‖y‖ := le_trans (norm_coordMask_le _) (norm_upperBidiagMul_le y)
/-- Norm bound `‖maskedLowerBidiag p d x‖ ≤ 2 * ‖x‖`. -/
theorem norm_maskedLowerBidiag_le {p : ℕ → Prop} [DecidablePred p] {d : ℕ} (x : Vec d) :
    ‖maskedLowerBidiag p d x‖ ≤ 2 * ‖x‖ :=
  (norm_lowerBidiagMul_le _).trans (mul_le_mul_of_nonneg_left (norm_coordMask_le x) (by norm_num))
/-- Monotonicity of `zeroChainSubspace`. -/
theorem zeroChainSubspace_mono {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    zeroChainSubspace d k₁ ≤ zeroChainSubspace d k₂ := fun _ hv ↦ inZeroChain_mono h hv
/-- Zero-chain preservation of `upperBidiagMul` (`F_k → F_k`). -/
theorem inZeroChain_upperBidiagMul {d k : ℕ} {y : Vec d} (hy : inZeroChain k y) :
    inZeroChain k (upperBidiagMul y) := fun j hj ↦ by
  rw [upperBidiagMul_apply]; split_ifs with hlt
  · rw [hy j hj, hy ⟨j.val + 1, hlt⟩ (by dsimp; omega), sub_self]
  · exact hy j hj
/-- Zero-chain shift of `lowerBidiagMul` (`F_k → F_{k+1}`). -/
theorem inZeroChain_lowerBidiagMul {d k : ℕ} {x : Vec d} (hx : inZeroChain k x) :
    inZeroChain (k + 1) (lowerBidiagMul x) := fun j hj ↦ by
  rw [lowerBidiagMul_apply]; simp only [show j.val ≠ 0 by omega, ↓reduceIte]
  rw [hx j (by omega), hx ⟨j.val - 1, by omega⟩ (by dsimp; omega), sub_self]
/-- Zero-chain sharpening: if `¬ p k` and `y ∈ F_{k+1}`, then `P_p A y ∈ F_k`. -/
theorem inZeroChain_maskedUpperBidiag_of_not {p : ℕ → Prop} [DecidablePred p]
    {d k : ℕ} (hnp : ¬ p k) {y : Vec d} (hy : inZeroChain (k + 1) y) :
    inZeroChain k (maskedUpperBidiag p d y) := fun j hj ↦ by
  rw [maskedUpperBidiag_apply, coordMask_apply]
  by_cases hjk : j.val = k
  · simp [hjk, hnp]
  · rw [inZeroChain_upperBidiagMul hy j (by omega), ite_self]
/-- Zero-chain shift of `maskedLowerBidiag` (`F_k → F_{k+1}`). -/
theorem inZeroChain_maskedLowerBidiag {p : ℕ → Prop} [DecidablePred p]
    {d k : ℕ} {x : Vec d} (hx : inZeroChain k x) :
    inZeroChain (k + 1) (maskedLowerBidiag p d x) :=
  inZeroChain_lowerBidiagMul fun j hj ↦ by
    change (coordMask p d x).ofLp j = 0; rw [coordMask_apply, hx j hj, ite_self]
/-- `stdBasis0 d ∈ F_1`. -/
theorem inZeroChain_one_stdBasis0 (d : ℕ) : inZeroChain 1 (stdBasis0 d) := fun j hj ↦ by
  simp [stdBasis0_apply, show j.val ≠ 0 by omega]

end MaskedBidiag

section BatchDFOBridge

private theorem filter_fin_lt_succ_rounds {R r : ℕ} (hlt : r < R) :
    Finset.univ.filter (fun k : Fin R ↦ k.val < r + 1) =
      insert ⟨r, hlt⟩ (Finset.univ.filter (fun k : Fin R ↦ k.val < r)) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun _ ↦ if he : k.val = r then Or.inl (Fin.ext he) else Or.inr (by omega),
    fun h ↦ h.elim (fun h ↦ h ▸ Nat.lt_succ_self r) (fun _ ↦ by omega)⟩

private theorem localGradClosure_dfoTrace {n d : ℕ} {hn : 0 < n}
    {gradX gradY : Fin n → Vec d → Vec d → Vec d}
    {M₁ M₂ : DFOMemory n d} {rounds comm grads c : ℕ}
    (htr : DFOTrace hn gradX gradY M₁ rounds comm grads)
    (hcl : LocalGradClosure gradX gradY M₁ M₂ c) :
    DFOTrace hn gradX gradY M₂ rounds comm (grads + c) := by
  induction hcl with
  | refl => simpa using htr
  | step i x' y' hx hy _ ih =>
    simpa only [Nat.add_assoc] using DFOTrace.localCall i x' y' hx hy ih

private theorem batchDFORoundStep_dfoTrace {n d : ℕ} {hn : 0 < n}
    {gradX gradY : Fin n → Vec d → Vec d → Vec d}
    {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n d} {rounds comm grads c : ℕ}
    (htr : DFOTrace hn gradX gradY M₁ rounds comm grads)
    (hstep : BatchDFORoundStep hn gradX gradY S M₁ M₂ c) :
    ∃ rounds' comm', rounds' ≤ rounds + 2 ∧
      DFOTrace hn gradX gradY M₂ rounds' comm' (grads + c) := by
  cases hstep with
  | clientToServer hcl =>
    exact ⟨rounds + 1, comm + S.card, by omega,
      localGradClosure_dfoTrace (DFOTrace.clientToServer S htr) hcl⟩
  | serverToClient hcl =>
    exact ⟨rounds + 1, comm + S.card, by omega,
      localGradClosure_dfoTrace (DFOTrace.serverToClient S htr) hcl⟩
  | bidirectional hcl₁ hcl₂ =>
    have hmid := localGradClosure_dfoTrace (DFOTrace.serverToClient S htr) hcl₁
    have hfin := localGradClosure_dfoTrace (DFOTrace.clientToServer S hmid) hcl₂
    refine ⟨rounds + 1 + 1, comm + S.card + S.card, le_rfl, ?_⟩
    rwa [← Nat.add_assoc]

private theorem batchDFOExecution_exists_dfoTrace {n d R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gradX gradY : Fin n → Vec d → Vec d → Vec d}
    (exec : BatchDFOExecution hn bs gradX gradY) (ω : BatchDFOOutcome hn bs) :
    ∃ rounds comm, rounds ≤ 2 * R ∧
      DFOTrace hn gradX gradY (exec.mem R le_rfl ω) rounds comm (exec.totalGrads ω) := by
  have hind : ∀ (r : ℕ) (hr : r ≤ R), ∃ rounds comm, rounds ≤ 2 * r ∧
      DFOTrace hn gradX gradY (exec.mem r hr ω) rounds comm
        (exec.initGrads ω + ∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ k.val < r),
          exec.roundGrads k ω) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨0, 0, by omega, ?_⟩
      simpa only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero, zero_add]
        using localGradClosure_dfoTrace (DFOTrace.init (n := n) (d := d) (hn := hn)
          (gradX := gradX) (gradY := gradY)) (exec.hinit ω)
    | succ r ih =>
      intro hr
      obtain ⟨rds, cm, hrds, htr⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨rds', cm', hrds', htr'⟩ := batchDFORoundStep_dfoTrace htr (exec.hstep ⟨r, hr⟩ ω)
      refine ⟨rds', cm', by omega, ?_⟩
      rw [filter_fin_lt_succ_rounds hr, Finset.sum_insert (by simp)]
      rw [show exec.initGrads ω + (exec.roundGrads ⟨r, hr⟩ ω +
            ∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ k.val < r), exec.roundGrads k ω) =
          (exec.initGrads ω +
            ∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ k.val < r), exec.roundGrads k ω) +
          exec.roundGrads ⟨r, hr⟩ ω by omega]
      exact htr'
  have hfilt : Finset.univ.filter (fun k : Fin R ↦ k.val < R) = Finset.univ :=
    Finset.filter_eq_self.mpr fun k _ ↦ k.isLt
  simpa only [BatchDFOExecution.totalGrads_def, hfilt] using hind R le_rfl

private theorem batchDFOExp_const_lt {n R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    {c : ℝ} {g : BatchDFOOutcome hn bs → ℝ} (hg : ∀ ω, c < g ω) :
    c < batchDFOExp hn bs g := by
  have hne : (Finset.univ : Finset (BatchDFOOutcome hn bs)).Nonempty := by
    refine ⟨fun r ↦ ?_, Finset.mem_univ _⟩
    have hcard : (batchSampleSpace hn (bs r)).Nonempty :=
      Finset.card_pos.mp (batchSampleSpace_card_pos hn)
    exact ⟨hcard.choose, hcard.choose_spec⟩
  have hprod_pos : 0 < ∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ) :=
    Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (batchSampleSpace_card_pos hn)
  have hsum : ∑ _ω : BatchDFOOutcome hn bs, c < ∑ ω : BatchDFOOutcome hn bs, g ω :=
    Finset.sum_lt_sum_of_nonempty hne fun ω _ ↦ hg ω
  rw [← batchDFOExp_const hn bs c, batchDFOExp_def, batchDFOExp_def]
  exact mul_lt_mul_of_pos_left hsum (inv_pos.mpr hprod_pos)

end BatchDFOBridge

/-! ### Part 1: Theorem 6 — Communication Rounds Lower Bound -/

section Theorem6Rounds

/-- Row-mask predicate for node `i` (`Even` on Group 1, `Odd` on Group 2, `False` elsewhere). -/
abbrev scscRoundsPred (n : ℕ) (i : Fin n) (k : ℕ) : Prop :=
  if 1 ≤ i.val ∧ i.val < 1 + n / 3 then Even k
  else if n / 3 + 1 ≤ i.val ∧ i.val < n / 3 + 1 + n / 3 then Odd k else False
/-- Matrix operator `2 c₀ P_i A` for node `i` in the Theorem 6 construction. -/
noncomputable def scscRoundsMat (n d : ℕ) (c₀ : ℝ) (i : Fin n) : Vec d →L[ℝ] Vec d :=
  (2 * c₀) • maskedUpperBidiag (scscRoundsPred n i) d
/-- Transpose matrix operator `2 c₀ Aᵀ P_i` for node `i` in the Theorem 6 construction. -/
noncomputable def scscRoundsMatT (n d : ℕ) (c₀ : ℝ) (i : Fin n) : Vec d →L[ℝ] Vec d :=
  (2 * c₀) • maskedLowerBidiag (scscRoundsPred n i) d
/-- Linear `e_0`-weight for node `i` in the Theorem 6 construction. -/
noncomputable def scscRoundsLin (n : ℕ) (b₀ : ℝ) (i : Fin n) : ℝ :=
  if 1 ≤ i.val ∧ i.val < 1 + n / 3 then ((n : ℝ) / ((n / 3 : ℕ) : ℝ)) * b₀ else 0
/-- Local SCSC objective for node `i` in the 3-group even/odd row-split instance for Theorem 6. -/
noncomputable def scscRoundsObj (n d : ℕ) (μ c₀ b₀ : ℝ) (i : Fin n) :
    SaddleSpace (Vec d) (Vec d) → ℝ :=
  quadBilinearObj (scscRoundsMat n d c₀ i) μ (scscRoundsLin n b₀ i)

private theorem scscRoundsMat_adj {n d : ℕ} (c₀ : ℝ) (i : Fin n) (x y : Vec d) :
    inner ℝ x (scscRoundsMat n d c₀ i y) = inner ℝ (scscRoundsMatT n d c₀ i x) y := by
  simp only [scscRoundsMat, scscRoundsMatT, smul_apply, inner_smul_right, inner_smul_left,
    conj_trivial]; rw [inner_maskedUpperBidiag]

/-- Exact average objective of `scscRoundsObj` with $c = \frac{2 \lfloor n/3 \rfloor}{n} c_0$. -/
theorem avgObjective_scscRoundsObj {n d : ℕ} (hn : 3 ≤ n) (μ c₀ b₀ : ℝ) :
    let c : ℝ := (2 * ((n / 3 : ℕ) : ℝ) / (n : ℝ)) * c₀
    avgObjective (scscRoundsObj n d μ c₀ b₀) = quadBilinearObj (c • upperBidiagCLM d) μ b₀ := by
  intro c; have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmR : (0 : ℝ) < (n / 3 : ℕ) := by exact_mod_cast (by omega : 0 < n / 3)
  have hcard : ∀ a, a + n / 3 ≤ n →
      (Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + n / 3)).card = n / 3 := by
    intro a ham
    refine (Finset.card_bij (fun (k : Fin (n / 3)) _ ↦ (⟨a + k.val, by omega⟩ : Fin n))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
      (fun i hi ↦ ⟨⟨i.val - a, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)).symm.trans (by simp)
  have hg1 := hcard 1 (by omega); have hg2 := hcard (n / 3 + 1) (by omega)
  have hcnt : ∀ k, (Finset.univ.filter (fun i : Fin n ↦ scscRoundsPred n i k)).card = n / 3 := by
    intro k; by_cases he : Even k
    · have ho := Nat.not_odd_iff_even.mpr he; convert hg1 using 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, scscRoundsPred]
      split_ifs <;> simp [*]
    · have ho := Nat.not_even_iff_odd.mp he; convert hg2 using 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, scscRoundsPred]
      split_ifs <;> simp [*] <;> omega
  have hsum_mat : ∀ y : Vec d, ∑ i : Fin n, scscRoundsMat n d c₀ i y =
      ((2 * ((n / 3 : ℕ) : ℝ)) * c₀) • upperBidiagCLM d y := fun y ↦
    WithLp.ofLp_injective 2 <| funext fun j ↦ by
      rw [show (∑ i : Fin n, scscRoundsMat n d c₀ i y).ofLp j =
        ∑ i : Fin n, (scscRoundsMat n d c₀ i y).ofLp j by simp]
      simp only [scscRoundsMat, smul_apply, PiLp.smul_apply, smul_eq_mul, maskedUpperBidiag_apply,
        coordMask_apply, upperBidiagCLM_apply, mul_ite, mul_zero, ← Finset.sum_filter,
        Finset.sum_const, hcnt, nsmul_eq_mul]; ring
  have hsum_lin : ∑ i : Fin n, scscRoundsLin n b₀ i = (n : ℝ) * b₀ := by
    unfold scscRoundsLin; rw [← Finset.sum_filter, Finset.sum_const, hg1, nsmul_eq_mul]
    field_simp [hmR.ne']
  funext z; rw [avgObjective_def, quadBilinearObj_def]
  simp only [scscRoundsObj, quadBilinearObj_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← inner_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum_mat, hsum_lin, smul_apply, inner_smul_right, c]; field_simp [hnR.ne']
/-- Smoothness, convex-concavity, SCSC, and $\delta$-second-order similarity of `scscRoundsObj`. -/
theorem scscRoundsObj_assumptions {n d : ℕ} (hn : 3 ≤ n) {μ δ L b₀ : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hL : 2 * μ ≤ L) :
    let c₀ := min (δ / 6) ((L - μ) / 4); let f := scscRoundsObj n d μ c₀ b₀
    (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
    (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
    IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
    IsSecondOrderSimilar f δ := by
  intro c₀ f; have hc₀_pos : 0 < c₀ := lt_min_iff.mpr ⟨by linarith, by linarith⟩
  have hc₀_δ : c₀ ≤ δ / 6 := min_le_left _ _; have hc₀_L : c₀ ≤ (L - μ) / 4 := min_le_right _ _
  have hnm : ∀ i y, ‖scscRoundsMat n d c₀ i y‖ ≤ (4 * c₀) * ‖y‖ := fun i y ↦ by
    rw [scscRoundsMat, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (norm_maskedUpperBidiag_le (p := scscRoundsPred n i) y)
      (by positivity : (0 : ℝ) ≤ 2 * c₀)]
  have hnmT : ∀ i x, ‖scscRoundsMatT n d c₀ i x‖ ≤ (4 * c₀) * ‖x‖ := fun i x ↦ by
    rw [scscRoundsMatT, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (norm_maskedLowerBidiag_le (p := scscRoundsPred n i) x)
      (by positivity : (0 : ℝ) ≤ 2 * c₀)]
  have havg := avgObjective_scscRoundsObj hn μ c₀ b₀ (d := d)
  set c : ℝ := (2 * ((n / 3 : ℕ) : ℝ) / (n : ℝ)) * c₀
  have hhes := fun i ↦
    quadBilinear_hessian (scscRoundsMat_adj c₀ i (d := d)) μ (scscRoundsLin n b₀ i)
  refine ⟨fun i ↦ isSmoothOp_quadBilinear (scscRoundsMat_adj c₀ i) hμ.le (C := 4 * c₀)
      (by positivity) (by linarith) (hnm i) (hnmT i),
    fun i ↦
      (isStronglyConvexConcave_quadBilinear (scscRoundsMat_adj c₀ i) μ _).isConvexConcave hμ.le,
    by rw [havg]; exact isStronglyConvexConcave_quadBilinear (inner_smul_upperBidiagCLM c) μ b₀,
    ⟨fun i ↦ (hhes i).1, fun i ↦ (hhes i).2.1, fun i z ↦ ?_⟩⟩
  change ‖hessianOp (scscRoundsObj n d μ c₀ b₀ i) z -
    hessianOp (avgObjective (scscRoundsObj n d μ c₀ b₀)) z‖ ≤ δ
  rw [scscRoundsObj, (hhes i).2.2, havg,
    (quadBilinear_hessian (inner_smul_upperBidiagCLM c) μ b₀).2.2]
  have hc_le : c ≤ (2 / 3 : ℝ) * c₀ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h3m : (3 * (n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 3
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ hnR (by norm_num)).mpr (by linarith)) hc₀_pos.le
  have hc_nn : 0 ≤ c := by positivity
  refine norm_quadBilinearGradMap_sub_le hδ.le (fun y ↦ ?_) (fun x ↦ ?_)
  · rw [sub_apply, smul_apply, upperBidiagCLM_apply]
    have ht := norm_sub_le (scscRoundsMat n d c₀ i y) (c • upperBidiagMul y)
    rw [norm_smul, Real.norm_of_nonneg hc_nn] at ht
    nlinarith [hnm i y, norm_upperBidiagMul_le y, norm_nonneg y]
  · rw [sub_apply, smul_apply, lowerBidiagCLM_apply]
    have ht := norm_sub_le (scscRoundsMatT n d c₀ i x) (c • lowerBidiagMul x)
    rw [norm_smul, Real.norm_of_nonneg hc_nn] at ht
    nlinarith [hnmT i x, norm_lowerBidiagMul_le x, norm_nonneg x]
/-- Alternating zero-chain invariant for `DFOTrace` on `scscRoundsObj`: after `rounds`
communication rounds, server `0` satisfies `M.memX 0 ≤ F_rounds` and `M.memY 0 ≤ F_{2 * rounds}`. -/
theorem scscRounds_trace_mem {n d : ℕ} (hn : 3 ≤ n) (μ c₀ b₀ : ℝ)
    {M : DFOMemory n d} {rounds comm grads : ℕ}
    (htr : DFOTrace (by omega : 0 < n)
      (fun i x y ↦ (gradient (scscRoundsObj n d μ c₀ b₀ i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (scscRoundsObj n d μ c₀ b₀ i) (mkZ x y)).snd) M rounds comm grads) :
    M.memX ⟨0, by omega⟩ ≤ zeroChainSubspace d rounds ∧
    M.memY ⟨0, by omega⟩ ≤ zeroChainSubspace d (2 * rounds) := by
  let act : ℕ → Fin n → Prop := fun r i ↦
    if Even r then 1 ≤ i.val ∧ i.val < 1 + n / 3 else n / 3 + 1 ≤ i.val ∧ i.val < n / 3 + 1 + n / 3
  let yLim : ℕ → ℕ := fun r ↦ if r = 0 then 0 else r + 1
  let Inv : ℕ → DFOMemory n d → Prop := fun r M' ↦ ∀ i : Fin n,
    (act r i → M'.memX i ≤ zeroChainSubspace d (r + 1) ∧ M'.memY i ≤ zeroChainSubspace d (r + 2)) ∧
    (¬ act r i → M'.memX i ≤ zeroChainSubspace d r ∧ M'.memY i ≤ zeroChainSubspace d (yLim r))
  have hpred_iff : ∀ k i, scscRoundsPred n i k ↔ act k i := fun k i ↦ by
    simp only [scscRoundsPred, act]; by_cases he : Even k
    · simp only [he, ↓reduceIte, Nat.not_odd_iff_even.mpr he]; split_ifs <;> simp_all
    · simp only [he, ↓reduceIte, Nat.not_even_iff_odd.mp he]; split_ifs <;> simp_all; omega
  have hact_succ : ∀ r i, act r i → ¬ act (r + 1) i := fun r i ha ↦ by
    simp only [act] at ha ⊢; by_cases hr : Even r
    · simp only [hr, ↓reduceIte, Nat.not_even_iff_odd.mpr hr.add_one] at ha ⊢; omega
    · simp only [hr, ↓reduceIte, (Nat.not_even_iff_odd.mp hr).add_one] at ha ⊢; omega
  have hall_of : ∀ {r M'}, Inv r M' → ∀ j,
      M'.memX j ≤ zeroChainSubspace d (r + 1) ∧ M'.memY j ≤ zeroChainSubspace d (r + 2) :=
    fun {r _} h j ↦ by
      by_cases ha : act r j
      · exact (h j).1 ha
      · exact ⟨le_trans ((h j).2 ha).1 (zeroChainSubspace_mono (by omega)),
          le_trans ((h j).2 ha).2 (zeroChainSubspace_mono (by dsimp [yLim]; split_ifs <;> omega))⟩
  have hlift : ∀ {r M'},
      (∀ j, M'.memX j ≤ zeroChainSubspace d (r + 1) ∧ M'.memY j ≤ zeroChainSubspace d (r + 2)) →
      Inv (r + 1) M' := fun h i ↦
    ⟨fun _ ↦ ⟨le_trans (h i).1 (zeroChainSubspace_mono (by omega)),
      le_trans (h i).2 (zeroChainSubspace_mono (by omega))⟩, fun _ ↦ by simpa [yLim] using h i⟩
  have hstep : ∀ {k : ℕ} {S₁ S₂ : Submodule ℝ (Vec d)} (i : Fin n) {x' y' : Vec d},
      ¬ act k i → S₁ ≤ zeroChainSubspace d k → S₂ ≤ zeroChainSubspace d (k + 1) →
      x' ∈ S₁ → y' ∈ S₂ →
      S₁ ⊔ Submodule.span ℝ {(gradient (scscRoundsObj n d μ c₀ b₀ i) (mkZ x' y')).fst} ≤
        zeroChainSubspace d k ∧
      S₂ ⊔ Submodule.span ℝ {(gradient (scscRoundsObj n d μ c₀ b₀ i) (mkZ x' y')).snd} ≤
        zeroChainSubspace d (k + 1) := by
    intro k S₁ S₂ i x' y' hna hX hY hx' hy'
    rw [scscRoundsObj, gradient_quadBilinear (scscRoundsMat_adj c₀ i)]
    simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd, add_zero, scscRoundsMat,
      scscRoundsMatT, smul_apply]
    exact ⟨sup_le hX (Submodule.span_le.mpr (singleton_subset_iff.mpr (inZeroChain_add
        (inZeroChain_smul _ (inZeroChain_maskedUpperBidiag_of_not ((hpred_iff k i).not.mpr hna)
          (hY hy')))
        (inZeroChain_smul μ (hX hx'))))),
      sup_le hY (Submodule.span_le.mpr (singleton_subset_iff.mpr (inZeroChain_add
        (inZeroChain_sub (inZeroChain_smul _ (inZeroChain_maskedLowerBidiag (hX hx')))
          (inZeroChain_smul μ (hY hy')))
        (inZeroChain_smul _ (inZeroChain_mono (by omega) (inZeroChain_one_stdBasis0 d))))))⟩
  have hinv : Inv rounds M := by
    induction htr with
    | init => intro _; exact ⟨fun _ ↦ ⟨bot_le, bot_le⟩, fun _ ↦ ⟨bot_le, bot_le⟩⟩
    | @clientToServer M r _ _ S _ ih =>
      have hall := hall_of ih; refine hlift fun j ↦ ?_
      simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]; split_ifs
      · exact ⟨sup_le (hall _).1 (Finset.sup_le fun k _ ↦ (hall k).1),
               sup_le (hall _).2 (Finset.sup_le fun k _ ↦ (hall k).2)⟩
      · exact hall j
    | @serverToClient M r _ _ S _ ih =>
      have hall := hall_of ih; refine hlift fun j ↦ ?_
      simp only [DFOMemory.commServerToClient_memX, DFOMemory.commServerToClient_memY]; split_ifs
      · exact ⟨sup_le (hall j).1 (hall _).1, sup_le (hall j).2 (hall _).2⟩
      · exact hall j
    | @localCall M r _ _ i x' y' hx hy _ ih =>
      intro j; by_cases hji : j = i
      · subst hji
        simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY, ↓reduceIte]
        refine ⟨fun ha ↦ hstep j (hact_succ r j ha) ((ih j).1 ha).1 ((ih j).1 ha).2 hx hy,
          fun hna ↦ ?_⟩
        obtain ⟨hX, hY⟩ := (ih j).2 hna
        by_cases hr0 : r = 0
        · subst hr0; dsimp [yLim] at hY ⊢
          have hx0 : x' = 0 := WithLp.ofLp_injective 2 <| funext fun k ↦ hX hx k (Nat.zero_le _)
          have hy0 : y' = 0 := WithLp.ofLp_injective 2 <| funext fun k ↦ hY hy k (Nat.zero_le _)
          have hl0 : scscRoundsLin n b₀ j = 0 := by
            simp [scscRoundsLin, show ¬ (1 ≤ j.val ∧ j.val < 1 + n / 3) by simpa [act] using hna]
          subst hx0; subst hy0; rw [scscRoundsObj, gradient_quadBilinear (scscRoundsMat_adj c₀ j)]
          simp [quadBilinearGradMap_apply, hl0, hX, hY]
        · simp only [yLim, hr0, ↓reduceIte] at hY ⊢; exact hstep j hna hX hY hx hy
      · simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY, hji, ↓reduceIte]
        exact ih j
  have h0 := (hinv ⟨0, by omega⟩).2 (by simp only [act]; split_ifs <;> omega)
  exact ⟨h0.1, le_trans h0.2 (zeroChainSubspace_mono (by dsimp [yLim]; split_ifs <;> omega))⟩
/-- **Theorem 6**: For $\mu, \delta, L > 0$ with $L \ge 2\mu$,
$\delta \le L$, $n \ge 3$, and $0 < \varepsilon < 1/8$, there exist $d \ge 1$, $L$-smooth
convex-concave $f_1, \dots, f_n$ with $\delta$-second-order similarity whose average $f$ is
$\mu$-SCSC with nonzero saddle point $z^*$, such that any DFO trace achieving
$\|(\hat{x}, \hat{y}) - z^*\|^2 \le \varepsilon$ needs $\ge \frac{\delta}{80\mu}
\log\bigl(\frac{1}{8\varepsilon}\bigr)$ communication rounds. -/
theorem thm_lowerboundKscsc {n : ℕ} (hn : 3 ≤ n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hL : 2 * μ ≤ L) (hδL : δ ≤ L)
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ (d : ℕ) (_ : 0 < d) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (zStar : SaddleSpace (Vec d) (Vec d)),
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
      IsSecondOrderSimilar f δ ∧ canonicalSaddleOp (avgObjective f) zStar = 0 ∧ zStar ≠ 0 ∧
      ∀ {M : DFOMemory n d} {rounds comm grads : ℕ}
        (_htr : DFOTrace (by omega : 0 < n)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) M rounds comm grads)
        {xHat yHat : Vec d} (_hx : xHat ∈ M.memX ⟨0, by omega⟩) (_hy : yHat ∈ M.memY ⟨0, by omega⟩),
        ‖mkZ xHat yHat - zStar‖ ^ 2 ≤ ε →
        (δ / (80 * μ)) * Real.log (1 / (8 * ε)) ≤ (rounds : ℝ) := by
  set c₀ := min (δ / 6) ((L - μ) / 4); set c : ℝ := (2 * ((n / 3 : ℕ) : ℝ) / (n : ℝ)) * c₀
  have hc_ge : δ / 20 ≤ c := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hle : (n : ℝ) ≤ 5 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 5 * (n / 3) by omega)
    have h2m : (2 / 5 : ℝ) ≤ 2 * ((n / 3 : ℕ) : ℝ) / (n : ℝ) :=
      (div_le_div_iff₀ (by norm_num) hnR).mpr (by linarith)
    calc δ / 20 = (2 / 5 : ℝ) * (δ / 8) := by ring
      _ ≤ _ := mul_le_mul h2m (le_min_iff.mpr ⟨by linarith, by linarith⟩)
          (by positivity) (by positivity)
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_ge
  set α : ℝ := μ ^ 2 / c ^ 2; have hα_pos : 0 < α := by positivity
  obtain ⟨L₀, hL₀, hqL⟩ := exists_tridiag_L0 hα_pos (by norm_num : (0 : ℝ) < 1 / 2)
  set T : ℝ := Real.log (1 / (8 * ε)) / (2 * Real.sqrt α)
  set M₀ : ℕ := Nat.ceil T; set d : ℕ := M₀ + 2 * L₀; have hd : 0 < d := by omega
  obtain ⟨b₀, _, hy_unit⟩ := exists_unit_tridiag_b0 hd hc_pos hμ
  set f := scscRoundsObj n d μ c₀ b₀
  set zStar := mkZ (tridiagSaddleX d c μ b₀) (tridiagSaddleY d α (μ * b₀ / c ^ 2))
  obtain ⟨hsm, hcc, hsc, hss⟩ := scscRoundsObj_assumptions hn hμ hδ hL (d := d) (b₀ := b₀)
  refine ⟨d, hd, f, zStar, hsm, hcc, hsc, hss,
    (avgObjective_scscRoundsObj hn μ c₀ b₀).symm ▸ canonicalSaddleOp_tridiag_zero hd hc_pos hμ,
    mkZ_ne_zero_of_norm_snd_eq_one hy_unit, ?_⟩
  intro M rounds comm grads htr xHat yHat _hx hy herr
  have hT_le : T ≤ ((2 * rounds : ℕ) : ℝ) := by
    by_cases hM : 2 * rounds ≤ M₀
    · exact (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * Real.sqrt α)).mpr
        (tridiag_zeroChain_rate_ge hα_pos hL₀ (by omega : 2 * rounds + 2 * L₀ ≤ d)
          hqL (two_log_inv_tridiagDecayRate_le_two_sqrt hα_pos) hy_unit
          ((scscRounds_trace_mem hn μ c₀ b₀ htr).2 hy) herr)
    · exact le_trans (Nat.le_ceil T) (by exact_mod_cast (show M₀ ≤ 2 * rounds by omega))
  have h1 : (δ / (40 * μ)) * Real.log (1 / (8 * ε)) ≤ T := by
    have hsqrt : Real.sqrt α = μ / c := by
      simp only [α, ← div_pow, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ μ / c)]
    simp only [T, hsqrt]
    rw [show Real.log (1 / (8 * ε)) / (2 * (μ / c)) = (c / (2 * μ)) * Real.log (1 / (8 * ε)) by
      field_simp [hμ.ne', hc_pos.ne']]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))
      (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith)))
  push_cast at hT_le
  linarith [show (δ / (80 * μ)) * Real.log (1 / (8 * ε)) =
    ((δ / (40 * μ)) * Real.log (1 / (8 * ε))) / 2 by ring]

/-- **Theorem 6 (`\label{thm:lowerboundKscsc}`, Randomized Batch-DFO Version)**: For
$\mu, \delta, L > 0$ with $L \ge 2\mu$, $\delta \le L$, $n \ge 3$, and $0 < \varepsilon < 1/8$,
there exist $d \ge 1$, $L$-smooth convex-concave $f_1, \dots, f_n$ with $\delta$-second-order
similarity whose average $f$ is $\mu$-SCSC with nonzero saddle point $z^*$, such that any
randomized batch DFO execution or coupled trace achieving $\mathbb{E}[\|z - z^*\|^2] \le
\varepsilon$ needs $\ge \frac{\delta}{160\mu} \log\bigl(\frac{1}{8\varepsilon}\bigr)$ rounds
(or $\ge \frac{\delta}{80\mu} \log\bigl(\frac{1}{8\varepsilon}\bigr)$ for `BatchDFOTrace`). -/
theorem thm_lowerboundKscsc_batch {n : ℕ} (hn : 3 ≤ n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hL : 2 * μ ≤ L) (hδL : δ ≤ L)
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ (d : ℕ) (_ : 0 < d) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (zStar : SaddleSpace (Vec d) (Vec d)),
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
      IsSecondOrderSimilar f δ ∧ canonicalSaddleOp (avgObjective f) zStar = 0 ∧ zStar ≠ 0 ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        (exec : BatchDFOExecution (by omega : 0 < n) bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
        (out : BatchDFOOutcome (by omega : 0 < n) bs → SaddleSpace (Vec d) (Vec d)),
        (∀ ω, (out ω).fst ∈ (exec.mem R le_rfl ω).memX ⟨0, by omega⟩) →
        (∀ ω, (out ω).snd ∈ (exec.mem R le_rfl ω).memY ⟨0, by omega⟩) →
        batchDFOExp (by omega : 0 < n) bs (fun ω ↦ ‖out ω - zStar‖ ^ 2) ≤ ε →
        (δ / (160 * μ)) * Real.log (1 / (8 * ε)) ≤ (R : ℝ)) ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        {M : BatchDFOOutcome (by omega : 0 < n) bs → DFOMemory n d}
        {comm grads : BatchDFOOutcome (by omega : 0 < n) bs → ℕ}
        (_htr : ∀ ω, BatchDFOTrace (by omega : 0 < n) bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω (M ω) R le_rfl (comm ω) (grads ω))
        {xHat yHat : BatchDFOOutcome (by omega : 0 < n) bs → Vec d}
        (_hx : ∀ ω, xHat ω ∈ (M ω).memX ⟨0, by omega⟩)
        (_hy : ∀ ω, yHat ω ∈ (M ω).memY ⟨0, by omega⟩),
        batchDFOExp (by omega : 0 < n) bs
          (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) ≤ ε →
        (δ / (80 * μ)) * Real.log (1 / (8 * ε)) ≤ (R : ℝ)) := by
  obtain ⟨d, hd, f, zStar, hsm, hcc, hsc, hss, hstat, hne, hdet⟩ :=
    thm_lowerboundKscsc hn hμ hδ hL hδL hε0 hε8
  refine ⟨d, hd, f, zStar, hsm, hcc, hsc, hss, hstat, hne, ?_, ?_⟩
  · intro R bs exec out hx hy herr
    by_contra hlt; push Not at hlt
    have hpt : ∀ ω, ε < ‖out ω - zStar‖ ^ 2 := fun ω ↦ by
      by_contra hle; push Not at hle
      obtain ⟨rounds, comm, hrounds, htr⟩ := batchDFOExecution_exists_dfoTrace exec ω
      have hbd := hdet htr (hx ω) (hy ω) (by simpa only [mkZ_eta] using hle)
      have hroundsR : (rounds : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hrounds
      have heq : (δ / (160 * μ)) * Real.log (1 / (8 * ε)) =
          ((δ / (80 * μ)) * Real.log (1 / (8 * ε))) / 2 := by ring
      linarith
    have hexp_lt := batchDFOExp_const_lt (by omega : 0 < n) bs hpt
    linarith
  · intro R bs M comm grads htr xHat yHat hx hy herr
    by_contra hlt; push Not at hlt
    have hpt : ∀ ω, ε < ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2 := fun ω ↦ by
      by_contra hle; push Not at hle
      have hbd := hdet (htr ω).toDFOTrace (hx ω) (hy ω) hle
      linarith
    have hexp_lt := batchDFOExp_const_lt (by omega : 0 < n) bs hpt
    linarith

end Theorem6Rounds

/-! ### Part 2: Lemma — Local Gradient Calls Lower Bound -/

section LemmaG2Grad

/-- Identical-node SCSC quadratic objective for Appendix F.2 (`\label{eq123-badf}`, repaired with
upper-bidiagonal `A` and exact $L$-smooth scaling $c = (L - \mu) / 2$). -/
noncomputable def scscGradObj (n d : ℕ) (μ L b₀ : ℝ) (_i : Fin n) :
    SaddleSpace (Vec d) (Vec d) → ℝ :=
  quadBilinearObj (((L - μ) / 2) • upperBidiagCLM d) μ b₀
theorem scscGradObj_def (n d : ℕ) (μ L b₀ : ℝ) (i : Fin n) :
    scscGradObj n d μ L b₀ i = quadBilinearObj (((L - μ) / 2) • upperBidiagCLM d) μ b₀ := rfl
/-- Exact average objective of `scscGradObj`. -/
theorem avgObjective_scscGradObj {n d : ℕ} (hn : 0 < n) (μ L b₀ : ℝ) :
    avgObjective (scscGradObj n d μ L b₀) =
      quadBilinearObj (((L - μ) / 2) • upperBidiagCLM d) μ b₀ := by
  funext z; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [avgObjective_def]; simp only [scscGradObj_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hnR.ne']
/-- Smoothness, convex-concavity, SCSC, and $\delta$-similarity of `scscGradObj`. -/
theorem scscGradObj_assumptions {n d : ℕ} (hn : 0 < n) {μ δ L b₀ : ℝ}
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hL : 2 * μ ≤ L) :
    let f := scscGradObj n d μ L b₀
    (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
    (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
    IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
    IsSecondOrderSimilar f δ := by
  intro f; set c : ℝ := (L - μ) / 2; have hc_nn : 0 ≤ c := by simp only [c]; linarith
  have hadj := inner_smul_upperBidiagCLM (d := d) c
  have havg := avgObjective_scscGradObj hn μ L b₀ (d := d)
  have hhes := quadBilinear_hessian hadj μ b₀
  refine ⟨fun _ ↦ isSmoothOp_quadBilinear hadj hμ.le (C := 2 * c) (by positivity)
      (by simp only [c]; linarith)
      (fun y ↦ by rw [smul_apply, upperBidiagCLM_apply, norm_smul, Real.norm_of_nonneg hc_nn]
                  linarith [mul_le_mul_of_nonneg_left (norm_upperBidiagMul_le y) hc_nn])
      (fun x ↦ by rw [smul_apply, lowerBidiagCLM_apply, norm_smul, Real.norm_of_nonneg hc_nn]
                  linarith [mul_le_mul_of_nonneg_left (norm_lowerBidiagMul_le x) hc_nn]),
    fun _ ↦ (isStronglyConvexConcave_quadBilinear hadj μ b₀).isConvexConcave hμ.le,
    by rw [havg]; exact isStronglyConvexConcave_quadBilinear hadj μ b₀,
    ⟨fun _ ↦ hhes.1, fun _ ↦ hhes.2.1, fun _ _ ↦ by
      rw [show f _ = quadBilinearObj (c • upperBidiagCLM d) μ b₀ from rfl, havg, sub_self,
        norm_zero]; exact hδ⟩⟩
/-- **Lemma**: $(x, y) \in \mathcal{F}_k^2 \implies
\nabla f_i(x, y) \in \mathcal{F}_{k+1}^2$ for `scscGradObj`. -/
theorem lem_zero_chain3 {n d k : ℕ} (μ L b₀ : ℝ) (i : Fin n) {x y : Vec d}
    (hx : inZeroChain k x) (hy : inZeroChain k y) :
    inZeroChain (k + 1) (gradient (scscGradObj n d μ L b₀ i) (mkZ x y)).fst ∧
    inZeroChain (k + 1) (gradient (scscGradObj n d μ L b₀ i) (mkZ x y)).snd := by
  rw [scscGradObj_def, gradient_quadBilinear (inner_smul_upperBidiagCLM ((L - μ) / 2))]
  simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd, add_zero]
  simp only [smul_apply, upperBidiagCLM_apply, lowerBidiagCLM_apply]
  exact ⟨inZeroChain_add
      (inZeroChain_smul _ (inZeroChain_mono (by omega) (inZeroChain_upperBidiagMul hy)))
      (inZeroChain_smul μ (inZeroChain_mono (by omega) hx)),
    inZeroChain_add (inZeroChain_sub (inZeroChain_smul _ (inZeroChain_lowerBidiagMul hx))
        (inZeroChain_smul μ (inZeroChain_mono (by omega) hy)))
      (inZeroChain_smul b₀ (inZeroChain_mono (by omega) (inZeroChain_one_stdBasis0 d)))⟩
/-- After `grads` local calls on `scscGradObj`, `M.memX i, M.memY i ≤ F_grads`. -/
theorem scscGradObj_trace_mem {n d : ℕ} (hn : 0 < n) (μ L b₀ : ℝ)
    {M : DFOMemory n d} {rounds comm grads : ℕ}
    (htr : DFOTrace hn
      (fun i x y ↦ (gradient (scscGradObj n d μ L b₀ i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (scscGradObj n d μ L b₀ i) (mkZ x y)).snd) M rounds comm grads) :
    ∀ i : Fin n, M.memX i ≤ zeroChainSubspace d grads ∧ M.memY i ≤ zeroChainSubspace d grads := by
  induction htr with
  | init => intro _; exact ⟨bot_le, bot_le⟩
  | clientToServer S _ ih =>
    intro j; simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]
    split_ifs
    · exact ⟨sup_le (ih _).1 (Finset.sup_le fun k _ ↦ (ih k).1),
             sup_le (ih _).2 (Finset.sup_le fun k _ ↦ (ih k).2)⟩
    · exact ih j
  | serverToClient S _ ih =>
    intro j; simp only [DFOMemory.commServerToClient_memX, DFOMemory.commServerToClient_memY]
    split_ifs
    · exact ⟨sup_le (ih j).1 (ih _).1, sup_le (ih j).2 (ih _).2⟩
    · exact ih j
  | @localCall _ _ _ g i x' y' hx hy _ ih =>
    intro j; have hs := lem_zero_chain3 (n := n) μ L b₀ i ((ih i).1 hx) ((ih i).2 hy)
    have hX := le_trans (ih j).1 (zeroChainSubspace_mono (Nat.le_succ g))
    have hY := le_trans (ih j).2 (zeroChainSubspace_mono (Nat.le_succ g))
    simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]; split_ifs with hji
    · subst hji; exact ⟨sup_le hX (Submodule.span_le.mpr (singleton_subset_iff.mpr hs.1)),
                        sup_le hY (Submodule.span_le.mpr (singleton_subset_iff.mpr hs.2))⟩
    · exact ⟨hX, hY⟩
private theorem scscGradObj_rate_le {μ L : ℝ} (hμ : 0 < μ) (hL : 2 * μ ≤ L) :
    2 * Real.log (tridiagDecayRate (μ ^ 2 / ((L - μ) / 2) ^ 2))⁻¹ ≤ 8 * μ / L := by
  set c : ℝ := (L - μ) / 2; have hc : 0 < c := by simp only [c]; linarith
  refine le_trans (two_log_inv_tridiagDecayRate_le_two_sqrt (by positivity)) ?_
  rw [show Real.sqrt (μ ^ 2 / c ^ 2) = μ / c by
    rw [← div_pow, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ μ / c)]]
  calc 2 * (μ / c) = 2 * μ / c := by ring
    _ ≤ 2 * μ / (L / 4) := div_le_div_of_nonneg_left (by positivity) (by linarith)
        (by simp only [c]; linarith)
    _ = 8 * μ / L := by ring
/-- **Lemma**: for `scscGradObj` ($L \ge 2\mu$,
$c = (L - \mu)/2$, $d \ge C + 2 L_0$, $q^{2 L_0} \le 1/2$), any output after `grads ≤ C` calls
satisfies $\|\hat{y} - y^*\|^2 \ge \frac{1}{8} q^{2 C} \|y^*\|^2 \ge \frac{1}{8}
\exp(-\frac{8\mu}{L} C) \|y^*\|^2$. -/
theorem lem_lowerboundG2modified {n d C L₀ : ℕ} (hn : 0 < n) {μ L b₀ : ℝ}
    (hμ : 0 < μ) (hL : 2 * μ ≤ L) (hL₀ : 0 < L₀) (hd : C + 2 * L₀ ≤ d)
    (hqL : tridiagDecayRate (μ ^ 2 / ((L - μ) / 2) ^ 2) ^ (2 * L₀) ≤ 1 / 2)
    {M : DFOMemory n d} {rounds comm grads : ℕ} (hgrads : grads ≤ C)
    (htr : DFOTrace hn
      (fun i x y ↦ (gradient (scscGradObj n d μ L b₀ i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (scscGradObj n d μ L b₀ i) (mkZ x y)).snd) M rounds comm grads)
    {yHat : Vec d} (hy : yHat ∈ M.memY ⟨0, hn⟩) :
    let c := (L - μ) / 2; let α := μ ^ 2 / c ^ 2; let yStar := tridiagSaddleY d α (μ * b₀ / c ^ 2)
    (1 / 8 : ℝ) * Real.exp (-(8 * μ / L) * (C : ℝ)) * ‖yStar‖ ^ 2 ≤
      (1 / 8 : ℝ) * tridiagDecayRate α ^ (2 * C) * ‖yStar‖ ^ 2 ∧
    (1 / 8 : ℝ) * tridiagDecayRate α ^ (2 * C) * ‖yStar‖ ^ 2 ≤ ‖yHat - yStar‖ ^ 2 := by
  intro c α yStar
  have hc : 0 < c := by simp only [c]; linarith
  have hα : 0 < α := by positivity
  refine ⟨?_, tridiagSaddleY_zeroChain_dist_sq_ge hα hL₀ hd hqL
    (inZeroChain_mono hgrads ((scscGradObj_trace_mem hn μ L b₀ htr ⟨0, hn⟩).2 hy))⟩
  have hexp := exp_neg_mul_le_tridiagDecayRate_pow hα C (scscGradObj_rate_le hμ hL)
  rw [show -(8 * μ / L) * (C : ℝ) = -(8 * μ / L * (C : ℝ)) by ring]; gcongr
/-- **Lemma**: For $\mu, L > 0$ with $L \ge 2\mu$, $\delta \ge 0$,
$n \ge 1$, and $0 < \varepsilon < 1/8$, there exist $d \ge 1$, $L$-smooth convex-concave
$f_1, \dots, f_n$ with $\delta$-second-order similarity whose average $f$ is $\mu$-SCSC with
nonzero saddle point $z^*$, such that any DFO trace achieving $\|(\hat{x}, \hat{y}) - z^*\|^2 \le
\varepsilon$ needs $\ge \frac{L}{8\mu}\log\bigl(\frac{1}{8\varepsilon}\bigr) > 0$ local calls. -/
theorem lem_lowerboundG2scsc {n : ℕ} (hn : 0 < n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hL : 2 * μ ≤ L) (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ (d : ℕ) (_ : 0 < d) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (zStar : SaddleSpace (Vec d) (Vec d)),
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
      IsSecondOrderSimilar f δ ∧ canonicalSaddleOp (avgObjective f) zStar = 0 ∧ zStar ≠ 0 ∧
      0 < (L / (8 * μ)) * Real.log (1 / (8 * ε)) ∧
      ∀ {M : DFOMemory n d} {rounds comm grads : ℕ}
        (_htr : DFOTrace hn
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) M rounds comm grads)
        {xHat yHat : Vec d} (_hx : xHat ∈ M.memX ⟨0, hn⟩) (_hy : yHat ∈ M.memY ⟨0, hn⟩),
        ‖mkZ xHat yHat - zStar‖ ^ 2 ≤ ε →
        (L / (8 * μ)) * Real.log (1 / (8 * ε)) ≤ (grads : ℝ) := by
  have hL_pos : 0 < L := by linarith
  set c : ℝ := (L - μ) / 2; have hc_pos : 0 < c := by simp only [c]; linarith
  set α : ℝ := μ ^ 2 / c ^ 2; have hα_pos : 0 < α := by positivity
  obtain ⟨L₀, hL₀, hqL⟩ := exists_tridiag_L0 hα_pos (by norm_num : (0 : ℝ) < 1 / 2)
  set T : ℝ := (L / (8 * μ)) * Real.log (1 / (8 * ε))
  set M₀ : ℕ := Nat.ceil T; set d : ℕ := M₀ + 2 * L₀; have hd : 0 < d := by omega
  obtain ⟨b₀, _, hy_unit⟩ := exists_unit_tridiag_b0 hd hc_pos hμ
  set f := scscGradObj n d μ L b₀
  set zStar := mkZ (tridiagSaddleX d c μ b₀) (tridiagSaddleY d α (μ * b₀ / c ^ 2))
  obtain ⟨hsm, hcc, hsc, hss⟩ := scscGradObj_assumptions hn hμ hδ hL (d := d) (b₀ := b₀)
  refine ⟨d, hd, f, zStar, hsm, hcc, hsc, hss,
    by rw [avgObjective_scscGradObj hn μ L b₀]; exact canonicalSaddleOp_tridiag_zero hd hc_pos hμ,
    mkZ_ne_zero_of_norm_snd_eq_one hy_unit,
    mul_pos (by positivity) (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))), ?_⟩
  intro M rounds comm grads htr xHat yHat _hx hy herr
  by_cases hM : grads ≤ M₀
  · have hdiv := (div_le_iff₀' (by positivity : (0 : ℝ) < 8 * μ / L)).mpr
      (tridiag_zeroChain_rate_ge hα_pos hL₀ (by omega : grads + 2 * L₀ ≤ d) hqL
        (scscGradObj_rate_le hμ hL) hy_unit ((scscGradObj_trace_mem hn μ L b₀ htr ⟨0, hn⟩).2 hy)
        herr)
    rwa [show Real.log (1 / (8 * ε)) / (8 * μ / L) =
      (L / (8 * μ)) * Real.log (1 / (8 * ε)) by field_simp [hμ.ne', hL_pos.ne']] at hdiv
  · exact le_trans (Nat.le_ceil T) (by exact_mod_cast (show M₀ ≤ grads by omega))

/-- **Lemma (`\label{lem:lowerboundG2scsc}`, Randomized Batch-DFO Version)**: For $\mu, L > 0$
with $L \ge 2\mu$, $\delta \ge 0$, $n \ge 1$, and $0 < \varepsilon < 1/8$, there exist $d \ge 1$,
$L$-smooth convex-concave $f_1, \dots, f_n$ with $\delta$-second-order similarity whose average $f$
is $\mu$-SCSC with nonzero saddle point $z^*$, such that
$0 < \frac{L}{32\mu}\log\bigl(\frac{1}{8\varepsilon}\bigr)$ and any randomized batch DFO
execution or coupled trace achieving $\mathbb{E}[\|z - z^*\|^2] \le \varepsilon$ needs expected
local gradient calls at least $\frac{L}{32\mu}\log\bigl(\frac{1}{8\varepsilon}\bigr)$. -/
theorem lem_lowerboundG2scsc_batch {n : ℕ} (hn : 0 < n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hL : 2 * μ ≤ L) (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ (d : ℕ) (_ : 0 < d) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (zStar : SaddleSpace (Vec d) (Vec d)),
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
      IsSecondOrderSimilar f δ ∧ canonicalSaddleOp (avgObjective f) zStar = 0 ∧ zStar ≠ 0 ∧
      0 < (L / (32 * μ)) * Real.log (1 / (8 * ε)) ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        (exec : BatchDFOExecution hn bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
        (out : BatchDFOOutcome hn bs → SaddleSpace (Vec d) (Vec d)),
        (∀ ω, (out ω).fst ∈ (exec.mem R le_rfl ω).memX ⟨0, hn⟩) →
        (∀ ω, (out ω).snd ∈ (exec.mem R le_rfl ω).memY ⟨0, hn⟩) →
        batchDFOExp hn bs (fun ω ↦ ‖out ω - zStar‖ ^ 2) ≤ ε →
        (L / (32 * μ)) * Real.log (1 / (8 * ε)) ≤
          batchDFOExp hn bs (fun ω ↦ (exec.totalGrads ω : ℝ))) ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        {M : BatchDFOOutcome hn bs → DFOMemory n d}
        {comm grads : BatchDFOOutcome hn bs → ℕ}
        (_htr : ∀ ω, BatchDFOTrace hn bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω (M ω) R le_rfl (comm ω) (grads ω))
        {xHat yHat : BatchDFOOutcome hn bs → Vec d}
        (_hx : ∀ ω, xHat ω ∈ (M ω).memX ⟨0, hn⟩)
        (_hy : ∀ ω, yHat ω ∈ (M ω).memY ⟨0, hn⟩),
        batchDFOExp hn bs (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) ≤ ε →
        (L / (32 * μ)) * Real.log (1 / (8 * ε)) ≤
          batchDFOExp hn bs (fun ω ↦ (grads ω : ℝ))) := by
  have hL_pos : 0 < L := by linarith
  set c : ℝ := (L - μ) / 2; have hc_pos : 0 < c := by simp only [c]; linarith
  set α : ℝ := μ ^ 2 / c ^ 2; have hα_pos : 0 < α := by positivity
  set T : ℝ := (L / (8 * μ)) * (8 + Real.log (1 / ε))
  have hlog_eps : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have hT_gt2 : 2 < T := by
    have hmul : 2 * (8 * μ) < L * (8 + Real.log (1 / ε)) := by nlinarith
    have heq : T = L * (8 + Real.log (1 / ε)) / (8 * μ) := by simp only [T]; ring
    rw [heq, lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * μ)]; exact hmul
  set M₀ : ℕ := Nat.ceil T - 1
  have hceil3 : 3 ≤ Nat.ceil T := by
    by_contra hlt; push Not at hlt
    have : (Nat.ceil T : ℝ) ≤ 2 := by exact_mod_cast (show Nat.ceil T ≤ 2 by omega)
    linarith [Nat.le_ceil T]
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; omega
  have hM₀_lt : (M₀ : ℝ) < T := Nat.lt_ceil.mp (by dsimp only [M₀]; omega)
  have hM₀_half : T / 2 ≤ (M₀ : ℝ) := by
    have h2 : (Nat.ceil T : ℝ) ≤ 2 * (M₀ : ℝ) := by
      exact_mod_cast (show Nat.ceil T ≤ 2 * M₀ by dsimp only [M₀]; omega)
    linarith [Nat.le_ceil T]
  obtain ⟨L₀, hL₀, hqL⟩ := exists_tridiag_L0 hα_pos (by norm_num : (0 : ℝ) < 1 / 2)
  set d : ℕ := M₀ + 2 * L₀; have hd : 0 < d := by omega
  obtain ⟨b₀, _, hy_unit⟩ := exists_unit_tridiag_b0 hd hc_pos hμ
  set s : ℝ := 4 * Real.exp 4; have hs_pos : 0 < s := by positivity
  set b₁ : ℝ := s * b₀
  set f := scscGradObj n d μ L b₁
  set xStar := tridiagSaddleX d c μ b₁
  set yStar := tridiagSaddleY d α (μ * b₁ / c ^ 2)
  set zStar := mkZ xStar yStar
  have hyStar_smul : yStar = s • tridiagSaddleY d α (μ * b₀ / c ^ 2) :=
    WithLp.ofLp_injective 2 <| funext fun j ↦ by
      simp only [yStar, b₁, tridiagSaddleY_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hyStar_norm_sq : ‖yStar‖ ^ 2 = 16 * Real.exp 8 := by
    rw [hyStar_smul, norm_smul, Real.norm_of_nonneg hs_pos.le, hy_unit, mul_one]
    calc s ^ 2 = 16 * (Real.exp 4 * Real.exp 4) := by simp only [s]; ring
      _ = 16 * Real.exp (4 + 4) := by rw [← Real.exp_add]
      _ = 16 * Real.exp 8 := by norm_num
  have hzStar_ne : zStar ≠ 0 := fun h0 ↦ by
    have hy0 : yStar = 0 := congrArg (fun z : SaddleSpace (Vec d) (Vec d) ↦ z.snd) h0
    rw [hy0, norm_zero, zero_pow two_ne_zero] at hyStar_norm_sq
    linarith [Real.exp_pos (8 : ℝ)]
  obtain ⟨hsm, hcc, hsc, hss⟩ := scscGradObj_assumptions hn hμ hδ hL (d := d) (b₀ := b₁)
  have hlog8_le : Real.log (1 / (8 * ε)) ≤ 8 + Real.log (1 / ε) := by
    have hdiv_le : 1 / (8 * ε) ≤ 1 / ε :=
      div_le_div_of_nonneg_left zero_le_one hε0 (by linarith)
    linarith [Real.log_le_log (by positivity : (0 : ℝ) < 1 / (8 * ε)) hdiv_le]
  have hlower_le_M : (L / (32 * μ)) * Real.log (1 / (8 * ε)) ≤ (M₀ : ℝ) / 2 := by
    have h1 : (L / (32 * μ)) * Real.log (1 / (8 * ε)) ≤ (L / (32 * μ)) * (8 + Real.log (1 / ε)) :=
      mul_le_mul_of_nonneg_left hlog8_le (by positivity)
    have h2 : (L / (32 * μ)) * (8 + Real.log (1 / ε)) = T / 4 := by simp only [T]; ring
    linarith
  have hcore : ∀ {R : ℕ} (bs : Fin R → ℕ)
      {M : BatchDFOOutcome hn bs → DFOMemory n d}
      {rounds comm grads : BatchDFOOutcome hn bs → ℕ}
      (_htr : ∀ ω, DFOTrace hn
        (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) (M ω) (rounds ω) (comm ω) (grads ω))
      {xHat yHat : BatchDFOOutcome hn bs → Vec d}
      (_hy : ∀ ω, yHat ω ∈ (M ω).memY ⟨0, hn⟩),
      batchDFOExp hn bs (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) ≤ ε →
      (L / (32 * μ)) * Real.log (1 / (8 * ε)) ≤ batchDFOExp hn bs (fun ω ↦ (grads ω : ℝ)) := by
    intro R bs M rounds comm grads htr xHat yHat hy herr
    set ε₀ : ℝ := (1 / 8 : ℝ) * Real.exp (-(8 * μ / L) * (M₀ : ℝ)) * ‖yStar‖ ^ 2
    have hε₀_gt : 2 * ε < ε₀ := by
      have hEM : (8 * μ / L) * (M₀ : ℝ) < 8 + Real.log (1 / ε) := by
        have hmul := mul_lt_mul_of_pos_left hM₀_lt (by positivity : (0 : ℝ) < 8 * μ / L)
        have heq : (8 * μ / L) * T = 8 + Real.log (1 / ε) := by
          simp only [T]; field_simp [hμ.ne', hL_pos.ne']
        linarith
      have hlog_lt : Real.log ε < 8 - (8 * μ / L) * (M₀ : ℝ) := by
        rw [one_div, Real.log_inv] at hEM; linarith
      have hexp_lt : ε < Real.exp (8 - (8 * μ / L) * (M₀ : ℝ)) := by
        simpa only [Real.exp_log hε0] using Real.exp_lt_exp.mpr hlog_lt
      have hε₀_eq : ε₀ = 2 * Real.exp (8 - (8 * μ / L) * (M₀ : ℝ)) := by
        simp only [ε₀, hyStar_norm_sq]
        calc (1 / 8 : ℝ) * Real.exp (-(8 * μ / L) * (M₀ : ℝ)) * (16 * Real.exp 8)
            = 2 * (Real.exp 8 * Real.exp (-(8 * μ / L) * (M₀ : ℝ))) := by ring
          _ = 2 * Real.exp (8 - (8 * μ / L) * (M₀ : ℝ)) := by rw [← Real.exp_add]; ring_nf
      linarith
    have hM_lt : (M₀ : ℝ) / 2 < batchDFOExp hn bs (fun ω ↦ (grads ω : ℝ)) := by
      by_contra hle; push Not at hle
      have hmarkov := batchDFOExp_markov_lower hn bs hM₀_pos (by positivity : 0 ≤ ε₀)
        grads (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) (fun _ ↦ sq_nonneg _)
        (fun ω hω ↦ by
          obtain ⟨h1, h2⟩ := lem_lowerboundG2modified hn hμ hL hL₀ (by omega : M₀ + 2 * L₀ ≤ d)
            hqL hω (htr ω) (hy ω)
          have hcomb : ε₀ ≤ ‖yHat ω - yStar‖ ^ 2 := le_trans h1 h2
          rw [mkZ_sub, norm_mkZ_sq]
          linarith [sq_nonneg ‖xHat ω - xStar‖])
        hle
      linarith
    linarith
  refine ⟨d, hd, f, zStar, hsm, hcc, hsc, hss,
    by rw [avgObjective_scscGradObj hn μ L b₁]; exact canonicalSaddleOp_tridiag_zero hd hc_pos hμ,
    hzStar_ne, mul_pos (by positivity) (Real.log_pos ((one_lt_div (by positivity)).mpr
      (by linarith))), ?_, ?_⟩
  · intro R bs exec out _hx hy herr
    have htr_ex : ∀ ω, ∃ rounds comm, DFOTrace hn
        (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (f i) (mkZ x y)).snd)
        (exec.mem R le_rfl ω) rounds comm (exec.totalGrads ω) := fun ω ↦ by
      obtain ⟨rounds, comm, _, htr⟩ := batchDFOExecution_exists_dfoTrace exec ω
      exact ⟨rounds, comm, htr⟩
    exact hcore bs (M := fun ω ↦ exec.mem R le_rfl ω) (grads := exec.totalGrads)
      (fun ω ↦ (htr_ex ω).choose_spec.choose_spec)
      (xHat := fun ω ↦ (out ω).fst) (yHat := fun ω ↦ (out ω).snd) hy
      (by simpa only [mkZ_eta] using herr)
  · intro R bs M comm grads htr xHat yHat _hx hy herr
    exact hcore bs (fun ω ↦ (htr ω).toDFOTrace) hy herr

end LemmaG2Grad

end Papers.arxiv_2405_16126

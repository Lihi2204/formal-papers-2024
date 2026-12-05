module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Rathore, Weimu Lei, Zachary
   Frangella, Lu Lu, Madeleine Udell, "Challenges in Training PINNs: A Loss Landscape
   Perspective", arXiv:2402.01868 (v1), https://arxiv.org/abs/2402.01868. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01868.LocalDampedNewton

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Trapped Damped-Newton Iterates, Fast Local Rate, and Full GDND Convergence

All-iterate ellipsoid confinement of damped Newton's method, condition-number-free local linear
convergence, end-to-end two-phase convergence of Gradient-Damped Newton Descent (GDND), and an
overparameterized ill-conditioned PINN non-vacuity instance for `arXiv:2402.01868v1`
(Section 7.3 and Appendices G.3-G.4).

## Main declarations

- `Papers.arxiv_2402_01868.mu_le_smooth_of_star_ntk`
- `Papers.arxiv_2402_01868.dampedNewtonIter_mem_localEllipsoid`,
  `Papers.arxiv_2402_01868.dampedNewtonIter_mem_localEllipsoid_two_thirds`
- `Papers.arxiv_2402_01868.dampedNewton_fast_local_convergence`,
  `Papers.arxiv_2402_01868.dampedNewton_fast_local_convergence_two_thirds`
- `Papers.arxiv_2402_01868.gdnd_convergence_of_mem_Icc`,
  `Papers.arxiv_2402_01868.gdnd_convergence`,
  `Papers.arxiv_2402_01868.gdnd_convergence_six_sevenths`,
  `Papers.arxiv_2402_01868.gdnd_informal_convergence`
- `Papers.arxiv_2402_01868.exists_nondegenerate_pinn_gdnd_instance`

## Source correspondence

- `sections/appendix_theory.tex`: `dampedNewtonIter_mem_localEllipsoid`,
  `dampedNewtonIter_mem_localEllipsoid_two_thirds`.
- `sections/appendix_theory.tex`:
  `dampedNewton_fast_local_convergence`, `dampedNewton_fast_local_convergence_two_thirds`.
- `sections/appendix_theory.tex`, `sections/theory.tex`: `gdnd_convergence_of_mem_Icc`,
  `gdnd_convergence`,
  `gdnd_convergence_six_sevenths`, `gdnd_informal_convergence`.

## Formalization Notes

In `sections/appendix_theory.tex`, the damped-Newton step size is written
$\eta_{\mathrm{DN}} = 5/6$ with $\varepsilon = 1/6$, whereas `\label{thm:dn_fast_loc}` uses
$\eta_{\mathrm{DN}} = (1 + \varepsilon)^{-1} = 6/7$; furthermore, local second-order Lipschitz
regularity is needed on the local ellipsoids around global minimizers in $B(w_0, 2R)$ and the
tangent-kernel lower bound `IsNTKPLStarOn` is needed on $B(w_0, 2R)$ (see counterexamples in
`LocalDampedNewton.lean` and `README.md#formalization-notes`). Both $\eta_{\mathrm{DN}} = 5/6$ and
$\eta_{\mathrm{DN}} = (1 + 1/6)^{-1} = 6/7$ (and every $\eta_{\mathrm{DN}} \in [5/6, 6/7]$) achieve
the $(2/3)^k$ local contraction rate and $3 \log(L(w_{K_{\mathrm{GD}}}) / \epsilon)$ iteration
bound.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_01868

open Finset Matrix Metric Set
open scoped Gradient MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {p : ℕ}

/-! ### 1. Tangent-Kernel Upper Bound on μ and Ellipsoid Confinement -/

/-- On a nonempty residual index type `ι`, if `F w_star = y`, `F` is locally $C^2$ at `w_star`,
`leastSquaresLoss F y` has `βL`-Lipschitz gradient, and `ntkMatrix F w_star - μ • 1` is positive
semidefinite with `0 < μ`, then `μ ≤ βL`. -/
theorem mu_le_smooth_of_star_ntk {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star : EuclideanSpace ℝ (Fin p)} {lipF βL μ : ℝ}
    (hy : F w_star = y) (hμ : 0 < μ) (hF : ContDiffAt ℝ 2 F w_star)
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK_star : (ntkMatrix F w_star - μ • (1 : Matrix ι ι ℝ)).PosSemidef) : μ ≤ βL := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases (hasLossRegularity_def F (leastSquaresLoss F y) lipF βL ▸ hLossReg) with
    ⟨_, hβL, _, _, hlip⟩
  let x : ι → ℝ := Pi.single i₀ 1; let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hxx : x ⬝ᵥ x = 1 := by simp [x, dotProduct, Pi.single_apply]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial, hxx]
    nlinarith [norm_nonneg u]
  have hpsd := hNTK_star.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, hxx, mul_one, sub_nonneg] at hpsd
  let J := jacobianMatrix F w_star; let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Jᵀ *ᵥ x)
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (ntkMatrix F w_star *ᵥ x)
  have hv_sq : ‖v‖ ^ 2 = x ⬝ᵥ z.ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]
    change (Jᵀ *ᵥ x) ⬝ᵥ (Jᵀ *ᵥ x) = x ⬝ᵥ (ntkMatrix F w_star *ᵥ x)
    rw [ntkMatrix_def, show jacobianMatrix F w_star = J from rfl, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hJv : J *ᵥ v.ofLp = z.ofLp := by
    change J *ᵥ (Jᵀ *ᵥ x) = ntkMatrix F w_star *ᵥ x
    rw [ntkMatrix_def, show jacobianMatrix F w_star = J from rfl, Matrix.mulVec_mulVec]
  have hz_sq : weightedNormSq (gaussNewtonMatrix F w_star) v = ‖z‖ ^ 2 := by
    rw [weightedNormSq_def, gaussNewtonMatrix_def, show jacobianMatrix F w_star = J from rfl,
      ← Matrix.mulVec_mulVec, hJv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hJv,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hin : x ⬝ᵥ z.ofLp = ⟪u, z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hcs : ‖v‖ ^ 2 ≤ ‖z‖ :=
    by linarith [hv_sq, hin, (real_inner_le_norm u z).trans_eq (by rw [hu_norm, one_mul])]
  have hgn_le : weightedNormSq (gaussNewtonMatrix F w_star) v ≤ βL * ‖v‖ ^ 2 := by
    rw [← hessianMatrix_leastSquaresLoss_of_contDiffAt hF hy]
    exact (weightedNormSq_le_opNorm_mul_norm_sq _ v).trans
      (mul_le_mul_of_nonneg_right (norm_hessianMatrix_le hβL.le hlip w_star) (sq_nonneg _))
  have hv_pos : 0 < ‖v‖ ^ 2 := lt_of_lt_of_le hμ (hpsd.trans_eq hv_sq.symm)
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) hcs 2]

private lemma mu_le_smooth_in_localEllipsoid {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star : EuclideanSpace ℝ (Fin p)} {ε μ lipF βL lipJac lipHess : ℝ}
    (hy : F w_star = y) (hμ : 0 < μ) (hε : 0 < ε)
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK_star : (ntkMatrix F w_star - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess) : μ ≤ βL := by
  have hw_star : w_star ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF)) := by
    simpa [mem_localEllipsoid_iff] using
      (epsLoc_pos hε hμ (lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF))).le
  exact mu_le_smooth_of_star_ntk hy hμ
    ((hasLocalSecondOrderReg_def F (leastSquaresLoss F y) _ lipF lipJac lipHess ▸ hReg).2.2.2.1
      w_star hw_star) hLossReg hNTK_star

private lemma weightedNorm_iter_sub_le_sum {M₀ : Matrix (Fin p) (Fin p) ℝ} (hM₀ : M₀.PosSemidef)
    (seq : ℕ → EuclideanSpace ℝ (Fin p)) (w_star : EuclideanSpace ℝ (Fin p)) :
    ∀ m : ℕ, weightedNorm M₀ (seq m - w_star) ≤ weightedNorm M₀ (seq 0 - w_star) +
      ∑ j ∈ Finset.range m, weightedNorm M₀ (seq (j + 1) - seq j)
  | 0 => by simp
  | m + 1 => by
    rw [show seq (m + 1) - w_star = (seq m - w_star) + (seq (m + 1) - seq m) by abel,
      Finset.sum_range_succ]
    linarith [weightedNorm_add_le hM₀ (seq m - w_star) (seq (m + 1) - seq m),
      weightedNorm_iter_sub_le_sum hM₀ seq w_star m]

private lemma weightedNorm_dampedNewtonStep_sub_le {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star w_j : EuclideanSpace ℝ (Fin p)} {ε μ ηDN lipF lipJac lipHess : ℝ}
    (hy : F w_star = y) (hμ : 0 < μ) (hε : ε ∈ Set.Ioo 0 1) (hη : 0 ≤ ηDN)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w_j ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    weightedNorm (dampedHessian (leastSquaresLoss F y) μ w_star)
        (dampedNewtonStep (leastSquaresLoss F y) ηDN μ w_j - w_j) ≤
      ηDN * (4 / (3 * Real.sqrt μ)) * ‖∇ (leastSquaresLoss F y) w_j‖ := by
  set L := leastSquaresLoss F y; set M₀ := dampedHessian L μ w_star
  set P := dampedHessian L μ w_j; set g := ∇ L w_j
  have hw_star : w_star ∈ localEllipsoid L μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)) :=
    by simpa [mem_localEllipsoid_iff] using
      (epsLoc_pos hε.1 hμ (lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF))).le
  obtain ⟨_, hM₀_pd⟩ := dampedHessian_at_minimizer_posDef
    ((hasLocalSecondOrderReg_def F L _ lipF lipJac lipHess ▸ hReg).2.2.2.1 w_star hw_star) hy hμ
  obtain ⟨hlow_P, hP_pd⟩ := dampedHessian_lower_bound_in_localEllipsoid hy hμ le_rfl hε hReg hw
  have h34_M₀ : (3 / 4 : ℝ) • M₀ ≤ P :=
    (by rw [Matrix.le_iff, ← sub_smul]; exact hM₀_pd.posSemidef.smul (by linarith [hε.2]) :
      (3 / 4 : ℝ) • M₀ ≤ (1 - ε / 4) • M₀).trans
      (dampedHessian_sandwich_at_star hy hμ le_rfl hε.1.le hReg hw).1
  have hM₀_le : M₀ ≤ (4 / 3 : ℝ) • P := by
    have h1 : (4 / 3 : ℝ) • ((3 / 4 : ℝ) • M₀) ≤ (4 / 3 : ℝ) • P := by
      rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp h34_M₀).smul (by norm_num)
    rwa [smul_smul, show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, one_smul] at h1
  let c₀ : ℝ := (3 / 4 : ℝ) * μ; have hc₀_pos : 0 < c₀ := by positivity
  have h34_one : c₀ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ P :=
    (by
      rw [Matrix.le_iff, ← sub_smul]
      exact PosSemidef.one.smul (by dsimp [c₀]; nlinarith [hε.2]) :
      c₀ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ ((1 - ε / 4) * μ) • 1).trans hlow_P
  have h34_pd : (c₀ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := Matrix.posDef_iff_dotProduct_mulVec
    |>.mpr ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm], fun x hx ↦ by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
      exact mul_pos hc₀_pos (Matrix.dotProduct_self_star_pos_iff.mpr hx)⟩
  have hPinv_le : P⁻¹ ≤ c₀⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    (Matrix.PosDef.inv_le_inv h34_pd h34_one).trans_eq (Matrix.inv_eq_right_inv
      (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc₀_pos.ne', one_smul, Matrix.mul_one]))
  let v := WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)
  have hv_sq : weightedNormSq M₀ v ≤ ((4 / (3 * Real.sqrt μ)) * ‖g‖) ^ 2 := by
    have h1 := (weightedNormSq_mono hM₀_le v).trans_eq ((weightedNormSq_smul_matrix (4 / 3) P v)
      |>.trans (congrArg ((4 / 3 : ℝ) * ·) (weightedNormSq_toLp_inv_mulVec hP_pd g)))
    have h2 := (weightedNormSq_mono hPinv_le g).trans_eq
      ((weightedNormSq_smul_matrix c₀⁻¹ 1 g).trans (congrArg (c₀⁻¹ * ·) (weightedNormSq_one g)))
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_eq ?_
    dsimp only [c₀]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hμ.le]; field_simp [hμ.ne']
  have hv_norm : weightedNorm M₀ v ≤ (4 / (3 * Real.sqrt μ)) * ‖g‖ := by
    rw [weightedNorm_def, ← Real.sqrt_sq (by positivity : 0 ≤ (4 / (3 * Real.sqrt μ)) * ‖g‖)]
    exact Real.sqrt_le_sqrt hv_sq
  rw [show dampedNewtonStep L ηDN μ w_j - w_j = (-ηDN) • v by
    rw [dampedNewtonStep_def, sub_sub_cancel_left, neg_smul],
    weightedNorm_smul, abs_neg, abs_of_nonneg hη, mul_assoc]
  exact mul_le_mul_of_nonneg_left hv_norm hη

private lemma dampedNewtonIter_mem_localEllipsoid_aux {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star wLoc : EuclideanSpace ℝ (Fin p)} {ε μ ηDN c lipF βL lipJac lipHess : ℝ}
    (hy : F w_star = y) (hμ : 0 < μ) (hε : ε ∈ Set.Ioo 0 1) (hη : 0 ≤ ηDN)
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL) (hμβ : μ ≤ βL)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep_loss : ∀ w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc ε μ (regBoundM lipHess lipJac lipF)),
      dampedNewtonStep (leastSquaresLoss F y) ηDN μ w ∈
        localEllipsoid (leastSquaresLoss F y) μ w_star
          (epsLoc ε μ (regBoundM lipHess lipJac lipF)) →
      leastSquaresLoss F y (dampedNewtonStep (leastSquaresLoss F y) ηDN μ w) ≤
        c * leastSquaresLoss F y w)
    (hconst : ηDN * (4 / 3) * Real.sqrt (1 + ε) / (1 - Real.sqrt c) ≤ 18)
    (hwLoc : wLoc ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF) / (19 * Real.sqrt (βL / μ)))) :
    ∀ k : ℕ, dampedNewtonIter (leastSquaresLoss F y) ηDN μ wLoc k ∈
        localEllipsoid (leastSquaresLoss F y) μ w_star
          (epsLoc ε μ (regBoundM lipHess lipJac lipF)) ∧
      leastSquaresLoss F y (dampedNewtonIter (leastSquaresLoss F y) ηDN μ wLoc k) ≤
        c ^ k * leastSquaresLoss F y wLoc := by
  set L := leastSquaresLoss F y; set eps_loc := epsLoc ε μ (regBoundM lipHess lipJac lipF)
  set Neps := localEllipsoid L μ w_star eps_loc; set M₀ := dampedHessian L μ w_star
  set r₀ := weightedNorm M₀ (wLoc - w_star)
  rcases (hasLossRegularity_def F L lipF βL ▸ hLossReg) with ⟨_, hβL, _, hdiff, hlip⟩
  have hw_star : w_star ∈ Neps := by
    simpa [Neps, mem_localEllipsoid_iff] using
      (epsLoc_pos hε.1 hμ (lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF))).le
  obtain ⟨_, hM₀_pd⟩ := dampedHessian_at_minimizer_posDef
    ((hasLocalSecondOrderReg_def F L Neps lipF lipJac lipHess ▸ hReg).2.2.2.1 w_star hw_star) hy hμ
  have hr₀_nn : 0 ≤ r₀ := weightedNorm_nonneg M₀ (wLoc - w_star)
  have hratio_ge1 : 1 ≤ Real.sqrt (βL / μ) := Real.one_le_sqrt.mpr ((one_le_div hμ).mpr hμβ)
  have hr₀_19 : r₀ * (19 * Real.sqrt (βL / μ)) ≤ eps_loc :=
    (le_div_iff₀ (by positivity : 0 < 19 * Real.sqrt (βL / μ))).mp (mem_localEllipsoid_iff.mp hwLoc)
  have hwLoc_Neps : wLoc ∈ Neps :=
    mem_localEllipsoid_iff.mpr ((le_mul_of_one_le_right hr₀_nn (by linarith)).trans hr₀_19)
  have hLwLoc_le : L wLoc ≤ ((1 + ε) / 2) * r₀ ^ 2 := by
    have hsm := loss_le_weightedNormSq_in_localEllipsoid hy hμ le_rfl hε hReg hw_star hwLoc_Neps
    rwa [← sq_weightedNorm hM₀_pd.posSemidef (wLoc - w_star)] at hsm
  let q := Real.sqrt c; have hq_nn : 0 ≤ q := Real.sqrt_nonneg c
  have hq_sq : q ^ 2 = c := Real.sq_sqrt hc0
  have h1q_pos : 0 < 1 - q := sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hc0 hc1)
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := fun m ↦ by
    rw [le_div_iff₀ h1q_pos]; linarith [geom_sum_mul_neg q m, pow_nonneg hq_nn m]
  let seq := dampedNewtonIter L ηDN μ wLoc
  have hstep_norm : ∀ i : ℕ, seq i ∈ Neps → L (seq i) ≤ c ^ i * L wLoc →
      weightedNorm M₀ (seq (i + 1) - seq i) ≤
        (ηDN * (4 / 3) * Real.sqrt (1 + ε) * Real.sqrt (βL / μ) * r₀) * q ^ i := by
    intro i hi_mem hi_loss; have h1e_nn : 0 ≤ 1 + ε := by linarith [hε.1]
    let B : ℝ := Real.sqrt (1 + ε) * Real.sqrt βL * r₀ * q ^ i
    have hgsq : ‖∇ L (seq i)‖ ^ 2 ≤ B ^ 2 := by
      have h1 := norm_gradient_sq_le_two_mul_smooth
        (leastSquaresLoss_nonneg F y) hβL hdiff hlip (seq i)
      have h2 := mul_le_mul_of_nonneg_left
        (hi_loss.trans (mul_le_mul_of_nonneg_left hLwLoc_le (pow_nonneg hc0 i)))
        (by positivity : 0 ≤ 2 * βL)
      refine (h1.trans h2).trans_eq ?_; dsimp only [B]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1e_nn, Real.sq_sqrt hβL.le, ← pow_mul,
        mul_comm i 2, pow_mul, hq_sq]; ring
    have hgnorm : ‖∇ L (seq i)‖ ≤ B := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (show 0 ≤ B by positivity)]
      exact Real.sqrt_le_sqrt hgsq
    have hd := weightedNorm_dampedNewtonStep_sub_le hy hμ hε hη hReg hi_mem
    rw [show dampedNewtonStep L ηDN μ (seq i) = seq (i + 1) from
      (dampedNewtonIter_succ L ηDN μ wLoc i).symm] at hd
    refine (hd.trans (mul_le_mul_of_nonneg_left hgnorm (by positivity))).trans_eq ?_
    dsimp only [B]; rw [Real.sqrt_div hβL.le]; field_simp [(Real.sqrt_pos.mpr hμ).ne']
  have hind : ∀ k : ℕ, ∀ j ≤ k, seq j ∈ Neps ∧ L (seq j) ≤ c ^ j * L wLoc := by
    intro k; induction k with
    | zero =>
      intro j hj; obtain rfl := Nat.le_zero.mp hj; refine ⟨?_, by simp [seq]⟩
      rw [show seq 0 = wLoc from dampedNewtonIter_zero L ηDN μ wLoc]; exact hwLoc_Neps
    | succ k ih =>
      intro j hj; rcases Nat.of_le_succ hj with hjk | rfl
      · exact ih j hjk
      · have hmem_succ : seq (k + 1) ∈ Neps := by
          rw [mem_localEllipsoid_iff]
          have htel := weightedNorm_iter_sub_le_sum hM₀_pd.posSemidef seq w_star (k + 1)
          have hsum : ∑ i ∈ Finset.range (k + 1), weightedNorm M₀ (seq (i + 1) - seq i) ≤
              (ηDN * (4 / 3) * Real.sqrt (1 + ε) * Real.sqrt (βL / μ) * r₀) *
                ∑ i ∈ Finset.range (k + 1), q ^ i := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact hstep_norm i (ih i hik).1 (ih i hik).2
          have h1e_nn : 0 ≤ 1 + ε := by linarith [hε.1]
          have h1 := mul_le_mul_of_nonneg_left (hgeom (k + 1))
            (by positivity : 0 ≤ ηDN * (4 / 3) * Real.sqrt (1 + ε) * Real.sqrt (βL / μ) * r₀)
          have h2 := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ Real.sqrt (βL / μ) * r₀)
          have hsum2 : (ηDN * (4 / 3) * Real.sqrt (1 + ε) * Real.sqrt (βL / μ) * r₀) *
              ∑ i ∈ Finset.range (k + 1), q ^ i ≤ 18 * Real.sqrt (βL / μ) * r₀ := by
            refine h1.trans (le_trans ?_ (h2.trans_eq (mul_assoc 18 _ _).symm))
            rw [div_eq_mul_inv, one_div]; ring_nf; exact le_rfl
          have hseq0 : weightedNorm M₀ (seq 0 - w_star) = r₀ := by
            rw [show seq 0 = wLoc from dampedNewtonIter_zero L ηDN μ wLoc]
          linarith [le_mul_of_one_le_left hr₀_nn hratio_ge1]
        have hmem_step : dampedNewtonStep L ηDN μ (seq k) ∈ Neps :=
          (dampedNewtonIter_succ L ηDN μ wLoc k) ▸ hmem_succ
        have h1 := hstep_loss (seq k) (ih k le_rfl).1 hmem_step
        rw [show dampedNewtonStep L ηDN μ (seq k) = seq (k + 1) from
          (dampedNewtonIter_succ L ηDN μ wLoc k).symm] at h1
        exact ⟨hmem_succ, (h1.trans (mul_le_mul_of_nonneg_left (ih k le_rfl).2 hc0)).trans_eq
          (by rw [pow_succ']; ring)⟩
  exact fun k ↦ hind k k le_rfl

private lemma step_sum_const_le_eighteen {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (1 + ε)⁻¹ * (4 / 3) * Real.sqrt (1 + ε) /
      (1 - Real.sqrt (1 - 1 / (2 * (1 + ε) ^ 2))) ≤ 18 := by
  have h1e_gt1 : 1 < 1 + ε := by linarith [hε.1]
  have h1e_pos : 0 < 1 + ε := by linarith [hε.1]
  have h1e_lt2 : 1 + ε < 2 := by linarith [hε.2]
  set u : ℝ := 1 / (2 * (1 + ε) ^ 2)
  have hu_gt : 1 / 8 < u := by
    dsimp only [u]; rw [one_div_lt_one_div (by norm_num) (by positivity)]; nlinarith
  have hu_lt : u < 1 / 2 := by
    dsimp only [u]; rw [one_div_lt_one_div (by positivity) (by norm_num)]; nlinarith
  set q : ℝ := Real.sqrt (1 - u); have h1u_nn : 0 ≤ 1 - u := by linarith
  have hq_sq : q ^ 2 = 1 - u := Real.sq_sqrt h1u_nn
  have hq_lt : q < 15 / 16 := (Real.sqrt_lt_sqrt h1u_nn (by linarith)).trans_eq
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 16))
  have h1q_pos : 0 < 1 - q := by linarith
  have hprod : (1 - q) * (1 + q) = u := by linear_combination -hq_sq
  have hinv_1q : 1 / (1 - q) ≤ (31 / 8 : ℝ) * (1 + ε) ^ 2 := by
    rw [div_le_iff₀ h1q_pos]
    have hmul : 1 = 2 * (1 + ε) ^ 2 * (1 - q) * (1 + q) := by
      calc (1 : ℝ) = 2 * (1 + ε) ^ 2 * u := by dsimp only [u]; field_simp [h1e_pos.ne']
        _ = 2 * (1 + ε) ^ 2 * (1 - q) * (1 + q) := by rw [← hprod]; ring
    exact hmul.le.trans ((mul_le_mul_of_nonneg_left (by linarith : 1 + q ≤ 31 / 16)
      (by positivity : 0 ≤ 2 * (1 + ε) ^ 2 * (1 - q))).trans_eq (by ring))
  have hsqrt_1e : Real.sqrt (1 + ε) < 3 / 2 := (Real.sqrt_lt_sqrt h1e_pos.le (by linarith)).trans_eq
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2))
  rw [show (1 + ε)⁻¹ * (4 / 3) * Real.sqrt (1 + ε) / (1 - q) =
    ((1 + ε)⁻¹ * (4 / 3) * Real.sqrt (1 + ε)) * (1 / (1 - q)) by ring]
  have hstep1 := mul_le_mul_of_nonneg_left hinv_1q
    (by positivity : 0 ≤ (1 + ε)⁻¹ * (4 / 3) * Real.sqrt (1 + ε))
  have hsimp : ((1 + ε)⁻¹ * (4 / 3) * Real.sqrt (1 + ε)) * ((31 / 8 : ℝ) * (1 + ε) ^ 2) =
      (31 / 6 : ℝ) * (1 + ε) * Real.sqrt (1 + ε) := by field_simp [h1e_pos.ne']; ring
  rw [hsimp] at hstep1; nlinarith [Real.sqrt_nonneg (1 + ε)]

private lemma step_sum_const_two_thirds_le_eighteen {ηDN : ℝ} (hη : ηDN ≤ 6 / 7) :
    ηDN * (4 / 3) * Real.sqrt (1 + (1 / 6 : ℝ)) / (1 - Real.sqrt (2 / 3)) ≤ 18 := by
  have hq_lt : Real.sqrt (2 / 3 : ℝ) < 5 / 6 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have hs_lt : Real.sqrt (1 + (1 / 6 : ℝ)) < 6 / 5 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  rw [div_le_iff₀ (by linarith : 0 < 1 - Real.sqrt (2 / 3))]
  have h1 : ηDN * (4 / 3) * Real.sqrt (1 + (1 / 6 : ℝ)) ≤ (6 / 7) * (4 / 3) * (6 / 5) :=
    mul_le_mul (by linarith) hs_lt.le (Real.sqrt_nonneg _) (by norm_num)
  nlinarith

/-- If `wLoc` lies in the warm-start ellipsoid of radius `eps_loc / (19 * √(βL / μ))` around an
interpolating point `F w_star = y` on a nonempty residual space `ι`, every damped-Newton iterate
with `γ = μ` and `ηDN = (1 + ε)⁻¹` stays in `localEllipsoid L μ w_star eps_loc`. -/
theorem dampedNewtonIter_mem_localEllipsoid {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star wLoc : EuclideanSpace ℝ (Fin p)} {ε μ lipF βL lipJac lipHess : ℝ}
    (hy : F w_star = y) (hμ : 0 < μ) (hε : ε ∈ Set.Ioo 0 1)
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK : IsNTKPLStarOn F μ
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF))))
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hwLoc : wLoc ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF) / (19 * Real.sqrt (βL / μ)))) (k : ℕ) :
    dampedNewtonIter (leastSquaresLoss F y) (1 + ε)⁻¹ μ wLoc k ∈
      localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc ε μ (regBoundM lipHess lipJac lipF)) := by
  have h1e_pos : 0 < 1 + ε := by linarith [hε.1]
  have hw_star : w_star ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF)) := by
    simpa [mem_localEllipsoid_iff] using
      (epsLoc_pos hε.1 hμ (lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF))).le
  have hμβ := mu_le_smooth_in_localEllipsoid hy hμ hε.1 hLossReg
    ((isNTKPLStarOn_iff.mp hNTK).2 w_star hw_star) hReg
  have hu0 : 0 < 1 / (2 * (1 + ε) ^ 2) := by positivity
  have hu1 : 1 / (2 * (1 + ε) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [hε.1]) (by positivity)
  exact (dampedNewtonIter_mem_localEllipsoid_aux hy hμ hε (inv_nonneg.mpr h1e_pos.le)
    hLossReg hμβ hReg (sub_nonneg.mpr hu1) (by linarith)
    (fun w hw hwnext ↦ local_preconditioned_descent hy hμ hε hNTK hReg hw hwnext)
    (step_sum_const_le_eighteen hε) hwLoc k).1

/-- At `ε = 1 / 6`, `γ = μ`, and any step size `ηDN ∈ [5 / 6, 6 / 7]`, every damped-Newton iterate
starting in `localEllipsoid L μ w_star (eps_loc / (19 * √(βL / μ)))` stays in
`localEllipsoid L μ w_star eps_loc` under the single-point tangent-kernel bound at `w_star`. -/
theorem dampedNewtonIter_mem_localEllipsoid_two_thirds {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star wLoc : EuclideanSpace ℝ (Fin p)} {μ ηDN lipF βL lipJac lipHess : ℝ}
    (hy : F w_star = y) (hμ : 0 < μ) (hη : ηDN ∈ Set.Icc (5 / 6 : ℝ) (6 / 7))
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK_star : (ntkMatrix F w_star - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF))) lipF lipJac lipHess)
    (hwLoc : wLoc ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF) / (19 * Real.sqrt (βL / μ)))) (k : ℕ) :
    dampedNewtonIter (leastSquaresLoss F y) ηDN μ wLoc k ∈
      localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF)) := by
  have hμβ := mu_le_smooth_in_localEllipsoid hy hμ (by norm_num) hLossReg hNTK_star hReg
  exact (dampedNewtonIter_mem_localEllipsoid_aux hy hμ ⟨by norm_num, by norm_num⟩
    (by linarith [hη.1]) hLossReg hμβ hReg (by norm_num) (by norm_num)
    (fun w hw hwnext ↦ local_preconditioned_descent_two_thirds hy hμ hη hNTK_star hReg hw hwnext)
    (step_sum_const_two_thirds_le_eighteen hη.2) hwLoc k).1

/-! ### 2. Fast Local Convergence of Damped Newton -/

private lemma loss_le_of_geom_contraction {u L_k L₀ ε_acc : ℝ} {k : ℕ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hL0 : 0 ≤ L₀) (hε_acc : 0 < ε_acc)
    (hiter : L_k ≤ (1 - u) ^ k * L₀) (hk : (1 / u) * Real.log (L₀ / ε_acc) ≤ (k : ℝ)) :
    L_k ≤ ε_acc := by
  have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  rcases le_or_gt L₀ ε_acc with hle | hgt
  · exact hiter.trans ((mul_le_of_le_one_left hL0 (pow_le_one₀ h1u_nn (by linarith))).trans hle)
  · have hL0_pos : 0 < L₀ := hε_acc.trans hgt
    have hexp1 : 1 - u ≤ Real.exp (-u) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u)
    have hlog : Real.log (L₀ / ε_acc) ≤ (k : ℝ) * u := by
      rwa [one_div_mul_eq_div, div_le_iff₀ hu0] at hk
    have hexp_pow : (1 - u) ^ k ≤ ε_acc / L₀ := by
      calc (1 - u) ^ k ≤ (Real.exp (-u)) ^ k := pow_le_pow_left₀ h1u_nn hexp1 k
        _ = Real.exp (-(k : ℝ) * u) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (Real.log (ε_acc / L₀)) := by
            rw [show ε_acc / L₀ = (L₀ / ε_acc)⁻¹ by field_simp, Real.log_inv]
            exact Real.exp_le_exp.mpr (by linarith)
        _ = ε_acc / L₀ := Real.exp_log (div_pos hε_acc hL0_pos)
    exact hiter.trans ((mul_le_mul_of_nonneg_right hexp_pow hL0_pos.le).trans_eq
      (div_mul_cancel₀ ε_acc hL0_pos.ne'))

private lemma leastSquaresLoss_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] (hE : IsEmpty ι)
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) : leastSquaresLoss F y w = 0 :=
  (leastSquaresLoss_eq_zero_iff F y w).mpr (by ext i; exact hE.elim i)

/-- Fast local linear convergence of damped Newton's method (`ηDN = (1 + ε)⁻¹`, `γ = μ`) from
`localEllipsoid L μ w_star (eps_loc / (19 * √(βL / μ)))`: the loss contracts at the
condition-number-free rate `(1 - 1 / (2 * (1 + ε) ^ 2)) ^ k`, reaching `≤ ε_acc` once
`2 * (1 + ε) ^ 2 * log (L wLoc / ε_acc) ≤ k`. -/
theorem dampedNewton_fast_local_convergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star wLoc : EuclideanSpace ℝ (Fin p)} {ε μ lipF βL lipJac lipHess : ℝ}
    (hy : F w_star = y) (hμ : 0 < μ) (hε : ε ∈ Set.Ioo 0 1)
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK : IsNTKPLStarOn F μ
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF))))
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hwLoc : wLoc ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF) / (19 * Real.sqrt (βL / μ)))) :
    let L := leastSquaresLoss F y
    (∀ k : ℕ, L (dampedNewtonIter L (1 + ε)⁻¹ μ wLoc k) ≤
      (1 - 1 / (2 * (1 + ε) ^ 2)) ^ k * L wLoc) ∧
      ∀ {ε_acc : ℝ} {k : ℕ}, 0 < ε_acc → 2 * (1 + ε) ^ 2 * Real.log (L wLoc / ε_acc) ≤ (k : ℝ) →
        L (dampedNewtonIter L (1 + ε)⁻¹ μ wLoc k) ≤ ε_acc := by
  dsimp only; set L := leastSquaresLoss F y; have h1e_pos : 0 < 1 + ε := by linarith [hε.1]
  have hu0 : 0 < 1 / (2 * (1 + ε) ^ 2) := by positivity
  have hu1 : 1 / (2 * (1 + ε) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [hε.1]) (by positivity)
  have hrate : ∀ k : ℕ, L (dampedNewtonIter L (1 + ε)⁻¹ μ wLoc k) ≤
      (1 - 1 / (2 * (1 + ε) ^ 2)) ^ k * L wLoc := by
    rcases isEmpty_or_nonempty ι with hE | hNE
    · intro k; simp [L, leastSquaresLoss_eq_zero_of_isEmpty hE]
    · have hM_pos : 0 < regBoundM lipHess lipJac lipF :=
        lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF)
      have hw_star : w_star ∈ localEllipsoid L μ w_star
          (epsLoc ε μ (regBoundM lipHess lipJac lipF)) := by
        simpa [mem_localEllipsoid_iff] using (epsLoc_pos hε.1 hμ hM_pos).le
      have hμβ := mu_le_smooth_in_localEllipsoid hy hμ hε.1 hLossReg
        ((isNTKPLStarOn_iff.mp hNTK).2 w_star hw_star) hReg
      exact fun k ↦ (dampedNewtonIter_mem_localEllipsoid_aux hy hμ hε (inv_nonneg.mpr h1e_pos.le)
        hLossReg hμβ hReg (sub_nonneg.mpr hu1) (by linarith)
        (fun w hw hwnext ↦ local_preconditioned_descent hy hμ hε hNTK hReg hw hwnext)
        (step_sum_const_le_eighteen hε) hwLoc k).2
  refine ⟨hrate, fun {ε_acc k} hε_acc hk ↦ loss_le_of_geom_contraction hu0 hu1
    (leastSquaresLoss_nonneg F y wLoc) hε_acc (hrate k) (by rwa [one_div_one_div])⟩

/-- Fast local `(2 / 3) ^ k` linear convergence of damped Newton's method at `ε = 1 / 6`, `γ = μ`,
and any step size `ηDN ∈ [5 / 6, 6 / 7]` under the single-point tangent-kernel bound at `w_star`. -/
theorem dampedNewton_fast_local_convergence_two_thirds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w_star wLoc : EuclideanSpace ℝ (Fin p)} {μ ηDN lipF βL lipJac lipHess : ℝ}
    (hy : F w_star = y) (hμ : 0 < μ) (hη : ηDN ∈ Set.Icc (5 / 6 : ℝ) (6 / 7))
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK_star : (ntkMatrix F w_star - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF))) lipF lipJac lipHess)
    (hwLoc : wLoc ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF) / (19 * Real.sqrt (βL / μ)))) :
    let L := leastSquaresLoss F y
    (∀ k : ℕ, L (dampedNewtonIter L ηDN μ wLoc k) ≤ (2 / 3 : ℝ) ^ k * L wLoc) ∧
      ∀ {ε_acc : ℝ} {k : ℕ}, 0 < ε_acc → 3 * Real.log (L wLoc / ε_acc) ≤ (k : ℝ) →
        L (dampedNewtonIter L ηDN μ wLoc k) ≤ ε_acc := by
  dsimp only; set L := leastSquaresLoss F y
  have hrate : ∀ k : ℕ, L (dampedNewtonIter L ηDN μ wLoc k) ≤ (2 / 3 : ℝ) ^ k * L wLoc := by
    rcases isEmpty_or_nonempty ι with hE | hNE
    · intro k; simp [L, leastSquaresLoss_eq_zero_of_isEmpty hE]
    · have hμβ := mu_le_smooth_in_localEllipsoid hy hμ (by norm_num) hLossReg hNTK_star hReg
      exact fun k ↦ (dampedNewtonIter_mem_localEllipsoid_aux hy hμ ⟨by norm_num, by norm_num⟩
        (by linarith [hη.1]) hLossReg hμβ hReg (by norm_num) (by norm_num)
        (fun w hw hwnext ↦
          local_preconditioned_descent_two_thirds hy hμ hη hNTK_star hReg hw hwnext)
        (step_sum_const_two_thirds_le_eighteen hη.2) hwLoc k).2
  refine ⟨hrate, fun {ε_acc k} hε_acc hk ↦ loss_le_of_geom_contraction (u := 1 / 3) (k := k)
    (by norm_num) (by norm_num) (leastSquaresLoss_nonneg F y wLoc) hε_acc
    (by simpa only [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using hrate k)
    (by simpa only [show (1 : ℝ) / (1 / 3) = 3 by norm_num] using hk)⟩

/-! ### 3. End-to-End Convergence of Gradient-Damped Newton Descent -/

/-- Full two-phase GDND convergence for any damped-Newton learning rate `ηDN ∈ [5 / 6, 6 / 7]`:
after `kGD` gradient-descent steps enter the warm-start ellipsoid around a global minimizer in
`closedBall w₀ (2 * R)`, Phase II achieves `(2 / 3) ^ k` linear loss contraction and outputs a
point of loss `≤ ε_acc` whenever `3 * log (L wGD / ε_acc) ≤ kDN`. -/
theorem gdnd_convergence_of_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w₀ : EuclideanSpace ℝ (Fin p)} {μ ηDN lipF βL lipJac lipHess : ℝ} {kGD : ℕ}
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK : IsNTKPLStarOn F μ (closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀))))
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀)) ∪
        ⋃ w_star ∈ minimizerSet (leastSquaresLoss F y) ∩
          closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀)),
          localEllipsoid (leastSquaresLoss F y) μ w_star
            (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF))) lipF lipJac lipHess)
    (hη : ηDN ∈ Set.Icc (5 / 6 : ℝ) (6 / 7))
    (hkGD : (βL / μ) * Real.log (4 * max (2 * βL) 1 * leastSquaresLoss F y w₀ /
      (μ * (localRho (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF)) βL μ
        (gdRadius βL μ (leastSquaresLoss F y w₀))) ^ 2)) ≤ (kGD : ℝ)) :
    let L := leastSquaresLoss F y; let wGD := gdIter L (1 / βL) w₀ kGD
    (∀ k : ℕ, L (dampedNewtonIter L ηDN μ wGD k) ≤ (2 / 3 : ℝ) ^ k * L wGD) ∧
      ∀ {ε_acc : ℝ} {kDN : ℕ}, 0 < ε_acc → 3 * Real.log (L wGD / ε_acc) ≤ (kDN : ℝ) →
        L (gdndOutput L kGD (1 / βL) kDN ηDN μ w₀) ≤ ε_acc := by
  dsimp only; set L := leastSquaresLoss F y; set R := gdRadius βL μ (L w₀)
  set eps_loc := epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF)
  obtain ⟨hμ, hNTK_ball⟩ := isNTKPLStarOn_iff.mp hNTK
  have heps_pos : 0 < eps_loc := epsLoc_pos (by norm_num) hμ
    (lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF))
  have hPL_ball : IsPLStarOn L μ (closedBall w₀ (2 * R)) := hNTK.isPLStarOn (fun w hw ↦
    ((hasLocalSecondOrderReg_def F L _ lipF lipJac lipHess ▸ hReg).2.2.2.1 w
      (Set.mem_union_left _ hw)).differentiableAt (by decide)) y
  obtain ⟨_, w_star, hw_min, hw_ball, hw_zero, hw_ell⟩ :=
    gd_close_to_minimizer (leastSquaresLoss_nonneg F y) hLossReg hPL_ball heps_pos hkGD
  have hy_star : F w_star = y := (leastSquaresLoss_eq_zero_iff F y w_star).mp hw_zero
  have hReg_ell : HasLocalSecondOrderReg F L (localEllipsoid L μ w_star eps_loc)
      lipF lipJac lipHess := hReg.mono_set (fun z hz ↦
    Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨w_star, ⟨hw_min, hw_ball⟩, hz⟩))
  have hwGD_mem : gdIter L (1 / βL) w₀ kGD ∈
      localEllipsoid L μ w_star (eps_loc / (19 * Real.sqrt (βL / μ))) :=
    mem_localEllipsoid_iff.mpr (hw_ell.trans (by rw [localRho_def]; exact min_le_left _ _))
  obtain ⟨hrate, hacc⟩ := dampedNewton_fast_local_convergence_two_thirds hy_star hμ hη hLossReg
    (hNTK_ball w_star hw_ball) hReg_ell hwGD_mem
  exact ⟨hrate, fun {ε_acc kDN} hε_acc hkDN ↦ gdndOutput_def L kGD (1 / βL) kDN ηDN μ w₀ ▸
    hacc hε_acc hkDN⟩

/-- Formal convergence of Gradient-Damped Newton Descent with `ηGD = 1 / βL`, `ηDN = 5 / 6`, and
`γ = μ`: Phase II contracts the loss by `(2 / 3) ^ k` per iteration and achieves `L ≤ ε_acc` once
`3 * log (L wGD / ε_acc) ≤ kDN`. -/
theorem gdnd_convergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w₀ : EuclideanSpace ℝ (Fin p)} {μ lipF βL lipJac lipHess : ℝ} {kGD : ℕ}
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK : IsNTKPLStarOn F μ (closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀))))
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀)) ∪
        ⋃ w_star ∈ minimizerSet (leastSquaresLoss F y) ∩
          closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀)),
          localEllipsoid (leastSquaresLoss F y) μ w_star
            (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF))) lipF lipJac lipHess)
    (hkGD : (βL / μ) * Real.log (4 * max (2 * βL) 1 * leastSquaresLoss F y w₀ /
      (μ * (localRho (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF)) βL μ
        (gdRadius βL μ (leastSquaresLoss F y w₀))) ^ 2)) ≤ (kGD : ℝ)) :
    let L := leastSquaresLoss F y; let wGD := gdIter L (1 / βL) w₀ kGD
    (∀ k : ℕ, L (dampedNewtonIter L (5 / 6) μ wGD k) ≤ (2 / 3 : ℝ) ^ k * L wGD) ∧
      ∀ {ε_acc : ℝ} {kDN : ℕ}, 0 < ε_acc → 3 * Real.log (L wGD / ε_acc) ≤ (kDN : ℝ) →
        L (gdndOutput L kGD (1 / βL) kDN (5 / 6) μ w₀) ≤ ε_acc :=
  gdnd_convergence_of_mem_Icc hLossReg hNTK hReg ⟨le_rfl, by norm_num⟩ hkGD

/-- Formal convergence of Gradient-Damped Newton Descent with `ηGD = 1 / βL`,
`ηDN = (1 + 1 / 6)⁻¹ = 6 / 7`, and `γ = μ`. -/
theorem gdnd_convergence_six_sevenths {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w₀ : EuclideanSpace ℝ (Fin p)} {μ lipF βL lipJac lipHess : ℝ} {kGD : ℕ}
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK : IsNTKPLStarOn F μ (closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀))))
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀)) ∪
        ⋃ w_star ∈ minimizerSet (leastSquaresLoss F y) ∩
          closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀)),
          localEllipsoid (leastSquaresLoss F y) μ w_star
            (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF))) lipF lipJac lipHess)
    (hkGD : (βL / μ) * Real.log (4 * max (2 * βL) 1 * leastSquaresLoss F y w₀ /
      (μ * (localRho (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF)) βL μ
        (gdRadius βL μ (leastSquaresLoss F y w₀))) ^ 2)) ≤ (kGD : ℝ)) :
    let L := leastSquaresLoss F y; let wGD := gdIter L (1 / βL) w₀ kGD
    (∀ k : ℕ, L (dampedNewtonIter L (1 + (1 / 6 : ℝ))⁻¹ μ wGD k) ≤ (2 / 3 : ℝ) ^ k * L wGD) ∧
      ∀ {ε_acc : ℝ} {kDN : ℕ}, 0 < ε_acc → 3 * Real.log (L wGD / ε_acc) ≤ (kDN : ℝ) →
        L (gdndOutput L kGD (1 / βL) kDN (1 + (1 / 6 : ℝ))⁻¹ μ w₀) ≤ ε_acc :=
  gdnd_convergence_of_mem_Icc hLossReg hNTK hReg ⟨by norm_num, by norm_num⟩ hkGD

/-- Existential formulation of GDND convergence: there exist gradient-descent step size `ηGD > 0`,
finite warm-start budget `kGD : ℕ`, and damping parameter `γ > 0` such that Phase II with
`ηDN = 5 / 6` contracts the loss by `(2 / 3) ^ k` and reaches `≤ ε_acc` after
`3 * log (L wGD / ε_acc) ≤ kDN` damped-Newton iterations. -/
theorem gdnd_informal_convergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    {w₀ : EuclideanSpace ℝ (Fin p)} {μ lipF βL lipJac lipHess : ℝ}
    (hLossReg : HasLossRegularity F (leastSquaresLoss F y) lipF βL)
    (hNTK : IsNTKPLStarOn F μ (closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀))))
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀)) ∪
        ⋃ w_star ∈ minimizerSet (leastSquaresLoss F y) ∩
          closedBall w₀ (2 * gdRadius βL μ (leastSquaresLoss F y w₀)),
          localEllipsoid (leastSquaresLoss F y) μ w_star
            (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF))) lipF lipJac lipHess) :
    ∃ ηGD > 0, ∃ kGD : ℕ, ∃ γ > 0,
      let L := leastSquaresLoss F y; let wGD := gdIter L ηGD w₀ kGD
      (∀ k : ℕ, L (dampedNewtonIter L (5 / 6) γ wGD k) ≤ (2 / 3 : ℝ) ^ k * L wGD) ∧
        ∀ (ε_acc : ℝ) (kDN : ℕ), 0 < ε_acc → 3 * Real.log (L wGD / ε_acc) ≤ (kDN : ℝ) →
          L (gdndOutput L kGD ηGD kDN (5 / 6) γ w₀) ≤ ε_acc := by
  have hβL : 0 < βL := (hasLossRegularity_def F (leastSquaresLoss F y) lipF βL ▸ hLossReg).2.1
  have hμ : 0 < μ := (isNTKPLStarOn_iff.mp hNTK).1
  let kGD : ℕ := Nat.ceil ((βL / μ) * Real.log (4 * max (2 * βL) 1 * leastSquaresLoss F y w₀ /
    (μ * (localRho (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF)) βL μ
      (gdRadius βL μ (leastSquaresLoss F y w₀))) ^ 2)))
  obtain ⟨hrate, hacc⟩ := gdnd_convergence hLossReg hNTK hReg (Nat.le_ceil _)
  exact ⟨1 / βL, one_div_pos.mpr hβL, kGD, μ, hμ, hrate, fun _ _ h1 h2 ↦ hacc h1 h2⟩

/-! ### 4. Intended-Domain Overparameterized Ill-Conditioned PINN Witness -/

/-- Joint non-vacuity on genuine PINN empirical-loss carriers: there exists an overparameterized
(`p = 3`, `nres = 1`, `nbc = 1`), rank-deficient (`det (hessianMatrix L w) = 0`), ill-conditioned
(`plConditionNumber L 1 Set.univ = 100 > 1`) PINN least-squares problem with positive initial loss
satisfying all hypotheses of `gdnd_convergence` simultaneously. -/
theorem exists_nondegenerate_pinn_gdnd_instance :
    ∃ (resTerm bcTerm : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ)
      (w₀ w_star : EuclideanSpace ℝ (Fin 3)) (kGD : ℕ),
      let F := stackResidualBc (pinnResMap resTerm) (pinnBcMap bcTerm)
      let L := leastSquaresLoss F 0
      (∀ w, L w = pinnEmpiricalLoss resTerm bcTerm w) ∧
        0 < L w₀ ∧ F w_star = 0 ∧ w_star ∈ minimizerSet L ∧ SatisfiesInterpolation L ∧
        HasLossRegularity F L 10 100 ∧ IsNTKPLStarOn F 1 Set.univ ∧
        HasLocalSecondOrderReg F L Set.univ 10 0 0 ∧
        (∀ w, (hessianMatrix L w).det = 0) ∧ plConditionNumber L 1 Set.univ = 100 ∧
        ∀ {ε_acc : ℝ} {kDN : ℕ}, 0 < ε_acc →
          3 * Real.log (L (gdIter L (1 / 100) w₀ kGD) / ε_acc) ≤ (kDN : ℝ) →
            pinnEmpiricalLoss resTerm bcTerm
              (gdndOutput L kGD (1 / 100) kDN (5 / 6) 1 w₀) ≤ ε_acc := by
  let resTerm : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ w ↦ 10 * w.ofLp 0 - 10
  let bcTerm : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ w ↦ w.ofLp 1 - 1
  let F := stackResidualBc (pinnResMap resTerm) (pinnBcMap bcTerm); let L := leastSquaresLoss F 0
  let e_inl : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Pi.single (Sum.inl 0) 1)
  let e_inr : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Pi.single (Sum.inr 0) 1)
  let e₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]; let e₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    (10 : ℝ) • (EuclideanSpace.proj (0 : Fin 3)).smulRight e_inl +
      (EuclideanSpace.proj (1 : Fin 3)).smulRight e_inr
  let b : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := (-10 : ℝ) • e_inl - e_inr
  have hF_aff : F = fun w ↦ A w + b := by
    ext w s; rcases s with i | j <;> [fin_cases i; fin_cases j] <;>
      simp [F, resTerm, bcTerm, A, b, e_inl, e_inr] <;> ring
  have hAu_sq : ∀ u : EuclideanSpace ℝ (Fin 3),
      ‖A u‖ ^ 2 = 100 * (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := fun u ↦ by
    have h0 : (A u).ofLp (Sum.inl 0) = 10 * u.ofLp 0 := by
      simp [A, e_inl, e_inr]
    have h1 : (A u).ofLp (Sum.inr 0) = u.ofLp 1 := by
      simp [A, e_inl, e_inr]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h0, h1]
    ring
  have hAu_le : ∀ u, ‖A u‖ ≤ 10 * ‖u‖ := fun u ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (A u)), ← Real.sqrt_sq (by positivity : 0 ≤ 10 * ‖u‖)]
    apply Real.sqrt_le_sqrt; rw [hAu_sq u, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u.ofLp 1), sq_nonneg (u.ofLp 2)]
  have he₀ : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_one, ← Real.sqrt_sq (norm_nonneg e₀), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]; simp [e₀]
  have hAnorm : ‖A‖ = 10 := by
    apply le_antisymm (ContinuousLinearMap.opNorm_le_bound A (by norm_num) hAu_le)
    have hAe₀ : ‖A e₀‖ = 10 := by
      have hsq := hAu_sq e₀; simp [e₀] at hsq; nlinarith [norm_nonneg (A e₀)]
    have hle := ContinuousLinearMap.le_opNorm A e₀; rwa [hAe₀, he₀, mul_one] at hle
  have hL_pinn : ∀ w, L w = pinnEmpiricalLoss resTerm bcTerm w :=
    leastSquaresLoss_stackResidualBc_eq_pinnEmpiricalLoss (by decide) (by decide) resTerm bcTerm
  let w₀ : EuclideanSpace ℝ (Fin 3) := 0; let w_star : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
  have hLw₀ : L w₀ = 101 / 2 := by
    rw [hL_pinn w₀, pinnEmpiricalLoss_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [resTerm, bcTerm, w₀]; norm_num
  have hFw_star : F w_star = 0 := by
    ext s; rcases s with i | j <;> [fin_cases i; fin_cases j] <;> simp [F, resTerm, bcTerm, w_star]
  have hLw_star : L w_star = 0 := (leastSquaresLoss_eq_zero_iff F 0 w_star).mpr hFw_star
  have hw_min : w_star ∈ minimizerSet L :=
    mem_minimizerSet_iff.mpr fun w ↦ hLw_star ▸ leastSquaresLoss_nonneg F 0 w
  have hInterp : SatisfiesInterpolation L := satisfiesInterpolation_iff.mpr fun w hw ↦
    le_antisymm (((mem_minimizerSet_iff.mp hw) w_star).trans_eq hLw_star)
      (leastSquaresLoss_nonneg F 0 w)
  have hfderivF : ∀ w, fderiv ℝ F w = A := fun w ↦ by
    rw [hF_aff]; exact (A.hasFDerivAt.add_const b).fderiv
  have hJF_apply : ∀ w (s : Fin 1 ⊕ Fin 1) (j : Fin 3),
      jacobianMatrix F w s j = (A (EuclideanSpace.basisFun (Fin 3) ℝ j)).ofLp s := fun w s j ↦ by
    rw [jacobianMatrix_def, hfderivF w]
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hgradL : ∀ w, ∇ L w = WithLp.toLp 2 ![100 * (w.ofLp 0 - 1), w.ofLp 1 - 1, 0] := fun w ↦ by
    have hdiffF : DifferentiableAt ℝ F w :=
      hF_aff ▸ A.differentiableAt.add (differentiableAt_const b)
    rw [gradient_leastSquaresLoss hdiffF 0]
    ext j; rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    fin_cases j <;> simp [Matrix.transpose_apply, hJF_apply, F, resTerm, bcTerm, A, e_inl, e_inr,
      EuclideanSpace.basisFun_apply]; ring
  have hReg2 : HasLocalSecondOrderReg F L Set.univ 10 0 0 := by
    have h := hasLocalSecondOrderReg_affine A b 0; rwa [← hF_aff, hAnorm] at h
  have hCL : ∀ w, ContDiffAt ℝ 2 L w := fun w ↦
    (hasLocalSecondOrderReg_def F L Set.univ 10 0 0 ▸ hReg2).2.2.2.2.1 w (Set.mem_univ w)
  have hLossReg : HasLossRegularity F L 10 100 := by
    rw [hasLossRegularity_def]
    refine ⟨by norm_num, by norm_num, fun x y ↦ ?_,
      fun w ↦ (hCL w).differentiableAt (by decide), fun x y ↦ ?_⟩
    · rw [hF_aff, add_sub_add_right_eq_sub, ← map_sub]; exact hAu_le (x - y)
    · rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 100 * ‖x - y‖)]
      apply Real.sqrt_le_sqrt; rw [hgradL x, hgradL y, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((x - y).ofLp 1), sq_nonneg ((x - y).ofLp 2)]
  have hNTK : IsNTKPLStarOn F 1 Set.univ := by
    rw [isNTKPLStarOn_iff]
    refine ⟨zero_lt_one, fun w _ ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩⟩
    · exact (ntkMatrix_isHermitian F w).sub
        (by ext r s; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm])
    · rw [star_trivial, ntkMatrix_def, Matrix.sub_mulVec, one_smul, Matrix.one_mulVec,
        dotProduct_sub, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct, Fin.sum_univ_three, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Matrix.transpose_apply, hJF_apply, A, e_inl, e_inr, EuclideanSpace.basisFun_apply,
        Fin.isValue]; norm_num; nlinarith [sq_nonneg (x (Sum.inl 0))]
  let Glin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (100 : ℝ) • (EuclideanSpace.proj (0 : Fin 3)).smulRight e₀ +
      (EuclideanSpace.proj (1 : Fin 3)).smulRight e₁
  have hfderiv_grad : ∀ w, TauCeti.hessianOperator L w = Glin := fun w ↦ by
    rw [← TauCeti.fderiv_gradient]
    have hgev : ∇ L = fun u ↦ Glin u - Glin w_star := by
      ext u j; fin_cases j <;> simp [hgradL, Glin, w_star, e₀, e₁]; ring
    rw [hgev]; exact (Glin.hasFDerivAt.sub_const (Glin w_star)).fderiv
  have hHL_det : ∀ w, (hessianMatrix L w).det = 0 := fun w ↦ by
    refine Matrix.det_eq_zero_of_row_eq_zero 2 fun j ↦ ?_; rw [hessianMatrix_def, hfderiv_grad w]
    fin_cases j <;> simp [Glin, e₀, e₁, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
  have hHL_norm : ∀ w, ‖hessianMatrix L w‖ = 100 := fun w ↦ by
    apply le_antisymm
      (norm_hessianMatrix_le (by norm_num) (hasLossRegularity_def F L 10 100 ▸ hLossReg).2.2.2.2 w)
    rw [norm_hessianMatrix_eq, hfderiv_grad w]
    have hGe₀ : Glin e₀ = (100 : ℝ) • e₀ := by ext j; fin_cases j <;> simp [Glin, e₀, e₁]
    have hle := ContinuousLinearMap.le_opNorm Glin e₀
    rwa [hGe₀, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he₀, mul_one, mul_one] at hle
  have hκ : plConditionNumber L 1 Set.univ = 100 := by
    rw [plConditionNumber_def, div_one, show (fun w ↦ ‖hessianMatrix L w‖) '' Set.univ = {100} by
      ext r; simp [hHL_norm], csSup_singleton]
  let kGD : ℕ := Nat.ceil ((100 / (1 : ℝ)) * Real.log (4 * max (2 * (100 : ℝ)) 1 * L w₀ /
    (1 * (localRho (epsLoc (1 / 6) 1 (regBoundM 0 0 10)) 100 1 (gdRadius 100 1 (L w₀))) ^ 2)))
  have hNTK_ball : IsNTKPLStarOn F 1 (closedBall w₀ (2 * gdRadius 100 1 (L w₀))) :=
    isNTKPLStarOn_iff.mpr ⟨zero_lt_one, fun w _ ↦ (isNTKPLStarOn_iff.mp hNTK).2 w (Set.mem_univ w)⟩
  obtain ⟨_, hacc⟩ := gdnd_convergence hLossReg hNTK_ball (hReg2.mono_set (Set.subset_univ _))
    (Nat.le_ceil _)
  refine ⟨resTerm, bcTerm, w₀, w_star, kGD, hL_pinn, by linarith, hFw_star, hw_min, hInterp,
    hLossReg, hNTK, hReg2, hHL_det, hκ, fun {ε_acc kDN} hε_acc hkDN ↦ ?_⟩
  rw [← hL_pinn]; exact hacc hε_acc hkDN

end Papers.arxiv_2402_01868

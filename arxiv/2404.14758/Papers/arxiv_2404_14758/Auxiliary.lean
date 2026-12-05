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

public import Papers.arxiv_2404_14758.Defs
public import PaperLib.Optimization.SelfConcordant.Strong

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import PaperLib.Probability.Concentration.VectorBernstein
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Auxiliary Hessian, Variance, Newton, and Gradient-Noise Lemmas (`arxiv-2404.14758`)

Develops the deterministic second-order and stochastic gradient bounds in Section 4.1 and
Appendices A.1–A.4 of `arXiv:2404.14758`:

1. Spectral/Loewner bounds $\mu I \preceq \nabla^2 f(x) \preceq \lambda I$, strong
   self-concordance of $f$ with parameter $L / \mu^{3/2}$, Loewner Hessian sandwiches on
   `localNeighborhood`, Hessian oracle inverse bounds, and Bregman quadratic bounds.
2. `lemma1_variance_bound` (Lemma 1): conditional variance bound for SVRG mini-batch gradients.
3. `lemma2_approxNewton` (Lemma 2): contraction of the approximate Newton step in $\|\cdot\|_H$.
4. `lemma3_grad_noise_tail` & `lemma3_grad_noise` (Lemma 3, repaired via Pinelis–Gross
   vector Bernstein concentration in `PaperLib.Probability.Concentration.VectorBernstein`).
5. `lemma4_mvt` (Lemma 4): mean-value bound
   $\|\hat{H}^{-1} g_t\|_H \le 2 \sqrt{\alpha} \|\Delta_t\|_H$.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2404_14758

section HessianAndNeighborhood

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

omit [DecidableEq ι] [Nonempty ι] in
private lemma norm_sq_eq_dotProduct {v : EuclideanSpace ℝ ι} :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

omit [Nonempty ι] in
private lemma hasDerivAt_comp_line_hess {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (x v : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪v, gradient f (x + t • v)⟫_ℝ t ∧
      HasDerivAt (fun s : ℝ ↦ ⟪v, gradient f (x + s • v)⟫_ℝ)
        (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hd := (hf.differentiable (by norm_num) (x + t • v)).hasGradientAt.hasFDerivAt
  have hg := (hf.contDiffAt (x := x + t • v)).hasDerivAt_gradient_comp hγ
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using
      hd.comp_hasDerivAt t hγ
  · simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm,
      Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator] using
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hg

/-- Global Loewner lower bound $\mu I \preceq \nabla^2 f(x)$ from $\mu$-strong convexity. -/
theorem FiniteSumProblem.mu_smul_one_le_hess (P : FiniteSumProblem ι n)
    (x : EuclideanSpace ℝ ι) : P.mu • (1 : Matrix ι ι ℝ) ≤ P.hess x := by
  have hsymmL : (P.mu • (1 : Matrix ι ι ℝ)).IsSymm := Matrix.isSymm_one.smul P.mu
  have hsymmR : (P.hess x).IsSymm := P.isSymm_hess x
  rw [Matrix.IsSymm.le_iff_dotProduct_mulVec hsymmL hsymmR]
  intro u
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hquad_nn : 0 ≤ v.ofLp ⬝ᵥ (P.hess x *ᵥ v.ofLp) - P.mu * ‖v‖ ^ 2 := by
    set φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ P.obj z - P.mu / 2 * ‖z‖ ^ 2
    have hφ_conv : ConvexOn ℝ Set.univ φ :=
      TauCeti.strongConvexOn_sub_half_norm_sq_convexOn P.obj_strongConvex
    have hφ_c2 : ContDiff ℝ 2 φ :=
      P.obj_contDiff.sub (contDiff_const.mul (contDiff_norm_sq ℝ))
    have hpsd := Optimization.posSemidef_hessianMat hφ_c2 hφ_conv x
    have hline : HasDerivAt (fun s : ℝ ↦ ⟪v, gradient φ (x + s • v)⟫_ℝ)
        (v.ofLp ⬝ᵥ (Optimization.hessianMat φ x *ᵥ v.ofLp)) 0 := by
      simpa using (hasDerivAt_comp_line_hess hφ_c2 x v 0).2
    have hline_f : HasDerivAt (fun s : ℝ ↦ ⟪v, P.grad (x + s • v)⟫_ℝ)
        (v.ofLp ⬝ᵥ (P.hess x *ᵥ v.ofLp)) 0 := by
      simp_rw [FiniteSumProblem.grad_def, FiniteSumProblem.hess_def]
      simpa only [zero_smul, add_zero] using (hasDerivAt_comp_line_hess P.obj_contDiff x v 0).2
    have hgrad_φ : ∀ z : EuclideanSpace ℝ ι, gradient φ z = P.grad z - P.mu • z := fun z ↦ by
      have hd : HasFDerivAt P.obj (innerSL ℝ (P.grad z)) z :=
        (P.obj_hasLipschitzGrad.hasFDerivAt z)
      have hfd := TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := P.mu) hd
      exact (toDual ℝ (EuclideanSpace ℝ ι)).injective (by
        rw [toDual_gradient, hfd.fderiv]; ext w; simp)
    have hfun : (fun s : ℝ ↦ ⟪v, gradient φ (x + s • v)⟫_ℝ) =
        fun s : ℝ ↦ ⟪v, P.grad (x + s • v)⟫_ℝ - (P.mu * ⟪v, x⟫_ℝ + P.mu * ‖v‖ ^ 2 * s) := by
      ext s
      rw [hgrad_φ, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hline_sub : HasDerivAt
        (fun s : ℝ ↦ ⟪v, P.grad (x + s • v)⟫_ℝ - (P.mu * ⟪v, x⟫_ℝ + P.mu * ‖v‖ ^ 2 * s))
        (v.ofLp ⬝ᵥ (P.hess x *ᵥ v.ofLp) - P.mu * ‖v‖ ^ 2) 0 := by
      refine hline_f.fun_sub ?_
      simpa only [id_eq, zero_add, mul_one] using
        (hasDerivAt_const (0 : ℝ) (P.mu * ⟪v, x⟫_ℝ)).fun_add
          ((hasDerivAt_id (0 : ℝ)).const_mul (P.mu * ‖v‖ ^ 2))
    rw [hfun] at hline
    have heq := hline.unique hline_sub
    have h0 := hpsd.dotProduct_mulVec_nonneg v.ofLp
    simp only [star_trivial] at h0
    linarith
  simpa only [v, WithLp.ofLp_toLp, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, ← norm_sq_eq_dotProduct, sub_nonneg] using hquad_nn

/-- Global Loewner upper bound $\nabla^2 f(x) \preceq \lambda I$ from $\lambda$-smoothness. -/
theorem FiniteSumProblem.hess_le_lam_smul_one (P : FiniteSumProblem ι n)
    (x : EuclideanSpace ℝ ι) : P.hess x ≤ P.lam • (1 : Matrix ι ι ℝ) := by
  have hsymmL : (P.hess x).IsSymm := P.isSymm_hess x
  have hsymmR : (P.lam • (1 : Matrix ι ι ℝ)).IsSymm := Matrix.isSymm_one.smul P.lam
  rw [Matrix.IsSymm.le_iff_dotProduct_mulVec hsymmL hsymmR]
  intro u
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hline := (hasDerivAt_comp_line_hess P.obj_contDiff x v 0).2
  have hslopes : ∀ t ∈ Set.Ioi (0 : ℝ),
      t⁻¹ * (⟪v, P.grad (x + t • v)⟫_ℝ - ⟪v, P.grad (x + (0 : ℝ) • v)⟫_ℝ) ≤ P.lam * ‖v‖ ^ 2 := by
    intro t (ht : 0 < t)
    simp only [zero_smul, add_zero, ← inner_sub_right]
    have hcs := real_inner_le_norm v (P.grad (x + t • v) - P.grad x)
    have hlip := P.obj_hasLipschitzGrad.lipschitz (x + t • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    have hmul : ⟪v, P.grad (x + t • v) - P.grad x⟫_ℝ ≤ t * (P.lam * ‖v‖ ^ 2) := by
      calc
        ⟪v, P.grad (x + t • v) - P.grad x⟫_ℝ
            ≤ ‖v‖ * ‖P.grad (x + t • v) - P.grad x‖ := hcs
        _ ≤ ‖v‖ * (P.lam * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hlip (norm_nonneg v)
        _ = t * (P.lam * ‖v‖ ^ 2) := by ring
    calc
      t⁻¹ * ⟪v, P.grad (x + t • v) - P.grad x⟫_ℝ
          ≤ t⁻¹ * (t * (P.lam * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.le)
      _ = P.lam * ‖v‖ ^ 2 := by field_simp [ht.ne']
  have hlim : v.ofLp ⬝ᵥ (P.hess x *ᵥ v.ofLp) ≤ P.lam * ‖v‖ ^ 2 := by
    have htend : Tendsto
        (fun t : ℝ ↦ t⁻¹ * (⟪v, P.grad (x + t • v)⟫_ℝ - ⟪v, P.grad (x + (0 : ℝ) • v)⟫_ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (v.ofLp ⬝ᵥ (P.hess x *ᵥ v.ofLp))) := by
      simp_rw [FiniteSumProblem.grad_def, FiniteSumProblem.hess_def]
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using hline.tendsto_slope_zero_right
    exact le_of_tendsto htend (eventually_mem_nhdsWithin.mono fun t ht ↦ hslopes t ht)
  simpa only [v, WithLp.ofLp_toLp, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, ← norm_sq_eq_dotProduct] using hlim

/-- Positive definiteness of `P.hess x` at every point `x`. -/
theorem FiniteSumProblem.posDef_hess (P : FiniteSumProblem ι n)
    (x : EuclideanSpace ℝ ι) : (P.hess x).PosDef := by
  have h := (Matrix.PosDef.one.smul P.hmu_pos).add_posSemidef
    (Matrix.le_iff.mp (P.mu_smul_one_le_hess x))
  simpa only [add_sub_cancel] using h

/-- Lower spectral bound `μ ‖v‖² ≤ ‖v‖_x²` for the local Mahalanobis norm. -/
theorem FiniteSumProblem.mu_mul_norm_sq_le_localNorm_sq (P : FiniteSumProblem ι n)
    (x v : EuclideanSpace ℝ ι) : P.mu * ‖v‖ ^ 2 ≤ P.localNorm x v ^ 2 := by
  rw [FiniteSumProblem.localNorm_def,
    Optimization.sq_hessianLocalNorm_of_posSemidef (P.posDef_hess x).posSemidef v]
  have hlo := Matrix.dotProduct_mulVec_le_of_loewner (P.mu_smul_one_le_hess x) v.ofLp
  rw [FiniteSumProblem.hess_def] at hlo
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    norm_sq_eq_dotProduct] using hlo

/-- Upper spectral bound `‖v‖_x² ≤ λ ‖v‖²` for the local Mahalanobis norm. -/
theorem FiniteSumProblem.localNorm_sq_le_lam_mul_norm_sq (P : FiniteSumProblem ι n)
    (x v : EuclideanSpace ℝ ι) : P.localNorm x v ^ 2 ≤ P.lam * ‖v‖ ^ 2 := by
  rw [FiniteSumProblem.localNorm_def,
    Optimization.sq_hessianLocalNorm_of_posSemidef (P.posDef_hess x).posSemidef v]
  have hlo := Matrix.dotProduct_mulVec_le_of_loewner (P.hess_le_lam_smul_one x) v.ofLp
  rw [FiniteSumProblem.hess_def] at hlo
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    norm_sq_eq_dotProduct] using hlo

/-- Norm comparison `‖v‖ ≤ ‖v‖_x / √μ`. -/
theorem FiniteSumProblem.norm_le_div_sqrt_mu_localNorm (P : FiniteSumProblem ι n)
    (x v : EuclideanSpace ℝ ι) : ‖v‖ ≤ P.localNorm x v / Real.sqrt P.mu := by
  refine (le_div_iff₀' (Real.sqrt_pos.mpr P.hmu_pos)).mpr ?_
  have hsq : (Real.sqrt P.mu * ‖v‖) ^ 2 ≤ P.localNorm x v ^ 2 := by
    rw [mul_pow, Real.sq_sqrt P.hmu_pos.le]
    exact P.mu_mul_norm_sq_le_localNorm_sq x v
  exact (sq_le_sq₀ (by positivity)
    (Optimization.hessianLocalNorm_nonneg P.obj x v)).mp hsq

/-- Norm comparison `‖v‖_x ≤ √λ ‖v‖`. -/
theorem FiniteSumProblem.localNorm_le_sqrt_lam_mul_norm (P : FiniteSumProblem ι n)
    (x v : EuclideanSpace ℝ ι) : P.localNorm x v ≤ Real.sqrt P.lam * ‖v‖ := by
  have hsq : P.localNorm x v ^ 2 ≤ (Real.sqrt P.lam * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt P.hlam_nn]
    exact P.localNorm_sq_le_lam_mul_norm_sq x v
  exact (sq_le_sq₀ (Optimization.hessianLocalNorm_nonneg P.obj x v) (by positivity)).mp hsq

/-- $f$ is strongly self-concordant with parameter $L / \mu^{3/2}$. -/
theorem FiniteSumProblem.isStronglySelfConcordant (P : FiniteSumProblem ι n) :
    Optimization.IsStronglySelfConcordant P.obj (P.L / P.mu ^ ((3 : ℝ) / 2)) := by
  have hlip : LipschitzWith ⟨P.L, P.hL_pos.le⟩ (TauCeti.hessianOperator P.obj) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact P.hessian_lip x y
  exact Optimization.isStronglySelfConcordant_of_stronglyConvex_lipschitzWith_hessianOperator
    (K := ⟨P.L, P.hL_pos.le⟩) P.hmu_pos
    (show 0 < ((⟨P.L, P.hL_pos.le⟩ : ℝ≥0) : ℝ) from P.hL_pos)
    P.obj_contDiff P.mu_smul_one_le_hess hlip

/-- Two-sided Hessian Loewner sandwich `(1 + r)⁻¹ ∇²f(x*) ≤ ∇²f(x) ≤ (1 + r) ∇²f(x*)` for
`x ∈ localNeighborhood P xStar r`. -/
theorem hess_loewner_of_mem_localNeighborhood (P : FiniteSumProblem ι n)
    {xStar x : EuclideanSpace ℝ ι} {r : ℝ} (hx : x ∈ localNeighborhood P xStar r) :
    (1 / (1 + r)) • P.hess xStar ≤ P.hess x ∧ P.hess x ≤ (1 + r) • P.hess xStar := by
  have hsc := P.isStronglySelfConcordant
  set M := P.L / P.mu ^ ((3 : ℝ) / 2)
  have hMr : M * P.localNorm xStar (x - xStar) < r := by
    rw [mem_localNeighborhood_iff] at hx
    have hMpos : 0 < M := div_pos P.hL_pos (Real.rpow_pos_of_pos P.hmu_pos _)
    calc
      M * P.localNorm xStar (x - xStar)
          < M * ((P.mu ^ ((3 : ℝ) / 2) / P.L) * r) := mul_lt_mul_of_pos_left hx hMpos
      _ = r := by
        dsimp [M]
        have h1 : P.L ≠ 0 := P.hL_pos.ne'
        have h2 : P.mu ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos P.hmu_pos _).ne'
        field_simp
  have hlow := hsc.hessianMat_lower xStar x
  have hupp := hsc.hessianMat_upper xStar x
  have hMr_le : 1 + M * P.localNorm xStar (x - xStar) ≤ 1 + r := by linarith
  have hinv_le : 1 / (1 + r) ≤ 1 / (1 + M * P.localNorm xStar (x - xStar)) := by
    refine one_div_le_one_div_of_le ?_ hMr_le
    have hMnn : 0 ≤ M := div_nonneg P.hL_pos.le (Real.rpow_pos_of_pos P.hmu_pos _).le
    have := Optimization.hessianLocalNorm_nonneg P.obj xStar (x - xStar)
    change 0 ≤ P.localNorm xStar (x - xStar) at this
    linarith [mul_nonneg hMnn this]
  have hpsd : (P.hess xStar).PosSemidef := (P.posDef_hess xStar).posSemidef
  refine ⟨?_, ?_⟩
  · have hscale : (1 / (1 + r)) • P.hess xStar ≤
        (1 / (1 + M * P.localNorm xStar (x - xStar))) • P.hess xStar := by
      rw [Matrix.le_iff, ← sub_smul]
      exact hpsd.smul (sub_nonneg.mpr hinv_le)
    exact hscale.trans hlow
  · have hscale : (1 + M * P.localNorm xStar (x - xStar)) • P.hess xStar ≤
        (1 + r) • P.hess xStar := by
      rw [Matrix.le_iff, ← sub_smul]
      exact hpsd.smul (sub_nonneg.mpr hMr_le)
    exact hupp.trans hscale

/-- Two-sided Loewner sandwich for `Optimization.averageHessianMat P.obj x y` when `x, y` lie
in `localNeighborhood P xStar r`. -/
theorem averageHessianMat_loewner_of_mem_localNeighborhood (P : FiniteSumProblem ι n)
    {xStar x y : EuclideanSpace ℝ ι} {r : ℝ}
    (hx : x ∈ localNeighborhood P xStar r) (hy : y ∈ localNeighborhood P xStar r) :
    (1 / (1 + r)) • P.hess xStar ≤ Optimization.averageHessianMat P.obj x y ∧
      Optimization.averageHessianMat P.obj x y ≤ (1 + r) • P.hess xStar := by
  have hcont_seg : ContinuousOn (fun t : ℝ ↦ P.hess (x + t • (y - x))) (uIcc 0 1) :=
    ((Optimization.continuous_hessianMat P.obj_contDiff).comp (by fun_prop)).continuousOn
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / (1 + r)) • P.hess xStar ≤ P.hess (x + t • (y - x)) ∧
        P.hess (x + t • (y - x)) ≤ (1 + r) • P.hess xStar := fun t ht ↦
    hess_loewner_of_mem_localNeighborhood P (mem_localNeighborhood_segment P xStar hx hy ht)
  have hlo := Matrix.intervalIntegral_mono_loewner (continuous_const.continuousOn) hcont_seg
    (fun t ht ↦ (hbound t ht).1)
  have hhi := Matrix.intervalIntegral_mono_loewner hcont_seg (continuous_const.continuousOn)
    (fun t ht ↦ (hbound t ht).2)
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Positive definiteness of the segment-averaged Hessian
`Optimization.averageHessianMat P.obj x y`. -/
theorem posDef_averageHessianMat (P : FiniteSumProblem ι n) (x y : EuclideanSpace ℝ ι) :
    (Optimization.averageHessianMat P.obj x y).PosDef := by
  have hcont : ContinuousOn (fun t : ℝ ↦ P.hess (x + t • (y - x))) (uIcc 0 1) :=
    ((Optimization.continuous_hessianMat P.obj_contDiff).comp (by fun_prop)).continuousOn
  exact Matrix.posDef_intervalIntegral hcont fun t _ ↦ P.posDef_hess _

/-- Positive definiteness of any `α`-approximate Hessian `Hhat`. -/
theorem isHessianApprox_posDef {P : FiniteSumProblem ι n} {alpha : ℝ}
    {x : EuclideanSpace ℝ ι} {Hhat : Matrix ι ι ℝ} (hH : IsHessianApprox P alpha x Hhat) :
    Hhat.PosDef := by
  have hpos_scale : ((1 / Real.sqrt alpha) • P.hess x).PosDef :=
    (P.posDef_hess x).smul (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith [hH.1])))
  have h := hpos_scale.add_posSemidef (Matrix.le_iff.mp hH.2.2.1)
  simpa only [add_sub_cancel] using h

/-- Spectral upper bound `Hhat⁻¹ ≤ (√α / μ) I` for an `α`-approximate Hessian `Hhat`. -/
theorem isHessianApprox_inv_le_sqrt_div_mu {P : FiniteSumProblem ι n} {alpha : ℝ}
    {x : EuclideanSpace ℝ ι} {Hhat : Matrix ι ι ℝ} (hH : IsHessianApprox P alpha x Hhat) :
    Hhat⁻¹ ≤ (Real.sqrt alpha / P.mu) • (1 : Matrix ι ι ℝ) := by
  have hα : 0 < alpha := by linarith [hH.1]
  have hsα : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr hα
  have hmu_sα : 0 < P.mu / Real.sqrt alpha := div_pos P.hmu_pos hsα
  have hlow : (P.mu / Real.sqrt alpha) • (1 : Matrix ι ι ℝ) ≤ Hhat := by
    have h1 := smul_le_smul_of_nonneg_left (P.mu_smul_one_le_hess x) (one_div_pos.mpr hsα).le
    rw [smul_smul, one_div_mul_eq_div] at h1
    exact h1.trans hH.2.2.1
  have hinv := Matrix.PosDef.inv_le_inv ((Matrix.PosDef.one).smul hmu_sα) hlow
  have h1_inv : ((P.mu / Real.sqrt alpha) • (1 : Matrix ι ι ℝ))⁻¹ =
      (Real.sqrt alpha / P.mu) • (1 : Matrix ι ι ℝ) := by
    let _ : Invertible (P.mu / Real.sqrt alpha) := invertibleOfNonzero hmu_sα.ne'
    rw [Matrix.inv_smul (1 : Matrix ι ι ℝ) (P.mu / Real.sqrt alpha) (by simp), inv_one,
      invOf_eq_inv, inv_div]
  rwa [h1_inv] at hinv

/-- Loewner sandwich for `Hhat` relative to `P.hess xStar` when `xtilde ∈ localNeighborhood`. -/
theorem isHessianApprox_sandwich_xStar {P : FiniteSumProblem ι n} {alpha r : ℝ}
    {xStar xtilde : EuclideanSpace ℝ ι} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat) (hx : xtilde ∈ localNeighborhood P xStar r) :
    (1 / (Real.sqrt alpha * (1 + r))) • P.hess xStar ≤ Hhat ∧
      Hhat ≤ (Real.sqrt alpha * (1 + r)) • P.hess xStar := by
  have hα : 0 < alpha := by linarith [hH.1]
  have hsα : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr hα
  obtain ⟨hlow, hupp⟩ := hess_loewner_of_mem_localNeighborhood P hx
  refine ⟨?_, ?_⟩
  · have h1 := smul_le_smul_of_nonneg_left hlow (one_div_pos.mpr hsα).le
    rw [smul_smul, div_mul_div_comm, one_mul] at h1
    exact h1.trans hH.2.2.1
  · have h1 := smul_le_smul_of_nonneg_left hupp hsα.le
    rw [smul_smul] at h1
    exact hH.2.2.2.trans h1

/-- Loewner sandwich for `Hhat⁻¹` relative to `(P.hess xStar)⁻¹` when `xtilde ∈ localNeighborhood`.
-/
theorem isHessianApprox_inv_sandwich_xStar {P : FiniteSumProblem ι n} {alpha r : ℝ}
    {xStar xtilde : EuclideanSpace ℝ ι} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat) (hx : xtilde ∈ localNeighborhood P xStar r) :
    (1 / (Real.sqrt alpha * (1 + r))) • (P.hess xStar)⁻¹ ≤ Hhat⁻¹ ∧
      Hhat⁻¹ ≤ (Real.sqrt alpha * (1 + r)) • (P.hess xStar)⁻¹ := by
  have hα : 0 < alpha := by linarith [hH.1]
  have hr_pos : 0 < r := by
    rw [mem_localNeighborhood_iff] at hx
    have hcoeff : 0 < P.mu ^ ((3 : ℝ) / 2) / P.L :=
      div_pos (Real.rpow_pos_of_pos P.hmu_pos _) P.hL_pos
    exact (mul_pos_iff_of_pos_left hcoeff).mp
      ((Optimization.hessianLocalNorm_nonneg P.obj xStar (xtilde - xStar)).trans_lt hx)
  have hpos_coeff : 0 < Real.sqrt alpha * (1 + r) := mul_pos (Real.sqrt_pos.mpr hα) (by linarith)
  obtain ⟨hlow, hupp⟩ := isHessianApprox_sandwich_xStar hH hx
  have hHstar := P.posDef_hess xStar
  have hHhat := isHessianApprox_posDef hH
  refine ⟨?_, ?_⟩
  · have hinv := Matrix.PosDef.inv_le_inv hHhat hupp
    have heq : ((Real.sqrt alpha * (1 + r)) • P.hess xStar)⁻¹ =
        (1 / (Real.sqrt alpha * (1 + r))) • (P.hess xStar)⁻¹ := by
      let _ : Invertible (Real.sqrt alpha * (1 + r)) := invertibleOfNonzero hpos_coeff.ne'
      rw [Matrix.inv_smul _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hHstar.isUnit), invOf_eq_inv,
        one_div]
    rwa [heq] at hinv
  · have hinv := Matrix.PosDef.inv_le_inv
      (hHstar.smul (one_div_pos.mpr hpos_coeff)) hlow
    have heq : ((1 / (Real.sqrt alpha * (1 + r))) • P.hess xStar)⁻¹ =
        (Real.sqrt alpha * (1 + r)) • (P.hess xStar)⁻¹ := by
      let _ : Invertible (1 / (Real.sqrt alpha * (1 + r))) :=
        invertibleOfNonzero (one_div_pos.mpr hpos_coeff).ne'
      rw [Matrix.inv_smul _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hHstar.isUnit), invOf_eq_inv,
        one_div, inv_inv]
    rwa [heq] at hinv

/-- Two-sided quadratic Bregman divergence bounds in `localNeighborhood P xStar r` using
the local Mahalanobis norm at `xStar`. -/
theorem bregman_bounds_localNeighborhood (P : FiniteSumProblem ι n)
    {xStar x y : EuclideanSpace ℝ ι} {r : ℝ}
    (hx : x ∈ localNeighborhood P xStar r) (hy : y ∈ localNeighborhood P xStar r) :
    (1 / 2 : ℝ) * (1 / (1 + r)) * P.localNorm xStar (y - x) ^ 2 ≤
        P.obj y - P.obj x - ⟪P.grad x, y - x⟫_ℝ ∧
      P.obj y - P.obj x - ⟪P.grad x, y - x⟫_ℝ ≤
        (1 / 2 : ℝ) * (1 + r) * P.localNorm xStar (y - x) ^ 2 := by
  set v := y - x
  set φ : ℝ → ℝ := fun t ↦ P.obj (x + t • v)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ ⟪P.grad (x + t • v), v⟫_ℝ t := by
    intro t _
    rw [FiniteSumProblem.grad_def]
    simpa only [real_inner_comm] using (hasDerivAt_comp_line_hess P.obj_contDiff x v t).1
  have hgrad_cont : Continuous (fun t : ℝ ↦ ⟪P.grad (x + t • v), v⟫_ℝ) := by
    refine Continuous.inner ?_ continuous_const
    exact P.obj_hasLipschitzGrad.continuous_grad.comp (by fun_prop)
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hgrad_cont.intervalIntegrable _ _)
  simp only [φ, zero_smul, add_zero, one_smul, show x + v = y by dsimp [v]; abel] at hftc
  have hdiff : P.obj y - P.obj x - ⟪P.grad x, v⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪P.grad (x + t • v) - P.grad x, v⟫_ℝ := by
    have hconst : ⟪P.grad x, v⟫_ℝ = ∫ _ in (0 : ℝ)..1, ⟪P.grad x, v⟫_ℝ := by simp
    rw [← hftc, hconst,
      ← intervalIntegral.integral_sub (hgrad_cont.intervalIntegrable _ _) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_sub_left]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t * ((1 / (1 + r)) * P.localNorm xStar v ^ 2) ≤ ⟪P.grad (x + t • v) - P.grad x, v⟫_ℝ ∧
        ⟪P.grad (x + t • v) - P.grad x, v⟫_ℝ ≤ t * ((1 + r) * P.localNorm xStar v ^ 2) := by
    intro t ht
    have hxt : x + t • v ∈ localNeighborhood P xStar r :=
      mem_localNeighborhood_segment P xStar hx hy ht
    obtain ⟨hlo, hhi⟩ := averageHessianMat_loewner_of_mem_localNeighborhood P hx hxt
    have hgrad_eq : (P.grad (x + t • v) - P.grad x).ofLp =
        Optimization.averageHessianMat P.obj x (x + t • v) *ᵥ (t • v).ofLp := by
      rw [FiniteSumProblem.grad_def, WithLp.ofLp_sub,
        Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec P.obj_contDiff x (x + t • v),
        ← FiniteSumProblem.grad_def, add_sub_cancel_left, add_sub_cancel_left]
    have hinner_eq : ⟪P.grad (x + t • v) - P.grad x, v⟫_ℝ =
        t * (v.ofLp ⬝ᵥ (Optimization.averageHessianMat P.obj x (x + t • v) *ᵥ v.ofLp)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hgrad_eq, WithLp.ofLp_smul,
        Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    rw [hinner_eq]
    have hv_lo := Matrix.dotProduct_mulVec_le_of_loewner hlo v.ofLp
    have hv_hi := Matrix.dotProduct_mulVec_le_of_loewner hhi v.ofLp
    have hnorm_sq : v.ofLp ⬝ᵥ (P.hess xStar *ᵥ v.ofLp) = P.localNorm xStar v ^ 2 :=
      (Optimization.sq_hessianLocalNorm_of_posSemidef (P.posDef_hess xStar).posSemidef v).symm
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq] at hv_lo hv_hi
    exact ⟨mul_le_mul_of_nonneg_left hv_lo ht.1, mul_le_mul_of_nonneg_left hv_hi ht.1⟩
  have hint_g :
      IntervalIntegrable (fun t : ℝ ↦ ⟪P.grad (x + t • v) - P.grad x, v⟫_ℝ) volume 0 1 :=
    (hgrad_cont.sub continuous_const |>.congr fun t ↦
      (inner_sub_left _ _ _).symm).intervalIntegrable _ _
  have hint_lo : IntervalIntegrable (fun t : ℝ ↦ t * ((1 / (1 + r)) * P.localNorm xStar v ^ 2))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_hi : IntervalIntegrable (fun t : ℝ ↦ t * ((1 + r) * P.localNorm xStar v ^ 2))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have h1 := intervalIntegral.integral_mono_on zero_le_one hint_lo hint_g fun t ht ↦ (hpt t ht).1
  have h2 := intervalIntegral.integral_mono_on zero_le_one hint_g hint_hi fun t ht ↦ (hpt t ht).2
  have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    have hftc_id := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id : Continuous (fun t : ℝ ↦ t)).intervalIntegrable 0 1)
    norm_num at hftc_id
    exact hftc_id
  rw [intervalIntegral.integral_mul_const, hid] at h1 h2
  rw [← hdiff] at h1 h2
  exact ⟨by linarith, by linarith⟩

end HessianAndNeighborhood

section AuxiliaryLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- Variance bound for the variance-reduced gradient $\bar{g}_t$ under uniform mini-batch
sampling over `Batch n b`. -/
theorem lemma1_variance_bound (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    {xStar xtilde xt : EuclideanSpace ℝ ι} {c eps0 eta : ℝ}
    (hc : 1 ≤ c) (heps : 0 ≤ eps0) (heta : 0 ≤ eta)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt : xt ∈ localNeighborhood P xStar (c * eps0 * eta)) :
    ∫ β : Batch n b, ‖svrgGrad P β xtilde xt - P.grad xt‖ ^ 2 ∂(uniformBatch n b) ≤
      (1 + c * eps0 * eta) * (P.lam / (b : ℝ)) * P.localNorm xStar (xtilde - xt) ^ 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hxtilde_c : xtilde ∈ localNeighborhood P xStar (c * eps0 * eta) := by
    rw [mem_localNeighborhood_iff] at hxtilde ⊢
    refine hxtilde.trans_le ?_
    have hcoeff : eps0 * eta ≤ c * eps0 * eta := by
      simpa [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hc (mul_nonneg heps heta)
    exact mul_le_mul_of_nonneg_left hcoeff
      (div_nonneg (Real.rpow_pos_of_pos P.hmu_pos _).le P.hL_pos.le)
  have hbreg : P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ ≤
      (1 / 2 : ℝ) * (1 + c * eps0 * eta) * P.localNorm xStar (xtilde - xt) ^ 2 :=
    (bregman_bounds_localNeighborhood P hxt hxtilde_c).2
  let Z : Fin b → Batch n b → EuclideanSpace ℝ ι :=
    fun j β ↦ (gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde) - (P.grad xt - P.grad xtilde)
  have hZ_indep : iIndepFun Z (uniformBatch n b) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin b ↦ uniformFin n)
      (X := fun _ i ↦ (gradient (P.ψ i) xt - gradient (P.ψ i) xtilde) - (P.grad xt - P.grad xtilde))
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have hZ_meas : ∀ j, AEMeasurable (Z j) (uniformBatch n b) := fun j ↦
    (measurable_of_finite (Z j)).aemeasurable
  have hZ_mean : ∀ j, ∫ β : Batch n b, Z j β ∂(uniformBatch n b) = 0 := fun j ↦ by
    have h1 := integral_uniformBatch_coord j
      (fun i ↦ gradient (P.ψ i) xt - gradient (P.ψ i) xtilde - (P.grad xt - P.grad xtilde))
    change ∫ β : Batch n b, Z j β ∂(uniformBatch n b) = _
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      smul_sub, smul_sub, ← P.grad_eq_avg xt, ← P.grad_eq_avg xtilde, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ P.n_pos.ne', one_smul, sub_self]
  have hZ_bound : ∀ j ∈ (Finset.univ : Finset (Fin b)),
      ∀ᵐ β ∂(uniformBatch n b), ‖Z j β‖ ≤ 2 * P.lam * ‖xt - xtilde‖ := by
    intro j _
    refine ae_of_all _ fun β ↦ ?_
    calc
      ‖Z j β‖ ≤ ‖gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde‖ +
          ‖P.grad xt - P.grad xtilde‖ := norm_sub_le _ _
      _ ≤ P.lam * ‖xt - xtilde‖ + P.lam * ‖xt - xtilde‖ :=
          add_le_add ((P.ψ_smooth (β j)).lipschitz xt xtilde)
            (P.obj_hasLipschitzGrad.lipschitz xt xtilde)
      _ = 2 * P.lam * ‖xt - xtilde‖ := by ring
  have hZ_sq : ∀ j : Fin b,
      ∫ β : Batch n b, ‖Z j β‖ ^ 2 ∂(uniformBatch n b) ≤
        2 * P.lam * (P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ) := fun j ↦ by
    set μg := P.grad xt - P.grad xtilde
    let D : Batch n b → EuclideanSpace ℝ ι :=
      fun β ↦ gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde
    have hD_mean : ∫ β, D β ∂(uniformBatch n b) = μg := by
      have h1 := integral_uniformBatch_coord j
        (fun i ↦ gradient (P.ψ i) xt - gradient (P.ψ i) xtilde)
      change ∫ β, D β ∂(uniformBatch n b) = _
      rw [h1, Finset.sum_sub_distrib, smul_sub, ← P.grad_eq_avg xt, ← P.grad_eq_avg xtilde]
    have hD_sub : ∫ β, ‖Z j β‖ ^ 2 ∂(uniformBatch n b) =
        ∫ β, ‖D β‖ ^ 2 ∂(uniformBatch n b) - ‖μg‖ ^ 2 := by
      have h_exp (β : Batch n b) : ‖Z j β‖ ^ 2 = ‖D β‖ ^ 2 - 2 * ⟪μg, D β⟫_ℝ + ‖μg‖ ^ 2 := by
        have h := norm_sub_sq_real (D β) μg
        rw [real_inner_comm] at h
        simpa [Z, D, μg] using h
      have hint_ip : ∫ β, ⟪μg, D β⟫_ℝ ∂(uniformBatch n b) = ‖μg‖ ^ 2 := by
        calc
          ∫ β, ⟪μg, D β⟫_ℝ ∂(uniformBatch n b)
              = ∫ β, (innerSL ℝ μg) (D β) ∂(uniformBatch n b) := by simp
          _ = (innerSL ℝ μg) (∫ β, D β ∂(uniformBatch n b)) :=
                (innerSL ℝ μg).integral_comp_comm Integrable.of_finite
          _ = ‖μg‖ ^ 2 := by simp [hD_mean]
      simp_rw [h_exp]
      rw [integral_add (f := fun β ↦ ‖D β‖ ^ 2 - 2 * ⟪μg, D β⟫_ℝ) (g := fun _ ↦ ‖μg‖ ^ 2)
          Integrable.of_finite Integrable.of_finite,
        integral_sub (f := fun β ↦ ‖D β‖ ^ 2) (g := fun β ↦ 2 * ⟪μg, D β⟫_ℝ)
          Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hint_ip]
      ring
    have hD_breg : ∀ i : Fin n, ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2 ≤
        2 * P.lam * (P.ψ i xtilde - P.ψ i xt - ⟪gradient (P.ψ i) xt, xtilde - xt⟫_ℝ) := by
      intro i
      have h := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman P.lam_pos (P.ψ_convex i)
        (P.ψ_smooth i).hasFDerivAt (P.ψ_smooth i).apply_le_add_inner_add_div_norm_sq xt xtilde
      rw [norm_sub_rev (gradient (P.ψ i) xtilde) (gradient (P.ψ i) xt)] at h
      have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two P.lam_pos.le)
      rw [show 2 * P.lam *
          (1 / (2 * P.lam) * ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2) =
          ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2 by
        field_simp [P.lam_pos.ne']] at hmul
      exact hmul
    have hD_int : ∫ β, ‖D β‖ ^ 2 ∂(uniformBatch n b) ≤
        2 * P.lam * (P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ) := by
      rw [integral_uniformBatch_coord j
        (fun i ↦ ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2)]
      calc
        (n : ℝ)⁻¹ • ∑ i : Fin n, ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                (2 * P.lam * (P.ψ i xtilde - P.ψ i xt - ⟪gradient (P.ψ i) xt, xtilde - xt⟫_ℝ)) := by
              rw [smul_eq_mul]
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hD_breg i)
                (inv_nonneg.mpr P.n_pos.le)
        _ = 2 * P.lam * (P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ) := by
              rw [← Finset.mul_sum, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
              congr 1
              simp only [Finset.sum_sub_distrib, ← sum_inner, FiniteSumProblem.obj_def,
                P.grad_eq_avg, real_inner_smul_left]
              ring
    linarith [sq_nonneg ‖μg‖]
  have hsum_eq : ∀ β : Batch n b,
      svrgGrad P β xtilde xt - P.grad xt = (b : ℝ)⁻¹ • ∑ j : Fin b, Z j β := fun β ↦ by
    rw [svrgGrad_def, batchGrad_def, batchGrad_def]
    have hcomb : (b : ℝ)⁻¹ • ∑ j : Fin b, gradient (P.ψ (β j)) xt -
        (b : ℝ)⁻¹ • ∑ j : Fin b, gradient (P.ψ (β j)) xtilde + P.grad xtilde - P.grad xt =
        (b : ℝ)⁻¹ • ∑ j : Fin b,
          ((gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde) -
            (P.grad xt - P.grad xtilde)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hb_pos.ne',
        one_smul]
      abel
    exact hcomb
  simp_rw [hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow]
  rw [integral_const_mul,
    PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_sq_eq hZ_indep hZ_meas
      (fun j _ ↦ hZ_mean j) hZ_bound]
  have hsum_sq : ∑ j : Fin b, ∫ β : Batch n b, ‖Z j β‖ ^ 2 ∂(uniformBatch n b) ≤
      (b : ℝ) * (2 * P.lam * (P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ)) := by
    calc
      ∑ j : Fin b, ∫ β : Batch n b, ‖Z j β‖ ^ 2 ∂(uniformBatch n b)
          ≤ ∑ _j : Fin b, (2 * P.lam * (P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ hZ_sq j
      _ = (b : ℝ) * (2 * P.lam * (P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ)) := by
          simp
  calc
    ((b : ℝ)⁻¹) ^ 2 * ∑ j : Fin b, ∫ β : Batch n b, ‖Z j β‖ ^ 2 ∂(uniformBatch n b)
        ≤ ((b : ℝ)⁻¹) ^ 2 *
            ((b : ℝ) * (2 * P.lam * (P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
    _ ≤ ((b : ℝ)⁻¹) ^ 2 *
          ((b : ℝ) * (2 * P.lam * ((1 / 2 : ℝ) * (1 + c * eps0 * eta) *
            P.localNorm xStar (xtilde - xt) ^ 2))) := by
          gcongr; exact mul_nonneg zero_le_two P.lam_pos.le
    _ = (1 + c * eps0 * eta) * (P.lam / (b : ℝ)) * P.localNorm xStar (xtilde - xt) ^ 2 := by
          field_simp [hb_pos.ne']

/-- Guaranteed error reduction for the approximate Newton step
$x_{\mathrm{AN}} = x_t - \eta \hat{H}^{-1} g_t$ in $\|\cdot\|_H$ when
$\tilde{x} \in \mathcal{U}_f'(\varepsilon_0 \eta)$ and
$x_t \in \mathcal{U}_f'(c \varepsilon_0 \eta)$. -/
theorem lemma2_approxNewton (P : FiniteSumProblem ι n) {xStar xtilde xt : EuclideanSpace ℝ ι}
    (hxStar : IsMinOn P.obj Set.univ xStar) {alpha c eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat) (hc : 1 ≤ c)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * c * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta : eta < 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt : xt ∈ localNeighborhood P xStar (c * eps0 * eta)) :
    P.localNorm xStar (approxNewtonStep P Hhat eta xt - xStar) ≤
      (1 - eta / (8 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) := by
  have hα : 1 ≤ alpha := hH.1
  have hsα : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
  have hsα_pos : 0 < Real.sqrt alpha := lt_of_lt_of_le zero_lt_one hsα
  have hr_pos : 0 < c * eps0 * eta := by
    rw [mem_localNeighborhood_iff] at hxt
    have hcoeff : 0 < P.mu ^ ((3 : ℝ) / 2) / P.L :=
      div_pos (Real.rpow_pos_of_pos P.hmu_pos _) P.hL_pos
    have hnn : 0 ≤ P.localNorm xStar (xt - xStar) :=
      Optimization.hessianLocalNorm_nonneg P.obj xStar (xt - xStar)
    exact (mul_pos_iff_of_pos_left hcoeff).mp (hnn.trans_lt hxt)
  have heta_pos : 0 < eta := by
    by_contra h
    have h0 : eta = 0 := le_antisymm (not_lt.mp h) heta0
    simp [h0] at hr_pos
  have hc_pos : 0 < c := by linarith
  have hceps_eta_lt : c * eps0 * eta < 1 / (32 * alpha) := by
    have h1 : c * eps0 < 1 / (8 * Real.sqrt alpha) := by
      have hlt := mul_lt_mul_of_pos_left heps hc_pos
      refine hlt.trans_eq ?_
      have hc0 : c ≠ 0 := hc_pos.ne'
      have hs0 : Real.sqrt alpha ≠ 0 := hsα_pos.ne'
      field_simp
    have h2 : c * eps0 * eta < (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha)) :=
      mul_lt_mul h1 heta.le heta_pos (by positivity)
    refine h2.trans_eq ?_
    have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt (by linarith)
    calc
      (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha))
          = 1 / (32 * (Real.sqrt alpha * Real.sqrt alpha)) := by ring
      _ = 1 / (32 * alpha) := by rw [hsq]
  have heps_eta_lt : eps0 * eta < 1 := by
    have h1 : eps0 * eta ≤ c * eps0 * eta := by
      nlinarith [mul_nonneg heps0 heta0]
    have h2 : 1 / (32 * alpha) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  set r := c * eps0 * eta
  have hr_lt_one : r < 1 := hceps_eta_lt.trans_le
    (div_le_one_of_le₀ (by linarith) (by positivity))
  set H := P.hess xStar
  set Gbar := Optimization.averageHessianMat P.obj xStar xt
  have hG_symm : Gbar.IsSymm := Optimization.isSymm_averageHessianMat P.obj_contDiff xStar xt
  have hG_pos : Gbar.PosDef := posDef_averageHessianMat P xStar xt
  have hG_loew := averageHessianMat_loewner_of_mem_localNeighborhood P
    (mem_localNeighborhood_self P xStar hr_pos) hxt
  have hH_pos : H.PosDef := P.posDef_hess xStar
  have hHhat_pos : Hhat.PosDef := isHessianApprox_posDef hH
  obtain ⟨hHhat_lo, hHhat_hi⟩ := isHessianApprox_sandwich_xStar hH hxtilde
  have hHhat_lo2 : (1 / (2 * Real.sqrt alpha)) • H ≤ Hhat := by
    have h1 : (1 / (2 * Real.sqrt alpha)) • H ≤
        (1 / (Real.sqrt alpha * (1 + eps0 * eta))) • H := by
      rw [Matrix.le_iff, ← sub_smul]
      refine hH_pos.posSemidef.smul (sub_nonneg.mpr ?_)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact h1.trans hHhat_lo
  have hHhat_hi2 : Hhat ≤ (2 * Real.sqrt alpha) • H := by
    have h1 : (Real.sqrt alpha * (1 + eps0 * eta)) • H ≤ (2 * Real.sqrt alpha) • H := by
      rw [Matrix.le_iff, ← sub_smul]
      exact hH_pos.posSemidef.smul (by nlinarith)
    exact hHhat_hi.trans h1
  have hG_to_H : (1 / (1 + r)) • Gbar ≤ H := by
    have h1 := smul_le_smul_of_nonneg_left hG_loew.2 (by positivity : 0 ≤ 1 / (1 + r))
    rwa [smul_smul, one_div_mul_cancel (by positivity : 1 + r ≠ 0), one_smul] at h1
  have hH_to_G : H ≤ (1 + r) • Gbar := by
    have h1 := smul_le_smul_of_nonneg_left hG_loew.1 (by positivity : 0 ≤ 1 + r)
    rwa [smul_smul, mul_one_div_cancel (by positivity : 1 + r ≠ 0), one_smul] at h1
  have hHhat_G_lo : (1 / (2 * Real.sqrt alpha * (1 + r))) • Gbar ≤ Hhat := by
    have h1 := smul_le_smul_of_nonneg_left hG_to_H (by positivity : 0 ≤ 1 / (2 * Real.sqrt alpha))
    rw [smul_smul, div_mul_div_comm, one_mul] at h1
    exact h1.trans hHhat_lo2
  have hHhat_G_hi : Hhat ≤ (2 * Real.sqrt alpha * (1 + r)) • Gbar := by
    have h1 := smul_le_smul_of_nonneg_left hH_to_G (by positivity : 0 ≤ 2 * Real.sqrt alpha)
    rw [smul_smul] at h1
    exact hHhat_hi2.trans h1
  have hKpos : 0 < 2 * Real.sqrt alpha * (1 + r) := by positivity
  have hHhat_inv_lo : (1 / (2 * Real.sqrt alpha * (1 + r))) • Gbar⁻¹ ≤ Hhat⁻¹ := by
    have hinv := Matrix.PosDef.inv_le_inv hHhat_pos hHhat_G_hi
    have heq : ((2 * Real.sqrt alpha * (1 + r)) • Gbar)⁻¹ =
        (1 / (2 * Real.sqrt alpha * (1 + r))) • Gbar⁻¹ := by
      let _ : Invertible (2 * Real.sqrt alpha * (1 + r)) := invertibleOfNonzero hKpos.ne'
      rw [Matrix.inv_smul _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hG_pos.isUnit), invOf_eq_inv,
        one_div]
    rwa [heq] at hinv
  have hHhat_inv_hi : Hhat⁻¹ ≤ (2 * Real.sqrt alpha * (1 + r)) • Gbar⁻¹ := by
    have hinv := Matrix.PosDef.inv_le_inv (hG_pos.smul (one_div_pos.mpr hKpos)) hHhat_G_lo
    have heq : ((1 / (2 * Real.sqrt alpha * (1 + r))) • Gbar)⁻¹ =
        (2 * Real.sqrt alpha * (1 + r)) • Gbar⁻¹ := by
      let _ : Invertible (1 / (2 * Real.sqrt alpha * (1 + r))) :=
        invertibleOfNonzero (one_div_pos.mpr hKpos).ne'
      rw [Matrix.inv_smul _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hG_pos.isUnit), invOf_eq_inv,
        one_div, inv_inv]
    rwa [heq] at hinv
  let S : Matrix ι ι ℝ := CFC.sqrt Gbar
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Gbar)
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian
  have hSS : S * S = Gbar := CFC.sqrt_mul_sqrt_self Gbar hG_pos.posSemidef.nonneg
  have hS_unit : IsUnit S.det := by
    have hG_unit : IsUnit Gbar.det := (Matrix.isUnit_iff_isUnit_det Gbar).mp hG_pos.isUnit
    rw [← hSS, Matrix.det_mul] at hG_unit
    exact isUnit_of_mul_isUnit_left hG_unit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hGinv : Gbar⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      Gbar * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by
        rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSSinv, Matrix.mul_one, hSSinv]
  have hSGS : S * Gbar⁻¹ * S = 1 := by
    calc
      S * Gbar⁻¹ * S = (S * S⁻¹) * (S⁻¹ * S) := by
        rw [hGinv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSSinv, hSinvS, Matrix.mul_one]
  have hconj_lo := Matrix.transpose_mul_mul_le_of_le hHhat_inv_lo S
  have hconj_hi := Matrix.transpose_mul_mul_le_of_le hHhat_inv_hi S
  rw [hS_symm.eq, Matrix.mul_smul, Matrix.smul_mul, hSGS] at hconj_lo hconj_hi
  have hscaled_lo := smul_le_smul_of_nonneg_left hconj_lo heta0
  have hscaled_hi := smul_le_smul_of_nonneg_left hconj_hi heta0
  rw [smul_smul, mul_one_div] at hscaled_lo
  rw [smul_smul] at hscaled_hi
  set MG : Matrix ι ι ℝ := 1 - eta • (S * Hhat⁻¹ * S)
  have hHhat_inv_symm : Hhat⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hHhat_pos.inv.isHermitian
  have hMG_symm : MG.IsSymm := by
    refine Matrix.isSymm_one.sub ?_
    rw [Matrix.IsSymm]
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, hS_symm.eq, hHhat_inv_symm.eq,
      Matrix.mul_assoc]
  set a : ℝ := 1 - eta * (2 * Real.sqrt alpha * (1 + r))
  set b : ℝ := 1 - eta / (2 * Real.sqrt alpha * (1 + r))
  have ha_le : a • (1 : Matrix ι ι ℝ) ≤ MG := by
    rw [sub_smul, one_smul]
    exact sub_le_sub_left hscaled_hi 1
  have hb_le : MG ≤ b • (1 : Matrix ι ι ℝ) := by
    rw [sub_smul, one_smul]
    exact sub_le_sub_left hscaled_lo 1
  have ha_nn : 0 ≤ a := by
    have h1 : eta * (2 * Real.sqrt alpha * (1 + r)) < 1 := by
      have hηb : eta * (2 * Real.sqrt alpha) < 1 / 2 := by
        have := mul_lt_mul_of_pos_right heta (by positivity : 0 < 2 * Real.sqrt alpha)
        refine this.trans_eq ?_
        have hs0 : Real.sqrt alpha ≠ 0 := hsα_pos.ne'
        field_simp; norm_num
      nlinarith
    linarith
  have ha_le_b : a ≤ b := by
    have hK_ge : (1 : ℝ) ≤ 2 * Real.sqrt alpha * (1 + r) := by nlinarith
    have h1 : eta / (2 * Real.sqrt alpha * (1 + r)) ≤ eta * (2 * Real.sqrt alpha * (1 + r)) := by
      rw [div_le_iff₀ hKpos, mul_assoc]
      exact le_mul_of_one_le_right heta0 (by nlinarith)
    linarith
  have hb_le_bound : b ≤ 1 - eta / (4 * Real.sqrt alpha) := by
    have h1 : eta / (4 * Real.sqrt alpha) ≤ eta / (2 * Real.sqrt alpha * (1 + r)) := by
      refine div_le_div_of_nonneg_left heta0 (by positivity) ?_
      nlinarith
    linarith
  have hb_nn : 0 ≤ b := ha_nn.trans ha_le_b
  have hmax_le : max |a| |b| ≤ 1 - eta / (4 * Real.sqrt alpha) := by
    rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn, max_eq_right ha_le_b]
    exact hb_le_bound
  have hsand := Matrix.PosDef.mul_inv_mul_le Matrix.PosDef.one hMG_symm ha_le hb_le
  rw [inv_one, Matrix.mul_one] at hsand
  have hMG_sq : MG * MG ≤ (1 - eta / (4 * Real.sqrt alpha)) ^ 2 • (1 : Matrix ι ι ℝ) := by
    refine hsand.trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    refine Matrix.PosSemidef.one.smul (sub_nonneg.mpr ?_)
    have hmax_nn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg hmax_nn, abs_of_nonneg (ha_nn.trans (ha_le_b.trans hb_le_bound))]
      exact hmax_le)
  set Δt := xt - xStar
  set ΔAN := approxNewtonStep P Hhat eta xt - xStar
  have hgrad_xStar : P.grad xStar = 0 := P.obj_hasLipschitzGrad.grad_eq_zero_of_isMin hxStar
  have hgrad_xt : (P.grad xt).ofLp = Gbar *ᵥ Δt.ofLp := by
    rw [FiniteSumProblem.grad_def, Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec
      P.obj_contDiff xStar xt, ← FiniteSumProblem.grad_def, hgrad_xStar, WithLp.ofLp_zero, zero_add]
  have hΔAN_vec : S *ᵥ ΔAN.ofLp = MG *ᵥ (S *ᵥ Δt.ofLp) := by
    have hsub : ΔAN.ofLp = Δt.ofLp - eta • (Hhat⁻¹ *ᵥ (Gbar *ᵥ Δt.ofLp)) := by
      simp only [ΔAN, approxNewtonStep_def, Δt, WithLp.ofLp_sub, WithLp.ofLp_smul, hgrad_xt]
      abel
    rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hSS, ← Matrix.mulVec_mulVec Δt.ofLp S S,
      Matrix.mulVec_mulVec (S *ᵥ Δt.ofLp) Hhat⁻¹ S,
      Matrix.mulVec_mulVec (S *ᵥ Δt.ofLp) S (Hhat⁻¹ * S)]
    simp only [MG, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mul_assoc]
  have hquad_Gbar : ΔAN.ofLp ⬝ᵥ (Gbar *ᵥ ΔAN.ofLp) ≤
      (1 - eta / (4 * Real.sqrt alpha)) ^ 2 * (Δt.ofLp ⬝ᵥ (Gbar *ᵥ Δt.ofLp)) := by
    set v := S *ᵥ Δt.ofLp
    have hL : ΔAN.ofLp ⬝ᵥ (Gbar *ᵥ ΔAN.ofLp) = v ⬝ᵥ ((MG * MG) *ᵥ v) := by
      have h1 : ΔAN.ofLp ⬝ᵥ (Gbar *ᵥ ΔAN.ofLp) = (S *ᵥ ΔAN.ofLp) ⬝ᵥ (S *ᵥ ΔAN.ofLp) := by
        have h2 : ΔAN.ofLp ⬝ᵥ (Gbar *ᵥ ΔAN.ofLp) = ΔAN.ofLp ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ ΔAN.ofLp)) := by
          rw [hS_symm.eq, Matrix.mulVec_mulVec, hSS]
        rw [h2, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      have h3 : (MG *ᵥ v) ⬝ᵥ (MG *ᵥ v) = v ⬝ᵥ ((MG * MG) *ᵥ v) := by
        have h4 : v ⬝ᵥ ((MG * MG) *ᵥ v) = v ⬝ᵥ (MGᵀ *ᵥ (MG *ᵥ v)) := by
          rw [hMG_symm.eq, Matrix.mulVec_mulVec v MG MG]
        rw [h4, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      rw [h1, hΔAN_vec, h3]
    have hR : Δt.ofLp ⬝ᵥ (Gbar *ᵥ Δt.ofLp) = v ⬝ᵥ v := by
      have h1 : Δt.ofLp ⬝ᵥ (Gbar *ᵥ Δt.ofLp) = Δt.ofLp ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ Δt.ofLp)) := by
        rw [hS_symm.eq, Matrix.mulVec_mulVec, hSS]
      rw [h1, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    rw [hL, hR]
    have hlo := Matrix.dotProduct_mulVec_le_of_loewner hMG_sq v
    simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using hlo
  have hquad_H_AN : ΔAN.ofLp ⬝ᵥ (H *ᵥ ΔAN.ofLp) ≤
      (1 + r) * (ΔAN.ofLp ⬝ᵥ (Gbar *ᵥ ΔAN.ofLp)) := by
    have hlo := Matrix.dotProduct_mulVec_le_of_loewner hH_to_G ΔAN.ofLp
    simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hlo
  have hquad_H_t : Δt.ofLp ⬝ᵥ (Gbar *ᵥ Δt.ofLp) ≤ (1 + r) * (Δt.ofLp ⬝ᵥ (H *ᵥ Δt.ofLp)) := by
    have hlo := Matrix.dotProduct_mulVec_le_of_loewner hG_loew.2 Δt.ofLp
    simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hlo
  have hquad_H : ΔAN.ofLp ⬝ᵥ (H *ᵥ ΔAN.ofLp) ≤
      ((1 + r) * (1 - eta / (4 * Real.sqrt alpha))) ^ 2 * (Δt.ofLp ⬝ᵥ (H *ᵥ Δt.ofLp)) := by
    calc
      ΔAN.ofLp ⬝ᵥ (H *ᵥ ΔAN.ofLp) ≤ (1 + r) * (ΔAN.ofLp ⬝ᵥ (Gbar *ᵥ ΔAN.ofLp)) := hquad_H_AN
      _ ≤ (1 + r) * ((1 - eta / (4 * Real.sqrt alpha)) ^ 2 *
            (Δt.ofLp ⬝ᵥ (Gbar *ᵥ Δt.ofLp))) :=
          mul_le_mul_of_nonneg_left hquad_Gbar (by linarith [hr_pos])
      _ ≤ (1 + r) * ((1 - eta / (4 * Real.sqrt alpha)) ^ 2 *
            ((1 + r) * (Δt.ofLp ⬝ᵥ (H *ᵥ Δt.ofLp)))) := by
          gcongr
      _ = ((1 + r) * (1 - eta / (4 * Real.sqrt alpha))) ^ 2 * (Δt.ofLp ⬝ᵥ (H *ᵥ Δt.ofLp)) := by
          ring
  have hrate : (1 + r) * (1 - eta / (4 * Real.sqrt alpha)) ≤ 1 - eta / (8 * Real.sqrt alpha) := by
    have hr_bound : r ≤ eta / (8 * Real.sqrt alpha) := by
      have h1 : c * eps0 ≤ 1 / (8 * Real.sqrt alpha) := by
        have hle := mul_le_mul_of_nonneg_left heps.le hc_pos.le
        refine hle.trans_eq ?_
        have hc0 : c ≠ 0 := hc_pos.ne'
        have hs0 : Real.sqrt alpha ≠ 0 := hsα_pos.ne'
        field_simp
      calc
        r = (c * eps0) * eta := rfl
        _ ≤ (1 / (8 * Real.sqrt alpha)) * eta := mul_le_mul_of_nonneg_right h1 heta0
        _ = eta / (8 * Real.sqrt alpha) := by ring
    have hη_nn : 0 ≤ r * (eta / (4 * Real.sqrt alpha)) :=
      mul_nonneg hr_pos.le (by positivity)
    calc
      (1 + r) * (1 - eta / (4 * Real.sqrt alpha))
          = 1 - eta / (4 * Real.sqrt alpha) + r - r * (eta / (4 * Real.sqrt alpha)) := by ring
      _ ≤ 1 - eta / (4 * Real.sqrt alpha) + eta / (8 * Real.sqrt alpha) - 0 := by linarith
      _ = 1 - eta / (8 * Real.sqrt alpha) := by ring
  have hnorm_sq : P.localNorm xStar ΔAN ^ 2 ≤
      ((1 - eta / (8 * Real.sqrt alpha)) * P.localNorm xStar Δt) ^ 2 := by
    rw [mul_pow, FiniteSumProblem.localNorm_def, Optimization.sq_hessianLocalNorm_of_posSemidef
      (P.posDef_hess xStar).posSemidef ΔAN, FiniteSumProblem.localNorm_def,
      Optimization.sq_hessianLocalNorm_of_posSemidef (P.posDef_hess xStar).posSemidef Δt]
    change ΔAN.ofLp ⬝ᵥ (H *ᵥ ΔAN.ofLp) ≤
      (1 - eta / (8 * Real.sqrt alpha)) ^ 2 * (Δt.ofLp ⬝ᵥ (H *ᵥ Δt.ofLp))
    refine hquad_H.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have hprod_nn : 0 ≤ (1 + r) * (1 - eta / (4 * Real.sqrt alpha)) :=
        mul_nonneg (by linarith [hr_pos]) (ha_nn.trans (ha_le_b.trans hb_le_bound))
      have hrhs_nn : 0 ≤ 1 - eta / (8 * Real.sqrt alpha) := hprod_nn.trans hrate
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hprod_nn, abs_of_nonneg hrhs_nn]; exact hrate)
    · simpa only [star_trivial] using (P.posDef_hess xStar).posSemidef.dotProduct_mulVec_nonneg _
  have hrhs_nn : 0 ≤ 1 - eta / (8 * Real.sqrt alpha) := by
    have hη_le : eta ≤ 1 / 4 := heta.le.trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have hden_ge : (8 : ℝ) ≤ 8 * Real.sqrt alpha := by linarith
    have h1 : eta / (8 * Real.sqrt alpha) ≤ 1 / 32 := by
      have hdiv := div_le_div₀ (by norm_num) hη_le (by norm_num) hden_ge
      linarith
    linarith
  exact (sq_le_sq₀ (Optimization.hessianLocalNorm_nonneg P.obj xStar ΔAN)
    (mul_nonneg hrhs_nn (Optimization.hessianLocalNorm_nonneg P.obj xStar Δt))).mp hnorm_sq

private lemma sqrt_two_lt_seventeen_div_twelve : Real.sqrt 2 < (17 : ℝ) / 12 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma lemma3_grad_noise_tail_exp_bound (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    {xStar xtilde xt : EuclideanSpace ℝ ι} {alpha c eps0 eta delta c_exp : ℝ}
    (hα : 1 ≤ alpha) (hc : 1 ≤ c)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * c * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt : xt ∈ localNeighborhood P xStar (c * eps0 * eta))
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hc_exp1 : c_exp ≤ 1) :
    let bound :=
      (if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then 16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))
        else 4 * Real.sqrt (P.lam / (b : ℝ))) *
        Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
    (uniformBatch n b).real {β : Batch n b | bound < ‖P.grad xt - svrgGrad P β xtilde xt‖} ≤
      Real.exp (-(2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) + c_exp / 2)) := by
  intro bound
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsα : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
  have hceps_eta : c * eps0 * eta < 1 := by
    have h2 : eta ≤ 1 / 4 := heta.trans (div_le_div_of_nonneg_left zero_le_one
      (by positivity) (by nlinarith))
    have h3 : c * eps0 < 1 / 8 := by
      have hlt := mul_lt_mul_of_pos_left heps (by linarith : 0 < c)
      refine hlt.trans_le ?_
      have hc0 : c ≠ 0 := by linarith
      have hs0 : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
      calc
        c * (1 / (8 * c * Real.sqrt alpha)) = 1 / (8 * Real.sqrt alpha) := by field_simp
        _ ≤ 1 / 8 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hc_eps0_nn : 0 ≤ c * eps0 := mul_nonneg (by linarith : 0 ≤ c) heps0
    nlinarith
  set d := P.localNorm xStar (xt - xtilde)
  have hd_nn : 0 ≤ d := Optimization.hessianLocalNorm_nonneg P.obj xStar (xt - xtilde)
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · have hdiff0 : xt - xtilde = 0 :=
      (Optimization.hessianLocalNorm_eq_zero_iff (P.posDef_hess xStar) (xt - xtilde)).mp hd0.symm
    have hxeq : xt = xtilde := sub_eq_zero.mp hdiff0
    have hempty : {β : Batch n b | bound < ‖P.grad xt - svrgGrad P β xtilde xt‖} = ∅ := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hgrad0 : svrgGrad P β xtilde xt = P.grad xt := by
        simp [svrgGrad_self, hxeq]
      have hzero : P.localNorm xStar (xt - xtilde) = 0 := hd0.symm
      have hb0 : bound = 0 := by
        dsimp [bound]
        split_ifs <;> simp [hzero]
      rw [hgrad0, sub_self, norm_zero, hb0]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hxtilde_c : xtilde ∈ localNeighborhood P xStar (c * eps0 * eta) := by
      rw [mem_localNeighborhood_iff] at hxtilde ⊢
      refine hxtilde.trans_le ?_
      have hcoeff : eps0 * eta ≤ c * eps0 * eta := by
        nlinarith [mul_nonneg heps0 heta0]
      exact mul_le_mul_of_nonneg_left hcoeff
        (div_nonneg (Real.rpow_pos_of_pos P.hmu_pos _).le P.hL_pos.le)
    have hbreg : P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ ≤
        (1 / 2 : ℝ) * (1 + c * eps0 * eta) * d ^ 2 := by
      have h := (bregman_bounds_localNeighborhood P hxt hxtilde_c).2
      rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_sub_comm] at h
      exact h
    have hbreg2 : P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ ≤ d ^ 2 := by
      have h1 : (1 / 2 : ℝ) * (1 + c * eps0 * eta) ≤ 1 := by linarith
      nlinarith [sq_nonneg d]
    let Z : Fin b → Batch n b → EuclideanSpace ℝ ι :=
      fun j β ↦
        (gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde) - (P.grad xt - P.grad xtilde)
    have hZ_indep : iIndepFun Z (uniformBatch n b) :=
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin b ↦ uniformFin n)
        (X := fun _ i ↦
          (gradient (P.ψ i) xt - gradient (P.ψ i) xtilde) - (P.grad xt - P.grad xtilde))
        (fun _ ↦ (measurable_of_finite _).aemeasurable)
    have hZ_meas : ∀ j, AEMeasurable (Z j) (uniformBatch n b) := fun j ↦
      (measurable_of_finite (Z j)).aemeasurable
    have hZ_mean : ∀ j, ∫ β : Batch n b, Z j β ∂(uniformBatch n b) = 0 := fun j ↦ by
      have h1 := integral_uniformBatch_coord j
        (fun i ↦ gradient (P.ψ i) xt - gradient (P.ψ i) xtilde - (P.grad xt - P.grad xtilde))
      change ∫ β : Batch n b, Z j β ∂(uniformBatch n b) = _
      rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        smul_sub, smul_sub, ← P.grad_eq_avg xt, ← P.grad_eq_avg xtilde, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ P.n_pos.ne', one_smul, sub_self]
    set U : ℝ := 2 * Real.sqrt (P.kappa * P.lam) * d
    set σ₀ : ℝ := Real.sqrt (2 * P.lam) * d
    have hU_eq : 2 * P.lam * (d / Real.sqrt P.mu) = U := by
      have h1 : P.lam / Real.sqrt P.mu = Real.sqrt (P.kappa * P.lam) := by
        rw [FiniteSumProblem.kappa_def]
        have hsq : Real.sqrt (P.lam / P.mu * P.lam) = P.lam / Real.sqrt P.mu := by
          rw [show P.lam / P.mu * P.lam = P.lam ^ 2 / P.mu by ring, Real.sqrt_div (sq_nonneg _),
            Real.sqrt_sq P.lam_pos.le]
        exact hsq.symm
      calc
        2 * P.lam * (d / Real.sqrt P.mu) = 2 * (P.lam / Real.sqrt P.mu) * d := by ring
        _ = U := by rw [h1]
    have hZ_bound : ∀ j ∈ (Finset.univ : Finset (Fin b)),
        ∀ᵐ β ∂(uniformBatch n b), ‖Z j β‖ ≤ U := fun j _ ↦ by
      refine ae_of_all _ fun β ↦ ?_
      have hlip : ‖Z j β‖ ≤ 2 * P.lam * ‖xt - xtilde‖ := by
        calc
          ‖Z j β‖ ≤ ‖gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde‖ +
              ‖P.grad xt - P.grad xtilde‖ := norm_sub_le _ _
          _ ≤ P.lam * ‖xt - xtilde‖ + P.lam * ‖xt - xtilde‖ :=
              add_le_add ((P.ψ_smooth (β j)).lipschitz xt xtilde)
                (P.obj_hasLipschitzGrad.lipschitz xt xtilde)
          _ = 2 * P.lam * ‖xt - xtilde‖ := by ring
      have hdist := P.norm_le_div_sqrt_mu_localNorm xStar (xt - xtilde)
      have hmul := mul_le_mul_of_nonneg_left hdist (mul_nonneg zero_le_two P.lam_pos.le)
      exact hlip.trans (hmul.trans_eq hU_eq)
    have hZ_sq : ∀ j ∈ (Finset.univ : Finset (Fin b)),
        ∫ β : Batch n b, ‖Z j β‖ ^ 2 ∂(uniformBatch n b) ≤ σ₀ ^ 2 := fun j _ ↦ by
      set μg := P.grad xt - P.grad xtilde
      let D : Batch n b → EuclideanSpace ℝ ι :=
        fun β ↦ gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde
      have hD_mean : ∫ β, D β ∂(uniformBatch n b) = μg := by
        have h1 := integral_uniformBatch_coord j
          (fun i ↦ gradient (P.ψ i) xt - gradient (P.ψ i) xtilde)
        change ∫ β, D β ∂(uniformBatch n b) = _
        rw [h1, Finset.sum_sub_distrib, smul_sub, ← P.grad_eq_avg xt, ← P.grad_eq_avg xtilde]
      have hD_sub : ∫ β, ‖Z j β‖ ^ 2 ∂(uniformBatch n b) =
          ∫ β, ‖D β‖ ^ 2 ∂(uniformBatch n b) - ‖μg‖ ^ 2 := by
        have h_exp (β : Batch n b) : ‖Z j β‖ ^ 2 = ‖D β‖ ^ 2 - 2 * ⟪μg, D β⟫_ℝ + ‖μg‖ ^ 2 := by
          have h := norm_sub_sq_real (D β) μg
          rw [real_inner_comm] at h
          simpa [Z, D, μg] using h
        have hint_ip : ∫ β, ⟪μg, D β⟫_ℝ ∂(uniformBatch n b) = ‖μg‖ ^ 2 := by
          calc
            ∫ β, ⟪μg, D β⟫_ℝ ∂(uniformBatch n b)
                = ∫ β, (innerSL ℝ μg) (D β) ∂(uniformBatch n b) := by simp
            _ = (innerSL ℝ μg) (∫ β, D β ∂(uniformBatch n b)) :=
                  (innerSL ℝ μg).integral_comp_comm Integrable.of_finite
            _ = ‖μg‖ ^ 2 := by simp [hD_mean]
        simp_rw [h_exp]
        rw [integral_add (f := fun β ↦ ‖D β‖ ^ 2 - 2 * ⟪μg, D β⟫_ℝ) (g := fun _ ↦ ‖μg‖ ^ 2)
            Integrable.of_finite Integrable.of_finite,
          integral_sub (f := fun β ↦ ‖D β‖ ^ 2) (g := fun β ↦ 2 * ⟪μg, D β⟫_ℝ)
            Integrable.of_finite Integrable.of_finite,
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hint_ip]
        ring
      have hD_breg : ∀ i : Fin n, ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2 ≤
          2 * P.lam * (P.ψ i xtilde - P.ψ i xt - ⟪gradient (P.ψ i) xt, xtilde - xt⟫_ℝ) := by
        intro i
        have h := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman P.lam_pos (P.ψ_convex i)
          (P.ψ_smooth i).hasFDerivAt (P.ψ_smooth i).apply_le_add_inner_add_div_norm_sq xt xtilde
        rw [norm_sub_rev (gradient (P.ψ i) xtilde) (gradient (P.ψ i) xt)] at h
        have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two P.lam_pos.le)
        rw [show 2 * P.lam *
            (1 / (2 * P.lam) * ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2) =
            ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2 by
          field_simp [P.lam_pos.ne']] at hmul
        exact hmul
      have hD_int : ∫ β, ‖D β‖ ^ 2 ∂(uniformBatch n b) ≤
          2 * P.lam * (P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ) := by
        rw [integral_uniformBatch_coord j
          (fun i ↦ ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2)]
        calc
          (n : ℝ)⁻¹ • ∑ i : Fin n, ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                  (2 * P.lam *
                    (P.ψ i xtilde - P.ψ i xt - ⟪gradient (P.ψ i) xt, xtilde - xt⟫_ℝ)) := by
                rw [smul_eq_mul]
                exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hD_breg i)
                  (inv_nonneg.mpr P.n_pos.le)
          _ = 2 * P.lam * (P.obj xtilde - P.obj xt - ⟪P.grad xt, xtilde - xt⟫_ℝ) := by
                rw [← Finset.mul_sum, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
                congr 1
                simp only [Finset.sum_sub_distrib, ← sum_inner, FiniteSumProblem.obj_def,
                  P.grad_eq_avg, real_inner_smul_left]
                ring
      have h2lam_nn : 0 ≤ 2 * P.lam := mul_nonneg zero_le_two P.lam_pos.le
      have hσ_sq : σ₀ ^ 2 = 2 * P.lam * d ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h2lam_nn]
      linarith [sq_nonneg ‖μg‖, mul_le_mul_of_nonneg_left hbreg2 h2lam_nn]
    set V : ℝ := ((Finset.univ : Finset (Fin b)).card : ℝ) * σ₀ ^ 2
    have hV_eq : V = 2 * (b : ℝ) * P.lam * d ^ 2 := by
      simp only [V, σ₀, Finset.card_univ, Fintype.card_fin]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two P.lam_pos.le)]
      ring
    have hV_pos : 0 < V := by
      rw [hV_eq]
      exact mul_pos (mul_pos (mul_pos zero_lt_two hb_pos) P.lam_pos) (sq_pos_of_pos hd_pos)
    have hsum_eq : ∀ β : Batch n b,
        P.grad xt - svrgGrad P β xtilde xt = -((b : ℝ)⁻¹ • ∑ j : Fin b, Z j β) := fun β ↦ by
      rw [svrgGrad_def, batchGrad_def, batchGrad_def]
      have hcomb : (b : ℝ)⁻¹ • ∑ j : Fin b, gradient (P.ψ (β j)) xt -
          (b : ℝ)⁻¹ • ∑ j : Fin b, gradient (P.ψ (β j)) xtilde + P.grad xtilde - P.grad xt =
          (b : ℝ)⁻¹ • ∑ j : Fin b,
            ((gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde) -
              (P.grad xt - P.grad xtilde)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hb_pos.ne',
          one_smul]
        abel
      rw [← hcomb]; abel
    set L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    set u : ℝ := (b : ℝ) * bound - Real.sqrt V
    have hU_nn : 0 ≤ U := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hd_nn
    have hu_nn_and_exp : 0 ≤ u ∧ (4 * L + 1) * (V + U * u / 3) ≤ u ^ 2 := by
      by_cases hcase : (b : ℝ) < (8 / 9 : ℝ) * P.kappa
      · have hbound_eq : bound = (16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))) * L * d := by
          dsimp [bound, L, d]
          simp only [hcase, ↓reduceIte]
        have hbbound_eq : (b : ℝ) * bound = (8 / 3 : ℝ) * L * U := by
          rw [hbound_eq]; dsimp [U]; field_simp [hb_pos.ne']; ring
        have hV_le : V ≤ (4 / 9 : ℝ) * U ^ 2 := by
          rw [hV_eq]; dsimp [U]
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos P.kappa_pos P.lam_pos).le]
          have hlam_d : 0 ≤ P.lam * d ^ 2 := mul_nonneg P.lam_pos.le (sq_nonneg d)
          have hκ_mul : (2 : ℝ) * (b : ℝ) ≤ (16 / 9 : ℝ) * P.kappa := by linarith
          calc
            2 * (b : ℝ) * P.lam * d ^ 2 = (2 * (b : ℝ)) * (P.lam * d ^ 2) := by ring
            _ ≤ ((16 / 9 : ℝ) * P.kappa) * (P.lam * d ^ 2) :=
                mul_le_mul_of_nonneg_right hκ_mul hlam_d
            _ = 4 / 9 * (2 ^ 2 * (P.kappa * P.lam) * d ^ 2) := by ring
        have hsqrtV_le : Real.sqrt V ≤ (2 / 3 : ℝ) * U := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          linarith [show ((2 / 3 : ℝ) * U) ^ 2 = (4 / 9 : ℝ) * U ^ 2 by ring]
        have hu_ge : ((8 * L - 2) / 3) * U ≤ u := by
          dsimp [u]; rw [hbbound_eq]; linarith
        have hu_nn : 0 ≤ u := le_trans (mul_nonneg (by linarith) hU_nn) hu_ge
        refine ⟨hu_nn, ?_⟩
        have hu1 : ((4 * L - 3) / 3) * U ≤ u - ((4 * L + 1) / 3) * U := by linarith
        have h4L3_nn : 0 ≤ (4 * L - 3) / 3 := by linarith
        have hmul_u : (((8 * L - 2) / 3) * U) * (((4 * L - 3) / 3) * U) ≤
            u * (u - ((4 * L + 1) / 3) * U) :=
          mul_le_mul hu_ge hu1 (mul_nonneg h4L3_nn hU_nn) hu_nn
        have hLHS_le : (4 * L + 1) * V ≤ ((16 * L + 4) / 9) * U ^ 2 := by
          have := mul_le_mul_of_nonneg_left hV_le (by linarith : 0 ≤ 4 * L + 1)
          linarith
        have hpoly_diff : 0 ≤ ((32 * L ^ 2 - 48 * L + 2) / 9) * U ^ 2 := by
          have hL4 : 0 ≤ (16 * L) * (2 * L - 3) + 2 := by
            have h1 : 0 ≤ 16 * L := by linarith
            have h2 : 0 ≤ 2 * L - 3 := by linarith
            linarith [mul_nonneg h1 h2]
          have hcoeff : 0 ≤ (32 * L ^ 2 - 48 * L + 2) / 9 := by linarith
          exact mul_nonneg hcoeff (sq_nonneg U)
        have hid_lhs :
            (((8 * L - 2) / 3) * U) * (((4 * L - 3) / 3) * U) - ((16 * L + 4) / 9) * U ^ 2 =
              ((32 * L ^ 2 - 48 * L + 2) / 9) * U ^ 2 := by ring
        linarith
      · have hcase_ge : (8 / 9 : ℝ) * P.kappa ≤ (b : ℝ) := not_lt.mp hcase
        have hlam_pos : 0 < P.lam := P.lam_pos
        have hbound_eq : bound = 4 * Real.sqrt (P.lam / (b : ℝ)) * L * d := by
          dsimp [bound, L, d]
          simp only [hcase, ↓reduceIte]
        have hsqrtV_eq : Real.sqrt V = Real.sqrt 2 * Real.sqrt ((b : ℝ) * P.lam) * d := by
          rw [hV_eq, show 2 * (b : ℝ) * P.lam * d ^ 2 = (2 * ((b : ℝ) * P.lam)) * d ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hd_nn]
        have hsq_b : (b : ℝ) * Real.sqrt (P.lam / (b : ℝ)) = Real.sqrt ((b : ℝ) * P.lam) := by
          have h_eq : Real.sqrt ((b : ℝ) * P.lam) = (b : ℝ) * Real.sqrt (P.lam / (b : ℝ)) := by
            refine (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg hb_pos.le hlam_pos.le)
              (mul_nonneg hb_pos.le (Real.sqrt_nonneg _))).mpr ?_
            calc
              (b : ℝ) * P.lam = (b : ℝ) ^ 2 * (P.lam / (b : ℝ)) := by field_simp [hb_pos.ne']
              _ = (b : ℝ) ^ 2 * (Real.sqrt (P.lam / (b : ℝ))) ^ 2 := by
                    rw [Real.sq_sqrt (div_nonneg hlam_pos.le hb_pos.le)]
              _ = ((b : ℝ) * Real.sqrt (P.lam / (b : ℝ))) *
                    ((b : ℝ) * Real.sqrt (P.lam / (b : ℝ))) := by ring
          exact h_eq.symm
        have hbbound_eq : (b : ℝ) * bound = 4 * Real.sqrt ((b : ℝ) * P.lam) * L * d := by
          rw [hbound_eq]
          calc
            (b : ℝ) * (4 * Real.sqrt (P.lam / (b : ℝ)) * L * d)
                = 4 * ((b : ℝ) * Real.sqrt (P.lam / (b : ℝ))) * L * d := by ring
            _ = 4 * Real.sqrt ((b : ℝ) * P.lam) * L * d := by rw [hsq_b]
        have hU_le_sqrtV : U ≤ (3 / 2 : ℝ) * Real.sqrt V := by
          have hκ_le : P.kappa * P.lam ≤ (9 / 8 : ℝ) * ((b : ℝ) * P.lam) := by
            have h1 : P.kappa ≤ (9 / 8 : ℝ) * (b : ℝ) := by linarith
            exact (mul_le_mul_of_nonneg_right h1 hlam_pos.le).trans_eq (mul_assoc _ _ _)
          have hs_le : Real.sqrt (P.kappa * P.lam) ≤
              (3 / (2 * Real.sqrt 2)) * Real.sqrt ((b : ℝ) * P.lam) := by
            refine (Real.sqrt_le_sqrt hκ_le).trans_eq ?_
            rw [Real.sqrt_mul (by norm_num),
              show (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 by
                rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
              Real.sqrt_sq (by positivity)]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have h2_coeff : 2 * (3 / (2 * Real.sqrt 2)) = (3 / 2 : ℝ) * Real.sqrt 2 := by
            have h2s2_ne : 2 * Real.sqrt 2 ≠ 0 := by positivity
            rw [mul_div_assoc', div_eq_iff h2s2_ne]
            calc
              (2 : ℝ) * 3 = 3 * 2 := by ring
              _ = 3 * (Real.sqrt 2 * Real.sqrt 2) := by rw [hsq2]
              _ = (3 / 2 : ℝ) * Real.sqrt 2 * (2 * Real.sqrt 2) := by ring
          calc
            U = 2 * Real.sqrt (P.kappa * P.lam) * d := rfl
            _ ≤ 2 * ((3 / (2 * Real.sqrt 2)) * Real.sqrt ((b : ℝ) * P.lam)) * d := by
                have hd0 : 0 ≤ d := hd_nn
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num)) hd0
            _ = (3 / 2 : ℝ) * (Real.sqrt 2 * Real.sqrt ((b : ℝ) * P.lam) * d) := by
                rw [← mul_assoc 2, h2_coeff]; ring
            _ = (3 / 2 : ℝ) * Real.sqrt V := by rw [← hsqrtV_eq]
        have hu_eq : u = (2 * Real.sqrt 2 * L - 1) * Real.sqrt V := by
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          dsimp [u]
          rw [hbbound_eq, hsqrtV_eq]
          have heq4 : (4 : ℝ) = 2 * (Real.sqrt 2 * Real.sqrt 2) := by rw [hsq2]; norm_num
          rw [heq4]
          ring
        have hs2_lt : Real.sqrt 2 < (17 : ℝ) / 12 := sqrt_two_lt_seventeen_div_twelve
        have hs2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hu_nn : 0 ≤ u := by
          rw [hu_eq]
          have h2sL_ge : (2 : ℝ) * 4 ≤ 2 * Real.sqrt 2 * L :=
            mul_le_mul (by linarith) hlog (by norm_num) (by linarith)
          exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        refine ⟨hu_nn, ?_⟩
        have hU_third : U * u / 3 ≤ Real.sqrt V * u / 2 := by
          have h1 : U / 3 ≤ Real.sqrt V / 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hu_nn
          simpa only [div_mul_eq_mul_div] using h2
        have hpoly : (4 * L + 1) * (V + Real.sqrt V * u / 2) ≤ u ^ 2 := by
          rw [hu_eq]
          set s2 : ℝ := Real.sqrt 2
          set sv : ℝ := Real.sqrt V
          have hV_sq : sv ^ 2 = V := Real.sq_sqrt hV_pos.le
          have hsq2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hcoeff : 0 ≤ (8 - 4 * s2) * L ^ 2 - (5 * s2 + 2) * L + 1 / 2 := by
            have hA : (7 / 3 : ℝ) ≤ 8 - 4 * s2 := by linarith
            have hB : (7 / 3 : ℝ) * 4 ≤ (8 - 4 * s2) * L :=
              mul_le_mul hA hlog (by norm_num) (by linarith)
            have hlin : 0 ≤ (8 - 4 * s2) * L - (5 * s2 + 2) := by linarith
            have hmul := mul_nonneg hlin (by linarith : 0 ≤ L)
            linarith [show ((8 - 4 * s2) * L - (5 * s2 + 2)) * L + 1 / 2 =
              (8 - 4 * s2) * L ^ 2 - (5 * s2 + 2) * L + 1 / 2 by ring]
          have hid : ((2 * s2 * L - 1) * sv) ^ 2 -
              (4 * L + 1) * (V + sv * ((2 * s2 * L - 1) * sv) / 2) =
              ((8 - 4 * s2) * L ^ 2 - (5 * s2 + 2) * L + 1 / 2) * V := by
            calc
              ((2 * s2 * L - 1) * sv) ^ 2 -
                  (4 * L + 1) * (V + sv * ((2 * s2 * L - 1) * sv) / 2)
                  = (4 * s2 ^ 2 * L ^ 2 - 4 * s2 * L + 1) * sv ^ 2 -
                      (4 * L + 1) * V - (2 * L + 1 / 2) * (2 * s2 * L - 1) * sv ^ 2 := by ring
              _ = (4 * 2 * L ^ 2 - 4 * s2 * L + 1) * V - (4 * L + 1) * V -
                      (2 * L + 1 / 2) * (2 * s2 * L - 1) * V := by rw [hV_sq, hsq2]
              _ = ((8 - 4 * s2) * L ^ 2 - (5 * s2 + 2) * L + 1 / 2) * V := by ring
          linarith [mul_nonneg hcoeff hV_pos.le]
        have h1 : (4 * L + 1) * (V + U * u / 3) ≤ (4 * L + 1) * (V + Real.sqrt V * u / 2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hU_third) (by linarith)
        exact h1.trans hpoly
    have hVU_nn : 0 ≤ V + U * u / 3 :=
      add_nonneg hV_pos.le (div_nonneg (mul_nonneg hU_nn hu_nn_and_exp.1) (by norm_num))
    have hD_pos : 0 < 2 * (V + U * u / 3) :=
      mul_pos zero_lt_two (add_pos_of_pos_of_nonneg hV_pos
        (div_nonneg (mul_nonneg hU_nn hu_nn_and_exp.1) (by norm_num)))
    have hcexp_le : (4 * L + c_exp) * (V + U * u / 3) ≤ u ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith) hVU_nn).trans hu_nn_and_exp.2
    have hexp_le : Real.exp (-(u ^ 2) / (2 * (V + U * u / 3))) ≤
        Real.exp (-(2 * L + c_exp / 2)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le, le_div_iff₀ hD_pos]
      calc
        -(-(2 * L + c_exp / 2)) * (2 * (V + U * u / 3)) =
            (4 * L + c_exp) * (V + U * u / 3) := by ring
        _ ≤ u ^ 2 := hcexp_le
    have hset_sub : {β : Batch n b | bound < ‖P.grad xt - svrgGrad P β xtilde xt‖} ⊆
        {β : Batch n b | Real.sqrt V + u ≤ ‖∑ j : Fin b, Z j β‖} := by
      intro β hβ
      simp only [Set.mem_ofPred_eq] at hβ ⊢
      rw [hsum_eq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
        lt_inv_mul_iff₀ hb_pos] at hβ
      dsimp [u]
      linarith
    have hbern :=
      PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein
        hZ_indep hZ_meas (fun j _ ↦ hZ_mean j) hZ_bound hZ_sq hV_pos hu_nn_and_exp.1
    exact (measureReal_mono hset_sub).trans (hbern.trans hexp_le)

private lemma exp_neg_two_mul_log_le (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    {delta : ℝ} (hδ0 : 0 < delta) (hδ1 : delta ≤ 1) :
    Real.exp (-(2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)))) ≤
      delta * ((b : ℝ) / (n : ℝ)) ^ 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  set L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
  have hratio_pos : 0 < (n : ℝ) / ((b : ℝ) * delta) := div_pos P.n_pos (mul_pos hb_pos hδ0)
  have heq : Real.exp (-(2 * L)) = (((b : ℝ) * delta) / (n : ℝ)) ^ 2 := by
    rw [show -(2 * L) = (-2 : ℝ) * L by ring, mul_comm, Real.exp_mul, Real.exp_log hratio_pos,
      Real.rpow_neg hratio_pos.le, Real.rpow_two, ← inv_pow, inv_div]
  rw [heq]
  have hsq : delta ^ 2 ≤ delta := by nlinarith
  calc
    ((b : ℝ) * delta / (n : ℝ)) ^ 2 = delta ^ 2 * ((b : ℝ) / (n : ℝ)) ^ 2 := by ring
    _ ≤ delta * ((b : ℝ) / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- High-probability tail bound on the mini-batch SVRG gradient noise when `0 < δ ≤ 1` and
`4 ≤ Real.log (n / (b * δ))` (via Pinelis–Gross vector Bernstein concentration). -/
theorem lemma3_grad_noise_tail (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    {xStar xtilde xt : EuclideanSpace ℝ ι} {alpha c eps0 eta delta : ℝ}
    (hα : 1 ≤ alpha) (hc : 1 ≤ c)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * c * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt : xt ∈ localNeighborhood P xStar (c * eps0 * eta))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta))) :
    let bound :=
      if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then
        (16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))) *
          Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
      else
        4 * Real.sqrt (P.lam / (b : ℝ)) *
          Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
    (uniformBatch n b).real {β : Batch n b | bound < ‖P.grad xt - svrgGrad P β xtilde xt‖} ≤
      delta * ((b : ℝ) / (n : ℝ)) ^ 2 := by
  intro bound
  have h1 := lemma3_grad_noise_tail_exp_bound P hb hα hc heps0 heps heta0 heta hxtilde hxt
    hlog zero_le_one
  simp only [zero_div, add_zero, ite_mul] at h1
  exact h1.trans (exp_neg_two_mul_log_le P hb hδ0 hδ1)

/-- Tighter `(5 / 8) * δ * (b / n)^2` high-probability tail bound on mini-batch SVRG gradient noise
using the exact same vector Bernstein threshold when `0 < δ ≤ 1` and `4 ≤ Real.log (n / (b * δ))`.
-/
theorem lemma3_grad_noise_tail_five_eighths (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    {xStar xtilde xt : EuclideanSpace ℝ ι} {alpha c eps0 eta delta : ℝ}
    (hα : 1 ≤ alpha) (hc : 1 ≤ c)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * c * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt : xt ∈ localNeighborhood P xStar (c * eps0 * eta))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta))) :
    let bound :=
      (if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then 16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))
        else 4 * Real.sqrt (P.lam / (b : ℝ))) *
        Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
    (uniformBatch n b).real {β : Batch n b | bound < ‖P.grad xt - svrgGrad P β xtilde xt‖} ≤
      (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ^ 2 := by
  intro bound
  have h1 := lemma3_grad_noise_tail_exp_bound P hb hα hc heps0 heps heta0 heta hxtilde hxt
    hlog le_rfl
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 5 / 8 := by
    have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
      have hsum : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 8 / 3 := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      exact hsum ▸ hs
    have hsq : ((8 : ℝ) / 5) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 := by
      have he : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        ring_nf
      rw [he]
      linarith
    have hge : (8 / 5 : ℝ) ≤ Real.exp (1 / 2 : ℝ) :=
      ((sq_le_sq₀ (by norm_num) (Real.exp_pos _).le).mp hsq.le)
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hge |>.trans_eq (by norm_num)
  have hsplit : Real.exp (-(2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) + 1 / 2)) =
      Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)))) := by
    rw [neg_add, Real.exp_add, mul_comm]
  rw [hsplit] at h1
  have hprod := mul_le_mul hexp_half (exp_neg_two_mul_log_le P hb hδ0 hδ1) (Real.exp_pos _).le
    (by norm_num)
  exact h1.trans (hprod.trans_eq (by ring))

/-- High-probability bound on `‖g_t - \bar{g}_t‖` holding with probability at least
`1 - δ (b / n)^2` when `0 < δ ≤ 1` and `4 ≤ Real.log (n / (b * δ))`. -/
theorem lemma3_grad_noise (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    {xStar xtilde xt : EuclideanSpace ℝ ι} {alpha c eps0 eta delta : ℝ}
    (hα : 1 ≤ alpha) (hc : 1 ≤ c)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * c * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt : xt ∈ localNeighborhood P xStar (c * eps0 * eta))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta))) :
    let bound :=
      if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then
        (16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))) *
          Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
      else
        4 * Real.sqrt (P.lam / (b : ℝ)) *
          Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
    1 - delta * ((b : ℝ) / (n : ℝ)) ^ 2 ≤
      (uniformBatch n b).real
        {β : Batch n b | ‖P.grad xt - svrgGrad P β xtilde xt‖ ≤ bound} := by
  intro bound
  have htail := lemma3_grad_noise_tail P hb hα hc heps0 heps heta0 heta hxtilde hxt hδ0 hδ1 hlog
  have hcompl : {β : Batch n b | ‖P.grad xt - svrgGrad P β xtilde xt‖ ≤ bound} =
      ({β : Batch n b | bound < ‖P.grad xt - svrgGrad P β xtilde xt‖})ᶜ := by
    ext β
    simp [not_lt]
  rw [hcompl, measureReal_compl (MeasurableSet.of_discrete), probReal_univ]
  linarith

/-- Mean-value bound $\|\hat{H}^{-1} g_t\|_H \le 2 \sqrt{\alpha} \|\Delta_t\|_H$ when `c ≥ 1`,
`0 ≤ ε₀ < 1 / (8 c √α)`, `0 ≤ η ≤ 1 / (4 √α)`, $\tilde{x} \in \mathcal{U}_f'(\varepsilon_0
\eta)$, and $x_t \in \mathcal{U}_f'(c \varepsilon_0 \eta)$. -/
theorem lemma4_mvt (P : FiniteSumProblem ι n) {xStar xtilde xt : EuclideanSpace ℝ ι}
    (hxStar : IsMinOn P.obj Set.univ xStar) {alpha c eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat) (hc : 1 ≤ c)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * c * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt : xt ∈ localNeighborhood P xStar (c * eps0 * eta)) :
    P.localNorm xStar (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) ≤
      2 * Real.sqrt alpha * P.localNorm xStar (xt - xStar) := by
  have hα : 1 ≤ alpha := hH.1
  have hsα : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
  have hceps_eta : c * eps0 * eta ≤ 1 / 32 := by
    have h1 : c * eps0 ≤ 1 / (8 * Real.sqrt alpha) := by
      have hle := mul_le_mul_of_nonneg_left heps.le (by linarith : 0 ≤ c)
      refine hle.trans_eq ?_
      have hc0 : c ≠ 0 := by linarith
      have hs0 : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
      field_simp
    have h2 : (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha)) ≤ 1 / 32 := by
      have hsq : 32 ≤ (8 * Real.sqrt alpha) * (4 * Real.sqrt alpha) := by nlinarith
      rw [div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by norm_num) hsq
    exact (mul_le_mul h1 heta heta0 (by positivity)).trans h2
  have heps_eta : eps0 * eta ≤ 1 / 32 := by nlinarith
  set H := P.hess xStar
  set Gbar := Optimization.averageHessianMat P.obj xStar xt
  have hH_pos : H.PosDef := P.posDef_hess xStar
  have hHhat_pos : Hhat.PosDef := isHessianApprox_posDef hH
  have hG_symm : Gbar.IsSymm := Optimization.isSymm_averageHessianMat P.obj_contDiff xStar xt
  obtain ⟨hHhat_inv_lo, hHhat_inv_hi⟩ := isHessianApprox_inv_sandwich_xStar hH hxtilde
  obtain ⟨hG_lo, hG_hi⟩ := averageHessianMat_loewner_of_mem_localNeighborhood P
    (mem_localNeighborhood_self P xStar (by
      rw [mem_localNeighborhood_iff] at hxt
      have hcoeff : 0 < P.mu ^ ((3 : ℝ) / 2) / P.L :=
        div_pos (Real.rpow_pos_of_pos P.hmu_pos _) P.hL_pos
      exact (mul_pos_iff_of_pos_left hcoeff).mp
        ((Optimization.hessianLocalNorm_nonneg P.obj xStar (xt - xStar)).trans_lt hxt))) hxt
  have hHhat_inv_pos_zero : (0 : ℝ) • H⁻¹ ≤ Hhat⁻¹ := by
    rw [zero_smul, Matrix.le_iff, sub_zero]
    exact hHhat_pos.inv.posSemidef
  have hHhat_inv_symm : Hhat⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hHhat_pos.inv.isHermitian
  have hsand1 := Matrix.PosDef.mul_inv_mul_le hH_pos.inv hHhat_inv_symm
    hHhat_inv_pos_zero hHhat_inv_hi
  rw [Matrix.nonsing_inv_nonsing_inv H
    ((Matrix.isUnit_iff_isUnit_det H).mp hH_pos.isUnit)] at hsand1
  have hsand1' : Hhat⁻¹ * H * Hhat⁻¹ ≤ (Real.sqrt alpha * (1 + eps0 * eta)) ^ 2 • H⁻¹ := by
    refine hsand1.trans_eq ?_
    rw [abs_zero, abs_of_nonneg (by positivity), max_eq_right (by positivity)]
  have hconj1 := Matrix.transpose_mul_mul_le_of_le hsand1' Gbar
  rw [hG_symm.eq, Matrix.mul_smul, Matrix.smul_mul] at hconj1
  have hG_lo0 : (0 : ℝ) • H ≤ Gbar := by
    rw [zero_smul, Matrix.le_iff, sub_zero]
    exact (posDef_averageHessianMat P xStar xt).posSemidef
  have hsand2 := Matrix.PosDef.mul_inv_mul_le hH_pos hG_symm hG_lo0 hG_hi
  have hsand2' : Gbar * H⁻¹ * Gbar ≤ (1 + c * eps0 * eta) ^ 2 • H := by
    refine hsand2.trans_eq ?_
    rw [abs_zero, abs_of_nonneg (by positivity), max_eq_right (by positivity)]
  have hprod_le : (1 + eps0 * eta) * (1 + c * eps0 * eta) ≤ 2 := by
    have h1 : 0 ≤ eps0 * eta := mul_nonneg heps0 heta0
    have h2 : 0 ≤ c * eps0 * eta := mul_nonneg (mul_nonneg (by linarith) heps0) heta0
    nlinarith
  have hcomb : Gbar * Hhat⁻¹ * H * Hhat⁻¹ * Gbar ≤ (2 * Real.sqrt alpha) ^ 2 • H := by
    have h1 : Gbar * Hhat⁻¹ * H * Hhat⁻¹ * Gbar = Gbar * (Hhat⁻¹ * H * Hhat⁻¹) * Gbar := by
      simp only [Matrix.mul_assoc]
    rw [h1]
    refine hconj1.trans ?_
    have h2 := smul_le_smul_of_nonneg_left hsand2'
      (sq_nonneg (Real.sqrt alpha * (1 + eps0 * eta)))
    rw [smul_smul] at h2
    refine h2.trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    refine hH_pos.posSemidef.smul (sub_nonneg.mpr ?_)
    have heq : (Real.sqrt alpha * (1 + eps0 * eta)) ^ 2 * (1 + c * eps0 * eta) ^ 2 =
        (Real.sqrt alpha * ((1 + eps0 * eta) * (1 + c * eps0 * eta))) ^ 2 := by ring
    rw [heq]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith [hsα])
  set Δt := xt - xStar
  set w : EuclideanSpace ℝ ι := WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)
  have hgrad_xStar : P.grad xStar = 0 := P.obj_hasLipschitzGrad.grad_eq_zero_of_isMin hxStar
  have hgrad_xt : (P.grad xt).ofLp = Gbar *ᵥ Δt.ofLp := by
    rw [FiniteSumProblem.grad_def, Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec
      P.obj_contDiff xStar xt, ← FiniteSumProblem.grad_def, hgrad_xStar, WithLp.ofLp_zero, zero_add]
  have hquad_eq : w.ofLp ⬝ᵥ (H *ᵥ w.ofLp) =
      Δt.ofLp ⬝ᵥ ((Gbar * Hhat⁻¹ * H * Hhat⁻¹ * Gbar) *ᵥ Δt.ofLp) := by
    have hw_vec : w.ofLp = (Hhat⁻¹ * Gbar) *ᵥ Δt.ofLp := by
      rw [WithLp.ofLp_toLp, hgrad_xt, Matrix.mulVec_mulVec]
    have hT : (Hhat⁻¹ * Gbar)ᵀ = Gbar * Hhat⁻¹ := by
      rw [Matrix.transpose_mul, hG_symm.eq, hHhat_inv_symm.eq]
    symm
    calc
      Δt.ofLp ⬝ᵥ ((Gbar * Hhat⁻¹ * H * Hhat⁻¹ * Gbar) *ᵥ Δt.ofLp)
          = Δt.ofLp ⬝ᵥ ((Hhat⁻¹ * Gbar)ᵀ *ᵥ (H *ᵥ w.ofLp)) := by
            rw [hT, hw_vec]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (H *ᵥ w.ofLp) ⬝ᵥ ((Hhat⁻¹ * Gbar) *ᵥ Δt.ofLp) :=
            Matrix.dotProduct_transpose_mulVec _ _ _
      _ = w.ofLp ⬝ᵥ (H *ᵥ w.ofLp) := by rw [← hw_vec, dotProduct_comm]
  have hlo := Matrix.dotProduct_mulVec_le_of_loewner hcomb Δt.ofLp
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hlo
  have hnorm_sq : P.localNorm xStar w ^ 2 ≤ (2 * Real.sqrt alpha * P.localNorm xStar Δt) ^ 2 := by
    rw [mul_pow, FiniteSumProblem.localNorm_def, Optimization.sq_hessianLocalNorm_of_posSemidef
      hH_pos.posSemidef w, FiniteSumProblem.localNorm_def,
      Optimization.sq_hessianLocalNorm_of_posSemidef hH_pos.posSemidef Δt]
    change w.ofLp ⬝ᵥ (H *ᵥ w.ofLp) ≤ (2 * Real.sqrt alpha) ^ 2 * (Δt.ofLp ⬝ᵥ (H *ᵥ Δt.ofLp))
    rw [hquad_eq]
    exact hlo
  exact (sq_le_sq₀ (Optimization.hessianLocalNorm_nonneg P.obj xStar w)
    (mul_nonneg (by positivity) (Optimization.hessianLocalNorm_nonneg P.obj xStar Δt))).mp hnorm_sq

end AuxiliaryLemmas

end Papers.arxiv_2404_14758

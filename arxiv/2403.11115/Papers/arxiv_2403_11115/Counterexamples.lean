module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongxia Wang, Yeming Xu, Ziyuan Guo,
   Huanshui Zhang, "Superlinear Optimization Algorithms", arXiv:2403.11115,
   https://arxiv.org/abs/2403.11115. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11115.AlgorithmI
public import Papers.arxiv_2403_11115.AlgorithmII

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counterexamples and Multivariable Witnesses for Sections III.B–C

This module formalizes concrete counterexamples certifying the Section III.B and Section III.C
discrepancies of `arXiv:2403.11115`, together with a multivariable non-quadratic Q-superlinear
convergence witness for Algorithm II:
1. **Algorithm II unguarded one-step contraction (`\label{thmmain}`, `\eqref{conrate3}`)**:
   `exists_algIIStep_gt_spectralRadius_mul` constructs a 1D $C^2$ strictly convex objective with
   $H(0) = 1 > 0$, $M = 1 > 0$, and $\rho(I - M H(0)) = 0 < 1$ whose step at $x_0 = 1$ has
   $\|x_1 - 0\| = 1 > 0 = \rho(I - M H(0)) \|x_0 - 0\|$.
2. **Algorithm II multivariable witness**: `exists_fin_two_algIIIter_qSuperlinear_witness`
   instantiates `exists_ball_algIIIter_qSuperlinear` and `exists_ball_algIIInvIter_qSuperlinear`
   on a non-quadratic $C^2$ objective on `EuclideanSpace ℝ (Fin 2)`.
3. **Algorithm III rank-$\le 1$ gradient-difference defect (`\eqref{diaite}`–`\eqref{bargk}`)**:
   `backwardGradDiff_rank_le_one`, `backwardGradDiff_det_eq_zero`, and
   `exists_algIII_posDef_hessian_det_backwardGradDiff_zero` prove that for $n \ge 2$, the
   backward difference matrix $D_1(x, x_{\mathrm{prev}})$ is an outer product of rank $\le 1$ and
   has determinant $0$ even when $H(x) > 0$ has full rank $n$ and all coordinates differ.
4. **Algorithm IV non-diagonal Hessian linear convergence (`\eqref{dualdiaite}`–`\eqref{tildegk}`,
   Remark 3)**: `exists_algIVIter_not_qSuperlinear_of_nonDiag` constructs a 2D positive-definite
   quadratic with $H(x) = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and $D = \frac{1}{4} I_2$
   satisfying $H(x) > 0$, $D > 0$, $I - D \Lambda(x) = \frac{1}{2} I_2 > 0$, and
   $\rho(I - D \Lambda(x)) = 1 / 2 < 1$ everywhere, yet converging only linearly with ratio
   $\ge 1 / 2$.

## Main declarations

- `Papers.arxiv_2403_11115.exists_algIIStep_gt_spectralRadius_mul`
- `Papers.arxiv_2403_11115.exists_fin_two_algIIIter_qSuperlinear_witness`
- `Papers.arxiv_2403_11115.backwardGradDiff_rank_le_one`
- `Papers.arxiv_2403_11115.backwardGradDiff_det_eq_zero`
- `Papers.arxiv_2403_11115.exists_algIII_posDef_hessian_det_backwardGradDiff_zero`
- `Papers.arxiv_2403_11115.exists_algIVIter_not_qSuperlinear_of_nonDiag`

## Source correspondence

Anchored to `20240125_-_second_-_____.tex` (`arXiv:2403.11115`,
Section III.B `\label{thmmain}` / `\eqref{conrate3}` and Section III.C
`\eqref{diaite}`–`\eqref{tildegk}`).

## Formalization Notes

- **Section III.B (`\label{thmmain}`, `\eqref{conrate3}`)**:
  `exists_algIIStep_gt_spectralRadius_mul` disproves the unguarded single-step bound
  `\eqref{conrate3}` for non-quadratic $C^2$ objectives.
- **Section III.C (`\eqref{diaite}`–`\eqref{bargk}`)**: `backwardGradDiff_rank_le_one` and
  `backwardGradDiff_det_eq_zero` show $\mathrm{rank}(D_1(x_k)) \le 1$ and $\det(D_1(x_k)) = 0$
  for $n \ge 2$.
- **Section III.C (`\eqref{dualdiaite}`–`\eqref{tildegk}`, Remark 3)**:
  `exists_algIVIter_not_qSuperlinear_of_nonDiag` disproves superlinear convergence of Algorithm IV
  when $H(x_*)$ is non-diagonal even under $I - D \Lambda(x_k) > 0$ and
  $\rho(I - D \Lambda(x_k)) < 1$.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace NNReal ENNReal ContDiff

namespace Papers.arxiv_2403_11115

private lemma strictConvexOn_pow_four : StrictConvexOn ℝ Set.univ (fun s : ℝ ↦ s ^ 4) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hid : a * u ^ 4 + (1 - a) * v ^ 4 - (a * u + (1 - a) * v) ^ 4 =
      a * (1 - a) * (u - v) ^ 2 *
        ((6 * v + 2 * (1 + a) * (u - v)) ^ 2 + ((1 - a) ^ 2 + 1 + a ^ 2) * (u - v) ^ 2) / 6 := by
    ring
  have hpos : 0 < a * (1 - a) * (u - v) ^ 2 *
      ((6 * v + 2 * (1 + a) * (u - v)) ^ 2 + ((1 - a) ^ 2 + 1 + a ^ 2) * (u - v) ^ 2) / 6 := by
    have huv2 : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
    have ha1 : 0 < 1 - a := by linarith
    positivity
  simp only [smul_eq_mul, hb_eq]; linarith

private lemma fin1_grad_hessian_quartic_pert :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4
    ContDiff ℝ 2 f ∧ StrictConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ 0 ∧
      (∀ x, ∇ f x = ((x.ofLp 0) + (x.ofLp 0) ^ 3) • EuclideanSpace.single 0 1) ∧
      (∀ x, Optimization.hessianMatrix f x = Matrix.diagonal ![1 + 3 * (x.ofLp 0) ^ 2]) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4
  let c0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hf_cd : ContDiff ℝ 2 f :=
    (contDiff_const.mul (c0.contDiff.pow 2)).add (contDiff_const.mul (c0.contDiff.pow 4))
  have hf_sc : StrictConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    set u := x.ofLp 0; set v := y.ofLp 0
    have huv : u ≠ v := fun h0 ↦
      hxy (WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exact h0))
    have h4 := strictConvexOn_pow_four.2 trivial trivial huv ha hb hab
    have hb_eq : b = 1 - a := by linarith
    have hid2 : a * u ^ 2 + (1 - a) * v ^ 2 - (a * u + (1 - a) * v) ^ 2 =
        a * (1 - a) * (u - v) ^ 2 := by ring
    have hpos2 : 0 < a * (1 - a) * (u - v) ^ 2 :=
      mul_pos (mul_pos ha (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
    simp only [f, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h4 ⊢
    rw [hb_eq] at h4 ⊢; linarith⟩
  have hf_min : IsMinOn f Set.univ 0 := fun x _ ↦ by
    have hnn : 0 ≤ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4 := by positivity
    have h0 : f 0 = 0 := by simp [f]
    change f 0 ≤ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4; linarith
  have hgrad : ∀ x, ∇ f x = ((x.ofLp 0) + (x.ofLp 0) ^ 3) • EuclideanSpace.single 0 1 := fun x ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s ^ 4)
        (c0 x + (c0 x) ^ 3) (c0 x) := by
      convert ((hasDerivAt_pow 2 (c0 x)).const_mul (1 / 2 : ℝ)).fun_add
        ((hasDerivAt_pow 4 (c0 x)).const_mul (1 / 4 : ℝ)) using 1; ring
    have hgd : HasGradientAt f ((c0 x + (c0 x) ^ 3) • EuclideanSpace.single 0 1) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hd1.comp_hasFDerivAt x c0.hasFDerivAt).congr_fderiv ?_
      ext v; simp [c0, EuclideanSpace.inner_single_left]
    exact hgd.differentiableAt.hasGradientAt.unique hgd
  have hhess : ∀ x, Optimization.hessianMatrix f x = Matrix.diagonal ![1 + 3 * (x.ofLp 0) ^ 2] :=
    fun x ↦ by
      have hd1 := hasFDerivAt_gradient_of_contDiffAt (hf_cd.contDiffAt (x := x))
      have hd_s : HasDerivAt (fun s : ℝ ↦ s + s ^ 3) (1 + 3 * (c0 x) ^ 2) (c0 x) := by
        simpa using (hasDerivAt_id (c0 x)).fun_add (hasDerivAt_pow 3 (c0 x))
      have hd2 : HasFDerivAt (∇ f)
          ((Matrix.diagonal ![1 + 3 * (x.ofLp 0) ^ 2]).toEuclideanLin.toContinuousLinearMap) x := by
        rw [funext hgrad]
        refine ((hd_s.comp_hasFDerivAt x c0.hasFDerivAt).smul_const _).congr_fderiv ?_
        ext v i; fin_cases i; simp [c0, mulVec, dotProduct]
      exact Matrix.toEuclideanLin.injective
        (LinearMap.toContinuousLinearMap.injective (hd1.unique hd2))
  exact ⟨hf_cd, hf_sc, hf_min, hgrad, hhess⟩

/-- **Counterexample to unguarded single-step bound `\eqref{conrate3}` for Algorithm II**:
on $f(x) = \frac{1}{2} x_0^2 + \frac{1}{4} x_0^4$ with $M = 1$, $x_* = 0$, and $x_0 = ![1]$,
`∇ f 0 = 0`, `(Optimization.hessianMatrix f 0).PosDef`, `M.PosDef`, and
`Matrix.realSpectralRadius (1 - M * Optimization.hessianMatrix f 0) = 0`, yet at step `k = 0`,
`algIIStep f M 0 x₀ = algIIInvStep f M 0 x₀ = -x₀`, so `‖x₁ - 0‖ = 1 > 0`. -/
theorem exists_algIIStep_gt_spectralRadius_mul :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ContDiff ℝ 2 f ∧ StrictConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ 0 ∧ ∇ f 0 = 0 ∧
      (Optimization.hessianMatrix f 0).PosDef ∧ M.PosDef ∧
      Matrix.realSpectralRadius (1 - M * Optimization.hessianMatrix f 0) = 0 ∧
      algIIStep f M 0 x₀ = -x₀ ∧ algIIInvStep f M 0 x₀ = -x₀ ∧
      Matrix.realSpectralRadius (1 - M * Optimization.hessianMatrix f 0) ^ (0 + 1) *
          ‖x₀ - 0‖ <
        ‖algIIStep f M 0 x₀ - 0‖ := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4
  set M : Matrix (Fin 1) (Fin 1) ℝ := 1
  set x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  obtain ⟨hf_cd, hf_sc, hf_min, hgrad, hhess⟩ := fin1_grad_hessian_quartic_pert
  have hgrad0 : ∇ f 0 = 0 := by rw [hgrad 0]; simp
  have hH0 : Optimization.hessianMatrix f 0 = 1 := by
    rw [hhess 0]; ext i j; fin_cases i; fin_cases j; simp
  have hpd0 : (Optimization.hessianMatrix f 0).PosDef := hH0 ▸ PosDef.one
  have hrho0 : Matrix.realSpectralRadius (1 - M * Optimization.hessianMatrix f 0) = 0 :=
    by
    rw [hH0, mul_one, sub_self, ← opNorm_toEuclideanLin_eq_realSpectralRadius Matrix.isSymm_zero]
    simp
  have hstep_rec : algIIStep f M 0 x₀ = -x₀ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    rw [algIIStep_def, algIIRecDir_zero, hgrad x₀]
    simp [M, x₀]
  have hH_x0 : IsUnit (Optimization.hessianMatrix f x₀) := by
    rw [hhess x₀]
    exact (PosDef.diagonal fun i ↦ by fin_cases i; simp [x₀]; norm_num).isUnit
  have hstep_inv : algIIInvStep f M 0 x₀ = -x₀ := by
    rw [← algIIStep_eq_algIIInvStep M hH_x0 0, hstep_rec]
  have hx0_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x₀]
  exact ⟨hf_cd, hf_sc, hf_min, hgrad0, hpd0, PosDef.one, hrho0, hstep_rec, hstep_inv,
    by dsimp only [M] at hrho0 ⊢; rw [hrho0, hstep_rec]; simp [hx0_norm]⟩

/-- **Multivariable non-quadratic witness for Algorithm II**: on
$f(x) = \frac{1}{2}(2 x_0^2 + 4 x_1^2) + \frac{1}{4} x_0^4$ with $M = \mathrm{diag}(1/3, 1/5)$,
`M > 0`, `H(0) > 0`, and `ρ(I - M H(0)) = 1 / 3 < 1`, and there exists `δ > 0` such that every
`x₀ ∈ Metric.ball 0 δ` yields `algIIInvIter = algIIIter`, positive-definite Hessians along the
trajectory, convergence to `0`, and Q-superlinear convergence to `0`. -/
theorem exists_fin_two_algIIIter_qSuperlinear_witness :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ quadraticObj H₀ 0 x + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 3, 1 / 5]
    ContDiff ℝ 2 f ∧ StrictConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ 0 ∧ M.PosDef ∧
      (Optimization.hessianMatrix f 0).PosDef ∧
      Matrix.realSpectralRadius (1 - M * Optimization.hessianMatrix f 0) < 1 ∧
      ∃ δ > 0, ∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
        (∀ k : ℕ, algIIInvIter f M x₀ k = algIIIter f M x₀ k) ∧
        (∀ k : ℕ, (Optimization.hessianMatrix f (algIIIter f M x₀ k)).PosDef) ∧
        Tendsto (algIIIter f M x₀) atTop (𝓝 0) ∧
        Optimization.ConvergesQSuperlinearlyTo (algIIIter f M x₀) 0 := by
  dsimp only
  set H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  set q4 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 4 : ℝ) * (c0 x) ^ 4
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ quadraticObj H₀ 0 x + q4 x
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 3, 1 / 5]
  have hH₀_pd : H₀.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_pd : M.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hf_cd : ContDiff ℝ 2 f :=
    (contDiff_quadraticObj H₀ 0 (k := 2)).add (contDiff_const.mul (c0.contDiff.pow 4))
  have hquad_sc : StrictConvexOn ℝ Set.univ (quadraticObj H₀ 0) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have hne : x.ofLp 0 ≠ y.ofLp 0 ∨ x.ofLp 1 ≠ y.ofLp 1 := by
      by_contra hboth; push Not at hboth
      exact hxy (WithLp.ofLp_injective 2
        (funext fun i ↦ by fin_cases i <;> [exact hboth.1; exact hboth.2]))
    have hval : ∀ z : EuclideanSpace ℝ (Fin 2),
        quadraticObj H₀ 0 z = (z.ofLp 0) ^ 2 + 2 * (z.ofLp 1) ^ 2 := fun z ↦ by
      simp [quadraticObj_def, H₀, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hid : a * quadraticObj H₀ 0 x + (1 - a) * quadraticObj H₀ 0 y -
        quadraticObj H₀ 0 (a • x + (1 - a) • y) =
        a * (1 - a) * ((x.ofLp 0 - y.ofLp 0) ^ 2 + 2 * (x.ofLp 1 - y.ofLp 1) ^ 2) := by
      rw [hval x, hval y, hval (a • x + (1 - a) • y)]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsq : 0 < (x.ofLp 0 - y.ofLp 0) ^ 2 + 2 * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
      rcases hne with h0 | h1
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1), sq_nonneg (x.ofLp 0 - y.ofLp 0)]
    have hpos : 0 < a * (1 - a) * ((x.ofLp 0 - y.ofLp 0) ^ 2 + 2 * (x.ofLp 1 - y.ofLp 1) ^ 2) :=
      mul_pos (mul_pos ha (by linarith)) hsq
    simp only [smul_eq_mul, hb_eq] at hid ⊢; linarith
  have hq4_conv : ConvexOn ℝ Set.univ q4 := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 := strictConvexOn_pow_four.convexOn.2 (x := c0 x) trivial (y := c0 y) trivial ha hb hab
    simp only [q4, map_add, map_smul, smul_eq_mul] at h1 ⊢; linarith⟩
  have hf_sc : StrictConvexOn ℝ Set.univ f := hquad_sc.add_convexOn hq4_conv
  have hf_min : IsMinOn f Set.univ 0 := fun x _ ↦ by
    have hq_nn : 0 ≤ quadraticObj H₀ 0 x := mul_nonneg (by positivity)
      (by simpa [star_trivial] using hH₀_pd.posSemidef.dotProduct_mulVec_nonneg x.ofLp)
    have h4_nn : 0 ≤ q4 x := by dsimp only [q4]; positivity
    change quadraticObj H₀ 0 0 + q4 0 ≤ quadraticObj H₀ 0 x + q4 x
    have hq4_0 : q4 0 = 0 := by simp [q4, c0]
    rw [quadraticObj_self, hq4_0]; linarith
  have hgrad_f : ∀ x, ∇ f x =
      WithLp.toLp 2 (H₀ *ᵥ x.ofLp) + (c0 x) ^ 3 • EuclideanSpace.single 0 1 := fun x ↦ by
    have hfd_q := (hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_quadraticObj hH₀_pd.isHermitian.isSymm 0 x))
    have hd_4 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4) ((c0 x) ^ 3) (c0 x) := by
      convert (hasDerivAt_pow 4 (c0 x)).const_mul (1 / 4 : ℝ) using 1; ring
    have hgd : HasGradientAt f
        (WithLp.toLp 2 (H₀ *ᵥ x.ofLp) + (c0 x) ^ 3 • EuclideanSpace.single 0 1) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hfd_q.fun_add (hd_4.comp_hasFDerivAt x c0.hasFDerivAt)).congr_fderiv ?_
      ext v; simp [c0, EuclideanSpace.inner_single_left]
    exact hgd.differentiableAt.hasGradientAt.unique hgd
  have hhess_0 : Optimization.hessianMatrix f 0 = H₀ := by
    have hd1 := hasFDerivAt_gradient_of_contDiffAt (hf_cd.contDiffAt (x := 0))
    have hd_lin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (H₀ *ᵥ x.ofLp))
        H₀.toEuclideanLin.toContinuousLinearMap 0 :=
      H₀.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
    have hp0 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 (c0 0) := by
      simpa [c0] using hasDerivAt_pow 3 (0 : ℝ)
    have hd_q4 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (c0 x) ^ 3 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 :=
      ((hp0.comp_hasFDerivAt 0 c0.hasFDerivAt).smul_const _).congr_fderiv (by ext v i; simp)
    have hd2 : HasFDerivAt (∇ f) H₀.toEuclideanLin.toContinuousLinearMap 0 := by
      rw [funext hgrad_f]; simpa using hd_lin.fun_add hd_q4
    exact Matrix.toEuclideanLin.injective
      (LinearMap.toContinuousLinearMap.injective (hd1.unique hd2))
  have hpd_0 : (Optimization.hessianMatrix f 0).PosDef := hhess_0 ▸ hH₀_pd
  have hgrad_0 : ∇ f 0 = 0 := by simp [hgrad_f 0, c0]
  have hrho : Matrix.realSpectralRadius (1 - M * Optimization.hessianMatrix f 0) < 1 := by
    rw [hhess_0]
    let D0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 3, 1 / 5]
    have hD0_eq : 1 - M * H₀ = D0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, H₀, D0] <;> norm_num
    rw [hD0_eq, ← opNorm_toEuclideanLin_eq_realSpectralRadius (Matrix.isSymm_diagonal _)]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans_lt
      (by norm_num : (1 / 3 : ℝ) < 1)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hentry : ∀ i : Fin 2, (D0.toEuclideanLin.toContinuousLinearMap v).ofLp i =
        D0 i i * v.ofLp i := fun i ↦ by
      fin_cases i <;> simp [D0, mulVec, dotProduct, Fin.sum_univ_two]
    have hsq : ∑ i : Fin 2, ‖(D0.toEuclideanLin.toContinuousLinearMap v).ofLp i‖ ^ 2 ≤
        ∑ i : Fin 2, ((1 / 3 : ℝ) * ‖v.ofLp i‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
      rw [hentry i]; simp only [Real.norm_eq_abs, mul_pow, sq_abs]
      fin_cases i
      · simp [D0]
      · simp [D0]; nlinarith [sq_nonneg (v.ofLp 1)]
    have hfac : ∑ i : Fin 2, ((1 / 3 : ℝ) * ‖v.ofLp i‖) ^ 2 =
        (1 / 3 : ℝ) ^ 2 * ∑ i : Fin 2, ‖v.ofLp i‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc √(∑ i : Fin 2, ‖(D0.toEuclideanLin.toContinuousLinearMap v).ofLp i‖ ^ 2)
        ≤ √((1 / 3 : ℝ) ^ 2 * ∑ i : Fin 2, ‖v.ofLp i‖ ^ 2) :=
          Real.sqrt_le_sqrt (hsq.trans_eq hfac)
      _ = (1 / 3 : ℝ) * √(∑ i : Fin 2, ‖v.ofLp i‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  obtain ⟨δ, hδ, hmain⟩ := exists_ball_algIIIter_qSuperlinear hf_cd hgrad_0 hpd_0 hM_pd hrho
  exact ⟨hf_cd, hf_sc, hf_min, hM_pd, hpd_0, hrho, δ, hδ, hmain⟩

/-- **Algorithm III gradient-difference rank defect**: for every `f` and every `x, xPrev`,
`backwardGradDiff f x xPrev` is a rank-one outer product `vecMulVec u v`, so its rank is `≤ 1`. -/
theorem backwardGradDiff_rank_le_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xPrev : EuclideanSpace ℝ (Fin n)) :
    (backwardGradDiff f x xPrev).rank ≤ 1 := by
  have heq : backwardGradDiff f x xPrev =
      Matrix.vecMulVec (fun i ↦ (∇ f x).ofLp i - (∇ f xPrev).ofLp i)
        (fun j ↦ (x.ofLp j - xPrev.ofLp j)⁻¹) := by
    ext i j; simp [backwardGradDiff_apply, Matrix.vecMulVec, div_eq_mul_inv]
  rw [heq]; exact Matrix.rank_vecMulVec_le _ _

/-- **Algorithm III singular difference matrix for `n ≥ 2`**: for every `n ≥ 2`, `f`, `x`, and
`xPrev`, `det (backwardGradDiff f x xPrev) = 0`. -/
theorem backwardGradDiff_det_eq_zero {n : ℕ} (hn : 2 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xPrev : EuclideanSpace ℝ (Fin n)) :
    (backwardGradDiff f x xPrev).det = 0 := by
  have hr := backwardGradDiff_rank_le_one f x xPrev
  by_contra hdet
  have hunit : IsUnit (backwardGradDiff f x xPrev) :=
    (backwardGradDiff f x xPrev).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hrank_eq : (backwardGradDiff f x xPrev).rank = n := by
    simpa using (Matrix.rank_of_isUnit (backwardGradDiff f x xPrev) hunit)
  omega

/-- **Concrete Section III.C witness for Algorithm III**: on `f(x) = quadraticObj 1 0 x` in
dimension `2` (where `H(x) = 1 > 0` has rank `2` everywhere), taking `xPrev₀ = ![1, 2]` and
`x₀ = ![3, 5]` (all coordinates distinct) yields `(backwardGradDiff f x₀ xPrev₀).rank ≤ 1` and
`(backwardGradDiff f x₀ xPrev₀).det = 0`. -/
theorem exists_algIII_posDef_hessian_det_backwardGradDiff_zero :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticObj (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
    let xPrev₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 5]
    (∀ x, (Optimization.hessianMatrix f x).PosDef) ∧
      (∀ j : Fin 2, x₀.ofLp j ≠ xPrev₀.ofLp j) ∧
      (backwardGradDiff f x₀ xPrev₀).rank ≤ 1 ∧
      (backwardGradDiff f x₀ xPrev₀).det = 0 := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticObj (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
  set xPrev₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 5]
  exact ⟨fun x ↦ by rw [hessianMatrix_quadraticObj Matrix.isSymm_one]; exact PosDef.one,
    fun j ↦ by fin_cases j <;> simp,
    backwardGradDiff_rank_le_one f x₀ xPrev₀,
    backwardGradDiff_det_eq_zero le_rfl f x₀ xPrev₀⟩

/-- **Counterexample to superlinear convergence of Algorithm IV on non-diagonal Hessians
(`\eqref{dualdiaite}`–`\eqref{tildegk}`, Remark 3)**: for
$H_0 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, $f(x) = \mathrm{quadraticObj}\ H_0\ 0\ x$,
$D = \frac{1}{4} I_2$, and $x_0 = ![1, -1]$, we have $H(x) = H_0 > 0$, $D > 0$,
$I - D \Lambda(x) = \frac{1}{2} I_2 > 0$, and $\rho(I - D \Lambda(x)) = 1 / 2 < 1$ at every point,
yet `algIVIter f D x₀` converges only linearly (`‖x_{k+1}‖ ≥ (1 / 2) * ‖x_k‖ > 0`) and is not
Q-superlinearly convergent. -/
theorem exists_algIVIter_not_qSuperlinear_of_nonDiag :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticObj H₀ 0
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 4]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    ContDiff ℝ 2 f ∧ StrictConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ 0 ∧ ∇ f 0 = 0 ∧
      (∀ x, (Optimization.hessianMatrix f x).PosDef) ∧ D.PosDef ∧
      (∀ x, (1 - D * (Optimization.hessianMatrix f x).varDiag).PosDef) ∧
      (∀ x, Matrix.realSpectralRadius
        (1 - D * (Optimization.hessianMatrix f x).varDiag) = 1 / 2) ∧
      Tendsto (algIVIter f D x₀) atTop (𝓝 0) ∧
      (∀ k : ℕ, 0 < ‖algIVIter f D x₀ k - 0‖ ∧
        (1 / 2 : ℝ) * ‖algIVIter f D x₀ k - 0‖ ≤ ‖algIVIter f D x₀ (k + 1) - 0‖) ∧
      ¬ Optimization.ConvergesQSuperlinearlyTo (algIVIter f D x₀) 0 := by
  dsimp only
  set H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticObj H₀ 0
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 4]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hH₀_symm : H₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H₀]
  have hH₀_pd : H₀.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hH₀_symm fun v hv ↦ ?_
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hboth.1, hboth.2])
    have hq : star v ⬝ᵥ (H₀ *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp [H₀, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    rcases hv_ne with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hD_pd : D.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hf_sc : StrictConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hb_eq : b = 1 - a := by linarith
    have hne : x.ofLp 0 ≠ y.ofLp 0 ∨ x.ofLp 1 ≠ y.ofLp 1 := by
      by_contra hboth; push Not at hboth
      exact hxy (WithLp.ofLp_injective 2
        (funext fun i ↦ by fin_cases i <;> [exact hboth.1; exact hboth.2]))
    have hval : ∀ z : EuclideanSpace ℝ (Fin 2),
        f z = (z.ofLp 0) ^ 2 + (z.ofLp 0) * (z.ofLp 1) + (z.ofLp 1) ^ 2 := fun z ↦ by
      simp [f, quadraticObj_def, H₀, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hid : a * f x + (1 - a) * f y - f (a • x + (1 - a) • y) =
        (a * (1 - a) / 2) * (((x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1)) ^ 2 +
          (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) := by
      rw [hval x, hval y, hval (a • x + (1 - a) • y)]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsq : 0 < ((x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1)) ^ 2 +
        (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
      rcases hne with h0 | h1
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h0),
          sq_nonneg ((x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1)),
          sq_nonneg (x.ofLp 1 - y.ofLp 1)]
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1),
          sq_nonneg ((x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1)),
          sq_nonneg (x.ofLp 0 - y.ofLp 0)]
    have hpos : 0 < (a * (1 - a) / 2) * (((x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1)) ^ 2 +
        (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) :=
      mul_pos (by positivity [show 0 < 1 - a by linarith]) hsq
    simp only [smul_eq_mul, hb_eq] at hid ⊢; linarith⟩
  have hf_min : IsMinOn f Set.univ 0 := fun x _ ↦ by
    have hnn : 0 ≤ f x := mul_nonneg (by positivity)
      (by simpa [star_trivial] using hH₀_pd.posSemidef.dotProduct_mulVec_nonneg x.ofLp)
    change quadraticObj H₀ 0 0 ≤ f x; rw [quadraticObj_self]; exact hnn
  have hgrad0 : ∇ f 0 = 0 := by rw [gradient_quadraticObj hH₀_symm]; simp
  have hhess : ∀ x, Optimization.hessianMatrix f x = H₀ :=
    fun x ↦ hessianMatrix_quadraticObj hH₀_symm 0 x
  have hΛ : ∀ x, (Optimization.hessianMatrix f x).varDiag = (2 : ℝ) • 1 :=
    fun x ↦ by
    ext i j; fin_cases i <;> fin_cases j
    · rw [Matrix.varDiag_apply_same, hhess]; simp [H₀]
    · rw [Matrix.varDiag_apply_of_ne _ (by decide)]; simp
    · rw [Matrix.varDiag_apply_of_ne _ (by decide)]; simp
    · rw [Matrix.varDiag_apply_same, hhess]; simp [H₀]
  have h1mDL : ∀ x, 1 - D * (Optimization.hessianMatrix f x).varDiag = (1 / 2 : ℝ) • 1 :=
    fun x ↦ by
    rw [hΛ x]; ext i j; fin_cases i <;> fin_cases j <;> simp [D] <;> norm_num
  have h1mDL_pd : ∀ x, (1 - D * (Optimization.hessianMatrix f x).varDiag).PosDef :=
    fun x ↦ by
    rw [h1mDL x]
    exact (PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2))
  have hrho : ∀ x,
      Matrix.realSpectralRadius (1 - D * (Optimization.hessianMatrix f x).varDiag) = 1 / 2 :=
    fun x ↦ by
    rw [h1mDL x, ← opNorm_toEuclideanLin_eq_realSpectralRadius (Matrix.isSymm_one.smul _)]
    have hclm :
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin.toContinuousLinearMap =
          (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by ext v i; simp
    rw [hclm, norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg (by positivity), mul_one]
  have hΛ_unit : ∀ x, IsUnit ((Optimization.hessianMatrix f x).varDiag) := fun x ↦ by
    rw [hΛ x]; exact (PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).isUnit
  have hstep_eig : ∀ (k : ℕ) (c : ℝ),
      algIVStep f D k (c • x₀) = ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 2)) • (c • x₀) := fun k c ↦ by
    rw [algIVStep_def, algIVDir_eq_closedForm D (hΛ_unit (c • x₀)) k,
      gradient_quadraticObj hH₀_symm]
    have hΛinv : (Optimization.hessianMatrix f (c • x₀)).varDiag⁻¹ = (1 / 2 : ℝ) • 1 :=
      Matrix.inv_eq_right_inv (by rw [hΛ, smul_mul_smul_comm, mul_one]; norm_num)
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      (change (c • x₀).ofLp _ - (((1 - (1 - D *
        (Optimization.hessianMatrix f (c • x₀)).varDiag) ^ (k + 1)) *
        (Optimization.hessianMatrix f (c • x₀)).varDiag⁻¹) *ᵥ (H₀ *ᵥ (c • x₀ - 0).ofLp)) _ = _
       rw [h1mDL, hΛinv, smul_pow, one_pow]
       simp [H₀, x₀, mulVec, dotProduct, Fin.sum_univ_two]
       ring)
  have hex_seq : ∃ c : ℕ → ℝ, c 0 = 1 ∧
      (∀ k, c (k + 1) = ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 2)) * c k) ∧
      (∀ k, algIVIter f D x₀ k = c k • x₀) := by
    let c : ℕ → ℝ := Nat.rec 1 fun k ck ↦ ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 2)) * ck
    refine ⟨c, rfl, fun _ ↦ rfl, fun k ↦ ?_⟩
    induction k with
    | zero => simp [c]
    | succ k ih => rw [algIVIter_succ, ih, hstep_eig, mul_smul]
  obtain ⟨c, hc0, hc_succ, hiter_eq⟩ := hex_seq
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by
    induction k with | zero => linarith | succ k ih => rw [hc_succ]; positivity
  have hc_ub : ∀ k, c k ≤ (3 / 4 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [hc0]
    | succ k ih =>
      have hp : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
        have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : 2 ≤ k + 2)
        linarith
      calc c (k + 1) = ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 2)) * c k := hc_succ k
        _ ≤ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ k :=
            mul_le_mul (by linarith) ih (hc_pos k).le (by norm_num)
        _ = (3 / 4 : ℝ) ^ (k + 1) := by ring
  have hx0_norm : ‖x₀‖ = √2 := by
    rw [EuclideanSpace.norm_eq]; simp [x₀, Fin.sum_univ_two]; norm_num
  have hnorm_iter : ∀ k, ‖algIVIter f D x₀ k - 0‖ = c k * √2 := fun k ↦ by
    rw [sub_zero, hiter_eq k, norm_smul, Real.norm_of_nonneg (hc_pos k).le, hx0_norm]
  have hlim : Tendsto (algIVIter f D x₀) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ (3 / 4 : ℝ) ^ k * √2) (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [hnorm_iter]; exact mul_le_mul_of_nonneg_right (hc_ub k) (Real.sqrt_nonneg 2)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_const (√2)
  have hlb : ∀ k : ℕ, 0 < ‖algIVIter f D x₀ k - 0‖ ∧
      (1 / 2 : ℝ) * ‖algIVIter f D x₀ k - 0‖ ≤ ‖algIVIter f D x₀ (k + 1) - 0‖ := fun k ↦ by
    rw [hnorm_iter k, hnorm_iter (k + 1), hc_succ]
    have hsq2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨mul_pos (hc_pos k) hsq2, ?_⟩
    have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 2) := by positivity
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith [hc_pos k]) hsq2.le
  have hnot_qsup : ¬ Optimization.ConvergesQSuperlinearlyTo (algIVIter f D x₀) 0 := by
    intro hq
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hq (1 / 4) (by positivity))
    have h1 := hN N le_rfl
    have hN0 : ‖algIVIter f D x₀ N - 0‖ = ‖algIVIter f D x₀ N‖ := by rw [sub_zero]
    have hN1 : ‖algIVIter f D x₀ (N + 1) - 0‖ = ‖algIVIter f D x₀ (N + 1)‖ := by rw [sub_zero]
    have hN_pos := (hlb N).1
    have hN_le := (hlb N).2
    rw [dist_zero_right, dist_zero_right] at h1
    linarith [hN_pos, hN_le, hN0, hN1]
  exact ⟨contDiff_quadraticObj H₀ 0 (k := 2), hf_sc, hf_min, hgrad0,
    fun x ↦ hhess x ▸ hH₀_pd, hD_pd, h1mDL_pd, hrho, hlim, hlb, hnot_qsup⟩

end Papers.arxiv_2403_11115

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13788.Generator

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Hypoelliptic Smoothing, Bismut Formula, and Synchronous Gradient Commutation

This module establishes the semigroup calculus for $P_t$ in Bin Qian and Beibei Zhang,
*Gradient bounds and Liouville property for a class of hypoelliptic diffusion via coupling*
(`arXiv:2411.13788`, `main.tex`):

- **$C^\infty$ hypoelliptic regularization and iterated differentiation under the integral sign**
  (`contDiff_and_iteratedFDeriv_kolmogorovSemigroup_of_norm_bound`,
  `contDiff_kolmogorovSemigroup_of_norm_bound`, `contDiff_kolmogorovSemigroup_of_bounded`) for all
  $t > 0$ and measurable observables of polynomial growth (including all bounded Borel observables).
- **Bismut / Gaussian integration-by-parts gradient formula**
  (`bismutDir`, `norm_sq_bismutDir`, `inner_gradient_kolmogorovSemigroup_bismut`) expressing
  $\langle \nabla P_t f(x), v \rangle$ in `stdGaussian` coordinates.
- **Synchronous-coupling gradient commutation** (`hasFDerivAt_kolmogorovSemigroup_comm`,
  `inner_gradient_kolmogorovSemigroup_comm`) for $C^1$ observables with polynomial value and
  gradient growth, plus polynomial growth bounds for globally Lipschitz $C^1$ and bounded-Hessian
  $C^2$ functions (`norm_bounds_of_lipschitzWith`, `norm_bounds_of_bounded_second_deriv`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators InnerProductSpace

namespace Papers.arxiv_2411_13788

section SmoothnessAndBismut

variable {r : ℕ} {m : Fin (r + 1) → ℕ}

private lemma inner_toEuclideanLin_transpose_right_calc {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ)
    (x : EuclideanSpace ℝ ι₂) (y : EuclideanSpace ℝ ι₁) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply]
  change dotProduct y.ofLp (M.mulVec x.ofLp) = dotProduct (Mᵀ.mulVec y.ofLp) x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-! ### 1. Local-Ball Differentiation Under the Integral Sign -/

private lemma hasFDerivAt_integral_iteratedFDeriv_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → E → ℝ} {x₀ : E} {R : ℝ} {k : ℕ}
    (hu : ∀ y, ContDiff ℝ (k + 1) (u y))
    (hmeas₀ : ∀ x ∈ Metric.ball x₀ R, AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ k (u y) x) μ)
    (hmeas₁ : ∀ x ∈ Metric.ball x₀ R,
      AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ (k + 1) (u y) x) μ)
    {b₀ b₁ : α → ℝ} (hb₀ : Integrable b₀ μ) (hb₁ : Integrable b₁ μ)
    (hub₀ : ∀ y, ∀ x ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ k (u y) x‖ ≤ b₀ y)
    (hub₁ : ∀ y, ∀ x ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ (k + 1) (u y) x‖ ≤ b₁ y)
    {x : E} (hx : x ∈ Metric.ball x₀ R) :
    HasFDerivAt (fun x' ↦ ∫ y, iteratedFDeriv ℝ k (u y) x' ∂μ)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) ℝ)
        (∫ y, iteratedFDeriv ℝ (k + 1) (u y) x ∂μ)) x := by
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) ℝ
  have hcomm : e (∫ y, iteratedFDeriv ℝ (k + 1) (u y) x ∂μ) =
      ∫ y, e (iteratedFDeriv ℝ (k + 1) (u y) x) ∂μ :=
    (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      e.toLinearIsometry fun y ↦ iteratedFDeriv ℝ (k + 1) (u y) x).symm
  rw [hcomm]
  have hmem : Metric.ball x₀ R ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x₀ R)
    (F' := fun x' y ↦ e (iteratedFDeriv ℝ (k + 1) (u y) x')) hmem
    (Filter.eventually_of_mem hmem fun x' hx' ↦ hmeas₀ x' hx')
    (hb₀.mono' (hmeas₀ x hx) (ae_of_all _ fun y ↦ hub₀ y x hx))
    (e.continuous.comp_aestronglyMeasurable (hmeas₁ x hx))
    (ae_of_all _ fun y x' hx' ↦ by rw [LinearIsometryEquiv.norm_map]; exact hub₁ y x' hx')
    hb₁ (ae_of_all _ fun y x' _ ↦
      ((hu y).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k) x').hasFDerivAt)

private lemma iteratedFDeriv_integral_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → E → ℝ} {x₀ : E} {R : ℝ} {N : ℕ}
    (hu : ∀ y, ContDiff ℝ N (u y))
    (hmeas : ∀ k ≤ N, ∀ x ∈ Metric.ball x₀ R,
      AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ k (u y) x) μ)
    {b : ℕ → α → ℝ} (hb : ∀ k ≤ N, Integrable (b k) μ)
    (hub : ∀ k ≤ N, ∀ y, ∀ x ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ k (u y) x‖ ≤ b k y)
    {k : ℕ} (hk : k ≤ N) {x : E} (hx : x ∈ Metric.ball x₀ R) :
    iteratedFDeriv ℝ k (fun x' ↦ ∫ y, u y x' ∂μ) x =
      ∫ y, iteratedFDeriv ℝ k (u y) x ∂μ := by
  induction k generalizing x with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearIsometry.integral_comp_comm _).symm
  | succ k ih =>
    have hu' : ∀ y, ContDiff ℝ (k + 1) (u y) := fun y ↦ (hu y).of_le (by exact_mod_cast hk)
    have hev : iteratedFDeriv ℝ k (fun x' ↦ ∫ y, u y x' ∂μ) =ᶠ[𝓝 x]
        fun x' ↦ ∫ y, iteratedFDeriv ℝ k (u y) x' ∂μ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun x' hx' ↦ ih (by omega) hx'
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq,
      (hasFDerivAt_integral_iteratedFDeriv_ball hu' (hmeas k (by omega)) (hmeas (k + 1) hk)
        (hb k (by omega)) (hb (k + 1) hk) (hub k (by omega)) (hub (k + 1) hk) hx).fderiv,
      LinearIsometryEquiv.symm_apply_apply]

private lemma contDiffAt_integral_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → E → ℝ} {x₀ : E} {R : ℝ} (hR : 0 < R) {N : ℕ}
    (hu : ∀ y, ContDiff ℝ N (u y))
    (hmeas : ∀ k ≤ N, ∀ x ∈ Metric.ball x₀ R,
      AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ k (u y) x) μ)
    {b : ℕ → α → ℝ} (hb : ∀ k ≤ N, Integrable (b k) μ)
    (hub : ∀ k ≤ N, ∀ y, ∀ x ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ k (u y) x‖ ≤ b k y) :
    ContDiffAt ℝ N (fun x' ↦ ∫ y, u y x' ∂μ) x₀ := by
  have hcd : ContDiffOn ℝ N (fun x' ↦ ∫ y, u y x' ∂μ) (Metric.ball x₀ R) := by
    rw [← WithTop.coe_natCast, contDiffOn_iff_continuousOn_differentiableOn (𝕜 := ℝ)
      (Metric.isOpen_ball.uniqueDiffOn (𝕜 := ℝ))]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hk' : k ≤ N := by exact_mod_cast hk
      have hcongr : Set.EqOn
          (iteratedFDerivWithin ℝ k (fun x' ↦ ∫ y, u y x' ∂μ) (Metric.ball x₀ R))
          (fun x' ↦ ∫ y, iteratedFDeriv ℝ k (u y) x' ∂μ) (Metric.ball x₀ R) := fun x hx ↦ by
        rw [iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hx,
          iteratedFDeriv_integral_ball hu hmeas hb hub hk' hx]
      refine ContinuousOn.congr ?_ hcongr
      intro x hx
      have hca : ContinuousAt (fun x' ↦ ∫ y, iteratedFDeriv ℝ k (u y) x' ∂μ) x :=
        continuousAt_of_dominated (bound := b k)
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx)
            fun x' hx' ↦ hmeas k hk' x' hx')
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun x' hx' ↦
            ae_of_all _ fun y ↦ hub k hk' y x' hx')
          (hb k hk')
          (ae_of_all _ fun y ↦
            (((hu y).of_le (by exact_mod_cast hk')).continuous_iteratedFDeriv le_rfl).continuousAt)
      exact hca.continuousWithinAt
    · have hk' : k + 1 ≤ N := by exact_mod_cast Order.add_one_le_of_lt hk
      intro x hx
      have hev : iteratedFDerivWithin ℝ k (fun x' ↦ ∫ y, u y x' ∂μ) (Metric.ball x₀ R) =ᶠ[𝓝 x]
          fun x' ↦ ∫ y, iteratedFDeriv ℝ k (u y) x' ∂μ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun x' hx' ↦ by
          rw [iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hx',
            iteratedFDeriv_integral_ball hu hmeas hb hub (by omega) hx']
      have hdiff := (hasFDerivAt_integral_iteratedFDeriv_ball
        (fun y ↦ (hu y).of_le (by exact_mod_cast hk')) (hmeas k (by omega)) (hmeas (k + 1) hk')
        (hb k (by omega)) (hb (k + 1) hk') (hub k (by omega)) (hub (k + 1) hk') hx).differentiableAt
      exact (hev.symm.differentiableAt_iff.mp hdiff).differentiableWithinAt
  exact hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))

/-! ### 2. Density Representation in $x$, $C^\infty$ Smoothness, and Bismut Gradient Formula -/

/-- For $t > 0$, $x \mapsto h(x, t; y, 0)$ equals the multivariate Gaussian density centered at
$E(t) y$ with covariance $\mathcal{C}(t)$. -/
lemma kolmogorovDensity_eq_gaussDensity_x {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    {t : ℝ} (ht : 0 < t) (x y : KolmogorovSpace m) :
    kolmogorovDensity A₀ B x t y 0 =
      gaussDensity ((kolmogorovExp B t).toEuclideanLin y).ofLp (kolmogorovCov A₀ B t) x.ofLp := by
  rw [kolmogorovDensity_apply, sub_zero, kolmogorovKernel_of_pos _ _ _ ht, gaussDensity_apply]
  congr 2

private lemma exists_dom_iteratedFDeriv_kolmogorovDensity [Nonempty (KolmogorovIndex m)]
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (x₀ : KolmogorovSpace m) (d k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : KolmogorovSpace m, ∀ x ∈ Metric.ball x₀ 1,
      (1 + ‖y‖ ^ d) * ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖ ≤
        K * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by
  set hC := posDef_kolmogorovCov hA₀ hB ht
  let N : ℕ := Fintype.card (KolmogorovIndex m)
  let p : ℕ := d + N + 1
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := exists_weighted_norm_iteratedFDeriv_gaussDensity_le
    (ι := KolmogorovIndex m) k p
  let M_eig : ℝ := 1 + ∑ i : KolmogorovIndex m, hC.1.eigenvalues i
  have hM_pos : 0 < M_eig := by
    have : 0 ≤ ∑ i : KolmogorovIndex m, hC.1.eigenvalues i :=
      Finset.sum_nonneg fun i _ ↦ (hC.eigenvalues_pos i).le
    dsimp only [M_eig]; linarith
  have hM_quad : ∀ v : KolmogorovIndex m → ℝ,
      dotProduct v ((kolmogorovCov A₀ B t).mulVec v) ≤ M_eig * dotProduct v v := fun v ↦ by
    have hspec := hC.1.spectral_theorem
    set U : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ := hC.1.eigenvectorUnitary.1
    set w : KolmogorovIndex m → ℝ := Uᵀ.mulVec v
    have hU_orth : U * Uᵀ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hC.1.eigenvectorUnitary.2
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hquad : dotProduct v ((kolmogorovCov A₀ B t).mulVec v) =
        ∑ i : KolmogorovIndex m, hC.1.eigenvalues i * (w i) ^ 2 := by
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      change dotProduct w ((Matrix.diagonal hC.1.eigenvalues).mulVec w) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hww : dotProduct w w = dotProduct v v := by
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU_orth, Matrix.one_mulVec]
    rw [hquad, ← hww]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    have hle : hC.1.eigenvalues i ≤ M_eig := by
      have h1 : hC.1.eigenvalues i ≤ ∑ j : KolmogorovIndex m, hC.1.eigenvalues j :=
        Finset.single_le_sum (fun j _ ↦ (hC.eigenvalues_pos j).le) (Finset.mem_univ i)
      dsimp only [M_eig]; linarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  let e_of := (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv
  let L_of : KolmogorovSpace m →L[ℝ] (KolmogorovIndex m → ℝ) := e_of.toContinuousLinearMap
  let Eneg : KolmogorovSpace m →L[ℝ] KolmogorovSpace m :=
    (kolmogorovExp B (-t)).toEuclideanLin.toContinuousLinearMap
  have hEneg_inv (y : KolmogorovSpace m) : Eneg ((kolmogorovExp B t).toEuclideanLin y) = y := by
    dsimp only [Eneg]
    rw [LinearMap.coe_toContinuousLinearMap', ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      kolmogorovExp_neg_mul, Matrix.toLpLin_one, LinearMap.id_apply]
  have hy_bound (y : KolmogorovSpace m) (x : KolmogorovSpace m) (hx : x ∈ Metric.ball x₀ 1) :
      1 + ‖y‖ ^ 2 ≤ (2 * (1 + ‖Eneg‖ ^ 2) * (1 + 2 * (‖x₀‖ + 1) ^ 2)) *
        (1 + dotProduct (x - (kolmogorovExp B t).toEuclideanLin y).ofLp
          (x - (kolmogorovExp B t).toEuclideanLin y).ofLp) := by
    have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have h1 : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h2 := norm_add_le (x - x₀) x₀
      rw [sub_add_cancel] at h2; linarith
    have hEy : ‖(kolmogorovExp B t).toEuclideanLin y‖ ^ 2 ≤
        2 * ‖x - (kolmogorovExp B t).toEuclideanLin y‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
      have htri : ‖(kolmogorovExp B t).toEuclideanLin y‖ ≤
          ‖x - (kolmogorovExp B t).toEuclideanLin y‖ + ‖x‖ := by
        have := norm_sub_le x (x - (kolmogorovExp B t).toEuclideanLin y)
        rw [sub_sub_cancel] at this
        linarith [norm_sub_rev x ((kolmogorovExp B t).toEuclideanLin y)]
      nlinarith [sq_nonneg (‖x - (kolmogorovExp B t).toEuclideanLin y‖ - ‖x‖),
        norm_nonneg ((kolmogorovExp B t).toEuclideanLin y)]
    have hy_le : ‖y‖ ^ 2 ≤ ‖Eneg‖ ^ 2 * ‖(kolmogorovExp B t).toEuclideanLin y‖ ^ 2 := by
      have h1 : ‖y‖ ≤ ‖Eneg‖ * ‖(kolmogorovExp B t).toEuclideanLin y‖ := by
        calc ‖y‖ = ‖Eneg ((kolmogorovExp B t).toEuclideanLin y)‖ := by rw [hEneg_inv]
          _ ≤ ‖Eneg‖ * ‖(kolmogorovExp B t).toEuclideanLin y‖ := Eneg.le_opNorm _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hdot_eq : dotProduct (x - (kolmogorovExp B t).toEuclideanLin y).ofLp
        (x - (kolmogorovExp B t).toEuclideanLin y).ofLp =
        ‖x - (kolmogorovExp B t).toEuclideanLin y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    rw [hdot_eq]
    have hx_sq : ‖x‖ ^ 2 ≤ (‖x₀‖ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_le 2
    set u2 := ‖x - (kolmogorovExp B t).toEuclideanLin y‖ ^ 2
    have hu2 : 0 ≤ u2 := sq_nonneg _
    have hE2 : 0 ≤ ‖Eneg‖ ^ 2 := sq_nonneg _
    have hx02 : 0 ≤ (‖x₀‖ + 1) ^ 2 := sq_nonneg _
    have hy2 : ‖y‖ ^ 2 ≤ 2 * ‖Eneg‖ ^ 2 * (u2 + (‖x₀‖ + 1) ^ 2) := by
      nlinarith [mul_nonneg hE2 hu2, mul_nonneg hE2 hx02]
    nlinarith [mul_nonneg hE2 hu2, mul_nonneg hE2 hx02, mul_nonneg hx02 hu2,
      mul_nonneg (mul_nonneg hE2 hx02) hu2]
  set C_geom : ℝ := 2 * (1 + ‖Eneg‖ ^ 2) * (1 + 2 * (‖x₀‖ + 1) ^ 2)
  have hC_geom_pos : 0 < C_geom := by positivity
  set C_gauss : ℝ := K₀ * (1 + M_eig) ^ p *
    (Real.sqrt (minQuadForm (kolmogorovCov A₀ B t)))⁻¹ ^ (N + k)
  refine ⟨2 * C_geom ^ p * (C_gauss * ‖L_of‖ ^ k), by positivity, fun y x hx ↦ ?_⟩
  let g_shift : (KolmogorovIndex m → ℝ) → ℝ := fun z ↦
    gaussDensity 0 (kolmogorovCov A₀ B t) (z + -((kolmogorovExp B t).toEuclideanLin y).ofLp)
  have hfun : (fun x' : KolmogorovSpace m ↦ kolmogorovDensity A₀ B x' t y 0) = g_shift ∘ L_of :=
    funext fun x' ↦ by
      simp only [Function.comp_apply, g_shift]
      rw [kolmogorovDensity_eq_gaussDensity_x ht x' y, gaussDensity_apply, gaussDensity_apply]
      simp [L_of, e_of, sub_eq_add_neg]
  have hcd1 : ContDiff ℝ ∞ g_shift :=
    (contDiff_gaussDensity 0 (kolmogorovCov A₀ B t)).comp (contDiff_id.add contDiff_const)
  have hiter_norm : ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖ ≤
      ‖iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B t))
        (x - (kolmogorovExp B t).toEuclideanLin y).ofLp‖ * ‖L_of‖ ^ k := by
    rw [hfun, L_of.iteratedFDeriv_comp_right hcd1 x (by simp),
      iteratedFDeriv_comp_add_right k (-((kolmogorovExp B t).toEuclideanLin y).ofLp) (L_of x)]
    have harg : L_of x + -((kolmogorovExp B t).toEuclideanLin y).ofLp =
        (x - (kolmogorovExp B t).toEuclideanLin y).ofLp := by
      ext i; simp [L_of, e_of, sub_eq_add_neg]
    rw [harg]
    have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B t))
        (x - (kolmogorovExp B t).toEuclideanLin y).ofLp) (fun _ : Fin k ↦ L_of)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle
  have hweighted := hK₀ (m := 0) hC hM_pos hM_quad (x - (kolmogorovExp B t).toEuclideanLin y).ofLp
  simp only [dotProduct_zero, add_zero, one_pow, mul_one] at hweighted
  have h1y_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hpow_geom : (1 + ‖y‖ ^ 2) ^ p ≤ C_geom ^ p *
      (1 + dotProduct (x - (kolmogorovExp B t).toEuclideanLin y).ofLp
        (x - (kolmogorovExp B t).toEuclideanLin y).ofLp) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h1y_pos.le (hy_bound y x hx) p
  have hpoly_le : 1 + ‖y‖ ^ d ≤ 2 * (1 + ‖y‖ ^ 2) ^ d := by
    have hnorm : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have h1 : 1 ≤ (1 + ‖y‖ ^ 2) ^ d := one_le_pow₀ (by linarith [sq_nonneg ‖y‖])
    have h2 : ‖y‖ ^ d ≤ (1 + ‖y‖ ^ 2) ^ d := pow_le_pow_left₀ (norm_nonneg _) hnorm d
    linarith
  have hrpow : ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(N + 1 : ℝ)) = ((1 + ‖y‖ ^ 2) ^ (N + 1))⁻¹ := by
    rw [show -(N + 1 : ℝ) = -((N + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg h1y_pos.le,
      Real.rpow_natCast]
  rw [hrpow]
  have hiter_le : (1 + ‖y‖ ^ 2) ^ p *
      ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖ ≤
      C_geom ^ p * (C_gauss * ‖L_of‖ ^ k) := by
    calc (1 + ‖y‖ ^ 2) ^ p * ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖
        ≤ (C_geom ^ p * (1 + dotProduct (x - (kolmogorovExp B t).toEuclideanLin y).ofLp
            (x - (kolmogorovExp B t).toEuclideanLin y).ofLp) ^ p) *
            (‖iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B t))
              (x - (kolmogorovExp B t).toEuclideanLin y).ofLp‖ * ‖L_of‖ ^ k) :=
          mul_le_mul hpow_geom hiter_norm (norm_nonneg _)
            (le_trans (pow_nonneg h1y_pos.le p) hpow_geom)
      _ = C_geom ^ p * ((1 + dotProduct (x - (kolmogorovExp B t).toEuclideanLin y).ofLp
            (x - (kolmogorovExp B t).toEuclideanLin y).ofLp) ^ p *
            ‖iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B t))
              (x - (kolmogorovExp B t).toEuclideanLin y).ofLp‖) * ‖L_of‖ ^ k := by ring
      _ ≤ C_geom ^ p * C_gauss * ‖L_of‖ ^ k := by gcongr
      _ = C_geom ^ p * (C_gauss * ‖L_of‖ ^ k) := by ring
  have hdiv : ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖ ≤
      C_geom ^ p * (C_gauss * ‖L_of‖ ^ k) * ((1 + ‖y‖ ^ 2) ^ p)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h1y_pos p), mul_comm]
    exact hiter_le
  calc (1 + ‖y‖ ^ d) * ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖
      ≤ (2 * (1 + ‖y‖ ^ 2) ^ d) *
          (C_geom ^ p * (C_gauss * ‖L_of‖ ^ k) * ((1 + ‖y‖ ^ 2) ^ p)⁻¹) :=
        mul_le_mul hpoly_le hdiv (norm_nonneg _) (by positivity)
    _ = 2 * C_geom ^ p * (C_gauss * ‖L_of‖ ^ k) * ((1 + ‖y‖ ^ 2) ^ (N + 1))⁻¹ := by
        have hp_eq : (1 + ‖y‖ ^ 2) ^ p = (1 + ‖y‖ ^ 2) ^ d * (1 + ‖y‖ ^ 2) ^ (N + 1) := by
          dsimp only [p]; rw [add_assoc, pow_add]
        have hd_ne : (1 + ‖y‖ ^ 2) ^ d ≠ 0 := (pow_pos h1y_pos d).ne'
        rw [hp_eq, mul_inv]; field_simp

private lemma continuous_iteratedFDeriv_kolmogorovDensity
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    {t : ℝ} (ht : 0 < t) (k : ℕ) (x : KolmogorovSpace m) :
    Continuous (fun y ↦ iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) := by
  let e_of := (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv
  let L_of : KolmogorovSpace m →L[ℝ] (KolmogorovIndex m → ℝ) := e_of.toContinuousLinearMap
  have hrew : (fun y : KolmogorovSpace m ↦
        iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) =
      fun y ↦ (iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B t))
        (x - (kolmogorovExp B t).toEuclideanLin y).ofLp).compContinuousLinearMap
        (fun _ ↦ L_of) := funext fun y ↦ by
    let g_shift : (KolmogorovIndex m → ℝ) → ℝ := fun z ↦
      gaussDensity 0 (kolmogorovCov A₀ B t) (z + -((kolmogorovExp B t).toEuclideanLin y).ofLp)
    have hfun : (fun x' : KolmogorovSpace m ↦ kolmogorovDensity A₀ B x' t y 0) = g_shift ∘ L_of :=
      funext fun x' ↦ by
        simp only [Function.comp_apply, g_shift]
        rw [kolmogorovDensity_eq_gaussDensity_x ht x' y, gaussDensity_apply, gaussDensity_apply]
        simp [L_of, e_of, sub_eq_add_neg]
    have hcd1 : ContDiff ℝ ∞ g_shift :=
      (contDiff_gaussDensity 0 (kolmogorovCov A₀ B t)).comp (contDiff_id.add contDiff_const)
    rw [hfun, L_of.iteratedFDeriv_comp_right hcd1 x (by simp),
      iteratedFDeriv_comp_add_right k (-((kolmogorovExp B t).toEuclideanLin y).ofLp) (L_of x)]
    congr 2
  rw [hrew]
  have hcont_g : Continuous (iteratedFDeriv ℝ k (gaussDensity 0 (kolmogorovCov A₀ B t))) :=
    (contDiff_gaussDensity 0 (kolmogorovCov A₀ B t)).continuous_iteratedFDeriv (by simp)
  have hcont_arg : Continuous (fun y : KolmogorovSpace m ↦
      (x - (kolmogorovExp B t).toEuclideanLin y).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_const.sub
      (kolmogorovExp B t).toEuclideanLin.continuous_of_finiteDimensional)
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin k ↦ L_of)).continuous.comp (hcont_g.comp hcont_arg)

/-- **$C^\infty$ hypoelliptic smoothing** of $P_t f$ for $t > 0$ and any measurable observable $f$
of polynomial growth $|f(y)| \le M (1 + \|y\|^d)$ (in particular any bounded Borel function),
together with exact differentiation under the integral sign for all orders $k \in \mathbb{N}$. -/
theorem contDiff_and_iteratedFDeriv_kolmogorovSemigroup_of_norm_bound
    {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} {d : ℕ} (hM : 0 ≤ M) (hb : ∀ y, |f y| ≤ M * (1 + ‖y‖ ^ d)) :
    ContDiff ℝ ∞ (kolmogorovSemigroup A₀ B t f) ∧
      ∀ (k : ℕ) (x : KolmogorovSpace m),
        iteratedFDeriv ℝ k (kolmogorovSemigroup A₀ B t f) x =
          ∫ y, f y • iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x := by
  have heq_dens : kolmogorovSemigroup A₀ B t f =
      fun x ↦ ∫ y, f y • kolmogorovDensity A₀ B x t y 0 := funext fun x ↦ by
    rw [kolmogorovSemigroup_eq_integral_density hA₀ hB ht]
    refine integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  by_cases hne : Nonempty (KolmogorovIndex m)
  · have hcd_kern (y : KolmogorovSpace m) :
        ContDiff ℝ ∞ (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) := by
      have hfun : (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) =
          fun x' ↦ gaussDensity ((kolmogorovExp B t).toEuclideanLin y).ofLp
            (kolmogorovCov A₀ B t) x'.ofLp := funext fun x' ↦
        kolmogorovDensity_eq_gaussDensity_x ht x' y
      rw [hfun]
      exact (contDiff_gaussDensity _ _).comp
        (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.contDiff
    have hu (y : KolmogorovSpace m) (N : ℕ) :
        ContDiff ℝ N (fun x' ↦ f y • kolmogorovDensity A₀ B x' t y 0) :=
      ((hcd_kern y).of_le (by simp)).const_smul (f y)
    have hiter_smul (k : ℕ) (y x : KolmogorovSpace m) :
        iteratedFDeriv ℝ k (fun x' ↦ f y • kolmogorovDensity A₀ B x' t y 0) x =
          f y • iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x :=
      iteratedFDeriv_const_smul_apply (a := f y) (i := k) ((hcd_kern y).contDiffAt.of_le (by simp))
    have hmeas (k : ℕ) (x : KolmogorovSpace m) :
        AEStronglyMeasurable
          (fun y ↦ iteratedFDeriv ℝ k (fun x' ↦ f y • kolmogorovDensity A₀ B x' t y 0) x)
          volume := by
      simp_rw [hiter_smul]
      exact hf_meas.smul
        (continuous_iteratedFDeriv_kolmogorovDensity ht k x).aestronglyMeasurable
    have hdom_int : Integrable (fun y : KolmogorovSpace m ↦
        ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))) volume := by
      have hfin : (Module.finrank ℝ (KolmogorovSpace m) : ℝ) <
          (2 * (Fintype.card (KolmogorovIndex m) + 1) : ℝ) := by
        rw [finrank_euclideanSpace]; norm_cast; omega
      have h := integrable_rpow_neg_one_add_norm_sq (E := KolmogorovSpace m) (μ := volume) hfin
      convert h using 1
      ext y; congr 1; ring
    have hball_data (x₀ : KolmogorovSpace m) (k : ℕ) :
        ∃ K : ℝ, 0 ≤ K ∧ ∀ y, ∀ x ∈ Metric.ball x₀ 1,
          ‖iteratedFDeriv ℝ k (fun x' ↦ f y • kolmogorovDensity A₀ B x' t y 0) x‖ ≤
            (M * K) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by
      obtain ⟨K, hK_nn, hK⟩ := exists_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB ht x₀ d k
      refine ⟨K, hK_nn, fun y x hx ↦ ?_⟩
      rw [hiter_smul, norm_smul, Real.norm_eq_abs]
      calc |f y| * ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖
          ≤ (M * (1 + ‖y‖ ^ d)) *
              ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖ :=
            mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
        _ = M * ((1 + ‖y‖ ^ d) *
              ‖iteratedFDeriv ℝ k (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖) := by ring
        _ ≤ M * (K * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hK y x hx) hM
        _ = (M * K) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by
            ring
    rw [heq_dens]
    refine ⟨contDiff_infty.mpr fun N ↦ contDiff_iff_contDiffAt.mpr fun x₀ ↦ ?_, fun k x₀ ↦ ?_⟩
    · choose K _ hK using fun k ↦ hball_data x₀ k
      exact contDiffAt_integral_ball (R := 1) zero_lt_one (fun y ↦ hu y N)
        (fun k _ x _ ↦ hmeas k x)
        (fun k _ ↦ hdom_int.const_mul (M * K k)) (fun k _ y x hx ↦ hK k y x hx)
    · choose K _ hK using fun j ↦ hball_data x₀ j
      have h := iteratedFDeriv_integral_ball (R := 1) (N := k)
        (fun y ↦ hu y k) (fun j _ x _ ↦ hmeas j x)
        (fun j _ ↦ hdom_int.const_mul (M * K j)) (fun j _ y x hx ↦ hK j y x hx)
        le_rfl (Metric.mem_ball_self zero_lt_one)
      simpa only [hiter_smul] using h
  · rw [not_nonempty_iff] at hne
    have hsub : Subsingleton (KolmogorovSpace m) := by
      refine ⟨fun a b ↦ ?_⟩
      ext i; exact (IsEmpty.false i).elim
    have hconst (g : KolmogorovSpace m → ℝ) : g = fun _ ↦ g 0 :=
      funext fun x ↦ congrArg g (Subsingleton.elim x 0)
    refine ⟨by rw [hconst (kolmogorovSemigroup A₀ B t f)]; exact contDiff_const, fun k x ↦ ?_⟩
    cases k with
    | zero =>
      rw [heq_dens]
      have h0 : ∀ y, f y • iteratedFDeriv ℝ 0 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x =
          (continuousMultilinearCurryFin0 ℝ (KolmogorovSpace m) ℝ).symm
            (f y • kolmogorovDensity A₀ B x t y 0) := fun y ↦ by
        ext w; simp
      simp_rw [h0]
      have hcomm := ((continuousMultilinearCurryFin0 ℝ (KolmogorovSpace m) ℝ).symm.toLinearIsometry
        |>.integral_comp_comm (μ := volume) fun y ↦ f y • kolmogorovDensity A₀ B x t y 0)
      change iteratedFDeriv ℝ 0 (fun x' ↦ ∫ y, f y • kolmogorovDensity A₀ B x' t y 0) x =
        ∫ y, (continuousMultilinearCurryFin0 ℝ (KolmogorovSpace m) ℝ).symm.toLinearIsometry
          (f y • kolmogorovDensity A₀ B x t y 0)
      rw [hcomm]
      ext v; simp
    | succ k =>
      have hzero : ∀ y : KolmogorovSpace m,
          f y • iteratedFDeriv ℝ (k + 1) (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x = 0 :=
        fun y ↦ by
          ext w
          have hw0 : w 0 = 0 := Subsingleton.elim _ _
          simp [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (k + 1)) hw0]
      simp_rw [hzero]; rw [integral_zero]
      ext v
      have hv0 : v 0 = 0 := Subsingleton.elim _ _
      simp [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (k + 1)) hv0]

/-- $C^\infty$ smoothness of $P_t f$ for $t > 0$ and any measurable $f$ of polynomial growth. -/
theorem contDiff_kolmogorovSemigroup_of_norm_bound {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} {d : ℕ} (hM : 0 ≤ M) (hb : ∀ y, |f y| ≤ M * (1 + ‖y‖ ^ d)) :
    ContDiff ℝ ∞ (kolmogorovSemigroup A₀ B t f) :=
  (contDiff_and_iteratedFDeriv_kolmogorovSemigroup_of_norm_bound hA₀ hB ht hf_meas hM hb).1

/-- $C^\infty$ smoothness of $P_t f$ for $t > 0$ and any bounded measurable $f$. -/
theorem contDiff_kolmogorovSemigroup_of_bounded {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, |f y| ≤ M) :
    ContDiff ℝ ∞ (kolmogorovSemigroup A₀ B t f) :=
  contDiff_kolmogorovSemigroup_of_norm_bound hA₀ hB ht hf_meas hM (d := 0)
    fun y ↦ (hb y).trans (by linarith)

/-- First derivative of $x \mapsto h(x, t; y, 0)$ along $v \in \mathrm{KolmogorovSpace}(m)$. -/
lemma fderiv_kolmogorovDensity_apply {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (x y v : KolmogorovSpace m) :
    fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x v =
      -⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin (x - (kolmogorovExp B t).toEuclideanLin y), v⟫_ℝ *
        kolmogorovDensity A₀ B x t y 0 := by
  have hC := posDef_kolmogorovCov hA₀ hB ht
  have hsymm : (kolmogorovCov A₀ B t)ᵀ = kolmogorovCov A₀ B t := hC.isHermitian.isSymm.eq
  have hfun : (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) =
      fun x' ↦ gaussDensity ((kolmogorovExp B t).toEuclideanLin y).ofLp
        (kolmogorovCov A₀ B t) x'.ofLp := funext fun x' ↦
    kolmogorovDensity_eq_gaussDensity_x ht x' y
  have hdiff : Differentiable ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) := by
    rw [hfun]
    exact ((contDiff_gaussDensity _ _).differentiable (by simp)).comp
      (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.differentiable
  have hv : v = ∑ i : KolmogorovIndex m, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  have hterm (i : KolmogorovIndex m) :
      fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x
          (v.ofLp i • EuclideanSpace.single i (1 : ℝ)) =
        v.ofLp i * (-(((kolmogorovCov A₀ B t)⁻¹.mulVec
          (x.ofLp - ((kolmogorovExp B t).toEuclideanLin y).ofLp)) i) *
          kolmogorovDensity A₀ B x t y 0) := by
    rw [map_smul, smul_eq_mul, ← coordPartial_comp_toLp_eq_fderiv i (hdiff x)]
    have hcomp : (fun u ↦ kolmogorovDensity A₀ B (WithLp.toLp 2 u) t y 0) =
        gaussDensity ((kolmogorovExp B t).toEuclideanLin y).ofLp (kolmogorovCov A₀ B t) :=
      funext fun u ↦ kolmogorovDensity_eq_gaussDensity_x ht (WithLp.toLp 2 u) y
    rw [hcomp, coordPartial_gaussDensity hsymm i x.ofLp, ← kolmogorovDensity_eq_gaussDensity_x ht]
  simp_rw [hterm]
  rw [PiLp.inner_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, WithLp.ofLp_sub]
  ring

/-- Bismut directional vector $M_t^* v = S_t^* E(t)^* \mathcal{C}(t)^{-1} v$ in `stdGaussian`
coordinates for $t > 0$. -/
noncomputable def bismutDir {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (v : KolmogorovSpace m) : KolmogorovSpace m :=
  ((posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht))ᵀ *
    (kolmogorovExp B t)ᵀ * (kolmogorovCov A₀ B t)⁻¹).toEuclideanLin v

/-- Exact quadratic norm identity $\|M_t^* v\|^2 = \langle \mathcal{C}(t)^{-1} v, v \rangle$. -/
theorem norm_sq_bismutDir {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (v : KolmogorovSpace m) :
    ‖bismutDir hA₀ hB ht v‖ ^ 2 = ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin v, v⟫_ℝ := by
  set hCf := posDef_kolmogorovForwardCov hA₀ hB ht
  set S := posDefFactor hCf
  set hC := posDef_kolmogorovCov hA₀ hB ht
  have hC_inv_symm : ((kolmogorovCov A₀ B t)⁻¹)ᵀ = (kolmogorovCov A₀ B t)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hC.isHermitian.isSymm.eq]
  have hC_mul_inv : kolmogorovCov A₀ B t * (kolmogorovCov A₀ B t)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  rw [← real_inner_self_eq_norm_sq, bismutDir, inner_toEuclideanLin_transpose_right_calc,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hmat : (Sᵀ * (kolmogorovExp B t)ᵀ * (kolmogorovCov A₀ B t)⁻¹)ᵀ *
      (Sᵀ * (kolmogorovExp B t)ᵀ * (kolmogorovCov A₀ B t)⁻¹) = (kolmogorovCov A₀ B t)⁻¹ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hC_inv_symm]
    calc (kolmogorovCov A₀ B t)⁻¹ * (kolmogorovExp B t * S) *
            (Sᵀ * (kolmogorovExp B t)ᵀ * (kolmogorovCov A₀ B t)⁻¹)
        = (kolmogorovCov A₀ B t)⁻¹ *
            (kolmogorovExp B t * (S * Sᵀ) * (kolmogorovExp B t)ᵀ) *
            (kolmogorovCov A₀ B t)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (kolmogorovCov A₀ B t)⁻¹ * kolmogorovCov A₀ B t * (kolmogorovCov A₀ B t)⁻¹ := by
          rw [posDefFactor_mul_transpose hCf, ← kolmogorovCov_eq_conj_forward]
      _ = (kolmogorovCov A₀ B t)⁻¹ := by
          rw [Matrix.mul_assoc, hC_mul_inv, Matrix.mul_one]
  rw [hmat, real_inner_comm]

/-- **Bismut / Gaussian integration-by-parts gradient formula**: for $t > 0$ and any measurable
$f$ of polynomial growth $|f(y)| \le M (1 + \|y\|^d)$,
$\langle \nabla P_t f(x), v \rangle =
\int f(E(-t) x + S_t z) \langle M_t^* v, z \rangle \, d\gamma(z)$. -/
theorem inner_gradient_kolmogorovSemigroup_bismut {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    {f : KolmogorovSpace m → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} {d : ℕ} (hM : 0 ≤ M) (hb : ∀ y, |f y| ≤ M * (1 + ‖y‖ ^ d))
    (x v : KolmogorovSpace m) :
    ⟪gradient (kolmogorovSemigroup A₀ B t f) x, v⟫_ℝ =
      ∫ z, f ((kolmogorovExp B (-t)).toEuclideanLin x +
          (posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht)).toEuclideanLin z) *
        ⟪bismutDir hA₀ hB ht v, z⟫_ℝ ∂(stdGaussian (KolmogorovSpace m)) := by
  have h1 := (contDiff_and_iteratedFDeriv_kolmogorovSemigroup_of_norm_bound
    hA₀ hB ht hf_meas hM hb).2 1 x
  have hfderiv : fderiv ℝ (kolmogorovSemigroup A₀ B t f) x v =
      ∫ y, f y * (-⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin
        (x - (kolmogorovExp B t).toEuclideanLin y), v⟫_ℝ) *
        kolmogorovDensity A₀ B x t y 0 := by
    have hcur := congrArg (fun L ↦ L (fun _ : Fin 1 ↦ v)) h1
    simp only [iteratedFDeriv_one_apply] at hcur
    rw [hcur]
    have hint_iter : Integrable (fun y ↦ f y •
        iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) volume := by
      by_cases hne : Nonempty (KolmogorovIndex m)
      · obtain ⟨K, hK_nn, hK⟩ := exists_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB ht x d 1
        have hfin : (Module.finrank ℝ (KolmogorovSpace m) : ℝ) <
            (2 * (Fintype.card (KolmogorovIndex m) + 1) : ℝ) := by
          rw [finrank_euclideanSpace]; norm_cast; omega
        have hdom : Integrable (fun y : KolmogorovSpace m ↦
            (M * K) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)))
            volume := by
          have h := (integrable_rpow_neg_one_add_norm_sq (E := KolmogorovSpace m)
            (μ := volume) hfin).const_mul (M * K)
          convert h using 1; ext y; congr 2; ring
        have hmeas_it : AEStronglyMeasurable (fun y ↦ f y •
            iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) volume :=
          hf_meas.smul
            (continuous_iteratedFDeriv_kolmogorovDensity ht 1 x).aestronglyMeasurable
        refine hdom.mono' hmeas_it (ae_of_all _ fun y ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        calc |f y| * ‖iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖
            ≤ (M * (1 + ‖y‖ ^ d)) *
                ‖iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖ :=
              mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
          _ = M * ((1 + ‖y‖ ^ d) *
                ‖iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x‖) := by ring
          _ ≤ M * (K * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))) :=
              mul_le_mul_of_nonneg_left (hK y x (Metric.mem_ball_self zero_lt_one)) hM
          _ = (M * K) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by
              ring
      · rw [not_nonempty_iff] at hne
        have hzero : (fun y : KolmogorovSpace m ↦
            f y • iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x) = 0 :=
          funext fun y ↦ by
            ext w
            have hw0 : w 0 = 0 := by ext i; exact (IsEmpty.false i).elim
            simp [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 1) hw0]
        rw [hzero]; exact integrable_zero _ _ _
    have hcomm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ KolmogorovSpace m) ℝ
      (fun _ ↦ v)).integral_comp_comm hint_iter
    change (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ KolmogorovSpace m) ℝ
      (fun _ ↦ v)) _ = _
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change f y * iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' t y 0) x (fun _ ↦ v) = _
    rw [iteratedFDeriv_one_apply, fderiv_kolmogorovDensity_apply hA₀ hB ht x y v]; ring
  rw [inner_gradient_left, hfderiv]
  let g : KolmogorovSpace m → ℝ := fun y ↦
    f y * (-⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin
      (x - (kolmogorovExp B t).toEuclideanLin y), v⟫_ℝ)
  have hg_eq : (∫ y, g y * kolmogorovDensity A₀ B x t y 0) = kolmogorovSemigroup A₀ B t g x := by
    rw [kolmogorovSemigroup_eq_integral_density hA₀ hB ht]
    refine integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
  rw [show (∫ y, f y * (-⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin
        (x - (kolmogorovExp B t).toEuclideanLin y), v⟫_ℝ) * kolmogorovDensity A₀ B x t y 0) =
      kolmogorovSemigroup A₀ B t g x from hg_eq]
  have hg_meas : AEStronglyMeasurable g (kolmogorovMeasure A₀ B t x) := by
    have hcont_w : Continuous (fun y : KolmogorovSpace m ↦
        -⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin
          (x - (kolmogorovExp B t).toEuclideanLin y), v⟫_ℝ) := by
      have h1 : Continuous (fun y : KolmogorovSpace m ↦
          x - (kolmogorovExp B t).toEuclideanLin y) :=
        continuous_const.sub (kolmogorovExp B t).toEuclideanLin.continuous_of_finiteDimensional
      exact (((kolmogorovCov A₀ B t)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
        h1).inner continuous_const).neg
    have habs : (kolmogorovMeasure A₀ B t x) ≪ volume := by
      rw [kolmogorovMeasure_of_pos _ _ ht]; exact withDensity_absolutelyContinuous _ _
    exact (hf_meas.mono_ac habs).mul hcont_w.aestronglyMeasurable
  rw [kolmogorovSemigroup_eq_integral_stdGaussian hA₀ hB ht x hg_meas]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [g]
  congr 1
  set S := posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht)
  have hdiff : x - (kolmogorovExp B t).toEuclideanLin
      ((kolmogorovExp B (-t)).toEuclideanLin x + S.toEuclideanLin z) =
      -((kolmogorovExp B t).toEuclideanLin (S.toEuclideanLin z)) := by
    rw [map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_kolmogorovExp_neg,
      Matrix.toLpLin_one, LinearMap.id_apply, sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [hdiff, map_neg, inner_neg_left, neg_neg, bismutDir, Matrix.mul_assoc,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    real_inner_comm, inner_toEuclideanLin_transpose_right_calc, Matrix.transpose_transpose,
    inner_toEuclideanLin_transpose_right_calc, Matrix.transpose_transpose]
  have hC_inv_symm : ((kolmogorovCov A₀ B t)⁻¹)ᵀ = (kolmogorovCov A₀ B t)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (posDef_kolmogorovCov hA₀ hB ht).isHermitian.isSymm.eq]
  rw [inner_toEuclideanLin_transpose_right_calc, hC_inv_symm, real_inner_comm]

/-! ### 3. Synchronous-Coupling Gradient Commutation -/

/-- Integrability of any continuous polynomial-growth function against `stdGaussian`. -/
lemma integrable_stdGaussian_of_norm_bound {f : KolmogorovSpace m → ℝ}
    (hf_cont : Continuous f) {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C)
    (hb : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ d)) :
    Integrable f (stdGaussian (KolmogorovSpace m)) := by
  rw [← map_pi_eq_stdGaussian, integrable_map_measure hf_cont.aestronglyMeasurable
    (PiLp.continuous_toLp 2 _).measurable.aemeasurable, ← gaussianRefMeasure_def]
  refine integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
    (hf_cont.comp (PiLp.continuous_toLp 2 _)) ?_
  rw [hasPolynomialGrowth_iff]
  let N : ℝ := max 1 (Fintype.card (KolmogorovIndex m) : ℝ)
  have hN : 1 ≤ N := le_max_left _ _
  have hnorm_le (u : KolmogorovIndex m → ℝ) : ‖WithLp.toLp 2 u‖ ≤ Real.sqrt N * ‖u‖ := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ N * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : KolmogorovIndex m, ‖u i‖ ^ 2
          ≤ ∑ _i : KolmogorovIndex m, ‖u‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
        _ = (Fintype.card (KolmogorovIndex m) : ℝ) * ‖u‖ ^ 2 := by simp
        _ ≤ N * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at hs
  refine ⟨C * (Real.sqrt N) ^ d, d, by positivity, fun u ↦ ?_⟩
  have hpow : ‖WithLp.toLp 2 u‖ ^ d ≤ (Real.sqrt N) ^ d * ‖u‖ ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le u) d
  have h1 : 1 ≤ (Real.sqrt N) ^ d := one_le_pow₀ (by rw [Real.one_le_sqrt]; exact hN)
  calc |f (WithLp.toLp 2 u)| ≤ C * (1 + ‖WithLp.toLp 2 u‖ ^ d) := hb _
    _ ≤ C * ((Real.sqrt N) ^ d + (Real.sqrt N) ^ d * ‖u‖ ^ d) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 hpow) hC_nn
    _ = C * (Real.sqrt N) ^ d * (1 + ‖u‖ ^ d) := by ring

/-- **Synchronous-coupling Fréchet derivative commutation**: for $t \ge 0$ and any $C^1$ function
$f$ whose value and derivative have polynomial growth,
$D(P_t f)(x)(v) = \int \langle \nabla f(y), E(-t) v \rangle \, d\mu_{t, x}(y)$. -/
theorem hasFDerivAt_kolmogorovSemigroup_comm {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 ≤ t)
    {f : KolmogorovSpace m → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C)
    (hb_f : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ d))
    (hb_df : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ d))
    (x : KolmogorovSpace m) :
    HasFDerivAt (kolmogorovSemigroup A₀ B t f)
      ((InnerProductSpace.toDual ℝ (KolmogorovSpace m))
        (∫ y, ((kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f y))
          ∂(kolmogorovMeasure A₀ B t x))) x := by
  have hdf : Differentiable ℝ f := hf.differentiable one_ne_zero
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [neg_zero, kolmogorovExp_zero, Matrix.transpose_one, Matrix.toLpLin_one,
      LinearMap.id_apply, kolmogorovMeasure_zero, integral_dirac]
    have hfun : kolmogorovSemigroup A₀ B 0 f = f := funext fun y ↦ kolmogorovSemigroup_zero _ _ f y
    rw [hfun]
    have hdual :
        (InnerProductSpace.toDual ℝ (KolmogorovSpace m)) (gradient f x) = fderiv ℝ f x := by
      ext v; rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left]
    rw [hdual]
    exact (hdf x).hasFDerivAt
  · set S := posDefFactor (posDef_kolmogorovForwardCov hA₀ hB ht_pos)
    let EnegL : KolmogorovSpace m →L[ℝ] KolmogorovSpace m :=
      (kolmogorovExp B (-t)).toEuclideanLin.toContinuousLinearMap
    let SL : KolmogorovSpace m →L[ℝ] KolmogorovSpace m := S.toEuclideanLin.toContinuousLinearMap
    let φ : KolmogorovSpace m → KolmogorovSpace m → KolmogorovSpace m :=
      fun x' z ↦ (kolmogorovExp B (-t)).toEuclideanLin x' + S.toEuclideanLin z
    have hfun : kolmogorovSemigroup A₀ B t f =
        fun x' ↦ ∫ z, f (φ x' z) ∂(stdGaussian (KolmogorovSpace m)) := funext fun x' ↦
      kolmogorovSemigroup_eq_integral_stdGaussian hA₀ hB ht_pos x'
        hf.continuous.aestronglyMeasurable
    rw [hfun]
    let R_x : ℝ := ‖EnegL‖ * (‖x‖ + 1)
    let bound : KolmogorovSpace m → ℝ := fun z ↦
      (C * ‖EnegL‖) * (1 + (R_x + ‖SL‖ * ‖z‖) ^ d)
    have hbound_cont : Continuous bound := by
      dsimp only [bound]; fun_prop
    have hbound_int : Integrable bound (stdGaussian (KolmogorovSpace m)) := by
      set A_c : ℝ := max 1 (R_x + ‖SL‖)
      refine integrable_stdGaussian_of_norm_bound hbound_cont
        (C := (C * ‖EnegL‖) * (2 * (2 * A_c) ^ d)) (d := d) (by positivity) fun z ↦ ?_
      have hnn : 0 ≤ bound z := by dsimp only [bound]; positivity
      rw [abs_of_nonneg hnn]
      have hlin : R_x + ‖SL‖ * ‖z‖ ≤ A_c * (1 + ‖z‖) := by
        have h1 : R_x ≤ A_c := le_trans (le_add_of_nonneg_right (norm_nonneg SL)) (le_max_right _ _)
        have h2 : ‖SL‖ ≤ A_c := le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _)
        nlinarith [norm_nonneg z]
      have hpow : (R_x + ‖SL‖ * ‖z‖) ^ d ≤ (2 * A_c) ^ d * (1 + ‖z‖ ^ d) := by
        have hmax : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
          linarith [le_max_left (1 : ℝ) ‖z‖, le_max_right (1 : ℝ) ‖z‖]
        calc (R_x + ‖SL‖ * ‖z‖) ^ d ≤ (A_c * (1 + ‖z‖)) ^ d :=
              pow_le_pow_left₀ (by positivity) hlin d
          _ ≤ (A_c * (2 * max 1 ‖z‖)) ^ d :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left hmax (by positivity)) d
          _ = (2 * A_c) ^ d * (max 1 ‖z‖) ^ d := by rw [← mul_pow]; ring_nf
          _ ≤ (2 * A_c) ^ d * (1 + ‖z‖ ^ d) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total 1 ‖z‖ with h | h
              · rw [max_eq_right h]; linarith
              · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg z) d]
      have h1 : 1 ≤ (2 * A_c) ^ d :=
        one_le_pow₀ (by linarith [le_max_left (1 : ℝ) (R_x + ‖SL‖)])
      have h1z : 1 + (R_x + ‖SL‖ * ‖z‖) ^ d ≤ 2 * (2 * A_c) ^ d * (1 + ‖z‖ ^ d) := by
        nlinarith [pow_nonneg (norm_nonneg z) d]
      dsimp only [bound]
      calc (C * ‖EnegL‖) * (1 + (R_x + ‖SL‖ * ‖z‖) ^ d)
          ≤ (C * ‖EnegL‖) * (2 * (2 * A_c) ^ d * (1 + ‖z‖ ^ d)) :=
            mul_le_mul_of_nonneg_left h1z (by positivity)
        _ = (C * ‖EnegL‖) * (2 * (2 * A_c) ^ d) * (1 + ‖z‖ ^ d) := by ring
    let F' : KolmogorovSpace m → KolmogorovSpace m → KolmogorovSpace m →L[ℝ] ℝ :=
      fun x' z ↦ (fderiv ℝ f (φ x' z)).comp EnegL
    have hcont_φ (x' : KolmogorovSpace m) : Continuous (φ x') :=
      continuous_const.add SL.continuous
    have hF_int : Integrable (fun z ↦ f (φ x z)) (stdGaussian (KolmogorovSpace m)) := by
      have hmap := integrable_kolmogorovMeasure_of_norm_bound hA₀ hB t x hf.continuous hC_nn hb_f
      rw [kolmogorovMeasure_eq_map_stdGaussian hA₀ hB ht_pos] at hmap
      exact (integrable_map_measure hf.continuous.aestronglyMeasurable
        (hcont_φ x).measurable.aemeasurable).mp hmap
    have hF'_cont : Continuous (F' x) := by
      have hcd_fderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
      let pre : (KolmogorovSpace m →L[ℝ] ℝ) →L[ℝ] (KolmogorovSpace m →L[ℝ] ℝ) :=
        ContinuousLinearMap.compL ℝ (KolmogorovSpace m) (KolmogorovSpace m) ℝ |>.flip EnegL
      exact pre.continuous.comp (hcd_fderiv.comp (hcont_φ x))
    have hdiff_pt (z : KolmogorovSpace m) (x' : KolmogorovSpace m) :
        HasFDerivAt (fun w ↦ f (φ w z)) (F' x' z) x' := by
      have hφ_deriv : HasFDerivAt (fun w ↦ φ w z) EnegL x' :=
        EnegL.hasFDerivAt.add_const (S.toEuclideanLin z)
      exact (hdf (φ x' z)).hasFDerivAt.comp x' hφ_deriv
    have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x 1)
      (F := fun x' z ↦ f (φ x' z)) (F' := F') (bound := bound)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      (Filter.Eventually.of_forall fun x' ↦ (hf.continuous.comp (hcont_φ x')).aestronglyMeasurable)
      hF_int hF'_cont.aestronglyMeasurable
      (ae_of_all _ fun z x' hx' ↦ by
        have hx'_le : ‖x'‖ ≤ ‖x‖ + 1 := by
          have h1 : ‖x' - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
          have h2 := norm_add_le (x' - x) x
          rw [sub_add_cancel] at h2; linarith
        have hφ_le : ‖φ x' z‖ ≤ R_x + ‖SL‖ * ‖z‖ := by
          have h1 : ‖EnegL‖ * ‖x'‖ ≤ ‖EnegL‖ * (‖x‖ + 1) :=
            mul_le_mul_of_nonneg_left hx'_le (norm_nonneg _)
          calc ‖φ x' z‖ ≤ ‖EnegL x'‖ + ‖SL z‖ := norm_add_le _ _
            _ ≤ ‖EnegL‖ * ‖x'‖ + ‖SL‖ * ‖z‖ := add_le_add (EnegL.le_opNorm _) (SL.le_opNorm _)
            _ ≤ R_x + ‖SL‖ * ‖z‖ := by dsimp only [R_x]; linarith
        have hpow_le : 1 + ‖φ x' z‖ ^ d ≤ 1 + (R_x + ‖SL‖ * ‖z‖) ^ d := by
          linarith [pow_le_pow_left₀ (norm_nonneg _) hφ_le d]
        calc ‖F' x' z‖ ≤ ‖fderiv ℝ f (φ x' z)‖ * ‖EnegL‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (C * (1 + ‖φ x' z‖ ^ d)) * ‖EnegL‖ :=
              mul_le_mul_of_nonneg_right (hb_df _) (norm_nonneg _)
          _ ≤ (C * (1 + (R_x + ‖SL‖ * ‖z‖) ^ d)) * ‖EnegL‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC_nn) (norm_nonneg _)
          _ = bound z := by dsimp only [bound]; ring)
      hbound_int (ae_of_all _ fun z x' _ ↦ hdiff_pt z x')
    convert hmain using 1
    have hgrad_eq : ∀ z : KolmogorovSpace m,
        F' x z = (InnerProductSpace.toDual ℝ (KolmogorovSpace m))
          ((kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f (φ x z))) := fun z ↦ by
      ext v
      simp only [F', ContinuousLinearMap.comp_apply, EnegL, LinearMap.coe_toContinuousLinearMap']
      rw [InnerProductSpace.toDual_apply_apply, ← inner_gradient_left,
        inner_toEuclideanLin_transpose_right_calc, Matrix.transpose_transpose]
    simp_rw [hgrad_eq]
    have hdual_comm :=
      (InnerProductSpace.toDual ℝ (KolmogorovSpace m)).toLinearIsometry.integral_comp_comm
        (μ := stdGaussian (KolmogorovSpace m))
        (fun z ↦ (kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f (φ x z)))
    have hmap_eq :
        ∫ y, (kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f y) ∂(kolmogorovMeasure A₀ B t x) =
        ∫ z, (kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f (φ x z))
          ∂(stdGaussian (KolmogorovSpace m)) := by
      rw [kolmogorovMeasure_eq_map_stdGaussian hA₀ hB ht_pos]
      have hcont_g : Continuous (fun y : KolmogorovSpace m ↦
          (kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f y)) := by
        have hcg : Continuous (gradient f) :=
          (InnerProductSpace.toDual ℝ (KolmogorovSpace m)).symm.continuous.comp
            (hf.continuous_fderiv one_ne_zero)
        exact (kolmogorovExp B (-t))ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp hcg
      exact integral_map (hcont_φ x).measurable.aemeasurable hcont_g.aestronglyMeasurable
    rw [hmap_eq]
    exact hdual_comm.symm

/-- Directional synchronous-coupling gradient commutation:
$\langle \nabla P_t f(x), v \rangle = P_t(\langle \nabla f, E(-t) v \rangle)(x)$ for $t \ge 0$
and $C^1$ observables with polynomial value and gradient growth. -/
theorem inner_gradient_kolmogorovSemigroup_comm {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 ≤ t)
    {f : KolmogorovSpace m → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} {d : ℕ} (hC_nn : 0 ≤ C)
    (hb_f : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ d))
    (hb_df : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ d))
    (x v : KolmogorovSpace m) :
    ⟪gradient (kolmogorovSemigroup A₀ B t f) x, v⟫_ℝ =
      kolmogorovSemigroup A₀ B t
        (fun y ↦ ⟪gradient f y, (kolmogorovExp B (-t)).toEuclideanLin v⟫_ℝ) x := by
  have hd := hasFDerivAt_kolmogorovSemigroup_comm hA₀ hB ht hf hC_nn hb_f hb_df x
  rw [inner_gradient_left, hd.fderiv, InnerProductSpace.toDual_apply_apply,
    kolmogorovSemigroup_apply]
  have hint : Integrable (fun y : KolmogorovSpace m ↦
      (kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f y)) (kolmogorovMeasure A₀ B t x) := by
    let EtL : KolmogorovSpace m →L[ℝ] KolmogorovSpace m :=
      (kolmogorovExp B (-t))ᵀ.toEuclideanLin.toContinuousLinearMap
    have hcont_g : Continuous (fun y : KolmogorovSpace m ↦
        (kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f y)) :=
      EtL.continuous.comp ((InnerProductSpace.toDual ℝ (KolmogorovSpace m)).symm.continuous.comp
        (hf.continuous_fderiv one_ne_zero))
    have hdom_int := integrable_kolmogorovMeasure_of_norm_bound hA₀ hB t x
      (f := fun y ↦ (‖EtL‖ * C) * (1 + ‖y‖ ^ d)) (by fun_prop) (C := ‖EtL‖ * C) (k := d)
      (by positivity) fun y ↦ by rw [abs_of_nonneg (by positivity)]
    refine hdom_int.mono' hcont_g.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hgn : ‖gradient f y‖ = ‖fderiv ℝ f y‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    calc ‖(kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f y)‖
        ≤ ‖EtL‖ * ‖gradient f y‖ := EtL.le_opNorm _
      _ = ‖EtL‖ * ‖fderiv ℝ f y‖ := by rw [hgn]
      _ ≤ ‖EtL‖ * (C * (1 + ‖y‖ ^ d)) := mul_le_mul_of_nonneg_left (hb_df y) (norm_nonneg _)
      _ = (‖EtL‖ * C) * (1 + ‖y‖ ^ d) := by ring
  have hcomm := (innerSL ℝ v).integral_comp_comm hint
  rw [real_inner_comm, ← show (innerSL ℝ v) _ = ⟪v, _⟫_ℝ from rfl, ← hcomm]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change ⟪v, (kolmogorovExp B (-t))ᵀ.toEuclideanLin (gradient f y)⟫_ℝ = _
  rw [real_inner_comm, inner_toEuclideanLin_transpose_right_calc, Matrix.transpose_transpose]

/-- Globally Lipschitz $C^1$ functions satisfy linear polynomial growth bounds on both $f$ and
`fderiv ℝ f`. -/
lemma norm_bounds_of_lipschitzWith {f : KolmogorovSpace m → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K f) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ y, |f y| ≤ C * (1 + ‖y‖ ^ 1)) ∧
      (∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ 1)) := by
  refine ⟨max |f 0| (K : ℝ), by positivity, fun y ↦ ?_, fun y ↦ ?_⟩
  · have hdist : |f y - f 0| ≤ (K : ℝ) * ‖y‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hlip.dist_le_mul y 0
    have htri : |f y| ≤ |f 0| + |f y - f 0| := by
      have := abs_add_le (f 0) (f y - f 0); simpa using this
    have h1 : |f 0| ≤ max |f 0| (K : ℝ) := le_max_left _ _
    have h2 : (K : ℝ) ≤ max |f 0| (K : ℝ) := le_max_right _ _
    rw [pow_one]
    nlinarith [norm_nonneg y]
  · have hdf_le : ‖fderiv ℝ f y‖ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitz ℝ hlip
    have h2 : (K : ℝ) ≤ max |f 0| (K : ℝ) := le_max_right _ _
    have hnn : 0 ≤ max |f 0| (K : ℝ) := by positivity
    rw [pow_one]
    nlinarith [norm_nonneg y]

/-- $C^2$ functions with bounded second derivative `‖iteratedFDeriv ℝ 2 f y‖ ≤ M` satisfy quadratic
polynomial growth bounds on both $f$ and `fderiv ℝ f`. -/
lemma norm_bounds_of_bounded_second_deriv {f : KolmogorovSpace m → ℝ} (hf : ContDiff ℝ 2 f)
    {M : ℝ} (hM : 0 ≤ M) (hb2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ y, |f y| ≤ C * (1 + ‖y‖ ^ 2)) ∧
      (∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖ ^ 2)) := by
  have hdf_lip : ∀ y, ‖fderiv ℝ f y - fderiv ℝ f 0‖ ≤ M * ‖y‖ := fun y ↦ by
    have hcd1 : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have hbd : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := fun z ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have heq : fderiv ℝ (fderiv ℝ f) z u v = iteratedFDeriv ℝ 2 f z ![u, v] := by
        rw [iteratedFDeriv_two_apply]; rfl
      rw [heq]
      have hle := (iteratedFDeriv ℝ 2 f z).le_opNorm ![u, v]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
      calc ‖iteratedFDeriv ℝ 2 f z ![u, v]‖
          ≤ ‖iteratedFDeriv ℝ 2 f z‖ * (‖u‖ * ‖v‖) := hle
        _ ≤ M * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right (hb2 z) (by positivity)
        _ = M * ‖u‖ * ‖v‖ := by ring
    simpa [sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hcd1 z) (fun z _ ↦ hbd z) convex_univ (Set.mem_univ 0) (Set.mem_univ y)
  have hdf_bound : ∀ y, ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f 0‖ + M * ‖y‖ := fun y ↦ by
    have h := norm_add_le (fderiv ℝ f y - fderiv ℝ f 0) (fderiv ℝ f 0)
    rw [sub_add_cancel] at h
    linarith [hdf_lip y]
  have hf_bound : ∀ y, |f y| ≤ |f 0| + ‖fderiv ℝ f 0‖ * ‖y‖ + M * ‖y‖ ^ 2 := fun y ↦ by
    have hdf_diff : Differentiable ℝ f := hf.differentiable two_ne_zero
    have hseg : ∀ z ∈ segment ℝ (0 : KolmogorovSpace m) y,
        ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f 0‖ + M * ‖y‖ := fun z hz ↦ by
      rw [segment_eq_image] at hz
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
      have hnorm : ‖(1 - t) • (0 : KolmogorovSpace m) + t • y‖ ≤ ‖y‖ := by
        simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg ht0]
        nlinarith [norm_nonneg y]
      have h1 := hdf_bound ((1 - t) • (0 : KolmogorovSpace m) + t • y)
      nlinarith
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := segment ℝ (0 : KolmogorovSpace m) y)
      (fun z _ ↦ hdf_diff z) hseg (convex_segment _ _) (left_mem_segment _ _ _)
      (right_mem_segment _ _ _)
    simp only [Real.norm_eq_abs, sub_zero] at hmv
    have htri : |f y| ≤ |f 0| + |f y - f 0| := by
      have := abs_add_le (f 0) (f y - f 0); simpa using this
    nlinarith [norm_nonneg y]
  set C := |f 0| + ‖fderiv ℝ f 0‖ + M
  refine ⟨C, by positivity, fun y ↦ ?_, fun y ↦ ?_⟩
  · have hny : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have h1 := hf_bound y
    dsimp only [C]
    nlinarith [norm_nonneg (fderiv ℝ f 0), abs_nonneg (f 0), sq_nonneg ‖y‖]
  · have hny : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have h1 := hdf_bound y
    dsimp only [C]
    nlinarith [norm_nonneg (fderiv ℝ f 0), abs_nonneg (f 0), sq_nonneg ‖y‖]

end SmoothnessAndBismut

end Papers.arxiv_2411_13788

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunima Bhattacharya, Micah Warren, Daniel
   Weser, "A Liouville type theorem for ancient Lagrangian mean curvature flows",
   arXiv:2407.12733, https://arxiv.org/abs/2407.12733, DOI:
   https://doi.org/10.1080/03605302.2024.2439351. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12733.HeightBound

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Hessian

/-!
# Forward-in-Time Oscillation-to-Gradient Bounds for Convex Potential Lagrangian Mean Curvature Flow

This module formalizes the second half of Section 3 (*Oscillation and gradient bounds forward in
time*) of Arunima Bhattacharya, Micah Warren, and Daniel Weser, *A Liouville type theorem for
ancient Lagrangian mean curvature flows* (`arxiv.tex`, lines
376–400), proved under standard Lean axioms:

1. **Convexity-Hessian equivalence on balls and spatial convex gradient bound**
   (`hessianMatrix_posSemidef_of_convexOn`, `hessianMatrix_posSemidef_of_convexOn_ball`,
   `convexOn_closedBall_of_hessianMatrix_posSemidef`, `norm_gradient_le_of_convexOn_closedBall`):
   bridging `ConvexOn ℝ` and positive semidefiniteness of `TauCeti.PDE.hessianMatrix`, and proving
   $\lVert \nabla f(x) \rVert \le \frac{K}{R}$ on $\overline{B}_1(0)$ from oscillation $K$ on
   $\overline{B}_{R+1}(0)$.
2. **Forward-in-time interior gradient bounds**
   (`lagrangian_gradient_bound_of_oscillation`,
   `lagrangian_gradient_bound_of_oscillation_of_contDiff`,
   `lagrangian_gradient_bound_of_oscillation_of_convexOn`,
   `lagrangian_gradient_bound_of_oscillation_ball`,
   `lagrangian_gradient_bound_of_oscillation_ball_of_convexOn`): spatial gradient control
   $\lVert \nabla u(t, x) \rVert \le \frac{1}{R}\bigl(M + \arctan(\frac{\pi}{R^2})\bigr)$ on
   $[0, \frac{1}{n}] \times \overline{B}_1(0)$ for convex solutions of
   $\partial_t u = \Theta(D^2_x u) - \Theta_0$ on closed and open cylinders of radius $2R + 1$.
3. **Active non-vacuity witness on `Fin 2`**
   (`lagrangian_oscillation_gradient_fin2_witness`): a smooth strictly convex quadratic potential
   on $\mathbb{R} \times \mathbb{R}^2$ actively satisfying both the forward-in-time height bound
   and the oscillation-to-gradient bound with strictly positive speed and unit gradient.

## Main declarations

- **Convexity & spatial gradient estimate**: `hessianMatrix_posSemidef_of_convexOn`,
  `hessianMatrix_posSemidef_of_convexOn_ball`, `convexOn_closedBall_of_hessianMatrix_posSemidef`,
  `norm_gradient_le_of_convexOn_closedBall`.
- **Forward-in-time gradient bounds**: `lagrangian_gradient_bound_of_oscillation`,
  `lagrangian_gradient_bound_of_oscillation_of_contDiff`,
  `lagrangian_gradient_bound_of_oscillation_of_convexOn`,
  `lagrangian_gradient_bound_of_oscillation_ball`,
  `lagrangian_gradient_bound_of_oscillation_ball_of_convexOn`.
- **Witness**: `lagrangian_oscillation_gradient_fin2_witness`.

## Source correspondence

Corresponds to Section 3, Corollary 3.1 (`lines 376–399`) of `arxiv.tex`:
- Spatial convex oscillation-to-gradient step (`lines 398–399`):
  `hessianMatrix_posSemidef_of_convexOn_ball`, `convexOn_closedBall_of_hessianMatrix_posSemidef`,
  `norm_gradient_le_of_convexOn_closedBall`.
- Corollary 3.1 (`lines 376–399`):
  `lagrangian_gradient_bound_of_oscillation`,
  `lagrangian_gradient_bound_of_oscillation_of_contDiff`,
  `lagrangian_gradient_bound_of_oscillation_of_convexOn`,
  `lagrangian_gradient_bound_of_oscillation_ball`,
  `lagrangian_gradient_bound_of_oscillation_ball_of_convexOn`,
  `lagrangian_oscillation_gradient_fin2_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12733

open CurvatureFlow Filter Function Matrix Metric Set Topology TauCeti
open scoped ContDiff Gradient MatrixOrder RealInnerProductSpace

/-! ### Convexity-Hessian bridges and spatial convex oscillation-to-gradient bound -/

section ConvexGradientEstimate

private lemma euc_basis_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_snd_self_eq_sum_hessianMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (y v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ f) y v v =
      ∑ i : Fin n, ∑ j : Fin n, TauCeti.PDE.hessianMatrix f y i j * v i * v j := by
  conv_lhs => arg 1; rw [euc_basis_sum v]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  conv_lhs => arg 2; rw [euc_basis_sum v]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, TauCeti.PDE.hessianMatrix_apply]
  ring

/-- If $f : \mathbb{R}^n \to \mathbb{R}$ is convex on a neighborhood $s$ of $x$ and $C^2$ at $x$,
then its coordinate Hessian matrix $D^2 f(x)$ is positive semidefinite. -/
theorem hessianMatrix_posSemidef_of_convexOn {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf_conv : ConvexOn ℝ s f) (hx : s ∈ 𝓝 x) (hf_cd : ContDiffAt ℝ 2 f x) :
    (TauCeti.PDE.hessianMatrix f x).PosSemidef := by
  let L_iso := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  let H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L_iso.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf_cd.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy ↦
      hy.differentiableAt (by decide)
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf_cd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hH : HasFDerivAt (gradient f) H x :=
    L_iso.toContinuousLinearMap.hasFDerivAt.comp x hfd2.hasFDerivAt
  have hpos : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive :=
    hf_conv.isPositive_of_hasFDerivAt_gradient hx hd hH
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (TauCeti.PDE.hessianMatrix_isSymm hf_cd)) fun w ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have hinner : 0 ≤ ⟪H v, v⟫ := hpos.inner_nonneg_left v
  change 0 ≤ ⟪L_iso (fderiv ℝ (fderiv ℝ f) x v), v⟫ at hinner
  rw [InnerProductSpace.toDual_symm_apply, fderiv_snd_self_eq_sum_hessianMatrix] at hinner
  have heq : star w ⬝ᵥ (TauCeti.PDE.hessianMatrix f x *ᵥ w) =
      ∑ i : Fin n, ∑ j : Fin n, TauCeti.PDE.hessianMatrix f x i j * v i * v j := by
    simp only [v, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact heq ▸ hinner

/-- If $f : \mathbb{R}^n \to \mathbb{R}$ is convex on an open ball $B_r(x_0)$ and $C^2$ at
$x \in B_r(x_0)$, then its coordinate Hessian matrix $D^2 f(x)$ is positive semidefinite. -/
theorem hessianMatrix_posSemidef_of_convexOn_ball {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ (Metric.ball x₀ r) f) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ r) (hf_cd : ContDiffAt ℝ 2 f x) :
    (TauCeti.PDE.hessianMatrix f x).PosSemidef :=
  hessianMatrix_posSemidef_of_convexOn hf_conv (Metric.isOpen_ball.mem_nhds hx) hf_cd

/-- A function continuous on $\overline{B}_r(0)$ that is $C^2$ with positive-semidefinite
coordinate Hessian matrix on the open ball $B_r(0)$ is convex on $\overline{B}_r(0)$. -/
theorem convexOn_closedBall_of_hessianMatrix_posSemidef {n : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 r))
    (hf_hess : ∀ y ∈ Metric.ball 0 r,
      ContDiffAt ℝ 2 f y ∧ (TauCeti.PDE.hessianMatrix f y).PosSemidef) :
    ConvexOn ℝ (Metric.closedBall 0 r) f := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [Metric.closedBall_eq_empty.mpr hr_neg]
    exact ⟨convex_empty, fun _ hx ↦ False.elim hx⟩
  · refine ⟨convex_closedBall 0 0, fun x hx y hy a b _ _ hab ↦ ?_⟩
    rw [Metric.closedBall_zero] at hx hy
    subst hx; subst hy
    rw [smul_zero, smul_zero, add_zero]
    simp only [smul_eq_mul, ← add_mul, hab, one_mul, le_rfl]
  · let L_iso := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    let H : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun y ↦ L_iso.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) y)
    have hconv_ball : ConvexOn ℝ (Metric.ball 0 r) f := by
      refine TauCeti.convexOn_of_hasFDerivAt_gradient (H := H) (convex_ball 0 r) isOpen_ball
        (fun y hy ↦ (hf_hess y hy).1.differentiableAt (by decide))
        (fun y hy ↦ ?_) (fun y hy v ↦ ?_)
      · have hfd2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
          (((hf_hess y hy).1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
        exact L_iso.toContinuousLinearMap.hasFDerivAt.comp y hfd2.hasFDerivAt
      · change 0 ≤ ⟪L_iso (fderiv ℝ (fderiv ℝ f) y v), v⟫
        rw [InnerProductSpace.toDual_symm_apply, fderiv_snd_self_eq_sum_hessianMatrix]
        have hpsd := (hf_hess y hy).2.dotProduct_mulVec_nonneg v.ofLp
        have heq : star v.ofLp ⬝ᵥ (TauCeti.PDE.hessianMatrix f y *ᵥ v.ofLp) =
            ∑ i : Fin n, ∑ j : Fin n, TauCeti.PDE.hessianMatrix f y i j * v i * v j := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        exact heq ▸ hpsd
    refine ⟨convex_closedBall 0 r, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsmul_ball : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        ∀ s ∈ Set.Ioo (0 : ℝ) 1, s • z ∈ Metric.ball 0 r := fun z hz s hs ↦ by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
      calc s * ‖z‖ ≤ s * r := mul_le_mul_of_nonneg_left hz hs.1.le
        _ < 1 * r := mul_lt_mul_of_pos_right hs.2 hr_pos
        _ = r := one_mul r
    have htend_smul : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Tendsto (fun s : ℝ ↦ f (s • z)) (𝓝[<] (1 : ℝ)) (𝓝 (f z)) := fun z hz ↦ by
      have hcont_sz : Continuous (fun s : ℝ ↦ s • z) := continuous_id.smul continuous_const
      have ht_nhds : Tendsto (fun s : ℝ ↦ s • z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
        simpa only [one_smul] using (hcont_sz.tendsto 1).mono_left nhdsWithin_le_nhds
      have ht_within : Tendsto (fun s : ℝ ↦ s • z) (𝓝[<] (1 : ℝ))
          (𝓝[Metric.closedBall 0 r] z) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨ht_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
        exact Metric.ball_subset_closedBall (hsmul_ball z hz s hs)
      exact (hf_cont z hz).tendsto.comp ht_within
    have hcomb_mem : a • x + b • y ∈ Metric.closedBall 0 r :=
      (convex_closedBall 0 r) hx hy ha hb hab
    have hlhs := htend_smul (a • x + b • y) hcomb_mem
    have hrhs : Tendsto (fun s : ℝ ↦ a * f (s • x) + b * f (s • y)) (𝓝[<] (1 : ℝ))
        (𝓝 (a * f x + b * f y)) :=
      ((htend_smul x hx).const_mul a).add ((htend_smul y hy).const_mul b)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hseg : s • (a • x + b • y) = a • (s • x) + b • (s • y) := by
      rw [smul_add, smul_comm s a, smul_comm s b]
    rw [hseg]
    simpa only [smul_eq_mul] using
      hconv_ball.2 (hsmul_ball x hx s hs) (hsmul_ball y hy s hs) ha hb hab

/-- **Spatial convex oscillation-to-gradient bound**: if $R > 0$, $f$ is convex on
$\overline{B}_{R+1}(0)$, differentiable at $x \in \overline{B}_1(0)$, and has oscillation at most
$K$ on $\overline{B}_{R+1}(0)$, then $\lVert \nabla f(x) \rVert \le \frac{K}{R}$. -/
theorem norm_gradient_le_of_convexOn_closedBall {n : ℕ} {R K : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ (Metric.closedBall 0 (R + 1)) f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 1)
    (hf_diff : DifferentiableAt ℝ f x)
    (hosc : ∀ y₁ ∈ Metric.closedBall 0 (R + 1), ∀ y₂ ∈ Metric.closedBall 0 (R + 1),
      f y₁ - f y₂ ≤ K) :
    ‖gradient f x‖ ≤ K / R := by
  have hK_nn : 0 ≤ K := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 (R + 1) :=
      Metric.mem_closedBall_self (by positivity)
    linarith [hosc 0 h0_mem 0 h0_mem]
  let g := gradient f x
  by_cases hg0 : g = 0
  · change ‖g‖ ≤ K / R; rw [hg0, norm_zero]; exact div_nonneg hK_nn hR.le
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let e : EuclideanSpace ℝ (Fin n) := ‖g‖⁻¹ • g
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hg_pos).le, inv_mul_cancel₀ hg_pos.ne']
    let y : EuclideanSpace ℝ (Fin n) := x + R • e
    have hx_R1 : x ∈ Metric.closedBall 0 (R + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hx
    have hy_R1 : y ∈ Metric.closedBall 0 (R + 1) := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      calc ‖x + R • e‖ ≤ ‖x‖ + ‖R • e‖ := norm_add_le _ _
        _ = ‖x‖ + R * ‖e‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
        _ ≤ R + 1 := by rw [he_norm]; linarith
    have hconv_1d : ConvexOn ℝ (Set.Icc 0 1) (fun s : ℝ ↦ f (AffineMap.lineMap x y s)) :=
      (hf_conv.comp_affineMap (AffineMap.lineMap x y)).subset
        (fun _ hs ↦ hf_conv.1.lineMap_mem hx_R1 hy_R1 hs) (convex_Icc 0 1)
    have hderiv_0 : HasDerivAt (fun s : ℝ ↦ f (AffineMap.lineMap x y s)) (R * ‖g‖) 0 := by
      have hfd : HasFDerivAt f (fderiv ℝ f x) (AffineMap.lineMap x y (0 : ℝ)) := by
        simpa only [AffineMap.lineMap_apply_zero] using hf_diff.hasFDerivAt
      refine (hfd.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap).congr_deriv ?_
      have hyx : y - x = (R * ‖g‖⁻¹) • g := by
        dsimp only [y, e]; rw [add_sub_cancel_left, smul_smul]
      rw [show fderiv ℝ f x (y - x) = ⟪g, y - x⟫ by
          dsimp only [g]; rw [gradient, InnerProductSpace.toDual_symm_apply],
        hyx, inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hg_pos.ne']
    have hslope := hconv_1d.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv_0
    rw [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
      div_one] at hslope
    exact (le_div_iff₀ hR).mpr (by linarith [hosc y hy_R1 x hx_R1])

end ConvexGradientEstimate

/-! ### Forward-in-time interior gradient bounds on closed and open cylinders -/

section OscillationGradientBound

private lemma spatialHessianMatrix_add_const_right {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (c t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.spatialHessianMatrix (fun s y ↦ f s y + c) t x =
      TauCeti.PDE.spatialHessianMatrix f t x := by
  ext i j
  rw [TauCeti.PDE.spatialHessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply]
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ f t y + c) = fderiv ℝ (f t) := by
    ext y v
    by_cases hd : DifferentiableAt ℝ (f t) y
    · rw [(hd.hasFDerivAt.add_const c).fderiv]
    · have hd' : ¬ DifferentiableAt ℝ (fun z ↦ f t z + c) y := fun h ↦
        hd (by simpa only [add_sub_cancel_right] using h.sub_const c)
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']
  rw [hf1]

private lemma spatialHessianMatrix_comp_add_left {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.spatialHessianMatrix (fun s w ↦ f s (x₀ + w)) t z =
      TauCeti.PDE.spatialHessianMatrix f t (x₀ + z) := by
  ext i j
  rw [TauCeti.PDE.spatialHessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply]
  have hf1 : fderiv ℝ (fun w ↦ f t (x₀ + w)) = fun w ↦ fderiv ℝ (f t) (x₀ + w) :=
    funext fun _ ↦ fderiv_comp_add_left x₀
  rw [hf1, fderiv_comp_add_left x₀]

private lemma spatialHessianMatrix_add_linear_time {n : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (Θ₀ t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.spatialHessianMatrix (fun s y ↦ u s y + Θ₀ * s) t x =
      TauCeti.PDE.spatialHessianMatrix u t x := by
  ext i j
  rw [TauCeti.PDE.spatialHessianMatrix_apply,
    ← TauCeti.PDE.spatialHessianMatrix_apply (fun s y ↦ u s y + Θ₀ * t) t x i j,
    spatialHessianMatrix_add_const_right]

/-- **Forward-in-time interior gradient bound on closed cylinders**: let $n > 0$, $R > 0$, and
$\Theta_0 \in \mathbb{R}$. Suppose $u$ is continuous on
$[0, \frac{1}{n}] \times \overline{B}_{2R+1}(0)$, $C^2$ in space with positive-semidefinite
spatial Hessian on $(0, \frac{1}{n}) \times B_{2R+1}(0)$, spatially differentiable on
$[0, \frac{1}{n}] \times \overline{B}_1(0)$, differentiable in time on
$(0, \frac{1}{n}) \times \overline{B}_{2R+1}(0)$, and solves
$\partial_t u = \Theta(D^2_x u) - \Theta_0$ on $(0, \frac{1}{n}) \times \overline{B}_{2R+1}(0)$.
Setting
$$M := \sup_{\overline{B}_{2R+1}(0)} u(0, \cdot) - \inf_{\overline{B}_{2R+1}(0)} u(0, \cdot),$$
$u(0, \cdot)$ is bounded above and below on $\overline{B}_{2R+1}(0)$ with $0 \le M$, and
$$\lVert \nabla u(t, x) \rVert \le
  \frac{1}{R}\left(M + \arctan\!\left(\frac{\pi}{R^2}\right)\right)$$
for all $t \in [0, \frac{1}{n}]$ and $x \in \overline{B}_1(0)$. -/
theorem lagrangian_gradient_bound_of_oscillation {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (Θ₀ : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Set.Icc 0 (1 / (n : ℝ)) ×ˢ Metric.closedBall 0 (2 * R + 1)))
    (hu_cd : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 (2 * R + 1),
      ContDiffAt ℝ 2 (u t) x)
    (hu_psd : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 (2 * R + 1),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_diff_x : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 1,
      DifferentiableAt ℝ (u t) x)
    (hu_diff_t : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 (2 * R + 1),
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 (2 * R + 1),
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀) :
    let M := sSup (u 0 '' closedBall 0 (2 * R + 1)) - sInf (u 0 '' closedBall 0 (2 * R + 1))
    BddAbove (u 0 '' closedBall 0 (2 * R + 1)) ∧ BddBelow (u 0 '' closedBall 0 (2 * R + 1)) ∧
      0 ≤ M ∧ ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ closedBall 0 1,
        ‖gradient (u t) x‖ ≤ (1 / R) * (M + Real.arctan (Real.pi / R ^ 2)) := by
  intro M
  let T : ℝ := 1 / (n : ℝ)
  have hT_pos : 0 < T := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  let K₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (2 * R + 1)
  have hK₂_cpt : IsCompact K₂ := isCompact_closedBall 0 (2 * R + 1)
  have hK₂_ne : K₂.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hu0_cont : ContinuousOn (u 0) K₂ :=
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
      ⟨⟨le_rfl, hT_pos.le⟩, hy⟩
  have hS_cpt : IsCompact (u 0 '' K₂) := hK₂_cpt.image_of_continuousOn hu0_cont
  have h_above : BddAbove (u 0 '' K₂) := hS_cpt.bddAbove
  have h_below : BddBelow (u 0 '' K₂) := hS_cpt.bddBelow
  have hS_ne : (u 0 '' K₂).Nonempty := hK₂_ne.image (u 0)
  have hM_nn : 0 ≤ M := sub_nonneg.mpr (csInf_le_csSup hS_ne h_below h_above)
  refine ⟨h_above, h_below, hM_nn, fun t ht x hx ↦ ?_⟩
  let u_shift : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ u s y + Θ₀ * s
  have hushift_cont : ContinuousOn (Function.uncurry u_shift) (Set.Icc 0 T ×ˢ K₂) :=
    hu_cont.add (continuous_const.mul continuous_fst).continuousOn
  have hushift_diff_t : ∀ s ∈ Set.Ioo 0 T, ∀ y ∈ K₂,
      DifferentiableAt ℝ (fun τ ↦ u_shift τ y) s := fun s hs y hy ↦
    (hu_diff_t s hs y hy).add (differentiableAt_id.const_mul Θ₀)
  have hushift_pde : ∀ s ∈ Set.Ioo 0 T, ∀ y ∈ K₂,
      deriv (fun τ ↦ u_shift τ y) s =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u_shift s y) :=
    fun s hs y hy ↦ by
      have hd1 : HasDerivAt (fun τ ↦ u τ y) (deriv (fun τ ↦ u τ y) s) s :=
        (hu_diff_t s hs y hy).hasDerivAt
      have hd2 : HasDerivAt (fun τ ↦ Θ₀ * τ) Θ₀ s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul Θ₀
      have hd_sum : HasDerivAt (fun τ ↦ u_shift τ y) (deriv (fun τ ↦ u τ y) s + Θ₀) s :=
        (hd1.add hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd_sum.deriv, hu_pde s hs y hy, spatialHessianMatrix_add_linear_time]
      ring
  have hupper : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1),
      u_shift t y ≤ Real.arctan (Real.pi / R ^ 2) + sSup (u 0 '' K₂) := fun y hy ↦ by
    let v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s z ↦ u_shift s (y + z)
    have hyz_K₂ : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, y + z ∈ K₂ :=
      fun z hz ↦ by
        rw [mem_closedBall_zero_iff] at hy hz
        rw [show K₂ = Metric.closedBall 0 (2 * R + 1) from rfl, mem_closedBall_zero_iff]
        linarith [norm_add_le y z]
    have hyz_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        y + z ∈ Metric.ball 0 (2 * R + 1) := fun z hz ↦ by
      rw [mem_closedBall_zero_iff] at hy; rw [mem_ball_zero_iff] at hz ⊢
      linarith [norm_add_le y z]
    have hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Metric.closedBall 0 R) :=
      hushift_cont.comp
        (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, hyz_K₂ p.2 hp.2⟩
    have hv_cd : ∀ s ∈ Set.Ioo 0 T, ∀ z ∈ Metric.ball 0 R, ContDiffAt ℝ 2 (v s) z :=
      fun s hs z hz ↦ ((hu_cd s hs (y + z) (hyz_ball z hz)).add contDiffAt_const).comp z
        (contDiffAt_const.add contDiffAt_id)
    have hv_sub : ∀ s ∈ Set.Ioo 0 T, ∀ z ∈ Metric.closedBall 0 R,
        deriv (fun τ ↦ v τ z) s ≤
          lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix v s z) := fun s hs z hz ↦ by
      dsimp only [v]; rw [spatialHessianMatrix_comp_add_left]
      exact (hushift_pde s hs (y + z) (hyz_K₂ z hz)).le
    obtain ⟨_, _, hbar_v, _, _⟩ := lagrangian_interior_height_bound hn hR hv_cont hv_cd
      (fun s hs z hz ↦ hushift_diff_t s hs (y + z) (hyz_K₂ z hz)) hv_sub
    have hvt0 := hbar_v t ht 0 (Metric.mem_closedBall_self hR.le)
    have hsup_le : sSup (v 0 '' Metric.closedBall 0 R) ≤ sSup (u 0 '' K₂) := by
      refine csSup_le ⟨v 0 0, 0, Metric.mem_closedBall_self hR.le, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [show v 0 z = u 0 (y + z) by simp [v, u_shift]]
      exact le_csSup h_above ⟨y + z, hyz_K₂ z hz, rfl⟩
    linarith [show v t 0 = u_shift t y by simp [v],
      lagrangianHeightBarrier_zero_space_le hn hR ht]
  have hlower : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1),
      sInf (u 0 '' K₂) ≤ u_shift t y := fun y hy ↦ by
    have hy_ball : y ∈ Metric.ball 0 (2 * R + 1) := Metric.closedBall_subset_ball (by linarith) hy
    have hy_K₂ : y ∈ K₂ := Metric.ball_subset_closedBall hy_ball
    have h_mono : MonotoneOn (fun s ↦ u_shift s y) (Set.Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (hushift_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, hy_K₂⟩)
        (fun s hs ↦ by
          rw [interior_Icc] at hs; exact (hushift_diff_t s hs y hy_K₂).differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [hushift_pde s hs y hy_K₂, spatialHessianMatrix_add_linear_time]
      exact lagrangianHessianAngle_nonneg_of_posSemidef (hu_psd s hs y hy_ball)
    linarith [h_mono ⟨le_rfl, hT_pos.le⟩ ht ht.1, show u_shift 0 y = u 0 y by simp [u_shift],
      csInf_le h_below ⟨y, hy_K₂, rfl⟩]
  have hconv_Ioo : ∀ s ∈ Set.Ioo 0 T, ConvexOn ℝ (Metric.closedBall 0 (R + 1)) (u s) :=
    fun s hs ↦ convexOn_closedBall_of_hessianMatrix_posSemidef
      (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        ⟨⟨hs.1.le, hs.2.le⟩, Metric.closedBall_subset_closedBall (by linarith) hy⟩)
      fun y hy ↦ by
        have hy_big : y ∈ Metric.ball 0 (2 * R + 1) := Metric.ball_subset_ball (by linarith) hy
        have hhm : TauCeti.PDE.hessianMatrix (u s) y =
            TauCeti.PDE.spatialHessianMatrix u s y := by
          ext i j; simp
        exact ⟨hu_cd s hs y hy_big, hhm.symm ▸ hu_psd s hs y hy_big⟩
  have hconv_t : ConvexOn ℝ (Metric.closedBall 0 (R + 1)) (u t) := by
    refine ⟨convex_closedBall 0 (R + 1), fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    let τ : ℕ → ℝ := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) * t + (1 / ((k : ℝ) + 2)) * (T / 2)
    have hτ_Ioo : ∀ k : ℕ, τ k ∈ Set.Ioo 0 T := fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hw_pos : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr hk_pos
      have h1w_pos : 0 < 1 - 1 / ((k : ℝ) + 2) :=
        sub_pos.mpr ((div_lt_one hk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      refine ⟨by dsimp only [τ]
                 linarith [mul_nonneg h1w_pos.le ht.1, mul_pos hw_pos (half_pos hT_pos)],
        by dsimp only [τ]; linarith [mul_le_mul_of_nonneg_left ht.2 h1w_pos.le,
          mul_lt_mul_of_pos_left (half_lt_self hT_pos) hw_pos]⟩
    have hτ_tend : Tendsto τ atTop (𝓝 t) := by
      have hw0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k ↦ by dsimp only [Function.comp_apply]; push_cast; ring
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hw0).mul_const t).add (hw0.mul_const (T / 2))
    have heval_tend : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1),
        Tendsto (fun k : ℕ ↦ u (τ k) z) atTop (𝓝 (u t z)) := fun z hz ↦ by
      have hz_K₂ : z ∈ K₂ := Metric.closedBall_subset_closedBall (by linarith) hz
      exact (hu_cont (t, z) ⟨ht, hz_K₂⟩).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨hτ_tend.prodMk_nhds tendsto_const_nhds,
          Filter.Eventually.of_forall fun k ↦ ⟨⟨(hτ_Ioo k).1.le, (hτ_Ioo k).2.le⟩, hz_K₂⟩⟩
    exact le_of_tendsto_of_tendsto
      (heval_tend (a • y₁ + b • y₂) ((convex_closedBall 0 (R + 1)) hy₁ hy₂ ha hb hab))
      (((heval_tend y₁ hy₁).const_mul a).add ((heval_tend y₂ hy₂).const_mul b))
      (Filter.Eventually.of_forall fun k ↦ by
        simpa only [smul_eq_mul] using (hconv_Ioo (τ k) (hτ_Ioo k)).2 hy₁ hy₂ ha hb hab)
  have hosc_t : ∀ y₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1),
      ∀ y₂ ∈ Metric.closedBall 0 (R + 1),
        u t y₁ - u t y₂ ≤ M + Real.arctan (Real.pi / R ^ 2) := fun y₁ hy₁ y₂ hy₂ ↦ by
    have h1 := hupper y₁ hy₁; have h2 := hlower y₂ hy₂
    dsimp only [u_shift, M] at h1 h2 ⊢; linarith
  exact (norm_gradient_le_of_convexOn_closedBall hR hconv_t hx (hu_diff_x t ht x hx)
    hosc_t).trans_eq (by ring)

private lemma lagrangian_gradient_bound_of_contDiff_aux {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (Θ₀ : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 (2 * R + 1),
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_psd : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 (2 * R + 1),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 (2 * R + 1),
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀) :
    BddAbove (u 0 '' closedBall 0 (2 * R + 1)) ∧ BddBelow (u 0 '' closedBall 0 (2 * R + 1)) ∧
      0 ≤ sSup (u 0 '' closedBall 0 (2 * R + 1)) - sInf (u 0 '' closedBall 0 (2 * R + 1)) ∧
      ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ closedBall 0 1,
        ‖gradient (u t) x‖ ≤
          (1 / R) * ((sSup (u 0 '' closedBall 0 (2 * R + 1)) -
            sInf (u 0 '' closedBall 0 (2 * R + 1))) + Real.arctan (Real.pi / R ^ 2)) := by
  exact lagrangian_gradient_bound_of_oscillation hn hR Θ₀
    (fun p hp ↦ (hu_sm p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt)
    (fun t ht x hx ↦
      ((hu_sm t ⟨ht.1.le, ht.2.le⟩ x (Metric.ball_subset_closedBall hx)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp))
    hu_psd
    (fun t ht x hx ↦
      ((hu_sm t ht x (Metric.closedBall_subset_closedBall (by linarith) hx)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    (fun t ht x hx ↦
      ((hu_sm t ⟨ht.1.le, ht.2.le⟩ x hx).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
    hu_pde

/-- Smooth specialization of `lagrangian_gradient_bound_of_oscillation` for classical $C^\infty$
solutions with positive-semidefinite spatial Hessian on
$[0, \frac{1}{n}] \times \overline{B}_{2R+1}(0)$. -/
theorem lagrangian_gradient_bound_of_oscillation_of_contDiff {n : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 < R) (Θ₀ : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 (2 * R + 1),
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_psd : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 (2 * R + 1),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 (2 * R + 1),
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀) :
    let M := sSup (u 0 '' closedBall 0 (2 * R + 1)) - sInf (u 0 '' closedBall 0 (2 * R + 1))
    BddAbove (u 0 '' closedBall 0 (2 * R + 1)) ∧ BddBelow (u 0 '' closedBall 0 (2 * R + 1)) ∧
      0 ≤ M ∧ ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ closedBall 0 1,
        ‖gradient (u t) x‖ ≤ (1 / R) * (M + Real.arctan (Real.pi / R ^ 2)) := by
  exact lagrangian_gradient_bound_of_contDiff_aux hn hR Θ₀ hu_sm
    (fun t ht x hx ↦ hu_psd t ⟨ht.1.le, ht.2.le⟩ x (Metric.ball_subset_closedBall hx)) hu_pde

/-- **Forward-in-time interior gradient bound for smooth convex solutions on closed cylinders**:
let $n > 0$, $R > 0$, and $\Theta_0 \in \mathbb{R}$. If $u$ is $C^\infty$ on
$[0, \frac{1}{n}] \times \overline{B}_{2R+1}(0)$, spatially convex on $\overline{B}_{2R+1}(0)$ for
every $t \in [0, \frac{1}{n}]$, and solves $\partial_t u = \Theta(D^2_x u) - \Theta_0$ on
$(0, \frac{1}{n}) \times \overline{B}_{2R+1}(0)$, then $u(0, \cdot)$ has finite nonnegative
oscillation $M$ on $\overline{B}_{2R+1}(0)$ and
$$\lVert \nabla u(t, x) \rVert \le
  \frac{1}{R}\left(M + \arctan\!\left(\frac{\pi}{R^2}\right)\right)$$
for all $t \in [0, \frac{1}{n}]$ and $x \in \overline{B}_1(0)$. -/
theorem lagrangian_gradient_bound_of_oscillation_of_convexOn {n : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 < R) (Θ₀ : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 (2 * R + 1),
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_conv : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)),
      ConvexOn ℝ (Metric.closedBall 0 (2 * R + 1)) (u t))
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 (2 * R + 1),
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀) :
    let M := sSup (u 0 '' closedBall 0 (2 * R + 1)) - sInf (u 0 '' closedBall 0 (2 * R + 1))
    BddAbove (u 0 '' closedBall 0 (2 * R + 1)) ∧ BddBelow (u 0 '' closedBall 0 (2 * R + 1)) ∧
      0 ≤ M ∧ ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ closedBall 0 1,
        ‖gradient (u t) x‖ ≤ (1 / R) * (M + Real.arctan (Real.pi / R ^ 2)) := by
  refine lagrangian_gradient_bound_of_contDiff_aux hn hR Θ₀ hu_sm (fun t ht x hx ↦ ?_) hu_pde
  have hcd2 : ContDiffAt ℝ 2 (u t) x :=
    ((hu_sm t ⟨ht.1.le, ht.2.le⟩ x (Metric.ball_subset_closedBall hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have hconv_ball : ConvexOn ℝ (Metric.ball 0 (2 * R + 1)) (u t) :=
    (hu_conv t ⟨ht.1.le, ht.2.le⟩).subset Metric.ball_subset_closedBall
      (convex_ball 0 (2 * R + 1))
  have hhm : TauCeti.PDE.hessianMatrix (u t) x = TauCeti.PDE.spatialHessianMatrix u t x := by
    ext i j; simp
  exact hhm ▸ hessianMatrix_posSemidef_of_convexOn_ball hconv_ball hx hcd2

/-- **Forward-in-time interior gradient bound on open cylinders**: if $n > 0$, $R > 0$, and $u$ is
a smooth solution of $\partial_t u = \Theta(D^2_x u) - \Theta_0$ on
$[0, \frac{1}{n}] \times B_{2R+1}(0)$ with positive-semidefinite spatial Hessian satisfying
$m_{\mathrm{lo}} \le u(0, y) \le m_{\mathrm{hi}}$ for all $y \in B_{2R+1}(0)$, then
$m_{\mathrm{lo}} \le m_{\mathrm{hi}}$ and
$$\lVert \nabla u(t, x) \rVert \le
  \frac{1}{R}\left((m_{\mathrm{hi}} - m_{\mathrm{lo}})
    + \arctan\!\left(\frac{\pi}{R^2}\right)\right)$$
for all $t \in [0, \frac{1}{n}]$ and $x \in \overline{B}_1(0)$. -/
theorem lagrangian_gradient_bound_of_oscillation_ball {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (Θ₀ : ℝ) {m_lo m_hi : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 (2 * R + 1),
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_psd : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 (2 * R + 1),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 (2 * R + 1),
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀)
    (hu0_bd : ∀ y ∈ Metric.ball 0 (2 * R + 1), m_lo ≤ u 0 y ∧ u 0 y ≤ m_hi) :
    m_lo ≤ m_hi ∧
      ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 1,
        ‖gradient (u t) x‖ ≤ (1 / R) * ((m_hi - m_lo) + Real.arctan (Real.pi / R ^ 2)) := by
  have h0_ball : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 (2 * R + 1) :=
    Metric.mem_ball_self (by positivity)
  have hm_le : m_lo ≤ m_hi := (hu0_bd 0 h0_ball).1.trans (hu0_bd 0 h0_ball).2
  refine ⟨hm_le, fun t ht x hx ↦ ?_⟩
  let φ : ℝ → ℝ := fun δ ↦
    (1 / (R - δ)) * ((m_hi - m_lo) + Real.arctan (Real.pi / (R - δ) ^ 2))
  have hsub_cont : ContinuousAt (fun δ : ℝ ↦ R - δ) 0 :=
    continuousAt_const.sub continuousAt_id
  have hR0 : R - (0 : ℝ) ≠ 0 := by simp [hR.ne']
  have hR20 : (R - (0 : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hR0
  have hφ_cont : ContinuousAt φ 0 :=
    (continuousAt_const.div hsub_cont hR0).mul (continuousAt_const.add
      (Real.continuous_arctan.continuousAt.comp (continuousAt_const.div (hsub_cont.pow 2) hR20)))
  rw [show (1 / R) * ((m_hi - m_lo) + Real.arctan (Real.pi / R ^ 2)) = φ 0 by simp [φ]]
  refine ge_of_tendsto (hφ_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
  let R' : ℝ := R - δ
  have hR'_pos : 0 < R' := sub_pos.mpr hδ.2
  have hsub_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R' + 1) ⊆
      Metric.ball 0 (2 * R + 1) :=
    Metric.closedBall_subset_ball (by dsimp only [R']; linarith [hδ.1])
  obtain ⟨_, _, _, hgrad'⟩ := lagrangian_gradient_bound_of_oscillation_of_contDiff hn hR'_pos Θ₀
    (fun s hs y hy ↦ hu_sm s hs y (hsub_ball hy))
    (fun s hs y hy ↦ hu_psd s hs y (hsub_ball hy)) (fun s hs y hy ↦ hu_pde s hs y (hsub_ball hy))
  let S' := u 0 '' Metric.closedBall 0 (2 * R' + 1)
  have hS'_ne : S'.Nonempty := ⟨u 0 0, 0, Metric.mem_closedBall_self (by positivity), rfl⟩
  have hsup_le : sSup S' ≤ m_hi :=
    csSup_le hS'_ne (by rintro _ ⟨y, hy, rfl⟩; exact (hu0_bd y (hsub_ball hy)).2)
  have hinf_ge : m_lo ≤ sInf S' :=
    le_csInf hS'_ne (by rintro _ ⟨y, hy, rfl⟩; exact (hu0_bd y (hsub_ball hy)).1)
  exact (hgrad' t ht x hx).trans
    (mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr hR'_pos).le)

/-- **Forward-in-time interior gradient bound for smooth convex solutions on open cylinders**: if
$n > 0$, $R > 0$, and $u$ is a $C^\infty$ spatially convex solution of
$\partial_t u = \Theta(D^2_x u) - \Theta_0$ on $[0, \frac{1}{n}] \times B_{2R+1}(0)$ satisfying
$m_{\mathrm{lo}} \le u(0, y) \le m_{\mathrm{hi}}$ for all $y \in B_{2R+1}(0)$, then
$m_{\mathrm{lo}} \le m_{\mathrm{hi}}$ and
$$\lVert \nabla u(t, x) \rVert \le
  \frac{1}{R}\left((m_{\mathrm{hi}} - m_{\mathrm{lo}})
    + \arctan\!\left(\frac{\pi}{R^2}\right)\right)$$
for all $t \in [0, \frac{1}{n}]$ and $x \in \overline{B}_1(0)$. -/
theorem lagrangian_gradient_bound_of_oscillation_ball_of_convexOn {n : ℕ} (hn : 0 < n)
    {R : ℝ} (hR : 0 < R) (Θ₀ : ℝ) {m_lo m_hi : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 (2 * R + 1),
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_conv : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)),
      ConvexOn ℝ (Metric.ball 0 (2 * R + 1)) (u t))
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 (2 * R + 1),
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀)
    (hu0_bd : ∀ y ∈ Metric.ball 0 (2 * R + 1), m_lo ≤ u 0 y ∧ u 0 y ≤ m_hi) :
    m_lo ≤ m_hi ∧
      ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 1,
        ‖gradient (u t) x‖ ≤
          (1 / R) * ((m_hi - m_lo) + Real.arctan (Real.pi / R ^ 2)) :=
  lagrangian_gradient_bound_of_oscillation_ball hn hR Θ₀ hu_sm
    (fun t ht x hx ↦ by
      have hcd2 : ContDiffAt ℝ 2 (u t) x :=
        ((hu_sm t ht x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
      have hhm : TauCeti.PDE.hessianMatrix (u t) x =
          TauCeti.PDE.spatialHessianMatrix u t x := by
        ext i j; simp
      exact hhm ▸ hessianMatrix_posSemidef_of_convexOn_ball (hu_conv t ht) hx hcd2)
    hu_pde hu0_bd

end OscillationGradientBound

/-! ### Active non-vacuity witness on `Fin 2` -/

section Fin2Witness

/-- **Active non-vacuity witness on `Fin 2`**: the smooth strictly convex quadratic potential
$$u(t, x) = \langle e_0, x \rangle + \frac{1}{2}\lVert x \rVert^2 + \frac{\pi}{2} t$$
on $\mathbb{R} \times \mathbb{R}^2$ actively satisfies all hypotheses of
`lagrangian_interior_height_bound_of_contDiff`,
`lagrangian_gradient_bound_of_oscillation_of_contDiff`, and
`lagrangian_gradient_bound_of_oscillation_of_convexOn` at $R = 1$, $\Theta_0 = 0$, with strictly
positive forward-time value $u(\frac{1}{2}, 0) = \frac{\pi}{4} > 0$ and unit spatial gradient
$\lVert \nabla u(\frac{1}{2}, 0) \rVert = 1 > 0$. -/
theorem lagrangian_oscillation_gradient_fin2_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u := lagrangianQuadraticPotential (1 : Matrix (Fin 2) (Fin 2) ℝ) e₀ 0 0
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosDef) ∧
    (∀ t : ℝ, ConvexOn ℝ (Metric.closedBall 0 (2 * (1 : ℝ) + 1)) (u t)) ∧
    u (1 / (2 : ℝ)) 0 = Real.pi / 4 ∧
    ‖gradient (u (1 / (2 : ℝ))) 0‖ = 1 ∧
    u (1 / (2 : ℝ)) 0 ≤
      Real.arctan (Real.pi / (1 : ℝ) ^ 2) +
        sSup (u 0 '' Metric.closedBall 0 1) ∧
    ‖gradient (u (1 / (2 : ℝ))) 0‖ ≤
      (1 / (1 : ℝ)) *
        ((sSup (u 0 '' Metric.closedBall 0 (2 * (1 : ℝ) + 1)) -
          sInf (u 0 '' Metric.closedBall 0 (2 * (1 : ℝ) + 1))) +
            Real.arctan (Real.pi / (1 : ℝ) ^ 2)) := by
  intro e₀ u
  have hsm : ContDiff ℝ ∞ (Function.uncurry u) :=
    contDiff_lagrangianQuadraticPotential 1 e₀ 0 0
  have hpos_def : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosDef := fun t x ↦ by
    dsimp only [u]; rw [spatialHessianMatrix_lagrangianQuadraticPotential Matrix.isSymm_one]
    exact Matrix.PosDef.one
  have hconv : ∀ t : ℝ, ConvexOn ℝ (Metric.closedBall 0 (2 * (1 : ℝ) + 1)) (u t) := fun t ↦
    convexOn_closedBall_of_hessianMatrix_posSemidef
      ((hsm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      fun y _ ↦ ⟨((hsm.contDiffAt.comp y (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)),
        by
          have hhm : TauCeti.PDE.hessianMatrix (u t) y =
              TauCeti.PDE.spatialHessianMatrix u t y := by
            ext i j; simp
          exact hhm.symm ▸ (hpos_def t y).posSemidef⟩
  have hpde : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - 0 := fun t x ↦ by
    dsimp only [u]; rw [deriv_time_lagrangianQuadraticPotential,
      spatialHessianMatrix_lagrangianQuadraticPotential Matrix.isSymm_one]
  have hu_val : u (1 / (2 : ℝ)) 0 = Real.pi / 4 := by
    dsimp only [u]
    rw [lagrangianQuadraticPotential_apply, inner_zero_right, lagrangianHessianAngle_one,
      Fintype.card_fin]
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero]
    push_cast; ring
  have hgrad_norm : ‖gradient (u (1 / (2 : ℝ))) 0‖ = 1 := by
    dsimp only [u]; rw [gradient_lagrangianQuadraticPotential_zero Matrix.isSymm_one]; simp [e₀]
  have hn2 : 0 < 2 := by decide
  have hR1 : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨_, _, _, hheight, _⟩ := lagrangian_interior_height_bound_of_contDiff (n := 2) hn2 hR1
    (u := u) (fun _ _ _ _ ↦ hsm.contDiffAt)
    (fun t _ x _ ↦ by simpa only [sub_zero] using hpde t x)
  obtain ⟨_, _, _, hgrad_bd⟩ := lagrangian_gradient_bound_of_oscillation_of_convexOn (n := 2) hn2
    hR1 0 (u := u) (fun _ _ _ _ ↦ hsm.contDiffAt) (fun t _ ↦ hconv t) (fun t _ x _ ↦ hpde t x)
  refine ⟨hpos_def, hconv, hu_val, hgrad_norm, by simpa only [Nat.cast_ofNat] using hheight,
    hgrad_bd (1 / 2) (by norm_num) 0 (Metric.mem_closedBall_self zero_le_one)⟩

end Fin2Witness

end Papers.arxiv_2407_12733
end

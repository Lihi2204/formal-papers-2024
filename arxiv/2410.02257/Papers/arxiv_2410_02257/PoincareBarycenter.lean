module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Jaćimović and David Kalaj, "Conformal and holomorphic barycenters in hyperbolic balls",
arXiv:2410.02257, https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024
Vladimir Jaćimović and David Kalaj, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_02257.Potentials
public import Papers.arxiv_2410_02257.RenormalizedPotentials

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Barycenters and Conformal Barycenters in Poincaré Balls

This module formalizes Section 4 (`\ref{balls}`, Theorem 4.1 `\ref{mainth1}`, Definitions 4.2–4.3,
Corollary 4.4 `\ref{t1}`, Definition 4.5 `\ref{t3}`, and Theorem 4.6) of Vladimir Jaćimović and
David Kalaj, *"Conformal and holomorphic barycenters in hyperbolic balls"* (`arXiv:2410.02257`):

* Differentiation under the integral sign at the origin for the Möbius-shifted renormalized
  Poincaré potential `x ↦ renormalizedPoincarePotential μ D (poincareReflection a x)`, establishing
  the exact equivalence between global minimization of `renormalizedPoincarePotential μ D` (and,
  under boundary log-integrability, of `poincarePotential μ D`) and vanishing of
  `∫ y in D, h_a(y) dμ(y)` via Corollary 3.6 (`\ref{corr}`).
* **Theorem 4.1** (`\ref{mainth1}`): existence and uniqueness of the Poincaré barycenter
  `poincareMeasureBarycenter μ D ∈ ball (0 : E) 1` (Definition 4.2) for every null-measurable
  `D ⊆ ball (0 : E) 1` with `0 < μ D < ⊤`, without boundary log-integrability assumptions.
* **Definition 4.3**: the conformal barycenter `conformalBarycenter E D` with respect to the
  hyperbolic volume measure `poincareMeasure E` (`\ref{hyp_meas}`).
* **Corollary 4.4** (`\ref{t1}`) and **Definition 4.5** (`\ref{t3}`): existence and uniqueness (up
  to orthogonal transformation) of a Möbius self-map centering a finite tuple of points in
  `ball (0 : E) 1`, characterizing `finiteConformalBarycenter x` as the unique global minimizer of
  the finite Poincaré potential `finitePoincarePotential x`.
* **Theorem 4.6**: conformal invariance of `conformalBarycenter` and `finiteConformalBarycenter`
  under arbitrary Möbius automorphisms `poincareMoebius U a`.

## Main declarations

* `Papers.arxiv_2410_02257.existsUnique_integral_poincareReflection_eq_zero`,
  `integral_poincareReflection_eq_zero_iff_isMinOn_renormalizedPoincarePotential`,
  `Papers.arxiv_2410_02257.integral_poincareReflection_eq_zero_iff_isMinOn_poincarePotential`:
  Theorem 4.1 (`\ref{mainth1}`).
* `Papers.arxiv_2410_02257.poincareMeasureBarycenter`,
  `Papers.arxiv_2410_02257.conformalBarycenter`: Definitions 4.2 and 4.3.
* `Papers.arxiv_2410_02257.finitePoincarePotential`,
  `Papers.arxiv_2410_02257.existsUnique_sum_poincareReflection_eq_zero`,
  `Papers.arxiv_2410_02257.finiteConformalBarycenter`: Corollary 4.4 (`\ref{t1}`) and
  Definition 4.5 (`\ref{t3}`).
* `Papers.arxiv_2410_02257.conformalBarycenter_image_poincareMoebius`,
  `Papers.arxiv_2410_02257.finiteConformalBarycenter_comp_poincareMoebius`: Theorem 4.6
  (conformal invariance).

## Source correspondence

* `\ref{mainth1}` (Section 4, Theorem 4.1):
  `existsUnique_integral_poincareReflection_eq_zero`,
  `integral_poincareReflection_eq_zero_iff_isMinOn_renormalizedPoincarePotential`,
  `integral_poincareReflection_eq_zero_iff_isMinOn_poincarePotential`.
* Definitions 4.2 and 4.3 (Section 4): `poincareMeasureBarycenter`, `conformalBarycenter`.
* `\ref{count}`, `\ref{t1}`, `\ref{t3}` (Section 4.1, Corollary 4.4 & Definition 4.5):
  `finitePoincarePotential`, `existsUnique_sum_poincareReflection_eq_zero`,
  `finiteConformalBarycenter`, `poincareMeasureBarycenter_count_eq_finiteConformalBarycenter`.
* Theorem 4.6 (Section 4.1): `conformalBarycenter_image_poincareMoebius`,
  `finiteConformalBarycenter_comp_poincareMoebius`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02257

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Radial Geodesics and Stationary-Point Optimality on `Metric.PoincareBall` -/

section PoincareRadialOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def poincareRadialCurve (y : E) (t : ℝ) : E :=
  @ite _ (y = 0) (Classical.dec (y = 0)) 0 (((Real.tanh (t * Real.artanh ‖y‖) * ‖y‖⁻¹ : ℝ)) • y)

private lemma norm_poincareRadialCurve_lt_one (y : E) (t : ℝ) :
    ‖poincareRadialCurve y t‖ < 1 := by
  dsimp only [poincareRadialCurve]
  split_ifs with hy0
  · simp
  · rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0), mul_one]
    exact Real.abs_tanh_lt_one _

private noncomputable def poincareBallRadialGeodesic {y : E} (_hy : y ∈ ball (0 : E) 1) (t : ℝ) :
    Metric.PoincareBall E :=
  Metric.PoincareBall.ofBall ⟨poincareRadialCurve y t,
    mem_ball_zero_iff.mpr (norm_poincareRadialCurve_lt_one y t)⟩

private lemma isGeodesicSegment_poincareBallRadialGeodesic {y : E} (hy : y ∈ ball (0 : E) 1) :
    TauCeti.IsGeodesicSegment (poincareBallRadialGeodesic hy)
      (Metric.PoincareBall.ofBall ⟨0, mem_ball_self zero_lt_one⟩)
      (Metric.PoincareBall.ofBall ⟨y, hy⟩) := by
  have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have hy_ioo : ‖y‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg y], hy_lt⟩
  have h0 : poincareBallRadialGeodesic hy 0 =
      Metric.PoincareBall.ofBall ⟨0, mem_ball_self zero_lt_one⟩ := by
    apply Metric.PoincareBall.ofBall.injective
    apply Subtype.ext
    dsimp only [poincareBallRadialGeodesic, poincareRadialCurve]
    split_ifs <;> simp
  have h1 : poincareBallRadialGeodesic hy 1 = Metric.PoincareBall.ofBall ⟨y, hy⟩ := by
    apply Metric.PoincareBall.ofBall.injective
    apply Subtype.ext
    change poincareRadialCurve y 1 = y
    dsimp only [poincareRadialCurve]
    split_ifs with hy0
    · exact hy0.symm
    · rw [one_mul, Real.tanh_artanh hy_ioo, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), one_smul]
  refine ⟨h0, h1, fun s hs t ht ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    have hpts : ∀ u : ℝ, poincareBallRadialGeodesic hy u =
        Metric.PoincareBall.ofBall ⟨0, mem_ball_self zero_lt_one⟩ := fun u ↦ by
      apply Metric.PoincareBall.ofBall.injective
      apply Subtype.ext
      dsimp only [poincareBallRadialGeodesic, poincareRadialCurve]
      split_ifs <;> simp
    rw [hpts s, hpts t, dist_self, mul_zero]
  · set dir : E := (‖y‖⁻¹ : ℝ) • y
    have hdir_norm : ‖dir‖ = 1 := by
      dsimp only [dir]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
    have hart : 0 ≤ Real.artanh ‖y‖ := by
      unfold Real.artanh
      exact Real.log_nonneg (Real.one_le_sqrt.mpr
        ((one_le_div (by linarith)).mpr (by linarith [norm_nonneg y])))
    have hr_nonneg : 0 ≤ Real.tanh (s * Real.artanh ‖y‖) := by
      have : 0 ≤ s * Real.artanh ‖y‖ := mul_nonneg hs.1 hart
      exact Real.tanh_eq_sinh_div_cosh _ ▸ div_nonneg (Real.sinh_nonneg_iff.mpr this)
        (Real.cosh_pos _).le
    have hs_nonneg : 0 ≤ Real.tanh (t * Real.artanh ‖y‖) := by
      have : 0 ≤ t * Real.artanh ‖y‖ := mul_nonneg ht.1 hart
      exact Real.tanh_eq_sinh_div_cosh _ ▸ div_nonneg (Real.sinh_nonneg_iff.mpr this)
        (Real.cosh_pos _).le
    have hr_lt : Real.tanh (s * Real.artanh ‖y‖) < 1 :=
      (abs_lt.mp (Real.abs_tanh_lt_one _)).2
    have hs_lt : Real.tanh (t * Real.artanh ‖y‖) < 1 :=
      (abs_lt.mp (Real.abs_tanh_lt_one _)).2
    have hcurve_s : poincareRadialCurve y s = Real.tanh (s * Real.artanh ‖y‖) • dir := by
      dsimp only [poincareRadialCurve, dir]
      rw [ite_eq_right (fun h ↦ False.elim (hy0 h)), mul_smul]
    have hcurve_t : poincareRadialCurve y t = Real.tanh (t * Real.artanh ‖y‖) • dir := by
      dsimp only [poincareRadialCurve, dir]
      rw [ite_eq_right (fun h ↦ False.elim (hy0 h)), mul_smul]
    have hdist_0y :
        dist (Metric.PoincareBall.ofBall ⟨0, mem_ball_self zero_lt_one⟩)
          (Metric.PoincareBall.ofBall ⟨y, hy⟩) = Real.artanh ‖y‖ := by
      rw [← poincareDist_eq_poincareBall_dist (mem_ball_self zero_lt_one) hy,
        poincareDist_eq_artanh_poincareReflection hy_lt (by simp)]
      have h0y : ‖poincareReflection y 0‖ = ‖y‖ := by simp
      rw [h0y]
    dsimp only [poincareBallRadialGeodesic]
    rw [← poincareDist_eq_poincareBall_dist
        (mem_ball_zero_iff.mpr (norm_poincareRadialCurve_lt_one y s))
        (mem_ball_zero_iff.mpr (norm_poincareRadialCurve_lt_one y t)),
      hcurve_s, hcurve_t, hdist_0y]
    have hray : poincareDist (Real.tanh (s * Real.artanh ‖y‖) • dir)
        (Real.tanh (t * Real.artanh ‖y‖) • dir) =
        |Real.artanh (Real.tanh (s * Real.artanh ‖y‖)) -
          Real.artanh (Real.tanh (t * Real.artanh ‖y‖))| := by
      have hsr : ‖Real.tanh (s * Real.artanh ‖y‖) • dir‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg hr_nonneg, hdir_norm, mul_one]; exact hr_lt
      have hst : ‖Real.tanh (t * Real.artanh ‖y‖) • dir‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg hs_nonneg, hdir_norm, mul_one]; exact hs_lt
      rw [poincareDist_eq_poincareBall_dist (mem_ball_zero_iff.mpr hsr)
          (mem_ball_zero_iff.mpr hst)]
      have hcosh_eq :
          Real.cosh (dist
            (Metric.PoincareBall.ofBall ⟨Real.tanh (s * Real.artanh ‖y‖) • dir,
              mem_ball_zero_iff.mpr hsr⟩)
            (Metric.PoincareBall.ofBall ⟨Real.tanh (t * Real.artanh ‖y‖) • dir,
              mem_ball_zero_iff.mpr hst⟩)) =
            Real.cosh (Real.artanh (Real.tanh (s * Real.artanh ‖y‖)) -
              Real.artanh (Real.tanh (t * Real.artanh ‖y‖))) := by
        rw [← poincareDist_eq_poincareBall_dist (mem_ball_zero_iff.mpr hsr)
          (mem_ball_zero_iff.mpr hst)]
        set u := Real.tanh (s * Real.artanh ‖y‖)
        set v := Real.tanh (t * Real.artanh ‖y‖)
        have hu_ioo : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr_lt⟩
        have hv_ioo : v ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hs_lt⟩
        have h1u : 0 < 1 - u ^ 2 := by nlinarith
        have h1v : 0 < 1 - v ^ 2 := by nlinarith
        have hu_norm : ‖u • dir‖ = |u| := by
          rw [norm_smul, Real.norm_eq_abs, hdir_norm, mul_one]
        have hv_norm : ‖v • dir‖ = |v| := by
          rw [norm_smul, Real.norm_eq_abs, hdir_norm, mul_one]
        have huv_norm : ‖u • dir - v • dir‖ = |u - v| := by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, hdir_norm, mul_one]
        have hcosh_lhs :
            Real.cosh (poincareDist (u • dir) (v • dir)) ^ 2 =
              ((1 - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) ^ 2 := by
          rw [cosh_sq_poincareDist hsr hst, poincareDenom_def, div_pow,
            Real.sq_sqrt (mul_nonneg h1u.le h1v.le), huv_norm, hu_norm, hv_norm,
            sq_abs, sq_abs, sq_abs]
          congr 1
          ring
        have hcosh_rhs :
            Real.cosh (Real.artanh u - Real.artanh v) =
              (1 - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) := by
          rw [Real.cosh_sub, Real.cosh_artanh hu_ioo, Real.sinh_artanh hu_ioo,
            Real.cosh_artanh hv_ioo, Real.sinh_artanh hv_ioo, Real.sqrt_mul h1u.le]
          have hs1 : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
          have hs2 : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1v).ne'
          field_simp [hs1, hs2]
        have hnonneg_rhs : 0 ≤ (1 - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) := by
          have : u * v ≤ 1 := by nlinarith
          exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
        nlinarith [(Real.cosh_pos (poincareDist (u • dir) (v • dir))).le]
      have h2 := congrArg Real.arcosh hcosh_eq
      rwa [Real.arcosh_cosh dist_nonneg, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)] at h2
    rw [hray, Real.artanh_tanh, Real.artanh_tanh, ← sub_mul, abs_mul, abs_of_nonneg hart,
      abs_sub_comm]

private lemma hasDerivAt_poincareRadialCurve_zero (y : E) :
    HasDerivAt (poincareRadialCurve y)
      (@ite _ (y = 0) (Classical.dec (y = 0)) 0 (((Real.artanh ‖y‖ * ‖y‖⁻¹ : ℝ)) • y)) 0 := by
  unfold poincareRadialCurve
  split_ifs with hy0
  · exact hasDerivAt_const 0 (0 : E)
  · have h1 : HasDerivAt (fun t : ℝ ↦ Real.tanh (t * Real.artanh ‖y‖))
        ((1 / Real.cosh (0 * Real.artanh ‖y‖) ^ 2) * (1 * Real.artanh ‖y‖)) 0 :=
      (Real.hasDerivAt_tanh (0 * Real.artanh ‖y‖)).comp (h₂ := Real.tanh)
        (h := fun t : ℝ ↦ t * Real.artanh ‖y‖) 0
        ((hasDerivAt_id (0 : ℝ)).mul_const (Real.artanh ‖y‖))
    simp only [zero_mul, Real.cosh_zero, one_pow, div_one, one_mul] at h1
    exact (h1.mul_const (‖y‖⁻¹)).smul_const y

private lemma isMinOn_of_hasFDerivAt_zero_of_isStrictlyGeodesicallyConvexOn_poincareBall
    {f : E → ℝ} (hf_conv : IsStrictlyGeodesicallyConvexOn (Set.univ : Set (Metric.PoincareBall E))
      (fun x ↦ f x.toBall.1))
    (hf_diff : DifferentiableAt ℝ f 0) (hf_stat : fderiv ℝ f 0 = 0) :
    IsMinOn f (ball (0 : E) 1) 0 := by
  let φ : Metric.PoincareBall E → E := fun p ↦ p.toBall.1
  let p₀ : Metric.PoincareBall E := Metric.PoincareBall.ofBall ⟨0, mem_ball_self zero_lt_one⟩
  have hφ0 : φ p₀ = 0 := rfl
  have hmin : IsMinOn (f ∘ φ) Set.univ p₀ :=
    isMinOn_of_fderiv_eq_zero_of_isStrictlyGeodesicallyConvexOn (X := Metric.PoincareBall E)
      (φ := φ) (a := p₀) hf_conv (mem_univ p₀) (hφ0.symm ▸ hf_diff) (hφ0.symm ▸ hf_stat)
      (fun q _ _ ↦ by
        have hcomp_eq : φ ∘ poincareBallRadialGeodesic q.toBall.2 =
            poincareRadialCurve q.toBall.1 := by
          ext t
          rfl
        refine ⟨poincareBallRadialGeodesic q.toBall.2, _, ?_,
          hcomp_eq.symm ▸ (hasDerivAt_poincareRadialCurve_zero q.toBall.1).hasDerivWithinAt⟩
        have hq : Metric.PoincareBall.ofBall ⟨q.toBall.1, q.toBall.2⟩ = q :=
          Metric.PoincareBall.ofBall_toBall q
        exact hq ▸ isGeodesicSegment_poincareBallRadialGeodesic q.toBall.2)
  intro y hy
  exact hmin (mem_univ (Metric.PoincareBall.ofBall ⟨y, hy⟩))

end PoincareRadialOptimality

/-! ### Differentiation Under the Integral and Theorem 4.1 (`\ref{mainth1}`) -/

section PoincareBarycenterThm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma poincareDenom_ge_half_of_norm_lt_quarter {x w : E}
    (hx : ‖x‖ < 1 / 4) (hw : ‖w‖ < 1) :
    (1 / 2 : ℝ) ≤ poincareDenom x w := by
  have hid : poincareDenom x w = 1 - 2 * ⟪x, w⟫_ℝ + ‖w‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [poincareDenom_def, norm_sub_sq_real]
    ring
  have hcs : ⟪x, w⟫_ℝ ≤ 1 / 4 := by
    calc ⟪x, w⟫_ℝ ≤ ‖x‖ * ‖w‖ := real_inner_le_norm x w
      _ ≤ (1 / 4) * 1 := by nlinarith [norm_nonneg x, norm_nonneg w]
      _ = 1 / 4 := by ring
  rw [hid]
  nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖x‖]

private noncomputable def poincareDenomFDeriv (x w : E) : E →L[ℝ] ℝ :=
  (2 : ℝ) • innerSL ℝ (‖w‖ ^ 2 • x - w)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma hasFDerivAt_poincareDenom (x w : E) :
    HasFDerivAt (fun u : E ↦ poincareDenom u w) (poincareDenomFDeriv x w) x := by
  have h1 : HasFDerivAt (fun u : E ↦ ‖u - w‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - w)) x := by
    simpa [real_inner_self_eq_norm_sq, two_smul] using
      (((hasFDerivAt_id x).sub_const w).norm_sq)
  have h2 : HasFDerivAt (fun u : E ↦ (1 - ‖w‖ ^ 2) * (1 - ‖u‖ ^ 2))
      ((-2 * (1 - ‖w‖ ^ 2)) • innerSL ℝ x) x := by
    have hnsq : HasFDerivAt (fun u : E ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      simpa [real_inner_self_eq_norm_sq, two_smul] using (hasFDerivAt_id x).norm_sq
    refine ((hnsq.const_sub 1).const_mul (1 - ‖w‖ ^ 2)).congr_fderiv ?_
    ext v
    simp only [neg_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [poincareDenomFDeriv, add_apply, FunLike.coe_smul,
    Pi.smul_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left, smul_eq_mul]
  ring

private noncomputable def poincareShiftKernel (x w : E) : ℝ :=
  -Real.log (1 - ‖x‖ ^ 2) + Real.log (poincareDenom x w)

private noncomputable def poincareShiftKernelFDeriv (x w : E) : E →L[ℝ] ℝ :=
  ((2 * (1 - ‖x‖ ^ 2)⁻¹ : ℝ)) • innerSL ℝ x + (poincareDenom x w)⁻¹ • poincareDenomFDeriv x w

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma hasFDerivAt_poincareShiftKernel {x w : E} (hx : ‖x‖ < 1 / 4) (hw : ‖w‖ < 1) :
    HasFDerivAt (fun u : E ↦ poincareShiftKernel u w) (poincareShiftKernelFDeriv x w) x := by
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hd : 0 < poincareDenom x w := lt_of_lt_of_le (by norm_num)
    (poincareDenom_ge_half_of_norm_lt_quarter hx hw)
  have h1 : HasFDerivAt (fun u : E ↦ -Real.log (1 - ‖u‖ ^ 2))
      (((2 * (1 - ‖x‖ ^ 2)⁻¹ : ℝ)) • innerSL ℝ x) x := by
    have hnsq : HasFDerivAt (fun u : E ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      simpa [real_inner_self_eq_norm_sq, two_smul] using (hasFDerivAt_id x).norm_sq
    refine ((hnsq.const_sub 1).log hx1.ne').neg.congr_fderiv ?_
    ext v
    simp only [neg_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun u : E ↦ Real.log (poincareDenom u w))
      ((poincareDenom x w)⁻¹ • poincareDenomFDeriv x w) x := by
    refine ((hasFDerivAt_poincareDenom x w).log hd.ne').congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact h1.add h2

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma norm_poincareShiftKernelFDeriv_le {x w : E} (hx : ‖x‖ < 1 / 4) (hw : ‖w‖ < 1) :
    ‖poincareShiftKernelFDeriv x w‖ ≤ 6 := by
  have hx1 : 15 / 16 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hd : (1 / 2 : ℝ) ≤ poincareDenom x w := poincareDenom_ge_half_of_norm_lt_quarter hx hw
  have h1_le : ‖((2 * (1 - ‖x‖ ^ 2)⁻¹ : ℝ)) • innerSL ℝ x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
    have hinv : (1 - ‖x‖ ^ 2)⁻¹ ≤ 16 / 15 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    nlinarith [norm_nonneg x]
  have h2_le : ‖(poincareDenom x w)⁻¹ • poincareDenomFDeriv x w‖ ≤ 5 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hinv : (poincareDenom x w)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hnum : ‖poincareDenomFDeriv x w‖ ≤ 5 / 2 := by
      dsimp only [poincareDenomFDeriv]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), innerSL_apply_norm]
      have hvec : ‖‖w‖ ^ 2 • x - w‖ ≤ 5 / 4 := by
        calc ‖‖w‖ ^ 2 • x - w‖ ≤ ‖‖w‖ ^ 2 • x‖ + ‖w‖ := norm_sub_le _ _
          _ = ‖w‖ ^ 2 * ‖x‖ + ‖w‖ := by
              rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
          _ ≤ 1 ^ 2 * (1 / 4) + 1 := by nlinarith [norm_nonneg w, norm_nonneg x]
          _ = 5 / 4 := by ring
      linarith
    nlinarith [norm_nonneg (poincareDenomFDeriv x w)]
  calc ‖poincareShiftKernelFDeriv x w‖
      ≤ ‖((2 * (1 - ‖x‖ ^ 2)⁻¹ : ℝ)) • innerSL ℝ x‖ +
          ‖(poincareDenom x w)⁻¹ • poincareDenomFDeriv x w‖ := norm_add_le _ _
    _ ≤ 1 + 5 := add_le_add h1_le h2_le
    _ = 6 := by norm_num

private lemma integrableOn_poincareReflection [FiniteDimensional ℝ E]
    {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1) (hD_fin : μ D < ⊤)
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    IntegrableOn (poincareReflection a) D μ := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have : Fact (μ D < ⊤) := ⟨hD_fin⟩
  have hcont : ContinuousOn (poincareReflection a) (ball (0 : E) 1) :=
    (differentiableOn_poincareReflection ha').continuousOn
  refine (integrableOn_const (C := (1 : ℝ))).mono'
    ((hcont.aestronglyMeasurable isOpen_ball.measurableSet).mono_measure
      (Measure.restrict_mono hD_sub le_rfl)) ?_
  filter_upwards [ae_restrict_mem₀ hD_meas] with y hyD
  exact (norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp (hD_sub hyD))).le

private lemma hasFDerivAt_renormalizedPoincarePotential_poincareReflection_zero
    [FiniteDimensional ℝ E] {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_fin : μ D < ⊤) {a : E} (ha : a ∈ ball (0 : E) 1) :
    HasFDerivAt (fun x : E ↦ renormalizedPoincarePotential μ D (poincareReflection a x))
      ((-2 : ℝ) • innerSL ℝ (∫ y in D, poincareReflection a y ∂μ)) 0 := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have : Fact (μ D < ⊤) := ⟨hD_fin⟩
  set F : E → E → ℝ := fun x y ↦ poincareShiftKernel x (poincareReflection a y)
  set F' : E → E → E →L[ℝ] ℝ := fun x y ↦ poincareShiftKernelFDeriv x (poincareReflection a y)
  have hF_meas : ∀ x ∈ ball (0 : E) (1 / 4), AEStronglyMeasurable (F x) (μ.restrict D) := by
    intro x hx
    have hcont : ContinuousOn (fun y ↦ F x y) (ball (0 : E) 1) := by
      have h1 : ContinuousOn (fun y ↦ poincareDenom x (poincareReflection a y))
          (ball (0 : E) 1) := by
        rw [funext fun y ↦ poincareDenom_def x (poincareReflection a y)]
        exact ((continuousOn_const.sub
          (differentiableOn_poincareReflection ha').continuousOn).norm.pow 2
          |>.add ((continuousOn_const.sub
            ((differentiableOn_poincareReflection ha').continuousOn.norm.pow 2)).mul
            continuousOn_const))
      refine ContinuousOn.add continuousOn_const (ContinuousOn.log h1 fun y hy ↦ ?_)
      have hy' : ‖poincareReflection a y‖ < 1 :=
        norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp hy)
      exact (poincareDenom_pos (lt_trans (mem_ball_zero_iff.mp hx) (by norm_num)) hy').ne'
    exact (hcont.aestronglyMeasurable isOpen_ball.measurableSet).mono_measure
      (Measure.restrict_mono hD_sub le_rfl)
  have hF_int : Integrable (F 0) (μ.restrict D) := by
    have hzero : F 0 = fun _ ↦ (0 : ℝ) := by
      ext y
      simp [F, poincareShiftKernel]
    rw [hzero]
    exact integrable_zero _ _ _
  have hF'0_eq : F' 0 = fun y ↦ (-2 : ℝ) • innerSL ℝ (poincareReflection a y) := by
    ext y v
    simp [F', poincareShiftKernelFDeriv, poincareDenomFDeriv, innerSL_apply_apply]
  have hF'_meas : AEStronglyMeasurable (F' 0) (μ.restrict D) := by
    rw [hF'0_eq]
    have hcont : ContinuousOn (fun y ↦ (-2 : ℝ) • innerSL ℝ (poincareReflection a y))
        (ball (0 : E) 1) :=
      ContinuousOn.smul (continuousOn_const (c := (-2 : ℝ)))
        ((innerSL ℝ (E := E)).continuous.comp_continuousOn
          (differentiableOn_poincareReflection ha').continuousOn)
    exact (hcont.aestronglyMeasurable isOpen_ball.measurableSet).mono_measure
      (Measure.restrict_mono hD_sub le_rfl)
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball (0 : E) (1 / 4)) (bound := fun _ ↦ (6 : ℝ))
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num))) hF_meas)
    hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem₀ hD_meas] with y hyD x hx
      exact norm_poincareShiftKernelFDeriv_le (mem_ball_zero_iff.mp hx)
        (norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp (hD_sub hyD))))
    integrableOn_const
    (by
      filter_upwards [ae_restrict_mem₀ hD_meas] with y hyD x hx
      exact hasFDerivAt_poincareShiftKernel (mem_ball_zero_iff.mp hx)
        (norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp (hD_sub hyD))))
  have hpot_eq : ∀ᶠ x in 𝓝 (0 : E),
      renormalizedPoincarePotential μ D (poincareReflection a x) =
        (∫ y in D, F x y ∂μ) + renormalizedPoincarePotential μ D a := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with x hx
    have hx' : ‖x‖ < 1 := lt_trans (mem_ball_zero_iff.mp hx) (by norm_num)
    have hx_ball : x ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hx'
    have hsub := renormalizedPoincarePotential_poincareReflection_sub
      hD_meas hD_sub hD_fin ha hx_ball
    have hcongr :
        ∫ y in D, Real.log (poincareDenom x (poincareReflection a y) / (1 - ‖x‖ ^ 2)) ∂μ =
          ∫ y in D, F x y ∂μ := by
      refine setIntegral_congr_ae₀ hD_meas ?_
      filter_upwards with y hyD
      have hay' : ‖poincareReflection a y‖ < 1 :=
        norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp (hD_sub hyD))
      have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have hd : 0 < poincareDenom x (poincareReflection a y) := poincareDenom_pos hx' hay'
      rw [Real.log_div hd.ne' hx1.ne']
      dsimp only [F, poincareShiftKernel]
      ring
    linarith
  have hderiv_add :=
    (hdiff.add_const (renormalizedPoincarePotential μ D a)).congr_of_eventuallyEq hpot_eq
  refine hderiv_add.congr_fderiv ?_
  ext v
  have hint_refl := integrableOn_poincareReflection hD_meas hD_sub hD_fin ha
  have hF'0_int : Integrable (F' 0) (μ.restrict D) := by
    rw [hF'0_eq]
    exact ((innerSL ℝ (E := E)).integrable_comp hint_refl).smul (-2 : ℝ)
  rw [ContinuousLinearMap.integral_apply hF'0_int]
  have hcongr_v :
      (fun y ↦ F' 0 y v) = fun y ↦ (-2 : ℝ) * innerSL ℝ v (poincareReflection a y) := by
    ext y
    simp [hF'0_eq, innerSL_apply_apply, real_inner_comm]
  rw [hcongr_v, integral_const_mul]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply, real_inner_comm, ← innerSL_apply_apply ℝ v,
    ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_refl]

/-- **Theorem 4.1 (stationarity characterization for the renormalized potential)**
(`\ref{mainth1}`): for any null-measurable `D ⊆ ball (0 : E) 1` with `0 < μ D < ⊤` and any
`a ∈ ball (0 : E) 1`, `a` is a global minimum of `renormalizedPoincarePotential μ D` on
`ball (0 : E) 1` if and only if `∫ y in D, poincareReflection a y ∂μ = 0`. -/
theorem integral_poincareReflection_eq_zero_iff_isMinOn_renormalizedPoincarePotential
    [FiniteDimensional ℝ E] {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < μ D) (hD_fin : μ D < ⊤)
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    ∫ y in D, poincareReflection a y ∂μ = 0 ↔
      IsMinOn (renormalizedPoincarePotential μ D) (ball (0 : E) 1) a := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hdf := hasFDerivAt_renormalizedPoincarePotential_poincareReflection_zero
    hD_meas hD_sub hD_fin ha
  refine ⟨fun hint0 ↦ ?_, fun hmin ↦ ?_⟩
  · have hstat :
        fderiv ℝ (fun x ↦ renormalizedPoincarePotential μ D (poincareReflection a x)) 0 = 0 := by
      rw [hdf.fderiv, hint0, map_zero, smul_zero]
    have hconv_shift : IsStrictlyGeodesicallyConvexOn (Set.univ : Set (Metric.PoincareBall E))
        (fun x ↦ renormalizedPoincarePotential μ D (poincareReflection a x.toBall.1)) := by
      intro u v γ _ _ huv hγ t ht
      refine ⟨mem_univ _, ?_⟩
      let φ : Metric.PoincareBall E ≃ᵢ Metric.PoincareBall E :=
        { toFun := fun w ↦ Metric.PoincareBall.ofBall
            ⟨poincareReflection a w.toBall.1,
              mem_ball_zero_iff.mpr
                (norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp w.toBall.2))⟩
          invFun := fun w ↦ Metric.PoincareBall.ofBall
            ⟨poincareReflection a w.toBall.1,
              mem_ball_zero_iff.mpr
                (norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp w.toBall.2))⟩
          left_inv := fun w ↦ by
            apply Metric.PoincareBall.ofBall.injective; apply Subtype.ext
            exact poincareReflection_involutive ha' (mem_ball_zero_iff.mp w.toBall.2)
          right_inv := fun w ↦ by
            apply Metric.PoincareBall.ofBall.injective; apply Subtype.ext
            exact poincareReflection_involutive ha' (mem_ball_zero_iff.mp w.toBall.2)
          isometry_toFun := fun w₁ w₂ ↦ by
            rw [edist_dist, edist_dist]
            congr 1
            dsimp only
            rw [← poincareDist_eq_poincareBall_dist
                (mem_ball_zero_iff.mpr
                  (norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp w₁.toBall.2)))
                (mem_ball_zero_iff.mpr
                  (norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp w₂.toBall.2))),
              poincareDist_poincareReflection ha'
                (mem_ball_zero_iff.mp w₁.toBall.2) (mem_ball_zero_iff.mp w₂.toBall.2),
              poincareDist_eq_poincareBall_dist w₁.toBall.2 w₂.toBall.2]
            rfl }
      have hφ_uv : φ u ≠ φ v := fun h ↦ huv (φ.injective h)
      have hφ_γ : TauCeti.IsGeodesicSegment (φ ∘ γ) (φ u) (φ v) :=
        ⟨by simp [hγ.source], by simp [hγ.target], fun s hs r hr ↦ by
          simp only [Function.comp_apply, φ.dist_eq, hγ.dist_eq s hs r hr]⟩
      exact (strictlyGeodesicallyConvexOn_renormalizedPoincarePotential
        hD_meas hD_sub hD_pos hD_fin (mem_univ (φ u)) (mem_univ (φ v)) hφ_uv hφ_γ ht).2
    have hmin0 :
        IsMinOn (fun x ↦ renormalizedPoincarePotential μ D (poincareReflection a x))
          (ball (0 : E) 1) 0 :=
      isMinOn_of_hasFDerivAt_zero_of_isStrictlyGeodesicallyConvexOn_poincareBall
        hconv_shift hdf.differentiableAt hstat
    intro y hy
    have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have h := hmin0 (mem_ball_zero_iff.mpr (norm_poincareReflection_lt_one ha' hy'))
    dsimp only [Set.mem_ofPred_eq] at h ⊢
    rwa [poincareReflection_zero_right, poincareReflection_involutive ha' hy'] at h
  · have hmin0 :
        IsMinOn (fun x ↦ renormalizedPoincarePotential μ D (poincareReflection a x))
          (ball (0 : E) 1) 0 := by
      intro x hx
      dsimp only [Set.mem_ofPred_eq]
      rw [poincareReflection_zero_right]
      exact hmin
        (mem_ball_zero_iff.mpr (norm_poincareReflection_lt_one ha' (mem_ball_zero_iff.mp hx)))
    have hlocal :
        IsLocalMin (fun x ↦ renormalizedPoincarePotential μ D (poincareReflection a x)) 0 :=
      hmin0.isLocalMin (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hfd0 :
        fderiv ℝ (fun x ↦ renormalizedPoincarePotential μ D (poincareReflection a x)) 0 = 0 :=
      hlocal.fderiv_eq_zero
    rw [hdf.fderiv] at hfd0
    set I := ∫ y in D, poincareReflection a y ∂μ
    have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L I) hfd0
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      zero_apply, real_inner_self_eq_norm_sq, mul_eq_zero,
      OfNat.ofNat_ne_zero, neg_eq_zero, false_or, sq_eq_zero_iff, norm_eq_zero] at happ
    exact happ

/-- Under boundary logarithmic moment integrability, `renormalizedPoincarePotential μ D x` equals
the constant-shifted Poincaré potential `poincarePotential μ D x - poincarePotential μ D 0` for
every `x ∈ ball (0 : E) 1`. -/
theorem renormalizedPoincarePotential_eq_sub
    {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_fin : μ D < ⊤) (hD_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) D μ)
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    renormalizedPoincarePotential μ D x =
      poincarePotential μ D x - poincarePotential μ D 0 := by
  have h0 : poincarePotential μ D 0 = -∫ y in D, Real.log (1 - ‖y‖ ^ 2) ∂μ := by
    simp [poincarePotential_def]
  have hint := integrableOn_logCoshSq_poincareDist hD_meas hD_sub hD_fin hD_log hx
  rw [renormalizedPoincarePotential_def, poincarePotential_eq_integral_logCoshSq hD_meas hD_sub hx,
    h0, sub_neg_eq_add, ← integral_add hint hD_log]
  refine setIntegral_congr_ae₀ hD_meas ?_
  filter_upwards with y hyD
  exact renormalizedPoincareIntegrand_eq_logCoshSq_add (mem_ball_zero_iff.mp hx)
    (mem_ball_zero_iff.mp (hD_sub hyD))

/-- **Theorem 4.1 (stationarity characterization)** (`\ref{mainth1}`): for `a ∈ ball (0 : E) 1`,
when `y ↦ Real.log (1 - ‖y‖ ^ 2)` is integrable on `D`, `a` is a global minimum of
`poincarePotential μ D` on `ball (0 : E) 1` if and only if
`∫ y in D, poincareReflection a y ∂μ = 0`. -/
theorem integral_poincareReflection_eq_zero_iff_isMinOn_poincarePotential
    [FiniteDimensional ℝ E] {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < μ D) (hD_fin : μ D < ⊤)
    (hD_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) D μ)
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    ∫ y in D, poincareReflection a y ∂μ = 0 ↔
      IsMinOn (poincarePotential μ D) (ball (0 : E) 1) a := by
  rw [integral_poincareReflection_eq_zero_iff_isMinOn_renormalizedPoincarePotential
    hD_meas hD_sub hD_pos hD_fin ha]
  refine ⟨fun hmin y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have h := hmin hy
    dsimp only [Set.mem_ofPred_eq] at h ⊢
    rw [renormalizedPoincarePotential_eq_sub hD_meas hD_sub hD_fin hD_log ha,
      renormalizedPoincarePotential_eq_sub hD_meas hD_sub hD_fin hD_log hy] at h
    linarith
  · have h := hmin hy
    dsimp only [Set.mem_ofPred_eq] at h ⊢
    rw [renormalizedPoincarePotential_eq_sub hD_meas hD_sub hD_fin hD_log ha,
      renormalizedPoincarePotential_eq_sub hD_meas hD_sub hD_fin hD_log hy]
    linarith

/-- **Theorem 4.1** (`\ref{mainth1}`): for a Borel measure `μ` on a finite-dimensional real inner
product space `E` and a `μ`-measurable (`NullMeasurableSet`) subset `D ⊆ ball (0 : E) 1` with
`0 < μ D < ⊤`, there exists a unique point `b ∈ ball (0 : E) 1` such that
`∫ y in D, poincareReflection b y ∂μ = 0`, and this point `b` is the unique global minimum of
`renormalizedPoincarePotential μ D` on `ball (0 : E) 1`. -/
theorem existsUnique_integral_poincareReflection_eq_zero
    [FiniteDimensional ℝ E] {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < μ D) (hD_fin : μ D < ⊤) :
    ∃! b ∈ ball (0 : E) 1, ∫ y in D, poincareReflection b y ∂μ = 0 := by
  obtain ⟨b, ⟨hb_mem, hb_min⟩, hb_uniq⟩ :=
    existsUnique_isMinOn_renormalizedPoincarePotential hD_meas hD_sub hD_pos hD_fin
  refine ⟨b, ⟨hb_mem,
    (integral_poincareReflection_eq_zero_iff_isMinOn_renormalizedPoincarePotential
      hD_meas hD_sub hD_pos hD_fin hb_mem).mpr hb_min⟩, ?_⟩
  rintro c ⟨hc_mem, hc_int⟩
  exact hb_uniq c ⟨hc_mem,
    (integral_poincareReflection_eq_zero_iff_isMinOn_renormalizedPoincarePotential
      hD_meas hD_sub hD_pos hD_fin hc_mem).mp hc_int⟩

/-! ### Definitions 4.2 and 4.3: Measure Barycenter and Conformal Barycenter -/

/-- **Definition 4.2**: the Poincaré barycenter `b(D)` of a subset `D ⊆ ball (0 : E) 1` with respect
to a measure `μ`, defined as the unique point `b ∈ ball (0 : E) 1` satisfying
`∫ y in D, poincareReflection b y ∂μ = 0` (and `0` outside the existence/uniqueness regime). -/
noncomputable def poincareMeasureBarycenter (μ : Measure E) (D : Set E) : E :=
  @dite _ (∃! b ∈ ball (0 : E) 1, ∫ y in D, poincareReflection b y ∂μ = 0)
    (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0)

omit [OpensMeasurableSpace E] in
lemma poincareMeasureBarycenter_def (μ : Measure E) (D : Set E) :
    poincareMeasureBarycenter μ D =
      @dite _ (∃! b ∈ ball (0 : E) 1, ∫ y in D, poincareReflection b y ∂μ = 0)
        (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

omit [OpensMeasurableSpace E] in
lemma poincareMeasureBarycenter_mem_ball {μ : Measure E} {D : Set E}
    (h : ∃! b ∈ ball (0 : E) 1, ∫ y in D, poincareReflection b y ∂μ = 0) :
    poincareMeasureBarycenter μ D ∈ ball (0 : E) 1 := by
  classical
  simp only [poincareMeasureBarycenter, h, dite_eq_left]
  exact h.choose_spec.1.1

theorem integral_poincareReflection_poincareMeasureBarycenter
    [FiniteDimensional ℝ E] {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < μ D) (hD_fin : μ D < ⊤) :
    ∫ y in D, poincareReflection (poincareMeasureBarycenter μ D) y ∂μ = 0 := by
  classical
  have h := existsUnique_integral_poincareReflection_eq_zero hD_meas hD_sub hD_pos hD_fin
  simp only [poincareMeasureBarycenter, h, dite_eq_left]
  exact h.choose_spec.1.2

theorem isMinOn_renormalizedPoincarePotential_poincareMeasureBarycenter
    [FiniteDimensional ℝ E] {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < μ D) (hD_fin : μ D < ⊤) :
    IsMinOn (renormalizedPoincarePotential μ D) (ball (0 : E) 1)
      (poincareMeasureBarycenter μ D) := by
  have h := existsUnique_integral_poincareReflection_eq_zero hD_meas hD_sub hD_pos hD_fin
  exact (integral_poincareReflection_eq_zero_iff_isMinOn_renormalizedPoincarePotential
    hD_meas hD_sub hD_pos hD_fin (poincareMeasureBarycenter_mem_ball h)).mp
    (integral_poincareReflection_poincareMeasureBarycenter hD_meas hD_sub hD_pos hD_fin)

theorem isMinOn_poincarePotential_poincareMeasureBarycenter
    [FiniteDimensional ℝ E] {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < μ D) (hD_fin : μ D < ⊤)
    (hD_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) D μ) :
    IsMinOn (poincarePotential μ D) (ball (0 : E) 1) (poincareMeasureBarycenter μ D) := by
  have h := existsUnique_integral_poincareReflection_eq_zero hD_meas hD_sub hD_pos hD_fin
  exact (integral_poincareReflection_eq_zero_iff_isMinOn_poincarePotential
    hD_meas hD_sub hD_pos hD_fin hD_log (poincareMeasureBarycenter_mem_ball h)).mp
    (integral_poincareReflection_poincareMeasureBarycenter hD_meas hD_sub hD_pos hD_fin)

theorem eq_poincareMeasureBarycenter_of_integral_eq_zero
    [FiniteDimensional ℝ E] {μ : Measure E} {D : Set E}
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < μ D) (hD_fin : μ D < ⊤)
    {b : E} (hb : b ∈ ball (0 : E) 1) (hint : ∫ y in D, poincareReflection b y ∂μ = 0) :
    b = poincareMeasureBarycenter μ D := by
  classical
  have h := existsUnique_integral_poincareReflection_eq_zero hD_meas hD_sub hD_pos hD_fin
  simp only [poincareMeasureBarycenter, h, dite_eq_left]
  exact h.choose_spec.2 b ⟨hb, hint⟩

omit [InnerProductSpace ℝ E] in
/-- Automatic boundary logarithmic moment integrability on any subset of a strict closed ball
`closedBall (0 : E) r` (`r < 1`) with finite `μ`-measure. -/
theorem integrableOn_log_one_sub_norm_sq_of_subset_closedBall
    {μ : Measure E} {D : Set E} {r : ℝ} (hr : r < 1)
    (hD_meas : NullMeasurableSet D μ) (hD_sub : D ⊆ closedBall (0 : E) r) (hD_fin : μ D < ⊤) :
    IntegrableOn (fun y : E ↦ Real.log (1 - ‖y‖ ^ 2)) D μ := by
  have : Fact (μ D < ⊤) := ⟨hD_fin⟩
  have hcont : ContinuousOn (fun y : E ↦ Real.log (1 - ‖y‖ ^ 2)) (closedBall (0 : E) r) := by
    refine ContinuousOn.log (by fun_prop) fun y hy ↦ ?_
    have hyr : ‖y‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hy
    have : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith [norm_nonneg y]
  by_cases hr0 : 0 ≤ r
  · have h1r : 0 < 1 - r ^ 2 := by nlinarith
    refine (integrableOn_const (C := -Real.log (1 - r ^ 2))).mono'
      ((hcont.aestronglyMeasurable measurableSet_closedBall).mono_measure
        (Measure.restrict_mono hD_sub le_rfl)) ?_
    filter_upwards [ae_restrict_mem₀ hD_meas] with y hyD
    have hyr : ‖y‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hD_sub hyD
    have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos h1y.le (by linarith [sq_nonneg ‖y‖]))]
    exact neg_le_neg (Real.log_le_log h1r (by nlinarith [norm_nonneg y]))
  · have hemp : D = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      intro hyD
      have hyr : ‖y‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hD_sub hyD
      linarith [norm_nonneg y]
    subst hemp
    simp

end PoincareBarycenterThm

section ConformalBarycenterDef

/-- **Definition 4.3**: the conformal barycenter `c(D)` of a subset `D ⊆ ball (0 : E) 1`, defined
as the barycenter of `D` with respect to the Poincaré hyperbolic volume measure
`poincareMeasure E` (`\ref{hyp_meas}`). -/
noncomputable def conformalBarycenter (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (D : Set E) : E :=
  poincareMeasureBarycenter (poincareMeasure E) D

lemma conformalBarycenter_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (D : Set E) :
    conformalBarycenter E D = poincareMeasureBarycenter (poincareMeasure E) D := rfl

theorem conformalBarycenter_mem_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] {D : Set E}
    (hD_meas : NullMeasurableSet D (poincareMeasure E)) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < poincareMeasure E D) (hD_fin : poincareMeasure E D < ⊤) :
    conformalBarycenter E D ∈ ball (0 : E) 1 :=
  poincareMeasureBarycenter_mem_ball
    (existsUnique_integral_poincareReflection_eq_zero hD_meas hD_sub hD_pos hD_fin)

theorem integral_poincareReflection_conformalBarycenter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] {D : Set E}
    (hD_meas : NullMeasurableSet D (poincareMeasure E)) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < poincareMeasure E D) (hD_fin : poincareMeasure E D < ⊤) :
    ∫ y in D, poincareReflection (conformalBarycenter E D) y ∂poincareMeasure E = 0 :=
  integral_poincareReflection_poincareMeasureBarycenter hD_meas hD_sub hD_pos hD_fin

theorem eq_conformalBarycenter_of_integral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] {D : Set E}
    (hD_meas : NullMeasurableSet D (poincareMeasure E)) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < poincareMeasure E D) (hD_fin : poincareMeasure E D < ⊤)
    {c : E} (hc : c ∈ ball (0 : E) 1)
    (hint : ∫ y in D, poincareReflection c y ∂poincareMeasure E = 0) :
    c = conformalBarycenter E D :=
  eq_poincareMeasureBarycenter_of_integral_eq_zero hD_meas hD_sub hD_pos hD_fin hc hint

end ConformalBarycenterDef

section PoincareFiniteAndInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-! ### Corollary 4.4 (`\ref{t1}`), Definition 4.5 (`\ref{t3}`), and Theorem 4.6 -/

/-- The finite Poincaré potential `G_N(y)` for a tuple `x : ι → E` of points in `ball (0 : E) 1`. -/
noncomputable def finitePoincarePotential {ι : Type*} [Fintype ι] (x : ι → E) (y : E) : ℝ :=
  -∑ i : ι, Real.log ((1 - ‖y‖ ^ 2) * (1 - ‖x i‖ ^ 2) / poincareDenom y (x i))

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma finitePoincarePotential_def {ι : Type*} [Fintype ι] (x : ι → E) (y : E) :
    finitePoincarePotential x y =
      -∑ i : ι, Real.log ((1 - ‖y‖ ^ 2) * (1 - ‖x i‖ ^ 2) / poincareDenom y (x i)) := rfl

private noncomputable def tupleDiracMeasure {ι : Type*} [Fintype ι] (x : ι → E) : Measure E :=
  ∑ i : ι, Measure.dirac (x i)

private lemma restrict_dirac_of_mem {α : Type*} [MeasurableSpace α]
    {s : Set α} (hs : MeasurableSet s) {a : α} (ha : a ∈ s) :
    (Measure.dirac a).restrict s = Measure.dirac a := by
  ext t ht
  by_cases hta : a ∈ t
  · simp [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hs),
      Measure.dirac_apply' _ ht, ha, hta]
  · simp [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hs),
      Measure.dirac_apply' _ ht, hta]

omit [InnerProductSpace ℝ E] in
private lemma integrable_sum_dirac_ball {ι F : Type*} [NormedAddCommGroup F]
    (s : Finset ι) {x : ι → E} (hx : ∀ i, x i ∈ ball (0 : E) 1) (f : E → F) :
    Integrable f ((∑ i ∈ s, Measure.dirac (x i)).restrict (ball (0 : E) 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Measure.restrict_add]
    refine Integrable.add_measure ?_ ih
    rw [restrict_dirac_of_mem measurableSet_ball (hx a)]
    exact integrable_dirac (by simp)

omit [InnerProductSpace ℝ E] in
private lemma integrableOn_tupleDiracMeasure {ι : Type*} [Fintype ι]
    (x : ι → E) (hx : ∀ i, x i ∈ ball (0 : E) 1) (f : E → ℝ) :
    IntegrableOn f (ball (0 : E) 1) (tupleDiracMeasure x) :=
  integrable_sum_dirac_ball Finset.univ hx f

omit [InnerProductSpace ℝ E] in
private lemma poincarePotential_tupleDiracMeasure {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : ∀ i, x i ∈ ball (0 : E) 1) (y : E) :
    poincarePotential (tupleDiracMeasure x) (ball (0 : E) 1) y = finitePoincarePotential x y := by
  classical
  rw [poincarePotential_def, finitePoincarePotential_def, tupleDiracMeasure]
  congr 1
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add,
      integral_add_measure, ih, restrict_dirac_of_mem measurableSet_ball (hx a), integral_dirac]
    · rw [restrict_dirac_of_mem measurableSet_ball (hx a)]
      exact integrable_dirac (by simp)
    · exact integrable_sum_dirac_ball s hx _

private lemma integral_tupleDiracMeasure [CompleteSpace E] {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : ∀ i, x i ∈ ball (0 : E) 1) (f : E → E) :
    ∫ z in ball (0 : E) 1, f z ∂tupleDiracMeasure x = ∑ i : ι, f (x i) := by
  classical
  rw [tupleDiracMeasure]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add,
      integral_add_measure, ih, restrict_dirac_of_mem measurableSet_ball (hx a), integral_dirac]
    · rw [restrict_dirac_of_mem measurableSet_ball (hx a)]
      exact integrable_dirac (by simp)
    · exact integrable_sum_dirac_ball s hx f

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] in
private lemma tupleDiracMeasure_ball_eq_card {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : ∀ i, x i ∈ ball (0 : E) 1) :
    tupleDiracMeasure x (ball (0 : E) 1) = Fintype.card ι := by
  classical
  simp [tupleDiracMeasure, Measure.dirac_apply_of_mem (hx _)]

/-- **Corollary 4.4 (existence and uniqueness of centering reflection)** (`\ref{t1}`): for any
nonempty finite tuple `x : ι → E` of points in `ball (0 : E) 1`, there exists a unique point
`c ∈ ball (0 : E) 1` such that `∑ i : ι, poincareReflection c (x i) = 0`, and `c` is the unique
global minimum of `finitePoincarePotential x` on `ball (0 : E) 1`. -/
theorem existsUnique_sum_poincareReflection_eq_zero
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → E} (hx : ∀ i, x i ∈ ball (0 : E) 1) :
    ∃! c ∈ ball (0 : E) 1, ∑ i : ι, poincareReflection c (x i) = 0 := by
  have hpos : 0 < tupleDiracMeasure x (ball (0 : E) 1) := by
    rw [tupleDiracMeasure_ball_eq_card hx]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hfin : tupleDiracMeasure x (ball (0 : E) 1) < ⊤ := by
    rw [tupleDiracMeasure_ball_eq_card hx]
    exact ENNReal.natCast_lt_top _
  obtain ⟨c, ⟨hc_mem, hc_int⟩, hc_uniq⟩ :=
    existsUnique_integral_poincareReflection_eq_zero measurableSet_ball.nullMeasurableSet
      Subset.rfl hpos hfin
  rw [integral_tupleDiracMeasure hx] at hc_int
  refine ⟨c, ⟨hc_mem, hc_int⟩, ?_⟩
  rintro b ⟨hb_mem, hb_sum⟩
  exact hc_uniq b ⟨hb_mem, by rw [integral_tupleDiracMeasure hx]; exact hb_sum⟩

/-- **Corollary 4.4** (`\ref{t1}`):
1. There exists a Möbius self-map `m = poincareMoebius U c` (`c ∈ ball (0 : E) 1`) centering
   `x : ι → E` (`∑ i, m (x i) = 0`), unique up to post-composition by an orthogonal linear
   isometry `A : E ≃ₗᵢ[ℝ] E`.
2. For any such decomposition `m = poincareMoebius U c`, the center `c` is the unique global
   minimum of `finitePoincarePotential x` on `ball (0 : E) 1`. -/
theorem corollary_t1_moebius_centered
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → E} (hx : ∀ i, x i ∈ ball (0 : E) 1) :
    (∃ (U : E ≃ₗᵢ[ℝ] E) (c : E),
      c ∈ ball (0 : E) 1 ∧ ∑ i : ι, poincareMoebius U c (x i) = 0) ∧
    (∀ (U₁ U₂ : E ≃ₗᵢ[ℝ] E) {c₁ c₂ : E},
      c₁ ∈ ball (0 : E) 1 → c₂ ∈ ball (0 : E) 1 →
      ∑ i : ι, poincareMoebius U₁ c₁ (x i) = 0 →
      ∑ i : ι, poincareMoebius U₂ c₂ (x i) = 0 →
      c₁ = c₂ ∧ ∃ A : E ≃ₗᵢ[ℝ] E, ∀ y, poincareMoebius U₂ c₂ y = A (poincareMoebius U₁ c₁ y)) ∧
    (∀ (U : E ≃ₗᵢ[ℝ] E) {c : E},
      c ∈ ball (0 : E) 1 → ∑ i : ι, poincareMoebius U c (x i) = 0 →
      IsMinOn (finitePoincarePotential x) (ball (0 : E) 1) c ∧
      ∀ b ∈ ball (0 : E) 1, IsMinOn (finitePoincarePotential x) (ball (0 : E) 1) b → b = c) := by
  obtain ⟨c₀, ⟨hc₀_mem, hc₀_sum⟩, hc₀_uniq⟩ := existsUnique_sum_poincareReflection_eq_zero hx
  have hpos : 0 < tupleDiracMeasure x (ball (0 : E) 1) := by
    rw [tupleDiracMeasure_ball_eq_card hx]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hfin : tupleDiracMeasure x (ball (0 : E) 1) < ⊤ := by
    rw [tupleDiracMeasure_ball_eq_card hx]
    exact ENNReal.natCast_lt_top _
  have hlog : IntegrableOn (fun y : E ↦ Real.log (1 - ‖y‖ ^ 2))
      (ball (0 : E) 1) (tupleDiracMeasure x) :=
    integrableOn_tupleDiracMeasure x hx _
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E, c₀, hc₀_mem, by simpa [poincareMoebius_def] using hc₀_sum⟩,
    ?_, ?_⟩
  · intro U₁ U₂ c₁ c₂ hc₁ hc₂ hsum₁ hsum₂
    have hs₁ : ∑ i : ι, poincareReflection c₁ (x i) = 0 := by
      apply U₁.injective
      rw [map_sum, map_zero]
      simpa [poincareMoebius_def] using hsum₁
    have hs₂ : ∑ i : ι, poincareReflection c₂ (x i) = 0 := by
      apply U₂.injective
      rw [map_sum, map_zero]
      simpa [poincareMoebius_def] using hsum₂
    have hc12 : c₁ = c₂ := (hc₀_uniq c₁ ⟨hc₁, hs₁⟩).trans (hc₀_uniq c₂ ⟨hc₂, hs₂⟩).symm
    subst hc12
    refine ⟨rfl, U₁.symm.trans U₂, fun y ↦ ?_⟩
    simp [poincareMoebius_def]
  · intro U c hc hsum
    have hs : ∑ i : ι, poincareReflection c (x i) = 0 := by
      apply U.injective
      rw [map_sum, map_zero]
      simpa [poincareMoebius_def] using hsum
    have hmin_pot : IsMinOn (poincarePotential (tupleDiracMeasure x) (ball (0 : E) 1))
        (ball (0 : E) 1) c :=
      (integral_poincareReflection_eq_zero_iff_isMinOn_poincarePotential
        measurableSet_ball.nullMeasurableSet Subset.rfl hpos hfin hlog hc).mp
        (by rw [integral_tupleDiracMeasure hx]; exact hs)
    have hmin_fin : IsMinOn (finitePoincarePotential x) (ball (0 : E) 1) c := by
      intro y hy
      have h := hmin_pot hy
      dsimp only [Set.mem_ofPred_eq] at h ⊢
      rwa [poincarePotential_tupleDiracMeasure hx, poincarePotential_tupleDiracMeasure hx] at h
    refine ⟨hmin_fin, fun b hb hb_min ↦ ?_⟩
    have hb_pot : IsMinOn (poincarePotential (tupleDiracMeasure x) (ball (0 : E) 1))
        (ball (0 : E) 1) b := by
      intro y hy
      have h := hb_min hy
      dsimp only [Set.mem_ofPred_eq] at h ⊢
      rw [poincarePotential_tupleDiracMeasure hx, poincarePotential_tupleDiracMeasure hx]
      exact h
    have hb_sum : ∑ i : ι, poincareReflection b (x i) = 0 := by
      rw [← integral_tupleDiracMeasure hx]
      exact (integral_poincareReflection_eq_zero_iff_isMinOn_poincarePotential
        measurableSet_ball.nullMeasurableSet Subset.rfl hpos hfin hlog hb).mpr hb_pot
    exact (hc₀_uniq b ⟨hb, hb_sum⟩).trans (hc₀_uniq c ⟨hc, hs⟩).symm

/-- **Definition 4.5** (`\ref{t3}`): the conformal barycenter of a finite tuple `x : ι → E` of
points in `ball (0 : E) 1`, defined as the unique point `c ∈ ball (0 : E) 1` satisfying
`∑ i : ι, poincareReflection c (x i) = 0` (and `0` outside the existence/uniqueness regime). -/
noncomputable def finiteConformalBarycenter {ι : Type*} [Fintype ι] (x : ι → E) : E :=
  @dite _ (∃! c ∈ ball (0 : E) 1, ∑ i : ι, poincareReflection c (x i) = 0)
    (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma finiteConformalBarycenter_def {ι : Type*} [Fintype ι] (x : ι → E) :
    finiteConformalBarycenter x =
      @dite _ (∃! c ∈ ball (0 : E) 1, ∑ i : ι, poincareReflection c (x i) = 0)
        (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma finiteConformalBarycenter_mem_ball {ι : Type*} [Fintype ι] {x : ι → E}
    (h : ∃! c ∈ ball (0 : E) 1, ∑ i : ι, poincareReflection c (x i) = 0) :
    finiteConformalBarycenter x ∈ ball (0 : E) 1 := by
  classical
  simp only [finiteConformalBarycenter, h, dite_eq_left]
  exact h.choose_spec.1.1

theorem sum_poincareReflection_finiteConformalBarycenter
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → E} (hx : ∀ i, x i ∈ ball (0 : E) 1) :
    ∑ i : ι, poincareReflection (finiteConformalBarycenter x) (x i) = 0 := by
  classical
  have h := existsUnique_sum_poincareReflection_eq_zero hx
  simp only [finiteConformalBarycenter, h, dite_eq_left]
  exact h.choose_spec.1.2

theorem isMinOn_finitePoincarePotential_finiteConformalBarycenter
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → E} (hx : ∀ i, x i ∈ ball (0 : E) 1) :
    IsMinOn (finitePoincarePotential x) (ball (0 : E) 1) (finiteConformalBarycenter x) := by
  have h := existsUnique_sum_poincareReflection_eq_zero hx
  exact ((corollary_t1_moebius_centered hx).2.2 (LinearIsometryEquiv.refl ℝ E)
    (finiteConformalBarycenter_mem_ball h)
    (by simpa [poincareMoebius_def] using sum_poincareReflection_finiteConformalBarycenter hx)).1

theorem eq_finiteConformalBarycenter_of_sum_eq_zero
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → E} (hx : ∀ i, x i ∈ ball (0 : E) 1)
    {c : E} (hc : c ∈ ball (0 : E) 1) (hsum : ∑ i : ι, poincareReflection c (x i) = 0) :
    c = finiteConformalBarycenter x := by
  classical
  have h := existsUnique_sum_poincareReflection_eq_zero hx
  simp only [finiteConformalBarycenter, h, dite_eq_left]
  exact h.choose_spec.2 c ⟨hc, hsum⟩

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] in
private lemma integrableOn_finset_count {α E' : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E'] (S : Finset α) (f : α → E') :
    IntegrableOn f (S : Set α) Measure.count := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, insert_eq]
    exact IntegrableOn.union
      (integrableOn_singleton eNorm_ne_top
        (by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)) ih

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] in
private lemma setIntegral_finset_count {α E' : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    (S : Finset α) (f : α → E') :
    ∫ y in (S : Set α), f y ∂Measure.count = ∑ y ∈ S, f y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsing : IntegrableOn f ({a} : Set α) Measure.count :=
      integrableOn_singleton eNorm_ne_top
        (by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)
    have hrest : IntegrableOn f (s : Set α) Measure.count := integrableOn_finset_count s f
    rw [Finset.coe_insert, insert_eq,
      setIntegral_union (disjoint_singleton_left.mpr ha) s.measurableSet hsing hrest,
      integral_singleton, Finset.sum_insert ha, ih]
    simp [Measure.real]

/-- Agreement of the counting-measure Poincaré barycenter (`\ref{count}`) on a nonempty finite
subset `S ⊆ ball (0 : E) 1` with `finiteConformalBarycenter` of its subtype enumeration. -/
theorem poincareMeasureBarycenter_count_eq_finiteConformalBarycenter
    [FiniteDimensional ℝ E] [MeasurableSingletonClass E]
    {S : Finset E} (hS_ne : S.Nonempty) (hS_sub : (S : Set E) ⊆ ball (0 : E) 1) :
    poincareMeasureBarycenter (Measure.count : Measure E) (S : Set E) =
      finiteConformalBarycenter (fun i : S ↦ (i : E)) := by
  have : Nonempty S := hS_ne.to_subtype
  have hS_meas : MeasurableSet (S : Set E) := S.measurableSet
  have hS_pos : 0 < (Measure.count : Measure E) (S : Set E) := by
    rw [Measure.count_apply hS_meas, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_pos.mpr hS_ne.card_pos
  have hS_fin : (Measure.count : Measure E) (S : Set E) < ⊤ := by
    rw [Measure.count_apply hS_meas, Set.encard_coe_eq_coe_finsetCard]
    exact ENNReal.natCast_lt_top _
  have hx : ∀ i : S, (i : E) ∈ ball (0 : E) 1 := fun i ↦ hS_sub i.2
  have hsum : ∑ i : S, poincareReflection
      (poincareMeasureBarycenter (Measure.count : Measure E) (S : Set E)) (i : E) = 0 := by
    have hint := integral_poincareReflection_poincareMeasureBarycenter
      hS_meas.nullMeasurableSet hS_sub hS_pos hS_fin
    rw [setIntegral_finset_count, ← Finset.sum_coe_sort S] at hint
    exact hint
  exact eq_finiteConformalBarycenter_of_sum_eq_zero hx
    (poincareMeasureBarycenter_mem_ball
      (existsUnique_integral_poincareReflection_eq_zero
        hS_meas.nullMeasurableSet hS_sub hS_pos hS_fin))
    hsum

/-- **Theorem 4.6 (conformal invariance for finite sets)**: for any Möbius transformation
`h = poincareMoebius U a` (`a ∈ ball (0 : E) 1`) and finite tuple `x : ι → E` in `ball (0 : E) 1`,
`finiteConformalBarycenter (fun i ↦ h (x i)) = h (finiteConformalBarycenter x)`. -/
theorem finiteConformalBarycenter_comp_poincareMoebius
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : E ≃ₗᵢ[ℝ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {x : ι → E} (hx : ∀ i, x i ∈ ball (0 : E) 1) :
    finiteConformalBarycenter (fun i ↦ poincareMoebius U a (x i)) =
      poincareMoebius U a (finiteConformalBarycenter x) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set h := poincareMoebius U a
  have hh_maps : MapsTo h (ball (0 : E) 1) (ball (0 : E) 1) := mapsTo_poincareMoebius_ball U ha
  set c := finiteConformalBarycenter x
  have hc_mem : c ∈ ball (0 : E) 1 :=
    finiteConformalBarycenter_mem_ball (existsUnique_sum_poincareReflection_eq_zero hx)
  obtain ⟨A, hA⟩ := poincareMoebius_conj_poincareReflection U ha' (mem_ball_zero_iff.mp hc_mem)
  have hsum_c : ∑ i : ι, poincareReflection c (x i) = 0 :=
    sum_poincareReflection_finiteConformalBarycenter hx
  have hsum_hc : ∑ i : ι, poincareReflection (h c) (h (x i)) = 0 := by
    have hcongr : ∀ i : ι,
        poincareReflection (h c) (h (x i)) = A (poincareReflection c (x i)) :=
      fun i ↦ hA (x i) (hx i)
    simp_rw [hcongr, ← map_sum, hsum_c, map_zero]
  exact (eq_finiteConformalBarycenter_of_sum_eq_zero
    (fun i ↦ hh_maps (hx i)) (hh_maps hc_mem) hsum_hc).symm

end PoincareFiniteAndInvariance

section ConformalInvarianceSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 4.6 (conformal invariance for sets)**: for any Möbius transformation
`h = poincareMoebius U a` (`a ∈ ball (0 : E) 1`) and `poincareMeasure`-measurable
(`NullMeasurableSet`) subset `D ⊆ ball (0 : E) 1` with `0 < poincareMeasure E D < ⊤`,
the conformal barycenter satisfies
`conformalBarycenter E (h '' D) = h (conformalBarycenter E D)`. -/
theorem conformalBarycenter_image_poincareMoebius
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (U : E ≃ₗᵢ[ℝ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {D : Set E} (hD_meas : NullMeasurableSet D (poincareMeasure E)) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < poincareMeasure E D) (hD_fin : poincareMeasure E D < ⊤) :
    conformalBarycenter E (poincareMoebius U a '' D) =
      poincareMoebius U a (conformalBarycenter E D) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set h := poincareMoebius U a
  have hh_maps : MapsTo h (ball (0 : E) 1) (ball (0 : E) 1) := mapsTo_poincareMoebius_ball U ha
  have himg_meas : NullMeasurableSet (h '' D) (poincareMeasure E) :=
    nullMeasurableSet_image_poincareMoebius U ha hD_meas hD_sub
  have himg_sub : h '' D ⊆ ball (0 : E) 1 := (image_mono hD_sub).trans hh_maps.image_subset
  have himg_pos : 0 < poincareMeasure E (h '' D) := by
    rwa [poincareMeasure_image_poincareMoebius_nullMeasurable U ha hD_meas hD_sub]
  have himg_fin : poincareMeasure E (h '' D) < ⊤ := by
    rwa [poincareMeasure_image_poincareMoebius_nullMeasurable U ha hD_meas hD_sub]
  set c := conformalBarycenter E D
  have hc_mem : c ∈ ball (0 : E) 1 :=
    conformalBarycenter_mem_ball hD_meas hD_sub hD_pos hD_fin
  have hhc_mem : h c ∈ ball (0 : E) 1 := hh_maps hc_mem
  obtain ⟨A, hA⟩ := poincareMoebius_conj_poincareReflection U ha' (mem_ball_zero_iff.mp hc_mem)
  have hint_c : ∫ x in D, poincareReflection c x ∂poincareMeasure E = 0 :=
    integral_poincareReflection_conformalBarycenter hD_meas hD_sub hD_pos hD_fin
  have hint_hc : ∫ y in h '' D, poincareReflection (h c) y ∂poincareMeasure E = 0 := by
    rw [integral_image_poincareMoebius_poincareMeasure_nullMeasurable U ha hD_meas hD_sub]
    have hcongr :
        (fun x ↦ poincareReflection (h c) (h x)) =ᵐ[(poincareMeasure E).restrict D]
          (fun x ↦ A.toContinuousLinearEquiv.toContinuousLinearMap (poincareReflection c x)) := by
      filter_upwards [ae_restrict_mem₀ hD_meas] with x hxD
      exact hA x (hD_sub hxD)
    rw [integral_congr_ae hcongr,
      ContinuousLinearMap.integral_comp_comm
        A.toContinuousLinearEquiv.toContinuousLinearMap
        (integrableOn_poincareReflection hD_meas hD_sub hD_fin hc_mem),
      hint_c, map_zero]
  exact (eq_conformalBarycenter_of_integral_eq_zero
    himg_meas himg_sub himg_pos himg_fin hhc_mem hint_hc).symm

end ConformalInvarianceSets

end Papers.arxiv_2410_02257

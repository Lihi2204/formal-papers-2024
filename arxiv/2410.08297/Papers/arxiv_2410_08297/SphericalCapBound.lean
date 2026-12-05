module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bresch, Dirk A. Lorenz, Felix
   Schneppe, Maximilian Winkler, "Matrix-Free Stochastic Calculation of Operator Norms Without
   Using Adjoints", arXiv:2410.08297 (v3), https://arxiv.org/abs/2410.08297, DOI:
   https://doi.org/10.1137/25m1772277. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2410_08297.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import PaperLib.Geometry.Sphere.CapVolume
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Uniform Lower Bound on Spherical Cap Escape Probabilities

This module establishes the uniform positive lower bound on the probability of sampling an
orthogonal unit search direction whose line-search ray enters an $\varepsilon$-ball or a
polar-angle spherical cap around a target unit vector or its antipode, formalizing the
conic-section spherical cap estimate, regularized incomplete Beta lower bound, and
Gamma/Beta estimate from Jonas Bresch, Dirk A. Lorenz, Felix Schneppe, and Maximilian Winkler,
*"Matrix-Free Stochastic Calculation of Operator Norms Without Using Adjoints"*
(`arXiv:2410.08297v3`), under standard Lean axioms.

## Main Results

* `isOpen_capDirsSphere`, `measurableSet_capDirsSphere`, `measurableSet_orthCapDirs`: openness and
  Borel measurability of the set of admissible orthogonal search directions.
* `exists_ball_subset_capDirsSphere`: every pair of unit vectors $v, v^* \in \mathbb{S}^{d-1}$
  ($d \ge 2$) admits a unit direction $u \in \mathbb{S}^{d-1} \cap \{v\}^\perp$ whose open metric
  cap of radius $\varepsilon / 2$ is contained in `capDirsSphere ε v v_star`.
* `exists_linearIsometryEquiv_sphere_northPole`, `uniformSphereMeasure_ball_eq_modelCapProb`:
  orthogonal invariance transporting any metric cap of radius $\varepsilon / 2$ on a
  $(d - 1)$-dimensional sphere to the canonical north-pole cap probability `modelCapProb`.
* `modelCapProb_pos`, `inf_probability_capDirs`, `inf_probability_capDirs_iInf`: strict positivity
  of the model cap probability $p_{\varepsilon, d} > 0$ and uniform lower bound on
  $\mathcal{U}_v(D_v)$ across all $v, v^* \in \mathbb{S}^{d-1}$.
* `polarCapDirs`, `polarCapDirsSphere`, `mem_polarCapDirs_iff_closedSphericalCap`,
  `measurableSet_polarCapDirsSphere`: polar-angle direction set $D_v$ defined via
  `Metric.closedSphericalCap`, and its Borel measurability.
* `regularizedIncompleteBeta_le_polarCapDirsSphere`, `inf_polarCapDirsSphere_eq_const`:
  uniform rotational-invariant positive constant $p_{\theta,d}$ and lower bound
  $I_{\sin^2\theta}((d-2)/2, 1/2) \le p_{\theta,d}$ (repaired with $\cos\theta < 1$, together
  with counterexamples at $\theta = 2\pi$).
* `lower_bound_reg_inc_Beta`, `sin_rpow_le_reg_inc_Beta_le_inf_polarCapDirs`: regularized
  incomplete Beta lower bound $I_x((d-2)/2, 1/2) \ge \frac{1}{2\sqrt{\pi d}} (\sqrt{x})^{d-2}$
  for $d \ge 3$ and resulting explicit $\sin(\theta)^{d-2}$ lower bound.
-/

public section

namespace Papers.arxiv_2410_08297

open scoped InnerProductSpace Real ENNReal
open MeasureTheory Metric Module TauCeti.Probability

variable {d : ℕ}

/-! ### Openness and measurability of admissible search directions -/

/-- Ambient open cone preimage of vectors $x \in \mathbb{R}^d$ whose affine ray $v + \tau x$
normalizes into the open $\varepsilon$-balls around $v^*$ or $-v^*$. -/
private def rayBallPreimage (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ τ : ℝ, ‖v + τ • x‖ ≠ 0 ∧
    (‖(‖v + τ • x‖)⁻¹ • (v + τ • x) - v_star‖ < ε ∨
      ‖(‖v + τ • x‖)⁻¹ • (v + τ • x) - (-v_star)‖ < ε)}

private theorem isOpen_rayBallPreimage (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d)) :
    IsOpen (rayBallPreimage ε v v_star) := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨τ, hne, hor⟩
  set φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ v + τ • x
  have hφ_cont : Continuous φ := by fun_prop
  have hnorm_cont : Continuous (fun x ↦ ‖φ x‖) := continuous_norm.comp hφ_cont
  have hpsi_contAt : ContinuousAt (fun x ↦ (‖φ x‖)⁻¹ • φ x) x₀ :=
    (hnorm_cont.continuousAt.inv₀ hne).smul hφ_cont.continuousAt
  have hev_ne : ∀ᶠ x in nhds x₀, ‖φ x‖ ≠ 0 := hnorm_cont.continuousAt.eventually_ne hne
  have hev_or : ∀ᶠ x in nhds x₀,
      ‖(‖φ x‖)⁻¹ • φ x - v_star‖ < ε ∨ ‖(‖φ x‖)⁻¹ • φ x - (-v_star)‖ < ε := by
    rcases hor with h1 | h2
    · have hcont1 : ContinuousAt (fun x ↦ ‖(‖φ x‖)⁻¹ • φ x - v_star‖) x₀ :=
        continuous_norm.continuousAt.comp (hpsi_contAt.sub continuousAt_const)
      exact (hcont1.eventually (isOpen_Iio.mem_nhds h1)).mono fun _ hx ↦ Or.inl hx
    · have hcont2 : ContinuousAt (fun x ↦ ‖(‖φ x‖)⁻¹ • φ x - (-v_star)‖) x₀ :=
        continuous_norm.continuousAt.comp (hpsi_contAt.sub continuousAt_const)
      exact (hcont2.eventually (isOpen_Iio.mem_nhds h2)).mono fun _ hx ↦ Or.inr hx
  exact (hev_ne.and hev_or).mono fun x ⟨hx_ne, hx_or⟩ ↦ ⟨τ, hx_ne, hx_or⟩

/-- The set `orthCapDirs ε v v_star` of orthogonal directions in $\mathbb{R}^d$ is Borel
measurable. -/
theorem measurableSet_orthCapDirs (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (orthCapDirs ε v v_star) := by
  have heq : orthCapDirs ε v v_star = {x | ⟪x, v⟫_ℝ = 0} ∩ rayBallPreimage ε v v_star := by
    ext x
    simp [mem_orthCapDirs_iff, rayBallPreimage]
  rw [heq]
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | ⟪x, v⟫_ℝ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact hclosed.measurableSet.inter (isOpen_rayBallPreimage ε v v_star).measurableSet

/-- The spherical direction set `capDirsSphere ε v v_star` is open in the unit sphere of
`(ℝ ∙ v)ᗮ`. -/
theorem isOpen_capDirsSphere (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d)) :
    IsOpen (capDirsSphere ε v v_star) := by
  have heq : capDirsSphere ε v v_star =
      (fun x : sphere (0 : (ℝ ∙ v)ᗮ) 1 ↦ ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))) ⁻¹'
        rayBallPreimage ε v v_star := by
    ext x
    have horth : ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.1.2
    simp [mem_capDirsSphere_iff, mem_orthCapDirs_iff, rayBallPreimage, horth]
  rw [heq]
  exact (isOpen_rayBallPreimage ε v v_star).preimage (by fun_prop)

/-- The spherical direction set `capDirsSphere ε v v_star` is Borel measurable. -/
theorem measurableSet_capDirsSphere (ε : ℝ) (v v_star : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (capDirsSphere ε v v_star) :=
  (isOpen_capDirsSphere ε v v_star).measurableSet

/-! ### Dimension and norm identities on `(ℝ ∙ v)ᗮ` -/

/-- For a unit vector $v \in \mathbb{R}^d$, the orthogonal complement `(ℝ ∙ v)ᗮ` has dimension
$d - 1$. -/
theorem finrank_orthogonal_span_unit {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hsum
  omega

private theorem norm_coe_sphere_orth {v : EuclideanSpace ℝ (Fin d)}
    (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) :
    ‖((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  rw [Submodule.norm_coe, mem_sphere_zero_iff_norm.mp x.2]

private theorem inner_unit_coe_sphere_orth {v : EuclideanSpace ℝ (Fin d)}
    (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) :
    ⟪v, ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.1.2

private theorem norm_add_smul_sphere_orth {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) (τ : ℝ) :
    ‖v + τ • ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))‖ = √(1 + τ ^ 2) := by
  set x_vec : EuclideanSpace ℝ (Fin d) := ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))
  have hx : ‖x_vec‖ = 1 := norm_coe_sphere_orth x
  have hvx : ⟪v, x_vec⟫_ℝ = 0 := inner_unit_coe_sphere_orth x
  have hsq : ‖v + τ • x_vec‖ ^ 2 = 1 + τ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hvx, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hv, hx, one_pow, mul_one, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg (v + τ • x_vec)), hsq]

private theorem dist_sphere_orth_eq_norm_sub {v : EuclideanSpace ℝ (Fin d)}
    (x u : sphere (0 : (ℝ ∙ v)ᗮ) 1) :
    dist x u =
      ‖((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)) -
        ((u : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))‖ := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm]

/-! ### Geometric spherical-cap inclusion -/

/-- Upper-hemisphere spherical cap inclusion: when $w^* \in \mathbb{S}^{d-1}$ satisfies
$\langle w^*, v \rangle \ge 0$, there is a unit vector $u \in \mathbb{S}^{d-1} \cap \{v\}^\perp$
such that every $x$ within distance $\varepsilon / 2$ of $u$ admits a stepsize
$\tau \in \mathbb{R}$ whose normalized ray point lands within $\varepsilon$ of $w^*$. -/
private theorem exists_ball_ray_lt_of_inner_nonneg (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {v w_star : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hws : ‖w_star‖ = 1)
    (hα_nonneg : 0 ≤ ⟪w_star, v⟫_ℝ) :
    ∃ u : sphere (0 : (ℝ ∙ v)ᗮ) 1, ∀ x : sphere (0 : (ℝ ∙ v)ᗮ) 1, dist x u < ε / 2 →
      ∃ τ : ℝ, ‖v + τ • ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))‖ ≠ 0 ∧
        ‖(‖v + τ • ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))‖)⁻¹ •
          (v + τ • ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))) - w_star‖ < ε := by
  set α : ℝ := ⟪w_star, v⟫_ℝ
  set w : EuclideanSpace ℝ (Fin d) := orthProjCompl v w_star
  have hw_orth : w ∈ (ℝ ∙ v)ᗮ := orthProjCompl_mem_orthogonal hv w_star
  have hvw : ⟪v, w⟫_ℝ = 0 := inner_orthProjCompl_left hv w_star
  have hw_decomp : w_star = α • v + w := by
    simp [w, α, orthProjCompl_apply]
  have hpyth : α ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h1 : ‖α • v + w‖ ^ 2 = 1 := by rw [← hw_decomp, hws, one_pow]
    rw [norm_add_sq_real, real_inner_smul_left, hvw, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hv, mul_one, sq_abs] at h1
    exact h1
  have hw_le_one : ‖w‖ ≤ 1 := by
    nlinarith [sq_nonneg α, norm_nonneg w]
  by_cases hw0 : w = 0
  · -- Subcase A: w = 0, so w_star = v and τ = 0 works for every direction.
    have hα1 : α = 1 := by
      rw [hw0, norm_zero, sq] at hpyth
      nlinarith
    have hws_eq : w_star = v := by
      rw [hw_decomp, hα1, hw0, one_smul, add_zero]
    have hpos : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by
      rw [finrank_orthogonal_span_unit hv]; omega
    let u₀ : (ℝ ∙ v)ᗮ := stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ ⟨0, hpos⟩
    refine ⟨⟨u₀, mem_sphere_zero_iff_norm.mpr ((stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).norm_eq_one _)⟩,
      fun x _ ↦ ⟨0, ?_, ?_⟩⟩
    · simp [hv]
    · simp [hv, hws_eq, hε]
  · by_cases hα_pos : 0 < α
    · -- Subcase B: w ≠ 0 and α > 0; take u = ‖w‖⁻¹ • w and τ = ‖w‖ / α.
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u_vec : EuclideanSpace ℝ (Fin d) := (‖w‖)⁻¹ • w
      have hu_orth : u_vec ∈ (ℝ ∙ v)ᗮ := Submodule.smul_mem _ _ hw_orth
      have hu_norm : ‖u_vec‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne']
      let u : sphere (0 : (ℝ ∙ v)ᗮ) 1 := ⟨⟨u_vec, hu_orth⟩, mem_sphere_zero_iff_norm.mpr hu_norm⟩
      have hws_u : w_star = α • v + ‖w‖ • u_vec := by
        rw [hw_decomp,
          show ‖w‖ • u_vec = w by simp [u_vec, smul_smul, mul_inv_cancel₀ hw_pos.ne']]
      refine ⟨u, fun x hx ↦ ⟨‖w‖ / α, ?_, ?_⟩⟩
      · rw [norm_add_smul_sphere_orth hv x (‖w‖ / α)]
        positivity
      · set x_vec : EuclideanSpace ℝ (Fin d) := ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))
        have hx_dist : ‖x_vec - u_vec‖ < ε / 2 := by
          simpa [dist_sphere_orth_eq_norm_sub, u] using hx
        have hsqrt : √(1 + (‖w‖ / α) ^ 2) = α⁻¹ := by
          have hsq : 1 + (‖w‖ / α) ^ 2 = (α⁻¹) ^ 2 := by
            field_simp [hα_pos.ne']
            linarith [hpyth]
          rw [hsq, Real.sqrt_sq (inv_nonneg.mpr hα_pos.le)]
        have hnorm_ray : ‖v + (‖w‖ / α) • x_vec‖ = α⁻¹ := by
          rw [norm_add_smul_sphere_orth hv x (‖w‖ / α), hsqrt]
        have hray_eq : (‖v + (‖w‖ / α) • x_vec‖)⁻¹ • (v + (‖w‖ / α) • x_vec) - w_star =
            ‖w‖ • (x_vec - u_vec) := by
          rw [hnorm_ray, inv_inv, smul_add, smul_smul, mul_div_cancel₀ _ hα_pos.ne', hws_u,
            add_sub_add_left_eq_sub, ← smul_sub]
        rw [hray_eq, norm_smul, Real.norm_eq_abs, abs_norm]
        nlinarith [norm_nonneg (x_vec - u_vec)]
    · -- Subcase C: w ≠ 0 and α = 0 (equator); w_star = w, ‖w‖ = 1, take u = w and τ = 4 / ε.
      have hα0 : α = 0 := le_antisymm (not_lt.mp hα_pos) hα_nonneg
      have hw_norm : ‖w‖ = 1 := by
        rw [hα0] at hpyth
        nlinarith [norm_nonneg w]
      have hws_eq : w_star = w := by
        rw [hw_decomp, hα0, zero_smul, zero_add]
      let u : sphere (0 : (ℝ ∙ v)ᗮ) 1 := ⟨⟨w, hw_orth⟩, mem_sphere_zero_iff_norm.mpr hw_norm⟩
      set τ : ℝ := 4 / ε
      have hτ_pos : 0 < τ := by positivity
      set s : ℝ := √(1 + τ ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : s ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt (by positivity)
      have hτ_lt_s : τ < s := by nlinarith
      have hs_le : s ≤ τ + 1 := by nlinarith
      refine ⟨u, fun x hx ↦ ⟨τ, ?_, ?_⟩⟩
      · rw [norm_add_smul_sphere_orth hv x τ]
        exact hs_pos.ne'
      · set x_vec : EuclideanSpace ℝ (Fin d) := ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))
        have hx_norm : ‖x_vec‖ = 1 := norm_coe_sphere_orth x
        have hx_dist : ‖x_vec - w_star‖ < ε / 2 := by
          simpa [dist_sphere_orth_eq_norm_sub, u, hws_eq] using hx
        have hnorm_ray : ‖v + τ • x_vec‖ = s := norm_add_smul_sphere_orth hv x τ
        have hdiff_eq : s⁻¹ • (v + τ • x_vec) - x_vec = s⁻¹ • v - (1 - s⁻¹ * τ) • x_vec := by
          rw [smul_add, smul_smul, sub_smul, one_smul]
          abel
        have h1_nonneg : 0 ≤ 1 - s⁻¹ * τ := by
          have hle : s⁻¹ * τ ≤ s⁻¹ * s :=
            mul_le_mul_of_nonneg_left hτ_lt_s.le (inv_nonneg.mpr hs_pos.le)
          rw [inv_mul_cancel₀ hs_pos.ne'] at hle
          linarith
        have hstep_lt : ‖s⁻¹ • (v + τ • x_vec) - x_vec‖ < ε / 2 := by
          have hle : ‖s⁻¹ • (v + τ • x_vec) - x_vec‖ ≤ s⁻¹ + (1 - s⁻¹ * τ) := by
            rw [hdiff_eq]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg h1_nonneg, hv, hx_norm,
              mul_one, mul_one]
          have hmul1 : (s⁻¹ + (1 - s⁻¹ * τ)) * s = 1 + s - τ := by
            field_simp [hs_pos.ne']
            ring
          have hmul2 : (ε / 2) * τ = 2 := by
            simp only [τ]
            field_simp [hε.ne']
            ring
          have hmul_lt : (s⁻¹ + (1 - s⁻¹ * τ)) * s < (ε / 2) * s := by
            nlinarith
          exact hle.trans_lt (lt_of_mul_lt_mul_right hmul_lt hs_pos.le)
        rw [hnorm_ray]
        calc ‖s⁻¹ • (v + τ • x_vec) - w_star‖
            = ‖(s⁻¹ • (v + τ • x_vec) - x_vec) + (x_vec - w_star)‖ := by abel_nf
          _ ≤ ‖s⁻¹ • (v + τ • x_vec) - x_vec‖ + ‖x_vec - w_star‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add hstep_lt hx_dist
          _ = ε := add_halves ε

/-- Every pair of unit vectors $v, v^* \in \mathbb{S}^{d-1}$ ($d \ge 2$) admits a unit vector
$u \in \mathbb{S}^{d-1} \cap \{v\}^\perp$ whose open metric ball of radius $\varepsilon / 2$
inside the orthogonal unit sphere is contained in `capDirsSphere ε v v_star`. -/
theorem exists_ball_subset_capDirsSphere (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {v v_star : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hvs : ‖v_star‖ = 1) :
    ∃ u : sphere (0 : (ℝ ∙ v)ᗮ) 1,
      {x : sphere (0 : (ℝ ∙ v)ᗮ) 1 | dist x u < ε / 2} ⊆ capDirsSphere ε v v_star := by
  by_cases h : 0 ≤ ⟪v_star, v⟫_ℝ
  · obtain ⟨u, hu⟩ := exists_ball_ray_lt_of_inner_nonneg hd hε hv hvs h
    refine ⟨u, fun x hx ↦ ?_⟩
    rw [mem_capDirsSphere_iff, mem_orthCapDirs_iff]
    obtain ⟨τ, hne, hlt⟩ := hu x hx
    exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.1.2, τ, hne, Or.inl hlt⟩
  · have hneg_norm : ‖-v_star‖ = 1 := by rw [norm_neg, hvs]
    have hneg_inner : 0 ≤ ⟪-v_star, v⟫_ℝ := by
      rw [inner_neg_left]; linarith
    obtain ⟨u, hu⟩ := exists_ball_ray_lt_of_inner_nonneg hd hε hv hneg_norm hneg_inner
    refine ⟨u, fun x hx ↦ ?_⟩
    rw [mem_capDirsSphere_iff, mem_orthCapDirs_iff]
    obtain ⟨τ, hne, hlt⟩ := hu x hx
    exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.1.2, τ, hne, Or.inr hlt⟩

/-! ### Isometry transport to the model sphere and uniform positive lower bound -/

/-- Canonical north pole $e_0 \in \mathbb{S}^{d-2}$ in the model Euclidean space
$\mathbb{R}^{d-1}$ for $d \ge 2$. -/
noncomputable def modelNorthPole (hd : 2 ≤ d) :
    sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩

/-- Unfolds `modelNorthPole`. -/
theorem modelNorthPole_def (hd : 2 ≤ d) :
    modelNorthPole hd = ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩ := by rfl

/-- Coercion of `modelNorthPole hd` to $\mathbb{R}^{d-1}$. -/
@[simp] theorem coe_modelNorthPole (hd : 2 ≤ d) :
    (modelNorthPole hd : EuclideanSpace ℝ (Fin (d - 1))) =
      EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by rfl

/-- Uniform spherical probability $p_{\varepsilon, d}$ of an open metric cap of radius
$\varepsilon / 2$ around the north pole on the model sphere $\mathbb{S}^{d-2}$. -/
noncomputable def modelCapProb (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))).real
    {z : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 | dist z (modelNorthPole hd) < ε / 2}

/-- Unfolds `modelCapProb hd` as a function of $\varepsilon$. -/
theorem modelCapProb_def (hd : 2 ≤ d) :
    modelCapProb hd = fun ε ↦
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))).real
        {z : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 |
          dist z (modelNorthPole hd) < ε / 2} := by rfl

/-- Evaluates `modelCapProb hd ε`. -/
@[simp] theorem modelCapProb_apply (hd : 2 ≤ d) (ε : ℝ) :
    modelCapProb hd ε =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))).real
        {z : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 |
          dist z (modelNorthPole hd) < ε / 2} := by rfl

/-- Any $(d - 1)$-dimensional real inner product space ($d \ge 2$) and unit vector $u \in H$
admit a linear isometric equivalence onto $\mathbb{R}^{d-1}$ sending $u$ to the first standard
basis vector. -/
theorem exists_linearIsometryEquiv_sphere_northPole {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (hd : 2 ≤ d)
    (hdim : Module.finrank ℝ H = d - 1) (u : sphere (0 : H) 1) :
    ∃ Φ : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)),
      Φ (u : H) = EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  let i₀ : Fin (d - 1) := ⟨0, by omega⟩
  let s : Set (Fin (d - 1)) := {i₀}
  let f : Fin (d - 1) → H := fun _ ↦ (u : H)
  have horth : Orthonormal ℝ (s.domRestrict f) := by
    refine ⟨fun i ↦ mem_sphere_zero_iff_norm.mp u.2, fun {i j} hij ↦ ?_⟩
    exact False.elim (hij (Subtype.ext (i.2.trans j.2.symm)))
  have hcard : Module.finrank ℝ H = Fintype.card (Fin (d - 1)) := by
    simpa using hdim
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbi₀ : b i₀ = (u : H) := hb i₀ (Set.mem_singleton i₀)
  refine ⟨b.repr, ?_⟩
  rw [← hbi₀]
  exact b.repr_self i₀

/-- Under the uniform sphere measure on any $(d - 1)$-dimensional real inner product space $H$
($d \ge 2$), every open metric ball of radius $\varepsilon / 2$ has real measure equal to
`modelCapProb hd ε`. -/
theorem uniformSphereMeasure_ball_eq_modelCapProb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (hd : 2 ≤ d) (hdim : Module.finrank ℝ H = d - 1) (u : sphere (0 : H) 1) (ε : ℝ) :
    (uniformSphereMeasure H).real {x : sphere (0 : H) 1 | dist x u < ε / 2} =
      modelCapProb hd ε := by
  obtain ⟨Φ, hΦu⟩ := exists_linearIsometryEquiv_sphere_northPole hd hdim u
  let g : sphere (0 : H) 1 → sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 :=
    Subtype.map Φ fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := Φ.continuous.measurable.subtype_map _
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :=
    {z | dist z (modelNorthPole hd) < ε / 2}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet
  have hgu : g u = modelNorthPole hd := Subtype.ext hΦu
  have hpre : g ⁻¹' S = {x : sphere (0 : H) 1 | dist x u < ε / 2} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, ← hgu]
    rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.map_coe, Subtype.map_coe, Φ.dist_map]
  have hmap : uniformSphereMeasure H {x : sphere (0 : H) 1 | dist x u < ε / 2} =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) S := by
    rw [← hpre, ← Measure.map_apply hg_meas hS_meas, Φ.map_uniformSphereMeasure]
  rw [modelCapProb_apply, Measure.real_def, Measure.real_def, hmap]

/-- For $d \ge 2$ and $\varepsilon > 0$, the model cap probability `modelCapProb hd ε` is strictly
positive. -/
theorem modelCapProb_pos (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    0 < modelCapProb hd ε := by
  set μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :=
    {z | dist z (modelNorthPole hd) < ε / 2}
  have hS_open : IsOpen S := isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have hmem : modelNorthPole hd ∈ S := by
    simp [S, half_pos hε]
  have hsupp : modelNorthPole hd ∈ μ.support := by
    rw [support_uniformSphereMeasure]
    exact Set.mem_univ _
  have hne_zero : μ S ≠ 0 :=
    ((Measure.mem_support_iff_forall _).mp hsupp S (hS_open.mem_nhds hmem)).ne'
  rw [modelCapProb_apply, Measure.real_def]
  exact ENNReal.toReal_pos hne_zero (measure_ne_top μ S)

/-- For $d \ge 2$, the model cap probability `modelCapProb hd ε` is at most $1$. -/
theorem modelCapProb_le_one (hd : 2 ≤ d) (ε : ℝ) :
    modelCapProb hd ε ≤ 1 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin (d - 1))) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  calc modelCapProb hd ε
      ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))).real Set.univ := by
        rw [modelCapProb_apply]
        exact measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp [Measure.real_def]

/-- For all unit vectors $v, v^* \in \mathbb{S}^{d-1}$ ($d \ge 2$) and $\varepsilon > 0$,
`modelCapProb hd ε` bounds from below the uniform spherical probability of
`capDirsSphere ε v v_star`. -/
theorem modelCapProb_le_capDirsSphere (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {v v_star : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hvs : ‖v_star‖ = 1) :
    modelCapProb hd ε ≤
      (uniformSphereMeasure (ℝ ∙ v)ᗮ).real (capDirsSphere ε v v_star) := by
  obtain ⟨u, hsub⟩ := exists_ball_subset_capDirsSphere hd hε hv hvs
  rw [← uniformSphereMeasure_ball_eq_modelCapProb hd (finrank_orthogonal_span_unit hv) u ε]
  exact measureReal_mono hsub

/-- Extended-nonnegative-real form of the uniform spherical lower bound by `modelCapProb hd ε`. -/
theorem ennreal_modelCapProb_le_capDirsSphere (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {v v_star : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hvs : ‖v_star‖ = 1) :
    ENNReal.ofReal (modelCapProb hd ε) ≤
      uniformSphereMeasure (ℝ ∙ v)ᗮ (capDirsSphere ε v v_star) := by
  have hle := modelCapProb_le_capDirsSphere hd hε hv hvs
  rw [Measure.real_def] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mpr hle |>.trans
    (ENNReal.ofReal_toReal_le)

/-- For every target unit vector $v^* \in \mathbb{S}^{d-1}$ ($d \ge 2$) and $\varepsilon > 0$,
`modelCapProb hd ε` bounds from below the infimum over $v \in \mathbb{S}^{d-1}$ of the uniform
spherical probability of `capDirsSphere ε v v_star`. -/
theorem modelCapProb_le_iInf_capDirsSphere (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {v_star : EuclideanSpace ℝ (Fin d)} (hvs : ‖v_star‖ = 1) :
    modelCapProb hd ε ≤
      ⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
          (capDirsSphere ε (v : EuclideanSpace ℝ (Fin d)) v_star) := by
  have hne : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩⟩
  exact le_ciInf fun v ↦
    modelCapProb_le_capDirsSphere hd hε (mem_sphere_zero_iff_norm.mp v.2) hvs

/-- Uniform positive lower bound on the spherical probability of sampling an orthogonal search
direction whose line-search ray enters $B_\varepsilon(v^*) \cup B_\varepsilon(-v^*)$, uniformly
over all unit vectors $v, v^* \in \mathbb{S}^{d-1}$ ($d \ge 2$). -/
theorem inf_probability_capDirs (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ ∀ v v_star : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → ‖v_star‖ = 1 →
      p ≤ (uniformSphereMeasure (ℝ ∙ v)ᗮ).real (capDirsSphere ε v v_star) :=
  ⟨modelCapProb hd ε, modelCapProb_pos hd hε,
    fun _ _ hv hvs ↦ modelCapProb_le_capDirsSphere hd hε hv hvs⟩

/-- Infimum formulation of the uniform positive lower bound on $\mathcal{U}_v(D_v)$ over
$v \in \mathbb{S}^{d-1}$ ($d \ge 2$). -/
theorem inf_probability_capDirs_iInf (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ ∀ v_star : EuclideanSpace ℝ (Fin d), ‖v_star‖ = 1 →
      p ≤ ⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
          (capDirsSphere ε (v : EuclideanSpace ℝ (Fin d)) v_star) :=
  ⟨modelCapProb hd ε, modelCapProb_pos hd hε,
    fun _ hvs ↦ modelCapProb_le_iInf_capDirsSphere hd hε hvs⟩

/-! ### Polar-angle spherical cap directions and Borel measurability -/

/-- Ambient set $D_v$ of vectors orthogonal to $v$ for which some line-search step along
$v + \tau x$ normalizes into the closed polar-angle spherical cap $B_\theta(\tilde{v})$ or its
antipode $B_\theta(-\tilde{v})$. -/
def polarCapDirs (θ : ℝ) (v v_tilde : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪x, v⟫_ℝ = 0 ∧ ∃ τ : ℝ, ‖v + τ • x‖ ≠ 0 ∧
    (Real.cos θ ≤ ⟪(‖v + τ • x‖)⁻¹ • (v + τ • x), v_tilde⟫_ℝ ∨
      Real.cos θ ≤ ⟪(‖v + τ • x‖)⁻¹ • (v + τ • x), -v_tilde⟫_ℝ)}

/-- Unfolds `polarCapDirs`. -/
theorem polarCapDirs_def (θ : ℝ) (v v_tilde : EuclideanSpace ℝ (Fin d)) :
    polarCapDirs θ v v_tilde = {x | ⟪x, v⟫_ℝ = 0 ∧ ∃ τ : ℝ, ‖v + τ • x‖ ≠ 0 ∧
      (Real.cos θ ≤ ⟪(‖v + τ • x‖)⁻¹ • (v + τ • x), v_tilde⟫_ℝ ∨
        Real.cos θ ≤ ⟪(‖v + τ • x‖)⁻¹ • (v + τ • x), -v_tilde⟫_ℝ)} := by rfl

/-- Membership characterization for `polarCapDirs`. -/
@[simp] theorem mem_polarCapDirs_iff (θ : ℝ) (v v_tilde x : EuclideanSpace ℝ (Fin d)) :
    x ∈ polarCapDirs θ v v_tilde ↔ ⟪x, v⟫_ℝ = 0 ∧ ∃ τ : ℝ, ‖v + τ • x‖ ≠ 0 ∧
      (Real.cos θ ≤ ⟪(‖v + τ • x‖)⁻¹ • (v + τ • x), v_tilde⟫_ℝ ∨
        Real.cos θ ≤ ⟪(‖v + τ • x‖)⁻¹ • (v + τ • x), -v_tilde⟫_ℝ) := by rfl

/-- Characterization of `polarCapDirs` via union of closed spherical caps
`Metric.closedSphericalCap v_tilde (Real.cos θ) ∪ Metric.closedSphericalCap (-v_tilde)
(Real.cos θ)`. -/
theorem mem_polarCapDirs_iff_closedSphericalCap (θ : ℝ)
    (v v_tilde x : EuclideanSpace ℝ (Fin d)) :
    x ∈ polarCapDirs θ v v_tilde ↔
      ⟪x, v⟫_ℝ = 0 ∧ ∃ τ : ℝ, ∃ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖v + τ • x‖ ≠ 0 ∧ (w : EuclideanSpace ℝ (Fin d)) = (‖v + τ • x‖)⁻¹ • (v + τ • x) ∧
          w ∈ Metric.closedSphericalCap v_tilde (Real.cos θ) ∪
            Metric.closedSphericalCap (-v_tilde) (Real.cos θ) := by
  rw [mem_polarCapDirs_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨τ, hne, hor⟩
    have hw_norm : ‖(‖v + τ • x‖)⁻¹ • (v + τ • x)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]
    refine ⟨τ, ⟨_, mem_sphere_zero_iff_norm.mpr hw_norm⟩, hne, rfl, ?_⟩
    simpa [Metric.mem_closedSphericalCap] using hor
  · rintro ⟨τ, w, hne, hw, hmem⟩
    refine ⟨τ, hne, ?_⟩
    simpa [Metric.mem_closedSphericalCap, hw] using hmem

/-- Restriction of `polarCapDirs θ v v_tilde` to the unit sphere inside `(ℝ ∙ v)ᗮ`. -/
def polarCapDirsSphere (θ : ℝ) (v v_tilde : EuclideanSpace ℝ (Fin d)) :
    Set (sphere (0 : (ℝ ∙ v)ᗮ) 1) :=
  {x | ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈ polarCapDirs θ v v_tilde}

/-- Unfolds `polarCapDirsSphere`. -/
theorem polarCapDirsSphere_def (θ : ℝ) (v v_tilde : EuclideanSpace ℝ (Fin d)) :
    polarCapDirsSphere θ v v_tilde = {x : sphere (0 : (ℝ ∙ v)ᗮ) 1 |
      ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈ polarCapDirs θ v v_tilde} := by rfl

/-- Membership characterization for `polarCapDirsSphere`. -/
@[simp] theorem mem_polarCapDirsSphere_iff (θ : ℝ) (v v_tilde : EuclideanSpace ℝ (Fin d))
    (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) :
    x ∈ polarCapDirsSphere θ v v_tilde ↔
      ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)) ∈ polarCapDirs θ v v_tilde := by rfl

private theorem le_abs_iff_le_or_le_neg (a b : ℝ) : a ≤ |b| ↔ a ≤ b ∨ a ≤ -b := by
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    exact ⟨Or.inl, fun h ↦ h.elim id (fun h' ↦ h'.trans (by linarith))⟩
  · rw [abs_of_nonpos hb]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ h'.trans (by linarith)) id⟩

private theorem norm_add_smul_sphere_orth_sq {v : EuclideanSpace ℝ (Fin d)}
    (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) (τ : ℝ) :
    ‖v + τ • ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖v‖ ^ 2 + τ ^ 2 := by
  set x_vec : EuclideanSpace ℝ (Fin d) := ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))
  have hx : ‖x_vec‖ = 1 := norm_coe_sphere_orth x
  have hvx : ⟪v, x_vec⟫_ℝ = 0 := inner_unit_coe_sphere_orth x
  rw [norm_add_sq_real, real_inner_smul_right, hvx, mul_zero, mul_zero, add_zero, norm_smul,
    Real.norm_eq_abs, hx, mul_one, sq_abs]

private theorem polarCapDirsSphere_zero_eq (θ : ℝ) (v_tilde : EuclideanSpace ℝ (Fin d)) :
    polarCapDirsSphere θ 0 v_tilde =
      {x : sphere (0 : (ℝ ∙ (0 : EuclideanSpace ℝ (Fin d)))ᗮ) 1 |
        Real.cos θ ≤ |⟪((x : _) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ|} := by
  ext x
  set x_vec : EuclideanSpace ℝ (Fin d) := ((x : _) : EuclideanSpace ℝ (Fin d))
  have hx_norm : ‖x_vec‖ = 1 := norm_coe_sphere_orth x
  rw [mem_polarCapDirsSphere_iff, mem_polarCapDirs_iff]
  simp only [Set.mem_ofPred_eq, inner_zero_right, zero_add, true_and]
  constructor
  · rintro ⟨τ, hne, hor⟩
    have hτ : τ ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hnorm : ‖τ • x_vec‖ = |τ| := by rw [norm_smul, Real.norm_eq_abs, hx_norm, mul_one]
    have hs : |τ|⁻¹ * |τ| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hτ)
    have hinner :
        ⟪(‖τ • x_vec‖)⁻¹ • (τ • x_vec), v_tilde⟫_ℝ = (|τ|⁻¹ * τ) * ⟪x_vec, v_tilde⟫_ℝ := by
      rw [hnorm, smul_smul, real_inner_smul_left]
    rw [inner_neg_right, hinner, ← le_abs_iff_le_or_le_neg, abs_mul, abs_mul,
      abs_inv, abs_abs, hs, one_mul] at hor
    exact hor
  · intro hle
    have hx1 :
        ‖((x : (ℝ ∙ (0 : EuclideanSpace ℝ (Fin d)))ᗮ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
      hx_norm
    refine ⟨1, by rw [one_smul, hx1]; exact one_ne_zero, ?_⟩
    rw [one_smul, hx1, inv_one, one_smul, inner_neg_right, ← le_abs_iff_le_or_le_neg]
    exact hle

private theorem polarCapDirsSphere_eq_univ_of_cos_nonpos
    {v v_tilde : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) {θ : ℝ} (hθ : Real.cos θ ≤ 0) :
    polarCapDirsSphere θ v v_tilde = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  rw [mem_polarCapDirsSphere_iff, mem_polarCapDirs_iff]
  refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.1.2, 0, ?_, ?_⟩
  · simpa using hv
  · simp only [zero_smul, add_zero, real_inner_smul_left, inner_neg_right]
    rcases le_total 0 ⟪v, v_tilde⟫_ℝ with h | h
    · exact Or.inl (hθ.trans (mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) h))
    · exact Or.inr (hθ.trans (by
        rw [← mul_neg]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) (neg_nonneg.mpr h)))

private theorem mem_polarCapDirsSphere_iff_ray_ineq
    {v v_tilde : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) {θ : ℝ} (hθ : 0 < Real.cos θ)
    (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) :
    x ∈ polarCapDirsSphere θ v v_tilde ↔
      ∃ τ : ℝ, Real.cos θ ^ 2 * (‖v‖ ^ 2 + τ ^ 2) ≤
        (⟪v, v_tilde⟫_ℝ + τ * ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ) ^ 2 := by
  set x_vec : EuclideanSpace ℝ (Fin d) := ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [mem_polarCapDirsSphere_iff, mem_polarCapDirs_iff]
  refine ⟨fun ⟨_, τ, _, hor⟩ ↦ ⟨τ, ?_⟩, fun ⟨τ, hτ⟩ ↦
    ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.1.2, τ, ?_, ?_⟩⟩
  · have hsq := norm_add_smul_sphere_orth_sq x τ
    have hr_pos : 0 < √(‖v‖ ^ 2 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hnorm : ‖v + τ • x_vec‖ = √(‖v‖ ^ 2 + τ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm, inner_neg_right, ← le_abs_iff_le_or_le_neg, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, abs_mul, abs_inv, abs_of_pos hr_pos, inv_mul_eq_div,
      le_div_iff₀ hr_pos] at hor
    have hsq2 := pow_le_pow_left₀ (mul_nonneg hθ.le hr_pos.le) hor 2
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs] at hsq2
    exact hsq2
  · have hsq := norm_add_smul_sphere_orth_sq x τ
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    have : 0 < ‖v‖ ^ 2 + τ ^ 2 := by positivity
    linarith
  · have hsq := norm_add_smul_sphere_orth_sq x τ
    have hr_pos : 0 < √(‖v‖ ^ 2 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hnorm : ‖v + τ • x_vec‖ = √(‖v‖ ^ 2 + τ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm, inner_neg_right, ← le_abs_iff_le_or_le_neg, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, abs_mul, abs_inv, abs_of_pos hr_pos, inv_mul_eq_div,
      le_div_iff₀ hr_pos, ← sq_le_sq₀ (mul_nonneg hθ.le hr_pos.le) (abs_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    exact hτ

private theorem mem_polarCapDirsSphere_iff_of_inner_zero
    {v v_tilde : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (hα : ⟪v, v_tilde⟫_ℝ = 0)
    {θ : ℝ} (hθ : 0 < Real.cos θ) (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) :
    x ∈ polarCapDirsSphere θ v v_tilde ↔
      Real.cos θ < |⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ| := by
  set β : ℝ := ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ
  rw [mem_polarCapDirsSphere_iff_ray_ineq hv hθ x, hα]
  simp only [zero_add, mul_pow]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  constructor
  · rintro ⟨τ, hτ⟩
    have hpos : 0 < Real.cos θ ^ 2 * ‖v‖ ^ 2 := mul_pos (sq_pos_of_pos hθ) (sq_pos_of_pos hv_pos)
    have hlt : τ ^ 2 * Real.cos θ ^ 2 < τ ^ 2 * β ^ 2 := by nlinarith
    have hτ_pos : 0 < τ ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg τ) with h0 | hgt
      · rw [← h0, zero_mul, zero_mul] at hlt; exact absurd hlt (lt_irrefl _)
      · exact hgt
    have hsq_lt : Real.cos θ ^ 2 < β ^ 2 := lt_of_mul_lt_mul_left hlt hτ_pos.le
    rw [← sq_abs β] at hsq_lt
    nlinarith [abs_nonneg β]
  · intro hlt
    have hsq_lt : Real.cos θ ^ 2 < β ^ 2 := by
      rw [← sq_abs β]
      exact pow_lt_pow_left₀ hlt hθ.le two_ne_zero
    have hdiff_pos : 0 < β ^ 2 - Real.cos θ ^ 2 := sub_pos.mpr hsq_lt
    refine ⟨Real.cos θ * ‖v‖ / √(β ^ 2 - Real.cos θ ^ 2), ?_⟩
    have hsqrt_ne : √(β ^ 2 - Real.cos θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdiff_pos).ne'
    have hsq_sqrt : √(β ^ 2 - Real.cos θ ^ 2) ^ 2 = β ^ 2 - Real.cos θ ^ 2 :=
      Real.sq_sqrt hdiff_pos.le
    have heq : Real.cos θ ^ 2 * (‖v‖ ^ 2 + (Real.cos θ * ‖v‖ / √(β ^ 2 - Real.cos θ ^ 2)) ^ 2) =
        (Real.cos θ * ‖v‖ / √(β ^ 2 - Real.cos θ ^ 2)) ^ 2 * β ^ 2 := by
      rw [div_pow, hsq_sqrt]
      field_simp [hdiff_pos.ne']
      ring
    exact heq.le

private theorem mem_polarCapDirsSphere_iff_of_inner_ne_zero
    {v v_tilde : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (hα : ⟪v, v_tilde⟫_ℝ ≠ 0)
    {θ : ℝ} (hθ : 0 < Real.cos θ) (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) :
    x ∈ polarCapDirsSphere θ v v_tilde ↔
      Real.cos θ ^ 2 ≤ (⟪v, v_tilde⟫_ℝ / ‖v‖) ^ 2 +
        ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ ^ 2 := by
  set α : ℝ := ⟪v, v_tilde⟫_ℝ
  set β : ℝ := ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [mem_polarCapDirsSphere_iff_ray_ineq hv hθ x]
  constructor
  · rintro ⟨τ, hτ⟩
    have hcs : (α + τ * β) ^ 2 ≤ (‖v‖ ^ 2 + τ ^ 2) * ((α / ‖v‖) ^ 2 + β ^ 2) := by
      have hid : (‖v‖ ^ 2 + τ ^ 2) * ((α / ‖v‖) ^ 2 + β ^ 2) - (α + τ * β) ^ 2 =
          (τ * (α / ‖v‖) - ‖v‖ * β) ^ 2 := by
        field_simp [hv_pos.ne']
        ring
      nlinarith [sq_nonneg (τ * (α / ‖v‖) - ‖v‖ * β)]
    have hpos : 0 < ‖v‖ ^ 2 + τ ^ 2 := by positivity
    rw [mul_comm] at hτ
    exact le_of_mul_le_mul_left (hτ.trans hcs) hpos
  · intro hle
    refine ⟨‖v‖ ^ 2 * β / α, ?_⟩
    have heq : (α + (‖v‖ ^ 2 * β / α) * β) ^ 2 =
        ((α / ‖v‖) ^ 2 + β ^ 2) * (‖v‖ ^ 2 + (‖v‖ ^ 2 * β / α) ^ 2) := by
      field_simp [hα, hv_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- The spherical polar-angle direction set `polarCapDirsSphere θ v v_tilde` is always Borel
measurable. -/
theorem measurableSet_polarCapDirsSphere (θ : ℝ) (v v_tilde : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (polarCapDirsSphere θ v v_tilde) := by
  by_cases hv : v = 0
  · subst hv
    rw [polarCapDirsSphere_zero_eq]
    exact (isClosed_le continuous_const (by fun_prop)).measurableSet
  · by_cases hcos : Real.cos θ ≤ 0
    · rw [polarCapDirsSphere_eq_univ_of_cos_nonpos hv hcos]
      exact MeasurableSet.univ
    · have hcos_pos : 0 < Real.cos θ := lt_of_not_ge hcos
      by_cases hα : ⟪v, v_tilde⟫_ℝ = 0
      · have heq : polarCapDirsSphere θ v v_tilde =
            {x : sphere (0 : (ℝ ∙ v)ᗮ) 1 |
              Real.cos θ < |⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ|} :=
          Set.ext fun x ↦ mem_polarCapDirsSphere_iff_of_inner_zero hv hα hcos_pos x
        rw [heq]
        exact (isOpen_lt continuous_const (by fun_prop)).measurableSet
      · have heq : polarCapDirsSphere θ v v_tilde =
            {x : sphere (0 : (ℝ ∙ v)ᗮ) 1 |
              Real.cos θ ^ 2 ≤ (⟪v, v_tilde⟫_ℝ / ‖v‖) ^ 2 +
                ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ ^ 2} :=
          Set.ext fun x ↦ mem_polarCapDirsSphere_iff_of_inner_ne_zero hv hα hcos_pos x
        rw [heq]
        exact (isClosed_le continuous_const (by fun_prop)).measurableSet

/-! ### Regularized incomplete Beta lower bound and rotational invariance -/

private theorem regularizedIncompleteBeta_le_polarCapDirsSphere_aux (hd : 2 ≤ d) (θ : ℝ)
    (hθ_cases : 3 ≤ d ∨ Real.cos θ < 1)
    {v v_tilde : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hvt : ‖v_tilde‖ = 1) :
    TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ≤
      (uniformSphereMeasure (ℝ ∙ v)ᗮ).real (polarCapDirsSphere θ v v_tilde) := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hdim : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := finrank_orthogonal_span_unit hv
  have hnt : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
  by_cases hcos_le : Real.cos θ ≤ 0
  · rw [polarCapDirsSphere_eq_univ_of_cos_nonpos hv_ne hcos_le,
      show (uniformSphereMeasure (ℝ ∙ v)ᗮ).real Set.univ = 1 by simp [Measure.real_def]]
    exact TauCeti.regularizedIncompleteBeta_le_one _ _ _
  have hcos_pos : 0 < Real.cos θ := lt_of_not_ge hcos_le
  by_cases hcos_one : Real.cos θ = 1
  · have hd3 : 3 ≤ d := hθ_cases.resolve_right (by linarith)
    have hsin0 : Real.sin θ ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq θ, show Real.cos θ ^ 2 = 1 by rw [hcos_one, one_pow]]
    have ha_ne : (((d : ℝ) - 2) / 2) ≠ 0 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      linarith
    rw [hsin0, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha_ne _ le_rfl]
    exact measureReal_nonneg
  have hcos_lt : Real.cos θ < 1 := by
    rcases hθ_cases with _ | hlt
    · have hle : Real.cos θ ≤ 1 := Real.cos_le_one θ
      exact lt_of_le_of_ne hle hcos_one
    · exact hlt
  set α : ℝ := ⟪v, v_tilde⟫_ℝ
  set p : EuclideanSpace ℝ (Fin d) := orthProjCompl v v_tilde
  have hp_orth : p ∈ (ℝ ∙ v)ᗮ := orthProjCompl_mem_orthogonal hv v_tilde
  have hvp : ⟪v, p⟫_ℝ = 0 := inner_orthProjCompl_left hv v_tilde
  have hp_decomp : v_tilde = α • v + p := by
    simp [p, α, orthProjCompl_apply, real_inner_comm]
  have hpyth : α ^ 2 + ‖p‖ ^ 2 = 1 := by
    have h1 : ‖α • v + p‖ ^ 2 = 1 := by rw [← hp_decomp, hvt, one_pow]
    rw [norm_add_sq_real, real_inner_smul_left, hvp, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hv, mul_one, sq_abs] at h1
    exact h1
  have hinner_x (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) :
      ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ =
        ⟪(x : (ℝ ∙ v)ᗮ), ⟨p, hp_orth⟩⟫_ℝ := by
    have hxv : ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.1.2
    conv_lhs => rw [hp_decomp, inner_add_right, real_inner_smul_right, hxv, mul_zero, zero_add]
    rfl
  by_cases hp0 : p = 0
  · have hα_sq : α ^ 2 = 1 := by
      rw [hp0, norm_zero, zero_pow two_ne_zero, add_zero] at hpyth
      exact hpyth
    have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα_sq
    have huniv : polarCapDirsSphere θ v v_tilde = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      rw [mem_polarCapDirsSphere_iff_of_inner_ne_zero hv_ne hα_ne hcos_pos, hv, div_one, hα_sq]
      nlinarith [Real.cos_le_one θ, sq_nonneg ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)),
        v_tilde⟫_ℝ]
    rw [huniv,
      show (uniformSphereMeasure (ℝ ∙ v)ᗮ).real Set.univ = 1 by simp [Measure.real_def]]
    exact TauCeti.regularizedIncompleteBeta_le_one _ _ _
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | hd3
  · have huniv : polarCapDirsSphere θ v v_tilde = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      let p_orth : (ℝ ∙ v)ᗮ := ⟨p, hp_orth⟩
      have hp_orth_ne : p_orth ≠ 0 := fun h0 ↦ hp0 (congrArg Subtype.val h0)
      have hspan : Submodule.span ℝ ({p_orth} : Set (ℝ ∙ v)ᗮ) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_singleton hp_orth_ne, hdim])
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (hspan.symm ▸ Submodule.mem_top : (x : (ℝ ∙ v)ᗮ) ∈ Submodule.span ℝ {p_orth})
      have hp_orth_norm : ‖p_orth‖ = ‖p‖ := rfl
      have hc_norm : c ^ 2 * ‖p‖ ^ 2 = 1 := by
        have hx1 : ‖(x : (ℝ ∙ v)ᗮ)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
        have h2 := congrArg (fun z : (ℝ ∙ v)ᗮ ↦ ‖z‖ ^ 2) hc
        rw [hx1, one_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp_orth_norm] at h2
        exact h2
      have hsq_inner :
          ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin 2)), v_tilde⟫_ℝ ^ 2 = ‖p‖ ^ 2 := by
        rw [hinner_x, ← hc, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hp_orth_norm, mul_pow]
        calc c ^ 2 * (‖p‖ ^ 2) ^ 2 = (c ^ 2 * ‖p‖ ^ 2) * ‖p‖ ^ 2 := by ring
          _ = 1 * ‖p‖ ^ 2 := by rw [hc_norm]
          _ = ‖p‖ ^ 2 := one_mul _
      by_cases hα0 : α = 0
      · have hp1 : ‖p‖ ^ 2 = 1 := by rw [hα0] at hpyth; nlinarith
        have h1 : |⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin 2)), v_tilde⟫_ℝ| = 1 := by
          rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hsq_inner, hp1, Real.sqrt_one]
        rw [mem_polarCapDirsSphere_iff_of_inner_zero hv_ne hα0 hcos_pos, h1]
        exact hcos_lt
      · rw [mem_polarCapDirsSphere_iff_of_inner_ne_zero hv_ne hα0 hcos_pos, hv, div_one, hsq_inner,
          hpyth]
        nlinarith [Real.cos_le_one θ]
    rw [huniv,
      show (uniformSphereMeasure (ℝ ∙ v)ᗮ).real Set.univ = 1 by simp [Measure.real_def],
      show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num,
      TauCeti.regularizedIncompleteBeta_zero_left (by norm_num) (sq_nonneg _)]
  · have hdim2 : 2 ≤ Module.finrank ℝ (ℝ ∙ v)ᗮ := by rw [hdim]; omega
    let w : (ℝ ∙ v)ᗮ := (‖p‖)⁻¹ • ⟨p, hp_orth⟩
    have hnorm_p : ‖(⟨p, hp_orth⟩ : (ℝ ∙ v)ᗮ)‖ = ‖p‖ := rfl
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, hnorm_p, abs_norm,
        inv_mul_cancel₀ hp_pos.ne']
    have hinner_w (x : sphere (0 : (ℝ ∙ v)ᗮ) 1) :
        ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ ^ 2 =
          (1 - α ^ 2) * ⟪w, (x : (ℝ ∙ v)ᗮ)⟫_ℝ ^ 2 := by
      have hw_comm : ⟪w, (x : (ℝ ∙ v)ᗮ)⟫_ℝ = ⟪(x : (ℝ ∙ v)ᗮ), w⟫_ℝ := real_inner_comm _ _
      rw [hinner_x, hw_comm]
      have heq : ⟪(x : (ℝ ∙ v)ᗮ), ⟨p, hp_orth⟩⟫_ℝ = ‖p‖ * ⟪(x : (ℝ ∙ v)ᗮ), w⟫_ℝ := by
        simp only [w, real_inner_smul_right]
        rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
      rw [heq, mul_pow, show ‖p‖ ^ 2 = 1 - α ^ 2 by linarith [hpyth]]
    let S : Set (sphere (0 : (ℝ ∙ v)ᗮ) 1) := {x | Real.cos θ ^ 2 < ⟪w, (x : (ℝ ∙ v)ᗮ)⟫_ℝ ^ 2}
    have hsub : S ⊆ polarCapDirsSphere θ v v_tilde := by
      intro x hx
      simp only [S, Set.mem_ofPred_eq] at hx
      by_cases hα0 : α = 0
      · rw [mem_polarCapDirsSphere_iff_of_inner_zero hv_ne hα0 hcos_pos]
        have hsq : Real.cos θ ^ 2 <
            ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ ^ 2 := by
          rw [hinner_w, hα0]; simpa using hx
        rw [← sq_abs ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ] at hsq
        nlinarith [abs_nonneg ⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ]
      · rw [mem_polarCapDirsSphere_iff_of_inner_ne_zero hv_ne hα0 hcos_pos, hv, div_one, hinner_w]
        have h1mp : 0 ≤ 1 - α ^ 2 := by linarith [hpyth, sq_nonneg ‖p‖]
        have h1mc : 0 ≤ 1 - Real.cos θ ^ 2 := by
          nlinarith [Real.cos_le_one θ, hcos_pos]
        nlinarith [sq_nonneg α]
    have hS_eq :
        (uniformSphereMeasure (ℝ ∙ v)ᗮ).real S =
          TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) := by
      let f : sphere (0 : (ℝ ∙ v)ᗮ) 1 → ℝ := fun u ↦ ⟪w, (u : (ℝ ∙ v)ᗮ)⟫_ℝ ^ 2
      have hf_meas : Measurable f := by fun_prop
      have hS_pre : S = f ⁻¹' Set.Ioi (Real.cos θ ^ 2) := rfl
      have hdim_sub : (((Module.finrank ℝ (ℝ ∙ v)ᗮ : ℝ) - 1) / 2) = ((d : ℝ) - 2) / 2 := by
        rw [hdim, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        ring
      have hmap :
          (uniformSphereMeasure (ℝ ∙ v)ᗮ).map f =
            ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 2) / 2) := by
        rw [map_sq_inner_uniformSphereMeasure hdim2 w, hw_norm, one_pow, hdim_sub]
        simp only [one_mul, Measure.map_id']
      have ha_pos : 0 < ((d : ℝ) - 2) / 2 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      rw [hS_pre, Measure.real_def, ← Measure.map_apply hf_meas measurableSet_Ioi, hmap,
        ← Measure.real_def, measureReal_Ioi_betaMeasure (by norm_num) ha_pos,
        show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        ← TauCeti.regularizedIncompleteBeta_symm ha_pos (by norm_num)]
    exact hS_eq ▸ measureReal_mono hsub

/-- For any dimension $d \ge 2$, any polar angle $\theta$ with $\cos\theta < 1$, and any unit
vectors $v, \tilde{v} \in \mathbb{S}^{d-1}$, the regularized incomplete Beta function
$I_{\sin^2\theta}((d-2)/2, 1/2)$ bounds `(uniformSphereMeasure (ℝ ∙ v)ᗮ).real
(polarCapDirsSphere θ v v_tilde)` from below. -/
theorem regularizedIncompleteBeta_le_polarCapDirsSphere (hd : 2 ≤ d) {θ : ℝ}
    (hθ_cos : Real.cos θ < 1) {v v_tilde : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hvt : ‖v_tilde‖ = 1) :
    TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ≤
      (uniformSphereMeasure (ℝ ∙ v)ᗮ).real (polarCapDirsSphere θ v v_tilde) :=
  regularizedIncompleteBeta_le_polarCapDirsSphere_aux hd θ (Or.inr hθ_cos) hv hvt

/-- Unconditional angle variant of `regularizedIncompleteBeta_le_polarCapDirsSphere` for $d \ge 3$
(since $I_0((d-2)/2, 1/2) = 0$ when $\cos\theta = 1$). -/
theorem regularizedIncompleteBeta_le_polarCapDirsSphere_of_three_le (hd : 3 ≤ d) (θ : ℝ)
    {v v_tilde : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hvt : ‖v_tilde‖ = 1) :
    TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ≤
      (uniformSphereMeasure (ℝ ∙ v)ᗮ).real (polarCapDirsSphere θ v v_tilde) :=
  regularizedIncompleteBeta_le_polarCapDirsSphere_aux (by omega) θ (Or.inl hd) hv hvt

private theorem cos_lt_one_of_pos_of_lt_two_pi {θ : ℝ} (hθ : 0 < θ) (hθ_lt : θ < 2 * Real.pi) :
    Real.cos θ < 1 := by
  rcases le_or_gt θ Real.pi with hle | hgt
  · have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.le, hle⟩ hθ
    simpa using this
  · have hmem : 2 * Real.pi - θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
    have h0 : 0 < 2 * Real.pi - θ := by linarith
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hmem h0
    rwa [Real.cos_two_pi_sub, Real.cos_zero] at this

/-- Polar-angle variant of `regularizedIncompleteBeta_le_polarCapDirsSphere` for
$\theta \in (0, 2\pi)$. -/
theorem regularizedIncompleteBeta_le_polarCapDirsSphere_of_lt_two_pi (hd : 2 ≤ d) {θ : ℝ}
    (hθ : 0 < θ) (hθ_lt : θ < 2 * Real.pi) {v v_tilde : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (hvt : ‖v_tilde‖ = 1) :
    TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ≤
      (uniformSphereMeasure (ℝ ∙ v)ᗮ).real (polarCapDirsSphere θ v v_tilde) :=
  regularizedIncompleteBeta_le_polarCapDirsSphere hd
    (cos_lt_one_of_pos_of_lt_two_pi hθ hθ_lt) hv hvt

private theorem exists_linearIsometryEquiv_map_unit {v₁ v₂ : EuclideanSpace ℝ (Fin d)}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ∃ Φ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), Φ v₁ = v₂ := by
  have hd_ne : d ≠ 0 := by
    rintro rfl
    have hv0 : v₁ = 0 := Subsingleton.elim v₁ 0
    simp [hv0] at hv₁
  have hd1 : 2 ≤ d + 1 := by omega
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d + 1 - 1 := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨Φ₁, hΦ₁⟩ := exists_linearIsometryEquiv_sphere_northPole hd1 hdim
    ⟨v₁, mem_sphere_zero_iff_norm.mpr hv₁⟩
  obtain ⟨Φ₂, hΦ₂⟩ := exists_linearIsometryEquiv_sphere_northPole hd1 hdim
    ⟨v₂, mem_sphere_zero_iff_norm.mpr hv₂⟩
  refine ⟨Φ₁.trans Φ₂.symm, ?_⟩
  change Φ₂.symm (Φ₁ v₁) = v₂
  rw [hΦ₁, ← hΦ₂, Φ₂.symm_apply_apply]

private theorem measureReal_polarCapDirsSphere_map_isometry
    (Φ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (v_tilde : EuclideanSpace ℝ (Fin d)) :
    (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
        (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v_tilde) =
      (uniformSphereMeasure (ℝ ∙ Φ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
        (polarCapDirsSphere θ (Φ (v : EuclideanSpace ℝ (Fin d))) (Φ v_tilde)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let v' : E := Φ (v : E)
  have hx_orth (x : (ℝ ∙ (v : E))ᗮ) : Φ (x : E) ∈ (ℝ ∙ v')ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, Φ.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2
  have hy_orth (y : (ℝ ∙ v')ᗮ) : Φ.symm (y : E) ∈ (ℝ ∙ (v : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have h1 : ⟪Φ.symm (y : E), (v : E)⟫_ℝ = ⟪(y : E), v'⟫_ℝ := by
      have hsym : ⟪Φ.symm (y : E), (v : E)⟫_ℝ = ⟪Φ (Φ.symm (y : E)), Φ (v : E)⟫_ℝ :=
        (Φ.inner_map_map _ _).symm
      simpa [v'] using hsym
    rw [h1]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
  let Ψ : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ v')ᗮ :=
    { toFun := fun x ↦ ⟨Φ (x : E), hx_orth x⟩
      invFun := fun y ↦ ⟨Φ.symm (y : E), hy_orth y⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply (x : E))
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply (y : E))
      map_add' := fun x y ↦ Subtype.ext (Φ.map_add (x : E) (y : E))
      map_smul' := fun c x ↦ Subtype.ext (Φ.map_smul c (x : E))
      norm_map' := fun x ↦ Φ.norm_map (x : E) }
  let g : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1 → sphere (0 : (ℝ ∙ v')ᗮ) 1 :=
    Subtype.map Ψ fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := Ψ.continuous.measurable.subtype_map _
  have hpre :
      g ⁻¹' polarCapDirsSphere θ v' (Φ v_tilde) = polarCapDirsSphere θ (v : E) v_tilde := by
    ext x
    rw [Set.mem_preimage, mem_polarCapDirsSphere_iff, mem_polarCapDirs_iff,
      mem_polarCapDirsSphere_iff, mem_polarCapDirs_iff]
    have hcoe : ((g x : (ℝ ∙ v')ᗮ) : E) = Φ ((x : (ℝ ∙ (v : E))ᗮ) : E) := rfl
    rw [hcoe]
    refine and_congr ?_ (exists_congr fun τ ↦ ?_)
    · dsimp only [v']
      rw [Φ.inner_map_map]
    · have hadd : v' + τ • Φ ((x : (ℝ ∙ (v : E))ᗮ) : E) =
          Φ ((v : E) + τ • ((x : (ℝ ∙ (v : E))ᗮ) : E)) := by
        simp [v', map_add, map_smul]
      rw [hadd, Φ.norm_map, ← Φ.map_smul, ← map_neg Φ v_tilde, Φ.inner_map_map,
        Φ.inner_map_map]
  have hmap := Ψ.map_uniformSphereMeasure
  rw [Measure.real_def, Measure.real_def, ← hpre,
    ← Measure.map_apply hg_meas (measurableSet_polarCapDirsSphere θ v' (Φ v_tilde)), hmap]

private theorem iInf_polarCapDirsSphere_eq (hd : 2 ≤ d) (θ : ℝ)
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    (⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
        (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v₁)) =
      ⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
          (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v₂) := by
  have hne : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩⟩
  let f₁ (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
    (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
      (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v₁)
  let f₂ (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
    (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
      (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v₂)
  have hbdd1 : BddBelow (Set.range f₁) := ⟨0, by rintro _ ⟨v, rfl⟩; exact measureReal_nonneg⟩
  have hbdd2 : BddBelow (Set.range f₂) := ⟨0, by rintro _ ⟨v, rfl⟩; exact measureReal_nonneg⟩
  obtain ⟨Φ, hΦ⟩ := exists_linearIsometryEquiv_map_unit hv₁ hv₂
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun v ↦ ?_
    let u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨Φ.symm (v : EuclideanSpace ℝ (Fin d)), by simp⟩
    have heq := measureReal_polarCapDirsSphere_map_isometry Φ θ u v₁
    have hu : Φ (u : EuclideanSpace ℝ (Fin d)) = (v : EuclideanSpace ℝ (Fin d)) :=
      Φ.apply_symm_apply _
    rw [hu, hΦ] at heq
    have heq' : f₁ u = f₂ v := heq
    exact (ciInf_le hbdd1 u).trans_eq heq'
  · refine le_ciInf fun v ↦ ?_
    let u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨Φ (v : EuclideanSpace ℝ (Fin d)), by simp⟩
    have heq := measureReal_polarCapDirsSphere_map_isometry Φ θ v v₁
    rw [hΦ] at heq
    have heq' : f₂ u = f₁ v := heq.symm
    exact (ciInf_le hbdd2 u).trans_eq heq'

/-- Updated v3 Lemma `lem:inf_probability`: for $d \ge 2$ and $\cos\theta < 1$, the infimum
$\inf_{v \in \mathbb{S}^{d-1}} \mathcal{U}_v(D_v)$ equals a strictly positive constant
$p_{\theta, d} > 0$ independent of $v$ and $\tilde{v}$, bounded below by
$I_{\sin^2\theta}((d - 2)/2, 1/2)$. -/
theorem inf_polarCapDirsSphere_eq_const (hd : 2 ≤ d) {θ : ℝ} (hθ_cos : Real.cos θ < 1) :
    ∃ p : ℝ, 0 < p ∧
      (∀ v_tilde : EuclideanSpace ℝ (Fin d), ‖v_tilde‖ = 1 →
        (⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
            (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v_tilde)) = p) ∧
      TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ≤ p := by
  let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  let p : ℝ :=
    ⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
        (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v₀)
  have hne : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := ⟨⟨v₀, by simpa using hv₀⟩⟩
  have hbeta_le :
      TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ≤ p :=
    le_ciInf fun v ↦ regularizedIncompleteBeta_le_polarCapDirsSphere hd hθ_cos
      (mem_sphere_zero_iff_norm.mp v.2) hv₀
  have hp_pos : 0 < p := by
    by_cases hcos_le : Real.cos θ ≤ 0
    · have hp1 : p = 1 := by
        refine le_antisymm ?_ (le_ciInf fun v ↦ ?_)
        · have hv0_s : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨v₀, by simpa using hv₀⟩
          have hbdd : BddBelow (Set.range fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
                (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v₀)) :=
            ⟨0, by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg⟩
          calc p ≤ (uniformSphereMeasure (ℝ ∙ v₀)ᗮ).real (polarCapDirsSphere θ v₀ v₀) :=
                ciInf_le hbdd ⟨v₀, by simpa using hv₀⟩
            _ ≤ (uniformSphereMeasure (ℝ ∙ v₀)ᗮ).real Set.univ :=
                measureReal_mono (Set.subset_univ _)
            _ ≤ 1 := by
                have hdim : Module.finrank ℝ (ℝ ∙ v₀)ᗮ = d - 1 :=
                  finrank_orthogonal_span_unit hv₀
                have : Nontrivial (ℝ ∙ v₀)ᗮ :=
                  Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
                simp [Measure.real_def]
        · have hv_norm : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 :=
            mem_sphere_zero_iff_norm.mp v.2
          have hv_ne : (v : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
          have hdim : Module.finrank ℝ (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ = d - 1 :=
            finrank_orthogonal_span_unit hv_norm
          have : Nontrivial (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ :=
            Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
          rw [polarCapDirsSphere_eq_univ_of_cos_nonpos hv_ne hcos_le]
          simp [Measure.real_def]
      linarith
    · have hcos_pos : 0 < Real.cos θ := lt_of_not_ge hcos_le
      rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | hd3
      · have h1 :
            TauCeti.regularizedIncompleteBeta (((2 : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) = 1 :=
          by
            rw [show (((2 : ℝ) - 2) / 2) = 0 by norm_num,
              TauCeti.regularizedIncompleteBeta_zero_left (by norm_num) (sq_nonneg _)]
        linarith
      · have ha_pos : 0 < ((d : ℝ) - 2) / 2 := by
          have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
          linarith
        have hsin_pos : 0 < Real.sin θ ^ 2 := by
          have hcos_sq_lt : Real.cos θ ^ 2 < 1 := by nlinarith
          linarith [Real.sin_sq_add_cos_sq θ]
        have hbeta_pos : 0 <
            TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) :=
          (TauCeti.regularizedIncompleteBeta_pos_iff ha_pos (by norm_num)).mpr hsin_pos
        exact hbeta_pos.trans_le hbeta_le
  exact ⟨p, hp_pos, fun v_tilde hvt ↦ iInf_polarCapDirsSphere_eq hd θ hvt hv₀, hbeta_le⟩

/-- Polar-angle variant of `inf_polarCapDirsSphere_eq_const` for $\theta \in (0, 2\pi)$. -/
theorem inf_polarCapDirsSphere_eq_const_of_lt_two_pi (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ_lt : θ < 2 * Real.pi) :
    ∃ p : ℝ, 0 < p ∧
      (∀ v_tilde : EuclideanSpace ℝ (Fin d), ‖v_tilde‖ = 1 →
        (⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
            (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v_tilde)) = p) ∧
      TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ≤ p :=
  inf_polarCapDirsSphere_eq_const hd (cos_lt_one_of_pos_of_lt_two_pi hθ hθ_lt)

/-- Polar-angle variant of `inf_polarCapDirsSphere_eq_const` for $\theta \in (0, \pi]$. -/
theorem inf_polarCapDirsSphere_eq_const_of_le_pi (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ_le : θ ≤ Real.pi) :
    ∃ p : ℝ, 0 < p ∧
      (∀ v_tilde : EuclideanSpace ℝ (Fin d), ‖v_tilde‖ = 1 →
        (⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
            (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v_tilde)) = p) ∧
      TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ≤ p :=
  inf_polarCapDirsSphere_eq_const_of_lt_two_pi hd hθ (hθ_le.trans_lt (by linarith [Real.pi_pos]))

/-- Counterexample showing why `Real.cos θ < 1` is required: when $\theta = 2\pi$ and
$v \perp \tilde{v}$, `polarCapDirsSphere (2 * Real.pi) v v_tilde` is empty. -/
theorem polarCapDirsSphere_two_pi_eq_empty_of_inner_zero
    {v v_tilde : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hvt : ‖v_tilde‖ = 1)
    (hinner : ⟪v, v_tilde⟫_ℝ = 0) :
    polarCapDirsSphere (2 * Real.pi) v v_tilde = ∅ := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hcos_pos : 0 < Real.cos (2 * Real.pi) := by rw [Real.cos_two_pi]; exact zero_lt_one
  rw [mem_polarCapDirsSphere_iff_of_inner_zero hv_ne hinner hcos_pos, Real.cos_two_pi] at hx
  have hcs : |⟪((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)), v_tilde⟫_ℝ| ≤ 1 := by
    simpa [norm_coe_sphere_orth x, hvt] using
      abs_real_inner_le_norm ((x : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin d)) v_tilde
  linarith

/-- Disproof of the literal `θ > 0` positivity claim in Lemma `lem:inf_probability` at
$\theta = 2\pi$: for every $d \ge 2$, the infimum over $v \in \mathbb{S}^{d-1}$ vanishes. -/
theorem not_inf_polarCapDirsSphere_eq_const_at_two_pi (hd : 2 ≤ d) :
    ¬ ∃ p : ℝ, 0 < p ∧
      ∀ v_tilde : EuclideanSpace ℝ (Fin d), ‖v_tilde‖ = 1 →
        (⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
            (polarCapDirsSphere (2 * Real.pi) (v : EuclideanSpace ℝ (Fin d)) v_tilde)) = p := by
  rintro ⟨p, hp_pos, hp_eq⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let v₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ (1 : ℝ)
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hv₁ : ‖v₁‖ = 1 := by simp [v₁]
  have hinner : ⟪v₀, v₁⟫_ℝ = 0 := by
    simp [v₀, v₁, EuclideanSpace.inner_single_right, hi.symm]
  have hempty : polarCapDirsSphere (2 * Real.pi) v₀ v₁ = ∅ :=
    polarCapDirsSphere_two_pi_eq_empty_of_inner_zero hv₀ hv₁ hinner
  have hbdd : BddBelow (Set.range fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
        (polarCapDirsSphere (2 * Real.pi) (v : EuclideanSpace ℝ (Fin d)) v₁)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg⟩
  have hle :
      (⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
          (polarCapDirsSphere (2 * Real.pi) (v : EuclideanSpace ℝ (Fin d)) v₁)) ≤ 0 := by
    calc _ ≤ (uniformSphereMeasure (ℝ ∙ v₀)ᗮ).real (polarCapDirsSphere (2 * Real.pi) v₀ v₁) :=
          ciInf_le hbdd ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩
      _ = 0 := by rw [hempty, measureReal_empty]
  linarith [hp_eq v₁ hv₁]

/-- Disproof in dimension $d = 2$ at $\theta = 2\pi$ of the unguarded inequality
$I_{\sin^2\theta}((d-2)/2, 1/2) \le \mathcal{U}_v(D_v)$. -/
theorem not_regularizedIncompleteBeta_le_polarCapDirsSphere_at_two_pi :
    ∃ v v_tilde : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧ ‖v_tilde‖ = 1 ∧
      (uniformSphereMeasure (ℝ ∙ v)ᗮ).real (polarCapDirsSphere (2 * Real.pi) v v_tilde) <
        TauCeti.regularizedIncompleteBeta (((2 : ℝ) - 2) / 2) (1 / 2)
          (Real.sin (2 * Real.pi) ^ 2) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hv₁ : ‖v₁‖ = 1 := by simp [v₁]
  have hinner : ⟪v₀, v₁⟫_ℝ = 0 := by
    simp [v₀, v₁, EuclideanSpace.inner_single_right]
  refine ⟨v₀, v₁, hv₀, hv₁, ?_⟩
  rw [polarCapDirsSphere_two_pi_eq_empty_of_inner_zero hv₀ hv₁ hinner, measureReal_empty,
    show (((2 : ℝ) - 2) / 2) = 0 by norm_num,
    TauCeti.regularizedIncompleteBeta_zero_left (by norm_num) (sq_nonneg _)]
  exact zero_lt_one

/-! ### Regularized incomplete Beta lower bound and sine-power estimate -/

private theorem beta_one_half_one_half_eq_pi :
    ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
  rw [ProbabilityTheory.beta, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]

/-- Regularized incomplete Beta lower bound: for $d \ge 3$ and $x \in [0, 1]$,
$\mathrm{I}_x(\frac{d-2}{2}, \frac{1}{2}) \ge \frac{1}{2\sqrt{\pi d}} (\sqrt{x})^{d-2}$. -/
theorem lower_bound_reg_inc_Beta (hd : 3 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / (2 * √(Real.pi * d)) * (√x) ^ (d - 2) ≤
      TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) x := by
  set a : ℝ := ((d : ℝ) - 2) / 2
  have ha_pos : 0 < a := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]; linarith
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have hd2_ne : d - 2 ≠ 0 := by omega
    rw [Real.sqrt_zero, zero_pow hd2_ne, mul_zero,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha_pos.ne' _ le_rfl]
  have hrpow_eq : (√x) ^ (d - 2) = x ^ a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0,
      Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]
    congr 1
    dsimp [a]
    ring
  have hint_mono :
      x ^ a / a ≤ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) := by
    have hI_one :
        ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ ((1 : ℝ) - 1) = x ^ a / a := by
      have h1 := TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha_pos one_pos ⟨hx0, hx1⟩
      rw [TauCeti.regularizedIncompleteBeta_one_right ha_pos hx0 hx1,
        ProbabilityTheory.beta_one_right ha_pos] at h1
      have hne : (1 / a) ≠ 0 := one_div_ne_zero ha_pos.ne'
      have hmul := congrArg (· * (1 / a)) h1
      rw [div_mul_cancel₀ _ hne] at hmul
      rw [← hmul]
      ring
    have hii1 : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ ((1 : ℝ) - 1)) volume 0 x :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha_pos one_pos ⟨le_rfl, zero_le_one⟩
        ⟨hx0, hx1⟩
    have hii2 : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) volume 0 x :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha_pos (by norm_num) ⟨le_rfl, zero_le_one⟩
        ⟨hx0, hx1⟩
    rw [← hI_one]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hx0 hii1 hii2 fun t ht ↦ ?_
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
    have h1mt_le : 1 - t ≤ 1 := by linarith [ht.1]
    have hrpow_ge : 1 ≤ (1 - t) ^ ((1 / 2 : ℝ) - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1mt_pos h1mt_le (by norm_num)
    have hta_nn : 0 ≤ t ^ (a - 1) := Real.rpow_nonneg ht.1.le _
    simpa [sub_self, Real.rpow_zero, mul_one] using mul_le_mul_of_nonneg_left hrpow_ge hta_nn
  have hbeta_pos : 0 < ProbabilityTheory.beta a (1 / 2) :=
    ProbabilityTheory.beta_pos ha_pos (by norm_num)
  have hbeta_le : a * ProbabilityTheory.beta a (1 / 2) ≤ 2 * √(Real.pi * d) := by
    have hd_pos : (0 : ℝ) < d := by positivity
    rcases (by omega : d = 3 ∨ 4 ≤ d) with rfl | hd4
    · have ha_half : a = 1 / 2 := by dsimp [a]; norm_num
      rw [ha_half, beta_one_half_one_half_eq_pi]
      have hsq : (Real.pi / 2) ^ 2 ≤ (2 * √(Real.pi * (3 : ℕ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_ofNat]
        nlinarith [Real.pi_pos, Real.pi_lt_four]
      have hle_abs := Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_sq (by positivity)] at hle_abs
      linarith
    · have ha_gt : 1 / 2 < a := by
        have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
        dsimp [a]; linarith
      have hgaut := Metric.sqrt_sub_half_le_Gamma_add_half_div_Gamma ha_gt
      have hsub_ge : (d : ℝ) / 16 ≤ a - 1 / 2 := by
        have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
        dsimp [a]; linarith
      have hsqrt_le : √(d : ℝ) / 4 ≤ Real.Gamma (a + 1 / 2) / Real.Gamma a := by
        have h4 : √((d : ℝ) / 16) = √(d : ℝ) / 4 := by
          rw [Real.sqrt_div hd_pos.le, show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        exact (h4 ▸ Real.sqrt_le_sqrt hsub_ge).trans hgaut
      have hga_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
      have hgap_pos : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hgr_pos : 0 < Real.Gamma (a + 1 / 2) / Real.Gamma a := div_pos hgap_pos hga_pos
      have hsd_pos : 0 < √(d : ℝ) / 4 := by positivity
      have hbeta_eq :
          a * ProbabilityTheory.beta a (1 / 2) =
            a * √Real.pi / (Real.Gamma (a + 1 / 2) / Real.Gamma a) := by
        rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
        field_simp [hga_pos.ne', hgap_pos.ne']
      have hstep1 :
          a * √Real.pi / (Real.Gamma (a + 1 / 2) / Real.Gamma a) ≤
            a * √Real.pi / (√(d : ℝ) / 4) :=
        div_le_div_of_nonneg_left (mul_nonneg ha_pos.le (Real.sqrt_nonneg _)) hsd_pos hsqrt_le
      have hstep2 : a * √Real.pi / (√(d : ℝ) / 4) = 2 * ((d : ℝ) - 2) * √Real.pi / √(d : ℝ) := by
        dsimp [a]; ring
      have hstep3 :
          2 * ((d : ℝ) - 2) * √Real.pi / √(d : ℝ) ≤ 2 * (d : ℝ) * √Real.pi / √(d : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        nlinarith [Real.sqrt_nonneg Real.pi]
      have hstep4 : 2 * (d : ℝ) * √Real.pi / √(d : ℝ) = 2 * √(Real.pi * d) := by
        have hsd_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
        rw [Real.sqrt_mul Real.pi_pos.le]
        calc 2 * (d : ℝ) * √Real.pi / √(d : ℝ)
            = 2 * (√(d : ℝ) * √(d : ℝ)) * √Real.pi / √(d : ℝ) := by
              rw [Real.mul_self_sqrt hd_pos.le]
          _ = 2 * (√Real.pi * √(d : ℝ)) := by
              field_simp [hsd_ne]
      exact hbeta_eq.trans_le (hstep1.trans (hstep2.symm ▸ (hstep3.trans_eq hstep4)))
  have hden1_pos : 0 < 2 * √(Real.pi * d) := by positivity
  have hden2_pos : 0 < a * ProbabilityTheory.beta a (1 / 2) := mul_pos ha_pos hbeta_pos
  have hinv_le : 1 / (2 * √(Real.pi * d)) ≤ 1 / (a * ProbabilityTheory.beta a (1 / 2)) :=
    one_div_le_one_div_of_le hden2_pos hbeta_le
  have hIB_eq :
      TauCeti.regularizedIncompleteBeta a (1 / 2) x =
        (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) /
          ProbabilityTheory.beta a (1 / 2) :=
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha_pos (by norm_num) ⟨hx0, hx1⟩
  rw [hrpow_eq, hIB_eq]
  calc 1 / (2 * √(Real.pi * d)) * x ^ a
      ≤ (1 / (a * ProbabilityTheory.beta a (1 / 2))) * x ^ a :=
        mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hx0 _)
    _ = (x ^ a / a) / ProbabilityTheory.beta a (1 / 2) := by ring_nf
    _ ≤ (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) /
          ProbabilityTheory.beta a (1 / 2) :=
        div_le_div_of_nonneg_right hint_mono hbeta_pos.le

/-- Explicit sine-power lower bound: for $d \ge 3$, $\theta \in \mathbb{R}$, and any unit vector
$\tilde{v} \in \mathbb{S}^{d-1}$,
$\frac{1}{2\sqrt{\pi d}} \sin(\theta)^{d-2} \le \mathrm{I}_{\sin(\theta)^2}(\frac{d-2}{2},
\frac{1}{2}) \le \inf_{v \in \mathbb{S}^{d-1}} \mathcal{U}_v(D_v)$. -/
theorem sin_rpow_le_reg_inc_Beta_le_inf_polarCapDirs (hd : 3 ≤ d) (θ : ℝ)
    {v_tilde : EuclideanSpace ℝ (Fin d)} (hvt : ‖v_tilde‖ = 1) :
    1 / (2 * √(Real.pi * d)) * Real.sin θ ^ (d - 2) ≤
      TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ∧
    TauCeti.regularizedIncompleteBeta (((d : ℝ) - 2) / 2) (1 / 2) (Real.sin θ ^ 2) ≤
      ⨅ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (uniformSphereMeasure (ℝ ∙ (v : EuclideanSpace ℝ (Fin d)))ᗮ).real
          (polarCapDirsSphere θ (v : EuclideanSpace ℝ (Fin d)) v_tilde) := by
  have hne : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩⟩
  refine ⟨?_, ?_⟩
  · have hsin_le : Real.sin θ ^ (d - 2) ≤ (√(Real.sin θ ^ 2)) ^ (d - 2) := by
      calc Real.sin θ ^ (d - 2) ≤ |Real.sin θ ^ (d - 2)| := le_abs_self _
        _ = |Real.sin θ| ^ (d - 2) := abs_pow _ _
        _ = (√(Real.sin θ ^ 2)) ^ (d - 2) := by rw [Real.sqrt_sq_eq_abs]
    have hcoeff_nn : 0 ≤ 1 / (2 * √(Real.pi * d)) := by positivity
    exact (mul_le_mul_of_nonneg_left hsin_le hcoeff_nn).trans
      (lower_bound_reg_inc_Beta hd (sq_nonneg _) (Real.sin_sq_le_one θ))
  · exact le_ciInf fun v ↦
      regularizedIncompleteBeta_le_polarCapDirsSphere_of_three_le hd θ
        (mem_sphere_zero_iff_norm.mp v.2) hvt

end Papers.arxiv_2410_08297
end

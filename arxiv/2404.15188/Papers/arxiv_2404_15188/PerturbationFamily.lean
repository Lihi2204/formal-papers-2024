module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15188.CentroidDefs
public import Papers.arxiv_2404_15188.IntersectionBodyFourier
public import Papers.arxiv_2404_15188.PerturbedGauge

import PaperLib.Geometry.Convex.Tomography.SphericalAverage

/-!
# Axial Perturbation Family $g_\lambda$, Hadamard Division $\phi_\lambda$, and Perturbed Bodies

Formalizes the two-parameter smooth axial perturbation family for Section 4 of
`arXiv:2404.15188` under standard Lean axioms:

1. **Convex-combination perturbation `gLam`**: `gLam e cG lam = (1 - lam) * bumpG e cG +
   lam * funcH e`, smoothness, rotational invariance, positivity away from `±e`, and Fourier
   linearity.
2. **Equatorial vanishing theorem**: `homogFourier_eq_zero_of_inner_eq_zero` proves via Funk
   transform symmetry and transitive orthogonal rotations fixing `e` that any smooth even
   `(-1)`-homogeneous rotationally invariant function vanishing at `e` has Fourier transform
   vanishing on `e⊥ \ {0}`.
3. **Smooth odd Hadamard-divided perturbations**: `phiZero`, `phiOne`, `phiLam`, establishing
   linearity in `λ`, `C^∞` smoothness on `ℝⁿ \ {0}`, oddness, `(-n)`-homogeneity, rotational
   invariance, and `⟪x, e⟫_ℝ * phiLam e cG lam x = homogFourier (gLam e cG lam) x`.
4. **Uniform perturbation setup and convex bodies**: `PerturbSetup`, `exists_perturbSetup`,
   `perturbedConvexBody`, strictly positive curvature, radial formulas, rotational invariance, and
   axial alignment of the barycenter.

## Main declarations

- `Papers.arxiv_2404_15188.gLam`, `Papers.arxiv_2404_15188.gLam_pos_of_mem_sphere`,
  `Papers.arxiv_2404_15188.homogFourier_gLam`
- `Papers.arxiv_2404_15188.homogFourier_eq_zero_of_inner_eq_zero`
- `Papers.arxiv_2404_15188.phiZero`, `Papers.arxiv_2404_15188.phiOne`,
  `Papers.arxiv_2404_15188.phiLam`, `Papers.arxiv_2404_15188.phiLam_eq_linear_comb`,
  `Papers.arxiv_2404_15188.contDiffOn_phiLam`, `Papers.arxiv_2404_15188.inner_mul_phiLam`
- `Papers.arxiv_2404_15188.PerturbSetup`, `Papers.arxiv_2404_15188.exists_perturbSetup`,
  `Papers.arxiv_2404_15188.perturbedConvexBody`,
  `Papers.arxiv_2404_15188.hasStrictlyPositiveCurvature_perturbedConvexBody`,
  `Papers.arxiv_2404_15188.radialFun_perturbedConvexBody_pow_n`,
  `Papers.arxiv_2404_15188.barycenter_perturbedConvexBody_eq_inner_smul`

## Source correspondence

`main.tex`, Section 4 (`Main result`, lines 245–301 and 313).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff InnerProductSpace Real RealInnerProductSpace

namespace Papers.arxiv_2404_15188

/-! ### Private geometric helpers -/

private lemma sphere_mem_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : x ≠ 0 := by
  intro h0
  rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx
  norm_num at hx

private def axisReflect {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ -v + (2 * ⟪v, e⟫_ℝ) • e
      map_add' := fun u v ↦ by rw [inner_add_left, mul_add, add_smul, neg_add]; abel
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, real_inner_smul_left, smul_neg, smul_add, smul_smul]
        congr 2; ring }
  have hinv : ∀ v, f (f v) = v := fun v ↦ by
    change -(-v + (2 * ⟪v, e⟫_ℝ) • e) +
      (2 * ⟪-v + (2 * ⟪v, e⟫_ℝ) • e, e⟫_ℝ) • e = v
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, hee, mul_one]
    have hcoeff : 2 * (-⟪v, e⟫_ℝ + 2 * ⟪v, e⟫_ℝ) = 2 * ⟪v, e⟫_ℝ := by ring
    rw [hcoeff, neg_add, neg_neg, add_assoc, neg_add_cancel, add_zero]
  have hnorm : ∀ v, ‖f v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      change ‖-v + (2 * ⟪v, e⟫_ℝ) • e‖ ^ 2 = ‖v‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, inner_neg_left, inner_neg_right,
        inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm e v, hee]
      ring
    nlinarith [norm_nonneg (f v), norm_nonneg v]
  ⟨LinearEquiv.ofInvolutive f hinv, hnorm⟩

private lemma axisReflect_apply {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    axisReflect e he v = -v + (2 * ⟪v, e⟫_ℝ) • e := rfl

private lemma axisReflect_self {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    axisReflect e he e = e := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [axisReflect_apply, hee, mul_one, two_smul, neg_add_cancel_left]

private lemma exists_linearIsometryEquiv_fix_swap {n : ℕ}
    {e u v : EuclideanSpace ℝ (Fin n)} (_he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hue : ⟪u, e⟫_ℝ = 0) (hve : ⟪v, e⟫_ℝ = 0) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      T e = e ∧ T u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ _, rfl, huv⟩
  · set w : EuclideanSpace ℝ (Fin n) := u - v
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hw_sq : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    have hwe : ⟪w, e⟫_ℝ = 0 := by dsimp [w]; rw [inner_sub_left, hue, hve, sub_zero]
    let c : ℝ := 2 / ‖w‖ ^ 2
    let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun x ↦ x - (c * ⟪x, w⟫_ℝ) • w
        map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]
          congr 2; ring }
    have hinner_f : ∀ x, ⟪f x, w⟫_ℝ = -⟪x, w⟫_ℝ := fun x ↦ by
      change ⟪x - (c * ⟪x, w⟫_ℝ) • w, w⟫_ℝ = -⟪x, w⟫_ℝ
      rw [inner_sub_left, real_inner_smul_left, hw_sq]
      dsimp [c]; field_simp [hw_sq_pos.ne']; ring
    have hinv : ∀ x, f (f x) = x := fun x ↦ by
      change f x - (c * ⟪f x, w⟫_ℝ) • w = x
      rw [hinner_f, mul_neg, neg_smul, sub_neg_eq_add]
      change (x - (c * ⟪x, w⟫_ℝ) • w) + (c * ⟪x, w⟫_ℝ) • w = x
      exact sub_add_cancel _ _
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        change ‖x - (c * ⟪x, w⟫_ℝ) • w‖ ^ 2 = ‖x‖ ^ 2
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, ← hw_sq]
        have heq : 2 * (c * ⟪x, w⟫_ℝ * ⟪x, w⟫_ℝ) = c ^ 2 * ⟪x, w⟫_ℝ ^ 2 * ⟪w, w⟫_ℝ := by
          dsimp [c]; rw [hw_sq]; field_simp [hw_sq_pos.ne']
        linarith
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    refine ⟨⟨LinearEquiv.ofInvolutive f hinv, hnorm⟩, ?_, ?_⟩
    · change e - (c * ⟪e, w⟫_ℝ) • w = e
      have hew : ⟪e, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hwe
      rw [hew, mul_zero, zero_smul, sub_zero]
    · change u - (c * ⟪u, w⟫_ℝ) • w = v
      have hw_expr : ‖w‖ ^ 2 = 2 * (1 - ⟪u, v⟫_ℝ) := by
        dsimp [w]
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
        ring
      have huw : ⟪u, w⟫_ℝ = 1 - ⟪u, v⟫_ℝ := by
        dsimp [w]; rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow]
      have hc1 : c * ⟪u, w⟫_ℝ = 1 := by
        have h1m : 1 - ⟪u, v⟫_ℝ ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hw_expr; linarith [hw_sq_pos]
        dsimp [c]; rw [hw_expr, huw]; field_simp [h1m]
      rw [hc1, one_smul]; dsimp [w]; abel

/-! ### 1. Convex-combination perturbation `gLam` -/

/-- The smooth convex-combination perturbation `g_λ = (1 - λ) * bumpG e cG + λ * funcH e`. -/
def gLam {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (cG lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - lam) * bumpG e cG x + lam * funcH e x

/-- Definitional unfolding of `gLam`. -/
theorem gLam_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (cG lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gLam e cG lam x = (1 - lam) * bumpG e cG x + lam * funcH e x := by
  unfold gLam; rfl

@[simp]
theorem gLam_zero {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (cG lam : ℝ) :
    gLam e cG lam 0 = 0 := by simp [gLam_def]

theorem gLam_neg {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (cG lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gLam e cG lam (-x) = gLam e cG lam x := by
  simp [gLam_def, bumpG_neg, funcH_neg]

theorem gLam_pole_eq_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (cG lam : ℝ) : gLam e cG lam e = 0 := by
  simp [gLam_def, bumpG_pole_eq_zero he cG, funcH_pole_eq_zero he]

theorem gLam_neg_pole_eq_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (cG lam : ℝ) : gLam e cG lam (-e) = 0 := by
  rw [gLam_neg, gLam_pole_eq_zero he]

theorem gLam_smul_pos {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (cG lam : ℝ)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gLam e cG lam (t • x) = t ^ (-1 : ℝ) * gLam e cG lam x := by
  simp only [gLam_def, bumpG_smul_pos e cG ht hx, funcH_smul_pos e ht hx]
  ring

theorem gLam_rot_inv {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (cG lam : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hTe : T e = e) (x : EuclideanSpace ℝ (Fin n)) :
    gLam e cG lam (T x) = gLam e cG lam x := by
  simp [gLam_def, bumpG_rot_inv cG T hTe x, funcH_rot_inv T hTe x]

theorem contDiffOn_gLam {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (cG lam : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gLam e cG lam) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x ↦ (1 - lam) * bumpG e cG x + lam * funcH e x) _
  exact (contDiffOn_const.mul (contDiffOn_bumpG e cG)).add
    (contDiffOn_const.mul (contDiffOn_funcH he))

theorem gLam_pos_of_mem_sphere {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (cG : ℝ) {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hne : ξ ≠ e) (hneg : ξ ≠ -e) :
    0 < gLam e cG lam ξ := by
  rw [gLam_def]
  have h1 : 0 ≤ (1 - lam) * bumpG e cG ξ :=
    mul_nonneg (sub_nonneg.mpr hlam.2) (bumpG_nonneg e cG ξ)
  have h2 : 0 < lam * funcH e ξ :=
    mul_pos hlam.1 (funcH_pos_of_ne_poles he hξ hne hneg)
  linarith

theorem homogFourier_gLam {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (cG lam : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier (gLam e cG lam) ξ =
      (1 - lam) * homogFourier (bumpG e cG) ξ + lam * homogFourier (funcH e) ξ := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα : -(n : ℝ) < (-1 : ℝ) := by linarith
  have hb_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      bumpG e cG (t • x) = t ^ (-1 : ℝ) * bumpG e cG x :=
    fun t ht x hx ↦ bumpG_smul_pos e cG ht hx
  have hH_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      funcH e (t • x) = t ^ (-1 : ℝ) * funcH e x :=
    fun t ht x hx ↦ funcH_smul_pos e ht hx
  have hadd := homogFourier_add hα
    ((contDiffOn_const (c := 1 - lam)).mul (contDiffOn_bumpG e cG))
    (fun t ht x hx ↦ by rw [hb_hom t ht x hx]; ring)
    ((contDiffOn_const (c := lam)).mul (contDiffOn_funcH he))
    (fun t ht x hx ↦ by rw [hH_hom t ht x hx]; ring) ξ
  rw [show gLam e cG lam = fun x ↦ (1 - lam) * bumpG e cG x + lam * funcH e x from rfl, hadd,
    homogFourier_const_mul hα (1 - lam) (contDiffOn_bumpG e cG) hb_hom ξ,
    homogFourier_const_mul hα lam (contDiffOn_funcH he) hH_hom ξ]

/-! ### 2. Equatorial vanishing of rotationally invariant transforms -/

/-- If `g` (`n ≥ 2`) is smooth on `ℝⁿ \ {0}`, `(-1)`-homogeneous, even, rotationally invariant
about the unit vector `e`, and vanishes at `e`, then `homogFourier g` vanishes on `e⊥ \ {0}`
(`main.tex` lines 283–288). -/
theorem homogFourier_eq_zero_of_inner_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-1 : ℝ) * g x)
    (hg_even : ∀ x, g (-x) = g x)
    (hg_rot : ∀ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      T e = e → ∀ x, g (T x) = g x)
    (hg_e : g e = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hxe : ⟪x, e⟫_ℝ = 0) :
    homogFourier g x = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα : -(n : ℝ) < (-1 : ℝ) := by linarith
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hx_pos.ne']
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hue : ⟪u, e⟫_ℝ = 0 := by dsimp [u]; rw [real_inner_smul_left, hxe, mul_zero]
  have hx_eq : x = ‖x‖ • u := by dsimp [u]; rw [smul_inv_smul₀ hx_pos.ne']
  have hscale : homogFourier g x = ‖x‖ ^ (-(n : ℝ) + 1) * homogFourier g u := by
    nth_rw 1 [hx_eq]
    exact homogFourier_smul_pos (k := 1) (by linarith) hg_smooth hg_hom hx_pos hu_ne
  suffices hu0 : homogFourier g u = 0 by rw [hscale, hu0, mul_zero]
  set G : EuclideanSpace ℝ (Fin n) → ℝ := homogFourier g
  have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier hα hg_smooth hg_hom
  have hG_hom : ∀ t : ℝ, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
      G (t • y) = t ^ (-(n : ℝ) + 1) * G y :=
    fun t ht y hy ↦ homogFourier_smul_pos (k := 1) (by linarith) hg_smooth hg_hom ht hy
  have hG_even : ∀ y, G (-y) = G y :=
    homogFourier_neg_arg_of_even hα hg_smooth hg_hom hg_even
  let eSph : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  have he_ne : e ≠ 0 := sphere_mem_ne_zero eSph.2
  have hFR := homogFourier_even_neg_sub_one_eq_pi_mul_funkTransform hn hG_smooth hG_hom hG_even eSph
  have hinv := homogFourier_homogFourier_of_even (n := n) (k := 1) zero_lt_one (by linarith)
    hg_smooth hg_hom hg_even he_ne
  have hfunk0 : Convex.funkTransform
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ G v.1) eSph = 0 := by
    have hmul0 : Real.pi * Convex.funkTransform
        (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ G v.1) eSph = 0 := by
      calc Real.pi * Convex.funkTransform
              (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ G v.1) eSph
          = homogFourier G e := hFR.symm
        _ = (2 * Real.pi) ^ n * g e := hinv
        _ = 0 := by rw [hg_e, mul_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left Real.pi_pos.ne'
  rw [Convex.funkTransform_def] at hfunk0
  have hconst : ∀ v : sphere (0 : (ℝ ∙ eSph.1)ᗮ) 1,
      G (Convex.orthoSphereIncl eSph v).1 = G u := fun v ↦ by
    set vE : EuclideanSpace ℝ (Fin n) := (Convex.orthoSphereIncl eSph v).1
    have hv_norm : ‖vE‖ = 1 := norm_eq_of_mem_sphere (Convex.orthoSphereIncl eSph v)
    have hve : ⟪vE, e⟫_ℝ = 0 := Convex.inner_orthoSphereIncl_eq_zero eSph v
    obtain ⟨T, hTe, hTu⟩ := exists_linearIsometryEquiv_fix_swap he hu_norm hv_norm hue hve
    calc G vE = G (T u) := by rw [hTu]
      _ = homogFourier (fun z ↦ g (T z)) u :=
          (homogFourier_comp_linearIsometryEquiv hα hg_smooth hg_hom T u).symm
      _ = G u := by rw [show (fun z ↦ g (T z)) = g from funext (hg_rot T hTe)]
  simp_rw [hconst, integral_const, smul_eq_mul] at hfunk0
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ eSph.1)ᗮ
  have hdimW : Module.finrank ℝ W = n - 1 := by
    have h := finrank_orthogonal_unitSphere eSph
    rwa [finrank_euclideanSpace_fin] at h
  have hposW : 0 < Module.finrank ℝ W := by omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hposW
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  let wSph : sphere (0 : W) 1 := ⟨‖w₀‖⁻¹ • w₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw₀_pos.ne']⟩
  have hvol_pos : 0 < (volume : Measure W).toSphere.real Set.univ := by
    have hlt := Convex.integral_toSphere_lt_of_continuous (μ := (volume : Measure W))
      (f := fun _ : sphere (0 : W) 1 ↦ (0 : ℝ)) (g := fun _ ↦ (1 : ℝ))
      continuous_const continuous_const (fun _ ↦ zero_le_one) ⟨wSph, zero_lt_one⟩
    simpa [integral_const, smul_eq_mul] using hlt
  exact (mul_eq_zero.mp hfunk0).resolve_left hvol_pos.ne'

/-! ### 3. Smooth odd Hadamard-divided perturbations `phiZero`, `phiOne`, `phiLam` -/

/-- Hadamard-divided smooth odd perturbation `φ₀(x) = (bumpG e cG)^(x) / ⟪x, e⟫_ℝ`. -/
def phiZero {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (cG : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hadamardDivAxis e (homogFourier (bumpG e cG)) x

/-- Hadamard-divided smooth odd perturbation `φ₁(x) = (funcH e)^(x) / ⟪x, e⟫_ℝ`. -/
def phiOne {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hadamardDivAxis e (homogFourier (funcH e)) x

/-- Two-parameter Hadamard-divided smooth odd perturbation
`φ_λ(x) = (g_λ)^(x) / ⟪x, e⟫_ℝ`. -/
def phiLam {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (cG lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hadamardDivAxis e (homogFourier (gLam e cG lam)) x

theorem phiZero_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (cG : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phiZero e cG x = hadamardDivAxis e (homogFourier (bumpG e cG)) x := by
  unfold phiZero; rfl

theorem phiOne_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    phiOne e x = hadamardDivAxis e (homogFourier (funcH e)) x := by
  unfold phiOne; rfl

theorem phiLam_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (cG lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phiLam e cG lam x = hadamardDivAxis e (homogFourier (gLam e cG lam)) x := by
  unfold phiLam; rfl

theorem phiLam_eq_linear_comb {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (cG lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phiLam e cG lam x = (1 - lam) * phiZero e cG x + lam * phiOne e x := by
  rw [phiLam_def, phiZero_def, phiOne_def]
  have hfun : homogFourier (gLam e cG lam) =
      fun y ↦ (1 - lam) * homogFourier (bumpG e cG) y + lam * homogFourier (funcH e) y :=
    funext (homogFourier_gLam hn he cG lam)
  rw [hfun, hadamardDivAxis_linear_comb]

theorem contDiffOn_phiZero {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (cG : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (phiZero e cG) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα : -(n : ℝ) < (-1 : ℝ) := by linarith
  have hb_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      bumpG e cG (t • x) = t ^ (-1 : ℝ) * bumpG e cG x :=
    fun t ht x hx ↦ bumpG_smul_pos e cG ht hx
  refine contDiffOn_hadamardDivAxis he
    (contDiffOn_homogFourier hα (contDiffOn_bumpG e cG) hb_hom)
    (homogFourier_neg_arg_of_even hα (contDiffOn_bumpG e cG) hb_hom (bumpG_neg e cG))
    (fun T hTe y ↦ by
      rw [← homogFourier_comp_linearIsometryEquiv hα (contDiffOn_bumpG e cG) hb_hom T y,
        show (fun z ↦ bumpG e cG (T z)) = bumpG e cG from
          funext (bumpG_rot_inv cG T hTe)])
    (fun x hx hxe ↦ homogFourier_eq_zero_of_inner_eq_zero hn he (contDiffOn_bumpG e cG)
      hb_hom (bumpG_neg e cG) (fun T hTe ↦ bumpG_rot_inv cG T hTe)
      (bumpG_pole_eq_zero he cG) hx hxe)

theorem contDiffOn_phiOne {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (phiOne e) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα : -(n : ℝ) < (-1 : ℝ) := by linarith
  have hH_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      funcH e (t • x) = t ^ (-1 : ℝ) * funcH e x :=
    fun t ht x hx ↦ funcH_smul_pos e ht hx
  refine contDiffOn_hadamardDivAxis he
    (contDiffOn_homogFourier hα (contDiffOn_funcH he) hH_hom)
    (homogFourier_neg_arg_of_even hα (contDiffOn_funcH he) hH_hom (funcH_neg e))
    (fun T hTe y ↦ by
      rw [← homogFourier_comp_linearIsometryEquiv hα (contDiffOn_funcH he) hH_hom T y,
        show (fun z ↦ funcH e (T z)) = funcH e from funext (funcH_rot_inv T hTe)])
    (fun x hx hxe ↦ homogFourier_eq_zero_of_inner_eq_zero hn he (contDiffOn_funcH he)
      hH_hom (funcH_neg e) (fun T hTe ↦ funcH_rot_inv T hTe) (funcH_pole_eq_zero he) hx hxe)

theorem contDiffOn_phiLam {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (cG lam : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (phiLam e cG lam) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x ↦ (1 - lam) * phiZero e cG x + lam * phiOne e x)
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (contDiffOn_const.mul (contDiffOn_phiZero hn he cG)).add
      (contDiffOn_const.mul (contDiffOn_phiOne hn he))
  exact hcd.congr fun x _ ↦ phiLam_eq_linear_comb hn he cG lam x

theorem phiZero_rot_inv {n : ℕ} (hn : 2 ≤ n) (e : EuclideanSpace ℝ (Fin n)) (cG : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hTe : T e = e) (x : EuclideanSpace ℝ (Fin n)) :
    phiZero e cG (T x) = phiZero e cG x := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine hadamardDivAxis_rot_inv T hTe (fun y ↦ ?_) x
  rw [← homogFourier_comp_linearIsometryEquiv (by linarith : -(n : ℝ) < (-1 : ℝ))
    (contDiffOn_bumpG e cG) (fun t ht z hz ↦ bumpG_smul_pos e cG ht hz) T y,
    show (fun z ↦ bumpG e cG (T z)) = bumpG e cG from funext (bumpG_rot_inv cG T hTe)]

theorem phiOne_rot_inv {n : ℕ} (hn : 2 ≤ n) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hTe : T e = e) (x : EuclideanSpace ℝ (Fin n)) :
    phiOne e (T x) = phiOne e x := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine hadamardDivAxis_rot_inv T hTe (fun y ↦ ?_) x
  rw [← homogFourier_comp_linearIsometryEquiv (by linarith : -(n : ℝ) < (-1 : ℝ))
    (contDiffOn_funcH he) (fun t ht z hz ↦ funcH_smul_pos e ht hz) T y,
    show (fun z ↦ funcH e (T z)) = funcH e from funext (funcH_rot_inv T hTe)]

theorem phiLam_neg {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (cG lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phiLam e cG lam (-x) = -phiLam e cG lam x := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact hadamardDivAxis_neg_of_even
    (homogFourier_neg_arg_of_even (by linarith : -(n : ℝ) < (-1 : ℝ))
      (contDiffOn_gLam he cG lam) (fun t ht z hz ↦ gLam_smul_pos e cG lam ht hz)
      (gLam_neg e cG lam)) x

theorem phiLam_smul_pos {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (cG lam : ℝ)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    phiLam e cG lam (t • x) = t ^ (-(n : ℝ)) * phiLam e cG lam x := by
  have : NeZero n := ⟨by omega⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hhom := hadamardDivAxis_smul_pos (e := e) (α := -(n : ℝ) + 1)
    (fun s hs y hy ↦ homogFourier_smul_pos (k := 1) (by linarith)
      (contDiffOn_gLam he cG lam) (fun r hr z hz ↦ gLam_smul_pos e cG lam hr hz) hs hy)
    ht hx
  rwa [show -(n : ℝ) + 1 - 1 = -(n : ℝ) by ring] at hhom

theorem phiLam_rot_inv {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (cG lam : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hTe : T e = e) (x : EuclideanSpace ℝ (Fin n)) :
    phiLam e cG lam (T x) = phiLam e cG lam x := by
  rw [phiLam_eq_linear_comb hn he, phiLam_eq_linear_comb hn he,
    phiZero_rot_inv hn e cG T hTe x, phiOne_rot_inv hn he T hTe x]

theorem inner_mul_phiLam {n : ℕ} (hn : 2 ≤ n)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (cG lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ⟪x, e⟫_ℝ * phiLam e cG lam x = homogFourier (gLam e cG lam) x := by
  refine inner_mul_hadamardDivAxis (fun y hy hye ↦ ?_) hx
  exact homogFourier_eq_zero_of_inner_eq_zero hn he (contDiffOn_gLam he cG lam)
    (fun t ht z hz ↦ gLam_smul_pos e cG lam ht hz) (gLam_neg e cG lam)
    (fun T hTe ↦ gLam_rot_inv cG lam T hTe) (gLam_pole_eq_zero he cG lam) hy hye

/-! ### 4. Uniform perturbation setup and perturbed convex bodies -/

/-- Bundled parameters `(a, cG, α)` and uniform convexity / smallness estimates for the
two-parameter perturbation family `K_{λ, ε}` in dimension `n ≥ 5`. -/
structure PerturbSetup (n : ℕ) (hn5 : 5 ≤ n) where
  /-- Anisotropy parameter `a ∈ (0, 1/2]` defining the auxiliary body `M_a`. -/
  a : ℝ
  ha_pos : 0 < a
  ha_half : a ≤ 1 / 2
  hcoercM : HasCoerciveHalfSqHessian (bodyMGauge n (by omega) a) (1 / 2)
  /-- Cap cosine threshold `cG ∈ (0, 1)` supporting the smooth negative bump `bumpG`. -/
  cG : ℝ
  hcG_mem : cG ∈ Set.Ioo (0 : ℝ) 1
  hintG_neg :
    (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      homogFourier (bodyMInvGauge n (by omega) a) ξ.1 *
        bumpG (axisVec n (by omega)) cG ξ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) < 0
  /-- Uniform perturbation radius `α > 0` for `ε ∈ [0, α]` and `λ ∈ [0, 1]`. -/
  α : ℝ
  hα_pos : 0 < α
  hrad_pos : ∀ {ε lam : ℝ}, ε ∈ Set.Icc (0 : ℝ) α → lam ∈ Set.Icc (0 : ℝ) 1 →
    ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < bodyMGauge n (by omega) a u ^ (-(n : ℝ)) +
        ε * ((1 - lam) * phiZero (axisVec n (by omega)) cG u +
          lam * phiOne (axisVec n (by omega)) u)
  hgauge_pos : ∀ {ε lam : ℝ}, ε ∈ Set.Icc (0 : ℝ) α → lam ∈ Set.Icc (0 : ℝ) 1 →
    ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      0 < perturbedGauge n (bodyMGauge n (by omega) a)
        (phiZero (axisVec n (by omega)) cG) (phiOne (axisVec n (by omega))) lam ε x
  hcoercK : ∀ {ε lam : ℝ}, ε ∈ Set.Icc (0 : ℝ) α → lam ∈ Set.Icc (0 : ℝ) 1 →
    HasCoerciveHalfSqHessian
      (perturbedGauge n (bodyMGauge n (by omega) a)
        (phiZero (axisVec n (by omega)) cG) (phiOne (axisVec n (by omega))) lam ε)
      (1 / 4)
  hsmall : ∀ {ε lam : ℝ}, ε ∈ Set.Icc (0 : ℝ) α → lam ∈ Set.Icc (0 : ℝ) 1 →
    ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      |ε * phiLam (axisVec n (by omega)) cG lam x *
        (bodyMInvGauge n (by omega) a x) ^ (-(n : ℝ))| ≤ 1 / 2

/-- Existence of a valid `PerturbSetup` in every dimension `n ≥ 5`. -/
theorem exists_perturbSetup {n : ℕ} (hn5 : 5 ≤ n) : Nonempty (PerturbSetup n hn5) := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_cast : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  obtain ⟨a₀, ha₀_pos, ha₀_half, hM⟩ := exists_bodyM_convex_strictlyPositiveCurvature hn5
  set a : ℝ := a₀ / 2
  have ha_mem : a ∈ Ioo 0 a₀ := ⟨half_pos ha₀_pos, half_lt_self ha₀_pos⟩
  have ha_pos : 0 < a := ha_mem.1
  have ha_half : a ≤ 1 / 2 := le_trans ha_mem.2.le ha₀_half
  obtain ⟨hcoercM, -⟩ := hM a ha_mem
  set e : EuclideanSpace ℝ (Fin n) := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  have hinv_smooth := contDiffOn_bodyMInvGauge n hn1 ha_pos
  have hinv_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      bodyMInvGauge n hn1 a (t • x) = t ^ (-1 : ℝ) * bodyMInvGauge n hn1 a x :=
    fun t ht x hx ↦ by rw [bodyMInvGauge_smul_pos n hn1 ha_pos ht hx, Real.rpow_neg_one]
  have hinv_even : ∀ x, bodyMInvGauge n hn1 a (-x) = bodyMInvGauge n hn1 a x :=
    bodyMInvGauge_neg n hn1 a
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier (bodyMInvGauge n hn1 a))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (α := -1) (by linarith) hinv_smooth hinv_hom
  have hw_cont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      homogFourier (bodyMInvGauge n hn1 a) ξ.1) :=
    hF_smooth.continuousOn.comp_continuous continuous_subtype_val fun ξ ↦ sphere_mem_ne_zero ξ.2
  have hw_even : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      homogFourier (bodyMInvGauge n hn1 a) (-ξ.1) =
        homogFourier (bodyMInvGauge n hn1 a) ξ.1 := fun ξ ↦
    homogFourier_neg_arg_of_even (α := -1) (by linarith) hinv_smooth hinv_hom hinv_even ξ.1
  have hw_neg : homogFourier (bodyMInvGauge n hn1 a) e < 0 := by
    rw [homogFourier_bodyMInvGauge_pole hn5 ha_pos]
    exact neg_lt_zero.mpr (paperConstC_pos hn2)
  obtain ⟨cG, hcG_mem, hintG_neg⟩ :=
    exists_bumpG_integral_neg hn2 he hw_cont hw_even hw_neg
  have hφ₀_c2 : ContDiffOn ℝ 2 (phiZero e cG) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (contDiffOn_phiZero hn2 he cG).of_le (by simp)
  have hφ₁_c2 : ContDiffOn ℝ 2 (phiOne e) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (contDiffOn_phiOne hn2 he).of_le (by simp)
  have hg₀_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      bodyMGauge n hn1 a (t • x) = t * bodyMGauge n hn1 a x :=
    fun {t} ht _ hx ↦ bodyMGauge_smul_pos n hn1 ha_pos ht hx
  have hg₀_pos : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < bodyMGauge n hn1 a x := fun x hx ↦ bodyMGauge_pos hn5 ha_pos ha_half
    (sphere_mem_ne_zero hx)
  obtain ⟨α₁, hα₁_pos, hα₁⟩ := exists_alpha_perturbedGauge_coerciveHalfSqHessian
    hn1 hg₀_hom hg₀_pos hcoercM hφ₀_c2 hφ₁_c2
  have hs_ne : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  have hs_sub : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := fun _ hx ↦ sphere_mem_ne_zero hx
  have hs_cpt : IsCompact (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_sphere 0 1
  obtain ⟨u₀, hu₀, hmax0⟩ := hs_cpt.exists_isMaxOn hs_ne
    (hφ₀_c2.continuousOn.abs.mono hs_sub)
  obtain ⟨u₁, hu₁, hmax1⟩ := hs_cpt.exists_isMaxOn hs_ne
    (hφ₁_c2.continuousOn.abs.mono hs_sub)
  have hrho_cont : ContinuousOn
      (fun u : EuclideanSpace ℝ (Fin n) ↦ (bodyMInvGauge n hn1 a u) ^ (-(n : ℝ)))
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ((hinv_smooth.continuousOn.rpow_const fun u hu ↦
      Or.inl (bodyMInvGauge_pos hn5 ha_pos ha_half hu).ne')).mono hs_sub
  obtain ⟨uρ, huρ, hmaxρ⟩ := hs_cpt.exists_isMaxOn hs_ne hrho_cont
  set Mφ₀ : ℝ := |phiZero e cG u₀|
  set Mφ₁ : ℝ := |phiOne e u₁|
  set Mρ : ℝ := (bodyMInvGauge n hn1 a uρ) ^ (-(n : ℝ))
  have hMφ₀_nn : 0 ≤ Mφ₀ := abs_nonneg _
  have hMφ₁_nn : 0 ≤ Mφ₁ := abs_nonneg _
  have hMρ_nn : 0 ≤ Mρ := Real.rpow_nonneg (bodyMInvGauge_pos hn5 ha_pos ha_half
    (sphere_mem_ne_zero huρ)).le _
  set B : ℝ := (Mφ₀ + Mφ₁) * Mρ + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  set α₂ : ℝ := (2 * B)⁻¹
  have hα₂_pos : 0 < α₂ := by dsimp [α₂]; positivity
  set α : ℝ := min α₁ α₂
  have hα_pos : 0 < α := lt_min hα₁_pos hα₂_pos
  have hα₁_sub : ∀ {ε : ℝ}, ε ∈ Icc 0 α → ε ∈ Icc 0 α₁ :=
    fun hε ↦ ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hsmall : ∀ {ε lam : ℝ}, ε ∈ Icc (0 : ℝ) α → lam ∈ Icc (0 : ℝ) 1 →
      ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
        |ε * phiLam e cG lam x * (bodyMInvGauge n hn1 a x) ^ (-(n : ℝ))| ≤ 1 / 2 := by
    intro ε lam hε hlam x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [u, norm_smul, hx_pos.ne']
    have hu_ne : u ≠ 0 := sphere_mem_ne_zero hu
    have hx_eq : x = ‖x‖ • u := by dsimp [u]; rw [smul_inv_smul₀ hx_pos.ne']
    have hpow_mul : ‖x‖ ^ (-(n : ℝ)) * (‖x‖ ^ (-1 : ℝ)) ^ (-(n : ℝ)) = 1 := by
      rw [← Real.rpow_mul hx_pos.le, neg_one_mul, neg_neg, ← Real.rpow_add hx_pos,
        neg_add_cancel, Real.rpow_zero]
    have hprod_eq : phiLam e cG lam x * (bodyMInvGauge n hn1 a x) ^ (-(n : ℝ)) =
        phiLam e cG lam u * (bodyMInvGauge n hn1 a u) ^ (-(n : ℝ)) := by
      nth_rw 1 2 [hx_eq]
      rw [phiLam_smul_pos hn2 he cG lam hx_pos hu_ne,
        bodyMInvGauge_smul_pos n hn1 ha_pos hx_pos hu_ne,
        ← Real.rpow_neg_one ‖x‖,
        Real.mul_rpow (Real.rpow_nonneg hx_pos.le _)
          (bodyMInvGauge_pos hn5 ha_pos ha_half hu_ne).le]
      calc (‖x‖ ^ (-(n : ℝ)) * phiLam e cG lam u) *
            ((‖x‖ ^ (-1 : ℝ)) ^ (-(n : ℝ)) * (bodyMInvGauge n hn1 a u) ^ (-(n : ℝ)))
          = (‖x‖ ^ (-(n : ℝ)) * (‖x‖ ^ (-1 : ℝ)) ^ (-(n : ℝ))) *
              (phiLam e cG lam u * (bodyMInvGauge n hn1 a u) ^ (-(n : ℝ))) := by ring
        _ = phiLam e cG lam u * (bodyMInvGauge n hn1 a u) ^ (-(n : ℝ)) := by
            rw [hpow_mul, one_mul]
    rw [mul_assoc ε (phiLam e cG lam x) _, hprod_eq, abs_mul, abs_mul, abs_of_nonneg hε.1]
    have hphi_bd : |phiLam e cG lam u| ≤ Mφ₀ + Mφ₁ := by
      rw [phiLam_eq_linear_comb hn2 he cG lam u]
      have hb1 : |1 - lam| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hlam.2)]; linarith [hlam.1]
      have hb2 : |lam| ≤ 1 := by rw [abs_of_nonneg hlam.1]; exact hlam.2
      calc |(1 - lam) * phiZero e cG u + lam * phiOne e u|
          ≤ |(1 - lam) * phiZero e cG u| + |lam * phiOne e u| := abs_add_le _ _
        _ = |1 - lam| * |phiZero e cG u| + |lam| * |phiOne e u| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * Mφ₀ + 1 * Mφ₁ :=
            add_le_add (mul_le_mul hb1 (hmax0 hu) (abs_nonneg _) zero_le_one)
              (mul_le_mul hb2 (hmax1 hu) (abs_nonneg _) zero_le_one)
        _ = Mφ₀ + Mφ₁ := by ring
    have hρ_bd : |(bodyMInvGauge n hn1 a u) ^ (-(n : ℝ))| ≤ Mρ := by
      rw [abs_of_nonneg (Real.rpow_nonneg (bodyMInvGauge_pos hn5 ha_pos ha_half hu_ne).le _)]
      exact hmaxρ hu
    have hprod_bd : |phiLam e cG lam u| * |(bodyMInvGauge n hn1 a u) ^ (-(n : ℝ))| ≤ B := by
      calc |phiLam e cG lam u| * |(bodyMInvGauge n hn1 a u) ^ (-(n : ℝ))|
          ≤ (Mφ₀ + Mφ₁) * Mρ := mul_le_mul hphi_bd hρ_bd (abs_nonneg _) (by positivity)
        _ ≤ B := by dsimp [B]; linarith
    calc ε * (|phiLam e cG lam u| * |(bodyMInvGauge n hn1 a u) ^ (-(n : ℝ))|)
        ≤ α₂ * B := mul_le_mul (hε.2.trans (min_le_right _ _)) hprod_bd
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hα₂_pos.le
      _ = 1 / 2 := by dsimp [α₂]; field_simp [hB_pos.ne']
  exact ⟨⟨a, ha_pos, ha_half, hcoercM, cG, hcG_mem, hintG_neg, α, hα_pos,
    fun hε hlam ↦ (hα₁ _ (hα₁_sub hε) _ hlam).1,
    fun hε hlam ↦ (hα₁ _ (hα₁_sub hε) _ hlam).2.1,
    fun hε hlam ↦ by
      simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
        (hα₁ _ (hα₁_sub hε) _ hlam).2.2,
    hsmall⟩⟩

/-- Positive Parseval pairing `∫_S (‖·‖_M⁻¹)^ * H > 0` (`main.tex` line 269, `\eqref{IntH}`). -/
theorem PerturbSetup.hintH_pos {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) :
    0 < ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      homogFourier (bodyMInvGauge n (by omega) S.a) ξ.1 *
        funcH (axisVec n (by omega)) ξ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  refine (integral_homogFourier_mul_funcH_pos hn2 (norm_axisVec n hn1)
    (contDiffOn_bodyMInvGauge n hn1 S.ha_pos)
    (fun t ht x hx ↦ by rw [bodyMInvGauge_smul_pos n hn1 S.ha_pos ht hx, Real.rpow_neg_one])
    (bodyMInvGauge_neg n hn1 S.a)
    (fun ξ ↦ bodyMInvGauge_pos hn5 S.ha_pos S.ha_half (sphere_mem_ne_zero ξ.2))).2

/-- Positivity of `‖x‖_M^{-n} + ε φ_λ(x)` on all of `ℝⁿ \ {0}` for `S : PerturbSetup`. -/
theorem PerturbSetup.radPow_pos {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < bodyMInvGauge n (by omega) S.a x ^ (n : ℕ) +
      ε * phiLam (axisVec n (by omega)) S.cG lam x := by
  have hn1 : 1 ≤ n := by omega
  set e := axisVec n hn1
  set ρM := bodyMInvGauge n hn1 S.a x
  have hρM_pos : 0 < ρM := bodyMInvGauge_pos hn5 S.ha_pos S.ha_half hx
  have hρM_n_pos : 0 < ρM ^ (n : ℕ) := pow_pos hρM_pos n
  have hmul : ρM ^ (n : ℕ) * ρM ^ (-(n : ℝ)) = 1 := by
    rw [← Real.rpow_natCast ρM n, ← Real.rpow_add hρM_pos, add_neg_cancel, Real.rpow_zero]
  have hident : ρM ^ (n : ℕ) + ε * phiLam e S.cG lam x =
      ρM ^ (n : ℕ) * (1 + ε * phiLam e S.cG lam x * ρM ^ (-(n : ℝ))) := by
    calc ρM ^ (n : ℕ) + ε * phiLam e S.cG lam x
        = ρM ^ (n : ℕ) * 1 + (ρM ^ (n : ℕ) * ρM ^ (-(n : ℝ))) * (ε * phiLam e S.cG lam x) := by
          rw [hmul, mul_one, one_mul]
      _ = _ := by ring
  have hsmall := (abs_le.mp (S.hsmall hε hlam x hx)).1
  rw [hident]
  exact mul_pos hρM_n_pos (by linarith)

private lemma perturbedGauge_hom_setup {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    (lam ε : ℝ) :
    ∀ {t : ℝ}, 0 < t → ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
      perturbedGauge n (bodyMGauge n (by omega) S.a)
        (phiZero (axisVec n (by omega)) S.cG) (phiOne (axisVec n (by omega))) lam ε (t • y) =
      t * perturbedGauge n (bodyMGauge n (by omega) S.a)
        (phiZero (axisVec n (by omega)) S.cG) (phiOne (axisVec n (by omega))) lam ε y :=
  fun {t} ht _ hx ↦ perturbedGauge_smul_pos n (bodyMGauge n (by omega) S.a)
    (phiZero (axisVec n (by omega)) S.cG) (phiOne (axisVec n (by omega))) lam ε ht hx

private lemma perturbedGauge_zero_setup {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    (lam ε : ℝ) :
    perturbedGauge n (bodyMGauge n (by omega) S.a)
      (phiZero (axisVec n (by omega)) S.cG) (phiOne (axisVec n (by omega))) lam ε 0 = 0 :=
  perturbedGauge_zero n (bodyMGauge n (by omega) S.a)
    (phiZero (axisVec n (by omega)) S.cG) (phiOne (axisVec n (by omega))) lam ε

/-- The canonical perturbed convex body `K_{λ, ε}` (`main.tex` lines 295–298). -/
def perturbedConvexBody {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  convexBody_of_coerciveHalfSqHessian (perturbedGauge_hom_setup S lam ε) (S.hgauge_pos hε hlam)
    (perturbedGauge_zero_setup S lam ε) (S.hcoercK hε hlam)

@[simp]
theorem coe_perturbedConvexBody {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α) :
    ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) =
      {x | perturbedGauge n (bodyMGauge n (by omega) S.a)
        (phiZero (axisVec n (by omega)) S.cG) (phiOne (axisVec n (by omega))) lam ε x ≤ 1} :=
  coe_convexBody_of_coerciveHalfSqHessian (perturbedGauge_hom_setup S lam ε)
    (S.hgauge_pos hε hlam) (perturbedGauge_zero_setup S lam ε) (S.hcoercK hε hlam)

theorem zero_mem_interior_perturbedConvexBody {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  rw [coe_perturbedConvexBody]
  exact zero_mem_interior_sublevel_of_homog_one (perturbedGauge_hom_setup S lam ε)
    (S.hgauge_pos hε hlam) (perturbedGauge_zero_setup S lam ε)
    ((hasCoerciveHalfSqHessian_def _ _).mp (S.hcoercK hε hlam)).2.1.continuousOn

theorem hasStrictlyPositiveCurvature_perturbedConvexBody {n : ℕ} {hn5 : 5 ≤ n}
    (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α) :
    HasStrictlyPositiveCurvature
      ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  rw [coe_perturbedConvexBody]
  exact hasStrictlyPositiveCurvature_of_coerciveHalfSqHessian (perturbedGauge_hom_setup S lam ε)
    (S.hgauge_pos hε hlam) (perturbedGauge_zero_setup S lam ε) (S.hcoercK hε hlam)

/-- Exact `n`-th power formula for the radial function of `perturbedConvexBody` on `ℝⁿ \ {0}`. -/
theorem radialFun_perturbedConvexBody_pow_n {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Convex.radialFun
        ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) x ^ n =
      bodyMInvGauge n (by omega) S.a x ^ n +
        ε * phiLam (axisVec n (by omega)) S.cG lam x := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set e := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  rw [coe_perturbedConvexBody, radialFun_sublevel_eq_inv
    (fun {t} ht _ hy ↦ perturbedGauge_smul_pos n (bodyMGauge n hn1 S.a)
      (phiZero e S.cG) (phiOne e) lam ε ht hy)
    (S.hgauge_pos hε hlam) (perturbedGauge_zero _ _ _ _ _ _) hx,
    perturbedGauge_of_ne_zero _ _ _ _ _ _ hx,
    perturbedRadialProfile_of_ne_zero _ _ _ _ _ _ hx]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [u, norm_smul, hx_pos.ne']
  have hu_ne : u ≠ 0 := sphere_mem_ne_zero hu
  have hrad_u : 0 < bodyMGauge n hn1 S.a u ^ (-(n : ℝ)) +
      ε * ((1 - lam) * phiZero e S.cG u + lam * phiOne e u) :=
    S.hrad_pos hε hlam u hu
  have hunit_eq : bodyMGauge n hn1 S.a u ^ (-(n : ℝ)) +
      ε * ((1 - lam) * phiZero e S.cG u + lam * phiOne e u) =
      bodyMInvGauge n hn1 S.a u ^ n + ε * phiLam e S.cG lam u := by
    have hgM : bodyMGauge n hn1 S.a u ^ (-(n : ℝ)) = bodyMInvGauge n hn1 S.a u ^ n := by
      rw [bodyMGauge_def, ite_eq_right_iff.mpr (fun h ↦ (hu_ne h).elim),
        Real.inv_rpow (bodyMInvGauge_pos hn5 S.ha_pos S.ha_half hu_ne).le,
        Real.rpow_neg (bodyMInvGauge_pos hn5 S.ha_pos S.ha_half hu_ne).le,
        inv_inv, Real.rpow_natCast]
    rw [hgM, phiLam_eq_linear_comb hn2 he S.cG lam u]
  set R : ℝ := bodyMInvGauge n hn1 S.a u ^ n + ε * phiLam e S.cG lam u
  have hR_pos : 0 < R := hunit_eq ▸ hrad_u
  have hinv_inv : (‖x‖ * (R ^ (1 / (n : ℝ)))⁻¹)⁻¹ = ‖x‖⁻¹ * R ^ (1 / (n : ℝ)) := by
    rw [mul_inv, inv_inv]
  have hpow_R : (R ^ (1 / (n : ℝ))) ^ n = R := by
    rw [← Real.rpow_natCast (R ^ (1 / (n : ℝ))) n, ← Real.rpow_mul hR_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hx_eq : x = ‖x‖ • u := by dsimp [u]; rw [smul_inv_smul₀ hx_pos.ne']
  have hM_scale : ‖x‖⁻¹ ^ n * bodyMInvGauge n hn1 S.a u ^ n =
      bodyMInvGauge n hn1 S.a x ^ n := by
    nth_rw 2 [hx_eq]
    rw [bodyMInvGauge_smul_pos n hn1 S.ha_pos hx_pos hu_ne, mul_pow]
  have hφ_scale : ‖x‖⁻¹ ^ n * (ε * phiLam e S.cG lam u) =
      ε * phiLam e S.cG lam x := by
    nth_rw 2 [hx_eq]
    rw [phiLam_smul_pos hn2 he S.cG lam hx_pos hu_ne,
      ← Real.rpow_natCast (‖x‖⁻¹) n, Real.inv_rpow hx_pos.le,
      ← Real.rpow_neg hx_pos.le]
    ring
  change (‖x‖ * ((bodyMGauge n hn1 S.a u ^ (-(n : ℝ)) +
    ε * ((1 - lam) * phiZero e S.cG u + lam * phiOne e u)) ^ (1 / (n : ℝ)))⁻¹)⁻¹ ^ n = _
  rw [hunit_eq]
  rw [hinv_inv, mul_pow, hpow_R, mul_add, hM_scale, hφ_scale]

/-- Exact radial function formula for `perturbedConvexBody` on `ℝⁿ \ {0}`. -/
theorem radialFun_perturbedConvexBody_of_ne_zero {n : ℕ} {hn5 : 5 ≤ n}
    (S : PerturbSetup n hn5) {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) S.α) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Convex.radialFun
        ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) x =
      (bodyMInvGauge n (by omega) S.a x ^ n +
        ε * phiLam (axisVec n (by omega)) S.cG lam x) ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow := radialFun_perturbedConvexBody_pow_n S hlam hε hx
  have hr_nn : 0 ≤ Convex.radialFun
      ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) x := Convex.radialFun_nonneg _ x
  have hRHS_pos := S.radPow_pos hlam hε hx
  calc Convex.radialFun
          ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))) x
      = ((Convex.radialFun
          ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))) x) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
          rw [← Real.rpow_mul hr_nn, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    _ = (bodyMInvGauge n (by omega) S.a x ^ n +
          ε * phiLam (axisVec n (by omega)) S.cG lam x) ^ (1 / (n : ℝ)) := by
          rw [Real.rpow_natCast, hpow]

theorem perturbedConvexBody_rot_inv {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hTe : T (axisVec n (by omega)) = axisVec n (by omega)) :
    T '' ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) =
      ((perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have he : ‖axisVec n hn1‖ = 1 := norm_axisVec n hn1
  have hrot : ∀ x, perturbedGauge n (bodyMGauge n hn1 S.a)
      (phiZero (axisVec n hn1) S.cG) (phiOne (axisVec n hn1)) lam ε (T x) =
      perturbedGauge n (bodyMGauge n hn1 S.a)
      (phiZero (axisVec n hn1) S.cG) (phiOne (axisVec n hn1)) lam ε x :=
    perturbedGauge_rot_inv n T (bodyMGauge_rot_inv n hn1 S.a T hTe)
      (phiZero_rot_inv hn2 _ S.cG T hTe) (phiOne_rot_inv hn2 he T hTe) lam ε
  ext y
  rw [coe_perturbedConvexBody, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change perturbedGauge n (bodyMGauge n hn1 S.a) (phiZero (axisVec n hn1) S.cG)
      (phiOne (axisVec n hn1)) lam ε (T x) ≤ 1
    rw [hrot]; exact hx
  · intro hy
    refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
    change perturbedGauge n (bodyMGauge n hn1 S.a) (phiZero (axisVec n hn1) S.cG)
      (phiOne (axisVec n hn1)) lam ε (T.symm y) ≤ 1
    rw [← hrot (T.symm y), T.apply_symm_apply]
    exact hy

/-- By rotational symmetry about `eₙ`, the barycenter of `K_{λ, ε}` lies on `ℝ · eₙ`. -/
theorem barycenter_perturbedConvexBody_eq_inner_smul {n : ℕ} {hn5 : 5 ≤ n}
    (S : PerturbSetup n hn5) {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) S.α) :
    let hn1 : 1 ≤ n := by omega
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      (perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n)))
    Convex.barycenter K = ⟪Convex.barycenter K, axisVec n hn1⟫_ℝ • axisVec n hn1 := by
  intro hn1 K
  set e : EuclideanSpace ℝ (Fin n) := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  let R := axisReflect e he
  have hRe : R e = e := axisReflect_self e he
  have hRK : R '' K = K := perturbedConvexBody_rot_inv S hlam hε R hRe
  have hcent : sectionCentroid n K = Convex.barycenter K := by
    simpa [finrank_euclideanSpace_fin] using (sectionCentroid_eq_barycenter K)
  have hfix : R (Convex.barycenter K) = Convex.barycenter K := by
    calc R (Convex.barycenter K) = R (sectionCentroid n K) := by rw [hcent]
      _ = sectionCentroid n (R '' K) := (sectionCentroid_image_linearIsometryEquiv n R K).symm
      _ = Convex.barycenter K := by rw [hRK, hcent]
  have hR_app : R (Convex.barycenter K) =
      -Convex.barycenter K + (2 * ⟪Convex.barycenter K, e⟫_ℝ) • e := rfl
  rw [hR_app] at hfix
  have htwo : (2 : ℝ) • Convex.barycenter K = (2 : ℝ) • (⟪Convex.barycenter K, e⟫_ℝ • e) := by
    rw [two_smul, smul_smul]; exact (eq_add_of_neg_add_eq hfix).symm
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) htwo

end Papers.arxiv_2404_15188

end

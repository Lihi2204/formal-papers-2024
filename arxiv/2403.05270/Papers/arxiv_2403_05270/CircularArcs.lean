module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Pinchasi, "A Note on Lenses in
   Arrangements of Pairwise Intersecting Circles in the Plane", arXiv:2403.05270v1,
   https://arxiv.org/abs/2403.05270v1, DOI: https://doi.org/10.37236/12054. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05270.NestedReduction

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Planar Area-Form Identities, Circular Caps, and Convex Quadrilateral Signs

Planar Euclidean geometry, circular-arc connectedness, local distance-decrease perturbations along
circles, and clockwise strictly convex quadrilateral orientation lemmas supporting Section 2 of
Rom Pinchasi, *"A note on lenses in arrangements of pairwise intersecting circles in the plane"*
(`arXiv:2403.05270v1`, lines 275–407):

* **Quarter-turn and area-form identities (`rot90`, `orthonormal_rot90_decomp`,
  `lagrange_areaForm_identity`, `areaForm_sq_add_inner_sq`, `dist_sq_on_sphere_eq`)**:
  exact 2D algebraic identities connecting `stdPlaneOrientation.areaForm` and inner products on
  `Plane`.
* **Circle intersections and circular caps (`sphere_inter_finite`, `sphere_le_dist_isPreconnected`,
  `exists_sphere_lt_dist_of_not_closest`, `exists_sphere_near_lt_dist`)**:
  finiteness of distinct circle intersections, preconnectedness of circular caps
  `{p ∈ (C : Set Plane) | dist p A ≤ R}`, and local strict distance-decreasing perturbations
  along a circle away from its closest point to `A`.
* **Clockwise quadrilateral sign structure (`clockwise_quad_areaForms`,
  `exists_unit_inner_eq_ne`)**:
  signed area-form inequalities for clockwise strictly convex planar quadrilaterals.

## Main declarations

* `Papers.arxiv_2403_05270.rot90`
* `Papers.arxiv_2403_05270.orthonormal_rot90_decomp`
* `Papers.arxiv_2403_05270.lagrange_areaForm_identity`
* `Papers.arxiv_2403_05270.areaForm_sq_add_inner_sq`
* `Papers.arxiv_2403_05270.sphere_inter_finite`
* `Papers.arxiv_2403_05270.sphere_le_dist_isPreconnected`
* `Papers.arxiv_2403_05270.exists_sphere_near_lt_dist`
* `Papers.arxiv_2403_05270.clockwise_quad_areaForms`

## Source correspondence

* `lenses_int_circles.tex` (Section 2, lines 275–335).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_05270

open EuclideanGeometry Set
open scoped EuclideanGeometry

/-! ### 1. Quarter-Turn Operator and 2D Area-Form Identities -/

/-- Counterclockwise quarter-turn `(x, y) ↦ (-y, x)` in `Plane`. -/
def rot90 (v : Plane) : Plane := !₂[-(v 1), v 0]

/-- Coordinate evaluation of `rot90`. -/
theorem rot90_def (v : Plane) : rot90 v = !₂[-(v 1), v 0] := by
  unfold rot90; rfl

/-- `rot90` is norm-preserving on `Plane`. -/
theorem norm_rot90 (v : Plane) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, rot90, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

/-- Every vector `v : Plane` is orthogonal to `rot90 v`. -/
theorem inner_self_rot90 (v : Plane) : @inner ℝ Plane _ v (rot90 v) = 0 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, rot90]; ring

/-- `rot90 v` is orthogonal to `v`. -/
theorem inner_rot90_self (v : Plane) : @inner ℝ Plane _ (rot90 v) v = 0 := by
  rw [real_inner_comm, inner_self_rot90]

/-- Inner product of two linear combinations along a unit vector `e` and `rot90 e`. -/
private lemma inner_linComb_rot90 {e : Plane} (he : ‖e‖ = 1) (a₁ b₁ a₂ b₂ : ℝ) :
    @inner ℝ Plane _ (a₁ • e + b₁ • rot90 e) (a₂ • e + b₂ • rot90 e) = a₁ * a₂ + b₁ * b₂ := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_rot90, he, inner_self_rot90, inner_rot90_self]
  ring

/-- The standard area form `stdPlaneOrientation.areaForm u v` equals `⟪rot90 u, v⟫`. -/
theorem areaForm_eq_inner_rot90 (u v : Plane) :
    stdPlaneOrientation.areaForm u v = @inner ℝ Plane _ (rot90 u) v := by
  rw [stdPlaneOrientation_areaForm_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_two, rot90]; ring

/-- Orthonormal basis expansion along a unit vector `e` and its quarter-turn `rot90 e`. -/
theorem orthonormal_rot90_decomp {e : Plane} (he : ‖e‖ = 1) (w : Plane) :
    w = (@inner ℝ Plane _ w e) • e + (stdPlaneOrientation.areaForm e w) • rot90 e := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  ext i
  fin_cases i <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      stdPlaneOrientation_areaForm_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, rot90, Matrix.cons_val_zero, Matrix.cons_val_one, Real.inner_apply]
    linear_combination (w _) * he_sq.symm

/-- Planar Lagrange identity relating inner products and `stdPlaneOrientation.areaForm`. -/
theorem lagrange_areaForm_identity (u v w : Plane) :
    @inner ℝ Plane _ u v * @inner ℝ Plane _ v w -
        stdPlaneOrientation.areaForm u v * stdPlaneOrientation.areaForm v w =
      ‖v‖ ^ 2 * @inner ℝ Plane _ u w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.inner_apply, stdPlaneOrientation_areaForm_apply, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs, Real.inner_apply]
  ring

/-- Pythagorean identity `areaForm u v ^ 2 + ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2` in `Plane`. -/
theorem areaForm_sq_add_inner_sq (u v : Plane) :
    stdPlaneOrientation.areaForm u v ^ 2 + @inner ℝ Plane _ u v ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.inner_apply, stdPlaneOrientation_areaForm_apply, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs, Real.inner_apply]
  ring

/-- Law of cosines for the squared distance from a point `p` on `C` to an external point `A`. -/
theorem dist_sq_on_sphere_eq {C : Circle} {A : Plane} (hr : 0 < C.radius)
    {d : ℝ} (hd : d = dist C.center A) (hd_pos : 0 < d)
    {e : Plane} (he : e = (1 / d) • (A -ᵥ C.center))
    {p : Plane} (hp : p ∈ (C : Set Plane)) :
    dist p A ^ 2 = C.radius ^ 2 + d ^ 2 - 2 * d * C.radius *
      @inner ℝ Plane _ ((1 / C.radius) • (p -ᵥ C.center)) e := by
  have hAC : A -ᵥ C.center = d • e := by
    rw [he, smul_smul, mul_one_div, div_self (ne_of_gt hd_pos), one_smul]
  have hp_norm : ‖p -ᵥ C.center‖ = C.radius := by
    rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hp
  have hAC_norm : ‖A -ᵥ C.center‖ = d := by
    rw [← dist_eq_norm_vsub, dist_comm, hd]
  have hsub : p -ᵥ A = (p -ᵥ C.center) - (A -ᵥ C.center) :=
    (vsub_sub_vsub_cancel_right p A C.center).symm
  rw [dist_eq_norm_vsub, hsub, norm_sub_sq_real, hp_norm, hAC_norm, hAC,
    real_inner_smul_left, real_inner_smul_right]
  have hr_ne : C.radius ≠ 0 := ne_of_gt hr
  field_simp [hr_ne]
  ring

/-- Unit-norm normalization of a nonzero displacement `(1 / dist x y) • (y -ᵥ x)`. -/
theorem norm_inv_dist_smul_vsub {x y : Plane} (h : y ≠ x) :
    ‖(1 / dist x y) • (y -ᵥ x)‖ = 1 := by
  have hd : 0 < dist x y := dist_pos.mpr (Ne.symm h)
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hd)),
    ← dist_eq_norm_vsub, dist_comm y x, one_div_mul_cancel (ne_of_gt hd)]

/-! ### 2. Circle-Intersection Finiteness and Circular-Cap Connectedness -/

/-- Any two distinct circles in the plane (with the first of positive radius) intersect in at most
two points, hence in a finite set. -/
theorem sphere_inter_finite {C₁ C₂ : Circle} (hr₁ : 0 < C₁.radius) (hne : C₁ ≠ C₂) :
    ((C₁ : Set Plane) ∩ C₂).Finite := by
  by_cases hc : C₁.center = C₂.center
  · have hr_ne : C₁.radius ≠ C₂.radius := fun hr ↦ hne (Sphere.ext hc hr)
    have hemp : (C₁ : Set Plane) ∩ C₂ = ∅ := by
      ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hp1 hp2
      have h1 : dist p C₁.center = C₁.radius := Metric.mem_sphere.mp hp1
      have h2 : dist p C₂.center = C₂.radius := Metric.mem_sphere.mp hp2
      rw [hc] at h1; exact hr_ne (h1.symm.trans h2)
    rw [hemp]; exact finite_empty
  · set d : ℝ := dist C₁.center C₂.center
    have hd_pos : 0 < d := dist_pos.mpr hc
    set e : Plane := (1 / d) • (C₂.center -ᵥ C₁.center)
    have he_norm : ‖e‖ = 1 := norm_inv_dist_smul_vsub (Ne.symm hc)
    set c : ℝ := (C₁.radius ^ 2 + d ^ 2 - C₂.radius ^ 2) / (2 * d * C₁.radius)
    set s : ℝ := Real.sqrt (max 0 (1 - c ^ 2))
    let p₁ : Plane := (C₁.radius • (c • e + s • rot90 e)) +ᵥ C₁.center
    let p₂ : Plane := (C₁.radius • (c • e + (-s) • rot90 e)) +ᵥ C₁.center
    refine (Set.toFinite ({p₁, p₂} : Set Plane)).subset fun p ⟨hp1, hp2⟩ ↦ ?_
    set w : Plane := (1 / C₁.radius) • (p -ᵥ C₁.center)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hr₁)),
        ← dist_eq_norm_vsub, Metric.mem_sphere.mp hp1, one_div_mul_cancel (ne_of_gt hr₁)]
    have hdist2 := dist_sq_on_sphere_eq hr₁ rfl hd_pos rfl hp1
    have hp2' : dist p C₂.center = C₂.radius := Metric.mem_sphere.mp hp2
    rw [hp2'] at hdist2
    have hwe : @inner ℝ Plane _ w e = c := by
      have hden : 2 * d * C₁.radius ≠ 0 := by positivity
      dsimp [c]; rw [eq_div_iff hden]; linarith
    have harea_sq : stdPlaneOrientation.areaForm e w ^ 2 = 1 - c ^ 2 := by
      have h := areaForm_sq_add_inner_sq e w
      rw [he_norm, hw_norm, real_inner_comm, hwe] at h
      linarith
    have h1mc : 0 ≤ 1 - c ^ 2 := by nlinarith [sq_nonneg (stdPlaneOrientation.areaForm e w)]
    have hs_sq : s ^ 2 = 1 - c ^ 2 := by
      dsimp [s]; rw [max_eq_right h1mc, Real.sq_sqrt h1mc]
    have ha_cases : stdPlaneOrientation.areaForm e w = s ∨
        stdPlaneOrientation.areaForm e w = -s :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (harea_sq.trans hs_sq.symm)
    have hp_eq : p = (C₁.radius • w) +ᵥ C₁.center := by
      have hv : C₁.radius • w = p -ᵥ C₁.center := by
        simp only [w, smul_smul, mul_one_div, div_self (ne_of_gt hr₁), one_smul]
      rw [hv, vsub_vadd]
    have hw_dec := orthonormal_rot90_decomp he_norm w
    rw [hwe] at hw_dec
    rcases ha_cases with hpos | hneg
    · left; rw [hp_eq, hw_dec, hpos]
    · right; rw [hp_eq, hw_dec, hneg]; exact Set.mem_singleton _

/-- The closed circular cap `{p ∈ (C : Set Plane) | dist p A ≤ R}` on a positive-radius circle `C`
is preconnected. -/
theorem sphere_le_dist_isPreconnected {C : Circle} (hr : 0 < C.radius) (A : Plane) (R : ℝ) :
    IsPreconnected {p : Plane | p ∈ (C : Set Plane) ∧ dist p A ≤ R} := by
  by_cases hA : A = C.center
  · subst hA
    by_cases hR : C.radius ≤ R
    · have hset : {p : Plane | p ∈ (C : Set Plane) ∧ dist p C.center ≤ R} = (C : Set Plane) := by
        ext p; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hp; rw [Metric.mem_sphere.mp hp]; exact hR
      rw [hset]
      let f : ℝ → Plane := fun θ ↦
        (C.radius • !₂[Real.cos θ, Real.sin θ]) +ᵥ C.center
      have hf_cont : Continuous f := by
        have hvec : Continuous (fun θ : ℝ ↦ (!₂[Real.cos θ, Real.sin θ] : Plane)) := by
          have heq : (fun θ : ℝ ↦ (!₂[Real.cos θ, Real.sin θ] : Plane)) =
              fun θ : ℝ ↦ Real.cos θ • (!₂[1, 0] : Plane) + Real.sin θ • (!₂[0, 1] : Plane) := by
            ext θ i; fin_cases i <;> simp
          rw [heq]
          exact (Real.continuous_cos.smul continuous_const).add
            (Real.continuous_sin.smul continuous_const)
        have hf_eq : f = fun θ ↦ C.radius • (!₂[Real.cos θ, Real.sin θ] : Plane) + C.center := by
          ext θ i; simp [f, vadd_eq_add]
        rw [hf_eq]
        exact ((continuous_const (y := C.radius)).smul hvec).add continuous_const
      have hrange : Set.range f = (C : Set Plane) := by
        ext p; constructor
        · rintro ⟨θ, rfl⟩
          change dist (f θ) C.center = C.radius
          rw [dist_eq_norm_vsub]; simp only [f, vadd_vsub, norm_smul,
            Real.norm_of_nonneg (le_of_lt hr)]
          have h1 : ‖(!₂[Real.cos θ, Real.sin θ] : Plane)‖ = 1 := by
            have hsq : ‖(!₂[Real.cos θ, Real.sin θ] : Plane)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (!₂[Real.cos θ, Real.sin θ] : Plane)]
          rw [h1, mul_one]
        · intro hp
          set w : Plane := (1 / C.radius) • (p -ᵥ C.center)
          have hw : ‖w‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hr)),
              ← dist_eq_norm_vsub, Metric.mem_sphere.mp hp, one_div_mul_cancel (ne_of_gt hr)]
          have hsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
            have h := congrArg (· ^ 2) hw; rw [EuclideanSpace.norm_sq_eq] at h
            simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
          have hw0_le : w 0 ≤ 1 := by nlinarith [sq_nonneg (w 1)]
          have hw0_ge : -1 ≤ w 0 := by nlinarith [sq_nonneg (w 1)]
          set θ₀ := Real.arccos (w 0)
          have hcos0 : Real.cos θ₀ = w 0 := Real.cos_arccos hw0_ge hw0_le
          have hsin0 : Real.sin θ₀ = Real.sqrt (1 - w 0 ^ 2) := Real.sin_arccos (w 0)
          have hsin_sq : Real.sin θ₀ ^ 2 = w 1 ^ 2 := by
            rw [hsin0, Real.sq_sqrt (by nlinarith)]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
          · refine ⟨θ₀, ?_⟩
            have hw_eq : (!₂[Real.cos θ₀, Real.sin θ₀] : Plane) = w := by
              ext i; fin_cases i <;> simp [hcos0, hpos]
            simp only [f, hw_eq, w, smul_smul, mul_one_div, div_self (ne_of_gt hr), one_smul,
              vsub_vadd]
          · refine ⟨-θ₀, ?_⟩
            have hw_eq : (!₂[Real.cos (-θ₀), Real.sin (-θ₀)] : Plane) = w := by
              ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg, hcos0, hneg]
            simp only [f, hw_eq, w, smul_smul, mul_one_div, div_self (ne_of_gt hr), one_smul,
              vsub_vadd]
      rw [← hrange]
      exact isPreconnected_range hf_cont
    · have hemp : {p : Plane | p ∈ (C : Set Plane) ∧ dist p C.center ≤ R} = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hp; rw [Metric.mem_sphere.mp hp]; exact hR
      rw [hemp]; exact isPreconnected_empty
  · set d : ℝ := dist C.center A
    have hd_pos : 0 < d := dist_pos.mpr (Ne.symm hA)
    set e : Plane := (1 / d) • (A -ᵥ C.center)
    have he_norm : ‖e‖ = 1 := norm_inv_dist_smul_vsub hA
    by_cases hR0 : R < 0
    · have hemp : {p : Plane | p ∈ (C : Set Plane) ∧ dist p A ≤ R} = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _; linarith [dist_nonneg (x := p) (y := A)]
      rw [hemp]; exact isPreconnected_empty
    · push Not at hR0
      set c : ℝ := (C.radius ^ 2 + d ^ 2 - R ^ 2) / (2 * d * C.radius)
      have hden_pos : 0 < 2 * d * C.radius := by positivity
      by_cases hc_gt : 1 < c
      · have hemp : {p : Plane | p ∈ (C : Set Plane) ∧ dist p A ≤ R} = ∅ := by
          ext p; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hp hle
          have hdist := dist_sq_on_sphere_eq hr rfl hd_pos rfl hp
          set w : Plane := (1 / C.radius) • (p -ᵥ C.center)
          have hw_norm : ‖w‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hr)),
              ← dist_eq_norm_vsub, Metric.mem_sphere.mp hp, one_div_mul_cancel (ne_of_gt hr)]
          have hcs : @inner ℝ Plane _ w e ≤ 1 := by
            have := real_inner_le_norm w e; rw [hw_norm, he_norm, mul_one] at this; exact this
          have hsq : dist p A ^ 2 ≤ R ^ 2 := by nlinarith [dist_nonneg (x := p) (y := A)]
          have hc_le : c ≤ @inner ℝ Plane _ w e := by
            dsimp [c]; rw [div_le_iff₀ hden_pos]; linarith
          linarith
        rw [hemp]; exact isPreconnected_empty
      · push Not at hc_gt
        set c' : ℝ := max (-1) c
        have hc'_ge : -1 ≤ c' := le_max_left _ _
        have hc'_le : c' ≤ 1 := max_le (by norm_num) hc_gt
        set α : ℝ := Real.arccos c'
        have hα_nonneg : 0 ≤ α := Real.arccos_nonneg c'
        have hα_le_pi : α ≤ Real.pi := Real.arccos_le_pi c'
        have hcosα : Real.cos α = c' := Real.cos_arccos hc'_ge hc'_le
        let f : ℝ → Plane := fun θ ↦
          (C.radius • (Real.cos θ • e + Real.sin θ • rot90 e)) +ᵥ C.center
        have hf_cont : Continuous f := by
          have h1 : Continuous (fun θ : ℝ ↦ Real.cos θ • e) :=
            Real.continuous_cos.smul continuous_const
          have h2 : Continuous (fun θ : ℝ ↦ Real.sin θ • rot90 e) :=
            Real.continuous_sin.smul continuous_const
          have hf_eq :
              f = fun θ ↦ C.radius • (Real.cos θ • e + Real.sin θ • rot90 e) + C.center := by
            ext θ i; simp [f, vadd_eq_add]
          rw [hf_eq]
          exact ((continuous_const (y := C.radius)).smul (h1.add h2)).add continuous_const
        have himg : f '' Set.Icc (-α) α =
            {p : Plane | p ∈ (C : Set Plane) ∧ dist p A ≤ R} := by
          ext p; constructor
          · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
            have hnorm_u : ‖Real.cos θ • e + Real.sin θ • rot90 e‖ = 1 := by
              have hsq : ‖Real.cos θ • e + Real.sin θ • rot90 e‖ ^ 2 = 1 := by
                rw [norm_add_sq_real, norm_smul (Real.cos θ), norm_smul (Real.sin θ),
                  norm_rot90, he_norm, mul_one, mul_one,
                  real_inner_smul_left, real_inner_smul_right, inner_self_rot90,
                  Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
                linarith [Real.cos_sq_add_sin_sq θ]
              nlinarith [norm_nonneg (Real.cos θ • e + Real.sin θ • rot90 e)]
            have hpC : f θ ∈ (C : Set Plane) := by
              change dist (f θ) C.center = C.radius
              rw [dist_eq_norm_vsub]; simp only [f, vadd_vsub, norm_smul,
                Real.norm_of_nonneg (le_of_lt hr), hnorm_u, mul_one]
            refine ⟨hpC, ?_⟩
            have hdist := dist_sq_on_sphere_eq hr rfl hd_pos rfl hpC
            have hwe : @inner ℝ Plane _ ((1 / C.radius) • (f θ -ᵥ C.center)) e = Real.cos θ := by
              simp only [f, vadd_vsub, smul_smul, one_div_mul_cancel (ne_of_gt hr), one_smul,
                inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm,
                one_pow, inner_rot90_self]
              ring
            rw [hwe] at hdist
            have hcos_ge : c ≤ Real.cos θ := by
              have habs : |θ| ≤ α := abs_le.mpr ⟨hθ1, hθ2⟩
              have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hα_le_pi habs
              rw [Real.cos_abs, hcosα] at h1
              exact (le_max_right (-1) c).trans h1
            have hsq_le : dist (f θ) A ^ 2 ≤ R ^ 2 := by
              have hmul : c * (2 * d * C.radius) ≤ Real.cos θ * (2 * d * C.radius) :=
                mul_le_mul_of_nonneg_right hcos_ge (le_of_lt hden_pos)
              have hc_mul : c * (2 * d * C.radius) = C.radius ^ 2 + d ^ 2 - R ^ 2 :=
                div_mul_cancel₀ _ (ne_of_gt hden_pos)
              linarith
            nlinarith [dist_nonneg (x := f θ) (y := A)]
          · rintro ⟨hpC, hle⟩
            set w : Plane := (1 / C.radius) • (p -ᵥ C.center)
            have hw_norm : ‖w‖ = 1 := by
              rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hr)),
                ← dist_eq_norm_vsub, Metric.mem_sphere.mp hpC, one_div_mul_cancel (ne_of_gt hr)]
            have hdist := dist_sq_on_sphere_eq hr rfl hd_pos rfl hpC
            have hsq : dist p A ^ 2 ≤ R ^ 2 := by nlinarith [dist_nonneg (x := p) (y := A)]
            have hwe_ge_c : c ≤ @inner ℝ Plane _ w e := by
              dsimp [c]; rw [div_le_iff₀ hden_pos]; linarith
            have hwe_le1 : @inner ℝ Plane _ w e ≤ 1 := by
              have := real_inner_le_norm w e; rw [hw_norm, he_norm, mul_one] at this; exact this
            have hwe_ge_neg1 : -1 ≤ @inner ℝ Plane _ w e := by
              have := real_inner_le_norm (-w) e
              rw [inner_neg_left, norm_neg, hw_norm, he_norm, mul_one] at this; linarith
            have hwe_ge_c' : c' ≤ @inner ℝ Plane _ w e := max_le hwe_ge_neg1 hwe_ge_c
            set θ₀ : ℝ := Real.arccos (@inner ℝ Plane _ w e)
            have hθ₀_nonneg : 0 ≤ θ₀ := Real.arccos_nonneg _
            have hθ₀_le_α : θ₀ ≤ α := Real.arccos_le_arccos hwe_ge_c'
            have hcos0 : Real.cos θ₀ = @inner ℝ Plane _ w e :=
              Real.cos_arccos hwe_ge_neg1 hwe_le1
            have hsin0 : Real.sin θ₀ = Real.sqrt (1 - @inner ℝ Plane _ w e ^ 2) :=
              Real.sin_arccos _
            have harea_sq : stdPlaneOrientation.areaForm e w ^ 2 =
                1 - @inner ℝ Plane _ w e ^ 2 := by
              have h := areaForm_sq_add_inner_sq e w
              rw [he_norm, hw_norm, real_inner_comm] at h; linarith
            have hsin_sq : Real.sin θ₀ ^ 2 = stdPlaneOrientation.areaForm e w ^ 2 := by
              rw [hsin0, Real.sq_sqrt (by nlinarith [sq_nonneg (stdPlaneOrientation.areaForm e w)]),
                harea_sq]
            have hw_dec := orthonormal_rot90_decomp he_norm w
            have hp_eq : p = (C.radius • w) +ᵥ C.center := by
              have hv : C.radius • w = p -ᵥ C.center := by
                simp only [w, smul_smul, mul_one_div, div_self (ne_of_gt hr), one_smul]
              rw [hv, vsub_vadd]
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
            · refine ⟨θ₀, ⟨by linarith, hθ₀_le_α⟩, ?_⟩
              simp only [f, vadd_eq_add] at hp_eq ⊢
              rw [hcos0, hpos, ← hw_dec, ← hp_eq]
            · refine ⟨-θ₀, ⟨by linarith, by linarith⟩, ?_⟩
              simp only [f, vadd_eq_add] at hp_eq ⊢
              rw [Real.cos_neg, Real.sin_neg, hcos0, hneg, neg_neg, ← hw_dec, ← hp_eq]
        rw [← himg]
        exact isPreconnected_Icc.image f hf_cont.continuousOn

/-- Any point `p` on a circle `C` (`A ≠ C.center`) that is not the unique closest point on `C` to
`A` has strictly greater distance to `A` than that closest point. -/
theorem exists_sphere_lt_dist_of_not_closest {C : Circle} (hr : 0 < C.radius)
    {A : Plane} (hA : A ≠ C.center) {p : Plane} (hp : p ∈ (C : Set Plane))
    (hnot_min : @inner ℝ Plane _ ((1 / C.radius) • (p -ᵥ C.center))
      ((1 / dist C.center A) • (A -ᵥ C.center)) < 1) :
    ∃ q ∈ (C : Set Plane), dist q A < dist p A := by
  set d : ℝ := dist C.center A
  have hd_pos : 0 < d := dist_pos.mpr (Ne.symm hA)
  set e : Plane := (1 / d) • (A -ᵥ C.center)
  have he_norm : ‖e‖ = 1 := norm_inv_dist_smul_vsub hA
  set q : Plane := C.radius • e +ᵥ C.center
  have hq : q ∈ (C : Set Plane) := by
    change dist q C.center = C.radius
    rw [dist_eq_norm_vsub]; simp only [q, vadd_vsub, norm_smul,
      Real.norm_of_nonneg (le_of_lt hr), he_norm, mul_one]
  refine ⟨q, hq, ?_⟩
  have hdp := dist_sq_on_sphere_eq hr rfl hd_pos rfl hp
  have hdq := dist_sq_on_sphere_eq hr rfl hd_pos rfl hq
  have hqe : @inner ℝ Plane _ ((1 / C.radius) • (q -ᵥ C.center)) e = 1 := by
    simp only [q, vadd_vsub, smul_smul, one_div_mul_cancel (ne_of_gt hr), one_smul,
      real_inner_self_eq_norm_sq, he_norm, one_pow]
  rw [hqe] at hdq
  have hlt_sq : dist q A ^ 2 < dist p A ^ 2 := by
    rw [hdq, hdp]; nlinarith [mul_pos hd_pos hr]
  nlinarith [dist_nonneg (x := q) (y := A), dist_nonneg (x := p) (y := A)]

/-- Any point `p` on a circle `C` (`A ≠ C.center`) that is not the unique closest point on `C` to
`A` admits points `q ∈ C` arbitrarily close to `p` with `dist q A < dist p A`. -/
theorem exists_sphere_near_lt_dist {C : Circle} (hr : 0 < C.radius)
    {A : Plane} (hA : A ≠ C.center) {p : Plane} (hp : p ∈ (C : Set Plane))
    (hnot_min : @inner ℝ Plane _ ((1 / C.radius) • (p -ᵥ C.center))
      ((1 / dist C.center A) • (A -ᵥ C.center)) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ (C : Set Plane), dist q p < ε ∧ dist q A < dist p A := by
  set d : ℝ := dist C.center A
  have hd_pos : 0 < d := dist_pos.mpr (Ne.symm hA)
  set e : Plane := (1 / d) • (A -ᵥ C.center)
  have he_norm : ‖e‖ = 1 := norm_inv_dist_smul_vsub hA
  set w : Plane := (1 / C.radius) • (p -ᵥ C.center)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hr)),
      ← dist_eq_norm_vsub, Metric.mem_sphere.mp hp, one_div_mul_cancel (ne_of_gt hr)]
  set c : ℝ := @inner ℝ Plane _ w e
  have hc_ge : -1 ≤ c := by
    have := real_inner_le_norm (-w) e
    rw [inner_neg_left, norm_neg, hw_norm, he_norm, mul_one] at this; linarith
  have hc_lt : c < 1 := hnot_min
  set θ₀ : ℝ := Real.arccos c
  have hθ₀_pos : 0 < θ₀ := by
    rw [Real.arccos_pos]; exact hc_lt
  have hθ₀_le_pi : θ₀ ≤ Real.pi := Real.arccos_le_pi c
  have hcos0 : Real.cos θ₀ = c := Real.cos_arccos hc_ge (le_of_lt hc_lt)
  have harea_sq : stdPlaneOrientation.areaForm e w ^ 2 = 1 - c ^ 2 := by
    have h := areaForm_sq_add_inner_sq e w
    rw [he_norm, hw_norm, real_inner_comm] at h; linarith
  have hsin_sq : Real.sin θ₀ ^ 2 = stdPlaneOrientation.areaForm e w ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith [sq_nonneg (stdPlaneOrientation.areaForm e w)]),
      harea_sq]
  set σ : ℝ := if stdPlaneOrientation.areaForm e w = Real.sin θ₀ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have harea_eq : stdPlaneOrientation.areaForm e w = σ * Real.sin θ₀ := by
    dsimp [σ]
    split_ifs with h
    · linarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
      · exact (h hpos.symm).elim
      · linarith
  set δ : ℝ := min (θ₀ / 2) (ε / (4 * C.radius))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_θ₀ : δ < θ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set θ₁ : ℝ := θ₀ - δ
  have hθ₁_pos : 0 < θ₁ := sub_pos.mpr hδ_lt_θ₀
  have hθ₁_lt : θ₁ < θ₀ := by linarith
  set u₁ : Plane := Real.cos θ₁ • e + (σ * Real.sin θ₁) • rot90 e
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      dsimp [u₁]
      rw [norm_add_sq_real, norm_smul (Real.cos θ₁), norm_smul (σ * Real.sin θ₁),
        norm_rot90, he_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, inner_self_rot90,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, hσ_sq, one_mul]
      linarith [Real.cos_sq_add_sin_sq θ₁]
    nlinarith [norm_nonneg u₁]
  set q : Plane := C.radius • u₁ +ᵥ C.center
  have hq : q ∈ (C : Set Plane) := by
    change dist q C.center = C.radius
    rw [dist_eq_norm_vsub]; simp only [q, vadd_vsub, norm_smul,
      Real.norm_of_nonneg (le_of_lt hr), hu₁_norm, mul_one]
  refine ⟨q, hq, ?_, ?_⟩
  · have hw_dec := orthonormal_rot90_decomp he_norm w
    rw [show @inner ℝ Plane _ w e = Real.cos θ₀ from hcos0.symm, harea_eq] at hw_dec
    have hqp : q -ᵥ p = C.radius • (u₁ - w) := by
      have hp_eq : p = C.radius • w +ᵥ C.center := by
        have hv : C.radius • w = p -ᵥ C.center := by
          simp only [w, smul_smul, mul_one_div, div_self (ne_of_gt hr), one_smul]
        rw [hv, vsub_vadd]
      rw [hp_eq]
      simp only [q, vadd_vsub_vadd_cancel_right, smul_sub]
    have hdiff_norm : ‖u₁ - w‖ ≤ 2 * δ := by
      have hsub_u : u₁ - w =
          (Real.cos θ₁ - Real.cos θ₀) • e + (σ * (Real.sin θ₁ - Real.sin θ₀)) • rot90 e := by
        rw [hw_dec]; dsimp [u₁]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hsq : ‖u₁ - w‖ ^ 2 =
          (Real.cos θ₁ - Real.cos θ₀) ^ 2 + (Real.sin θ₁ - Real.sin θ₀) ^ 2 := by
        rw [hsub_u, ← real_inner_self_eq_norm_sq, inner_linComb_rot90 he_norm]
        calc (Real.cos θ₁ - Real.cos θ₀) * (Real.cos θ₁ - Real.cos θ₀) +
              σ * (Real.sin θ₁ - Real.sin θ₀) * (σ * (Real.sin θ₁ - Real.sin θ₀))
            = (Real.cos θ₁ - Real.cos θ₀) ^ 2 + σ ^ 2 * (Real.sin θ₁ - Real.sin θ₀) ^ 2 := by ring
          _ = (Real.cos θ₁ - Real.cos θ₀) ^ 2 + (Real.sin θ₁ - Real.sin θ₀) ^ 2 := by
              rw [hσ_sq, one_mul]
      have hc_lip : |Real.cos θ₁ - Real.cos θ₀| ≤ δ := by
        have h := Real.abs_cos_sub_cos_le θ₁ θ₀
        have hd_eq : |θ₁ - θ₀| = δ := by
          dsimp [θ₁]; rw [show θ₀ - δ - θ₀ = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        rwa [hd_eq] at h
      have hs_lip : |Real.sin θ₁ - Real.sin θ₀| ≤ δ := by
        have h := Real.abs_sin_sub_sin_le θ₁ θ₀
        have hd_eq : |θ₁ - θ₀| = δ := by
          dsimp [θ₁]; rw [show θ₀ - δ - θ₀ = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        rwa [hd_eq] at h
      have hc_sq : (Real.cos θ₁ - Real.cos θ₀) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs (Real.cos θ₁ - Real.cos θ₀)]
        nlinarith [abs_nonneg (Real.cos θ₁ - Real.cos θ₀)]
      have hs_sq' : (Real.sin θ₁ - Real.sin θ₀) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs (Real.sin θ₁ - Real.sin θ₀)]
        nlinarith [abs_nonneg (Real.sin θ₁ - Real.sin θ₀)]
      have hsq_le : ‖u₁ - w‖ ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (u₁ - w)]
    rw [dist_eq_norm_vsub, hqp, norm_smul, Real.norm_of_nonneg (le_of_lt hr)]
    have hδ_le : δ ≤ ε / (4 * C.radius) := min_le_right _ _
    have hmul : C.radius * (2 * δ) ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left hδ_le (show 0 ≤ 2 * C.radius by positivity)
      have hsimp : 2 * C.radius * (ε / (4 * C.radius)) = ε / 2 := by
        field_simp [ne_of_gt hr]; ring
      linarith
    have hstep := mul_le_mul_of_nonneg_left hdiff_norm (le_of_lt hr)
    linarith
  · have hdp := dist_sq_on_sphere_eq hr rfl hd_pos rfl hp
    have hdq := dist_sq_on_sphere_eq hr rfl hd_pos rfl hq
    have hqe : @inner ℝ Plane _ ((1 / C.radius) • (q -ᵥ C.center)) e = Real.cos θ₁ := by
      simp only [q, vadd_vsub, smul_smul, one_div_mul_cancel (ne_of_gt hr), one_smul,
        u₁, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm,
        one_pow, inner_rot90_self]
      ring
    rw [hqe] at hdq
    have hcos_lt : c < Real.cos θ₁ := by
      rw [← hcos0]
      exact Real.strictAntiOn_cos ⟨le_of_lt hθ₁_pos, by linarith⟩
        ⟨le_of_lt hθ₀_pos, hθ₀_le_pi⟩ hθ₁_lt
    have hlt_sq : dist q A ^ 2 < dist p A ^ 2 := by
      rw [hdq, hdp]; nlinarith [mul_pos hd_pos hr]
    exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp hlt_sq

/-! ### 3. Clockwise Convex Quadrilateral Sign Structure and Unit-Circle Witness -/

/-- For a clockwise strictly convex quadrilateral `(A₁, A₂, A₃, A₄)`, all directed triangle area
forms have fixed strict signs; in particular, viewed from `A₂`, the vectors `A₁ -ᵥ A₂`,
`A₄ -ᵥ A₂`, and `A₃ -ᵥ A₂` satisfy `0 < ω (A₁ -ᵥ A₂) (A₃ -ᵥ A₂)`,
`0 < ω (A₁ -ᵥ A₂) (A₄ -ᵥ A₂)`, and `0 < ω (A₄ -ᵥ A₂) (A₃ -ᵥ A₂)`. -/
theorem clockwise_quad_areaForms {A₁ A₂ A₃ A₄ : Plane}
    (hcw : (⟨![A₁, A₂, A₃, A₄]⟩ : Polygon Plane 4).reverse.IsStrictlyPosConvex
      stdPlaneOrientation) :
    stdPlaneOrientation.areaForm (A₁ -ᵥ A₂) (A₃ -ᵥ A₂) > 0 ∧
      stdPlaneOrientation.areaForm (A₁ -ᵥ A₂) (A₄ -ᵥ A₂) > 0 ∧
      stdPlaneOrientation.areaForm (A₄ -ᵥ A₂) (A₃ -ᵥ A₂) > 0 ∧
      stdPlaneOrientation.areaForm (A₂ -ᵥ A₁) (A₃ -ᵥ A₁) < 0 ∧
      stdPlaneOrientation.areaForm (A₂ -ᵥ A₁) (A₄ -ᵥ A₁) < 0 ∧
      stdPlaneOrientation.areaForm (A₄ -ᵥ A₃) (A₁ -ᵥ A₃) < 0 ∧
      stdPlaneOrientation.areaForm (A₄ -ᵥ A₃) (A₂ -ᵥ A₃) < 0 := by
  have hneg : (⟨![A₁, A₂, A₃, A₄]⟩ : Polygon Plane 4).IsStrictlyPosConvex
      (-stdPlaneOrientation) := by
    have h := (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff
      stdPlaneOrientation (⟨![A₁, A₂, A₃, A₄]⟩ : Polygon Plane 4).reverse).mpr hcw
    rwa [Polygon.reverse_reverse] at h
  have hv := fun (i k : Fin 4) (hki : k ≠ i) (hkr : k ≠ finRotate 4 i) ↦
    hneg.vertex_mem_openEdgeHalfPlane i k hki hkr
  have h02 := hv 0 2 (by decide) (by decide)
  have h03 := hv 0 3 (by decide) (by decide)
  have h13 := hv 1 3 (by decide) (by decide)
  have h10 := hv 1 0 (by decide) (by decide)
  have h20 := hv 2 0 (by decide) (by decide)
  have h21 := hv 2 1 (by decide) (by decide)
  have h31 := hv 3 1 (by decide) (by decide)
  simp only [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
    Orientation.areaForm_neg_orientation, LinearMap.neg_apply, neg_pos,
    Fin.isValue, finRotate_apply, Fin.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h02 h03 h13 h10 h20 h21 h31
  refine ⟨?_, ?_, ?_, h02, h03, h20, h21⟩
  · simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply] at h10 ⊢
    linarith
  · simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply] at h03 h31 ⊢
    linarith
  · simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply] at h13 ⊢
    linarith

/-- On the unit circle in `Plane`, for any unit vector `e`, any `c ∈ (-1, 1)`, and any vector `u`,
there exists a unit vector `w₀ ≠ u` with `⟪w₀, e⟫ = c`. -/
theorem exists_unit_inner_eq_ne {e : Plane} (he : ‖e‖ = 1) (u : Plane)
    {c : ℝ} (hc_gt : -1 < c) (hc_lt : c < 1) :
    ∃ w₀ : Plane, ‖w₀‖ = 1 ∧ @inner ℝ Plane _ w₀ e = c ∧ w₀ ≠ u := by
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  let w₁ : Plane := c • e + s • rot90 e
  let w₂ : Plane := c • e + (-s) • rot90 e
  have hw₁_norm : ‖w₁‖ = 1 := by
    have hsq : ‖w₁‖ ^ 2 = 1 := by
      dsimp [w₁]; rw [norm_add_sq_real, norm_smul c, norm_smul s, norm_rot90, he, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, inner_self_rot90,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hs_sq]; ring
    nlinarith [norm_nonneg w₁]
  have hw₂_norm : ‖w₂‖ = 1 := by
    have hsq : ‖w₂‖ ^ 2 = 1 := by
      dsimp [w₂]; rw [norm_add_sq_real, norm_smul c, norm_smul (-s), norm_rot90, he, mul_one,
        mul_one, real_inner_smul_left, real_inner_smul_right, inner_self_rot90,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq, hs_sq]; ring
    nlinarith [norm_nonneg w₂]
  have hw₁_in : @inner ℝ Plane _ w₁ e = c := by
    dsimp [w₁]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, one_pow, inner_rot90_self]; ring
  have hw₂_in : @inner ℝ Plane _ w₂ e = c := by
    dsimp [w₂]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, one_pow, inner_rot90_self]; ring
  by_cases h1 : w₁ ≠ u
  · exact ⟨w₁, hw₁_norm, hw₁_in, h1⟩
  · push Not at h1
    refine ⟨w₂, hw₂_norm, hw₂_in, fun h2 ↦ ?_⟩
    have h12 : w₁ = w₂ := h1.trans h2.symm
    have hsub : (2 * s) • rot90 e = 0 := by
      have : w₁ - w₂ = 0 := sub_eq_zero.mpr h12
      dsimp [w₁, w₂] at this
      have hre : c • e + s • rot90 e - (c • e + (-s) • rot90 e) = (2 * s) • rot90 e := by
        ext i; simp [PiLp.add_apply, PiLp.smul_apply]; ring
      rwa [hre] at this
    have hr0 : rot90 e = 0 := (smul_eq_zero.mp hsub).resolve_left (by positivity)
    have hnorm := norm_rot90 e
    rw [hr0, norm_zero, he] at hnorm
    norm_num at hnorm

end Papers.arxiv_2403_05270

end

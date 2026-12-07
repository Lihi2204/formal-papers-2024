module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Casey, "Quantitative control on the
   Carleson $\varepsilon$-function determines regularity", arXiv:2410.18422 (v2),
   https://arxiv.org/abs/2410.18422v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_18422.Defs
public import Papers.arxiv_2410_18422.TrappedBoundary

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dyadic Segment Points, Half-Scales Lemma, and Iterated Isosceles Triangles

Dyadic points on segments, the Half-Scales Lemma with its midpoint distance and radius remarks,
and the recursive construction of iterated isosceles boundary triangles from Section 3 of
Emily Casey, *"Quantitative control on the Carleson $\varepsilon$-function determines
regularity"*, `arXiv:2410.18422v2`.

## Main declarations
- `dyadicSegmentPt`, `dyadicSegmentPt_def`, `dyadicSegmentPt_zero`, `dyadicSegmentPt_two_pow`,
  `dyadicSegmentPt_midpoint`, `dyadicSegmentPt_half_pow`, `dyadicSegmentPt_mul_two`,
  `dist_dyadicSegmentPt_left`, `dist_dyadicSegmentPt_right`, `dyadicSegmentPt_mem_lineThrough`,
  `dyadicSegmentPt_mem_segment`.
- `halfScalesAngleConst`, `isosceles_base_angle_eq_lineAngle`, `half_scales_at`, `half_scales`,
  `half_scales_infDist_le`, `half_scales_radius_bounds`.
- `exists_iterated_triangles_at`, `exists_iterated_triangles`.

## Source correspondence
- `main.tex`, Section 3 (lines 614–1244):
  - `\label{e: dyadic points}`: `dyadicSegmentPt`.
  - `\label{approx at single point}`: `half_scales_at`, `half_scales`.
  - `\label{halfway distance from line to boundary is small}`: `half_scales_infDist_le`.
  - Remark 2 (lines 913–918): `half_scales_radius_bounds`.
  - `\label{LEM: Step 1}` and `\label{rmk: sk's}`: `exists_iterated_triangles_at`,
    `exists_iterated_triangles`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2410_18422

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

variable {Ω : Set Plane} {x₀ y z p q : Plane} {α C₀ r₀ s₀ : ℝ}

/-! ### 1. Dyadic points on segments -/

/-- The $n$-th dyadic point at level $m$ along the segment from $p$ to $q$. -/
noncomputable def dyadicSegmentPt (p q : Plane) (m n : ℕ) : Plane :=
  p + ((n : ℝ) / (2 : ℝ) ^ m) • (q - p)
/-- Unfolding identity for `dyadicSegmentPt`. -/
theorem dyadicSegmentPt_def (p q : Plane) (m n : ℕ) :
    dyadicSegmentPt p q m n = p + ((n : ℝ) / (2 : ℝ) ^ m) • (q - p) := by rfl
/-- The $0$-th dyadic point on the segment from $p$ to $q$ is $p$. -/
@[simp] theorem dyadicSegmentPt_zero (p q : Plane) (m : ℕ) : dyadicSegmentPt p q m 0 = p := by
  simp [dyadicSegmentPt_def]
/-- The $2^m$-th dyadic point at level $m$ on the segment from $p$ to $q$ is $q$. -/
@[simp] theorem dyadicSegmentPt_two_pow (p q : Plane) (m : ℕ) :
    dyadicSegmentPt p q m (2 ^ m) = q := by
  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [dyadicSegmentPt_def, Nat.cast_pow, Nat.cast_ofNat, div_self hne, one_smul, add_sub_cancel]
/-- The midpoint `dyadicSegmentPt p q 1 1` equals $\frac{1}{2}(p + q)$. -/
theorem dyadicSegmentPt_midpoint (p q : Plane) :
    dyadicSegmentPt p q 1 1 = (1 / 2 : ℝ) • (p + q) := by
  rw [dyadicSegmentPt_def]; simp only [Nat.cast_one, pow_one]; module
/-- For $m \ge 1$, the $2^{m-1}$-th dyadic point at level $m$ equals the midpoint. -/
theorem dyadicSegmentPt_half_pow (p q : Plane) {m : ℕ} (hm : 1 ≤ m) :
    dyadicSegmentPt p q m (2 ^ (m - 1)) = dyadicSegmentPt p q 1 1 := by
  rw [dyadicSegmentPt_def, dyadicSegmentPt_def]; congr 2
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have hne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_one, hpow,
    div_mul_eq_div_div, div_self hne]
/-- Doubling the dyadic index while incrementing the level fixes `dyadicSegmentPt`. -/
theorem dyadicSegmentPt_mul_two (p q : Plane) (m n : ℕ) :
    dyadicSegmentPt p q (m + 1) (2 * n) = dyadicSegmentPt p q m n := by
  rw [dyadicSegmentPt_def, dyadicSegmentPt_def]; congr 2; push_cast
  rw [pow_succ', mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
/-- Distance from `dyadicSegmentPt p q m n` to the left endpoint $p$. -/
theorem dist_dyadicSegmentPt_left (p q : Plane) (m n : ℕ) :
    dist (dyadicSegmentPt p q m n) p = ((n : ℝ) / (2 : ℝ) ^ m) * dist q p := by
  have hnn : (0 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ m := by positivity
  rw [dyadicSegmentPt_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hnn, ← dist_eq_norm]
/-- Distance from `dyadicSegmentPt p q m n` ($n \le 2^m$) to the right endpoint $q$. -/
theorem dist_dyadicSegmentPt_right (p q : Plane) {m n : ℕ} (hn : n ≤ 2 ^ m) :
    dist (dyadicSegmentPt p q m n) q = (1 - (n : ℝ) / (2 : ℝ) ^ m) * dist q p := by
  have hle : (n : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]; exact_mod_cast hn
  have hnn : 0 ≤ 1 - (n : ℝ) / (2 : ℝ) ^ m := sub_nonneg.mpr hle
  rw [dyadicSegmentPt_def, dist_eq_norm,
    show p + ((n : ℝ) / (2 : ℝ) ^ m) • (q - p) - q =
      -(1 - (n : ℝ) / (2 : ℝ) ^ m) • (q - p) by module,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn, ← dist_eq_norm]
/-- Every dyadic point on the segment from $p$ to $q$ lies on `lineThrough p q`. -/
theorem dyadicSegmentPt_mem_lineThrough (p q : Plane) (m n : ℕ) :
    dyadicSegmentPt p q m n ∈ lineThrough p q :=
  mem_lineThrough_iff.mpr ⟨(n : ℝ) / (2 : ℝ) ^ m, dyadicSegmentPt_def p q m n⟩
/-- For $n \le 2^m$, `dyadicSegmentPt p q m n` lies on the closed segment from $p$ to $q$. -/
theorem dyadicSegmentPt_mem_segment (p q : Plane) {m n : ℕ} (hn : n ≤ 2 ^ m) :
    dyadicSegmentPt p q m n ∈ segment ℝ p q := by
  have hle : (n : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]; exact_mod_cast hn
  refine ⟨1 - (n : ℝ) / (2 : ℝ) ^ m, (n : ℝ) / (2 : ℝ) ^ m, sub_nonneg.mpr hle, by positivity,
    by ring, ?_⟩
  rw [dyadicSegmentPt_def]; module

/-! ### 2. Isosceles base angles and the Half-Scales Lemma -/

/-- Base-angle bound constant $C_1 = 2 C_0 + 2 C_0^2$ for half-scale isosceles triangles. -/
def halfScalesAngleConst (C₀ : ℝ) : ℝ := 2 * C₀ + 2 * C₀ ^ 2
/-- Unfolding identity for `halfScalesAngleConst`. -/
theorem halfScalesAngleConst_def (C₀ : ℝ) : halfScalesAngleConst C₀ = 2 * C₀ + 2 * C₀ ^ 2 := by
  rfl
/-- `halfScalesAngleConst C₀` is positive whenever $C_0 > 0$. -/
theorem halfScalesAngleConst_pos (hC₀ : 0 < C₀) : 0 < halfScalesAngleConst C₀ := by
  rw [halfScalesAngleConst_def]; positivity

private lemma isosceles_base_angle_left (hiso : dist p z = dist q z) (hpq : p ≠ q) (hzp : z ≠ p) :
    InnerProductGeometry.angle (z - p) (q - p) = lineAngle (lineThrough p q) (lineThrough p z) := by
  have hnorm_eq : ‖z - q‖ = ‖z - p‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z q, dist_comm z p, hiso]
  have hinner : ⟪z - p, q - p⟫ = ‖q - p‖ ^ 2 / 2 := by
    have hsq : ‖z - q‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, q - p⟫ + ‖q - p‖ ^ 2 := by
      rw [show z - q = (z - p) - (q - p) by abel, norm_sub_pow_two_real]
    rw [hnorm_eq] at hsq; linarith
  have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle (z - p) (q - p)) := by
    rw [InnerProductGeometry.cos_angle, hinner]
    have hqp : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
    have hzp' : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
    positivity
  have hlt : InnerProductGeometry.angle (z - p) (q - p) < Real.pi / 2 := by
    by_contra hge
    have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hge)
      (by linarith [InnerProductGeometry.angle_le_pi (z - p) (q - p), Real.pi_pos])
    linarith
  rw [lineAngle_lineThrough hpq.symm hzp, InnerProductGeometry.angle_comm (q - p) (z - p),
    min_eq_left (by linarith)]

/-- In an isosceles triangle with `dist p z = dist q z`, both base angles equal the
corresponding unoriented line angles. -/
theorem isosceles_base_angle_eq_lineAngle (hiso : dist p z = dist q z) (hpq : p ≠ q)
    (hzp : z ≠ p) (hzq : z ≠ q) :
    InnerProductGeometry.angle (z - p) (q - p) = lineAngle (lineThrough p q) (lineThrough p z) ∧
      InnerProductGeometry.angle (z - q) (p - q) =
        lineAngle (lineThrough p q) (lineThrough z q) := by
  refine ⟨isosceles_base_angle_left hiso hpq hzp, ?_⟩
  rw [lineThrough_comm p q, lineThrough_comm z q]
  exact isosceles_base_angle_left hiso.symm hpq.symm hzq

private lemma mul_cos_le_sin {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi / 2) :
    θ * Real.cos θ ≤ Real.sin θ := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sin t) t := fun t ↦
    ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))).congr_deriv
      (by ring)
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hderiv t).deriv]; have ht' := interior_subset ht
        exact mul_nonneg ht'.1 (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2]))
  have h0 : f 0 ≤ f θ := hmono ⟨le_rfl, by positivity⟩ ⟨h₀, h₁⟩ h₀
  dsimp [f] at h0; simp only [Real.sin_zero, zero_mul, sub_zero] at h0; linarith

private lemma norm_sq_linearComb_orthonormal {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪u, v⟫ = 0) (c₁ c₂ : ℝ) : ‖c₁ • u + c₂ • v‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
  rw [norm_add_pow_two_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]; ring

private lemma inner_linearComb_orthonormal {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪u, v⟫ = 0) (a₁ a₂ b₁ b₂ : ℝ) :
    ⟪a₁ • u + a₂ • v, b₁ • u + b₂ • v⟫ = a₁ * b₁ + a₂ * b₂ := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, horth]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, huu, hvv, horth, hvu]; ring

private lemma circlePt_pm_pi_div_three (x₀ : Plane) (s₀ θy : ℝ) :
    let ep : Plane := complexPlaneEquiv (Complex.I * (Circle.exp θy : ℂ))
    let m : Plane := dyadicSegmentPt x₀ (circlePt x₀ s₀ θy) 1 1
    circlePt x₀ s₀ (θy + Real.pi / 3) = m + ((√3 / 2) * s₀) • ep ∧
      circlePt x₀ s₀ (θy - Real.pi / 3) = m - ((√3 / 2) * s₀) • ep := by
  intro ep m; let e : Plane := complexPlaneEquiv (Circle.exp θy : ℂ)
  have hm : m = x₀ + (s₀ / 2) • e := by
    dsimp only [m, e]; rw [dyadicSegmentPt_def, circlePt_def, add_sub_cancel_left, smul_smul]
    congr 2; norm_num; ring
  have hexp_p : (Circle.exp (θy + Real.pi / 3) : ℂ) =
      (1 / 2 : ℝ) • (Circle.exp θy : ℂ) + (√3 / 2 : ℝ) • (Complex.I * (Circle.exp θy : ℂ)) := by
    rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_mul_I (↑(Real.pi / 3)), ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; simp only [Complex.real_smul]; ring
  have hexp_m : (Circle.exp (θy - Real.pi / 3) : ℂ) =
      (1 / 2 : ℝ) • (Circle.exp θy : ℂ) - (√3 / 2 : ℝ) • (Complex.I * (Circle.exp θy : ℂ)) := by
    rw [Circle.coe_exp, Circle.coe_exp, sub_eq_add_neg, Complex.ofReal_add, add_mul,
      Complex.exp_add, Complex.exp_mul_I (↑(-(Real.pi / 3))), ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; simp only [Complex.real_smul, Complex.ofReal_neg]; ring
  have h1 : s₀ * (1 / 2) = s₀ / 2 := by ring
  have h2 : s₀ * (√3 / 2) = √3 / 2 * s₀ := by ring
  constructor
  · rw [circlePt_def, hexp_p, map_add, map_smul, map_smul, hm]
    change x₀ + s₀ • ((1 / 2 : ℝ) • e + (√3 / 2 : ℝ) • ep) = _
    rw [smul_add, smul_smul, smul_smul, h1, h2, add_assoc]
  · rw [circlePt_def, hexp_m, map_sub, map_smul, map_smul, hm]
    change x₀ + s₀ • ((1 / 2 : ℝ) • e - (√3 / 2 : ℝ) • ep) = _
    rw [smul_sub, smul_smul, smul_smul, h1, h2, add_sub_assoc]

private lemma exists_bisector_frontier_pt (hΩ : IsPlanarJordanDomain Ω) (hs₀ : 0 < s₀)
    {c : ℝ} (hε : carlesonEpsilon Ω x₀ s₀ ≤ c) (hc : 2 * c < Real.pi / 3)
    (hy : y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω) :
    ∃ θy : ℝ, circlePt x₀ s₀ θy = y ∧
      ∃ z₁ ∈ frontier Ω, ∃ h : ℝ, |h| < (√3 / 2) * s₀ ∧
        z₁ = dyadicSegmentPt x₀ y 1 1 +
          h • complexPlaneEquiv (Complex.I * (Circle.exp θy : ℂ)) := by
  obtain ⟨a₁, b₁, a₂, b₂, _, hb₁a₂, _, hb₂_hi, hlen₁, hlen₂, hI₁, hI₂⟩ :=
    exists_complementary_domain_arcs hΩ hs₀ hε (by linarith [Real.pi_pos]) ⟨y, hy⟩
  obtain ⟨θy, hθy_eq, hθy_gap⟩ := mem_gap_of_frontier hΩ hs₀ hb₂_hi hI₁ hI₂ hy
  let a := circlePt x₀ s₀ (θy + Real.pi / 3)
  let b := circlePt x₀ s₀ (θy - Real.pi / 3)
  have hab_sides : (a ∈ exteriorDomain Ω ∧ b ∈ Ω) ∨ (a ∈ Ω ∧ b ∈ exteriorDomain Ω) := by
    rcases hθy_gap with h1 | h2
    · exact Or.inl ⟨hI₂ ⟨θy + Real.pi / 3,
        ⟨by linarith [h1.1, hlen₁, hlen₂, hb₂_hi], by linarith [h1.2, hlen₂, Real.pi_pos]⟩, rfl⟩,
        hI₁ ⟨θy - Real.pi / 3,
        ⟨by linarith [h1.1, hlen₁, Real.pi_pos], by linarith [h1.2, hlen₁, hlen₂, hb₂_hi]⟩, rfl⟩⟩
    · refine Or.inr ⟨hI₁ ⟨θy + Real.pi / 3 - 2 * Real.pi,
        ⟨by linarith [h2.1, hlen₁, hlen₂, hb₁a₂], by linarith [h2.2, hlen₁, Real.pi_pos]⟩, ?_⟩,
        hI₂ ⟨θy - Real.pi / 3,
        ⟨by linarith [h2.1, hlen₂, Real.pi_pos], by linarith [h2.2, hlen₁, hlen₂, hb₁a₂]⟩, rfl⟩⟩
      simpa [sub_add_cancel] using (circlePt_add_two_pi x₀ s₀ (θy + Real.pi / 3 - 2 * Real.pi)).symm
  have hseg : (segment ℝ a b ∩ frontier Ω).Nonempty := hab_sides.elim
    (fun ⟨ha, hb⟩ ↦ by rw [segment_symm]; exact hΩ.segment_inter_frontier_nonempty hb ha)
    fun ⟨ha, hb⟩ ↦ hΩ.segment_inter_frontier_nonempty ha hb
  have ha_notF : a ∉ frontier Ω := hab_sides.elim
    (fun ⟨ha, _⟩ hf ↦ disjoint_left.mp (disjoint_frontier_exteriorDomain Ω) hf ha)
    fun ⟨ha, _⟩ hf ↦ disjoint_left.mp hΩ.disjoint_frontier ha hf
  have hb_notF : b ∉ frontier Ω := hab_sides.elim
    (fun ⟨_, hb⟩ hf ↦ disjoint_left.mp hΩ.disjoint_frontier hb hf)
    fun ⟨_, hb⟩ hf ↦ disjoint_left.mp (disjoint_frontier_exteriorDomain Ω) hf hb
  obtain ⟨z₁, ⟨c₁, c₂, hc₁, hc₂, hc_sum, hz₁_comb⟩, hz₁_F⟩ := hseg
  have habs_lt : |c₁ - c₂| < 1 := by
    refine (abs_le.mpr ⟨by linarith, by linarith⟩).lt_of_ne fun heq ↦ ?_
    rcases (abs_eq zero_le_one).mp heq with hpos | hneg
    · rw [show c₁ = 1 by linarith, show c₂ = 0 by linarith, one_smul, zero_smul, add_zero]
        at hz₁_comb
      exact ha_notF (hz₁_comb ▸ hz₁_F)
    · rw [show c₁ = 0 by linarith, show c₂ = 1 by linarith, zero_smul, one_smul, zero_add]
        at hz₁_comb
      exact hb_notF (hz₁_comb ▸ hz₁_F)
  obtain ⟨ha_eq, hb_eq⟩ := circlePt_pm_pi_div_three x₀ s₀ θy
  rw [hθy_eq] at ha_eq hb_eq
  let ep := complexPlaneEquiv (Complex.I * (Circle.exp θy : ℂ))
  refine ⟨θy, hθy_eq, z₁, hz₁_F, (c₁ - c₂) * ((√3 / 2) * s₀), ?_, ?_⟩
  · have hpos : 0 < (√3 / 2) * s₀ := by positivity
    rw [abs_mul, abs_of_pos hpos]; nlinarith
  · rw [← hz₁_comb]; dsimp only [a, b]; rw [ha_eq, hb_eq]
    calc c₁ • (dyadicSegmentPt x₀ y 1 1 + (√3 / 2 * s₀) • ep) +
          c₂ • (dyadicSegmentPt x₀ y 1 1 - (√3 / 2 * s₀) • ep)
        = (c₁ + c₂) • dyadicSegmentPt x₀ y 1 1 + ((c₁ - c₂) * (√3 / 2 * s₀)) • ep := by module
      _ = dyadicSegmentPt x₀ y 1 1 + ((c₁ - c₂) * (√3 / 2 * s₀)) • ep := by rw [hc_sum, one_smul]

private lemma sin_eq_of_cos_eq_div {θ a b s : ℝ} (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (ha : 0 ≤ a) (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + b ^ 2) (hcos : Real.cos θ = b / s) :
    Real.sin θ = a / s := by
  have hsin_sq : (Real.sin θ) ^ 2 = (a / s) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [hcos] at hsc
    have hne : s ^ 2 ≠ 0 := by positivity
    field_simp at hsc ⊢
    nlinarith only [hsc, hsq]
  exact (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ hθπ) (by positivity)).mp hsin_sq

private lemma bisector_height_lt (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx₀ : x₀ ∈ frontier Ω) (hyF : y ∈ frontier Ω) (hs₀ : 0 < s₀) (hs₀_r₀ : s₀ ≤ r₀)
    (hs₀_one : s₀ ≤ 1) (hs₀_pi : 2 * C₀ * s₀ ^ α < Real.pi / 3)
    {z₁ e ep : Plane} {h s₁ : ℝ} (hz₁_F : z₁ ∈ frontier Ω)
    (he_norm : ‖e‖ = 1) (hep_norm : ‖ep‖ = 1) (he_orth : ⟪e, ep⟫ = 0)
    (hz₁_x₀ : z₁ - x₀ = (s₀ / 2) • e + h • ep) (hz₁_y : z₁ - y = (-(s₀ / 2)) • e + h • ep)
    (hs₁_eq : s₁ = dist z₁ x₀) (hiso : dist z₁ x₀ = dist z₁ y)
    (hs₁_sq : s₁ ^ 2 = (s₀ / 2) ^ 2 + |h| ^ 2) (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < s₀) :
    |h| < C₀ * s₀ ^ (α / 2 + 1) := by
  by_contra hge
  set d : ℝ := |h|
  have hd_ge : C₀ * s₀ ^ (α / 2 + 1) ≤ d := not_lt.mp hge
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_ge
  set γ : ℝ := InnerProductGeometry.angle (x₀ - z₁) (y - z₁) / 2
  have hγ_nn : 0 ≤ γ := by
    dsimp [γ]; linarith [InnerProductGeometry.angle_nonneg (x₀ - z₁) (y - z₁)]
  have hγ_le : γ ≤ Real.pi / 2 := by
    dsimp [γ]; linarith [InnerProductGeometry.angle_le_pi (x₀ - z₁) (y - z₁)]
  have hcos_2γ : Real.cos (2 * γ) = (d ^ 2 - (s₀ / 2) ^ 2) / s₁ ^ 2 := by
    have hx_sub : x₀ - z₁ = (-(s₀ / 2)) • e + (-h) • ep := by
      rw [show x₀ - z₁ = -(z₁ - x₀) by abel, hz₁_x₀]; module
    have hy_sub : y - z₁ = (s₀ / 2) • e + (-h) • ep := by
      rw [show y - z₁ = -(z₁ - y) by abel, hz₁_y]; module
    have hn1 : ‖x₀ - z₁‖ = s₁ := by rw [← dist_eq_norm, dist_comm, hs₁_eq]
    have hn2 : ‖y - z₁‖ = s₁ := by rw [← dist_eq_norm, dist_comm, ← hiso, hs₁_eq]
    rw [show 2 * γ = InnerProductGeometry.angle (x₀ - z₁) (y - z₁) by dsimp [γ]; ring,
      InnerProductGeometry.cos_angle, hn1, hn2, hx_sub, hy_sub,
      inner_linearComb_orthonormal he_norm hep_norm he_orth,
      show (-h) * (-h) = d ^ 2 by rw [neg_mul_neg, ← sq, sq_abs]]; ring
  have hcos_γ : Real.cos γ = d / s₁ := by
    have hsq : (Real.cos γ) ^ 2 = (d / s₁) ^ 2 := by
      have h2 := Real.cos_two_mul γ; rw [hcos_2γ] at h2
      have hne : s₁ ^ 2 ≠ 0 := by positivity
      field_simp at h2 ⊢; nlinarith only [h2, hs₁_sq]
    exact (sq_eq_sq₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγ_le⟩)
      (by positivity)).mp hsq
  have hsin_γ : Real.sin γ = (s₀ / 2) / s₁ :=
    sin_eq_of_cos_eq_div hγ_nn (by linarith [Real.pi_pos]) (by positivity) hs₁_pos hs₁_sq hcos_γ
  have hγ_gt_pi6 : Real.pi / 6 < γ :=
    (Real.strictMonoOn_sin.lt_iff_lt
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hγ_le⟩).mp <| by
      rw [Real.sin_pi_div_six, hsin_γ, div_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
  have hcos_gt : C₀ * s₀ ^ (α / 2) < Real.cos γ := by
    rw [hcos_γ, lt_div_iff₀ hs₁_pos]
    have hpow : s₀ ^ (α / 2 + 1) = s₀ ^ (α / 2) * s₀ := by rw [Real.rpow_add hs₀, Real.rpow_one]
    have hpos : 0 < C₀ * s₀ ^ (α / 2) := by positivity
    rw [hpow] at hd_ge; nlinarith only [hd_ge, hs₁_lt, hpos]
  have hγ_lt_pi2 : γ < Real.pi / 2 := hγ_le.lt_of_ne fun heq ↦ by
    rw [heq, Real.cos_pi_div_two] at hcos_γ; linarith [div_pos hd_pos hs₁_pos]
  have hsin_diff : Real.cos γ < Real.pi / 2 - γ := by
    rw [← Real.sin_pi_div_two_sub]; exact Real.sin_lt (by linarith)
  have hs₁_rpow_lt : s₁ ^ α < s₀ ^ (α / 2) :=
    (Real.rpow_lt_rpow_of_exponent_gt hs₁_pos (hs₁_lt.trans_le hs₀_one) (by linarith)).trans
      (Real.rpow_lt_rpow hs₁_pos.le hs₁_lt (by linarith))
  have h2γ_lt : 2 * γ < Real.pi - C₀ * s₁ ^ α := by
    linarith [hcos_gt, hsin_diff, mul_lt_mul_of_pos_left hs₁_rpow_lt hC₀]
  have h2γ_gt : 2 * C₀ * s₁ ^ α < 2 * γ := by
    have hrpow : s₁ ^ α < s₀ ^ α := Real.rpow_lt_rpow hs₁_pos.le hs₁_lt hα₀
    linarith [mul_lt_mul_of_pos_left hrpow (by positivity : (0 : ℝ) < 2 * C₀), hs₀_pi, hγ_gt_pi6]
  have htrap := trapped_boundary hΩ hε hz₁_F hs₁_pos (hs₁_lt.le.trans hs₀_r₀)
    ⟨mem_sphere.mpr (by rw [dist_comm, hs₁_eq]), hx₀⟩
    ⟨mem_sphere.mpr (by rw [dist_comm, ← hiso, hs₁_eq]), hyF⟩
  have hx₀_ne : x₀ ≠ z₁ := fun heq ↦ by linarith [show s₁ = 0 by simp [hs₁_eq, heq]]
  have hy_ne : y ≠ z₁ := fun heq ↦ by linarith [show s₁ = 0 by rw [hs₁_eq, hiso, heq, dist_self]]
  have hmeas : (μH[1] (shortestCircleArc z₁ s₁ x₀ y)).toReal = s₁ * (2 * γ) := by
    rw [toReal_hausdorffMeasure_shortestCircleArc hs₁_pos.le hx₀_ne hy_ne]; dsimp [γ]; ring
  rw [hmeas, show s₁ ^ (α + 1) = s₁ ^ α * s₁ by rw [Real.rpow_add hs₁_pos, Real.rpow_one]] at htrap
  rcases htrap with ⟨_, hhi⟩ | ⟨hlo, _⟩
  · exact (mul_lt_mul_of_pos_left h2γ_gt hs₁_pos).not_ge (by linarith)
  · exact (mul_lt_mul_of_pos_left h2γ_lt hs₁_pos).not_ge (by linarith)

private lemma bisector_base_angle_bounds (hC₀ : 0 < C₀) (hs₀ : 0 < s₀)
    {z₁ e ep : Plane} {h s₁ : ℝ}
    (he_norm : ‖e‖ = 1) (hep_norm : ‖ep‖ = 1) (he_orth : ⟪e, ep⟫ = 0)
    (hy_vec : y = x₀ + s₀ • e)
    (hz₁_x₀ : z₁ - x₀ = (s₀ / 2) • e + h • ep) (hz₁_y : z₁ - y = (-(s₀ / 2)) • e + h • ep)
    (hs₁_eq : s₁ = dist z₁ x₀) (hiso : dist z₁ x₀ = dist z₁ y)
    (hs₁_sq : s₁ ^ 2 = (s₀ / 2) ^ 2 + |h| ^ 2) (hs₁_pos : 0 < s₁)
    (hd_lt : |h| < C₀ * s₀ ^ (α / 2 + 1)) :
    lineAngle (lineThrough x₀ y) (lineThrough x₀ z₁) =
        lineAngle (lineThrough x₀ y) (lineThrough z₁ y) ∧
      lineAngle (lineThrough x₀ y) (lineThrough x₀ z₁) <
        halfScalesAngleConst C₀ * s₀ ^ (α / 2) := by
  have hny : ‖y - x₀‖ = s₀ := by
    rw [hy_vec, add_sub_cancel_left, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos hs₀]
  have hxy_ne : x₀ ≠ y := fun heq ↦ by rw [heq, sub_self, norm_zero] at hny; linarith
  have hz₁_x₀_ne : z₁ ≠ x₀ := fun heq ↦ by linarith [show s₁ = 0 by simp [hs₁_eq, heq]]
  have hz₁_y_ne : z₁ ≠ y := fun heq ↦ by linarith [show s₁ = 0 by rw [hs₁_eq, hiso, heq, dist_self]]
  obtain ⟨hangL, hangR⟩ := isosceles_base_angle_eq_lineAngle
    (by rw [dist_comm x₀ z₁, dist_comm y z₁, hiso]) hxy_ne hz₁_x₀_ne hz₁_y_ne
  have hcos_L : Real.cos (InnerProductGeometry.angle (z₁ - x₀) (y - x₀)) = (s₀ / 2) / s₁ := by
    rw [InnerProductGeometry.cos_angle, hny, ← dist_eq_norm, ← hs₁_eq, hz₁_x₀,
      show y - x₀ = s₀ • e + (0 : ℝ) • ep by rw [hy_vec]; module,
      inner_linearComb_orthonormal he_norm hep_norm he_orth]; field_simp; ring
  have hcos_R : Real.cos (InnerProductGeometry.angle (z₁ - y) (x₀ - y)) = (s₀ / 2) / s₁ := by
    rw [InnerProductGeometry.cos_angle, show ‖x₀ - y‖ = s₀ by rw [← norm_neg, neg_sub, hny],
      ← dist_eq_norm, ← hiso, ← hs₁_eq, hz₁_y,
      show x₀ - y = (-s₀) • e + (0 : ℝ) • ep by rw [hy_vec]; module,
      inner_linearComb_orthonormal he_norm hep_norm he_orth]; field_simp; ring
  have hang_eq : lineAngle (lineThrough x₀ y) (lineThrough x₀ z₁) =
      lineAngle (lineThrough x₀ y) (lineThrough z₁ y) := by
    rw [← hangL, ← hangR]
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      (hcos_L.trans hcos_R.symm)
  set θ : ℝ := InnerProductGeometry.angle (z₁ - x₀) (y - x₀)
  have hθ_nn : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hθ_le : θ ≤ Real.pi / 2 := by
    by_contra hgt
    have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.mp hgt).le
      (by linarith [InnerProductGeometry.angle_le_pi (z₁ - x₀) (y - x₀), Real.pi_pos])
    linarith [hcos_L, div_pos (half_pos hs₀) hs₁_pos]
  have hsin_θ : Real.sin θ = |h| / s₁ := sin_eq_of_cos_eq_div hθ_nn (by linarith [Real.pi_pos])
    (abs_nonneg h) hs₁_pos (by linarith [hs₁_sq]) hcos_L
  have hθ_s₀ : θ * (s₀ / 2) ≤ |h| := by
    have hle := mul_cos_le_sin hθ_nn hθ_le; rw [hcos_L, hsin_θ] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hs₁_pos.le
    rwa [mul_div_assoc', div_mul_cancel₀ _ hs₁_pos.ne', div_mul_cancel₀ _ hs₁_pos.ne'] at hmul
  have hθ_lt : θ < 2 * C₀ * s₀ ^ (α / 2) := by
    rw [show s₀ ^ (α / 2 + 1) = s₀ ^ (α / 2) * s₀ by rw [Real.rpow_add hs₀, Real.rpow_one]] at hd_lt
    nlinarith only [hθ_s₀, hd_lt, hs₀]
  refine ⟨hang_eq, ?_⟩
  rw [← hangL, halfScalesAngleConst_def]
  linarith [show (0 : ℝ) < 2 * C₀ ^ 2 * s₀ ^ (α / 2) by positivity]

/-- At a single scale $0 < s_0 \le \min(r_0, 1)$ with $2 C_0 s_0^\alpha < \pi / 3$, any boundary
chord $[x_0, y]$ ($y \in \partial B(x_0, s_0) \cap \partial\Omega$) admits an isosceles boundary
apex $z_1 \in \partial\Omega$ within $C_0 s_0^{\alpha/2 + 1}$ of the midpoint of $[x_0, y]$, with
equal side lengths $s_1 \in [s_0 / 2, s_0)$ satisfying $|s_1 - s_0 / 2| < C_0^2 s_0^{\alpha + 1}$
and equal base angles bounded by `halfScalesAngleConst C₀ * s₀ ^ (α / 2)`. -/
theorem half_scales_at (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx₀ : x₀ ∈ frontier Ω) (hs₀ : 0 < s₀) (hs₀_r₀ : s₀ ≤ r₀) (hs₀_one : s₀ ≤ 1)
    (hs₀_pi : 2 * C₀ * s₀ ^ α < Real.pi / 3) (hy : y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω) :
    ∃ z₁ ∈ frontier Ω,
      dist (dyadicSegmentPt x₀ y 1 1) z₁ < C₀ * s₀ ^ (α / 2 + 1) ∧
      dist z₁ x₀ = dist z₁ y ∧ s₀ / 2 ≤ dist z₁ x₀ ∧ dist z₁ x₀ < s₀ ∧
      |dist z₁ x₀ - s₀ / 2| < C₀ ^ 2 * s₀ ^ (α + 1) ∧
      lineAngle (lineThrough x₀ y) (lineThrough x₀ z₁) =
        lineAngle (lineThrough x₀ y) (lineThrough z₁ y) ∧
      lineAngle (lineThrough x₀ y) (lineThrough x₀ z₁) <
        halfScalesAngleConst C₀ * s₀ ^ (α / 2) ∧
      lineAngle (lineThrough x₀ y) (lineThrough z₁ y) <
        halfScalesAngleConst C₀ * s₀ ^ (α / 2) := by
  obtain ⟨θy, hθy_eq, z₁, hz₁_F, h, hh_lt, hz₁_eq⟩ :=
    exists_bisector_frontier_pt hΩ hs₀ (hε x₀ hx₀ s₀ hs₀ hs₀_r₀) (by linarith) hy
  let e : Plane := complexPlaneEquiv (Circle.exp θy : ℂ)
  let ep : Plane := complexPlaneEquiv (Complex.I * (Circle.exp θy : ℂ))
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [LinearIsometryEquiv.norm_map, Complex.norm_exp_ofReal_mul_I]
  have hep_norm : ‖ep‖ = 1 := by
    dsimp [ep]; rw [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have he_orth : ⟪e, ep⟫ = 0 := by
    dsimp [e, ep]; rw [LinearIsometryEquiv.inner_map_map]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]; ring
  have hy_vec : y = x₀ + s₀ • e := by rw [← hθy_eq, circlePt_def]
  have hm_vec : dyadicSegmentPt x₀ y 1 1 = x₀ + (s₀ / 2) • e := by
    rw [dyadicSegmentPt_def, hy_vec, add_sub_cancel_left, smul_smul]; congr 2; norm_num; ring
  have hz₁_x₀ : z₁ - x₀ = (s₀ / 2) • e + h • ep := by rw [hz₁_eq, hm_vec]; module
  have hz₁_y : z₁ - y = (-(s₀ / 2)) • e + h • ep := by rw [hz₁_eq, hm_vec, hy_vec]; module
  set s₁ : ℝ := dist z₁ x₀
  have hd_eq : dist (dyadicSegmentPt x₀ y 1 1) z₁ = |h| := by
    rw [hz₁_eq, dist_eq_norm, show dyadicSegmentPt x₀ y 1 1 - (dyadicSegmentPt x₀ y 1 1 + h • ep) =
      -(h • ep) by abel, norm_neg, norm_smul, hep_norm, mul_one, Real.norm_eq_abs]
  have hs₁_sq : s₁ ^ 2 = (s₀ / 2) ^ 2 + |h| ^ 2 := by
    rw [show s₁ = ‖z₁ - x₀‖ from dist_eq_norm z₁ x₀, hz₁_x₀,
      norm_sq_linearComb_orthonormal he_norm hep_norm he_orth, sq_abs]
  have hiso : dist z₁ x₀ = dist z₁ y := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm z₁ x₀, dist_eq_norm z₁ y, hz₁_x₀, hz₁_y,
      norm_sq_linearComb_orthonormal he_norm hep_norm he_orth,
      norm_sq_linearComb_orthonormal he_norm hep_norm he_orth]; ring
  have hs₁_lo : s₀ / 2 ≤ s₁ := by
    rw [← sq_le_sq₀ (by positivity) dist_nonneg, hs₁_sq]; nlinarith only [sq_nonneg |h|]
  have hs₁_pos : 0 < s₁ := by linarith
  have hs₁_lt : s₁ < s₀ := by
    have hd_sq : |h| ^ 2 < 3 / 4 * s₀ ^ 2 :=
      calc |h| ^ 2 < ((√3 / 2) * s₀) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg h]) hh_lt
        _ = (√3) ^ 2 / 4 * s₀ ^ 2 := by ring
        _ = 3 / 4 * s₀ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    rw [← sq_lt_sq₀ dist_nonneg hs₀.le, hs₁_sq]; linarith
  have hd_lt : |h| < C₀ * s₀ ^ (α / 2 + 1) :=
    bisector_height_lt hΩ hα₀ hC₀ hε hx₀ hy.2 hs₀ hs₀_r₀ hs₀_one hs₀_pi hz₁_F he_norm hep_norm
      he_orth hz₁_x₀ hz₁_y rfl hiso hs₁_sq hs₁_pos hs₁_lt
  have hrad_diff : |s₁ - s₀ / 2| < C₀ ^ 2 * s₀ ^ (α + 1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs₁_lo)]
    have hpow : (s₀ ^ (α / 2 + 1)) ^ 2 = s₀ ^ (α + 1) * s₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs₀.le,
        show (α / 2 + 1) * (2 : ℕ) = (α + 1) + 1 by push_cast; ring,
        Real.rpow_add hs₀, Real.rpow_one]
    have hsq_bound : |h| ^ 2 < C₀ ^ 2 * s₀ ^ (α + 1) * s₀ :=
      calc |h| ^ 2 < (C₀ * s₀ ^ (α / 2 + 1)) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg h]) hd_lt
        _ = C₀ ^ 2 * (s₀ ^ (α / 2 + 1)) ^ 2 := by ring
        _ = C₀ ^ 2 * s₀ ^ (α + 1) * s₀ := by rw [hpow]; ring
    nlinarith only [hs₁_sq, hsq_bound, hs₁_lo, hs₀]
  obtain ⟨hang_eq, hang_lt⟩ := bisector_base_angle_bounds hC₀ hs₀ he_norm hep_norm he_orth hy_vec
    hz₁_x₀ hz₁_y rfl hiso hs₁_sq hs₁_pos hd_lt
  exact ⟨z₁, hz₁_F, hd_eq ▸ hd_lt, hiso, hs₁_lo, hs₁_lt, hrad_diff, hang_eq, hang_lt,
    hang_eq ▸ hang_lt⟩

private lemma rpow_le_of_le_rpow_inv {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (hα : 0 < α)
    (hle : t ≤ b ^ (1 / α)) : t ^ α ≤ b :=
  calc t ^ α ≤ (b ^ (1 / α)) ^ α := Real.rpow_le_rpow ht.le hle hα.le
    _ = b := by rw [← Real.rpow_mul hb.le, one_div_mul_cancel hα.ne', Real.rpow_one]

private lemma two_mul_rpow_lt_pi_div_three (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hs₀ : 0 < s₀)
    (hle : s₀ ≤ (Real.pi / (12 * C₀)) ^ (1 / α)) : 2 * C₀ * s₀ ^ α < Real.pi / 3 := by
  have hrpow := rpow_le_of_le_rpow_inv hs₀ (by positivity) hα₀ hle
  have hmul : 2 * C₀ * s₀ ^ α ≤ Real.pi / 6 :=
    (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by field_simp; ring)
  linarith [Real.pi_pos]

/-- Under Hölder decay $\varepsilon(x, r) \le C_0 r^\alpha$ ($\alpha > 0$), there exists a
threshold scale $\rho_0 \in (0, r_0]$ such that every boundary chord $[x_0, y]$ of length
$0 < s_0 \le \rho_0$ admits an isosceles boundary apex $z_1 \in \partial\Omega$ within
$C_0 s_0^{\alpha/2 + 1}$ of its midpoint, with side length $s_1 \in [s_0 / 2, s_0)$ within
$C_0^2 s_0^{\alpha + 1}$ of $s_0 / 2$ and base angles bounded by
`halfScalesAngleConst C₀ * s₀ ^ (α / 2)`. -/
theorem half_scales (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    ∃ ρ₀ > 0, ρ₀ ≤ r₀ ∧ ∀ x₀ ∈ frontier Ω, ∀ s₀, 0 < s₀ → s₀ ≤ ρ₀ →
      ∀ y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω,
        ∃ z₁ ∈ frontier Ω,
          dist (dyadicSegmentPt x₀ y 1 1) z₁ < C₀ * s₀ ^ (α / 2 + 1) ∧
          dist z₁ x₀ = dist z₁ y ∧ s₀ / 2 ≤ dist z₁ x₀ ∧ dist z₁ x₀ < s₀ ∧
          |dist z₁ x₀ - s₀ / 2| < C₀ ^ 2 * s₀ ^ (α + 1) ∧
          lineAngle (lineThrough x₀ y) (lineThrough x₀ z₁) =
            lineAngle (lineThrough x₀ y) (lineThrough z₁ y) ∧
          lineAngle (lineThrough x₀ y) (lineThrough x₀ z₁) <
            halfScalesAngleConst C₀ * s₀ ^ (α / 2) ∧
          lineAngle (lineThrough x₀ y) (lineThrough z₁ y) <
            halfScalesAngleConst C₀ * s₀ ^ (α / 2) := by
  let ρ₀ : ℝ := min r₀ (min 1 ((Real.pi / (12 * C₀)) ^ (1 / α)))
  refine ⟨ρ₀, lt_min hr₀ (lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)),
    min_le_left _ _, fun x₀ hx₀ s₀ hs₀ hs₀_le y hy ↦
    half_scales_at hΩ hα₀ hC₀ hε hx₀ hs₀ (hs₀_le.trans (min_le_left _ _))
      (hs₀_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (two_mul_rpow_lt_pi_div_three hα₀ hC₀ hs₀
        (hs₀_le.trans ((min_le_right _ _).trans (min_le_right _ _)))) hy⟩

/-- Distance from the midpoint of $[x_0, y]$ to $\partial\Omega \cap B(x_0, s_0)$ is at most
$C_0 s_0^{\alpha/2 + 1}$. -/
theorem half_scales_infDist_le (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx₀ : x₀ ∈ frontier Ω) (hs₀ : 0 < s₀) (hs₀_r₀ : s₀ ≤ r₀) (hs₀_one : s₀ ≤ 1)
    (hs₀_pi : 2 * C₀ * s₀ ^ α < Real.pi / 3) (hy : y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω) :
    Metric.infDist (dyadicSegmentPt x₀ y 1 1) (frontier Ω ∩ Metric.ball x₀ s₀) ≤
      C₀ * s₀ ^ (α / 2 + 1) := by
  obtain ⟨z₁, hz₁_F, hdist, _, _, hz₁_lt, _, _, _, _⟩ :=
    half_scales_at hΩ hα₀ hC₀ hε hx₀ hs₀ hs₀_r₀ hs₀_one hs₀_pi hy
  exact (Metric.infDist_le_dist_of_mem (s := frontier Ω ∩ Metric.ball x₀ s₀)
    ⟨hz₁_F, mem_ball.mpr hz₁_lt⟩).trans hdist.le

/-- Two-sided leg-length bounds $s_0 / 2 \le \mathrm{dist}(z_1, x_0) \le s_0 / 2 +
C_0^2 s_0^{\alpha + 1}$ for an isosceles vertex $z_1$ equidistant from $x_0$ and
$y \in \partial B(x_0, s_0)$ satisfying
$|\mathrm{dist}(z_1, x_0) - s_0 / 2| \le C_0^2 s_0^{\alpha + 1}$. -/
theorem half_scales_radius_bounds {z₁ : Plane} (hy : y ∈ Metric.sphere x₀ s₀)
    (hiso : dist z₁ x₀ = dist z₁ y) (hdiff : |dist z₁ x₀ - s₀ / 2| ≤ C₀ ^ 2 * s₀ ^ (α + 1)) :
    s₀ / 2 ≤ dist z₁ x₀ ∧ dist z₁ x₀ ≤ s₀ / 2 + C₀ ^ 2 * s₀ ^ (α + 1) := by
  have htri : s₀ ≤ dist y z₁ + dist z₁ x₀ := by
    rw [← mem_sphere.mp hy]; exact dist_triangle y z₁ x₀
  rw [dist_comm y z₁, ← hiso] at htri
  exact ⟨by linarith, by linarith [(abs_le.mp hdiff).2]⟩

/-! ### 3. Iterated isosceles triangles -/

/-- Recursive construction of iterated boundary isosceles triangles at scale $s_0$. -/
theorem exists_iterated_triangles_at (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx₀ : x₀ ∈ frontier Ω) (hs₀ : 0 < s₀) (hs₀_r₀ : s₀ ≤ r₀) (hs₀_one : s₀ ≤ 1)
    (hs₀_pi : 2 * C₀ * s₀ ^ α < Real.pi / 3) (hs₀_sq : C₀ ^ 2 * s₀ ^ α < 1 / 4)
    (hy : y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω) :
    ∃ z : ℕ → ℕ → Plane,
      z 0 0 = x₀ ∧ z 0 1 = y ∧
      (∀ k j, j ≤ 2 ^ k → z k j ∈ frontier Ω) ∧
      (∀ k j, j ≤ 2 ^ k → z (k + 1) (2 * j) = z k j) ∧
      (∀ k j, j < 2 ^ k →
        s₀ / (2 : ℝ) ^ k ≤ dist (z k j) (z k (j + 1)) ∧
        dist (z k j) (z k (j + 1)) ≤ s₀ * (3 / 4 : ℝ) ^ k) ∧
      (∀ k, 1 ≤ k → ∀ j, j < 2 ^ k → Odd j →
        dist (z k (j - 1)) (z k j) = dist (z k (j + 1)) (z k j) ∧
        |dist (z k (j - 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
          C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
        |dist (z k (j + 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
          C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
        lineAngle (lineThrough (z k (j - 1)) (z k j))
          (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) =
          lineAngle (lineThrough (z k j) (z k (j + 1)))
            (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) ∧
        lineAngle (lineThrough (z k (j - 1)) (z k j))
          (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
          halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
        lineAngle (lineThrough (z k j) (z k (j + 1)))
          (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
          halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
        ∀ m, 1 ≤ m →
          dist (z k j) (dyadicSegmentPt (z (k - 1) ((j - 1) / 2))
            (z (k - 1) ((j + 1) / 2)) m (2 ^ (m - 1))) <
            C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2 + 1)) := by
  classical
  let Inv (k : ℕ) (f : ℕ → Plane) : Prop :=
    (∀ j ≤ 2 ^ k, f j ∈ frontier Ω) ∧
    (∀ j < 2 ^ k, s₀ / (2 : ℝ) ^ k ≤ dist (f j) (f (j + 1)) ∧
      dist (f j) (f (j + 1)) ≤ s₀ * (3 / 4 : ℝ) ^ k)
  let StepProp (k : ℕ) (f g : ℕ → Plane) : Prop :=
    (∀ j ≤ 2 ^ k, g (2 * j) = f j) ∧
    (∀ j < 2 ^ (k + 1), Odd j →
      dist (g (j - 1)) (g j) = dist (g (j + 1)) (g j) ∧
      |dist (g (j - 1)) (g j) - dist (g (j - 1)) (g (j + 1)) / 2| <
        C₀ ^ 2 * dist (g (j - 1)) (g (j + 1)) ^ (α + 1) ∧
      |dist (g (j + 1)) (g j) - dist (g (j - 1)) (g (j + 1)) / 2| <
        C₀ ^ 2 * dist (g (j - 1)) (g (j + 1)) ^ (α + 1) ∧
      lineAngle (lineThrough (g (j - 1)) (g j))
        (lineThrough (f ((j - 1) / 2)) (f ((j + 1) / 2))) =
        lineAngle (lineThrough (g j) (g (j + 1)))
          (lineThrough (f ((j - 1) / 2)) (f ((j + 1) / 2))) ∧
      lineAngle (lineThrough (g (j - 1)) (g j))
        (lineThrough (f ((j - 1) / 2)) (f ((j + 1) / 2))) <
        halfScalesAngleConst C₀ * dist (g (j - 1)) (g (j + 1)) ^ (α / 2) ∧
      lineAngle (lineThrough (g j) (g (j + 1)))
        (lineThrough (f ((j - 1) / 2)) (f ((j + 1) / 2))) <
        halfScalesAngleConst C₀ * dist (g (j - 1)) (g (j + 1)) ^ (α / 2) ∧
      ∀ m, 1 ≤ m →
        dist (g j) (dyadicSegmentPt (f ((j - 1) / 2)) (f ((j + 1) / 2)) m (2 ^ (m - 1))) <
          C₀ * dist (g (j - 1)) (g (j + 1)) ^ (α / 2 + 1))
  have h0 : Inv 0 (fun j ↦ if j = 1 then y else x₀) := by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [pow_zero] at hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · simpa using hx₀
      · simpa using hy.2
    · simp only [pow_zero, Nat.lt_one_iff] at hj; subst hj
      simp only [zero_ne_one, ↓reduceIte, zero_add, pow_zero, div_one, mul_one]
      rw [dist_comm, mem_sphere.mp hy.1]; exact ⟨le_rfl, le_rfl⟩
  have hstep : ∀ k (f : ℕ → Plane), Inv k f → ∃ g : ℕ → Plane, Inv (k + 1) g ∧ StepProp k f g := by
    intro k f ⟨hf_F, hf_dist⟩
    have hseg_le : ∀ j < 2 ^ k,
        0 < dist (f (j + 1)) (f j) ∧ dist (f (j + 1)) (f j) ≤ s₀ := fun j hj ↦ by
      obtain ⟨hlo, hhi⟩ := hf_dist j hj; rw [dist_comm] at hlo hhi
      have hpow_le : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact ⟨lt_of_lt_of_le (by positivity) hlo, hhi.trans (by nlinarith only [hs₀, hpow_le])⟩
    have hhalf := fun j (hj : j < 2 ^ k) ↦ by
      obtain ⟨hs_pos, hs_le⟩ := hseg_le j hj
      have hs_pi : 2 * C₀ * dist (f (j + 1)) (f j) ^ α < Real.pi / 3 := by
        nlinarith only [Real.rpow_le_rpow hs_pos.le hs_le hα₀.le, hC₀, hs₀_pi]
      exact half_scales_at hΩ hα₀ hC₀ hε (hf_F j hj.le) hs_pos (hs_le.trans hs₀_r₀)
        (hs_le.trans hs₀_one) hs_pi ⟨mem_sphere.mpr rfl, hf_F (j + 1) (Nat.succ_le_of_lt hj)⟩
    let g : ℕ → Plane := fun i ↦
      if i % 2 = 0 then f (i / 2)
      else if hi : i / 2 < 2 ^ k then Classical.choose (hhalf (i / 2) hi)
      else x₀
    have hg_even : ∀ j ≤ 2 ^ k, g (2 * j) = f j := fun j _ ↦ by
      dsimp [g]; simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hg_odd : ∀ j (hj : j < 2 ^ k), g (2 * j + 1) = Classical.choose (hhalf j hj) :=
      fun j hj ↦ by
        have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * j + 1) / 2 = j := by omega
        simp only [g, hmod, ↓reduceIte, hdiv, hj, ↓reduceDIte]
    have hstep_dist : ∀ j (hj : j < 2 ^ k),
        s₀ / (2 : ℝ) ^ (k + 1) ≤ dist (f j) (g (2 * j + 1)) ∧
        dist (f j) (g (2 * j + 1)) ≤ s₀ * (3 / 4 : ℝ) ^ (k + 1) := fun j hj ↦ by
      rw [hg_odd j hj]
      set z₁ : Plane := Classical.choose (hhalf j hj)
      obtain ⟨_, _, _, hs_lo, _, hs_diff, _, _, _⟩ := Classical.choose_spec (hhalf j hj)
      obtain ⟨hlo, hhi⟩ := hf_dist j hj; obtain ⟨hs_pos, hs_le⟩ := hseg_le j hj
      set s : ℝ := dist (f (j + 1)) (f j); rw [dist_comm] at hlo hhi
      have hsq_lt : C₀ ^ 2 * s ^ α < 1 / 4 := by
        nlinarith only [Real.rpow_le_rpow hs_pos.le hs_le hα₀.le, sq_nonneg C₀, hs₀_sq]
      have hspow : s ^ (α + 1) = s ^ α * s := by rw [Real.rpow_add hs_pos, Real.rpow_one]
      have hup : dist z₁ (f j) ≤ s * (3 / 4 : ℝ) := by
        have h1 : dist z₁ (f j) - s / 2 < C₀ ^ 2 * s ^ (α + 1) := (abs_lt.mp hs_diff).2
        rw [hspow] at h1; nlinarith only [h1, hsq_lt, hs_pos]
      rw [dist_comm]
      exact ⟨by rw [pow_succ, ← div_div]; linarith,
        calc dist z₁ (f j) ≤ s * (3 / 4 : ℝ) := hup
          _ ≤ s₀ * (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) := by nlinarith only [hhi]
          _ = s₀ * (3 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring⟩
    refine ⟨g, ⟨?_, ?_⟩, hg_even, ?_⟩
    · intro i hi
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by omega, hg_even j (by rw [pow_succ'] at hi; omega)]
        exact hf_F j (by rw [pow_succ'] at hi; omega)
      · have hj : j < 2 ^ k := by rw [pow_succ'] at hi; omega
        rw [hg_odd j hj]; exact (Classical.choose_spec (hhalf j hj)).1
    · intro i hi
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj : j < 2 ^ k := by rw [pow_succ'] at hi; omega
        rw [show j + j = 2 * j by omega, hg_even j hj.le]; exact hstep_dist j hj
      · have hj : j < 2 ^ k := by rw [pow_succ'] at hi; omega
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
          hg_even (j + 1) (Nat.succ_le_of_lt hj), hg_odd j hj]
        have hiso := (Classical.choose_spec (hhalf j hj)).2.2.1
        rw [← hiso, dist_comm, ← hg_odd j hj]; exact hstep_dist j hj
    · intro j hj hodd
      obtain ⟨i, rfl⟩ := hodd
      have hi : i < 2 ^ k := by rw [pow_succ'] at hj; omega
      rw [show (2 * i + 1 - 1) / 2 = i by omega, show (2 * i + 1 + 1) / 2 = i + 1 by omega,
        show 2 * i + 1 - 1 = 2 * i by omega, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
        hg_even i hi.le, hg_even (i + 1) (Nat.succ_le_of_lt hi), hg_odd i hi]
      set z₁ : Plane := Classical.choose (hhalf i hi)
      obtain ⟨_, hmid, hiso, _, _, hrad, hang_eq, hangL, hangR⟩ :=
        Classical.choose_spec (hhalf i hi)
      rw [dist_comm (f i) (f (i + 1))]
      refine ⟨by rw [dist_comm (f i), dist_comm (f (i + 1)), hiso],
        by rwa [dist_comm (f i)], by rwa [dist_comm (f (i + 1)), ← hiso],
        by rw [lineAngle_comm (lineThrough (f i) z₁),
          lineAngle_comm (lineThrough z₁ (f (i + 1))), hang_eq],
        by rw [lineAngle_comm]; exact hangL, by rw [lineAngle_comm]; exact hangR,
        fun m hm ↦ by
          rw [dyadicSegmentPt_half_pow (f i) (f (i + 1)) hm, dist_comm]; exact hmid⟩
  let seq : (k : ℕ) → { f : ℕ → Plane // Inv k f } :=
    Nat.rec ⟨_, h0⟩ fun k s ↦
      ⟨Classical.choose (hstep k s.1 s.2), (Classical.choose_spec (hstep k s.1 s.2)).1⟩
  refine ⟨fun k ↦ (seq k).1, by simp [seq], by simp [seq],
    fun k j hj ↦ (seq k).2.1 j hj,
    fun k j hj ↦ (Classical.choose_spec (hstep k (seq k).1 (seq k).2)).2.1 j hj,
    fun k j hj ↦ (seq k).2.2 j hj, fun k hk j hj hodd ↦ ?_⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (Classical.choose_spec (hstep k' (seq k').1 (seq k').2)).2.2 j hj hodd

/-- Existential threshold version of `exists_iterated_triangles_at`. -/
theorem exists_iterated_triangles (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀)
    (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    ∃ ρ₀ > 0, ρ₀ ≤ r₀ ∧ ∀ x₀ ∈ frontier Ω, ∀ s₀, 0 < s₀ → s₀ ≤ ρ₀ →
      ∀ y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω,
        ∃ z : ℕ → ℕ → Plane,
          z 0 0 = x₀ ∧ z 0 1 = y ∧
          (∀ k j, j ≤ 2 ^ k → z k j ∈ frontier Ω) ∧
          (∀ k j, j ≤ 2 ^ k → z (k + 1) (2 * j) = z k j) ∧
          (∀ k j, j < 2 ^ k →
            s₀ / (2 : ℝ) ^ k ≤ dist (z k j) (z k (j + 1)) ∧
            dist (z k j) (z k (j + 1)) ≤ s₀ * (3 / 4 : ℝ) ^ k) ∧
          (∀ k, 1 ≤ k → ∀ j, j < 2 ^ k → Odd j →
            dist (z k (j - 1)) (z k j) = dist (z k (j + 1)) (z k j) ∧
            |dist (z k (j - 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
              C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
            |dist (z k (j + 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
              C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
            lineAngle (lineThrough (z k (j - 1)) (z k j))
              (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) =
              lineAngle (lineThrough (z k j) (z k (j + 1)))
                (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) ∧
            lineAngle (lineThrough (z k (j - 1)) (z k j))
              (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
              halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
            lineAngle (lineThrough (z k j) (z k (j + 1)))
              (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
              halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
            ∀ m, 1 ≤ m →
              dist (z k j) (dyadicSegmentPt (z (k - 1) ((j - 1) / 2))
                (z (k - 1) ((j + 1) / 2)) m (2 ^ (m - 1))) <
                C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2 + 1)) := by
  let ρ₀ : ℝ := min r₀ (min 1
    (min ((Real.pi / (12 * C₀)) ^ (1 / α)) ((1 / (8 * C₀ ^ 2)) ^ (1 / α))))
  have hρ₀_pos : 0 < ρ₀ := lt_min hr₀ (lt_min zero_lt_one (lt_min
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)))
  refine ⟨ρ₀, hρ₀_pos, min_le_left _ _, fun x₀ hx₀ s₀ hs₀ hs₀_le y hy ↦ ?_⟩
  have hs₀_sq : C₀ ^ 2 * s₀ ^ α < 1 / 4 := by
    have hrpow := rpow_le_of_le_rpow_inv hs₀ (by positivity) hα₀
      (hs₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hmul : C₀ ^ 2 * s₀ ^ α ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by field_simp)
    linarith
  exact exists_iterated_triangles_at hΩ hα₀ hC₀ hε hx₀ hs₀ (hs₀_le.trans (min_le_left _ _))
    (hs₀_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (two_mul_rpow_lt_pi_div_three hα₀ hC₀ hs₀
      (hs₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    hs₀_sq hy

end Papers.arxiv_2410_18422

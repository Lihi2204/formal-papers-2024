module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngwoo Kwon, Qian Qin, Guanyang Wang,
   Yuchen Wei, "A phase transition in sampling from Restricted Boltzmann Machines",
   arXiv:2410.08423, https://arxiv.org/abs/2410.08423, DOI: https://doi.org/10.1214/25-aap2265.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2410_08423.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Deterministic Dynamical System and Fixed-Point Trichotomy

Formalizes `m_c(x) = σ(c x)` (`dynMap c`) of `arXiv:2410.08423` under standard Lean axioms
(`Section 2.1` and `Appendix A`, `RBMv0.tex` lines 281–315, 932–1400, 1700):
`\label{lem:unique}`, and
`\label{eq:identity}`.
-/

public section

namespace Papers.arxiv_2410_08423

open Asymptotics ContDiff Filter Function Set
open scoped Topology

private lemma deriv_sigmoid_pos (u : ℝ) : 0 < deriv Real.sigmoid u := by
  rw [Real.deriv_sigmoid]
  exact mul_pos (Real.sigmoid_pos u) (sub_pos.mpr (Real.sigmoid_lt_one u))

/-- `dynMap c` maps every real number strictly into `(0, 1)`. -/
theorem dynMap_mem_Ioo (c x : ℝ) : dynMap c x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [dynMap_def]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Every iterate `(dynMap c)^[t]` maps `[0, 1]` into `[0, 1]`. -/
theorem iterate_dynMap_mem_Icc (c : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    (dynMap c)^[t] x ∈ Set.Icc (0 : ℝ) 1 := by
  cases t with
  | zero => exact hx
  | succ n =>
    rw [Function.iterate_succ_apply']; exact Set.Ioo_subset_Icc_self (dynMap_mem_Ioo c _)

/-- Pointwise derivative `HasDerivAt` of `dynMap c` at `x`. -/
theorem hasDerivAt_dynMap (c x : ℝ) :
    HasDerivAt (dynMap c) (c * dynMap c x * (1 - dynMap c x)) x := by
  have hfun : dynMap c = Real.sigmoid ∘ fun y ↦ c * y := funext (dynMap_def c)
  have h := (Real.hasDerivAt_sigmoid (c * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul c)
  rw [← hfun] at h; exact h.congr_deriv (by rw [dynMap_def]; ring)

/-- Derivative formula `(m_c)'(x) = c m_c(x) (1 - m_c(x))`. -/
theorem deriv_dynMap (c x : ℝ) : deriv (dynMap c) x = c * dynMap c x * (1 - dynMap c x) :=
  (hasDerivAt_dynMap c x).deriv

/-- Continuity of `dynMap c`. -/
@[fun_prop]
theorem continuous_dynMap (c : ℝ) : Continuous (dynMap c) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_dynMap c x).differentiableAt

/-- Global derivative bound `|(m_c)'(x)| ≤ |c| / 4`. -/
theorem abs_deriv_dynMap_le (c x : ℝ) : |deriv (dynMap c) x| ≤ |c| / 4 := by
  rw [deriv_dynMap, mul_assoc, abs_mul]; obtain ⟨h0, h1⟩ := dynMap_mem_Ioo c x
  rw [abs_of_pos (mul_pos h0 (sub_pos.mpr h1))]
  have hle : dynMap c x * (1 - dynMap c x) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (dynMap c x - 1 / 2)]
  linarith [mul_le_mul_of_nonneg_left hle (abs_nonneg c)]

/-- Global Lipschitz bound `|m_c(x) - m_c(y)| ≤ (|c| / 4) |x - y|`. -/
theorem abs_dynMap_sub_le (c x y : ℝ) : |dynMap c x - dynMap c y| ≤ (|c| / 4) * |x - y| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hasDerivAt_dynMap c z).differentiableAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using abs_deriv_dynMap_le c z)
    (mem_univ y) (mem_univ x)

/-- For `c ≥ 0`, `dynMap c` is monotone on `ℝ`. -/
theorem dynMap_monotone_of_nonneg {c : ℝ} (hc : 0 ≤ c) : Monotone (dynMap c) := fun _ _ hxy ↦ by
  rw [dynMap_def, dynMap_def]; exact Real.sigmoid_le (mul_le_mul_of_nonneg_left hxy hc)

/-- For `c < 0`, `dynMap c` is strictly decreasing on `ℝ`. -/
theorem dynMap_strictAnti_of_neg {c : ℝ} (hc : c < 0) : StrictAnti (dynMap c) := fun _ _ hxy ↦ by
  rw [dynMap_def, dynMap_def]; exact Real.sigmoid_lt (mul_lt_mul_of_neg_left hxy hc)

private lemma hasDerivAt_deriv_dynMap (c x : ℝ) :
    HasDerivAt (deriv (dynMap c))
      (c ^ 2 * dynMap c x * (1 - dynMap c x) * (1 - 2 * dynMap c x)) x := by
  rw [funext (deriv_dynMap c)]; have hm := hasDerivAt_dynMap c x
  exact ((hm.const_mul c).mul (hm.const_sub 1)).congr_deriv (by ring)

/-- For `c < 0`, `dynMap c` is convex on `[0, 1]`. -/
theorem convexOn_dynMap_Icc {c : ℝ} (hc : c < 0) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (dynMap c) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) (continuous_dynMap c).continuousOn
    (fun x _ ↦ (hasDerivAt_dynMap c x).hasDerivWithinAt)
    (fun x _ ↦ by
      rw [show (fun y ↦ c * dynMap c y * (1 - dynMap c y)) = deriv (dynMap c) from
        (funext (deriv_dynMap c)).symm]
      exact (hasDerivAt_deriv_dynMap c x).hasDerivWithinAt) fun x hx ↦ ?_
  have hle : dynMap c x ≤ 2⁻¹ := by
    rw [dynMap_def, ← Real.sigmoid_zero]
    exact Real.sigmoid_le (mul_nonpos_of_nonpos_of_nonneg hc.le (interior_subset hx).1)
  obtain ⟨hm0, hm1⟩ := dynMap_mem_Ioo c x
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) hm0.le) (by linarith)) (by linarith)

private lemma hasDerivAt_dynMap_sq (c x : ℝ) :
    HasDerivAt (dynMap c)^[2]
      (c ^ 2 * deriv Real.sigmoid (c * x) * deriv Real.sigmoid (c * Real.sigmoid (c * x))) x := by
  rw [show (dynMap c)^[2] = (dynMap c) ∘ (dynMap c) from
    funext fun y ↦ Function.iterate_succ_apply' (dynMap c) 1 y]
  refine ((hasDerivAt_dynMap c (dynMap c x)).comp x (hasDerivAt_dynMap c x)).congr_deriv ?_
  rw [Real.deriv_sigmoid]; dsimp only; rw [dynMap_def, dynMap_def]; ring

/-- Derivative of the second iterate `(m_c^2)'(x) = c^2 σ'(c x) σ'(c σ(c x))`. -/
theorem deriv_dynMap_sq (c x : ℝ) :
    deriv (dynMap c)^[2] x =
      c ^ 2 * deriv Real.sigmoid (c * x) * deriv Real.sigmoid (c * Real.sigmoid (c * x)) :=
  (hasDerivAt_dynMap_sq c x).deriv

/-- Nonnegativity `(m_c^2)'(x) ≥ 0` for all `c, x : ℝ`. -/
theorem deriv_dynMap_sq_nonneg (c x : ℝ) : 0 ≤ deriv (dynMap c)^[2] x := by
  rw [deriv_dynMap_sq]
  exact mul_nonneg (mul_nonneg (sq_nonneg c) (deriv_sigmoid_pos _).le) (deriv_sigmoid_pos _).le

/-- Monotonicity of the second iterate `(dynMap c)^[2]`. -/
theorem monotone_dynMap_sq (c : ℝ) : Monotone (dynMap c)^[2] :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_dynMap_sq c x).differentiableAt)
    (deriv_dynMap_sq_nonneg c)

/-- Strict monotonicity of `(dynMap c)^[2]` whenever `c ≠ 0`. -/
theorem strictMono_dynMap_sq {c : ℝ} (hc : c ≠ 0) : StrictMono (dynMap c)^[2] :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [deriv_dynMap_sq]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hc) (deriv_sigmoid_pos _)) (deriv_sigmoid_pos _)

/-- Uniqueness of the fixed point (`Lemma 19`): any real solution to
`dynMap c x = x` equals `fixedPoint c`. -/
theorem eq_fixedPoint_of_dynMap_eq (c : ℝ) {x : ℝ} (hx : dynMap c x = x) : x = fixedPoint c := by
  have hy : dynMap c (fixedPoint c) = fixedPoint c := dynMap_fixedPoint c
  rcases le_or_gt c 0 with hc | hc
  · have hanti : Antitone (dynMap c) := fun a b hab ↦ by
      rw [dynMap_def, dynMap_def]; exact Real.sigmoid_le (mul_le_mul_of_nonpos_left hab hc)
    rcases lt_trichotomy x (fixedPoint c) with hlt | heq | hgt
    · exact absurd (hanti hlt.le) (by linarith)
    · exact heq
    · exact absurd (hanti hgt.le) (by linarith)
  · suffices ∀ a b : ℝ, dynMap c a = a → dynMap c b = b → a < b → False from
      (lt_trichotomy x (fixedPoint c)).elim (fun h ↦ False.elim (this _ _ hx hy h))
        (Or.elim · id fun h ↦ False.elim (this _ _ hy hx h))
    intro a b ha hb hab; have ha_pos : 0 < a := by rw [← ha]; exact (dynMap_mem_Ioo c a).1
    let g : ℝ → ℝ := fun z ↦ dynMap c z - z; let g' : ℝ → ℝ := fun z ↦ deriv (dynMap c) z - 1
    have hgg' : ∀ z, HasDerivAt g (g' z) z := fun z ↦
      (hasDerivAt_dynMap c z).congr_deriv (deriv_dynMap c z).symm |>.sub (hasDerivAt_id z)
    obtain ⟨u, hu_mem, hu_eq⟩ := exists_hasDerivAt_eq_slope g g' ha_pos
      (fun z _ ↦ (hgg' z).continuousAt.continuousWithinAt) (fun z _ ↦ hgg' z)
    obtain ⟨v, hv_mem, hv_eq⟩ := exists_hasDerivAt_eq_slope g g' hab
      (fun z _ ↦ (hgg' z).continuousAt.continuousWithinAt) (fun z _ ↦ hgg' z)
    have hga : g a = 0 := sub_eq_zero.mpr ha; have hgb : g b = 0 := sub_eq_zero.mpr hb
    have hu_neg : g' u < 0 := by
      rw [hu_eq, hga, show g 0 = 2⁻¹ by simp [g, dynMap_def], sub_zero]
      exact div_neg_of_neg_of_pos (by norm_num) ha_pos
    have hv_zero : g' v = 0 := by rw [hv_eq, hgb, hga, sub_self, zero_div]
    have hg'_anti : StrictAntiOn g' (Set.Ioi (0 : ℝ)) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
        (fun z _ ↦ ((hasDerivAt_deriv_dynMap c z).sub_const 1).continuousAt.continuousWithinAt)
        (fun z _ ↦ ((hasDerivAt_deriv_dynMap c z).sub_const 1).hasDerivWithinAt) fun z hz ↦ ?_
      have hgt_half : 2⁻¹ < dynMap c z := by
        rw [dynMap_def, ← Real.sigmoid_zero]
        exact Real.sigmoid_lt (mul_pos hc (interior_subset hz))
      obtain ⟨hm0, hm1⟩ := dynMap_mem_Ioo c z
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith [hg'_anti hu_mem.1 (hu_mem.1.trans (hu_mem.2.trans hv_mem.1))
      (hu_mem.2.trans hv_mem.1)]

/-- Existence and uniqueness of the fixed point on `[0, 1]` (`Lemma 19`). -/
theorem existsUnique_fixedPoint_Icc (c : ℝ) :
    ∃! x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ dynMap c x = x :=
  ⟨fixedPoint c, ⟨fixedPoint_mem_Icc c, dynMap_fixedPoint c⟩,
    fun _ hx ↦ eq_fixedPoint_of_dynMap_eq c hx.2⟩

private lemma cubic_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let g₂ : ℝ → ℝ := fun t ↦ 1 - t + 1 / 2 * (t * t) - Real.exp (-t)
  let g₃ : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + 1 / 2 * (t * t) - 1 / 6 * (t * t * t))
  have hg₂_d : ∀ t : ℝ, HasDerivAt g₂ (Real.exp (-t) - (1 - t)) t := fun t ↦ by
    have d1 : HasDerivAt (fun z : ℝ ↦ z) 1 t := hasDerivAt_id t
    have he : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t d1.neg
    exact (((d1.const_sub 1).add ((d1.mul d1).const_mul (1 / 2))).sub he).congr_deriv (by ring)
  have hg₂_nn : ∀ t ≥ 0, 0 ≤ g₂ t := fun t ht ↦ by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun z ↦ (hg₂_d z).continuousAt).continuousOn
      (fun z _ ↦ (hg₂_d z).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ by rw [(hg₂_d z).deriv]; linarith [Real.add_one_le_exp (-z)])
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    have h0 : g₂ 0 = 0 := by simp [g₂]
    linarith
  have hg₃_d : ∀ t : ℝ, HasDerivAt g₃ (g₂ t) t := fun t ↦ by
    have d1 : HasDerivAt (fun z : ℝ ↦ z) 1 t := hasDerivAt_id t
    have d2 := d1.mul d1
    have he : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t d1.neg
    have hp := ((d1.const_sub 1).add (d2.const_mul (1 / 2))).sub ((d2.mul d1).const_mul (1 / 6))
    exact (he.sub hp).congr_deriv (by dsimp [g₂]; ring)
  have hg₃_nn := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun z ↦ (hg₃_d z).continuousAt).continuousOn
    (fun z _ ↦ (hg₃_d z).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by rw [(hg₃_d z).deriv]; exact hg₂_nn z (interior_subset hz))
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  have h0 : g₃ 0 = 0 := by simp [g₃]
  have hgu : g₃ u = Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := by dsimp [g₃]; ring
  linarith

/-- Sharp decimal enclosure `1.2784 < x_⋆ < 1.2785` (`x_⋆ ≈ 1.278` in `\label{eq:x0}`). -/
theorem xStar_approx : (12784 / 10000 : ℝ) < xStar ∧ xStar < 12785 / 10000 := by
  have hmono : StrictMonoOn (fun x : ℝ ↦ (x - 1) * Real.exp x) (Set.Ioi 1) := fun a ha b _ hab ↦
    mul_lt_mul'' (by linarith) (Real.exp_lt_exp.mpr hab)
      (by linarith [Set.mem_Ioi.mp ha]) (Real.exp_pos a).le
  have hx_gt1 : 1 < xStar := by linarith [xStar_bounds.1]
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hval : (xStar - 1) * Real.exp xStar ≤ (12784 / 10000 - 1) * Real.exp (12784 / 10000) :=
      (eq_or_lt_of_le hle).elim (fun h ↦ by rw [h])
        fun h ↦ (hmono hx_gt1 (by norm_num) h).le
    let u : ℝ := 799 / 5000
    have hc := cubic_le_exp_neg (show 0 ≤ u by norm_num)
    have hpow : (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ^ 8 ≤ Real.exp (-u) ^ 8 :=
      pow_le_pow_left₀ (by dsimp [u]; norm_num) hc 8
    have hexp_inv : Real.exp (-u) ^ 8 = (Real.exp (12784 / 10000))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; dsimp [u]; norm_num
    have hnum : (12784 / 10000 - 1 : ℝ) < (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ^ 8 := by
      dsimp [u]; norm_num
    have hmul := mul_lt_mul_of_pos_right (hnum.trans_le (hpow.trans_eq hexp_inv))
      (Real.exp_pos (12784 / 10000))
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith [xStar_sub_one_mul_exp]
  · by_contra! hge
    have hval : (12785 / 10000 - 1 : ℝ) * Real.exp (12785 / 10000) ≤
        (xStar - 1) * Real.exp xStar :=
      (eq_or_lt_of_le hge).elim (fun h ↦ by rw [h])
        fun h ↦ (hmono (by norm_num) hx_gt1 h).le
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 12785 / 10000) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith [xStar_sub_one_mul_exp]

/-- Sharp decimal enclosure `-5.871 < c_⋆ < -5.869` (`c_⋆ ≈ -5.87` in `\label{eq:c0}`). -/
theorem cStar_approx : (-5871 / 1000 : ℝ) < cStar ∧ cStar < -5869 / 1000 := by
  obtain ⟨hx1, hx2⟩ := xStar_approx
  have hexp_eq : Real.exp xStar = 1 / (xStar - 1) :=
    eq_one_div_of_mul_eq_one_right (by linarith [xStar_sub_one_mul_exp])
  rw [cStar_def, hexp_eq]
  have hpos : 0 < xStar - 1 := by linarith
  refine ⟨?_, ?_⟩
  · have h : 1 / (xStar - 1) < 4871 / 1000 - xStar :=
      (div_lt_iff₀ hpos).mpr (by linarith [mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hx2)])
    linarith
  · have h : 4869 / 1000 - xStar < 1 / (xStar - 1) :=
      (lt_div_iff₀ hpos).mpr (by linarith [sq_nonneg (xStar - 12785 / 10000)])
    linarith

private lemma xStar_mul_sigmoid : xStar * Real.sigmoid xStar = 1 := by
  rw [sigmoid_eq_exp_div, ← mul_div_assoc, xStar_spec]
private lemma strictMonoOn_mul_sigmoid :
    StrictMonoOn (fun z : ℝ ↦ z * Real.sigmoid z) (Set.Ici 0) := fun a ha b _ hab ↦ by
  rcases eq_or_lt_of_le (ha : 0 ≤ a) with rfl | _
  · simpa using mul_pos hab (Real.sigmoid_pos b)
  · exact mul_lt_mul'' hab (Real.sigmoid_lt hab) ha (Real.sigmoid_pos a).le
private lemma neg_deriv_dynMap_fixedPoint (c : ℝ) :
    -deriv (dynMap c) (fixedPoint c) =
      (-c * fixedPoint c) * Real.sigmoid (-c * fixedPoint c) := by
  have hsig : 1 - fixedPoint c = Real.sigmoid (-c * fixedPoint c) :=
    (show 1 - fixedPoint c = 1 - Real.sigmoid (c * fixedPoint c) by
      rw [← dynMap_def, dynMap_fixedPoint]).trans
      ((Real.sigmoid_neg (c * fixedPoint c)).symm.trans (by rw [neg_mul]))
  rw [deriv_dynMap, dynMap_fixedPoint, hsig]; ring
private lemma dynMap_xStar_div_neg {c : ℝ} (hc : c ≠ 0) :
    dynMap c (xStar / (-c)) - xStar / (-c) = 1 / (1 + Real.exp xStar) + xStar / c := by
  rw [dynMap_def, show c * (xStar / (-c)) = -xStar by field_simp [hc], Real.sigmoid_neg,
    one_sub_sigmoid_eq]
  have hdiv : -(xStar / (-c)) = xStar / c := by field_simp [hc]
  linarith
private lemma deriv_dynMap_sq_ab_eq (c x : ℝ) :
    let y := -c * Real.sigmoid (c * x)
    deriv (dynMap c)^[2] x = (y / (1 + Real.exp y)) * ((-c - y) / (1 + Real.exp (-y))) := by
  dsimp only; set s := Real.sigmoid (c * x); set y := -c * s
  rw [deriv_dynMap_sq, Real.deriv_sigmoid]; dsimp only
  have hfactor : Real.sigmoid (c * s) * (1 - Real.sigmoid (c * s)) =
      (1 / (1 + Real.exp y)) * (1 / (1 + Real.exp (-y))) := by
    rw [show c * s = -y by simp [y], Real.sigmoid_neg]
    rw [show 1 - (1 - Real.sigmoid y) = 1 / (1 + Real.exp (-y)) by
      rw [sub_sub_cancel, Real.sigmoid_def, one_div], one_sub_sigmoid_eq y]
  rw [hfactor, show c ^ 2 * (s * (1 - s)) = y * (-c - y) by simp only [y]; ring]; ring
private lemma factor_ab_bounds (z : ℝ) :
    (z / (1 + Real.exp z) ≤ Real.exp (-xStar)) ∧
    (z ≠ xStar → z / (1 + Real.exp z) < Real.exp (-xStar)) ∧
    ((-cStar - z) / (1 + Real.exp (-z)) ≤ Real.exp xStar) ∧
    (z ≠ xStar → (-cStar - z) / (1 + Real.exp (-z)) < Real.exp xStar) := by
  have hcancel : Real.exp (-xStar) * Real.exp xStar = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : z * Real.exp xStar - 1 = (z - xStar + 1) * Real.exp xStar := by
    linear_combination xStar_sub_one_mul_exp
  have h2 : Real.exp (z - xStar) * Real.exp xStar = Real.exp z := by
    rw [sub_eq_add_neg, Real.exp_add, mul_assoc, hcancel, mul_one]
  have h3 : z * Real.exp xStar * Real.exp (-xStar) = z := by
    rw [mul_assoc, mul_comm (Real.exp xStar), hcancel, mul_one]
  refine ⟨?_, fun hz ↦ ?_, ?_, fun hz ↦ ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (z - xStar))
      (Real.exp_pos xStar).le
    rw [← h1, h2] at hmul
    linarith [mul_le_mul_of_nonneg_right (by linarith : z * Real.exp xStar ≤ 1 + Real.exp z)
      (Real.exp_pos (-xStar)).le]
  · rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (sub_ne_zero.mpr hz))
      (Real.exp_pos xStar)
    rw [← h1, h2] at hmul
    linarith [mul_lt_mul_of_pos_right (by linarith : z * Real.exp xStar < 1 + Real.exp z)
      (Real.exp_pos (-xStar))]
  · rw [div_le_iff₀ (by positivity), cStar_def]
    have htan := Real.add_one_le_exp (xStar - z); rw [sub_eq_add_neg, Real.exp_add] at htan
    linarith
  · rw [div_lt_iff₀ (by positivity), cStar_def]
    have htan := Real.add_one_lt_exp (sub_ne_zero.mpr hz.symm)
    rw [sub_eq_add_neg, Real.exp_add] at htan; linarith

/-- When `c > cStar`, the fixed point is linearly attractive: `|(m_c)'(x_c^*)| < 1` (`Lemma 20`). -/
theorem abs_deriv_dynMap_fixedPoint_lt_one {c : ℝ} (hc : cStar < c) :
    |deriv (dynMap c) (fixedPoint c)| < 1 := by
  obtain ⟨hx0, hx1⟩ := fixedPoint_mem_Ioo c
  rcases le_or_gt 0 c with hc0 | hc0
  · have hderiv_nn : 0 ≤ deriv (dynMap c) (fixedPoint c) := by
      rw [deriv_dynMap, dynMap_fixedPoint]; exact mul_nonneg (mul_nonneg hc0 hx0.le) (by linarith)
    rw [abs_of_nonneg hderiv_nn, deriv_dynMap, dynMap_fixedPoint]
    have hhalf : 2⁻¹ ≤ fixedPoint c := by
      rw [← dynMap_fixedPoint c, dynMap_def, ← Real.sigmoid_zero]
      exact Real.sigmoid_le (mul_nonneg hc0 hx0.le)
    have hsig_le : Real.sigmoid (c / 2) ≤ fixedPoint c := by
      rw [← dynMap_fixedPoint c, dynMap_def]; exact Real.sigmoid_le (by nlinarith)
    have h1sub : 1 - fixedPoint c ≤ (Real.exp (c / 2))⁻¹ :=
      (show 1 - fixedPoint c ≤ 1 / (1 + Real.exp (c / 2)) by
        rw [← one_sub_sigmoid_eq]; linarith).trans
        (by rw [one_div]; exact inv_anti₀ (Real.exp_pos _) (by linarith))
    have hprod : c * fixedPoint c * (1 - fixedPoint c) ≤ c * (Real.exp (c / 2))⁻¹ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1.le hc0) (by linarith)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1sub hc0)
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c / 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    exact hprod.trans_lt (by
      rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]; nlinarith [sq_nonneg (c - 2)])
  · have hderiv_neg : deriv (dynMap c) (fixedPoint c) < 0 := by
      rw [deriv_dynMap, dynMap_fixedPoint]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc0 hx0) (by linarith)
    rw [abs_of_neg hderiv_neg, neg_deriv_dynMap_fixedPoint]
    have hg_anti : StrictAnti (fun z ↦ dynMap c z - z) := fun a b hab ↦ by
      linarith [dynMap_strictAnti_of_neg hc0 hab]
    have hfp_lt : fixedPoint c < xStar / (-c) := (hg_anti.lt_iff_gt).mp <| by
      rw [sub_eq_zero.mpr (dynMap_fixedPoint c), dynMap_xStar_div_neg hc0.ne]
      have hdiff : xStar / c - xStar / cStar < 0 := by
        rw [div_sub_div _ _ hc0.ne cStar_neg.ne]
        exact div_neg_of_neg_of_pos (by nlinarith [xStar_pos])
          (mul_pos_of_neg_of_neg hc0 cStar_neg)
      linarith [cStar_relation]
    have hpos : 0 < -c := neg_pos.mpr hc0
    have hz_lt : -c * fixedPoint c < xStar := by
      linarith [mul_lt_mul_of_pos_left hfp_lt hpos, mul_div_cancel₀ xStar hpos.ne']
    have hz_nn : (0 : ℝ) ≤ -c * fixedPoint c := by nlinarith
    exact (strictMonoOn_mul_sigmoid hz_nn xStar_pos.le hz_lt).trans_eq xStar_mul_sigmoid

/-- When `c > cStar`, `0 ≤ (m_c^2)'(x) < 1` for every `x ∈ [0, 1]` (`Lemma 21`). -/
theorem deriv_dynMap_sq_mem_Ico {c x : ℝ} (hc : cStar < c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ deriv (dynMap c)^[2] x ∧ deriv (dynMap c)^[2] x < 1 := by
  refine ⟨deriv_dynMap_sq_nonneg c x, ?_⟩
  rcases le_or_gt 0 c with hc0 | hc0
  · have hhalf : c / 2 ≤ c * Real.sigmoid (c * x) := by
      have hs : 2⁻¹ ≤ Real.sigmoid (c * x) := by
        rw [← Real.sigmoid_zero]; exact Real.sigmoid_le (mul_nonneg hc0 hx.1)
      nlinarith
    have h1 : deriv Real.sigmoid (c * x) ≤ 1 / 4 := by
      rw [Real.deriv_sigmoid]; nlinarith [sq_nonneg (Real.sigmoid (c * x) - 1 / 2)]
    have h2 : deriv Real.sigmoid (c * Real.sigmoid (c * x)) ≤ 1 / (1 + Real.exp (c / 2)) := by
      rw [Real.deriv_sigmoid]
      refine (mul_le_mul_of_nonneg_right (Real.sigmoid_le_one _)
        (sub_nonneg.mpr (Real.sigmoid_le_one _))).trans ?_
      rw [one_mul, one_sub_sigmoid_eq, one_div, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr hhalf])
    rw [deriv_dynMap_sq]
    have hmul := mul_le_mul h1 h2 (deriv_sigmoid_pos _).le (by norm_num)
    have hle : c ^ 2 * deriv Real.sigmoid (c * x) *
        deriv Real.sigmoid (c * Real.sigmoid (c * x)) ≤ c ^ 2 / (4 * (1 + Real.exp (c / 2))) := by
      have hstep : c ^ 2 * deriv Real.sigmoid (c * x) *
          deriv Real.sigmoid (c * Real.sigmoid (c * x)) ≤
            c ^ 2 * ((1 / 4) * (1 / (1 + Real.exp (c / 2)))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (sq_nonneg c)
      refine hstep.trans_eq ?_; have hpos : (1 + Real.exp (c / 2)) ≠ 0 := by positivity
      field_simp [hpos]
    refine hle.trans_lt (by
      rw [div_lt_one (by positivity)]; let u := c / 2; have hu : 0 ≤ u := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hu 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum; rw [show c / 2 = u from rfl, show c = 2 * u by ring]
      nlinarith [mul_nonneg hu (sq_nonneg (u - 3 / 2))])
  · rw [deriv_dynMap_sq_ab_eq]; set y := -c * Real.sigmoid (c * x)
    have hb_pos : 0 < (-c - y) / (1 + Real.exp (-y)) :=
      div_pos (by dsimp [y]; nlinarith [Real.sigmoid_lt_one (c * x)]) (by positivity)
    have hb_lt : (-c - y) / (1 + Real.exp (-y)) < Real.exp xStar :=
      (div_lt_div_of_pos_right (by linarith) (by positivity)).trans_le (factor_ab_bounds y).2.2.1
    exact (mul_lt_mul' (factor_ab_bounds y).1 hb_lt hb_pos.le (Real.exp_pos _)).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

/-- For `c > cStar`, `(dynMap c)^[2]` is a strict contraction on `[0, 1]`. -/
theorem exists_contraction_dynMap_sq {c : ℝ} (hc : cStar < c) :
    ∃ k ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(dynMap c)^[2] x - (dynMap c)^[2] y| ≤ k * |x - y| := by
  have hcont : Continuous (deriv (dynMap c)^[2]) := by
    rw [show deriv (dynMap c)^[2] = fun x ↦ c ^ 2 *
        (Real.sigmoid (c * x) * (1 - Real.sigmoid (c * x))) *
        (Real.sigmoid (c * Real.sigmoid (c * x)) * (1 - Real.sigmoid (c * Real.sigmoid (c * x))))
      from funext fun x ↦ by rw [deriv_dynMap_sq, Real.deriv_sigmoid]]
    fun_prop
  obtain ⟨x_max, hx_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨deriv (dynMap c)^[2] x_max, deriv_dynMap_sq_mem_Ico hc hx_mem, fun x hx y hy ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hasDerivAt_dynMap_sq c z).differentiableAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (deriv_dynMap_sq_nonneg c z)]; exact hx_max hz)
    hy hx

private lemma abs_iterate_dynMap_sub_fixedPoint_le {c x k : ℝ} (hk0 : 0 ≤ k)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hcontract : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |(dynMap c)^[2] a - (dynMap c)^[2] b| ≤ k * |a - b|) (t : ℕ) :
    |(dynMap c)^[t] x - fixedPoint c| ≤ max (|c| / 4) 1 * k ^ (t / 2) := by
  have heven : ∀ m : ℕ, |(dynMap c)^[2 * m] x - fixedPoint c| ≤ k ^ m := fun m ↦ by
    induction m with
    | zero =>
      obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hf0, hf1⟩ := fixedPoint_mem_Ioo c
      simp only [Nat.mul_zero, Function.iterate_zero_apply, pow_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 + 2 * m by ring, Function.iterate_add_apply,
        ← iterate_dynMap_fixedPoint c 2]
      exact (hcontract _ (iterate_dynMap_mem_Icc c hx _) _ (fixedPoint_mem_Icc c)).trans
        (by simpa [pow_succ'] using mul_le_mul_of_nonneg_left ih hk0)
  have hmod : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · conv_lhs => rw [hmod, h0, add_zero]
    exact (heven (t / 2)).trans
      (by simpa using mul_le_mul_of_nonneg_right (le_max_right (|c| / 4) 1) (pow_nonneg hk0 _))
  · conv_lhs => rw [hmod, h1]
    rw [Function.iterate_succ_apply', ← dynMap_fixedPoint c]
    exact (abs_dynMap_sub_le c _ _).trans
      ((mul_le_mul_of_nonneg_left (heven (t / 2)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hk0 _)))

/-- For `c > cStar` and `x ∈ [0, 1]`, the dynamical `ε`-mixing time is finite for all `ε > 0`. -/
theorem dynMixingTime_lt_top_of_gt {c x : ℝ} (hc : cStar < c) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) : dynMixingTime ε x c < ⊤ := by
  obtain ⟨k, ⟨hk0, hk1⟩, hcontract⟩ := exists_contraction_dynMap_sq hc
  have htend : Tendsto (fun n : ℕ ↦ max (|c| / 4) 1 * k ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  rw [dynMixingTime_def]
  refine lt_of_le_of_lt (sInf_le ⟨2 * N, rfl, fun t' ht' ↦ ?_⟩) (ENat.natCast_lt_top (2 * N))
  exact (abs_iterate_dynMap_sub_fixedPoint_le hk0 hx hcontract t').trans_lt
    ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hk0 hk1.le (by omega))
      (by positivity)).trans_lt hN)

/-- For `c > cStar` and `x ∈ [0, 1]`, `\hat{τ}(ε, x, c) = O(log(1 / ε))` as `ε → 0^+`
(`Proposition 22`, restating `\label{pro:dynamic}`(i)). -/
theorem dynMixingTime_isBigO_log {c x : ℝ} (hc : cStar < c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (fun ε : ℝ ↦ ((dynMixingTime ε x c).toNat : ℝ)) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ Real.log (1 / ε)) := by
  obtain ⟨k, ⟨hk0, hk1⟩, hcontract⟩ := exists_contraction_dynMap_sq hc
  let k₁ : ℝ := max k (1 / 2); let M : ℝ := max (|c| / 4) 1; let L : ℝ := -Real.log k₁
  have hk₁_pos : 0 < k₁ := lt_of_lt_of_le (by norm_num) (le_max_right k (1 / 2))
  have hk₁_lt : k₁ < 1 := max_lt hk1 (by norm_num)
  have hM_ge : 1 ≤ M := le_max_right _ _; have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  have hL_pos : 0 < L := neg_pos.mpr (Real.log_neg hk₁_pos hk₁_lt)
  refine IsBigO.of_bound (2 * ((Real.log M + 1) / L + 1)) ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε ⟨hε_pos, hε_lt⟩
  have hlog_gt1 : 1 < Real.log (1 / ε) := by
    have hinv := inv_strictAnti₀ hε_pos hε_lt; rw [Real.exp_neg, inv_inv, ← one_div] at hinv
    exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hinv)
  let u : ℝ := (Real.log M + Real.log (1 / ε)) / L; let N : ℕ := Nat.floor u + 1
  have hu_nonneg : 0 ≤ u :=
    div_nonneg (add_nonneg (Real.log_nonneg hM_ge) (by linarith)) hL_pos.le
  have hpow_lt : M * k₁ ^ N < ε := by
    have hmul := (div_lt_iff₀ hL_pos).mp (show u < (N : ℝ) by
      dsimp [N]; push_cast; exact Nat.lt_floor_add_one u)
    have hexp := Real.exp_lt_exp.mpr (show Real.log M + (N : ℝ) * Real.log k₁ < Real.log ε by
      have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
      dsimp [L] at hmul; linarith)
    rwa [Real.exp_add, Real.exp_log hM_pos, Real.exp_nat_mul, Real.exp_log hk₁_pos,
      Real.exp_log hε_pos] at hexp
  have hle_mix : dynMixingTime ε x c ≤ (2 * N : ℕ) := by
    rw [dynMixingTime_def]; refine sInf_le ⟨2 * N, rfl, fun t' ht' ↦ ?_⟩
    exact (abs_iterate_dynMap_sub_fixedPoint_le hk0 hx hcontract t').trans_lt
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 (le_max_left _ _) _) hM_pos.le).trans_lt
        ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hk₁_pos.le hk₁_lt.le (by omega))
          hM_pos.le).trans_lt hpow_lt))
  have hcast : ((dynMixingTime ε x c).toNat : ℝ) ≤ (2 : ℝ) * (N : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hle_mix
  have hN_le : (N : ℝ) ≤ ((Real.log M + 1) / L + 1) * Real.log (1 / ε) := by
    have hN_u : (N : ℝ) ≤ u + 1 := by dsimp [N]; push_cast; linarith [Nat.floor_le hu_nonneg]
    have hdiv : u ≤ ((Real.log M + 1) / L) * Real.log (1 / ε) := by
      dsimp [u]; rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.log_nonneg hM_ge]) hL_pos.le
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by linarith)]; linarith

/-- When `c < cStar`, the fixed point is linearly repelling: `(m_c)'(x_c^*) < -1` (`Lemma 23`). -/
theorem deriv_dynMap_fixedPoint_lt_neg_one {c : ℝ} (hc : c < cStar) :
    deriv (dynMap c) (fixedPoint c) < -1 := by
  have hc_neg : c < 0 := hc.trans cStar_neg
  have hg_anti : StrictAnti (fun z ↦ dynMap c z - z) := fun a b hab ↦ by
    linarith [dynMap_strictAnti_of_neg hc_neg hab]
  have hlt_fp : xStar / (-c) < fixedPoint c := (hg_anti.lt_iff_gt).mp <| by
    rw [sub_eq_zero.mpr (dynMap_fixedPoint c), dynMap_xStar_div_neg hc_neg.ne]
    have hdiff : 0 < xStar / c - xStar / cStar := by
      rw [div_sub_div _ _ hc_neg.ne cStar_neg.ne]
      exact div_pos (by nlinarith [xStar_pos]) (mul_pos_of_neg_of_neg hc_neg cStar_neg)
    linarith [cStar_relation]
  have hpos : 0 < -c := neg_pos.mpr hc_neg
  have hz_gt : xStar < -c * fixedPoint c := by
    linarith [mul_lt_mul_of_pos_left hlt_fp hpos, mul_div_cancel₀ xStar hpos.ne']
  linarith [show 1 < -deriv (dynMap c) (fixedPoint c) by
    rw [neg_deriv_dynMap_fixedPoint, ← xStar_mul_sigmoid]
    exact strictMonoOn_mul_sigmoid xStar_pos.le (xStar_pos.le.trans hz_gt.le) hz_gt]

/-- When `c < cStar`, any initial point `x ∈ [0, 1]` with `x ≠ fixedPoint c` has infinite
dynamical mixing time for some `ε_x > 0` (`Proposition 24`, restating `\label{pro:dynamic}`(ii)). -/
theorem exists_dynMixingTime_eq_top {c x : ℝ} (hc : c < cStar) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : x ≠ fixedPoint c) : ∃ ε_x > 0, dynMixingTime ε_x x c = ⊤ := by
  have hc_neg : c < 0 := hc.trans cStar_neg; let x₀ := fixedPoint c
  obtain ⟨hx₀0, hx₀1⟩ := fixedPoint_mem_Ioo c
  have hderiv_lt : deriv (dynMap c) x₀ < -1 := deriv_dynMap_fixedPoint_lt_neg_one hc
  have hcont : Continuous (deriv (dynMap c)) := by rw [funext (deriv_dynMap c)]; fun_prop
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀))
    ((-1 - deriv (dynMap c) x₀) / 2) (by linarith)
  let δ := min (δ₁ / 2) (min (x₀ / 2) ((1 - x₀) / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hderiv_le : ∀ z ∈ Set.Icc (x₀ - δ) (x₀ + δ), deriv (dynMap c) z ≤ -1 := fun z hz ↦ by
    have h1 : δ ≤ δ₁ / 2 := min_le_left _ _
    have hlt := hδ₁ (show dist z x₀ < δ₁ by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [Real.dist_eq, abs_lt] at hlt; linarith
  let ε_x := min |x - x₀| δ
  have hε_pos : 0 < ε_x := lt_min (abs_pos.mpr (sub_ne_zero.mpr hne)) hδ_pos
  refine ⟨ε_x, hε_pos, ?_⟩
  have hanti : AntitoneOn (dynMap c) (Set.Icc (0 : ℝ) 1) :=
    (dynMap_strictAnti_of_neg hc_neg).antitone.antitoneOn _
  have hε_δ : ε_x ≤ δ := min_le_right _ _
  have hsub_Icc : Set.Icc (x₀ - ε_x) (x₀ + ε_x) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦ by
    have h2 : δ ≤ x₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hmvt : ∀ a b : ℝ, x₀ - ε_x ≤ a → b ≤ x₀ + ε_x → a ≤ b →
      dynMap c b - dynMap c a ≤ -(b - a) := fun a b ha hb hab ↦ by
    have h := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (continuous_dynMap c).continuousOn
      (fun z _ ↦ (hasDerivAt_dynMap c z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ hderiv_le z ⟨by linarith [(interior_subset hz).1],
        by linarith [(interior_subset hz).2]⟩)
      a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
    linarith
  have hind : ∀ t : ℕ, ε_x ≤ |(dynMap c)^[t] x - x₀| := fun t ↦ by
    induction t with
    | zero => exact min_le_left _ _
    | succ t ih =>
      rw [Function.iterate_succ_apply']; set y := (dynMap c)^[t] x
      have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := iterate_dynMap_mem_Icc c hx t
      have hfp : dynMap c x₀ = x₀ := dynMap_fixedPoint c
      rcases le_abs.mp ih with hle1 | hle2
      · have hm_le := hanti (hsub_Icc ⟨by linarith, le_rfl⟩) hy_mem (by linarith)
        exact le_trans (by linarith [hmvt x₀ (x₀ + ε_x) (by linarith) le_rfl (by linarith)])
          (neg_le_abs _)
      · have hm_ge := hanti hy_mem (hsub_Icc ⟨le_rfl, by linarith⟩) (by linarith)
        exact le_trans (by linarith [hmvt (x₀ - ε_x) x₀ le_rfl (by linarith) (by linarith)])
          (le_abs_self _)
  rw [dynMixingTime_def, show {t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧
      ∀ t' ≥ n, |(dynMap c)^[t'] x - x₀| < ε_x} = ∅ by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun n _ hlt ↦ (hind n).not_gt (hlt n le_rfl), sInf_empty]

/-- At `c = cStar`, the fixed point satisfies `fixedPoint cStar = xStar / (-cStar)` (`Lemma 25`). -/
theorem fixedPoint_cStar : fixedPoint cStar = xStar / (-cStar) :=
  (eq_fixedPoint_of_dynMap_eq cStar
    (by linarith [dynMap_xStar_div_neg cStar_neg.ne, cStar_relation])).symm

private lemma cStar_mul_fixedPoint : cStar * fixedPoint cStar = -xStar := by
  rw [fixedPoint_cStar]; field_simp [cStar_neg.ne]

/-- Critical fixed-point product identity
`-cStar * fixedPoint cStar * (1 - fixedPoint cStar) = 1`. -/
theorem cStar_fixedPoint_mul_one_sub :
    -cStar * fixedPoint cStar * (1 - fixedPoint cStar) = 1 := by
  rw [show -cStar * fixedPoint cStar = xStar by linarith [cStar_mul_fixedPoint],
    show 1 - fixedPoint cStar = Real.sigmoid xStar by
      rw [← dynMap_fixedPoint cStar, dynMap_def, cStar_mul_fixedPoint, Real.sigmoid_neg]; ring,
    xStar_mul_sigmoid]

/-- Critical exponential identity
`exp(cStar * fixedPoint cStar) = -cStar * fixedPoint cStar - 1`. -/
theorem exp_cStar_mul_fixedPoint :
    Real.exp (cStar * fixedPoint cStar) = -cStar * fixedPoint cStar - 1 := by
  rw [show -cStar * fixedPoint cStar = xStar by linarith [cStar_mul_fixedPoint],
    cStar_mul_fixedPoint, Real.exp_neg]
  exact inv_eq_of_mul_eq_one_left (by linarith [xStar_sub_one_mul_exp])

/-- Critical reciprocal exponential identity
`exp(-cStar * fixedPoint cStar) = -1 - cStar + cStar * fixedPoint cStar`. -/
theorem exp_neg_cStar_mul_fixedPoint :
    Real.exp (-cStar * fixedPoint cStar) = -1 - cStar + cStar * fixedPoint cStar := by
  rw [show -cStar * fixedPoint cStar = xStar by linarith [cStar_mul_fixedPoint],
    cStar_mul_fixedPoint, cStar_def]; ring

/-- At `c = cStar`, `(m_{cStar})'(x_{cStar}^*) = -1` (`Lemma 26`). -/
theorem deriv_dynMap_cStar_fixedPoint : deriv (dynMap cStar) (fixedPoint cStar) = -1 := by
  rw [deriv_dynMap, dynMap_fixedPoint]; linarith [cStar_fixedPoint_mul_one_sub]

/-- At `c = cStar`, `(m_{cStar}^2)'(x_{cStar}^*) = 1` (`Lemma 26`). -/
theorem deriv_dynMap_cStar_sq_fixedPoint :
    deriv (dynMap cStar)^[2] (fixedPoint cStar) = 1 := by
  have hd : HasDerivAt (dynMap cStar) (-1) (fixedPoint cStar) :=
    (hasDerivAt_dynMap cStar (fixedPoint cStar)).congr_deriv
      (by rw [← deriv_dynMap, deriv_dynMap_cStar_fixedPoint])
  have hd2 : HasDerivAt (dynMap cStar) (-1) (dynMap cStar (fixedPoint cStar)) := by
    rwa [dynMap_fixedPoint]
  rw [show (dynMap cStar)^[2] = (dynMap cStar) ∘ (dynMap cStar) from
    funext fun y ↦ Function.iterate_succ_apply' (dynMap cStar) 1 y,
    (hd2.comp (fixedPoint cStar) hd).deriv]; ring

/-- Combined critical fixed-point derivative identities `(m_{cStar})'(x_{cStar}^*) = -1` and
`(m_{cStar}^2)'(x_{cStar}^*) = 1` (`Lemma 26`). -/
theorem deriv_dynMap_cStar_and_sq_fixedPoint :
    deriv (dynMap cStar) (fixedPoint cStar) = -1 ∧
      deriv (dynMap cStar)^[2] (fixedPoint cStar) = 1 :=
  ⟨deriv_dynMap_cStar_fixedPoint, deriv_dynMap_cStar_sq_fixedPoint⟩

/-- Exact characterization of the critical parameter `cStar` as the unique real value satisfying
`|(m_c)'(x_c^*)| = 1` (`Section 2.1`, `RBMv0.tex` line 288). -/
theorem abs_deriv_dynMap_fixedPoint_eq_one_iff (c : ℝ) :
    |deriv (dynMap c) (fixedPoint c)| = 1 ↔ c = cStar := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, deriv_dynMap_cStar_fixedPoint]; norm_num⟩
  rcases lt_trichotomy c cStar with hlt | heq | hgt
  · have hneg := deriv_dynMap_fixedPoint_lt_neg_one hlt
    have habs : 1 < |deriv (dynMap c) (fixedPoint c)| := by
      rw [abs_of_neg (by linarith)]; linarith
    linarith
  · exact heq
  · linarith [abs_deriv_dynMap_fixedPoint_lt_one hgt]

/-- Away from `fixedPoint cStar`, the second iterate at `cStar` satisfies
`0 ≤ (m_{cStar}^2)'(x) < 1` (`Lemma 27`). -/
theorem deriv_dynMap_cStar_sq_lt_one {x : ℝ} (hx : x ≠ fixedPoint cStar) :
    0 ≤ deriv (dynMap cStar)^[2] x ∧ deriv (dynMap cStar)^[2] x < 1 := by
  refine ⟨deriv_dynMap_sq_nonneg cStar x, ?_⟩
  rw [deriv_dynMap_sq_ab_eq]; set y := -cStar * Real.sigmoid (cStar * x)
  have hy_ne : y ≠ xStar := fun hy_eq ↦ hx <| by
    have h1 : -cStar * Real.sigmoid (cStar * fixedPoint cStar) = xStar := by
      rw [← dynMap_def, dynMap_fixedPoint]; linarith [cStar_mul_fixedPoint]
    exact mul_left_cancel₀ cStar_neg.ne (Real.sigmoid_injective
      (mul_left_cancel₀ (neg_ne_zero.mpr cStar_neg.ne) (hy_eq.trans h1.symm)))
  have ha_pos : 0 < y / (1 + Real.exp y) :=
    div_pos (mul_pos (neg_pos.mpr cStar_neg) (Real.sigmoid_pos _)) (by positivity)
  have hb_pos : 0 < (-cStar - y) / (1 + Real.exp (-y)) :=
    div_pos (by dsimp [y]; nlinarith [cStar_neg, Real.sigmoid_lt_one (cStar * x)]) (by positivity)
  exact (mul_lt_mul'' ((factor_ab_bounds y).2.1 hy_ne) ((factor_ab_bounds y).2.2.2 hy_ne)
    ha_pos.le hb_pos.le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

/-- Strict contraction inequality `|m_{cStar}^2(x) - m_{cStar}^2(y)| < |x - y|` for `x ≠ y`. -/
theorem abs_dynMap_cStar_sq_sub_lt {x y : ℝ} (hxy : x ≠ y) :
    |(dynMap cStar)^[2] x - (dynMap cStar)^[2] y| < |x - y| := by
  let f := (dynMap cStar)^[2]; let x₀ := fixedPoint cStar
  have hseg : ∀ a b : ℝ, a < b → (∀ z ∈ Set.Ioo a b, z ≠ x₀) → f b - f a < b - a := by
    intro a b hab hne
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
      (fun z _ ↦ (hasDerivAt_dynMap_sq cStar z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hasDerivAt_dynMap_sq cStar z).congr_deriv (deriv_dynMap_sq cStar z).symm)
    have hlt1 := (deriv_dynMap_cStar_sq_lt_one (hne ξ hξ_mem)).2
    rwa [hξ_eq, div_lt_one (sub_pos.mpr hab)] at hlt1
  have hlt_ord : ∀ a b : ℝ, a < b → |f b - f a| < |b - a| := fun a b hab ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (monotone_dynMap_sq cStar hab.le)),
      abs_of_pos (sub_pos.mpr hab)]
    rcases le_or_gt x₀ a with ha | ha
    · exact hseg a b hab fun z hz ↦ (ha.trans_lt hz.1).ne'
    · rcases le_or_gt b x₀ with hb | hb
      · exact hseg a b hab fun z hz ↦ (hz.2.trans_le hb).ne
      · linarith [hseg a x₀ ha fun z hz ↦ hz.2.ne, hseg x₀ b hb fun z hz ↦ hz.1.ne']
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]; exact hlt_ord x y hlt
  · exact hlt_ord y x hgt

/-- Non-expansiveness `|m_{cStar}^2(x) - m_{cStar}^2(y)| ≤ |x - y|` for all `x, y : ℝ`. -/
theorem abs_dynMap_cStar_sq_sub_le (x y : ℝ) :
    |(dynMap cStar)^[2] x - (dynMap cStar)^[2] y| ≤ |x - y| := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (abs_dynMap_cStar_sq_sub_lt hxy).le

/-- In a neighborhood of `fixedPoint cStar`, even iterates satisfy
`|m_{cStar}^{2 t}(x) - x_{cStar}^*| ≥ |x - x_{cStar}^*| / (2 t)` for all `t ≥ 1` (`Lemma 28`). -/
theorem exists_nhds_dynMap_cStar_even_lower :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (fixedPoint cStar - δ) (fixedPoint cStar + δ), ∀ t : ℕ, 1 ≤ t →
      |x - fixedPoint cStar| / (2 * (t : ℝ)) ≤
        |(dynMap cStar)^[2 * t] x - fixedPoint cStar| := by
  let f := (dynMap cStar)^[2]; let x₀ := fixedPoint cStar
  have hm_smooth : ContDiff ℝ ω (dynMap cStar) := by
    rw [funext (dynMap_def cStar)]; exact ContDiff.sigmoid (by fun_prop)
  have hf_smooth : ContDiff ℝ (2 : ℕ) f := by
    rw [show f = (dynMap cStar) ∘ (dynMap cStar) from
      funext fun y ↦ Function.iterate_succ_apply' (dynMap cStar) 1 y]
    exact (hm_smooth.comp hm_smooth).of_le le_top
  let κ : ℝ := |iteratedDeriv 2 f x₀| + 1; have hκ_pos : 0 < κ := by positivity
  have hnhds : ∀ᶠ z in 𝓝 x₀, |z - x₀| - (κ / 2) * |z - x₀| ^ 2 ≤ |f z - x₀| := by
    filter_upwards [(taylor_isLittleO_univ (x₀ := x₀) hf_smooth).def (c := 1 / 2) (by positivity)]
      with z hz
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval] at hz
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
      pow_one, one_mul, Nat.factorial_one, iteratedDerivWithin_univ, iteratedDeriv_one,
      smul_eq_mul, Real.norm_eq_abs, abs_pow] at hz
    rw [show f x₀ = x₀ from iterate_dynMap_fixedPoint cStar 2,
      show deriv f x₀ = 1 from deriv_dynMap_cStar_sq_fixedPoint] at hz
    have htri := (show |f z - z| = |(f z - (x₀ + (z - x₀) * 1 +
        2⁻¹ * (z - x₀) ^ 2 * iteratedDeriv 2 f x₀)) +
          2⁻¹ * (z - x₀) ^ 2 * iteratedDeriv 2 f x₀| by congr 1; ring).trans_le (abs_add_le _ _)
    have hquad_term : |2⁻¹ * (z - x₀) ^ 2 * iteratedDeriv 2 f x₀| =
        2⁻¹ * |iteratedDeriv 2 f x₀| * |z - x₀| ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), abs_pow]; ring
    have htri2 := (show |z - x₀| = |(f z - x₀) - (f z - z)| by congr 1; ring).trans_le
      (abs_sub _ _)
    dsimp [κ]; nlinarith [sq_nonneg |z - x₀|]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hnhds
  let δ := min (1 / κ) (δ₀ / 2)
  refine ⟨δ, lt_min (by positivity) (by positivity), fun x hx t ht ↦ ?_⟩
  have hx_abs : |x - x₀| < δ := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hκx : κ * |x - x₀| ≤ 1 := ((lt_div_iff₀' hκ_pos).mp (hx_abs.trans_le (min_le_left _ _))).le
  have hnonexp : ∀ m : ℕ, |f^[m] x - x₀| ≤ |x - x₀| := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hfx0 : f x₀ = x₀ := iterate_dynMap_fixedPoint cStar 2
      rw [Function.iterate_succ_apply', ← hfx0]
      exact (abs_dynMap_cStar_sq_sub_le _ _).trans (by rwa [hfx0])
  have hquad : ∀ m : ℕ, |f^[m] x - x₀| - (κ / 2) * |f^[m] x - x₀| ^ 2 ≤ |f (f^[m] x) - x₀| :=
    fun m ↦ hδ₀ <| by
      rw [Real.dist_eq]
      exact (hnonexp m).trans_lt (hx_abs.trans_le ((min_le_right _ _).trans (by linarith)))
  rw [show (dynMap cStar)^[2 * t] x = f^[t] x by rw [Function.iterate_mul]]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero =>
    simp only [Nat.zero_add, Function.iterate_one, Nat.cast_one, mul_one]
    have hq0 := hquad 0; simp only [Function.iterate_zero_apply] at hq0
    nlinarith [abs_nonneg (x - x₀)]
  | succ m ih =>
    have ih' := ih (Nat.succ_pos m); let t' : ℝ := ((m + 1 : ℕ) : ℝ)
    have ht'_ge1 : 1 ≤ t' := by dsimp [t']; exact_mod_cast Nat.succ_pos m
    have ht'_pos : 0 < t' := by linarith
    let u := |f^[m + 1] x - x₀|; let a := |x - x₀| / (2 * t')
    have ha_nonneg : 0 ≤ a := div_nonneg (abs_nonneg _) (by positivity)
    have hκu : κ * u ≤ 1 := (mul_le_mul_of_nonneg_left (hnonexp (m + 1)) hκ_pos.le).trans hκx
    have hκa : κ * a ≤ 1 := (mul_le_mul_of_nonneg_left ih' hκ_pos.le).trans hκu
    have hstep1 : u - (κ / 2) * u ^ 2 ≤ |f^[m + 2] x - x₀| := by
      rw [Function.iterate_succ_apply' f (m + 1) x]; exact hquad (m + 1)
    have hstep2 : a - (κ / 2) * a ^ 2 ≤ u - (κ / 2) * u ^ 2 := by
      have : (u - (κ / 2) * u ^ 2) - (a - (κ / 2) * a ^ 2) =
          (u - a) * (1 - (κ / 2) * (u + a)) := by ring
      nlinarith
    have hstep3 : a * (1 - 1 / (4 * t')) ≤ a - (κ / 2) * a ^ 2 := by
      rw [show (κ / 2) * a ^ 2 = a * ((κ * |x - x₀|) / (4 * t')) by
        dsimp [a]; field_simp [ht'_pos.ne']; ring]
      nlinarith [div_le_div_of_nonneg_right hκx (by positivity : 0 ≤ 4 * t')]
    have hpos1 : 0 < t' + 1 := by linarith
    have hrat : 1 / (t' + 1) ≤ (1 / t') * (1 - 1 / (4 * t')) := by
      rw [div_le_iff₀ hpos1, show (1 / t') * (1 - 1 / (4 * t')) * (t' + 1) =
          (4 * t' ^ 2 + 3 * t' - 1) / (4 * t' ^ 2) by field_simp [ht'_pos.ne']; ring,
        le_div_iff₀ (by positivity)]; linarith
    have hstep4 : |x - x₀| / (2 * ((m + 2 : ℕ) : ℝ)) ≤ a * (1 - 1 / (4 * t')) := by
      rw [show ((m + 2 : ℕ) : ℝ) = t' + 1 by dsimp [t']; push_cast; ring,
        div_mul_eq_div_mul_one_div]
      exact (mul_le_mul_of_nonneg_left hrat (by positivity)).trans_eq
        (by dsimp [a]; field_simp [ht'_pos.ne'])
    linarith

/-- For every `x ∈ [0, 1]`, the iterates `(dynMap cStar)^[t] x` converge to `fixedPoint cStar`. -/
theorem tendsto_iterate_dynMap_cStar {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℕ ↦ (dynMap cStar)^[t] x) atTop (𝓝 (fixedPoint cStar)) := by
  let f := (dynMap cStar)^[2]; let x₀ := fixedPoint cStar
  have hf_mono : Monotone f := monotone_dynMap_sq cStar
  have hmem_even : ∀ k, f^[k] x ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    rw [← congrFun (Function.iterate_mul (dynMap cStar) 2 k) x]
    exact iterate_dynMap_mem_Icc cStar hx (2 * k)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun k : ℕ ↦ f^[k] x) atTop (𝓝 L) := by
    rcases le_total x (f x) with hxf | hfx
    · exact ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ by
        simpa only [Function.iterate_succ_apply] using hf_mono.iterate k hxf)
        ⟨1, by rintro _ ⟨k, rfl⟩; exact (hmem_even k).2⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ by
        simpa only [Function.iterate_succ_apply] using hf_mono.iterate k hfx)
        ⟨0, by rintro _ ⟨k, rfl⟩; exact (hmem_even k).1⟩⟩
  have hfL : (dynMap cStar)^[2] L = L := by
    have h2 := (((continuous_dynMap cStar).comp (continuous_dynMap cStar)).tendsto L).comp hL
    rw [show ((dynMap cStar ∘ dynMap cStar) ∘ fun k : ℕ ↦ f^[k] x) = fun k : ℕ ↦ f^[k + 1] x from
      funext fun k ↦ (Function.iterate_succ_apply' f k x).symm] at h2
    exact tendsto_nhds_unique h2 ((tendsto_add_atTop_iff_nat 1).mpr hL)
  have hLx0 : L = x₀ := by
    by_contra hne; have hlt := abs_dynMap_cStar_sq_sub_lt hne
    rw [hfL, iterate_dynMap_fixedPoint cStar 2] at hlt; exact lt_irrefl _ hlt
  rw [hLx0] at hL
  have heven : Tendsto (fun k : ℕ ↦ (dynMap cStar)^[2 * k] x) atTop (𝓝 x₀) := by
    rwa [show (fun k : ℕ ↦ (dynMap cStar)^[2 * k] x) = fun k : ℕ ↦ f^[k] x from
      funext fun k ↦ congrFun (Function.iterate_mul (dynMap cStar) 2 k) x]
  have hodd : Tendsto (fun k : ℕ ↦ (dynMap cStar)^[2 * k + 1] x) atTop (𝓝 x₀) := by
    have h := ((continuous_dynMap cStar).tendsto x₀).comp heven
    rw [show dynMap cStar x₀ = x₀ from dynMap_fixedPoint cStar] at h
    rwa [show (fun k : ℕ ↦ (dynMap cStar)^[2 * k + 1] x) =
      (dynMap cStar) ∘ fun k : ℕ ↦ (dynMap cStar)^[2 * k] x from
        funext fun k ↦ Function.iterate_succ_apply' (dynMap cStar) (2 * k) x]
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε; obtain ⟨K₁, hK₁⟩ := heven ε hε; obtain ⟨K₂, hK₂⟩ := hodd ε hε
  refine ⟨2 * max K₁ K₂, fun t ht ↦ ?_⟩
  have hmod : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · rw [hmod, h0, add_zero]; exact hK₁ (t / 2) (by omega)
  · rw [hmod, h1]; exact hK₂ (t / 2) (by omega)

/-- At `c = cStar`, the dynamical `ε`-mixing time is finite for all `x ∈ [0, 1]` and `ε > 0`
(`Proposition 29`, restating `\label{pro:dynamic}`(iii)). -/
theorem dynMixingTime_cStar_lt_top {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    dynMixingTime ε x cStar < ⊤ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_iterate_dynMap_cStar hx) ε hε
  rw [dynMixingTime_def]
  exact lt_of_le_of_lt (sInf_le ⟨N, rfl, fun t' ht' ↦ by simpa [Real.dist_eq] using hN t' ht'⟩)
    (ENat.natCast_lt_top N)

/-- At `c = cStar`, whenever `x ∈ [0, 1]` and `x ≠ fixedPoint cStar`, `ε \hat{τ}(ε, x, cStar)` is
bounded away from `0` as `ε → 0^+` (`Proposition 29`, restating `\label{pro:dynamic}`(iii)). -/
theorem dynMixingTime_cStar_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : x ≠ fixedPoint cStar) :
    ∃ c₀ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), c₀ ≤ ε * ((dynMixingTime ε x cStar).toNat : ℝ) := by
  let x₀ := fixedPoint cStar; obtain ⟨δ, hδ_pos, hlower⟩ := exists_nhds_dynMap_cStar_even_lower
  have heven : Tendsto (fun k : ℕ ↦ (dynMap cStar)^[2 * k] x) atTop (𝓝 x₀) :=
    (tendsto_iterate_dynMap_cStar hx).comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  obtain ⟨k₀, hk₀⟩ :=
    (heven.eventually (Ioo_mem_nhds (by linarith) (by linarith) :
      Set.Ioo (x₀ - δ) (x₀ + δ) ∈ 𝓝 x₀)).exists
  let y := (dynMap cStar)^[2 * k₀] x
  have hinj : Function.Injective (dynMap cStar) := fun a b hab ↦ by
    rw [dynMap_def, dynMap_def] at hab
    exact mul_left_cancel₀ cStar_neg.ne (Real.sigmoid_injective hab)
  have hy_ne : y ≠ x₀ := fun hy_eq ↦
    hne (hinj.iterate (2 * k₀) (hy_eq.trans (iterate_dynMap_fixedPoint cStar (2 * k₀)).symm))
  let c₀ := |y - x₀| / 4
  have hc₀_pos : 0 < c₀ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hy_ne)) (by norm_num)
  refine ⟨c₀, hc₀_pos, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hc₀_pos] with ε ⟨hε_pos, hε_lt⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_iterate_dynMap_cStar hx) ε hε_pos
  obtain ⟨T, hT_eq, hT_spec⟩ : dynMixingTime ε x cStar ∈
      {t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧ ∀ t' ≥ n, |(dynMap cStar)^[t'] x - x₀| < ε} := by
    rw [dynMixingTime_def]
    exact csInf_mem ⟨(N : ℕ∞), N, rfl, fun t' ht' ↦ by simpa [Real.dist_eq] using hN t' ht'⟩
  rw [hT_eq, ENat.toNat_natCast]
  have hstep_lt : |(dynMap cStar)^[2 * (T + 1)] y - x₀| < ε := by
    rw [show (dynMap cStar)^[2 * (T + 1)] y = (dynMap cStar)^[2 * (T + 1) + 2 * k₀] x by
      dsimp [y]; rw [Function.iterate_add_apply]]
    exact hT_spec (2 * (T + 1) + 2 * k₀) (by omega)
  have hcomb : |y - x₀| < ε * (2 * ((T + 1 : ℕ) : ℝ)) :=
    (div_lt_iff₀ (by positivity)).mp ((hlower y hk₀ (T + 1) (Nat.succ_pos T)).trans_lt hstep_lt)
  push_cast at hcomb; dsimp [c₀] at hε_lt ⊢; linarith

/-- Dynamical mixing-time trichotomy across `c > cStar`, `c < cStar`, and `c = cStar` for
`x ∈ [0, 1]` (`Proposition 3`). -/
theorem proposition_dynamic {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ c > cStar, (∀ ε > 0, dynMixingTime ε x c < ⊤) ∧
      (fun ε : ℝ ↦ ((dynMixingTime ε x c).toNat : ℝ)) =O[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ ↦ Real.log (1 / ε))) ∧
    (∀ c < cStar, x ≠ fixedPoint c → ∃ ε_x > 0, dynMixingTime ε_x x c = ⊤) ∧
    ((∀ ε > 0, dynMixingTime ε x cStar < ⊤) ∧
      (x ≠ fixedPoint cStar →
        ∃ c₀ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), c₀ ≤ ε * ((dynMixingTime ε x cStar).toNat : ℝ))) :=
  ⟨fun _ hc ↦ ⟨dynMixingTime_lt_top_of_gt hc hx, dynMixingTime_isBigO_log hc hx⟩,
    fun _ hc hne ↦ exists_dynMixingTime_eq_top hc hx hne,
    ⟨dynMixingTime_cStar_lt_top hx, dynMixingTime_cStar_lower hx⟩⟩

end Papers.arxiv_2410_08423

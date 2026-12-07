module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2404_00078.KakutaniKac

import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boshernitzan–Kornfeld Interval Translation Mapping

This module formalizes the Boshernitzan–Kornfeld dissipative example from Section 7 of
`arXiv:2404.00078` (`paper-ids-bcy.tex`):

- **Boshernitzan–Kornfeld cubic and root (`bkPoly`, `bkIntPoly`, `existsUnique_bkAlpha`,
  `bkAlpha`)**: the cubic `p(x) = x^3 - x^2 - 3x + 1` has a unique root `α ∈ (0, 1)`, satisfying
  `311 / 1000 < α < 312 / 1000` (hence `1 / 4 < α < 1 / 3`) and `Irrational α`.
- **Interval translation mapping (`bkMap`, `bkMap_mapsTo_Ico`, `bkBarrierSet`,
  `bkBarrierReturn_eq_bkMap`)**: the 3-piece map `T : [0, 1) → [0, 1)` (`eq7.1`) and its
  realization as the first-return map to the left edge for slope-`α` flow on `[0, 1)^2` with a
  two-piece one-sided vertical barrier at horizontal coordinate `α`.
- **First induced self-similarity (`bkRescale1`, `bkRescale1OrderIso`, `bkRescale1_inducedMap`,
  `semiconj_bkRescale1`)**: exact return times `1, 4, 3` (`eq7.2`) on `I₁ = [1 - α, 1)` and affine
  conjugacy via `y = 1 - α + x α` (`eq7.3`).
- **Second induced self-similarity (`bkRescale2`, `bkRescale2OrderIso`, `bkRescale2_inducedMap`,
  `semiconj_bkRescale2`)**: exact return times `4, 6, 5` (`eq7.4`) on `I₂ = [0, α^2)` and affine
  conjugacy via `y = α^2 x` (`eq7.5`).

## Source correspondence

- Section 7 (`paper-ids-bcy.tex:4326-4535`): `bkPoly`, `existsUnique_bkAlpha`, `bkAlpha`,
  `irrational_bkAlpha`, `bkBarrierReturn_eq_bkMap`.
- Equation `(7.1)` (`paper-ids-bcy.tex:4360`): `bkMap`, `bkMap_mapsTo_Ico`.
- Equation `(7.2)` (`paper-ids-bcy.tex:4443`): `firstReturnTime_bkMap_I1_left`,
  `firstReturnTime_bkMap_I1_mid`, `firstReturnTime_bkMap_I1_right`, `inducedMap_bkMap_I1_eq`.
- Equation `(7.3)` (`paper-ids-bcy.tex:4455`): `bkRescale1`, `bkRescale1OrderIso`,
  `bkRescale1_inducedMap`, `semiconj_bkRescale1`.
- Equation `(7.4)` (`paper-ids-bcy.tex:4491`): `firstReturnTime_bkMap_I2_left`,
  `firstReturnTime_bkMap_I2_mid`, `firstReturnTime_bkMap_I2_right`, `inducedMap_bkMap_I2_eq`.
- Equation `(7.5)` (`paper-ids-bcy.tex:4503`): `bkRescale2`, `bkRescale2OrderIso`,
  `bkRescale2_inducedMap`, `semiconj_bkRescale2`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set

section BoshernitzanKornfeldCubic

/-- The Boshernitzan–Kornfeld cubic polynomial `p(x) = x^3 - x^2 - 3x + 1`. -/
@[expose]
def bkPoly (x : ℝ) : ℝ :=
  x ^ 3 - x ^ 2 - 3 * x + 1

/-- Definitional formula for `bkPoly`. -/
lemma bkPoly_def (x : ℝ) : bkPoly x = x ^ 3 - x ^ 2 - 3 * x + 1 := rfl

/-- Integer polynomial `X^3 - X^2 - 3X + 1 ∈ ℤ[X]` associated with `bkPoly`. -/
@[expose]
noncomputable def bkIntPoly : Polynomial ℤ :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 - 3 * Polynomial.X + 1

/-- Definitional formula for `bkIntPoly`. -/
lemma bkIntPoly_def :
    bkIntPoly = Polynomial.X ^ 3 - Polynomial.X ^ 2 - 3 * Polynomial.X + 1 := rfl

/-- `bkIntPoly` is monic. -/
lemma bkIntPoly_monic : bkIntPoly.Monic := by
  have hdeg : (-(Polynomial.X ^ 2 + 3 * Polynomial.X - 1 : Polynomial ℤ)).degree < (3 : ℕ) := by
    compute_degree!
  have heq : bkIntPoly = Polynomial.X ^ 3 + -(Polynomial.X ^ 2 + 3 * Polynomial.X - 1) := by
    rw [bkIntPoly_def]; ring
  rw [heq]
  exact Polynomial.monic_X_pow_add hdeg

/-- Evaluating `bkIntPoly` at any real number `x` gives `bkPoly x`. -/
@[simp]
lemma aeval_bkIntPoly (x : ℝ) : Polynomial.aeval x bkIntPoly = bkPoly x := by
  simp only [bkIntPoly_def, bkPoly_def, map_add, map_sub, map_mul, map_pow, map_one,
    map_ofNat, Polynomial.aeval_X]

private lemma aeval_bkIntPoly_rat (q : ℚ) :
    Polynomial.aeval q bkIntPoly = q ^ 3 - q ^ 2 - 3 * q + 1 := by
  simp only [bkIntPoly_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    Polynomial.aeval_X]

/-- `bkPoly` is strictly decreasing on `[0, 1]`. -/
lemma bkPoly_strictAntiOn_Icc : StrictAntiOn bkPoly (Icc 0 1) := by
  intro x hx y hy hxy
  have hdiff : bkPoly x - bkPoly y =
      (y - x) * ((x - x ^ 2) + (y - y ^ 2) + (3 - x * y)) := by
    simp only [bkPoly_def]; ring
  have hpos1 : 0 ≤ x - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hpos2 : 0 ≤ y - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hpos3 : 0 < 3 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hpos : 0 < bkPoly x - bkPoly y := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hxy) (by linarith)
  linarith

/-- Existence and uniqueness of the Boshernitzan–Kornfeld root `α ∈ (0, 1)` of
`p(x) = x^3 - x^2 - 3x + 1`. -/
theorem existsUnique_bkAlpha : ∃! α : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧ bkPoly α = 0 := by
  have hcont : ContinuousOn (fun x ↦ -bkPoly x) (Icc (0 : ℝ) 1) := by
    unfold bkPoly
    fun_prop
  have h0 : -bkPoly 0 = -1 := by norm_num [bkPoly]
  have h1 : -bkPoly 1 = 2 := by norm_num [bkPoly]
  have hmem : (0 : ℝ) ∈ Icc (-bkPoly 0) (-bkPoly 1) := by rw [h0, h1]; norm_num
  obtain ⟨α, hα_icc, hα_neg⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hα_root : bkPoly α = 0 := by linarith
  have hne0 : α ≠ 0 := by rintro rfl; norm_num [bkPoly] at hα_root
  have hne1 : α ≠ 1 := by rintro rfl; norm_num [bkPoly] at hα_root
  refine ⟨α, ⟨⟨lt_of_le_of_ne hα_icc.1 hne0.symm, lt_of_le_of_ne hα_icc.2 hne1⟩, hα_root⟩, ?_⟩
  intro β ⟨hβ_ioo, hβ_root⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcmp := bkPoly_strictAntiOn_Icc ⟨hβ_ioo.1.le, hβ_ioo.2.le⟩ hα_icc hlt
    linarith
  · have hcmp := bkPoly_strictAntiOn_Icc hα_icc ⟨hβ_ioo.1.le, hβ_ioo.2.le⟩ hgt
    linarith

/-- The unique root `α ∈ (0, 1)` of `p(x) = x^3 - x^2 - 3x + 1`. -/
@[expose]
noncomputable def bkAlpha : ℝ :=
  Classical.choose existsUnique_bkAlpha.exists

/-- `bkAlpha ∈ (0, 1)`. -/
lemma bkAlpha_mem_Ioo : bkAlpha ∈ Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_bkAlpha.exists).1

/-- `bkPoly bkAlpha = 0`. -/
@[simp]
lemma bkPoly_bkAlpha : bkPoly bkAlpha = 0 :=
  (Classical.choose_spec existsUnique_bkAlpha.exists).2

/-- Any root `α ∈ (0, 1)` of `bkPoly` equals `bkAlpha`. -/
lemma bkAlpha_eq_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0) :
    α = bkAlpha :=
  existsUnique_bkAlpha.unique ⟨hα, hroot⟩ ⟨bkAlpha_mem_Ioo, bkPoly_bkAlpha⟩

/-- `bkPoly (311 / 1000) > 0`. -/
lemma bkPoly_pos_311 : 0 < bkPoly (311 / 1000) := by
  norm_num [bkPoly]

/-- `bkPoly (312 / 1000) < 0`. -/
lemma bkPoly_neg_312 : bkPoly (312 / 1000) < 0 := by
  norm_num [bkPoly]

/-- Any root `α ∈ (0, 1)` of `bkPoly` lies in `(0.311, 0.312)`. -/
theorem bkAlpha_mem_Ioo_311_312 {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0) :
    α ∈ Ioo (311 / 1000 : ℝ) (312 / 1000) := by
  have hα_icc : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
  have h311_icc : (311 / 1000 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h312_icc : (312 / 1000 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  constructor
  · by_contra! hle
    have hcmp : bkPoly (311 / 1000) ≤ bkPoly α := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (bkPoly_strictAntiOn_Icc hα_icc h311_icc hlt).le
    linarith [bkPoly_pos_311]
  · by_contra! hle
    have hcmp : bkPoly α ≤ bkPoly (312 / 1000) := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (bkPoly_strictAntiOn_Icc h312_icc hα_icc hlt).le
    linarith [bkPoly_neg_312]

/-- Lower bound `1 / 4 < α` for the Boshernitzan–Kornfeld root `α ∈ (0, 1)`. -/
theorem one_fourth_lt_of_bkPoly_eq_zero {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hroot : bkPoly α = 0) : (1 : ℝ) / 4 < α := by
  linarith [(bkAlpha_mem_Ioo_311_312 hα hroot).1]

/-- Upper bound `α < 1 / 3` for the Boshernitzan–Kornfeld root `α ∈ (0, 1)`. -/
theorem lt_one_third_of_bkPoly_eq_zero {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hroot : bkPoly α = 0) : α < (1 : ℝ) / 3 := by
  linarith [(bkAlpha_mem_Ioo_311_312 hα hroot).2]

/-- `bkAlpha ∈ (0.311, 0.312)`. -/
theorem bkAlpha_mem_Ioo_tight : bkAlpha ∈ Ioo (311 / 1000 : ℝ) (312 / 1000) :=
  bkAlpha_mem_Ioo_311_312 bkAlpha_mem_Ioo bkPoly_bkAlpha

/-- `1 / 4 < bkAlpha`. -/
theorem one_fourth_lt_bkAlpha : (1 : ℝ) / 4 < bkAlpha :=
  one_fourth_lt_of_bkPoly_eq_zero bkAlpha_mem_Ioo bkPoly_bkAlpha

/-- `bkAlpha < 1 / 3`. -/
theorem bkAlpha_lt_one_third : bkAlpha < (1 : ℝ) / 3 :=
  lt_one_third_of_bkPoly_eq_zero bkAlpha_mem_Ioo bkPoly_bkAlpha

/-- `bkIntPoly` has no integer (hence no rational) roots; its multiset of integer roots is `0`. -/
theorem bkIntPoly_roots_eq_zero : bkIntPoly.roots = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro z hz
  have hroot : bkIntPoly.IsRoot z := (Polynomial.mem_roots bkIntPoly_monic.ne_zero).mp hz
  have h0 : z ^ 3 - z ^ 2 - 3 * z + 1 = 0 := by
    simpa [bkIntPoly_def, Polynomial.IsRoot] using hroot
  have hdvd : z ∣ 1 := ⟨-(z ^ 2 - z - 3), by linarith⟩
  have habs : |z| = 1 := Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one hdvd)
  have hpm : z = 1 ∨ z = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs
  rcases hpm with rfl | rfl <;> omega

/-- Every real root of `bkPoly` is irrational (by the integral root theorem, the only candidate
rational roots of `X^3 - X^2 - 3X + 1` are `±1`, neither of which is a root). -/
theorem irrational_of_bkPoly_eq_zero {α : ℝ} (hroot : bkPoly α = 0) : Irrational α := by
  rintro ⟨q, rfl⟩
  have hq : Polynomial.aeval q bkIntPoly = 0 := by
    rw [aeval_bkIntPoly_rat]
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [bkPoly_def] at hroot
    linarith
  obtain ⟨z, hz_eq, hz_dvd⟩ := exists_integer_of_is_root_of_monic bkIntPoly_monic hq
  have hc0 : bkIntPoly.coeff 0 = 1 := by simp [bkIntPoly_def]
  rw [hc0] at hz_dvd
  have hval : (q : ℝ) = (z : ℝ) := by
    rw [hz_eq]
    norm_cast
  have habs : |z| = 1 := Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one hz_dvd)
  have hpm : z = 1 ∨ z = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs
  rcases hpm with rfl | rfl
  · norm_num [hval, bkPoly_def] at hroot
  · norm_num [hval, bkPoly_def] at hroot

/-- `bkAlpha` is irrational. -/
theorem irrational_bkAlpha : Irrational bkAlpha :=
  irrational_of_bkPoly_eq_zero bkPoly_bkAlpha

lemma bkAlpha_pow_three {α : ℝ} (hroot : bkPoly α = 0) : α ^ 3 = α ^ 2 + 3 * α - 1 := by
  rw [bkPoly_def] at hroot; linarith

lemma bkAlpha_pow_four {α : ℝ} (hroot : bkPoly α = 0) : α ^ 4 = 4 * α ^ 2 + 2 * α - 1 := by
  have h3 := bkAlpha_pow_three hroot
  calc α ^ 4 = α * α ^ 3 := by ring
    _ = α * (α ^ 2 + 3 * α - 1) := by rw [h3]
    _ = α ^ 3 + 3 * α ^ 2 - α := by ring
    _ = (α ^ 2 + 3 * α - 1) + 3 * α ^ 2 - α := by rw [h3]
    _ = 4 * α ^ 2 + 2 * α - 1 := by ring

lemma bkAlpha_sq_sub_cube {α : ℝ} (hroot : bkPoly α = 0) : α ^ 2 - α ^ 3 = 1 - 3 * α := by
  linarith [bkAlpha_pow_three hroot]

end BoshernitzanKornfeldCubic

section IntervalTranslationMap

/-- The Boshernitzan–Kornfeld interval translation mapping `T(x)` (`eq7.1`):
- `x + α` if `x ∈ [0, 1 - α)`
- `x + α^2` if `x ∈ [1 - α, 1 - α^2)`
- `x + α^2 - 1` otherwise (used on `[1 - α^2, 1)`). -/
@[expose]
noncomputable def bkMap (α x : ℝ) : ℝ :=
  if x ∈ Ico 0 (1 - α) then x + α
  else if x ∈ Ico (1 - α) (1 - α ^ 2) then x + α ^ 2
  else x + α ^ 2 - 1

/-- Definitional formula for `bkMap`. -/
lemma bkMap_def (α x : ℝ) :
    bkMap α x =
      if x ∈ Ico 0 (1 - α) then x + α
      else if x ∈ Ico (1 - α) (1 - α ^ 2) then x + α ^ 2
      else x + α ^ 2 - 1 := rfl

/-- Evaluation of `bkMap` on `[0, 1 - α)`. -/
lemma bkMap_of_mem_left {α x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 - α) :
    bkMap α x = x + α := by
  rw [bkMap_def, ite_eq_left ⟨hx0, hx1⟩]

/-- Evaluation of `bkMap` on `[1 - α, 1 - α^2)`. -/
lemma bkMap_of_mem_mid {α x : ℝ} (hx0 : 1 - α ≤ x) (hx1 : x < 1 - α ^ 2) :
    bkMap α x = x + α ^ 2 := by
  have hn : x ∉ Ico 0 (1 - α) := fun h ↦ h.2.not_ge hx0
  rw [bkMap_def, ite_eq_right hn, ite_eq_left ⟨hx0, hx1⟩]

/-- Evaluation of `bkMap` on `[1 - α^2, ∞)` when `α ∈ (0, 1)`. -/
lemma bkMap_of_mem_right {α x : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hx0 : 1 - α ^ 2 ≤ x) :
    bkMap α x = x + α ^ 2 - 1 := by
  have hsq : α ^ 2 < α := by nlinarith [hα.1, hα.2]
  have hn1 : x ∉ Ico 0 (1 - α) := fun h ↦ h.2.not_ge (by linarith)
  have hn2 : x ∉ Ico (1 - α) (1 - α ^ 2) := fun h ↦ h.2.not_ge hx0
  rw [bkMap_def, ite_eq_right hn1, ite_eq_right hn2]

/-- `bkMap α` maps `[0, 1)` into `[0, 1)` for any `α ∈ (0, 1)`. -/
theorem bkMap_mapsTo_Ico {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Set.MapsTo (bkMap α) (Ico 0 1) (Ico 0 1) := by
  intro x hx
  have hsq : α ^ 2 < α := by nlinarith [hα.1, hα.2]
  by_cases h1 : x < 1 - α
  · rw [bkMap_of_mem_left hx.1 h1]
    exact ⟨by linarith [hx.1, hα.1], by linarith⟩
  · push Not at h1
    by_cases h2 : x < 1 - α ^ 2
    · rw [bkMap_of_mem_mid h1 h2]
      exact ⟨by linarith [hα.2, sq_nonneg α], by linarith⟩
    · push Not at h2
      rw [bkMap_of_mem_right hα h2]
      exact ⟨by linarith, by linarith [hx.2, hsq, hα.2]⟩

/-- `bkMap bkAlpha` maps `[0, 1)` into `[0, 1)`. -/
theorem bkMap_bkAlpha_mapsTo_Ico :
    Set.MapsTo (bkMap bkAlpha) (Ico 0 1) (Ico 0 1) :=
  bkMap_mapsTo_Ico bkAlpha_mem_Ioo

/-- Two-piece one-sided vertical barrier set `[0, α^2) ∪ [1 - α + α^2, 1)` placed at horizontal
coordinate `α` on the unit torus `[0, 1)^2` (the bottom barrier excludes its top endpoint `α^2`
and the top barrier includes its bottom endpoint `1 - α + α^2`). -/
@[expose]
def bkBarrierSet (α : ℝ) : Set ℝ :=
  Ico 0 (α ^ 2) ∪ Ico (1 - α + α ^ 2) 1

/-- Definitional formula for `bkBarrierSet`. -/
lemma bkBarrierSet_def (α : ℝ) :
    bkBarrierSet α = Ico 0 (α ^ 2) ∪ Ico (1 - α + α ^ 2) 1 := rfl

/-- For `α ∈ (0, 1)`, `bkBarrierSet α ⊆ [0, 1)`. -/
lemma bkBarrierSet_subset_Ico {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    bkBarrierSet α ⊆ Ico 0 1 := by
  intro y hy
  have hsq : α ^ 2 < α := by nlinarith [hα.1, hα.2]
  rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨h0, by linarith [hsq, hα.2]⟩
  · exact ⟨by linarith [hα.2, sq_nonneg α], h1⟩

/-- Horizontal time of first return to the left vertical edge `{0} × [0, 1)` on the unit torus
`[0, 1)^2` with one-sided barrier `{α} × bkBarrierSet α` under slope-`α` flow: equals `α` when
the flow meets the barrier and `1` when it passes to the right vertical edge. -/
@[expose]
noncomputable def bkBarrierHorizTime (α x : ℝ) : ℝ := by
  classical
  exact if Int.fract (x + α ^ 2) ∈ bkBarrierSet α then α else 1

/-- Vertical height on the left vertical edge `{0} × [0, 1)` upon first return from `(0, x)`
under slope-`α` flow on `[0, 1)^2` with one-sided barrier `{α} × bkBarrierSet α`. -/
@[expose]
noncomputable def bkBarrierReturn (α x : ℝ) : ℝ :=
  Int.fract (x + α * bkBarrierHorizTime α x)

private lemma fract_add_one_sub {z : ℝ} (hz0 : 1 ≤ z) (hz1 : z < 2) :
    Int.fract z = z - 1 := by
  have hfl : ⌊z⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; exact hz0, by norm_num; exact hz1⟩
  rw [Int.fract, hfl, Int.cast_one]

/-- The vertical-barrier first-return map `bkBarrierReturn α` on `[0, 1)^2` coincides on `[0, 1)`
with `bkMap α` for every `α ∈ (0, 1)`. -/
theorem bkBarrierReturn_eq_bkMap {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ico 0 1) :
    bkBarrierReturn α x = bkMap α x := by
  classical
  have hsq : α ^ 2 < α := by nlinarith [hα.1, hα.2]
  have hsq_pos : 0 < α ^ 2 := sq_pos_of_pos hα.1
  by_cases h1 : x < 1 - α
  · have hfr2 : Int.fract (x + α ^ 2) = x + α ^ 2 :=
      Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith⟩
    have hnot : Int.fract (x + α ^ 2) ∉ bkBarrierSet α := by
      rw [hfr2, bkBarrierSet_def]
      rintro (⟨_, hlt⟩ | ⟨hle, _⟩)
      · linarith [hx.1]
      · linarith
    have htime : bkBarrierHorizTime α x = 1 := by
      dsimp only [bkBarrierHorizTime]
      exact ite_eq_right hnot
    have hfr1 : Int.fract (x + α) = x + α :=
      Int.fract_eq_self.mpr ⟨by linarith [hx.1, hα.1], by linarith⟩
    rw [bkBarrierReturn, htime, mul_one, hfr1, bkMap_of_mem_left hx.1 h1]
  · push Not at h1
    by_cases h2 : x < 1 - α ^ 2
    · have hfr2 : Int.fract (x + α ^ 2) = x + α ^ 2 :=
        Int.fract_eq_self.mpr ⟨by linarith [hα.2], by linarith⟩
      have hmem : Int.fract (x + α ^ 2) ∈ bkBarrierSet α := by
        rw [hfr2, bkBarrierSet_def]
        exact Or.inr ⟨by linarith, by linarith⟩
      have htime : bkBarrierHorizTime α x = α := by
        dsimp only [bkBarrierHorizTime]
        exact ite_eq_left hmem
      rw [bkBarrierReturn, htime, ← sq, hfr2, bkMap_of_mem_mid h1 h2]
    · push Not at h2
      have hfr2 : Int.fract (x + α ^ 2) = x + α ^ 2 - 1 :=
        fract_add_one_sub (by linarith) (by linarith [hx.2, hsq, hα.2])
      have hmem : Int.fract (x + α ^ 2) ∈ bkBarrierSet α := by
        rw [hfr2, bkBarrierSet_def]
        exact Or.inl ⟨by linarith, by linarith [hx.2]⟩
      have htime : bkBarrierHorizTime α x = α := by
        dsimp only [bkBarrierHorizTime]
        exact ite_eq_left hmem
      rw [bkBarrierReturn, htime, ← sq, hfr2, bkMap_of_mem_right hα h2]

end IntervalTranslationMap

section FirstReturnHelpers

private lemma firstReturnTime_and_inducedMap_of_orbit {T : ℝ → ℝ} {S : Set ℝ} {n : ℕ} {y : ℝ}
    (hn : 1 ≤ n) (hy : y ∈ S) (hret : T^[n] y ∈ S)
    (havoid : ∀ m, 1 ≤ m → m < n → T^[m] y ∉ S) :
    firstReturnTime T S y = n ∧ inducedMap T S y = T^[n] y := by
  have hmem : y ∈ returnLevelSet T S n := mem_returnLevelSet_iff.mpr ⟨hn, hy, hret, havoid⟩
  have hfr := firstReturnTime_eq_of_mem_returnLevelSet hmem
  exact ⟨hfr, congrArg (fun k ↦ T^[k] y) hfr⟩

private lemma inducedMapSubtype_coe_of_exists {X : Type*} {T : X → X} {S : Set X} (x : S)
    (h : ∃ n : ℕ, 1 ≤ n ∧ T^[n] x.1 ∈ S) :
    (inducedMapSubtype T S x).1 = inducedMap T S x.1 := by
  classical
  change (if h' : ∃ n : ℕ, 1 ≤ n ∧ T^[n] x.1 ∈ S then _ else x).1 = _
  rw [dite_eq_left h]
  rfl

/-- Restricted map `bkMap α` on `Ico 0 1` as a self-map of the subtype `Ico (0 : ℝ) 1`. -/
@[expose]
noncomputable def bkMapSubtype {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (x : Ico (0 : ℝ) 1) :
    Ico (0 : ℝ) 1 :=
  ⟨bkMap α x.1, bkMap_mapsTo_Ico hα x.2⟩

lemma bkMapSubtype_coe {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (x : Ico (0 : ℝ) 1) :
    (bkMapSubtype hα x).1 = bkMap α x.1 := rfl

end FirstReturnHelpers

section InducedMapI1

private lemma bkMap_I1_mid_orbit {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy0 : 1 - α ^ 2 ≤ y) (hy1 : y < 1 - α ^ 3) :
    (bkMap α)^[1] y = y + α ^ 2 - 1 ∧
      (bkMap α)^[2] y = y + α ^ 2 - 1 + α ∧
      (bkMap α)^[3] y = y + α ^ 2 - 1 + 2 * α ∧
      (bkMap α)^[4] y = y + α ^ 3 := by
  have h14 := one_fourth_lt_of_bkPoly_eq_zero hα hroot
  have hsq_sub := bkAlpha_sq_sub_cube hroot
  have hp3 := bkAlpha_pow_three hroot
  have hs1 : (bkMap α)^[1] y = y + α ^ 2 - 1 := by
    rw [Function.iterate_one]; exact bkMap_of_mem_right hα hy0
  have hs2 : (bkMap α)^[2] y = y + α ^ 2 - 1 + α := by
    rw [Function.iterate_succ_apply', hs1]
    exact bkMap_of_mem_left (α := α) (by linarith) (by linarith [hα.1])
  have hs3 : (bkMap α)^[3] y = y + α ^ 2 - 1 + 2 * α := by
    rw [Function.iterate_succ_apply', hs2]
    have heq := bkMap_of_mem_left (α := α) (x := y + α ^ 2 - 1 + α)
      (by linarith [hα.1]) (by linarith [hα.1])
    linarith
  have hs4 : (bkMap α)^[4] y = y + α ^ 3 := by
    rw [Function.iterate_succ_apply', hs3]
    have heq := bkMap_of_mem_left (α := α) (x := y + α ^ 2 - 1 + 2 * α)
      (by linarith [hα.1]) (by linarith)
    linarith
  exact ⟨hs1, hs2, hs3, hs4⟩

private lemma bkMap_I1_right_orbit {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy0 : 1 - α ^ 3 ≤ y) (hy1 : y < 1) :
    (bkMap α)^[1] y = y + α ^ 2 - 1 ∧
      (bkMap α)^[2] y = y + α ^ 2 - 1 + α ∧
      (bkMap α)^[3] y = y + α ^ 3 - α := by
  have h13 := lt_one_third_of_bkPoly_eq_zero hα hroot
  have hsq_sub := bkAlpha_sq_sub_cube hroot
  have hp3 := bkAlpha_pow_three hroot
  have hsq : α ^ 2 + 2 * α < 1 := by nlinarith [hα.1]
  have hs1 : (bkMap α)^[1] y = y + α ^ 2 - 1 := by
    rw [Function.iterate_one]
    exact bkMap_of_mem_right hα (by nlinarith [hα.1, hα.2])
  have hs2 : (bkMap α)^[2] y = y + α ^ 2 - 1 + α := by
    rw [Function.iterate_succ_apply', hs1]
    exact bkMap_of_mem_left (α := α) (by linarith) (by linarith)
  have hs3 : (bkMap α)^[3] y = y + α ^ 3 - α := by
    rw [Function.iterate_succ_apply', hs2]
    have heq := bkMap_of_mem_left (α := α) (x := y + α ^ 2 - 1 + α)
      (by linarith) (by linarith)
    linarith
  exact ⟨hs1, hs2, hs3⟩

/-- First return time and induced map `T*_1` on `I₁ = [1 - α, 1)` for `y ∈ [1 - α, 1 - α^2)`. -/
theorem firstReturnTime_bkMap_I1_left {α y : ℝ} (hy : y ∈ Ico (1 - α) (1 - α ^ 2)) :
    firstReturnTime (bkMap α) (Ico (1 - α) 1) y = 1 ∧
      inducedMap (bkMap α) (Ico (1 - α) 1) y = y + α ^ 2 := by
  have h1 : (bkMap α)^[1] y = y + α ^ 2 := by
    rw [Function.iterate_one]; exact bkMap_of_mem_mid hy.1 hy.2
  have hmem : (bkMap α)^[1] y ∈ Ico (1 - α) 1 := by
    rw [h1]; exact ⟨by linarith [hy.1, sq_nonneg α], by linarith [hy.2]⟩
  have hyI1 : y ∈ Ico (1 - α) 1 := ⟨hy.1, by nlinarith [hy.2, sq_nonneg α]⟩
  have hres := firstReturnTime_and_inducedMap_of_orbit (T := bkMap α) (S := Ico (1 - α) 1)
    (n := 1) le_rfl hyI1 hmem (fun m hm1 hm ↦ by omega)
  exact ⟨hres.1, h1 ▸ hres.2⟩

/-- First return time and induced map `T*_1` on `I₁ = [1 - α, 1)` for
`y ∈ [1 - α^2, 1 - α^3)`. -/
theorem firstReturnTime_bkMap_I1_mid {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy : y ∈ Ico (1 - α ^ 2) (1 - α ^ 3)) :
    firstReturnTime (bkMap α) (Ico (1 - α) 1) y = 4 ∧
      inducedMap (bkMap α) (Ico (1 - α) 1) y = y + α ^ 3 := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := bkMap_I1_mid_orbit hα hroot hy.1 hy.2
  have h14 := one_fourth_lt_of_bkPoly_eq_zero hα hroot
  have hsq_sub := bkAlpha_sq_sub_cube hroot
  have hsq_lt : α ^ 2 < α := by nlinarith [hα.1, hα.2]
  have hcube_lt : α ^ 3 < α := by nlinarith [hα.1, hα.2]
  have hyI1 : y ∈ Ico (1 - α) 1 := ⟨by linarith [hy.1], by nlinarith [hy.2, pow_pos hα.1 3]⟩
  have hret : (bkMap α)^[4] y ∈ Ico (1 - α) 1 := by
    rw [hs4]
    exact ⟨by nlinarith [hy.1, bkAlpha_pow_three hroot], by linarith [hy.2]⟩
  have havoid : ∀ m, 1 ≤ m → m < 4 → (bkMap α)^[m] y ∉ Ico (1 - α) 1 := by
    intro m hm1 hm4 hmem
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · rw [hs1] at hmem; linarith [hmem.1, hy.2, hα.1]
    · rw [hs2] at hmem; linarith [hmem.1, hy.2, hα.1]
    · rw [hs3] at hmem; linarith [hmem.1, hy.2]
  have hres := firstReturnTime_and_inducedMap_of_orbit (T := bkMap α) (S := Ico (1 - α) 1)
    (n := 4) (by norm_num) hyI1 hret havoid
  exact ⟨hres.1, hs4 ▸ hres.2⟩

/-- First return time and induced map `T*_1` on `I₁ = [1 - α, 1)` for `y ∈ [1 - α^3, 1)`. -/
theorem firstReturnTime_bkMap_I1_right {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy : y ∈ Ico (1 - α ^ 3) 1) :
    firstReturnTime (bkMap α) (Ico (1 - α) 1) y = 3 ∧
      inducedMap (bkMap α) (Ico (1 - α) 1) y = y + α ^ 3 - α := by
  obtain ⟨hs1, hs2, hs3⟩ := bkMap_I1_right_orbit hα hroot hy.1 hy.2
  have h13 := lt_one_third_of_bkPoly_eq_zero hα hroot
  have hsq : α ^ 2 + 2 * α < 1 := by nlinarith [hα.1]
  have hcube_lt : α ^ 3 < α := by nlinarith [hα.1, hα.2]
  have hyI1 : y ∈ Ico (1 - α) 1 := ⟨by linarith [hy.1], hy.2⟩
  have hret : (bkMap α)^[3] y ∈ Ico (1 - α) 1 := by
    rw [hs3]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have havoid : ∀ m, 1 ≤ m → m < 3 → (bkMap α)^[m] y ∉ Ico (1 - α) 1 := by
    intro m hm1 hm3 hmem
    have hm_cases : m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl
    · rw [hs1] at hmem; linarith [hmem.1, hy.2, hsq, hα.1]
    · rw [hs2] at hmem; linarith [hmem.1, hy.2, hsq]
  have hres := firstReturnTime_and_inducedMap_of_orbit (T := bkMap α) (S := Ico (1 - α) 1)
    (n := 3) (by norm_num) hyI1 hret havoid
  exact ⟨hres.1, hs3 ▸ hres.2⟩

/-- Piecewise formula for the induced first-return map `T*_1` on `I₁ = [1 - α, 1)` (`eq7.2`). -/
theorem inducedMap_bkMap_I1_eq {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy : y ∈ Ico (1 - α) 1) :
    inducedMap (bkMap α) (Ico (1 - α) 1) y =
      if y ∈ Ico (1 - α) (1 - α ^ 2) then y + α ^ 2
      else if y ∈ Ico (1 - α ^ 2) (1 - α ^ 3) then y + α ^ 3
      else y + α ^ 3 - α := by
  by_cases h1 : y < 1 - α ^ 2
  · have hmem : y ∈ Ico (1 - α) (1 - α ^ 2) := ⟨hy.1, h1⟩
    rw [ite_eq_left hmem]
    exact (firstReturnTime_bkMap_I1_left hmem).2
  · push Not at h1
    have hn1 : y ∉ Ico (1 - α) (1 - α ^ 2) := fun h ↦ h.2.not_ge h1
    by_cases h2 : y < 1 - α ^ 3
    · have hmem : y ∈ Ico (1 - α ^ 2) (1 - α ^ 3) := ⟨h1, h2⟩
      rw [ite_eq_right hn1, ite_eq_left hmem]
      exact (firstReturnTime_bkMap_I1_mid hα hroot hmem).2
    · push Not at h2
      have hn2 : y ∉ Ico (1 - α ^ 2) (1 - α ^ 3) := fun h ↦ h.2.not_ge h2
      rw [ite_eq_right hn1, ite_eq_right hn2]
      exact (firstReturnTime_bkMap_I1_right hα hroot ⟨h2, hy.2⟩).2

/-- First affine rescaling `y = 1 - α + x α` (`eq7.3`) from `[0, 1)` onto `I₁ = [1 - α, 1)`. -/
@[expose]
def bkRescale1 (α x : ℝ) : ℝ :=
  1 - α + x * α

/-- Definitional formula for `bkRescale1`. -/
lemma bkRescale1_def (α x : ℝ) : bkRescale1 α x = 1 - α + x * α := rfl

/-- `bkRescale1 α` is strictly increasing for `α > 0`. -/
lemma bkRescale1_strictMono {α : ℝ} (hα : 0 < α) : StrictMono (bkRescale1 α) := by
  intro x₁ x₂ hlt
  simp only [bkRescale1_def]
  nlinarith

/-- `bkRescale1 α` is a bijection from `[0, 1)` onto `[1 - α, 1)` for `α > 0`. -/
theorem bkRescale1_bijOn {α : ℝ} (hα : 0 < α) :
    Set.BijOn (bkRescale1 α) (Ico 0 1) (Ico (1 - α) 1) := by
  refine ⟨fun x hx ↦ ?_, (bkRescale1_strictMono hα).injective.injOn, fun y hy ↦ ?_⟩
  · simp only [bkRescale1_def, mem_Ico] at hx ⊢
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · refine ⟨(y - (1 - α)) / α, ?_, ?_⟩
    · simp only [mem_Ico] at hy ⊢
      constructor
      · exact div_nonneg (sub_nonneg.mpr hy.1) hα.le
      · rw [div_lt_one hα]; linarith [hy.2]
    · simp only [bkRescale1_def]
      rw [div_mul_cancel₀ _ hα.ne']
      ring

/-- Order-preserving bijection `Ico 0 1 ≃o Ico (1 - α) 1` given by `bkRescale1 α` (`eq7.3`). -/
@[expose]
noncomputable def bkRescale1OrderIso {α : ℝ} (hα : 0 < α) : Ico (0 : ℝ) 1 ≃o Ico (1 - α) 1 where
  toFun x := ⟨bkRescale1 α x.1, (bkRescale1_bijOn hα).mapsTo x.2⟩
  invFun y := ⟨(y.1 - (1 - α)) / α,
    ⟨div_nonneg (sub_nonneg.mpr y.2.1) hα.le, (div_lt_one hα).mpr (by linarith [y.2.2])⟩⟩
  left_inv x := by
    ext; simp [bkRescale1_def, mul_div_cancel_right₀ _ hα.ne']
  right_inv y := by
    ext; simp [bkRescale1_def, div_mul_cancel₀ _ hα.ne']
  map_rel_iff' {x₁ x₂} := by
    change bkRescale1 α x₁.1 ≤ bkRescale1 α x₂.1 ↔ x₁.1 ≤ x₂.1
    exact (bkRescale1_strictMono hα).le_iff_le

@[simp]
lemma bkRescale1OrderIso_coe {α : ℝ} (hα : 0 < α) (x : Ico (0 : ℝ) 1) :
    ((bkRescale1OrderIso hα x : Ico (1 - α) 1) : ℝ) = bkRescale1 α x.1 := rfl

/-- Exact pointwise conjugacy between `bkMap α` on `[0, 1)` and `T*_1` on `I₁ = [1 - α, 1)` via
`bkRescale1 α` (`eq7.3`). -/
theorem bkRescale1_inducedMap {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    {x : ℝ} (hx : x ∈ Ico 0 1) :
    bkRescale1 α (bkMap α x) = inducedMap (bkMap α) (Ico (1 - α) 1) (bkRescale1 α x) := by
  have hy : bkRescale1 α x ∈ Ico (1 - α) 1 := (bkRescale1_bijOn hα.1).mapsTo hx
  rw [inducedMap_bkMap_I1_eq hα hroot hy]
  by_cases h1 : x < 1 - α
  · have hmem : bkRescale1 α x ∈ Ico (1 - α) (1 - α ^ 2) := by
      simp only [bkRescale1_def, mem_Ico]
      exact ⟨by nlinarith [hx.1, hα.1], by nlinarith [hα.1]⟩
    rw [bkMap_of_mem_left hx.1 h1, ite_eq_left hmem, bkRescale1_def, bkRescale1_def]
    ring
  · push Not at h1
    have hn1 : bkRescale1 α x ∉ Ico (1 - α) (1 - α ^ 2) := by
      simp only [bkRescale1_def, mem_Ico, not_and, not_lt]
      intro _; nlinarith [hα.1]
    by_cases h2 : x < 1 - α ^ 2
    · have hmem : bkRescale1 α x ∈ Ico (1 - α ^ 2) (1 - α ^ 3) := by
        simp only [bkRescale1_def, mem_Ico]
        exact ⟨by nlinarith [hα.1], by nlinarith [hα.1]⟩
      rw [bkMap_of_mem_mid h1 h2, ite_eq_right hn1, ite_eq_left hmem,
        bkRescale1_def, bkRescale1_def]
      ring
    · push Not at h2
      have hn2 : bkRescale1 α x ∉ Ico (1 - α ^ 2) (1 - α ^ 3) := by
        simp only [bkRescale1_def, mem_Ico, not_and, not_lt]
        intro _; nlinarith [hα.1]
      rw [bkMap_of_mem_right hα h2, ite_eq_right hn1, ite_eq_right hn2,
        bkRescale1_def, bkRescale1_def]
      ring

/-- Exact `Function.Semiconj` between `bkMapSubtype` on `[0, 1)` and `inducedMapSubtype` on
`I₁ = [1 - α, 1)` via `bkRescale1OrderIso`. -/
theorem semiconj_bkRescale1 {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0) :
    Function.Semiconj (bkRescale1OrderIso hα.1) (bkMapSubtype hα)
      (inducedMapSubtype (bkMap α) (Ico (1 - α) 1)) := by
  intro x
  ext
  have hα0 : 0 < α := hα.1
  have hy : bkRescale1 α x.1 ∈ Ico (1 - α) 1 := (bkRescale1_bijOn hα0).mapsTo x.2
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (bkMap α)^[n] (bkRescale1 α x.1) ∈ Ico (1 - α) 1 := by
    by_cases h1 : bkRescale1 α x.1 < 1 - α ^ 2
    · refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one, bkMap_of_mem_mid hy.1 h1]
      exact ⟨by linarith [hy.1, sq_nonneg α], by linarith⟩
    · push Not at h1
      by_cases h2 : bkRescale1 α x.1 < 1 - α ^ 3
      · refine ⟨4, by norm_num, ?_⟩
        obtain ⟨_, _, _, hs4⟩ := bkMap_I1_mid_orbit hα hroot h1 h2
        rw [hs4]
        exact ⟨by nlinarith [one_fourth_lt_of_bkPoly_eq_zero hα hroot, bkAlpha_pow_three hroot],
          by linarith⟩
      · push Not at h2
        refine ⟨3, by norm_num, ?_⟩
        obtain ⟨_, _, hs3⟩ := bkMap_I1_right_orbit hα hroot h2 hy.2
        rw [hs3]
        have hcube_lt : α ^ 3 < α := by nlinarith [hα.1, hα.2]
        exact ⟨by linarith, by linarith [hy.2]⟩
  change ((bkRescale1OrderIso hα0 (bkMapSubtype hα x) : Ico (1 - α) 1) : ℝ) =
    (inducedMapSubtype (bkMap α) (Ico (1 - α) 1) (bkRescale1OrderIso hα0 x)).1
  rw [bkRescale1OrderIso_coe, bkMapSubtype_coe,
    inducedMapSubtype_coe_of_exists _ (by simpa [bkRescale1OrderIso_coe] using hex),
    bkRescale1OrderIso_coe]
  exact bkRescale1_inducedMap hα hroot x.2

end InducedMapI1

section InducedMapI2

private lemma bkMap_I2_left_orbit {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy0 : 0 ≤ y) (hy1 : y < α ^ 2 - α ^ 3) :
    (bkMap α)^[1] y = y + α ∧
      (bkMap α)^[2] y = y + 2 * α ∧
      (bkMap α)^[3] y = y + 3 * α ∧
      (bkMap α)^[4] y = y + α ^ 3 := by
  have h14 := one_fourth_lt_of_bkPoly_eq_zero hα hroot
  have hsq_sub := bkAlpha_sq_sub_cube hroot
  have hp3 := bkAlpha_pow_three hroot
  have hcube_pos : 0 < α ^ 3 := pow_pos hα.1 3
  have hs1 : (bkMap α)^[1] y = y + α := by
    rw [Function.iterate_one]
    exact bkMap_of_mem_left hy0 (by linarith)
  have hs2 : (bkMap α)^[2] y = y + 2 * α := by
    rw [Function.iterate_succ_apply', hs1]
    have heq := bkMap_of_mem_left (α := α) (x := y + α) (by linarith [hα.1]) (by linarith [hα.1])
    linarith
  have hs3 : (bkMap α)^[3] y = y + 3 * α := by
    rw [Function.iterate_succ_apply', hs2]
    have heq := bkMap_of_mem_left (α := α) (x := y + 2 * α) (by linarith [hα.1]) (by linarith)
    linarith
  have hs4 : (bkMap α)^[4] y = y + α ^ 3 := by
    rw [Function.iterate_succ_apply', hs3]
    have heq := bkMap_of_mem_right hα (x := y + 3 * α) (by linarith)
    linarith
  exact ⟨hs1, hs2, hs3, hs4⟩

private lemma bkMap_I2_mid_orbit {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy0 : α ^ 2 - α ^ 3 ≤ y) (hy1 : y < α ^ 2 - α ^ 4) :
    (bkMap α)^[1] y = y + α ∧
      (bkMap α)^[2] y = y + 2 * α ∧
      (bkMap α)^[3] y = y + 2 * α + α ^ 2 ∧
      (bkMap α)^[4] y = y + 2 * α + 2 * α ^ 2 ∧
      (bkMap α)^[5] y = y + 2 * α + 3 * α ^ 2 ∧
      (bkMap α)^[6] y = y + α ^ 4 := by
  have h14 := one_fourth_lt_of_bkPoly_eq_zero hα hroot
  have h13 := lt_one_third_of_bkPoly_eq_zero hα hroot
  have hsq_sub := bkAlpha_sq_sub_cube hroot
  have hp4 := bkAlpha_pow_four hroot
  have hsq_pos : 0 < α ^ 2 := sq_pos_of_pos hα.1
  have hpow4_pos : 0 < α ^ 4 := pow_pos hα.1 4
  have h2sq : 2 * α ^ 2 + 2 * α < 1 := by nlinarith [hα.1]
  have hs1 : (bkMap α)^[1] y = y + α := by
    rw [Function.iterate_one]
    exact bkMap_of_mem_left (by linarith) (by linarith [hsq_pos])
  have hs2 : (bkMap α)^[2] y = y + 2 * α := by
    rw [Function.iterate_succ_apply', hs1]
    have heq := bkMap_of_mem_left (α := α) (x := y + α) (by linarith [hα.1]) (by linarith [hsq_pos])
    linarith
  have hs3 : (bkMap α)^[3] y = y + 2 * α + α ^ 2 := by
    rw [Function.iterate_succ_apply', hs2]
    have heq := bkMap_of_mem_mid (α := α) (x := y + 2 * α) (by linarith) (by linarith)
    linarith
  have hs4 : (bkMap α)^[4] y = y + 2 * α + 2 * α ^ 2 := by
    rw [Function.iterate_succ_apply', hs3]
    have heq := bkMap_of_mem_mid (α := α) (x := y + 2 * α + α ^ 2) (by linarith) (by linarith)
    linarith
  have hs5 : (bkMap α)^[5] y = y + 2 * α + 3 * α ^ 2 := by
    rw [Function.iterate_succ_apply', hs4]
    have heq := bkMap_of_mem_mid (α := α) (x := y + 2 * α + 2 * α ^ 2)
      (by linarith [hsq_pos]) (by linarith)
    linarith
  have hs6 : (bkMap α)^[6] y = y + α ^ 4 := by
    rw [Function.iterate_succ_apply', hs5]
    have h4sq : α < 4 * α ^ 2 := by nlinarith [hα.1]
    have heq := bkMap_of_mem_right hα (x := y + 2 * α + 3 * α ^ 2) (by linarith)
    linarith
  exact ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩

private lemma bkMap_I2_right_orbit {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy0 : α ^ 2 - α ^ 4 ≤ y) (hy1 : y < α ^ 2) :
    (bkMap α)^[1] y = y + α ∧
      (bkMap α)^[2] y = y + 2 * α ∧
      (bkMap α)^[3] y = y + 2 * α + α ^ 2 ∧
      (bkMap α)^[4] y = y + 2 * α + 2 * α ^ 2 ∧
      (bkMap α)^[5] y = y + α ^ 4 - α ^ 2 := by
  have h13 := lt_one_third_of_bkPoly_eq_zero hα hroot
  have hp4 := bkAlpha_pow_four hroot
  have hsq_pos : 0 < α ^ 2 := sq_pos_of_pos hα.1
  have hpow4_pos : 0 < α ^ 4 := pow_pos hα.1 4
  have hpow4_lt : α ^ 4 < α ^ 2 := by nlinarith [hα.1, hα.2]
  have h3sq : 3 * α ^ 2 < α := by nlinarith [hα.1]
  have h2_3sq : 2 * α + 3 * α ^ 2 < 1 := by nlinarith [hα.1]
  have hs1 : (bkMap α)^[1] y = y + α := by
    rw [Function.iterate_one]
    exact bkMap_of_mem_left (by linarith) (by nlinarith [hα.1, hα.2])
  have hs2 : (bkMap α)^[2] y = y + 2 * α := by
    rw [Function.iterate_succ_apply', hs1]
    have heq := bkMap_of_mem_left (α := α) (x := y + α)
      (by linarith [hα.1, hsq_pos, hpow4_pos]) (by linarith)
    linarith
  have hs3 : (bkMap α)^[3] y = y + 2 * α + α ^ 2 := by
    rw [Function.iterate_succ_apply', hs2]
    have heq := bkMap_of_mem_mid (α := α) (x := y + 2 * α) (by linarith) (by linarith [hsq_pos])
    linarith
  have hs4 : (bkMap α)^[4] y = y + 2 * α + 2 * α ^ 2 := by
    rw [Function.iterate_succ_apply', hs3]
    have heq := bkMap_of_mem_mid (α := α) (x := y + 2 * α + α ^ 2) (by linarith) (by linarith)
    linarith
  have hs5 : (bkMap α)^[5] y = y + α ^ 4 - α ^ 2 := by
    rw [Function.iterate_succ_apply', hs4]
    have heq := bkMap_of_mem_right hα (x := y + 2 * α + 2 * α ^ 2) (by linarith)
    linarith
  exact ⟨hs1, hs2, hs3, hs4, hs5⟩

/-- First return time and induced map `T*_2` on `I₂ = [0, α^2)` for `y ∈ [0, α^2 - α^3)`. -/
theorem firstReturnTime_bkMap_I2_left {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy : y ∈ Ico 0 (α ^ 2 - α ^ 3)) :
    firstReturnTime (bkMap α) (Ico 0 (α ^ 2)) y = 4 ∧
      inducedMap (bkMap α) (Ico 0 (α ^ 2)) y = y + α ^ 3 := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := bkMap_I2_left_orbit hα hroot hy.1 hy.2
  have h14 := one_fourth_lt_of_bkPoly_eq_zero hα hroot
  have hsq : α ^ 2 < α := by nlinarith [hα.1, hα.2]
  have hyI2 : y ∈ Ico 0 (α ^ 2) := ⟨hy.1, by linarith [hy.2, pow_pos hα.1 3]⟩
  have hret : (bkMap α)^[4] y ∈ Ico 0 (α ^ 2) := by
    rw [hs4]; exact ⟨by linarith [hy.1, pow_pos hα.1 3], by linarith [hy.2]⟩
  have havoid : ∀ m, 1 ≤ m → m < 4 → (bkMap α)^[m] y ∉ Ico 0 (α ^ 2) := by
    intro m hm1 hm4 hmem
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · rw [hs1] at hmem; linarith [hmem.2, hy.1]
    · rw [hs2] at hmem; linarith [hmem.2, hy.1, hα.1]
    · rw [hs3] at hmem; linarith [hmem.2, hy.1, hsq, h14, bkAlpha_pow_three hroot]
  have hres := firstReturnTime_and_inducedMap_of_orbit (T := bkMap α) (S := Ico 0 (α ^ 2))
    (n := 4) (by norm_num) hyI2 hret havoid
  exact ⟨hres.1, hs4 ▸ hres.2⟩

/-- First return time and induced map `T*_2` on `I₂ = [0, α^2)` for
`y ∈ [α^2 - α^3, α^2 - α^4)`. -/
theorem firstReturnTime_bkMap_I2_mid {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy : y ∈ Ico (α ^ 2 - α ^ 3) (α ^ 2 - α ^ 4)) :
    firstReturnTime (bkMap α) (Ico 0 (α ^ 2)) y = 6 ∧
      inducedMap (bkMap α) (Ico 0 (α ^ 2)) y = y + α ^ 4 := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := bkMap_I2_mid_orbit hα hroot hy.1 hy.2
  have h14 := one_fourth_lt_of_bkPoly_eq_zero hα hroot
  have h13 := lt_one_third_of_bkPoly_eq_zero hα hroot
  have hsq_sub := bkAlpha_sq_sub_cube hroot
  have hsq_pos : 0 < α ^ 2 := sq_pos_of_pos hα.1
  have hcube_pos : 0 < α ^ 3 := pow_pos hα.1 3
  have hpow4_pos : 0 < α ^ 4 := pow_pos hα.1 4
  have h2sq_lt : α ^ 2 < 1 - α := by nlinarith [hα.1]
  have hyI2 : y ∈ Ico 0 (α ^ 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hret : (bkMap α)^[6] y ∈ Ico 0 (α ^ 2) := by
    rw [hs6]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have havoid : ∀ m, 1 ≤ m → m < 6 → (bkMap α)^[m] y ∉ Ico 0 (α ^ 2) := by
    intro m hm1 hm6 hmem
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl
    · rw [hs1] at hmem; nlinarith [hmem.2, hy.1, hα.1]
    · rw [hs2] at hmem; linarith [hmem.2, hy.1]
    · rw [hs3] at hmem; linarith [hmem.2, hy.1, hα.1]
    · rw [hs4] at hmem; linarith [hmem.2, hy.1, hsq_pos]
    · rw [hs5] at hmem; linarith [hmem.2, hy.1, hsq_pos]
  have hres := firstReturnTime_and_inducedMap_of_orbit (T := bkMap α) (S := Ico 0 (α ^ 2))
    (n := 6) (by norm_num) hyI2 hret havoid
  exact ⟨hres.1, hs6 ▸ hres.2⟩

/-- First return time and induced map `T*_2` on `I₂ = [0, α^2)` for
`y ∈ [α^2 - α^4, α^2)`. -/
theorem firstReturnTime_bkMap_I2_right {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy : y ∈ Ico (α ^ 2 - α ^ 4) (α ^ 2)) :
    firstReturnTime (bkMap α) (Ico 0 (α ^ 2)) y = 5 ∧
      inducedMap (bkMap α) (Ico 0 (α ^ 2)) y = y + α ^ 4 - α ^ 2 := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := bkMap_I2_right_orbit hα hroot hy.1 hy.2
  have h13 := lt_one_third_of_bkPoly_eq_zero hα hroot
  have hsq_pos : 0 < α ^ 2 := sq_pos_of_pos hα.1
  have hpow4_lt : α ^ 4 < α ^ 2 := by
    have hsq1 : α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
    nlinarith [hsq_pos, hsq1]
  have h4sq_lt : α + 4 * α ^ 2 < 1 := by nlinarith [hα.1]
  have h3sq_lt : 3 * α ^ 2 < α := by nlinarith [hα.1]
  have hyI2 : y ∈ Ico 0 (α ^ 2) := ⟨by linarith [hy.1], hy.2⟩
  have hret : (bkMap α)^[5] y ∈ Ico 0 (α ^ 2) := by
    rw [hs5]; exact ⟨by linarith [hy.1], by linarith [hy.2, hpow4_lt]⟩
  have havoid : ∀ m, 1 ≤ m → m < 5 → (bkMap α)^[m] y ∉ Ico 0 (α ^ 2) := by
    intro m hm1 hm5 hmem
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · rw [hs1] at hmem; linarith [hmem.2, hy.1, bkAlpha_pow_four hroot]
    · rw [hs2] at hmem; linarith [hmem.2, hy.1, bkAlpha_pow_four hroot]
    · rw [hs3] at hmem; linarith [hmem.2, hy.1, bkAlpha_pow_four hroot, hsq_pos]
    · rw [hs4] at hmem; linarith [hmem.2, hy.1, bkAlpha_pow_four hroot, hsq_pos]
  have hres := firstReturnTime_and_inducedMap_of_orbit (T := bkMap α) (S := Ico 0 (α ^ 2))
    (n := 5) (by norm_num) hyI2 hret havoid
  exact ⟨hres.1, hs5 ▸ hres.2⟩

/-- Piecewise formula for the induced first-return map `T*_2` on `I₂ = [0, α^2)` (`eq7.4`). -/
theorem inducedMap_bkMap_I2_eq {α y : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    (hy : y ∈ Ico 0 (α ^ 2)) :
    inducedMap (bkMap α) (Ico 0 (α ^ 2)) y =
      if y ∈ Ico 0 (α ^ 2 - α ^ 3) then y + α ^ 3
      else if y ∈ Ico (α ^ 2 - α ^ 3) (α ^ 2 - α ^ 4) then y + α ^ 4
      else y + α ^ 4 - α ^ 2 := by
  by_cases h1 : y < α ^ 2 - α ^ 3
  · have hmem : y ∈ Ico 0 (α ^ 2 - α ^ 3) := ⟨hy.1, h1⟩
    rw [ite_eq_left hmem]
    exact (firstReturnTime_bkMap_I2_left hα hroot hmem).2
  · push Not at h1
    have hn1 : y ∉ Ico 0 (α ^ 2 - α ^ 3) := fun h ↦ h.2.not_ge h1
    by_cases h2 : y < α ^ 2 - α ^ 4
    · have hmem : y ∈ Ico (α ^ 2 - α ^ 3) (α ^ 2 - α ^ 4) := ⟨h1, h2⟩
      rw [ite_eq_right hn1, ite_eq_left hmem]
      exact (firstReturnTime_bkMap_I2_mid hα hroot hmem).2
    · push Not at h2
      have hn2 : y ∉ Ico (α ^ 2 - α ^ 3) (α ^ 2 - α ^ 4) := fun h ↦ h.2.not_ge h2
      rw [ite_eq_right hn1, ite_eq_right hn2]
      exact (firstReturnTime_bkMap_I2_right hα hroot ⟨h2, hy.2⟩).2

/-- Second affine rescaling `y = α^2 x` (`eq7.5`) from `[0, 1)` onto `I₂ = [0, α^2)`. -/
@[expose]
def bkRescale2 (α x : ℝ) : ℝ :=
  α ^ 2 * x

/-- Definitional formula for `bkRescale2`. -/
lemma bkRescale2_def (α x : ℝ) : bkRescale2 α x = α ^ 2 * x := rfl

/-- `bkRescale2 α` is strictly increasing for `α > 0`. -/
lemma bkRescale2_strictMono {α : ℝ} (hα : 0 < α) : StrictMono (bkRescale2 α) := by
  intro x₁ x₂ hlt
  simp only [bkRescale2_def]
  exact mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hα)

/-- `bkRescale2 α` is a bijection from `[0, 1)` onto `[0, α^2)` for `α > 0`. -/
theorem bkRescale2_bijOn {α : ℝ} (hα : 0 < α) :
    Set.BijOn (bkRescale2 α) (Ico 0 1) (Ico 0 (α ^ 2)) := by
  have hsq : 0 < α ^ 2 := sq_pos_of_pos hα
  refine ⟨fun x hx ↦ ?_, (bkRescale2_strictMono hα).injective.injOn, fun y hy ↦ ?_⟩
  · simp only [bkRescale2_def, mem_Ico] at hx ⊢
    exact ⟨mul_nonneg hsq.le hx.1, by nlinarith [hx.2]⟩
  · refine ⟨y / α ^ 2, ?_, ?_⟩
    · simp only [mem_Ico] at hy ⊢
      exact ⟨div_nonneg hy.1 hsq.le, (div_lt_one hsq).mpr hy.2⟩
    · simp only [bkRescale2_def]
      exact mul_div_cancel₀ y hsq.ne'

/-- Order-preserving bijection `Ico 0 1 ≃o Ico 0 (α^2)` given by `bkRescale2 α` (`eq7.5`). -/
@[expose]
noncomputable def bkRescale2OrderIso {α : ℝ} (hα : 0 < α) : Ico (0 : ℝ) 1 ≃o Ico 0 (α ^ 2) where
  toFun x := ⟨bkRescale2 α x.1, (bkRescale2_bijOn hα).mapsTo x.2⟩
  invFun y := ⟨y.1 / α ^ 2,
    ⟨div_nonneg y.2.1 (sq_pos_of_pos hα).le, (div_lt_one (sq_pos_of_pos hα)).mpr y.2.2⟩⟩
  left_inv x := by
    ext; simp [bkRescale2_def, mul_div_cancel_left₀ _ (sq_pos_of_pos hα).ne']
  right_inv y := by
    ext; simp [bkRescale2_def, mul_div_cancel₀ _ (sq_pos_of_pos hα).ne']
  map_rel_iff' {x₁ x₂} := by
    change bkRescale2 α x₁.1 ≤ bkRescale2 α x₂.1 ↔ x₁.1 ≤ x₂.1
    exact (bkRescale2_strictMono hα).le_iff_le

@[simp]
lemma bkRescale2OrderIso_coe {α : ℝ} (hα : 0 < α) (x : Ico (0 : ℝ) 1) :
    ((bkRescale2OrderIso hα x : Ico 0 (α ^ 2)) : ℝ) = bkRescale2 α x.1 := rfl

/-- Exact pointwise conjugacy between `bkMap α` on `[0, 1)` and `T*_2` on `I₂ = [0, α^2)` via
`bkRescale2 α` (`eq7.5`). -/
theorem bkRescale2_inducedMap {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0)
    {x : ℝ} (hx : x ∈ Ico 0 1) :
    bkRescale2 α (bkMap α x) = inducedMap (bkMap α) (Ico 0 (α ^ 2)) (bkRescale2 α x) := by
  have hy : bkRescale2 α x ∈ Ico 0 (α ^ 2) := (bkRescale2_bijOn hα.1).mapsTo hx
  rw [inducedMap_bkMap_I2_eq hα hroot hy]
  have hsq : 0 < α ^ 2 := sq_pos_of_pos hα.1
  by_cases h1 : x < 1 - α
  · have hmem : bkRescale2 α x ∈ Ico 0 (α ^ 2 - α ^ 3) := by
      simp only [bkRescale2_def, mem_Ico]
      exact ⟨mul_nonneg hsq.le hx.1, by nlinarith⟩
    rw [bkMap_of_mem_left hx.1 h1, ite_eq_left hmem, bkRescale2_def, bkRescale2_def]
    ring
  · push Not at h1
    have hn1 : bkRescale2 α x ∉ Ico 0 (α ^ 2 - α ^ 3) := by
      simp only [bkRescale2_def, mem_Ico, not_and, not_lt]
      intro _; nlinarith
    by_cases h2 : x < 1 - α ^ 2
    · have hmem : bkRescale2 α x ∈ Ico (α ^ 2 - α ^ 3) (α ^ 2 - α ^ 4) := by
        simp only [bkRescale2_def, mem_Ico]
        exact ⟨by nlinarith, by nlinarith⟩
      rw [bkMap_of_mem_mid h1 h2, ite_eq_right hn1, ite_eq_left hmem,
        bkRescale2_def, bkRescale2_def]
      ring
    · push Not at h2
      have hn2 : bkRescale2 α x ∉ Ico (α ^ 2 - α ^ 3) (α ^ 2 - α ^ 4) := by
        simp only [bkRescale2_def, mem_Ico, not_and, not_lt]
        intro _; nlinarith
      rw [bkMap_of_mem_right hα h2, ite_eq_right hn1, ite_eq_right hn2,
        bkRescale2_def, bkRescale2_def]
      ring

/-- Exact `Function.Semiconj` between `bkMapSubtype` on `[0, 1)` and `inducedMapSubtype` on
`I₂ = [0, α^2)` via `bkRescale2OrderIso`. -/
theorem semiconj_bkRescale2 {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hroot : bkPoly α = 0) :
    Function.Semiconj (bkRescale2OrderIso hα.1) (bkMapSubtype hα)
      (inducedMapSubtype (bkMap α) (Ico 0 (α ^ 2))) := by
  intro x
  ext
  have hα0 : 0 < α := hα.1
  have hy : bkRescale2 α x.1 ∈ Ico 0 (α ^ 2) := (bkRescale2_bijOn hα0).mapsTo x.2
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (bkMap α)^[n] (bkRescale2 α x.1) ∈ Ico 0 (α ^ 2) := by
    by_cases h1 : bkRescale2 α x.1 < α ^ 2 - α ^ 3
    · refine ⟨4, by norm_num, ?_⟩
      obtain ⟨_, _, _, hs4⟩ := bkMap_I2_left_orbit hα hroot hy.1 h1
      rw [hs4]
      exact ⟨by linarith [hy.1, pow_pos hα.1 3], by linarith⟩
    · push Not at h1
      by_cases h2 : bkRescale2 α x.1 < α ^ 2 - α ^ 4
      · refine ⟨6, by norm_num, ?_⟩
        obtain ⟨_, _, _, _, _, hs6⟩ := bkMap_I2_mid_orbit hα hroot h1 h2
        rw [hs6]
        exact ⟨by linarith [hy.1, pow_pos hα.1 4], by linarith⟩
      · push Not at h2
        refine ⟨5, by norm_num, ?_⟩
        obtain ⟨_, _, _, _, hs5⟩ := bkMap_I2_right_orbit hα hroot h2 hy.2
        rw [hs5]
        have hpow4_lt : α ^ 4 < α ^ 2 := by
          have hsq1 : α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
          nlinarith [sq_pos_of_pos hα.1, hsq1]
        exact ⟨by linarith, by linarith [hy.2, hpow4_lt]⟩
  change ((bkRescale2OrderIso hα0 (bkMapSubtype hα x) : Ico 0 (α ^ 2)) : ℝ) =
    (inducedMapSubtype (bkMap α) (Ico 0 (α ^ 2)) (bkRescale2OrderIso hα0 x)).1
  rw [bkRescale2OrderIso_coe, bkMapSubtype_coe,
    inducedMapSubtype_coe_of_exists _ (by simpa [bkRescale2OrderIso_coe] using hex),
    bkRescale2OrderIso_coe]
  exact bkRescale2_inducedMap hα hroot x.2

end InducedMapI2

end Papers.arxiv_2404_00078

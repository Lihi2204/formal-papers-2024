module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "A piecewise contractive
   map on triangles", arXiv:2408.16019, https://arxiv.org/abs/2408.16019. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2408_16019.IsoscelesGeometry

import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Complete $k$-Bounce Periodic-Orbit Family in Isosceles Triangles

Closed-form $k$-bounce periodic orbits (`kBouncePt α k`) of `projMap` and `boundaryProjMap` on
`isoscelesArrangement α`, golden-ratio threshold characterization for the $k = 0$ period-$4$ orbit
across all obtuse, right, and moderately acute apex angles, exact minimal-period formulas
(`kBouncePeriod k`), and universal existence of periodic orbits outside $\Omega$ for every
$\alpha \in (0, \pi)$, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16019.kBounceLegCoord`, `Papers.arxiv_2408_16019.kBounceBaseCoord`,
  `Papers.arxiv_2408_16019.kBouncePt`, `Papers.arxiv_2408_16019.kBouncePeriod`,
  `Papers.arxiv_2408_16019.IsKBounceAdmissible`.
* `Papers.arxiv_2408_16019.isKBounceAdmissible_zero_iff_sin_gt`,
  `Papers.arxiv_2408_16019.isKBounceAdmissible_zero_of_pi_div_two_le`,
  `Papers.arxiv_2408_16019.minimalPeriod_kBouncePt_zero_of_sin_gt`.
* `Papers.arxiv_2408_16019.minimalPeriod_kBouncePt`,
  `Papers.arxiv_2408_16019.exists_periodicPt_isoscelesArrangement`.

## Source correspondence

* `main.tex` (`\label{sec3}`, lines 240--255): periodic-orbit
  branches of $T$ on isosceles triangles across $\alpha \in (0, \pi)$ underlying
  `\label{lem6}` and `\label{prop3}`.
-/

public section
noncomputable section

open Affine EuclideanGeometry Module Set
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2408_16019

/-! ### Complete $k$-bounce periodic-orbit family on `isoscelesArrangement α` -/

/-- Exact leg coordinate $u_1(\alpha, k) = \sin^2\beta / (1 + \cos^k\alpha \cos^2\beta)$
of the first leg hit in a $k$-bounce periodic orbit starting from `basePt (w₀(α, k))`. -/
def kBounceLegCoord (α : ℝ) (k : ℕ) : ℝ :=
  Real.sin (isoscelesBaseAngle α) ^ 2 /
    (1 + Real.cos α ^ k * Real.cos (isoscelesBaseAngle α) ^ 2)

theorem kBounceLegCoord_def (α : ℝ) (k : ℕ) :
    kBounceLegCoord α k =
      Real.sin (isoscelesBaseAngle α) ^ 2 /
        (1 + Real.cos α ^ k * Real.cos (isoscelesBaseAngle α) ^ 2) := by rfl

/-- Exact base coordinate $w_0(\alpha, k) = u_1(\alpha, k) \cos^k\alpha \cos\beta$ of the
$k$-bounce periodic orbit on `openEdge 0`. -/
def kBounceBaseCoord (α : ℝ) (k : ℕ) : ℝ :=
  kBounceLegCoord α k * Real.cos α ^ k * Real.cos (isoscelesBaseAngle α)

theorem kBounceBaseCoord_def (α : ℝ) (k : ℕ) :
    kBounceBaseCoord α k =
      kBounceLegCoord α k * Real.cos α ^ k * Real.cos (isoscelesBaseAngle α) := by rfl

/-- Initial base point `basePt (kBounceBaseCoord α k)` of the $k$-bounce periodic orbit. -/
def kBouncePt (α : ℝ) (k : ℕ) : Plane2D :=
  basePt (kBounceBaseCoord α k)

theorem kBouncePt_def (α : ℝ) (k : ℕ) :
    kBouncePt α k = basePt (kBounceBaseCoord α k) := by rfl

/-- Minimal period of an admissible $k$-bounce periodic orbit: `4` when `k = 0`, `k + 2` when `k`
is odd, and `2 * k + 4` when `k` is positive even. -/
def kBouncePeriod (k : ℕ) : ℕ :=
  if k = 0 then 4 else if Odd k then k + 2 else 2 * k + 4

theorem kBouncePeriod_def (k : ℕ) :
    kBouncePeriod k = if k = 0 then 4 else if Odd k then k + 2 else 2 * k + 4 := by rfl

@[simp] theorem kBouncePeriod_zero : kBouncePeriod 0 = 4 := by simp [kBouncePeriod_def]
@[simp] theorem kBouncePeriod_one : kBouncePeriod 1 = 3 := by simp [kBouncePeriod_def]
@[simp] theorem kBouncePeriod_two : kBouncePeriod 2 = 8 := by simp [kBouncePeriod_def]

theorem kBouncePeriod_of_odd {k : ℕ} (hk : Odd k) : kBouncePeriod k = k + 2 := by
  have hne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk.pos
  simp [kBouncePeriod_def, hne, hk]

theorem kBouncePeriod_of_even_pos {k : ℕ} (hk0 : 0 < k) (hke : Even k) :
    kBouncePeriod k = 2 * k + 4 := by
  have hno : ¬Odd k := Nat.not_odd_iff_even.mpr hke
  simp [kBouncePeriod_def, hk0.ne', hno]

theorem three_le_kBouncePeriod (k : ℕ) : 3 ≤ kBouncePeriod k := by
  rw [kBouncePeriod_def]
  split_ifs with h0 ho
  · omega
  · have := ho.pos; omega
  · have hk0 : 0 < k := Nat.pos_of_ne_zero h0
    omega

/-- Exact admissibility predicate for the $k$-bounce periodic orbit at angle `α`. When `k = 0`,
`kBounceLegCoord α 0 < isoscelesLegBisectorCoord α` (equivalently
$\sin(\alpha/2) > (\sqrt{5}-1)/2$). When `k ≥ 1`, `α < π / 2` and the $k$-th and $(k-1)$-th leg
hits straddle the leg bisector point. -/
def IsKBounceAdmissible (α : ℝ) (k : ℕ) : Prop :=
  if k = 0 then
    kBounceLegCoord α 0 < isoscelesLegBisectorCoord α
  else
    α < π / 2 ∧
      kBounceLegCoord α k * Real.cos α ^ k < isoscelesLegBisectorCoord α ∧
      isoscelesLegBisectorCoord α < kBounceLegCoord α k * Real.cos α ^ (k - 1)

theorem isKBounceAdmissible_zero_iff (α : ℝ) :
    IsKBounceAdmissible α 0 ↔ kBounceLegCoord α 0 < isoscelesLegBisectorCoord α := by
  simp [IsKBounceAdmissible]

theorem isKBounceAdmissible_succ_iff (α : ℝ) (k : ℕ) (hk : 0 < k) :
    IsKBounceAdmissible α k ↔
      α < π / 2 ∧
      kBounceLegCoord α k * Real.cos α ^ k < isoscelesLegBisectorCoord α ∧
      isoscelesLegBisectorCoord α < kBounceLegCoord α k * Real.cos α ^ (k - 1) := by
  simp [IsKBounceAdmissible, hk.ne']

theorem kBounceLegCoord_zero (α : ℝ) :
    kBounceLegCoord α 0 = Real.cos (α / 2) ^ 2 / (1 + Real.sin (α / 2) ^ 2) := by
  rw [kBounceLegCoord_def, pow_zero, one_mul, sin_isoscelesBaseAngle, cos_isoscelesBaseAngle]

theorem kBounceBaseCoord_zero (α : ℝ) :
    kBounceBaseCoord α 0 =
      Real.cos (α / 2) ^ 2 * Real.sin (α / 2) / (1 + Real.sin (α / 2) ^ 2) := by
  rw [kBounceBaseCoord_def, kBounceLegCoord_zero, pow_zero, mul_one, cos_isoscelesBaseAngle]
  ring

theorem kBounceLegCoord_zero_sub_bisector_eq (α : ℝ)
    (h2 : 1 + 2 * Real.sin (α / 2) ≠ 0) :
    kBounceLegCoord α 0 - isoscelesLegBisectorCoord α =
      (1 - Real.sin (α / 2) - Real.sin (α / 2) ^ 2) * (2 * Real.sin (α / 2)) /
        ((1 + Real.sin (α / 2) ^ 2) * (1 + 2 * Real.sin (α / 2))) := by
  rw [kBounceLegCoord_zero, isoscelesLegBisectorCoord_def]
  have hsc : Real.cos (α / 2) ^ 2 = 1 - Real.sin (α / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have h1 : 1 + Real.sin (α / 2) ^ 2 ≠ 0 := by positivity
  rw [hsc]
  field_simp [h1, h2]
  ring

/-- Golden-ratio threshold characterization for `IsKBounceAdmissible α 0`: holds iff
$\sin(\alpha / 2) > (\sqrt{5} - 1) / 2$ (in particular, for all $\alpha \in [\pi / 2, \pi)$). -/
theorem isKBounceAdmissible_zero_iff_sin_gt {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) :
    IsKBounceAdmissible α 0 ↔ (√5 - 1) / 2 < Real.sin (α / 2) := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2ne : 1 + 2 * Real.sin (α / 2) ≠ 0 := by positivity
  rw [isKBounceAdmissible_zero_iff, ← sub_neg, kBounceLegCoord_zero_sub_bisector_eq α h2ne]
  have hden : 0 < (1 + Real.sin (α / 2) ^ 2) * (1 + 2 * Real.sin (α / 2)) := by positivity
  have hnum : 0 < 2 * Real.sin (α / 2) := by positivity
  have hfact : 1 - Real.sin (α / 2) - Real.sin (α / 2) ^ 2 =
      -((Real.sin (α / 2) - (√5 - 1) / 2) * (Real.sin (α / 2) + (√5 + 1) / 2)) := by
    have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination -1 / 4 * h5
  rw [div_neg_iff]
  constructor
  · rintro (⟨hpos, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · have hf : 1 - Real.sin (α / 2) - Real.sin (α / 2) ^ 2 < 0 :=
        neg_of_mul_neg_left hneg hnum.le
      rw [hfact, neg_lt_zero] at hf
      have h5pos : 0 < Real.sin (α / 2) + (√5 + 1) / 2 := by positivity
      linarith [pos_of_mul_pos_left hf h5pos.le]
  · intro hgt
    right
    have hf : 1 - Real.sin (α / 2) - Real.sin (α / 2) ^ 2 < 0 := by
      rw [hfact, neg_lt_zero]
      have h5pos : 0 < Real.sin (α / 2) + (√5 + 1) / 2 := by positivity
      exact mul_pos (sub_pos.mpr hgt) h5pos
    exact ⟨mul_neg_of_neg_of_pos hf hnum, hden⟩

theorem isKBounceAdmissible_zero_of_pi_div_two_le {α : ℝ} (hα0 : 0 < α) (hαpi : α < π)
    (hge : π / 2 ≤ α) : IsKBounceAdmissible α 0 := by
  rw [isKBounceAdmissible_zero_iff_sin_gt hα0 hαpi]
  have hs_ge : Real.sin (π / 4) ≤ Real.sin (α / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  rw [Real.sin_pi_div_four] at hs_ge
  have h5 : √5 < 2.3 :=
    by nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h2 : 1.4 < √2 :=
    by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

theorem kBounceLegCoord_pos_and_lt_one {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) (k : ℕ)
    (hcos : 0 ≤ Real.cos α) :
    0 < kBounceLegCoord α k ∧ kBounceLegCoord α k < 1 := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hden : 0 < 1 + Real.cos α ^ k * Real.cos (isoscelesBaseAngle α) ^ 2 := by positivity
  have hnum : 0 < Real.sin (isoscelesBaseAngle α) ^ 2 := by
    rw [sin_isoscelesBaseAngle]; exact pow_pos hc 2
  have hlt : Real.sin (isoscelesBaseAngle α) ^ 2 < 1 := by
    rw [sin_isoscelesBaseAngle]
    nlinarith [Real.sin_sq_add_cos_sq (α / 2), pow_pos hs 2]
  have hnn : 0 ≤ Real.cos α ^ k * Real.cos (isoscelesBaseAngle α) ^ 2 :=
    mul_nonneg (pow_nonneg hcos k) (sq_nonneg _)
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

private theorem cos_pos_of_lt_pi_div_two {α : ℝ} (hα0 : 0 < α) (hαlt : α < π / 2) :
    0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαlt⟩

private theorem cos_lt_one_of_pos_lt_pi {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) :
    Real.cos α < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα0.le, hαpi.le⟩ hα0

private theorem neg_one_lt_cos_of_pos_lt_pi {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) :
    -1 < Real.cos α := by
  rw [← Real.cos_pi]
  exact Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hαpi

theorem denom_pos_of_mem_Ioo {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) (k : ℕ) :
    0 < 1 + Real.cos α ^ k * Real.cos (isoscelesBaseAngle α) ^ 2 := by
  have habs : |Real.cos α| < 1 := abs_lt.mpr
    ⟨neg_one_lt_cos_of_pos_lt_pi hα0 hαpi, cos_lt_one_of_pos_lt_pi hα0 hαpi⟩
  have hp : |Real.cos α ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) habs.le
  have hpow : -1 < Real.cos α ^ k := by
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · have hlt : |Real.cos α| ^ k < 1 := pow_lt_one₀ (abs_nonneg _) habs hk0
      rw [← abs_pow] at hlt
      linarith [(abs_lt.mp hlt).1]
  have hcb_le : Real.cos (isoscelesBaseAngle α) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hcb_nn : 0 ≤ Real.cos (isoscelesBaseAngle α) ^ 2 := sq_nonneg _
  have hprod : -1 < Real.cos α ^ k * Real.cos (isoscelesBaseAngle α) ^ 2 := by
    by_cases hneg : Real.cos α ^ k < 0
    · nlinarith
    · exact lt_of_lt_of_le (by norm_num) (mul_nonneg (not_lt.mp hneg) hcb_nn)
  linarith

private theorem kBounce_step_eq_of_mem_Ioo {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) (k : ℕ) :
    Real.sin (isoscelesBaseAngle α) ^ 2 - kBounceBaseCoord α k * Real.cos (isoscelesBaseAngle α) =
      kBounceLegCoord α k := by
  have hden : 1 + Real.cos α ^ k * Real.cos (isoscelesBaseAngle α) ^ 2 ≠ 0 :=
    (denom_pos_of_mem_Ioo hα0 hαpi k).ne'
  rw [kBounceBaseCoord_def, kBounceLegCoord_def]
  field_simp [hden]; ring

private theorem kBounce_zero_orbit_step1 {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).projMap (kBouncePt α 0) =
      leftLegPt α hα0 hαpi (kBounceLegCoord α 0) := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hw0 : 0 < kBounceBaseCoord α 0 := by rw [kBounceBaseCoord_zero]; positivity
  rw [kBouncePt_def, projMap_basePt_of_pos hα0 hαpi hw0, kBounce_step_eq_of_mem_Ioo hα0 hαpi 0]

private theorem kBounce_zero_orbit_step2 {α : ℝ} (hα0 : 0 < α) (hαpi : α < π)
    (hadm : IsKBounceAdmissible α 0) :
    (isoscelesArrangement α hα0 hαpi).projMap (leftLegPt α hα0 hαpi (kBounceLegCoord α 0)) =
      basePt (-kBounceBaseCoord α 0) := by
  have hc : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hu_pos : 0 < kBounceLegCoord α 0 := by rw [kBounceLegCoord_zero]; positivity
  have hu_lt : kBounceLegCoord α 0 < isoscelesLegBisectorCoord α :=
    (isKBounceAdmissible_zero_iff α).mp hadm
  rw [projMap_leftLegPt_of_mem_Ioo_upper hα0 hαpi ⟨hu_pos, hu_lt⟩]
  congr 1; rw [kBounceBaseCoord_def, pow_zero, mul_one]; ring

private theorem kBounce_zero_orbit_step1_boundary {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) :
    (isoscelesArrangement α hα0 hαpi).boundaryProjMap (kBouncePt α 0) =
      leftLegPt α hα0 hαpi (kBounceLegCoord α 0) := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hw0 : 0 < kBounceBaseCoord α 0 := by rw [kBounceBaseCoord_zero]; positivity
  have hw1 : kBounceBaseCoord α 0 < Real.sin (α / 2) := by
    rw [kBounceBaseCoord_zero]
    have hlt : Real.cos (α / 2) ^ 2 / (1 + Real.sin (α / 2) ^ 2) < 1 :=
      (div_lt_one (by positivity)).mpr
        (by nlinarith [Real.sin_sq_add_cos_sq (α / 2), pow_pos hs 2])
    have heq : Real.cos (α / 2) ^ 2 * Real.sin (α / 2) / (1 + Real.sin (α / 2) ^ 2) =
        (Real.cos (α / 2) ^ 2 / (1 + Real.sin (α / 2) ^ 2)) * Real.sin (α / 2) := by ring
    rw [heq]; nlinarith
  have himg_pos : 0 < kBounceLegCoord α 0 := by rw [kBounceLegCoord_zero]; positivity
  have himg_lt1 : kBounceLegCoord α 0 < 1 := by
    rw [kBounceLegCoord_zero]
    exact (div_lt_one (by positivity)).mpr
      (by nlinarith [Real.sin_sq_add_cos_sq (α / 2), pow_pos hs 2])
  have himg : Real.sin (isoscelesBaseAngle α) ^ 2 -
      kBounceBaseCoord α 0 * Real.cos (isoscelesBaseAngle α) ∈ Icc (0 : ℝ) 1 := by
    rw [kBounce_step_eq_of_mem_Ioo hα0 hαpi 0]
    exact ⟨himg_pos.le, himg_lt1.le⟩
  rw [kBouncePt_def, boundaryProjMap_basePt_of_pos hα0 hαpi hw0 hw1 himg,
    kBounce_step_eq_of_mem_Ioo hα0 hαpi 0]

private theorem kBounce_zero_orbit_step2_boundary {α : ℝ} (hα0 : 0 < α) (hαpi : α < π)
    (hadm : IsKBounceAdmissible α 0) :
    (isoscelesArrangement α hα0 hαpi).boundaryProjMap (leftLegPt α hα0 hαpi (kBounceLegCoord α 0)) =
      basePt (-kBounceBaseCoord α 0) := by
  have hc : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hu_pos : 0 < kBounceLegCoord α 0 := by rw [kBounceLegCoord_zero]; positivity
  have hu_lt : kBounceLegCoord α 0 < isoscelesLegBisectorCoord α :=
    (isKBounceAdmissible_zero_iff α).mp hadm
  rw [boundaryProjMap_leftLegPt_of_mem_Ioo_upper hα0 hαpi ⟨hu_pos, hu_lt⟩]
  congr 1; rw [kBounceBaseCoord_def, pow_zero, mul_one]; ring

/-- Period-$4$ orbit theorem for `IsKBounceAdmissible α 0` (i.e. $\sin(\alpha / 2) >
(\sqrt{5} - 1) / 2$, covering all right and obtuse isosceles triangles): `kBouncePt α 0` lies in
$\partial Q \setminus \Omega$ (and $\partial Q \setminus \Omega_{\partial Q}$) and has exact
minimal period `4` under both `projMap` and `boundaryProjMap`. -/
theorem minimalPeriod_kBouncePt_zero_of_sin_gt {α : ℝ} (hα0 : 0 < α) (hαpi : α < π)
    (hadm : IsKBounceAdmissible α 0) :
    kBouncePt α 0 ∈ (isoscelesArrangement α hα0 hαpi).boundary ∧
    kBouncePt α 0 ∉ (isoscelesArrangement α hα0 hαpi).preimageClosure ∧
    kBouncePt α 0 ∉ (isoscelesArrangement α hα0 hαpi).boundaryPreimageClosure ∧
    Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap (kBouncePt α 0) = 4 ∧
    Function.minimalPeriod
      (isoscelesArrangement α hα0 hαpi).boundaryProjMap (kBouncePt α 0) = 4 := by
  set B := isoscelesArrangement α hα0 hαpi
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hw0 : 0 < kBounceBaseCoord α 0 := by rw [kBounceBaseCoord_zero]; positivity
  have hw1 : kBounceBaseCoord α 0 < Real.sin (α / 2) := by
    rw [kBounceBaseCoord_zero]
    have hlt : Real.cos (α / 2) ^ 2 / (1 + Real.sin (α / 2) ^ 2) < 1 :=
      (div_lt_one (by positivity)).mpr
        (by nlinarith [Real.sin_sq_add_cos_sq (α / 2), pow_pos hs 2])
    have heq : Real.cos (α / 2) ^ 2 * Real.sin (α / 2) / (1 + Real.sin (α / 2) ^ 2) =
        (Real.cos (α / 2) ^ 2 / (1 + Real.sin (α / 2) ^ 2)) * Real.sin (α / 2) := by ring
    rw [heq]; nlinarith
  have hu_pos : 0 < kBounceLegCoord α 0 := by rw [kBounceLegCoord_zero]; positivity
  have hu_lt1 : kBounceLegCoord α 0 < 1 :=
    (isKBounceAdmissible_zero_iff α).mp hadm |>.trans (isoscelesLegBisectorCoord_mem_Ioo hα0 hαpi).2
  have hmem0 : kBouncePt α 0 ∈ B.openEdge 0 := by
    rw [kBouncePt_def, basePt_mem_openEdge_zero_iff]; exact ⟨by linarith, hw1⟩
  have hmemB : kBouncePt α 0 ∈ B.boundary := B.openEdge_subset_boundary 0 hmem0
  have h1 := kBounce_zero_orbit_step1 hα0 hαpi
  have h2 := kBounce_zero_orbit_step2 hα0 hαpi hadm
  have h3 : B.projMap (basePt (-kBounceBaseCoord α 0)) =
      rightLegPt α hα0 hαpi (kBounceLegCoord α 0) := by
    have hr := isoscelesArrangement_projMap_reflectX α hα0 hαpi (kBouncePt α 0)
    rw [kBouncePt_def, reflectX_basePt] at hr
    rw [hr, ← kBouncePt_def, h1, reflectX_leftLegPt]
  have h4 : B.projMap (rightLegPt α hα0 hαpi (kBounceLegCoord α 0)) = kBouncePt α 0 := by
    have hr := isoscelesArrangement_projMap_reflectX α hα0 hαpi
      (leftLegPt α hα0 hαpi (kBounceLegCoord α 0))
    rw [reflectX_leftLegPt] at hr
    rw [hr, h2, reflectX_basePt, neg_neg, ← kBouncePt_def]
  have hb1 := kBounce_zero_orbit_step1_boundary hα0 hαpi
  have hb2 := kBounce_zero_orbit_step2_boundary hα0 hαpi hadm
  have hb3 : B.boundaryProjMap (basePt (-kBounceBaseCoord α 0)) =
      rightLegPt α hα0 hαpi (kBounceLegCoord α 0) := by
    have hr := isoscelesArrangement_boundaryProjMap_reflectX α hα0 hαpi (kBouncePt α 0)
    rw [kBouncePt_def, reflectX_basePt] at hr
    rw [hr, ← kBouncePt_def, hb1, reflectX_leftLegPt]
  have hb4 : B.boundaryProjMap (rightLegPt α hα0 hαpi (kBounceLegCoord α 0)) = kBouncePt α 0 := by
    have hr := isoscelesArrangement_boundaryProjMap_reflectX α hα0 hαpi
      (leftLegPt α hα0 hαpi (kBounceLegCoord α 0))
    rw [reflectX_leftLegPt] at hr
    rw [hr, hb2, reflectX_basePt, neg_neg, ← kBouncePt_def]
  have hper_p : Function.IsPeriodicPt B.projMap 4 (kBouncePt α 0) := by
    change B.projMap (B.projMap (B.projMap (B.projMap (kBouncePt α 0)))) = kBouncePt α 0
    rw [h1, h2, h3, h4]
  have hper_b : Function.IsPeriodicPt B.boundaryProjMap 4 (kBouncePt α 0) := by
    change B.boundaryProjMap (B.boundaryProjMap (B.boundaryProjMap
      (B.boundaryProjMap (kBouncePt α 0)))) = kBouncePt α 0
    rw [hb1, hb2, hb3, hb4]
  have hne1 : B.projMap^[1] (kBouncePt α 0) ≠ kBouncePt α 0 := by
    rw [Function.iterate_one, h1]
    intro heq
    exact (B.disjoint_openEdge (by decide : (2 : Fin 3) ≠ 0)).le_bot
      ⟨leftLegPt_mem_openEdge_two_iff.mpr ⟨hu_pos, hu_lt1⟩, heq ▸ hmem0⟩
  have hne2 : B.projMap^[2] (kBouncePt α 0) ≠ kBouncePt α 0 := by
    change B.projMap (B.projMap (kBouncePt α 0)) ≠ kBouncePt α 0
    rw [h1, h2, kBouncePt_def, ne_eq, basePt_eq_basePt_iff]; linarith
  have hne3 : B.projMap^[3] (kBouncePt α 0) ≠ kBouncePt α 0 := by
    change B.projMap (B.projMap (B.projMap (kBouncePt α 0))) ≠ kBouncePt α 0
    rw [h1, h2, h3]
    intro heq
    exact (B.disjoint_openEdge (by decide : (1 : Fin 3) ≠ 0)).le_bot
      ⟨rightLegPt_mem_openEdge_one_iff.mpr ⟨hu_pos, hu_lt1⟩, heq ▸ hmem0⟩
  have hmp_p : Function.minimalPeriod B.projMap (kBouncePt α 0) = 4 := by
    have hle := hper_p.minimalPeriod_le (by omega)
    have hpos : 0 < Function.minimalPeriod B.projMap (kBouncePt α 0) :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨4, by omega, hper_p⟩
    have hspec : B.projMap^[Function.minimalPeriod B.projMap (kBouncePt α 0)] (kBouncePt α 0) =
        kBouncePt α 0 := Function.isPeriodicPt_minimalPeriod B.projMap (kBouncePt α 0)
    rcases (by omega : Function.minimalPeriod B.projMap (kBouncePt α 0) = 1 ∨
        Function.minimalPeriod B.projMap (kBouncePt α 0) = 2 ∨
        Function.minimalPeriod B.projMap (kBouncePt α 0) = 3 ∨
        Function.minimalPeriod B.projMap (kBouncePt α 0) = 4) with hm | hm | hm | hm
    · exact absurd (hm ▸ hspec) hne1
    · exact absurd (hm ▸ hspec) hne2
    · exact absurd (hm ▸ hspec) hne3
    · exact hm
  have hneb1 : B.boundaryProjMap^[1] (kBouncePt α 0) ≠ kBouncePt α 0 := by
    rw [Function.iterate_one, hb1]
    intro heq
    exact (B.disjoint_openEdge (by decide : (2 : Fin 3) ≠ 0)).le_bot
      ⟨leftLegPt_mem_openEdge_two_iff.mpr ⟨hu_pos, hu_lt1⟩, heq ▸ hmem0⟩
  have hneb2 : B.boundaryProjMap^[2] (kBouncePt α 0) ≠ kBouncePt α 0 := by
    change B.boundaryProjMap (B.boundaryProjMap (kBouncePt α 0)) ≠ kBouncePt α 0
    rw [hb1, hb2, kBouncePt_def, ne_eq, basePt_eq_basePt_iff]; linarith
  have hneb3 : B.boundaryProjMap^[3] (kBouncePt α 0) ≠ kBouncePt α 0 := by
    change B.boundaryProjMap (B.boundaryProjMap (B.boundaryProjMap (kBouncePt α 0))) ≠
      kBouncePt α 0
    rw [hb1, hb2, hb3]
    intro heq
    exact (B.disjoint_openEdge (by decide : (1 : Fin 3) ≠ 0)).le_bot
      ⟨rightLegPt_mem_openEdge_one_iff.mpr ⟨hu_pos, hu_lt1⟩, heq ▸ hmem0⟩
  have hmp_b : Function.minimalPeriod B.boundaryProjMap (kBouncePt α 0) = 4 := by
    have hle := hper_b.minimalPeriod_le (by omega)
    have hpos : 0 < Function.minimalPeriod B.boundaryProjMap (kBouncePt α 0) :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨4, by omega, hper_b⟩
    have hspec : B.boundaryProjMap^[Function.minimalPeriod B.boundaryProjMap (kBouncePt α 0)]
        (kBouncePt α 0) = kBouncePt α 0 :=
      Function.isPeriodicPt_minimalPeriod B.boundaryProjMap (kBouncePt α 0)
    rcases (by omega : Function.minimalPeriod B.boundaryProjMap (kBouncePt α 0) = 1 ∨
        Function.minimalPeriod B.boundaryProjMap (kBouncePt α 0) = 2 ∨
        Function.minimalPeriod B.boundaryProjMap (kBouncePt α 0) = 3 ∨
        Function.minimalPeriod B.boundaryProjMap (kBouncePt α 0) = 4) with hm | hm | hm | hm
    · exact absurd (hm ▸ hspec) hneb1
    · exact absurd (hm ▸ hspec) hneb2
    · exact absurd (hm ▸ hspec) hneb3
    · exact hm
  exact ⟨hmemB, B.notMem_preimageClosure_of_minimalPeriod_ge_two (by omega),
    B.notMem_boundaryPreimageClosure_of_minimalPeriod_ge_two (by omega), hmp_p, hmp_b⟩

private noncomputable def legBouncePt (α : ℝ) (hα0 : 0 < α) (hαpi : α < π)
    (u : ℝ) (r : ℕ) : Plane2D :=
  if Even r then leftLegPt α hα0 hαpi (u * Real.cos α ^ r)
  else rightLegPt α hα0 hαpi (u * Real.cos α ^ r)

private theorem legBouncePt_zero {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) (u : ℝ) :
    legBouncePt α hα0 hαpi u 0 = leftLegPt α hα0 hαpi u := by
  simp [legBouncePt]

private theorem legBouncePt_mem_openEdge {α : ℝ} (hα0 : 0 < α) (hαlt : α < π / 2)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r : ℕ) :
    legBouncePt α hα0 (lt_trans hαlt (by linarith [Real.pi_pos])) u r ∈
      (isoscelesArrangement α hα0 (lt_trans hαlt (by linarith [Real.pi_pos]))).openEdge
        (if Even r then 2 else 1) := by
  have hcos_pos : 0 < Real.cos α := cos_pos_of_lt_pi_div_two hα0 hαlt
  have hcos_lt1 : Real.cos α < 1 :=
    cos_lt_one_of_pos_lt_pi hα0 (lt_trans hαlt (by linarith [Real.pi_pos]))
  have hcoord : u * Real.cos α ^ r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hu0 (pow_pos hcos_pos r), ?_⟩
    have hp : Real.cos α ^ r ≤ 1 := pow_le_one₀ hcos_pos.le hcos_lt1.le
    nlinarith
  by_cases he : Even r
  · simp only [legBouncePt, he, ↓reduceIte, leftLegPt_mem_openEdge_two_iff]; exact hcoord
  · simp only [legBouncePt, he, ↓reduceIte, rightLegPt_mem_openEdge_one_iff]; exact hcoord

private theorem legBouncePt_notMem_openEdge_zero {α : ℝ} (hα0 : 0 < α) (hαlt : α < π / 2)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r : ℕ) :
    legBouncePt α hα0 (lt_trans hαlt (by linarith [Real.pi_pos])) u r ∉
      (isoscelesArrangement α hα0 (lt_trans hαlt (by linarith [Real.pi_pos]))).openEdge 0 := by
  have hαpi : α < π := lt_trans hαlt (by linarith [Real.pi_pos])
  set B := isoscelesArrangement α hα0 hαpi
  have hm := legBouncePt_mem_openEdge hα0 hαlt hu0 hu1 r
  intro h0
  by_cases he : Even r
  · simp only [he, ↓reduceIte] at hm
    exact (B.disjoint_openEdge (by decide : (2 : Fin 3) ≠ 0)).le_bot ⟨hm, h0⟩
  · simp only [he, ↓reduceIte] at hm
    exact (B.disjoint_openEdge (by decide : (1 : Fin 3) ≠ 0)).le_bot ⟨hm, h0⟩

private theorem iterate_projMap_legBouncePt {α : ℝ} (hα0 : 0 < α) (hαlt : α < π / 2)
    {u : ℝ} (hu1 : u < 1) (k : ℕ) (hk : 1 ≤ k)
    (hlow : isoscelesLegBisectorCoord α < u * Real.cos α ^ (k - 1)) :
    ∀ r : ℕ, r ≤ k →
      (isoscelesArrangement α hα0 (lt_trans hαlt (by linarith [Real.pi_pos]))).projMap^[r]
          (leftLegPt α hα0 (lt_trans hαlt (by linarith [Real.pi_pos])) u) =
        legBouncePt α hα0 (lt_trans hαlt (by linarith [Real.pi_pos])) u r := by
  have hαpi : α < π := lt_trans hαlt (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α := cos_pos_of_lt_pi_div_two hα0 hαlt
  have hcos_lt1 : Real.cos α < 1 := cos_lt_one_of_pos_lt_pi hα0 hαpi
  have hb := isoscelesLegBisectorCoord_mem_Ioo hα0 hαpi
  intro r hr
  induction r with
  | zero => simp [legBouncePt_zero]
  | succ r ih =>
    have hrk : r ≤ k - 1 := by omega
    have hpow_ge : Real.cos α ^ (k - 1) ≤ Real.cos α ^ r :=
      pow_le_pow_of_le_one hcos_pos.le hcos_lt1.le hrk
    have hu_pos : 0 < u := by
      have : 0 < u * Real.cos α ^ (k - 1) := hb.1.trans hlow
      exact pos_of_mul_pos_left this (pow_nonneg hcos_pos.le _)
    have hmem_low : u * Real.cos α ^ r ∈ Ioo (isoscelesLegBisectorCoord α) 1 := by
      refine ⟨lt_of_lt_of_le hlow (by nlinarith), ?_⟩
      have hp : Real.cos α ^ r ≤ 1 := pow_le_one₀ hcos_pos.le hcos_lt1.le
      nlinarith
    rw [Function.iterate_succ_apply', ih (by omega)]
    by_cases he : Even r
    · have ho : ¬Even (r + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [legBouncePt, he, ho, ↓reduceIte]
      rw [projMap_leftLegPt_of_mem_Ioo_lower hα0 hαpi hmem_low, pow_succ, mul_assoc]
    · have he1 : Even (r + 1) := by rwa [Nat.even_add_one]
      simp only [legBouncePt, he, he1, ↓reduceIte]
      rw [projMap_rightLegPt_of_mem_Ioo_lower hα0 hαpi hmem_low, pow_succ, mul_assoc]

/-- Half-cycle orbit lemma for an admissible $k$-bounce point (`k ≥ 1`): starting from
`kBouncePt α k = basePt (kBounceBaseCoord α k)`, iterates `1 .. k + 1` stay on the two open leg
edges `openEdge 1 ∪ openEdge 2` (disjoint from `openEdge 0`), and iterate `k + 2` returns to
`basePt ((-1)^k * kBounceBaseCoord α k)` (returning to `+w₀` if `k` is odd and `-w₀` if `k` is
even). -/
private theorem kBounce_halfCycle_of_pos {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {k : ℕ}
    (hk : 1 ≤ k) (hadm : IsKBounceAdmissible α k) :
    (kBouncePt α k ∈ (isoscelesArrangement α hα0 hαpi).openEdge 0) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ k + 1 →
      (isoscelesArrangement α hα0 hαpi).projMap^[r] (kBouncePt α k) ∉
        (isoscelesArrangement α hα0 hαpi).openEdge 0) ∧
    ((isoscelesArrangement α hα0 hαpi).projMap^[k + 2] (kBouncePt α k) =
      if Odd k then kBouncePt α k else basePt (-kBounceBaseCoord α k)) := by
  obtain ⟨hαlt, hup, hlow⟩ := (isKBounceAdmissible_succ_iff α k hk).mp hadm
  set B := isoscelesArrangement α hα0 hαpi
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos α := cos_pos_of_lt_pi_div_two hα0 hαlt
  have hcos_lt1 : Real.cos α < 1 := cos_lt_one_of_pos_lt_pi hα0 hαpi
  have hu_bounds := kBounceLegCoord_pos_and_lt_one hα0 hαpi k hcos_pos.le
  have hw_pos : 0 < kBounceBaseCoord α k := by
    rw [kBounceBaseCoord_def, cos_isoscelesBaseAngle]
    exact mul_pos (mul_pos hu_bounds.1 (pow_pos hcos_pos k)) hs
  have hw_lt : kBounceBaseCoord α k < Real.sin (α / 2) := by
    rw [kBounceBaseCoord_def, cos_isoscelesBaseAngle]
    have hp : Real.cos α ^ k ≤ 1 := pow_le_one₀ hcos_pos.le hcos_lt1.le
    have hmul : kBounceLegCoord α k * Real.cos α ^ k < 1 := by nlinarith
    nlinarith
  have hmem0 : kBouncePt α k ∈ B.openEdge 0 := by
    rw [kBouncePt_def, basePt_mem_openEdge_zero_iff]; exact ⟨by linarith, hw_lt⟩
  have hstep1 : B.projMap (kBouncePt α k) = leftLegPt α hα0 hαpi (kBounceLegCoord α k) := by
    rw [kBouncePt_def, projMap_basePt_of_pos hα0 hαpi hw_pos, kBounce_step_eq_of_mem_Ioo hα0 hαpi k]
  have hlegs := iterate_projMap_legBouncePt hα0 hαlt hu_bounds.2 k hk hlow
  have hleg_eq : ∀ r : ℕ, 1 ≤ r → r ≤ k + 1 →
      B.projMap^[r] (kBouncePt α k) = legBouncePt α hα0 hαpi (kBounceLegCoord α k) (r - 1) := by
    intro r hr1 hrk1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr1
    rw [show m + 1 - 1 = m by omega, Function.iterate_add_apply, Function.iterate_one, hstep1]
    exact hlegs m (by omega)
  have hnot0 : ∀ r : ℕ, 1 ≤ r → r ≤ k + 1 → B.projMap^[r] (kBouncePt α k) ∉ B.openEdge 0 := by
    intro r hr1 hrk1
    rw [hleg_eq r hr1 hrk1]
    exact legBouncePt_notMem_openEdge_zero hα0 hαlt hu_bounds.1 hu_bounds.2 (r - 1)
  have hstep_end : B.projMap^[k + 2] (kBouncePt α k) =
      if Odd k then kBouncePt α k else basePt (-kBounceBaseCoord α k) := by
    rw [show k + 2 = 1 + (k + 1) by omega, Function.iterate_add_apply, Function.iterate_one,
      hleg_eq (k + 1) (by omega) le_rfl, show k + 1 - 1 = k by omega]
    have hmem_up : kBounceLegCoord α k * Real.cos α ^ k ∈ Ioo 0 (isoscelesLegBisectorCoord α) :=
      ⟨mul_pos hu_bounds.1 (pow_pos hcos_pos k), hup⟩
    by_cases ho : Odd k
    · have hne : ¬Even k := Nat.not_even_iff_odd.mpr ho
      simp only [legBouncePt, hne, ho, ↓reduceIte]
      rw [projMap_rightLegPt_of_mem_Ioo_upper hα0 hαpi hmem_up, kBouncePt_def,
        kBounceBaseCoord_def]
    · have he : Even k := Nat.not_odd_iff_even.mp ho
      simp only [legBouncePt, he, ho, ↓reduceIte]
      rw [projMap_leftLegPt_of_mem_Ioo_upper hα0 hαpi hmem_up, kBounceBaseCoord_def]
      congr 1; ring
  exact ⟨hmem0, hnot0, hstep_end⟩

/-- Main periodic-orbit theorem for the complete $k$-bounce family on `isoscelesArrangement α`:
whenever `IsKBounceAdmissible α k` holds, `kBouncePt α k` lies in $\partial Q \setminus \Omega$
(and $\partial Q \setminus \Omega_{\partial Q}$) and has exact minimal period `kBouncePeriod k`
under both `projMap` and `boundaryProjMap`. -/
theorem minimalPeriod_kBouncePt {α : ℝ} (hα0 : 0 < α) (hαpi : α < π) {k : ℕ}
    (hadm : IsKBounceAdmissible α k) :
    kBouncePt α k ∈ (isoscelesArrangement α hα0 hαpi).boundary ∧
    kBouncePt α k ∉ (isoscelesArrangement α hα0 hαpi).preimageClosure ∧
    kBouncePt α k ∉ (isoscelesArrangement α hα0 hαpi).boundaryPreimageClosure ∧
    Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap (kBouncePt α k) =
      kBouncePeriod k ∧
    Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).boundaryProjMap (kBouncePt α k) =
      kBouncePeriod k := by
  by_cases hk0 : k = 0
  · subst hk0; rw [kBouncePeriod_zero]; exact minimalPeriod_kBouncePt_zero_of_sin_gt hα0 hαpi hadm
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    obtain ⟨hαlt, _, _⟩ := (isKBounceAdmissible_succ_iff α k hk).mp hadm
    set B := isoscelesArrangement α hα0 hαpi
    have hacute : B.IsAcuteOrRight := isAcuteOrRight_isoscelesArrangement hα0 hαpi hαlt.le
    obtain ⟨hmem0, hnot0, hhalf⟩ := kBounce_halfCycle_of_pos hα0 hαpi hk hadm
    have hmemB : kBouncePt α k ∈ B.boundary := B.openEdge_subset_boundary 0 hmem0
    have hcos_pos : 0 < Real.cos α := cos_pos_of_lt_pi_div_two hα0 hαlt
    have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hleg_pos := (kBounceLegCoord_pos_and_lt_one hα0 hαpi k hcos_pos.le).1
    have hw_pos : 0 < kBounceBaseCoord α k := by
      rw [kBounceBaseCoord_def, cos_isoscelesBaseAngle]
      exact mul_pos (mul_pos hleg_pos (pow_pos hcos_pos k)) hs
    have hneg_half : B.projMap^[k + 2] (basePt (-kBounceBaseCoord α k)) =
        if Odd k then basePt (-kBounceBaseCoord α k) else kBouncePt α k := by
      have hr := isoscelesArrangement_iterate_projMap_reflectX α hα0 hαpi (k + 2) (kBouncePt α k)
      rw [kBouncePt_def, reflectX_basePt] at hr
      rw [hr, ← kBouncePt_def, hhalf]
      by_cases ho : Odd k
      · simp [ho, kBouncePt_def]
      · simp [ho, kBouncePt_def]
    have hneg_not0 : ∀ r : ℕ, 1 ≤ r → r ≤ k + 1 →
        B.projMap^[r] (basePt (-kBounceBaseCoord α k)) ∉ B.openEdge 0 := by
      intro r hr1 hrk1 hmem
      have hr := isoscelesArrangement_iterate_projMap_reflectX α hα0 hαpi r (kBouncePt α k)
      rw [kBouncePt_def, reflectX_basePt] at hr
      rw [hr, ← kBouncePt_def] at hmem
      have hm := reflectX_mem_isoscelesArrangement_openEdge_iff.mp hmem
      rw [(by decide : -(0 : Fin 3) = 0)] at hm
      exact hnot0 r hr1 hrk1 hm
    have hmp_p : Function.minimalPeriod B.projMap (kBouncePt α k) = kBouncePeriod k := by
      by_cases ho : Odd k
      · rw [kBouncePeriod_of_odd ho]
        have hper : Function.IsPeriodicPt B.projMap (k + 2) (kBouncePt α k) := by
          change B.projMap^[k + 2] (kBouncePt α k) = kBouncePt α k
          rw [hhalf]
          simp [ho]
        have hmin_ge : k + 2 ≤ Function.minimalPeriod B.projMap (kBouncePt α k) := by
          by_contra hlt
          set m := Function.minimalPeriod B.projMap (kBouncePt α k)
          have hm_pos : 0 < m :=
            Function.minimalPeriod_pos_of_mem_periodicPts ⟨k + 2, by omega, hper⟩
          have hspec : B.projMap^[m] (kBouncePt α k) = kBouncePt α k :=
            Function.isPeriodicPt_minimalPeriod B.projMap (kBouncePt α k)
          exact hnot0 m hm_pos (by omega) (hspec.symm ▸ hmem0)
        exact le_antisymm (hper.minimalPeriod_le (by omega)) hmin_ge
      · have he : Even k := Nat.not_odd_iff_even.mp ho
        rw [kBouncePeriod_of_even_pos hk he]
        have hper : Function.IsPeriodicPt B.projMap (2 * k + 4) (kBouncePt α k) := by
          change B.projMap^[2 * k + 4] (kBouncePt α k) = kBouncePt α k
          rw [show 2 * k + 4 = (k + 2) + (k + 2) by omega, Function.iterate_add_apply,
            hhalf]
          simp [ho, hneg_half]
        have hmin_ge : 2 * k + 4 ≤ Function.minimalPeriod B.projMap (kBouncePt α k) := by
          by_contra hlt
          set m := Function.minimalPeriod B.projMap (kBouncePt α k)
          have hm_pos : 0 < m :=
            Function.minimalPeriod_pos_of_mem_periodicPts ⟨2 * k + 4, by omega, hper⟩
          have hspec : B.projMap^[m] (kBouncePt α k) = kBouncePt α k :=
            Function.isPeriodicPt_minimalPeriod B.projMap (kBouncePt α k)
          by_cases hm1 : m ≤ k + 1
          · exact hnot0 m hm_pos hm1 (hspec.symm ▸ hmem0)
          · by_cases hm2 : m = k + 2
            · rw [hm2, hhalf] at hspec
              simp only [ho, ↓reduceIte, kBouncePt_def, basePt_eq_basePt_iff] at hspec
              linarith
            · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k + 3 ≤ m by omega)
              have hd1 : 1 ≤ d + 1 := by omega
              have hdk : d + 1 ≤ k + 1 := by omega
              have heq : B.projMap^[m] (kBouncePt α k) =
                  B.projMap^[d + 1] (basePt (-kBounceBaseCoord α k)) := by
                rw [hd, show k + 3 + d = (d + 1) + (k + 2) by omega,
                  Function.iterate_add_apply, hhalf]
                simp [ho]
              rw [heq] at hspec
              exact hneg_not0 (d + 1) hd1 hdk (hspec.symm ▸ hmem0)
        exact le_antisymm (hper.minimalPeriod_le (by omega)) hmin_ge
    have heq_fn : ∀ n : ℕ, B.boundaryProjMap^[n] (kBouncePt α k) = B.projMap^[n] (kBouncePt α k) :=
      fun n ↦ B.iterate_boundaryProjMap_eq_projMap_of_isAcuteOrRight hacute hmemB n
    have hmp_b : Function.minimalPeriod B.boundaryProjMap (kBouncePt α k) = kBouncePeriod k := by
      have hper_iff : ∀ n : ℕ,
          Function.IsPeriodicPt B.boundaryProjMap n (kBouncePt α k) ↔
          Function.IsPeriodicPt B.projMap n (kBouncePt α k) := fun n ↦ by
        simp only [Function.IsPeriodicPt, Function.IsFixedPt, heq_fn]
      have hper_b : Function.IsPeriodicPt B.boundaryProjMap (kBouncePeriod k) (kBouncePt α k) :=
        (hper_iff _).mpr (hmp_p ▸ Function.isPeriodicPt_minimalPeriod B.projMap (kBouncePt α k))
      have hpos : 0 < kBouncePeriod k := by have := three_le_kBouncePeriod k; omega
      refine le_antisymm (hper_b.minimalPeriod_le hpos) ?_
      have hb_pos : 0 < Function.minimalPeriod B.boundaryProjMap (kBouncePt α k) :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨kBouncePeriod k, hpos, hper_b⟩
      have hspec : Function.IsPeriodicPt B.projMap
          (Function.minimalPeriod B.boundaryProjMap (kBouncePt α k)) (kBouncePt α k) :=
        (hper_iff _).mp (Function.isPeriodicPt_minimalPeriod B.boundaryProjMap (kBouncePt α k))
      exact hmp_p ▸ hspec.minimalPeriod_le hb_pos
    have h3 : 2 ≤ kBouncePeriod k := by have := three_le_kBouncePeriod k; omega
    exact ⟨hmemB, B.notMem_preimageClosure_of_minimalPeriod_ge_two (hmp_p ▸ h3),
      B.notMem_boundaryPreimageClosure_of_minimalPeriod_ge_two (hmp_b ▸ h3), hmp_p, hmp_b⟩

private theorem kBounce_tendsto_zero {α : ℝ} (hα0 : 0 < α) (hαlt : α < π / 2) :
    ∃ k : ℕ, kBounceLegCoord α k * Real.cos α ^ k < isoscelesLegBisectorCoord α := by
  have hαpi : α < π := lt_trans hαlt (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α := cos_pos_of_lt_pi_div_two hα0 hαlt
  have hcos_lt1 : Real.cos α < 1 := cos_lt_one_of_pos_lt_pi hα0 hαpi
  have hb := isoscelesLegBisectorCoord_mem_Ioo hα0 hαpi
  have ht : Filter.Tendsto (fun k : ℕ ↦ Real.cos α ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hcos_pos.le hcos_lt1
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hb.1)).exists
  have hu1 := (kBounceLegCoord_pos_and_lt_one hα0 hαpi k hcos_pos.le).2
  have hmul : kBounceLegCoord α k * Real.cos α ^ k ≤ 1 * Real.cos α ^ k :=
    mul_le_mul_of_nonneg_right hu1.le (pow_nonneg hcos_pos.le k)
  exact ⟨k, lt_of_le_of_lt hmul (by simpa using hk)⟩

/-- Universal existence of periodic orbits across all isosceles triangles: for EVERY
$\alpha \in (0, \pi)$, there exists an admissible $k$ such that `kBouncePt α k` lies in
$\partial Q \setminus \Omega$ (and $\partial Q \setminus \Omega_{\partial Q}$) and is a periodic
point of minimal period at least `3` under both `projMap` and `boundaryProjMap`. -/
theorem exists_periodicPt_isoscelesArrangement (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) :
    ∃ (k : ℕ), IsKBounceAdmissible α k ∧
      kBouncePt α k ∈ (isoscelesArrangement α hα0 hαpi).boundary ∧
      kBouncePt α k ∉ (isoscelesArrangement α hα0 hαpi).preimageClosure ∧
      kBouncePt α k ∉ (isoscelesArrangement α hα0 hαpi).boundaryPreimageClosure ∧
      3 ≤ Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap (kBouncePt α k) ∧
      Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap (kBouncePt α k) =
        kBouncePeriod k ∧
      Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).boundaryProjMap (kBouncePt α k) =
        kBouncePeriod k := by
  by_cases hge : π / 2 ≤ α
  · have hadm := isKBounceAdmissible_zero_of_pi_div_two_le hα0 hαpi hge
    obtain ⟨h1, h2, h3, h4, h5⟩ := minimalPeriod_kBouncePt hα0 hαpi hadm
    exact ⟨0, hadm, h1, h2, h3, by rw [h4, kBouncePeriod_zero]; omega, h4, h5⟩
  · have hαlt : α < π / 2 := lt_of_not_ge hge
    classical
    have hex := kBounce_tendsto_zero hα0 hαlt
    set k := Nat.find hex
    have hk_up : kBounceLegCoord α k * Real.cos α ^ k < isoscelesLegBisectorCoord α :=
      Nat.find_spec hex
    have hadm : IsKBounceAdmissible α k := by
      by_cases hk0 : k = 0
      · rw [hk0, isKBounceAdmissible_zero_iff]
        simpa [hk0] using hk_up
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hprev : isoscelesLegBisectorCoord α ≤
            kBounceLegCoord α (k - 1) * Real.cos α ^ (k - 1) :=
          not_lt.mp (Nat.find_min hex (show k - 1 < k by omega))
        have hcos_pos : 0 < Real.cos α := cos_pos_of_lt_pi_div_two hα0 hαlt
        have hcos_lt1 : Real.cos α < 1 := cos_lt_one_of_pos_lt_pi hα0 hαpi
        have hcb_pos : 0 < Real.cos (isoscelesBaseAngle α) ^ 2 := by
          rw [cos_isoscelesBaseAngle]
          exact pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) 2
        have hpow_lt : Real.cos α ^ k < Real.cos α ^ (k - 1) := by
          have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
          conv_lhs => rw [hk_eq, pow_succ]
          have : 0 < Real.cos α ^ (k - 1) := pow_pos hcos_pos _
          nlinarith
        have hleg_lt : kBounceLegCoord α (k - 1) < kBounceLegCoord α k := by
          rw [kBounceLegCoord_def, kBounceLegCoord_def]
          have hs_pos : 0 < Real.sin (isoscelesBaseAngle α) ^ 2 := by
            rw [sin_isoscelesBaseAngle]
            exact pow_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) 2
          have hd1 : 0 < 1 + Real.cos α ^ k * Real.cos (isoscelesBaseAngle α) ^ 2 := by
            positivity
          have hd2 : 0 < 1 + Real.cos α ^ (k - 1) * Real.cos (isoscelesBaseAngle α) ^ 2 := by
            positivity
          exact div_lt_div_of_pos_left hs_pos hd1 (by nlinarith)
        have hlow : isoscelesLegBisectorCoord α < kBounceLegCoord α k * Real.cos α ^ (k - 1) :=
          lt_of_le_of_lt hprev (mul_lt_mul_of_pos_right hleg_lt (pow_pos hcos_pos _))
        exact (isKBounceAdmissible_succ_iff α k hk1).mpr ⟨hαlt, hk_up, hlow⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := minimalPeriod_kBouncePt hα0 hαpi hadm
    exact ⟨k, hadm, h1, h2, h3, h4.symm ▸ three_le_kBouncePeriod k, h4, h5⟩


end Papers.arxiv_2408_16019

end

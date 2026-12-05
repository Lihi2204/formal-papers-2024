module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolynomialHull.DegreeOne
public import PaperLib.Geometry.Polygon.Convex.Basic
public import Papers.arxiv_2403_14529.PointsPolygon

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.InteriorSector
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Section 4 (Part 1A): Thales Subtended-Angle Characterization on the Unit Circle

Formalization of the Thales angle simplification and $n$-angle sufficiency on $S^1$ in Section 4 of
Marko Slapar, *"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`, lines 515–525):
* Unit-circle configurations `circlePts φ`, cyclic successors `nextAngle φ`, angular gaps `gap φ`,
  Thales centers `hullCircleCenter n φ`, Thales radii `hullCircleRadius n φ`, and regular
  $(n + 1)$-gons `rootsOfUnitySet n`.
* Strict positive convexity `circlePts_isStrictlyPosConvex` of ordered configurations on $S^1$.
* Thales subtended-angle identity `thales_subtended_angle`
  ($\angle z_j z_k z_{j+1} = \Delta_j / 2$), `n`-hull angle characterization
  `mem_polyHullDeg₁_circle_iff_angles`, and $n$-angle sufficiency
  `mem_polyHullDeg₁_circle_iff_angles_erase`.

## Source correspondence

In `main.tex` (Section 4, `arXiv:2403.14529v1`):
* Thales formulas and $n$-angle sufficiency (`main.tex:518–525`):
  `Papers.arxiv_2403_14529.circlePts`, `Papers.arxiv_2403_14529.nextAngle`,
  `Papers.arxiv_2403_14529.gap`, `Papers.arxiv_2403_14529.hullCircleCenter`,
  `Papers.arxiv_2403_14529.hullCircleRadius`, `Papers.arxiv_2403_14529.thales_subtended_angle`,
  `Papers.arxiv_2403_14529.mem_polyHullDeg₁_circle_iff_angles`,
  `Papers.arxiv_2403_14529.mem_polyHullDeg₁_circle_iff_angles_erase`.

## Formalization Notes

None in this module (see `Papers/arxiv_2403_14529/UnitCircleCriteria.lean` and
`README.md#formalization-notes` for Proposition `(ii)` at `main.tex:530`).
-/

public section

namespace Papers.arxiv_2403_14529

open Complex EuclideanGeometry InnerProductGeometry Polygon Set
open scoped EuclideanGeometry Polynomial Real RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 4.1: Points on the Unit Circle, Cyclic Gaps, and Thales Circles -/

/-- Points on the unit circle $z_j = e^{i\varphi_j}$ parameterized by `φ : Fin (n + 1) → ℝ`. -/
@[expose] noncomputable def circlePts {n : ℕ} (φ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℂ :=
  Complex.exp ((φ i : ℂ) * I)

theorem circlePts_def {n : ℕ} (φ : Fin (n + 1) → ℝ) :
    circlePts φ = fun i ↦ Complex.exp ((φ i : ℂ) * I) :=
  rfl

@[simp, grind =]
theorem circlePts_apply {n : ℕ} (φ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    circlePts φ i = Complex.exp ((φ i : ℂ) * I) :=
  rfl

/-- Cyclic successor angle $\varphi_{j+1}$ with $\varphi_{n+1} := \varphi_0 + 2\pi$. -/
@[expose] noncomputable def nextAngle {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if j = Fin.last n then φ 0 + 2 * π else φ (finRotate (n + 1) j)

theorem nextAngle_def {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    nextAngle φ j = if j = Fin.last n then φ 0 + 2 * π else φ (finRotate (n + 1) j) :=
  rfl

@[simp, grind =]
theorem nextAngle_apply {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    nextAngle φ j = if j = Fin.last n then φ 0 + 2 * π else φ (finRotate (n + 1) j) :=
  rfl

/-- Cyclic angular gap $\Delta_j = \varphi_{j+1} - \varphi_j$ around the unit circle. -/
@[expose] noncomputable def gap {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  nextAngle φ j - φ j

theorem gap_def {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    gap φ j = nextAngle φ j - φ j :=
  rfl

@[simp, grind =]
theorem gap_apply {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    gap φ j = nextAngle φ j - φ j :=
  rfl

/-- Center
$c_j = \frac{\sin(n\Delta_j/2)}{\sin((n-1)\Delta_j/2)} e^{i(\varphi_j+\varphi_{j+1})/2}$
of the $j$-th Thales hull circle (`main.tex:521`). -/
@[expose] noncomputable def hullCircleCenter (n : ℕ) (φ : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : ℂ :=
  ((Real.sin ((n : ℝ) * gap φ j / 2) / Real.sin (((n : ℝ) - 1) * gap φ j / 2)) : ℂ) *
    Complex.exp ((((φ j + nextAngle φ j) / 2 : ℝ) : ℂ) * I)

theorem hullCircleCenter_def (n : ℕ) (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    hullCircleCenter n φ j =
      ((Real.sin ((n : ℝ) * gap φ j / 2) / Real.sin (((n : ℝ) - 1) * gap φ j / 2)) : ℂ) *
        Complex.exp ((((φ j + nextAngle φ j) / 2 : ℝ) : ℂ) * I) :=
  rfl

@[simp, grind =]
theorem hullCircleCenter_apply (n : ℕ) (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    hullCircleCenter n φ j =
      ((Real.sin ((n : ℝ) * gap φ j / 2) / Real.sin (((n : ℝ) - 1) * gap φ j / 2)) : ℂ) *
        Complex.exp ((((φ j + nextAngle φ j) / 2 : ℝ) : ℂ) * I) :=
  rfl

/-- Radius $r_j = \frac{\sin(\Delta_j/2)}{\sin((n-1)\Delta_j/2)}$ of the $j$-th Thales hull
circle (`main.tex:523`). -/
@[expose] noncomputable def hullCircleRadius (n : ℕ) (φ : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : ℝ :=
  Real.sin (gap φ j / 2) / Real.sin (((n : ℝ) - 1) * gap φ j / 2)

theorem hullCircleRadius_def (n : ℕ) (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    hullCircleRadius n φ j =
      Real.sin (gap φ j / 2) / Real.sin (((n : ℝ) - 1) * gap φ j / 2) :=
  rfl

@[simp, grind =]
theorem hullCircleRadius_apply (n : ℕ) (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    hullCircleRadius n φ j =
      Real.sin (gap φ j / 2) / Real.sin (((n : ℝ) - 1) * gap φ j / 2) :=
  rfl

/-- Regular $(n + 1)$-gon of $(n + 1)$-th roots of unity on $S^1$. -/
@[expose] noncomputable def rootsOfUnitySet (n : ℕ) : Set ℂ :=
  Set.range (fun k : Fin (n + 1) ↦
    Complex.exp (((2 * π * (k : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I))

theorem rootsOfUnitySet_def (n : ℕ) :
    rootsOfUnitySet n = Set.range (fun k : Fin (n + 1) ↦
      Complex.exp (((2 * π * (k : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I)) :=
  rfl

@[simp, grind =]
theorem mem_rootsOfUnitySet_iff {n : ℕ} {z : ℂ} :
    z ∈ rootsOfUnitySet n ↔
      ∃ k : Fin (n + 1), Complex.exp (((2 * π * (k : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I) = z :=
  Iff.rfl

theorem norm_circlePts {n : ℕ} (φ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ‖circlePts φ i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (φ i)

theorem circlePts_finRotate {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    circlePts φ (finRotate (n + 1) j) = Complex.exp ((nextAngle φ j : ℂ) * I) := by
  rw [nextAngle_apply]
  split_ifs with hj
  · subst hj
    rw [finRotate_last, circlePts_apply, Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
  · rfl

theorem sum_gap_eq_two_pi {n : ℕ} (φ : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), gap φ j = 2 * π := by
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin n, gap φ i.castSucc = φ i.succ - φ i.castSucc := fun i ↦ by
    have hne : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
    have hrot : finRotate (n + 1) i.castSucc = i.succ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (Nat.succ_lt_succ i.isLt))
    rw [gap_apply, nextAngle_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), hrot]
  have hlast : gap φ (Fin.last n) = φ 0 + 2 * π - φ (Fin.last n) := by
    rw [gap_apply, nextAngle_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  rw [Finset.sum_congr rfl (fun i _ ↦ hcast i), hlast]
  have htel : ∀ (m : ℕ) (ψ : Fin (m + 1) → ℝ),
      ∑ i : Fin m, (ψ i.succ - ψ i.castSucc) = ψ (Fin.last m) - ψ 0 := by
    intro m ψ
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun k ↦ ψ k.castSucc)
      simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hsub
      rw [hsub]
      have hs : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hs]; ring
  rw [htel n φ]; ring

theorem gap_pos_and_lt_two_pi {n : ℕ} (hn : 0 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) (j : Fin (n + 1)) :
    0 < gap φ j ∧ gap φ j < 2 * π := by
  rw [gap_apply, nextAngle_apply]
  split_ifs with hj
  · subst hj
    have h0_lt : (0 : Fin (n + 1)) < Fin.last n := Fin.lt_def.mpr hn
    exact ⟨by linarith, by linarith [hmono h0_lt]⟩
  · have hj_lt : j.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h ↦ hj (Fin.ext h))
    have hrot : finRotate (n + 1) j = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
    rw [hrot]
    have hj_lt_rot : j < ⟨j.val + 1, by omega⟩ := Fin.lt_def.mpr (by simp)
    have h0_le : 0 ≤ j := Fin.zero_le j
    have hrot_le : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≤ Fin.last n := Fin.le_last _
    refine ⟨sub_pos.mpr (hmono hj_lt_rot), ?_⟩
    linarith [hmono.monotone h0_le, hmono.monotone hrot_le]

theorem exp_sub_exp_eq (α β : ℝ) :
    Complex.exp ((β : ℂ) * I) - Complex.exp ((α : ℂ) * I) =
      (2 * I * (Real.sin ((β - α) / 2) : ℂ)) *
        Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * I) := by
  have hβ : Complex.exp ((β : ℂ) * I) =
      Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * I) *
        Complex.exp ((((β - α) / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hα : Complex.exp ((α : ℂ) * I) =
      Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * I) *
        Complex.exp (((-((β - α) / 2) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hβ, hα, ← mul_sub]
  have hsin : Complex.exp ((((β - α) / 2 : ℝ) : ℂ) * I) -
      Complex.exp (((-((β - α) / 2) : ℝ) : ℂ) * I) =
      ((2 : ℝ) : ℂ) * I * (Real.sin ((β - α) / 2) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
  rw [hsin]
  norm_num [mul_comm]

private lemma shifted_angle_triple {n : ℕ} {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π)
    (j k : Fin (n + 1)) (hkj : k ≠ j) (hkr : k ≠ finRotate (n + 1) j) :
    ∃ γ : ℝ, circlePts φ k = Complex.exp ((γ : ℂ) * I) ∧
      nextAngle φ j < γ ∧ γ < φ j + 2 * π := by
  by_cases hjk : j < k
  · refine ⟨φ k, rfl, ?_, ?_⟩
    · have hj_ne : j ≠ Fin.last n := fun h ↦ by subst h; exact (Fin.le_last k).not_gt hjk
      rw [nextAngle_apply, ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim)]
      have hj_lt : j.val < n :=
        lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h ↦ hj_ne (Fin.ext h))
      have hrot : finRotate (n + 1) j = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
      rw [hrot]
      have hrot_lt : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) < k := by
        rw [Fin.lt_def] at hjk ⊢
        have hk_ne : k.val ≠ j.val + 1 := fun h ↦ hkr (by rw [hrot]; exact Fin.ext h)
        dsimp; omega
      exact hmono hrot_lt
    · have hk_le : k ≤ Fin.last n := Fin.le_last k
      have h0_le : 0 ≤ j := Fin.zero_le j
      linarith [hmono.monotone hk_le, hmono.monotone h0_le]
  · have hkj_lt : k < j := lt_of_le_of_ne (not_lt.mp hjk) hkj
    refine ⟨φ k + 2 * π, ?_, ?_, ?_⟩
    · rw [circlePts_apply, Complex.ofReal_add, add_mul, Complex.exp_add]
      push_cast; rw [Complex.exp_two_pi_mul_I, mul_one]
    · by_cases hj_last : j = Fin.last n
      · subst hj_last
        rw [nextAngle_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        have hk0 : (0 : Fin (n + 1)) < k :=
          Fin.pos_of_ne_zero fun h ↦ hkr (by rw [finRotate_last]; exact h)
        linarith [hmono hk0]
      · rw [nextAngle_apply, ite_eq_right_iff.mpr (fun h ↦ (hj_last h).elim)]
        have hrot_le : finRotate (n + 1) j ≤ Fin.last n := Fin.le_last _
        have h0_le : 0 ≤ k := Fin.zero_le k
        linarith [hmono.monotone hrot_le, hmono.monotone h0_le]
    · linarith [hmono hkj_lt]

private lemma exp_sub_div_exp_sub {a b c d : ℝ} (hcd : d - c ∈ Set.Ioo 0 (2 * π)) :
    (Complex.exp ((b : ℂ) * I) - Complex.exp ((a : ℂ) * I)) /
        (Complex.exp ((d : ℂ) * I) - Complex.exp ((c : ℂ) * I)) =
      ((Real.sin ((b - a) / 2) / Real.sin ((d - c) / 2) : ℝ) : ℂ) *
        Complex.exp ((((a + b) / 2 - (c + d) / 2 : ℝ) : ℂ) * I) := by
  rw [exp_sub_exp_eq a b, exp_sub_exp_eq c d]
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hs1 : (Real.sin ((d - c) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [hcd.1])
      (by linarith [hcd.2])).ne'
  have hexp : Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * I) /
      Complex.exp ((((c + d) / 2 : ℝ) : ℂ) * I) =
      Complex.exp ((((a + b) / 2 - (c + d) / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  calc ((2 * I * (Real.sin ((b - a) / 2) : ℂ)) * Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * I)) /
        ((2 * I * (Real.sin ((d - c) / 2) : ℂ)) * Complex.exp ((((c + d) / 2 : ℝ) : ℂ) * I))
      = ((Real.sin ((b - a) / 2) : ℂ) / (Real.sin ((d - c) / 2) : ℂ)) *
          (Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * I) /
            Complex.exp ((((c + d) / 2 : ℝ) : ℂ) * I)) := by field_simp [h2I, hs1]
    _ = ((Real.sin ((b - a) / 2) / Real.sin ((d - c) / 2) : ℝ) : ℂ) *
          Complex.exp ((((a + b) / 2 - (c + d) / 2 : ℝ) : ℂ) * I) := by
        rw [hexp]; push_cast; rfl

/-- Any `n + 1` strictly increasing points on the unit circle (`1 < n`, total span `< 2π`) form
a strictly positively convex `(n + 1)`-gon in counter-clockwise order. -/
theorem circlePts_isStrictlyPosConvex {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) :
    (⟨circlePts φ⟩ : Polygon ℂ (n + 1)).IsStrictlyPosConvex Complex.orientation := by
  refine ⟨by omega, fun j k hkj hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  change 0 < Complex.orientation.areaForm
    (circlePts φ (finRotate (n + 1) j) - circlePts φ j) (circlePts φ k - circlePts φ j)
  obtain ⟨γ, hγ_eq, hnext_lt, hγ_lt⟩ := shifted_angle_triple hmono hspan j k hkj hkr
  have hgap := gap_pos_and_lt_two_pi (by omega) hmono hspan j
  have hφ_lt_next : φ j < nextAngle φ j := by rw [gap_apply] at hgap; linarith
  have hu : circlePts φ (finRotate (n + 1) j) - circlePts φ j ≠ 0 := by
    rw [circlePts_finRotate, circlePts_apply, exp_sub_exp_eq]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) ?_)
      (Complex.exp_ne_zero _)
    rw [Complex.ofReal_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by rw [gap_apply] at hgap; linarith)).ne'
  rw [areaForm_complex_pos_iff_im_div_pos hu, hγ_eq, circlePts_finRotate, circlePts_apply,
    exp_sub_div_exp_sub ⟨by linarith, by rw [gap_apply] at hgap; linarith⟩,
    show (φ j + γ) / 2 - (φ j + nextAngle φ j) / 2 = (γ - nextAngle φ j) / 2 by ring,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact mul_pos (div_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by rw [gap_apply] at hgap; linarith)))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- **Thales subtended angle** (`main.tex:518–519`): for every chord $z_j z_{j+1}$ and every
vertex $z_k$ ($k \neq j, j+1$), the inscribed angle $\angle z_j z_k z_{j+1}$ equals half the
central angle $\Delta_j / 2$. -/
theorem thales_subtended_angle {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π)
    (j k : Fin (n + 1)) (hkj : k ≠ j) (hkr : k ≠ finRotate (n + 1) j) :
    ∠ (circlePts φ j) (circlePts φ k) (circlePts φ (finRotate (n + 1) j)) = gap φ j / 2 := by
  obtain ⟨γ, hγ_eq, hnext_lt, hγ_lt⟩ := shifted_angle_triple hmono hspan j k hkj hkr
  have hgap := gap_pos_and_lt_two_pi (by omega) hmono hspan j
  have hφ_lt_next : φ j < nextAngle φ j := by rw [gap_apply] at hgap; linarith
  have hδ2 : (nextAngle φ j - φ j) / 2 < π := by rw [gap_apply] at hgap; linarith
  have hquot :
      (circlePts φ (finRotate (n + 1) j) - circlePts φ k) / (circlePts φ j - circlePts φ k) =
      ((Real.sin ((γ - nextAngle φ j) / 2) / Real.sin ((γ - φ j) / 2) : ℝ) : ℂ) *
        Complex.exp ((((nextAngle φ j - φ j) / 2 : ℝ) : ℂ) * I) := by
    rw [hγ_eq, circlePts_finRotate, circlePts_apply, ← neg_div_neg_eq, neg_sub, neg_sub,
      exp_sub_div_exp_sub ⟨by linarith, by linarith⟩,
      show (nextAngle φ j + γ) / 2 - (φ j + γ) / 2 = (nextAngle φ j - φ j) / 2 by ring]
  have hsin_b : 0 < Real.sin ((γ - nextAngle φ j) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_a : 0 < Real.sin ((γ - φ j) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have him_pos : 0 < ((circlePts φ (finRotate (n + 1) j) - circlePts φ k) /
      (circlePts φ j - circlePts φ k)).im := by
    rw [hquot, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    exact mul_pos (div_pos hsin_b hsin_a) (Real.sin_pos_of_pos_of_lt_pi (by linarith) hδ2)
  rw [angle_eq_arg_of_im_pos him_pos, hquot,
    Complex.arg_real_mul _ (div_pos hsin_b hsin_a), Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith, hδ2.le⟩, gap_apply]

theorem sum_thales_subtended_angles {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) (j : Fin (n + 1)) :
    ∑ k ∈ (Finset.univ.erase j).erase (finRotate (n + 1) j),
      ∠ (circlePts φ j) (circlePts φ k) (circlePts φ (finRotate (n + 1) j)) =
      ((n : ℝ) - 1) * gap φ j / 2 := by
  have hrot_ne : finRotate (n + 1) j ≠ j := by
    have hP := circlePts_isStrictlyPosConvex hn hmono hspan
    exact (hP.isWeaklyPosConvex.hasNondegenerateEdges j).symm ∘ congrArg (circlePts φ)
  have hcongr : ∑ k ∈ (Finset.univ.erase j).erase (finRotate (n + 1) j),
      ∠ (circlePts φ j) (circlePts φ k) (circlePts φ (finRotate (n + 1) j)) =
      ∑ _ ∈ (Finset.univ.erase j).erase (finRotate (n + 1) j), (gap φ j / 2) :=
    Finset.sum_congr rfl fun k hk ↦
      thales_subtended_angle hn hmono hspan j k
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1 (Finset.mem_erase.mp hk).1
  rw [hcongr, Finset.sum_const]
  have hcard : ((Finset.univ.erase j).erase (finRotate (n + 1) j)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrot_ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

/-- **Thales hull-angle criterion** (`main.tex:518–520`): for $n > 1$, $n + 1$ strictly ordered
points on $S^1$, and $w \in \mathrm{conv}(K) \setminus K$, $w \in \mathcal{P}_n(K)$ if and only
if $\angle z_j w z_{j+1} = \pi - (n - 1)\Delta_j / 2$ for every $j$. -/
theorem mem_polyHullDeg₁_circle_iff_angles {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π)
    {w : ℂ} (hw_conv : w ∈ convexHull ℝ (Set.range (circlePts φ)))
    (hw_not : w ∉ Set.range (circlePts φ)) :
    w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) ↔
      ∀ j : Fin (n + 1),
        ∠ (circlePts φ j) w (circlePts φ (finRotate (n + 1) j)) =
          π - ((n : ℝ) - 1) * gap φ j / 2 := by
  let P : Polygon ℂ (n + 1) := ⟨circlePts φ⟩
  have hP := circlePts_isStrictlyPosConvex hn hmono hspan
  change w ∈ convexHull ℝ P.vertexSet at hw_conv
  change w ∉ P.vertexSet at hw_not
  rw [show P.vertexSet = Set.range (circlePts φ) from rfl] at hw_conv hw_not
  rw [← Polygon.vertexSet_def]
  rw [mem_polyHullDeg₁_convexPolygon_iff_angle_sum hn hP hw_conv hw_not]
  refine forall_congr' fun j ↦ ?_
  change ∠ (circlePts φ j) w (circlePts φ (finRotate (n + 1) j)) +
    ∑ k ∈ (Finset.univ.erase j).erase (finRotate (n + 1) j),
      ∠ (circlePts φ j) (circlePts φ k) (circlePts φ (finRotate (n + 1) j)) = π ↔ _
  rw [sum_thales_subtended_angles hn hmono hspan j]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sum_thales_target_angles {n : ℕ} (φ : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), (π - ((n : ℝ) - 1) * gap φ j / 2) = 2 * π := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul : ∑ j : Fin (n + 1), ((n : ℝ) - 1) * gap φ j / 2 =
      (((n : ℝ) - 1) / 2) * ∑ j : Fin (n + 1), gap φ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmul, sum_gap_eq_two_pi φ]
  push_cast
  ring

private lemma finRotate_eq_add_one {n : ℕ} (x : Fin (n + 1)) :
    finRotate (n + 1) x = x + 1 := by
  ext
  rw [Fin.val_add]
  by_cases hx : x.val + 1 < n + 1
  · rw [Fin.coe_finRotate_of_add_one_lt hx,
      show ((1 : Fin (n + 1)).val) = 1 % (n + 1) from rfl, Nat.add_mod_mod, Nat.mod_eq_of_lt hx]
  · have hlast : x = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := x.isLt; omega)
    subst hlast
    rw [finRotate_last, Fin.val_zero, Fin.val_last,
      show ((1 : Fin (n + 1)).val) = 1 % (n + 1) from rfl, Nat.add_mod_mod, Nat.mod_self]

private lemma arg_div_eq_sub_of_im_div_pos {a b : ℂ} (ha0 : 0 ≤ a.arg) (haπ : a.arg < π)
    (hb0 : 0 < b.arg) (hbπ : b.arg ≤ π) (him : 0 < (b / a).im) :
    (b / a).arg = b.arg - a.arg := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at him
  have hb_ne : b ≠ 0 := fun h0 ↦ by simp [h0] at him
  have hba : b / a = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * Complex.exp (((b.arg - a.arg : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I b, ← Complex.norm_mul_exp_arg_mul_I a]
    rw [mul_div_mul_comm, ← Complex.exp_sub]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  have hpos_r : 0 < ‖b‖ / ‖a‖ := div_pos (norm_pos_iff.mpr hb_ne) (norm_pos_iff.mpr ha_ne)
  have hsin_pos : 0 < Real.sin (b.arg - a.arg) := by
    rw [hba, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im] at him
    exact pos_of_mul_pos_right him hpos_r.le
  have hgt0 : 0 < b.arg - a.arg := by
    by_contra! hle
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(b.arg - a.arg))
      (by linarith : -(b.arg - a.arg) ≤ π)
    rw [Real.sin_neg] at hnn; linarith
  rw [hba, Complex.arg_real_mul _ hpos_r, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]

lemma arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < π :=
  ⟨(Complex.arg_nonneg_iff.mpr hz.le).lt_of_ne' fun h ↦
      hz.ne' (Complex.arg_eq_zero_iff.mp h).2,
    (Complex.arg_le_pi z).lt_of_ne fun h ↦ hz.ne' (Complex.arg_eq_pi_iff.mp h).2⟩

private lemma interior_hull_of_angles_erase {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π)
    (j₀ : Fin (n + 1)) {w : ℂ} (hw_conv : w ∈ convexHull ℝ (Set.range (circlePts φ)))
    (hw_not : w ∉ Set.range (circlePts φ))
    (hall : ∀ j : Fin (n + 1), j ≠ j₀ →
      ∠ (circlePts φ j) w (circlePts φ (finRotate (n + 1) j)) =
        π - ((n : ℝ) - 1) * gap φ j / 2) :
    w ∈ interior ((⟨circlePts φ⟩ : Polygon ℂ (n + 1)).hull ℝ) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  let P : Polygon ℂ (r + 3) := ⟨circlePts φ⟩
  have hP := circlePts_isStrictlyPosConvex hn hmono hspan
  have hn2 : (2 : ℝ) ≤ (r + 2 : ℕ) := by exact_mod_cast hn
  by_contra hw_not_int
  have hw_front : w ∈ frontier (P.hull ℝ) := ⟨subset_closure hw_conv, hw_not_int⟩
  rw [hP.frontier_hull_eq_boundary] at hw_front
  obtain ⟨k, t, ht, hw_eq⟩ := Polygon.mem_boundary_iff.mp hw_front
  change AffineMap.lineMap (P k) (P (finRotate (r + 3) k)) t = w at hw_eq
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ hw_not ⟨k, by simpa [← h0, P] using hw_eq⟩
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 ↦
    hw_not ⟨finRotate (r + 3) k, by simpa [h1, P] using hw_eq⟩
  have hk_eq : k = j₀ := by
    by_contra hkne
    have hsbtw : Sbtw ℝ (P k) w (P (finRotate (r + 3) k)) :=
      ⟨⟨t, ht, hw_eq⟩, fun h ↦ hw_not ⟨k, h.symm⟩,
        fun h ↦ hw_not ⟨finRotate (r + 3) k, h.symm⟩⟩
    have hβ_pi : ∠ (P k) w (P (finRotate (r + 3) k)) = π := hsbtw.angle₁₂₃_eq_pi
    have h1 : 0 < (((r + 2 : ℕ) : ℝ) - 1) * gap φ k / 2 :=
      mul_pos (mul_pos (by linarith) (gap_pos_and_lt_two_pi (by omega) hmono hspan k).1)
        (by norm_num)
    linarith [hall k hkne]
  subst hk_eq
  let Q : Polygon ℂ (r + 3) := ⟨fun m ↦ P (k + m)⟩
  have hQ : Q.IsStrictlyPosConvex Complex.orientation := by
    refine ⟨hP.three_le, fun i m hmi hmr ↦ ?_⟩
    have h1 : k + m ≠ k + i := fun h ↦ hmi (add_left_cancel h)
    have h2 : k + m ≠ finRotate (r + 3) (k + i) := fun h ↦ hmr (by
      rw [finRotate_eq_add_one] at h ⊢; exact add_left_cancel (by rw [← add_assoc]; exact h))
    have hmem := hP.vertex_mem_openEdgeHalfPlane (k + i) (k + m) h1 h2
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hmem ⊢
    simpa only [Q, finRotate_eq_add_one, add_assoc] using hmem
  have hQ₁ : Q.rotate.IsStrictlyPosConvex Complex.orientation :=
    (Polygon.isStrictlyPosConvex_rotate_iff _ Q).mpr hQ
  have hQ0 : Q 0 = P k := by simp [Q]
  have hQ1 : Q 1 = P (finRotate (r + 3) k) := by simp [Q]
  have hw_line : w = (1 - t) • Q 0 + t • Q 1 := by
    rw [hQ0, hQ1, ← hw_eq, AffineMap.lineMap_apply_module', sub_smul, one_smul]; module
  have harea_edge : ∀ a b : ℂ,
      Complex.orientation.areaForm (a - w) (b - w) =
        (1 - t) * Complex.orientation.areaForm (a - Q 0) (b - Q 0) +
          t * Complex.orientation.areaForm (a - Q 1) (b - Q 1) := fun a b ↦ by
    have ha : a - w = (1 - t) • (a - Q 0) + t • (a - Q 1) := by
      rw [hw_line, smul_sub, smul_sub]; module
    have hb : b - w = (1 - t) • (b - Q 0) + t • (b - Q 1) := by
      rw [hw_line, smul_sub, smul_sub]; module
    have h01 : Complex.orientation.areaForm (a - Q 0) (b - Q 1) +
        Complex.orientation.areaForm (a - Q 1) (b - Q 0) =
        Complex.orientation.areaForm (a - Q 0) (b - Q 0) +
          Complex.orientation.areaForm (a - Q 1) (b - Q 1) := by
      set d := Q 1 - Q 0
      rw [show a - Q 1 = (a - Q 0) - d by simp [d], show b - Q 1 = (b - Q 0) - d by simp [d]]
      simp only [map_sub, LinearMap.sub_apply, Complex.orientation.areaForm_apply_self]; ring
    simp only [ha, hb, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination t * (1 - t) * h01
  have hnd : Q 1 - Q 0 ≠ 0 := by
    rw [hQ0, hQ1]; exact vsub_ne_zero.mpr (hP.isWeaklyPosConvex.hasNondegenerateEdges k).symm
  have hQ1w : Q 1 - w = ((1 - t : ℝ) : ℂ) * (Q 1 - Q 0) := by
    rw [hw_line]; simp [Complex.real_smul]; ring
  have hQ0w : Q 0 - w = (-(t : ℝ) : ℂ) * (Q 1 - Q 0) := by
    rw [hw_line]; simp [Complex.real_smul]; ring
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hQ1w_ne : Q 1 - w ≠ 0 := by
    rw [hQ1w]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h1t_pos.ne') hnd
  let u : Fin (r + 3) → ℂ := fun m ↦ (Q m - w) / (Q 1 - w)
  have hu_ne : ∀ m : Fin (r + 3), Q m - w ≠ 0 := fun m h0 ↦ hw_not ⟨k + m, sub_eq_zero.mp h0⟩
  have hu1 : u 1 = 1 := div_self hQ1w_ne
  have hu0 : u 0 = ((-(t / (1 - t)) : ℝ) : ℂ) := by
    dsimp [u]; rw [hQ0w, hQ1w, mul_div_mul_right _ _ hnd]; push_cast; ring
  have hu_im : ∀ m : Fin (r + 2), 0 < m.val → 0 < (u m.succ).im := fun m hm ↦ by
    have hik : k + m.succ ≠ k := fun h ↦
      Fin.succ_ne_zero m (add_left_cancel (h.trans (add_zero k).symm))
    have hirk : k + m.succ ≠ finRotate (r + 3) k := fun h ↦ by
      rw [finRotate_eq_add_one] at h
      have hms : m.succ = (0 : Fin (r + 2)).succ := add_left_cancel h
      exact absurd (congrArg Fin.val (Fin.succ_injective _ hms)) hm.ne'
    have hPnd : P.edgeVec k ≠ 0 := by
      rw [Polygon.edgeVec_def, vsub_eq_sub]; change P (finRotate (r + 3) k) - P k ≠ 0
      rwa [← hQ1, ← hQ0]
    have hopen := (areaForm_complex_pos_iff_im_div_pos hPnd).mp
      (Polygon.mem_openEdgeHalfPlane_iff.mp
        (hP.vertex_mem_openEdgeHalfPlane k (k + m.succ) hik hirk))
    have hdec : u m.succ = (((1 - t)⁻¹ : ℝ) : ℂ) * ((Q m.succ - Q 0) / (Q 1 - Q 0) - (t : ℂ)) := by
      dsimp [u]
      have hwsub : w - Q 0 = (t : ℂ) * (Q 1 - Q 0) := by
        rw [hw_line]; simp [Complex.real_smul]; ring
      have h1tC : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1t_pos.ne'
      rw [hQ1w, show Q m.succ - w = (Q m.succ - Q 0) - (t : ℂ) * (Q 1 - Q 0) by rw [← hwsub]; ring,
        Complex.ofReal_inv]
      field_simp [h1tC, hnd]
    rw [hdec, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [Polygon.edgeVec_def, vsub_eq_sub] at hopen
    change 0 < ((P (k + m.succ) - P k) / (P (finRotate (r + 3) k) - P k)).im at hopen
    rw [← hQ0, ← hQ1] at hopen
    exact mul_pos (inv_pos.mpr h1t_pos) hopen
  have hpos_step : ∀ m : Fin (r + 2),
      0 < ((Q (finRotate (r + 3) m.succ) - w) / (Q m.succ - w)).im := fun m ↦ by
    rw [← areaForm_complex_pos_iff_im_div_pos (hu_ne _)]
    rw [harea_edge]
    rcases eq_or_ne m (Fin.last (r + 1)) with rfl | hm_last
    · have h0 : finRotate (r + 3) (Fin.last (r + 1)).succ = 0 := finRotate_last
      have h00 : Complex.orientation.areaForm (Q (Fin.last (r + 2)) - Q 0) (Q 0 - Q 0) = 0 := by
        rw [sub_self, map_zero]
      have hswap : Complex.orientation.areaForm (Q (Fin.last (r + 2)) - Q 1) (Q 0 - Q 1) =
          Complex.orientation.areaForm (Q 1 - Q 0) (Q (Fin.last (r + 2)) - Q 0) := by
        simp only [Complex.areaForm, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.sub_re, Complex.sub_im]; ring
      have hpos1 := hQ.areaForm_vsub_zero_pos (a := (1 : Fin (r + 3))) (b := Fin.last (r + 2))
        (by simp) (by simp [Fin.lt_def])
      rw [h0, show (Fin.last (r + 1)).succ = Fin.last (r + 2) from rfl, h00, mul_zero, zero_add,
        hswap]
      exact mul_pos ht0 (by simpa [vsub_eq_sub] using hpos1)
    · have hm_lt : m.val < r + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt)
        fun h ↦ hm_last (Fin.ext h)
      have hrot_m : finRotate (r + 3) m.succ = ⟨m.val + 2, by omega⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
      have hab0 := hQ.areaForm_vsub_zero_pos (a := m.succ) (b := finRotate (r + 3) m.succ)
        (by simp) (by rw [hrot_m]; simp [Fin.lt_def])
      have hab1 : 0 ≤ Complex.orientation.areaForm (Q m.succ - Q 1)
          (Q (finRotate (r + 3) m.succ) - Q 1) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [show (0 : Fin (r + 2)).succ = 1 by ext; simp, sub_self, map_zero,
            LinearMap.zero_apply]
        · have ha' : (0 : ℕ) < (⟨m.val, by omega⟩ : Fin (r + 3)).val :=
            Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
          have hq1 := hQ₁.areaForm_vsub_zero_pos (a := ⟨m.val, by omega⟩)
            (b := ⟨m.val + 1, by omega⟩) ha' (by simp [Fin.lt_def])
          have hq1_0 : Q.rotate 0 = Q 1 := by simp [Polygon.rotate_apply]
          have hq1_a : Q.rotate ⟨m.val, by omega⟩ = Q m.succ := by
            rw [Polygon.rotate_apply]
            exact congrArg Q (Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)))
          have hq1_b : Q.rotate ⟨m.val + 1, by omega⟩ = Q (finRotate (r + 3) m.succ) := by
            rw [Polygon.rotate_apply, hrot_m]
            exact congrArg Q (Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)))
          rw [hq1_0, hq1_a, hq1_b] at hq1; simpa [vsub_eq_sub] using hq1.le
      simp only [vsub_eq_sub] at hab0
      linarith [mul_pos h1t_pos hab0, mul_nonneg ht0.le hab1]
  have hang_step : ∀ m : Fin (r + 2),
      ∠ (Q m.succ) w (Q (finRotate (r + 3) m.succ)) =
        (u (finRotate (r + 3) m.succ)).arg - (u m.succ).arg := fun m ↦ by
    have hdiv_u : (Q (finRotate (r + 3) m.succ) - w) / (Q m.succ - w) =
        u (finRotate (r + 3) m.succ) / u m.succ := by
      dsimp only [u]; field_simp [hQ1w_ne]
    rw [angle_eq_arg_of_im_pos (hpos_step m), hdiv_u]
    have ha_bds : 0 ≤ (u m.succ).arg ∧ (u m.succ).arg < π := by
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [show (0 : Fin (r + 2)).succ = 1 by ext; simp, hu1, Complex.arg_one]
        exact ⟨le_rfl, Real.pi_pos⟩
      · have hioo := arg_mem_Ioo_of_im_pos (hu_im m (Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)))
        exact ⟨hioo.1.le, hioo.2⟩
    have hb_bds : 0 < (u (finRotate (r + 3) m.succ)).arg ∧
        (u (finRotate (r + 3) m.succ)).arg ≤ π := by
      rcases eq_or_ne m (Fin.last (r + 1)) with rfl | hml
      · rw [show (Fin.last (r + 1)).succ = Fin.last (r + 2) by rfl, finRotate_last, hu0,
          Complex.arg_ofReal_of_neg (neg_lt_zero.mpr (div_pos ht0 h1t_pos))]
        exact ⟨Real.pi_pos, le_rfl⟩
      · have hm_lt : m.val < r + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt)
          fun h ↦ hml (Fin.ext h)
        have hrot_m : finRotate (r + 3) m.succ = (⟨m.val + 1, by omega⟩ : Fin (r + 2)).succ :=
          Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
        rw [hrot_m]
        have hioo := arg_mem_Ioo_of_im_pos (hu_im ⟨m.val + 1, by omega⟩ (by simp))
        exact ⟨hioo.1, hioo.2.le⟩
    exact arg_div_eq_sub_of_im_div_pos ha_bds.1 ha_bds.2 hb_bds.1 hb_bds.2
      (by rw [← hdiv_u]; exact hpos_step m)
  have hsum_Q : ∑ m : Fin (r + 2), ∠ (Q m.succ) w (Q (finRotate (r + 3) m.succ)) = π := by
    simp_rw [hang_step]; rw [Fin.sum_univ_castSucc]
    have hrot_last : finRotate (r + 3) (Fin.last (r + 1)).succ = 0 := by
      change finRotate (r + 3) (Fin.last (r + 2)) = 0; exact finRotate_last
    let f : ℕ → ℝ := fun i ↦ if hi : i + 1 < r + 3 then (u ⟨i + 1, hi⟩).arg else 0
    have hsum_eq : ∑ i : Fin (r + 1),
        ((u (finRotate (r + 3) i.castSucc.succ)).arg - (u i.castSucc.succ).arg) =
        ∑ i ∈ Finset.range (r + 1), (f (i + 1) - f i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi' : i.val < r + 1 := i.isLt
      have hrot_i : finRotate (r + 3) i.castSucc.succ = ⟨i.val + 2, by omega⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
      rw [hrot_i]
      dsimp [f]
      split_ifs <;> first | rfl | omega
    have hsum_tel : ∑ i : Fin (r + 1),
        ((u (finRotate (r + 3) i.castSucc.succ)).arg - (u i.castSucc.succ).arg) =
        f (r + 1) - f 0 := hsum_eq.trans (Finset.sum_range_sub f (r + 1))
    have hf0 : f 0 = 0 := by
      dsimp [f]; rw [hu1, Complex.arg_one]
    have hfr : f (r + 1) = (u (Fin.last (r + 1)).succ).arg := by
      dsimp [f]
      split_ifs
      · rfl
      · omega
    rw [hsum_tel, hrot_last, hfr, hf0, hu0,
      Complex.arg_ofReal_of_neg (neg_lt_zero.mpr (div_pos ht0 h1t_pos))]
    ring
  have hbij : ∑ j ∈ Finset.univ.erase k, ∠ (P j) w (P (finRotate (r + 3) j)) =
      ∑ m : Fin (r + 2), ∠ (Q m.succ) w (Q (finRotate (r + 3) m.succ)) := by
    have hshift : ∑ j ∈ Finset.univ.erase k, ∠ (P j) w (P (finRotate (r + 3) j)) =
        ∑ x ∈ Finset.univ.erase (0 : Fin (r + 3)), ∠ (Q x) w (Q (finRotate (r + 3) x)) := by
      refine (Finset.sum_equiv (Equiv.addLeft k) (fun x ↦ by simp [Equiv.addLeft])
        (fun x _ ↦ ?_)).symm
      change ∠ (P (k + x)) w (P (k + finRotate (r + 3) x)) =
        ∠ (P (k + x)) w (P (finRotate (r + 3) (k + x)))
      simp only [finRotate_eq_add_one, add_assoc]
    rw [hshift]
    refine (Finset.sum_bij (fun (m : Fin (r + 2)) _ ↦ m.succ)
      (fun m _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero m, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun x hx ↦ let ⟨m, hm⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hx).1
        ⟨m, Finset.mem_univ m, hm⟩)
      (fun _ _ ↦ rfl)).symm
  have hsum_rem : ∑ j ∈ Finset.univ.erase k, ∠ (P j) w (P (finRotate (r + 3) j)) = π :=
    hbij.trans hsum_Q
  have hsum_exp : ∑ j ∈ Finset.univ.erase k, (π - (((r + 2 : ℕ) : ℝ) - 1) * gap φ j / 2) =
      π + (((r + 2 : ℕ) : ℝ) - 1) * gap φ k / 2 := by
    have htot := sum_thales_target_angles φ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
    linarith
  have hpos_k : 0 < (((r + 2 : ℕ) : ℝ) - 1) * gap φ k / 2 :=
    mul_pos (mul_pos (by linarith) (gap_pos_and_lt_two_pi (by omega) hmono hspan k).1)
      (by norm_num)
  have heq_sums : ∑ j ∈ Finset.univ.erase k, ∠ (P j) w (P (finRotate (r + 3) j)) =
      ∑ j ∈ Finset.univ.erase k, (π - (((r + 2 : ℕ) : ℝ) - 1) * gap φ j / 2) :=
    Finset.sum_congr rfl fun j hj ↦ hall j (Finset.mem_erase.mp hj).1
  linarith

/-- On the unit circle, checking the Thales angle condition at $n$ of the $n + 1$ edges suffices
(`main.tex:524`). -/
theorem mem_polyHullDeg₁_circle_iff_angles_erase {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) (j₀ : Fin (n + 1))
    {w : ℂ} (hw_conv : w ∈ convexHull ℝ (Set.range (circlePts φ)))
    (hw_not : w ∉ Set.range (circlePts φ)) :
    w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) ↔
      ∀ j : Fin (n + 1), j ≠ j₀ →
        ∠ (circlePts φ j) w (circlePts φ (finRotate (n + 1) j)) =
          π - ((n : ℝ) - 1) * gap φ j / 2 := by
  rw [mem_polyHullDeg₁_circle_iff_angles hn hmono hspan hw_conv hw_not]
  refine ⟨fun h j _ ↦ h j, fun hall ↦ ?_⟩
  have hw_int := interior_hull_of_angles_erase hn hmono hspan j₀ hw_conv hw_not hall
  have hP := circlePts_isStrictlyPosConvex hn hmono hspan
  have hsum_w := sum_central_angles_eq_two_pi hP hw_int
  have hsum_t := sum_thales_target_angles φ
  have hsum_w' :
      ∑ j : Fin (n + 1), ∠ (circlePts φ j) w (circlePts φ (finRotate (n + 1) j)) = 2 * π :=
    hsum_w
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hsum_w' hsum_t
  have hsum_er : ∑ j ∈ Finset.univ.erase j₀,
      ∠ (circlePts φ j) w (circlePts φ (finRotate (n + 1) j)) =
      ∑ j ∈ Finset.univ.erase j₀, (π - ((n : ℝ) - 1) * gap φ j / 2) :=
    Finset.sum_congr rfl fun j hj ↦ hall j (Finset.mem_erase.mp hj).1
  intro j
  by_cases hj : j = j₀
  · subst hj; linarith
  · exact hall j hj

theorem interior_hull_of_mem_polyHullDeg₁_circle {n : ℕ} (hn : 1 < n) {φ : Fin (n + 1) → ℝ}
    (hmono : StrictMono φ) (hspan : φ (Fin.last n) - φ 0 < 2 * π) {w : ℂ}
    (hw : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (circlePts φ)) \ Set.range (circlePts φ)) :
    w ∈ interior ((⟨circlePts φ⟩ : Polygon ℂ (n + 1)).hull ℝ) := by
  have hw_conv : w ∈ convexHull ℝ (Set.range (circlePts φ)) := by
    rw [← polyHullDeg₁_one_eq_convexHull (Set.finite_range _).isCompact]
    exact polyHullDeg₁_anti (Nat.cast_le.mpr (by omega : 1 ≤ n)) _ hw.1
  have hall := (mem_polyHullDeg₁_circle_iff_angles hn hmono hspan hw_conv hw.2).mp hw.1
  exact interior_hull_of_angles_erase hn hmono hspan 0 hw_conv hw.2 (fun j _ ↦ hall j)

end Papers.arxiv_2403_14529

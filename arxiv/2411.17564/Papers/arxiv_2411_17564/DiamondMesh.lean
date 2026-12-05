module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v2), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MaximumAngle
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexCircumradius
public import Papers.arxiv_2411_17564.Basic
public import Papers.arxiv_2411_17564.LocalMapping

/-!
# Concrete 4-Triangle Diamond Triangulation with a Thin Cap Element

This module constructs the planar diamond domain `diamondOpen = {(x, y) | |x - 1| + |y| < 1}` and
its 4-triangle conforming simplicial triangulation `diamondMesh hε hε1` consisting of a thin obtuse
cap triangle `diamondCapTri hε` (`[(0, 0), (2, 0), (1, ε)]`) and three shape-regular bulk
triangles (`diamondBotTri`, `diamondLeftTri hε1`, `diamondRightTri hε1`), proving conformity,
diameter bounds (`≤ 2`), bulk maximum-angle bounds (`≤ 3π / 4`), cap minimal-altitude lower bound
(`ε / 2 ≤ h_min`), and cap area (`ε`) under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v2`): Section 3.1 (Theorem 4 and Theorem 6).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section DiamondTriangulation

/-- Planar point `(a, b) ∈ ℝ^2` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def diamondPt (a b : ℝ) : Euc[2] := WithLp.toLp 2 ![a, b]

theorem diamondPt_def (a b : ℝ) : diamondPt a b = WithLp.toLp 2 ![a, b] := rfl

@[simp] theorem diamondPt_0 (a b : ℝ) : (diamondPt a b).ofLp 0 = a := rfl
@[simp] theorem diamondPt_1 (a b : ℝ) : (diamondPt a b).ofLp 1 = b := rfl

private abbrev p2 (a b : ℝ) : Euc[2] := diamondPt a b

private lemma p2_0 (a b : ℝ) : (p2 a b).ofLp 0 = a := rfl
private lemma p2_1 (a b : ℝ) : (p2 a b).ofLp 1 = b := rfl

/-- Open unit-radius diamond `Ω = {(x, y) | |x - 1| + |y| < 1} ⊂ ℝ^2`. -/
@[expose] def diamondOpen : Set Euc[2] := {x : Euc[2] | |x.ofLp 0 - 1| + |x.ofLp 1| < 1}

theorem diamondOpen_def : diamondOpen = {x : Euc[2] | |x.ofLp 0 - 1| + |x.ofLp 1| < 1} := rfl

/-- Closed unit-radius diamond `{(x, y) | |x - 1| + |y| ≤ 1}`. -/
@[expose] def diamondClosed : Set Euc[2] := {x : Euc[2] | |x.ofLp 0 - 1| + |x.ofLp 1| ≤ 1}

theorem diamondClosed_def :
    diamondClosed = {x : Euc[2] | |x.ofLp 0 - 1| + |x.ofLp 1| ≤ 1} := rfl

theorem mem_diamondOpen_iff (x : Euc[2]) :
    x ∈ diamondOpen ↔ |x.ofLp 0 - 1| + |x.ofLp 1| < 1 := Iff.rfl

theorem mem_diamondClosed_iff (x : Euc[2]) :
    x ∈ diamondClosed ↔ |x.ofLp 0 - 1| + |x.ofLp 1| ≤ 1 := Iff.rfl

theorem isOpen_diamondOpen : IsOpen diamondOpen :=
  isOpen_lt ((continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub
    continuous_const)).add (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous))
    continuous_const

/-- Bundled open set `diamondOpens : Opens Euc[2]`. -/
@[expose] def diamondOpens : Opens Euc[2] := ⟨diamondOpen, isOpen_diamondOpen⟩

@[simp] theorem coe_diamondOpens : (diamondOpens : Set Euc[2]) = diamondOpen := rfl

theorem diamondOpen_isBounded : Bornology.IsBounded diamondOpen := by
  rw [Metric.isBounded_iff_subset_closedBall (p2 1 0)]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [mem_diamondOpen_iff] at hx
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : (x - p2 1 0).ofLp 0 = x.ofLp 0 - 1 := by simp [diamondPt_def]
  have h1 : (x - p2 1 0).ofLp 1 = x.ofLp 1 := by simp [diamondPt_def]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h0, h1]
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  nlinarith [sq_abs (x.ofLp 0 - 1), sq_abs (x.ofLp 1),
    abs_nonneg (x.ofLp 0 - 1), abs_nonneg (x.ofLp 1)]

theorem isClosed_diamondClosed : IsClosed diamondClosed :=
  isClosed_le ((continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub
    continuous_const)).add (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous))
    continuous_const

theorem closure_diamondOpen : closure diamondOpen = diamondClosed := by
  refine Subset.antisymm
    (closure_minimal (fun _ hx ↦ (mem_diamondOpen_iff _).mp hx |>.le) isClosed_diamondClosed)
    fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2 * δ < ε := by
    refine ⟨min (1 / 2) (ε / 4), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    linarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
  let y := p2 (1 + (1 - δ) * (x.ofLp 0 - 1)) ((1 - δ) * x.ofLp 1)
  refine ⟨y, ?_, ?_⟩
  · rw [mem_diamondOpen_iff]
    simp only [y, diamondPt_0, diamondPt_1, add_sub_cancel_left, abs_mul,
      abs_of_pos (by linarith : 0 < 1 - δ)]
    have hxd : |x.ofLp 0 - 1| + |x.ofLp 1| ≤ 1 := (mem_diamondClosed_iff x).mp hx
    nlinarith
  · rw [dist_eq_norm]
    have hsub : x - y = p2 (δ * (x.ofLp 0 - 1)) (δ * x.ofLp 1) := by
      ext i; fin_cases i <;> simp [y, diamondPt_def] <;> ring
    rw [hsub]
    have hnorm : ‖p2 (δ * (x.ofLp 0 - 1)) (δ * x.ofLp 1)‖ ≤
        |δ * (x.ofLp 0 - 1)| + |δ * x.ofLp 1| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, diamondPt_0, diamondPt_1, Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_abs (δ * (x.ofLp 0 - 1)), sq_abs (δ * x.ofLp 1),
        abs_nonneg (δ * (x.ofLp 0 - 1)), abs_nonneg (δ * x.ofLp 1)]
    refine hnorm.trans_lt ?_
    simp only [abs_mul, abs_of_pos hδ0]
    have hxd : |x.ofLp 0 - 1| + |x.ofLp 1| ≤ 1 := (mem_diamondClosed_iff x).mp hx
    nlinarith

theorem interior_diamondClosed : interior diamondClosed = diamondOpen := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (fun _ hy ↦ (mem_diamondOpen_iff _).mp hy |>.le) isOpen_diamondOpen)
  rw [mem_diamondOpen_iff]
  by_contra hnot
  have heq : |x.ofLp 0 - 1| + |x.ofLp 1| = 1 :=
    le_antisymm ((mem_diamondClosed_iff x).mp (interior_subset hx)) (not_lt.mp hnot)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let sx : ℝ := if x.ofLp 0 < 1 then -1 else 1
  let sy : ℝ := if x.ofLp 1 < 0 then -1 else 1
  let y := p2 (x.ofLp 0 + (r / 4) * sx) (x.ofLp 1 + (r / 4) * sy)
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hdx : (y - x).ofLp 0 = (r / 4) * sx := by simp [y, diamondPt_def]
    have hdy : (y - x).ofLp 1 = (r / 4) * sy := by simp [y, diamondPt_def]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hdx, hdy]
    have hsx2 : sx ^ 2 = 1 := by dsimp only [sx]; split_ifs <;> norm_num
    have hsy2 : sy ^ 2 = 1 := by dsimp only [sy]; split_ifs <;> norm_num
    rw [mul_pow, mul_pow, hsx2, hsy2, mul_one]
    exact (Real.sqrt_lt' hr).mpr (by nlinarith)
  have hy_cl : y ∈ diamondClosed := interior_subset (hball hy_ball)
  rw [mem_diamondClosed_iff] at hy_cl
  have hx_abs : |y.ofLp 0 - 1| = |x.ofLp 0 - 1| + r / 4 := by
    simp only [y, diamondPt_0]; dsimp only [sx]
    split_ifs with hlt
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  have hy_abs : |y.ofLp 1| = |x.ofLp 1| + r / 4 := by
    simp only [y, diamondPt_1]; dsimp only [sy]
    split_ifs with hlt
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  linarith

theorem frontier_diamondOpen :
    frontier diamondOpen = {x : Euc[2] | |x.ofLp 0 - 1| + |x.ofLp 1| = 1} := by
  ext x
  rw [isOpen_diamondOpen.frontier_eq, Set.mem_sdiff, closure_diamondOpen, mem_diamondClosed_iff,
    mem_diamondOpen_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2), fun he ↦ ⟨he.le, not_lt.mpr he.ge⟩⟩

/-- Construct a non-degenerate planar `Affine.Triangle ℝ Euc[2]` from non-zero signed 2D area
determinant. -/
@[expose] def mkTri2D (a b c : Euc[2])
    (hdet : (b.ofLp 0 - a.ofLp 0) * (c.ofLp 1 - a.ofLp 1) -
      (c.ofLp 0 - a.ofLp 0) * (b.ofLp 1 - a.ofLp 1) ≠ 0) :
    Affine.Triangle ℝ Euc[2] where
  points := ![a, b, c]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] 0, Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun v : Euc[2] ↦ v.ofLp 0) hg
    have h1 := congrArg (fun v : Euc[2] ↦ v.ofLp 1) hg
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at h0 h1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_sub,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, smul_eq_mul, vsub_eq_sub,
      i1, i2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1
    have hg1 : g i1 * ((b.ofLp 0 - a.ofLp 0) * (c.ofLp 1 - a.ofLp 1) -
        (c.ofLp 0 - a.ofLp 0) * (b.ofLp 1 - a.ofLp 1)) = 0 := by
      linear_combination (c.ofLp 1 - a.ofLp 1) * h0 - (c.ofLp 0 - a.ofLp 0) * h1
    have hg2 : g i2 * ((b.ofLp 0 - a.ofLp 0) * (c.ofLp 1 - a.ofLp 1) -
        (c.ofLp 0 - a.ofLp 0) * (b.ofLp 1 - a.ofLp 1)) = 0 := by
      linear_combination -(b.ofLp 1 - a.ofLp 1) * h0 + (b.ofLp 0 - a.ofLp 0) * h1
    have hi10 : g i1 = 0 := (mul_eq_zero.mp hg1).resolve_right hdet
    have hi20 : g i2 = 0 := (mul_eq_zero.mp hg2).resolve_right hdet
    rcases i with ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · exact hi10
    · exact hi20

/-- Thin obtuse cap triangle `[(0, 0), (2, 0), (1, ε)]` (`bandMesh = {diamondCapTri hε}`). -/
@[expose] def diamondCapTri {ε : ℝ} (hε : 0 < ε) : Affine.Triangle ℝ Euc[2] :=
  mkTri2D (diamondPt 0 0) (diamondPt 2 0) (diamondPt 1 ε) (by simp [diamondPt_def]; linarith)

/-- Fixed right-isosceles bottom bulk triangle `[(0, 0), (2, 0), (1, -1)]`. -/
@[expose] def diamondBotTri : Affine.Triangle ℝ Euc[2] :=
  mkTri2D (diamondPt 0 0) (diamondPt 2 0) (diamondPt 1 (-1)) (by simp [diamondPt_def])

/-- Left upper bulk triangle `[(0, 0), (1, ε), (1, 1)]`. -/
@[expose] def diamondLeftTri {ε : ℝ} (hε1 : ε < 1) : Affine.Triangle ℝ Euc[2] :=
  mkTri2D (diamondPt 0 0) (diamondPt 1 ε) (diamondPt 1 1) (by simp [diamondPt_def]; linarith)

/-- Right upper bulk triangle `[(2, 0), (1, ε), (1, 1)]`. -/
@[expose] def diamondRightTri {ε : ℝ} (hε1 : ε < 1) : Affine.Triangle ℝ Euc[2] :=
  mkTri2D (diamondPt 2 0) (diamondPt 1 ε) (diamondPt 1 1) (by simp [diamondPt_def]; linarith)

@[simp] private lemma diamondCapTri_p0 {ε : ℝ} (hε : 0 < ε) :
    (diamondCapTri hε).points 0 = p2 0 0 := rfl
@[simp] private lemma diamondCapTri_p1 {ε : ℝ} (hε : 0 < ε) :
    (diamondCapTri hε).points 1 = p2 2 0 := rfl
@[simp] private lemma diamondCapTri_p2 {ε : ℝ} (hε : 0 < ε) :
    (diamondCapTri hε).points 2 = p2 1 ε := rfl
@[simp] private lemma diamondBotTri_p0 : diamondBotTri.points 0 = p2 0 0 := rfl
@[simp] private lemma diamondBotTri_p1 : diamondBotTri.points 1 = p2 2 0 := rfl
@[simp] private lemma diamondBotTri_p2 : diamondBotTri.points 2 = p2 1 (-1) := rfl
@[simp] private lemma diamondLeftTri_p0 {ε : ℝ} (hε1 : ε < 1) :
    (diamondLeftTri hε1).points 0 = p2 0 0 := rfl
@[simp] private lemma diamondLeftTri_p1 {ε : ℝ} (hε1 : ε < 1) :
    (diamondLeftTri hε1).points 1 = p2 1 ε := rfl
@[simp] private lemma diamondLeftTri_p2 {ε : ℝ} (hε1 : ε < 1) :
    (diamondLeftTri hε1).points 2 = p2 1 1 := rfl
@[simp] private lemma diamondRightTri_p0 {ε : ℝ} (hε1 : ε < 1) :
    (diamondRightTri hε1).points 0 = p2 2 0 := rfl
@[simp] private lemma diamondRightTri_p1 {ε : ℝ} (hε1 : ε < 1) :
    (diamondRightTri hε1).points 1 = p2 1 ε := rfl
@[simp] private lemma diamondRightTri_p2 {ε : ℝ} (hε1 : ε < 1) :
    (diamondRightTri hε1).points 2 = p2 1 1 := rfl

/-- Conforming 4-triangle diamond mesh `{diamondCapTri, diamondBotTri, diamondLeftTri,
diamondRightTri}`. -/
@[expose] def diamondMesh {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Finset (Affine.Triangle ℝ Euc[2]) :=
  let _ : DecidableEq (Affine.Triangle ℝ Euc[2]) := Classical.decEq _
  {diamondCapTri hε, diamondBotTri, diamondLeftTri hε1, diamondRightTri hε1}

@[simp] theorem diamondCapTri_mem_diamondMesh {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    diamondCapTri hε ∈ diamondMesh hε hε1 := by
  simp [diamondMesh]

theorem mem_diamondMesh_iff {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (T : Affine.Triangle ℝ Euc[2]) :
    T ∈ diamondMesh hε hε1 ↔
      T = diamondCapTri hε ∨ T = diamondBotTri ∨
        T = diamondLeftTri hε1 ∨ T = diamondRightTri hε1 := by
  simp [diamondMesh]

private lemma tri_barycentric_sum_eq_self {d : ℕ} (T : MeshSimplex[d]) (x : Euc[d]) :
    ∑ i : Fin (d + 1), FiniteElement.barycentricCoord T i x • T.points i = x := by
  have hx : Finset.univ.affineCombination ℝ T.points
      (fun i ↦ FiniteElement.barycentricCoord T i x) = x := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  rwa [Finset.affineCombination_eq_linear_combination _ _ _
    (FiniteElement.sum_barycentricCoord T x)] at hx

private lemma barycentricCoord_diamondCapTri {ε : ℝ} (hε : 0 < ε) (x : Euc[2]) :
    FiniteElement.barycentricCoord (diamondCapTri hε) 0 x =
      (ε * (2 - x.ofLp 0) - x.ofLp 1) / (2 * ε) ∧
    FiniteElement.barycentricCoord (diamondCapTri hε) 1 x = (ε * x.ofLp 0 - x.ofLp 1) / (2 * ε) ∧
    FiniteElement.barycentricCoord (diamondCapTri hε) 2 x = x.ofLp 1 / ε := by
  have hb := tri_barycentric_sum_eq_self (diamondCapTri hε) x
  have hbx := congrArg (fun v : Euc[2] ↦ v.ofLp 0) hb
  have hby := congrArg (fun v : Euc[2] ↦ v.ofLp 1) hb
  have hs := FiniteElement.sum_barycentricCoord (diamondCapTri hε) x
  rw [Fin.sum_univ_three] at hbx hby hs
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diamondCapTri_p0, diamondCapTri_p1,
    diamondCapTri_p2, p2_0, p2_1, mul_zero, zero_add] at hbx hby
  refine ⟨by field_simp [hε.ne']; nlinarith, by field_simp [hε.ne']; nlinarith,
    by field_simp [hε.ne']; linarith⟩

private lemma barycentricCoord_diamondBotTri (x : Euc[2]) :
    FiniteElement.barycentricCoord diamondBotTri 0 x = (2 - x.ofLp 0 + x.ofLp 1) / 2 ∧
    FiniteElement.barycentricCoord diamondBotTri 1 x = (x.ofLp 0 + x.ofLp 1) / 2 ∧
    FiniteElement.barycentricCoord diamondBotTri 2 x = -x.ofLp 1 := by
  have hb := tri_barycentric_sum_eq_self diamondBotTri x
  have hbx := congrArg (fun v : Euc[2] ↦ v.ofLp 0) hb
  have hby := congrArg (fun v : Euc[2] ↦ v.ofLp 1) hb
  have hs := FiniteElement.sum_barycentricCoord diamondBotTri x
  rw [Fin.sum_univ_three] at hbx hby hs
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diamondBotTri_p0, diamondBotTri_p1,
    diamondBotTri_p2, p2_0, p2_1, mul_zero, zero_add] at hbx hby
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma barycentricCoord_diamondLeftTri {ε : ℝ} (hε1 : ε < 1) (x : Euc[2]) :
    FiniteElement.barycentricCoord (diamondLeftTri hε1) 0 x = 1 - x.ofLp 0 ∧
    FiniteElement.barycentricCoord (diamondLeftTri hε1) 1 x = (x.ofLp 0 - x.ofLp 1) / (1 - ε) ∧
    FiniteElement.barycentricCoord (diamondLeftTri hε1) 2 x =
      (x.ofLp 1 - ε * x.ofLp 0) / (1 - ε) := by
  have h1e : 1 - ε ≠ 0 := by linarith
  have hb := tri_barycentric_sum_eq_self (diamondLeftTri hε1) x
  have hbx := congrArg (fun v : Euc[2] ↦ v.ofLp 0) hb
  have hby := congrArg (fun v : Euc[2] ↦ v.ofLp 1) hb
  have hs := FiniteElement.sum_barycentricCoord (diamondLeftTri hε1) x
  rw [Fin.sum_univ_three] at hbx hby hs
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diamondLeftTri_p0, diamondLeftTri_p1,
    diamondLeftTri_p2, p2_0, p2_1, mul_zero, zero_add] at hbx hby
  refine ⟨by linarith, by field_simp [h1e]; nlinarith, by field_simp [h1e]; nlinarith⟩

private lemma barycentricCoord_diamondRightTri {ε : ℝ} (hε1 : ε < 1) (x : Euc[2]) :
    FiniteElement.barycentricCoord (diamondRightTri hε1) 0 x = x.ofLp 0 - 1 ∧
    FiniteElement.barycentricCoord (diamondRightTri hε1) 1 x =
      (2 - x.ofLp 0 - x.ofLp 1) / (1 - ε) ∧
    FiniteElement.barycentricCoord (diamondRightTri hε1) 2 x =
      (x.ofLp 1 - ε * (2 - x.ofLp 0)) / (1 - ε) := by
  have h1e : 1 - ε ≠ 0 := by linarith
  have hb := tri_barycentric_sum_eq_self (diamondRightTri hε1) x
  have hbx := congrArg (fun v : Euc[2] ↦ v.ofLp 0) hb
  have hby := congrArg (fun v : Euc[2] ↦ v.ofLp 1) hb
  have hs := FiniteElement.sum_barycentricCoord (diamondRightTri hε1) x
  rw [Fin.sum_univ_three] at hbx hby hs
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diamondRightTri_p0, diamondRightTri_p1,
    diamondRightTri_p2, p2_0, p2_1, mul_zero, zero_add] at hbx hby
  refine ⟨by linarith, by field_simp [h1e]; nlinarith, by field_simp [h1e]; nlinarith⟩

private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma mem_diamondCapTri_closed {ε : ℝ} (hε : 0 < ε) (x : Euc[2]) :
    x ∈ (diamondCapTri hε).closedInterior ↔
      0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ ε * x.ofLp 0 ∧ x.ofLp 1 ≤ ε * (2 - x.ofLp 0) := by
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_diamondCapTri hε x
  rw [h0, h1, h2]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨(div_nonneg_iff.mp c).elim (fun h ↦ h.1) (fun h ↦ by linarith),
      sub_nonneg.mp ((div_nonneg_iff.mp b).elim (fun h ↦ h.1) (fun h ↦ by linarith)),
      sub_nonneg.mp ((div_nonneg_iff.mp a).elim (fun h ↦ h.1) (fun h ↦ by linarith))⟩
  · rintro ⟨a, b, c⟩
    exact ⟨div_nonneg (sub_nonneg.mpr c) (by positivity),
      div_nonneg (sub_nonneg.mpr b) (by positivity), div_nonneg a hε.le⟩

private lemma mem_diamondBotTri_closed (x : Euc[2]) :
    x ∈ diamondBotTri.closedInterior ↔
      x.ofLp 1 ≤ 0 ∧ -x.ofLp 1 ≤ x.ofLp 0 ∧ -x.ofLp 1 ≤ 2 - x.ofLp 0 := by
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_diamondBotTri x
  rw [h0, h1, h2]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c⟩; exact ⟨by linarith, by linarith, by linarith⟩

private lemma mem_diamondLeftTri_closed {ε : ℝ} (hε1 : ε < 1) (x : Euc[2]) :
    x ∈ (diamondLeftTri hε1).closedInterior ↔
      x.ofLp 0 ≤ 1 ∧ ε * x.ofLp 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ x.ofLp 0 := by
  have h1e : 0 < 1 - ε := by linarith
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_diamondLeftTri hε1 x
  rw [h0, h1, h2]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith,
      sub_nonneg.mp ((div_nonneg_iff.mp c).elim (fun h ↦ h.1) (fun h ↦ by linarith)),
      sub_nonneg.mp ((div_nonneg_iff.mp b).elim (fun h ↦ h.1) (fun h ↦ by linarith))⟩
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith, div_nonneg (sub_nonneg.mpr c) h1e.le,
      div_nonneg (sub_nonneg.mpr b) h1e.le⟩

private lemma mem_diamondRightTri_closed {ε : ℝ} (hε1 : ε < 1) (x : Euc[2]) :
    x ∈ (diamondRightTri hε1).closedInterior ↔
      1 ≤ x.ofLp 0 ∧ ε * (2 - x.ofLp 0) ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 2 - x.ofLp 0 := by
  have h1e : 0 < 1 - ε := by linarith
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_diamondRightTri hε1 x
  rw [h0, h1, h2]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith,
      sub_nonneg.mp ((div_nonneg_iff.mp c).elim (fun h ↦ h.1) (fun h ↦ by linarith)),
      sub_nonneg.mp ((div_nonneg_iff.mp b).elim (fun h ↦ h.1) (fun h ↦ by linarith))⟩
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith, div_nonneg (sub_nonneg.mpr c) h1e.le,
      div_nonneg (sub_nonneg.mpr b) h1e.le⟩

private lemma mem_interior_iff_barycentricCoord_pos {d : ℕ} [NeZero d] (T : MeshSimplex[d])
    (x : Euc[d]) :
    x ∈ interior T.closedInterior ↔
      ∀ i : Fin (d + 1), 0 < FiniteElement.barycentricCoord T i x := by
  rw [FiniteElement.interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero T i)
  rw [FiniteElement.barycentricCoord_apply_eq_norm_mul_sub, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- Explicit open-interior characterization for `diamondCapTri hε`. -/
theorem mem_diamondCapTri_int {ε : ℝ} (hε : 0 < ε) (x : Euc[2]) :
    x ∈ interior (diamondCapTri hε).closedInterior ↔
      0 < x.ofLp 1 ∧ x.ofLp 1 < ε * x.ofLp 0 ∧ x.ofLp 1 < ε * (2 - x.ofLp 0) := by
  rw [mem_interior_iff_barycentricCoord_pos, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_diamondCapTri hε x
  rw [h0, h1, h2]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨(div_pos_iff.mp c).elim (fun h ↦ h.1) (fun h ↦ by linarith),
      sub_pos.mp ((div_pos_iff.mp b).elim (fun h ↦ h.1) (fun h ↦ by linarith)),
      sub_pos.mp ((div_pos_iff.mp a).elim (fun h ↦ h.1) (fun h ↦ by linarith))⟩
  · rintro ⟨a, b, c⟩
    exact ⟨div_pos (sub_pos.mpr c) (by positivity),
      div_pos (sub_pos.mpr b) (by positivity), div_pos a hε⟩

private lemma mem_diamondBotTri_int (x : Euc[2]) :
    x ∈ interior diamondBotTri.closedInterior ↔
      x.ofLp 1 < 0 ∧ -x.ofLp 1 < x.ofLp 0 ∧ -x.ofLp 1 < 2 - x.ofLp 0 := by
  rw [mem_interior_iff_barycentricCoord_pos, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_diamondBotTri x
  rw [h0, h1, h2]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c⟩; exact ⟨by linarith, by linarith, by linarith⟩

private lemma mem_diamondLeftTri_int {ε : ℝ} (hε1 : ε < 1) (x : Euc[2]) :
    x ∈ interior (diamondLeftTri hε1).closedInterior ↔
      x.ofLp 0 < 1 ∧ ε * x.ofLp 0 < x.ofLp 1 ∧ x.ofLp 1 < x.ofLp 0 := by
  have h1e : 0 < 1 - ε := by linarith
  rw [mem_interior_iff_barycentricCoord_pos, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_diamondLeftTri hε1 x
  rw [h0, h1, h2]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith,
      sub_pos.mp ((div_pos_iff.mp c).elim (fun h ↦ h.1) (fun h ↦ by linarith)),
      sub_pos.mp ((div_pos_iff.mp b).elim (fun h ↦ h.1) (fun h ↦ by linarith))⟩
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith, div_pos (sub_pos.mpr c) h1e, div_pos (sub_pos.mpr b) h1e⟩

private lemma mem_diamondRightTri_int {ε : ℝ} (hε1 : ε < 1) (x : Euc[2]) :
    x ∈ interior (diamondRightTri hε1).closedInterior ↔
      1 < x.ofLp 0 ∧ ε * (2 - x.ofLp 0) < x.ofLp 1 ∧ x.ofLp 1 < 2 - x.ofLp 0 := by
  have h1e : 0 < 1 - ε := by linarith
  rw [mem_interior_iff_barycentricCoord_pos, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_diamondRightTri hε1 x
  rw [h0, h1, h2]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith,
      sub_pos.mp ((div_pos_iff.mp c).elim (fun h ↦ h.1) (fun h ↦ by linarith)),
      sub_pos.mp ((div_pos_iff.mp b).elim (fun h ↦ h.1) (fun h ↦ by linarith))⟩
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith, div_pos (sub_pos.mpr c) h1e, div_pos (sub_pos.mpr b) h1e⟩

private lemma diamond_abs_bounds {x : Euc[2]} (hx : x ∈ diamondClosed) :
    0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 2 ∧
      (0 ≤ x.ofLp 1 → x.ofLp 1 ≤ x.ofLp 0 ∧ x.ofLp 1 ≤ 2 - x.ofLp 0) ∧
      (x.ofLp 1 ≤ 0 → -x.ofLp 1 ≤ x.ofLp 0 ∧ -x.ofLp 1 ≤ 2 - x.ofLp 0) := by
  rw [mem_diamondClosed_iff] at hx
  rcases abs_cases (x.ofLp 0 - 1) with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
    rcases abs_cases (x.ofLp 1) with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    refine ⟨by linarith, by linarith, fun _ ↦ ⟨by linarith, by linarith⟩,
      fun _ ↦ ⟨by linarith, by linarith⟩⟩

private lemma seg_mem_convexHull_pair {u v x : Euc[2]} {s : Set Euc[2]}
    (hu : u ∈ s) (hv : v ∈ s) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : x = (1 - a) • u + a • v) : x ∈ convexHull ℝ s := by
  have hw : ∑ i : Fin 2, ![1 - a, a] i = 1 := by
    rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have haff : x = Finset.univ.affineCombination ℝ ![u, v] ![1 - a, a] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_two]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hx
  rw [haff]
  refine convexHull_mono ?_ (affineCombination_mem_convexHull (s := Finset.univ)
    (fun i _ ↦ by fin_cases i <;> [exact sub_nonneg.mpr ha1; exact ha0]) hw)
  rintro y ⟨i, rfl⟩; fin_cases i <;> assumption

private lemma closedInterior_subset_convexHull_range_tri (T : Affine.Triangle ℝ Euc[2])
    {x : Euc[2]} (hx : x ∈ T.closedInterior) : x ∈ convexHull ℝ (Set.range T.points) := by
  have hx' : Finset.univ.affineCombination ℝ T.points
      (fun i ↦ FiniteElement.barycentricCoord T i x) = x := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  rw [← hx']
  exact affineCombination_mem_convexHull
    (fun i _ ↦ (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx i)
    (FiniteElement.sum_barycentricCoord T x)

private lemma diamond_pair_disjoint_symm {A B : Set Euc[2]}
    (h : Disjoint A B) : Disjoint B A := h.symm

/-- Conformity of the 4-triangle mesh `diamondMesh hε hε1` on `diamondOpen`. -/
theorem isConformingSimplicialMesh_diamondMesh {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    IsConformingSimplicialMesh diamondOpen (diamondMesh hε hε1) := by
  let Tc := diamondCapTri hε
  let Tb := diamondBotTri
  let Tl := diamondLeftTri hε1
  let Tr := diamondRightTri hε1
  have hTc_m : Tc ∈ diamondMesh hε hε1 := (mem_diamondMesh_iff hε hε1 Tc).mpr (Or.inl rfl)
  have hTb_m : Tb ∈ diamondMesh hε hε1 :=
    (mem_diamondMesh_iff hε hε1 Tb).mpr (Or.inr (Or.inl rfl))
  have hTl_m : Tl ∈ diamondMesh hε hε1 :=
    (mem_diamondMesh_iff hε hε1 Tl).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hTr_m : Tr ∈ diamondMesh hε hε1 :=
    (mem_diamondMesh_iff hε hε1 Tr).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hmem_cl : ∀ T ∈ diamondMesh hε hε1, T.closedInterior ⊆ diamondClosed := by
    intro T hT x hx
    rw [mem_diamondClosed_iff]; rw [mem_diamondMesh_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · obtain ⟨hy0, hyx, hy2⟩ := (mem_diamondCapTri_closed hε x).mp hx
      have hx0 : 0 ≤ x.ofLp 0 := by nlinarith
      have hx2 : x.ofLp 0 ≤ 2 := by nlinarith
      rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0]; nlinarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0]; nlinarith
    · obtain ⟨hy0, hyx, hy2⟩ := (mem_diamondBotTri_closed x).mp hx
      rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0]; linarith
    · obtain ⟨hx1, hyx, hyx0⟩ := (mem_diamondLeftTri_closed hε1 x).mp hx
      have hy0 : 0 ≤ x.ofLp 1 := by nlinarith
      rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0]; linarith
    · obtain ⟨hx1, hyx, hy2⟩ := (mem_diamondRightTri_closed hε1 x).mp hx
      have hy0 : 0 ≤ x.ofLp 1 := by nlinarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0]; linarith
  have hiUnion : (⋃ T ∈ diamondMesh hε hε1, T.closedInterior) = closure diamondOpen := by
    rw [closure_diamondOpen]
    refine Subset.antisymm (iUnion₂_subset hmem_cl) fun x hx ↦ ?_
    obtain ⟨hx0, hx2, hpos, hneg⟩ := diamond_abs_bounds hx
    simp only [mem_iUnion, exists_prop]
    rcases le_or_gt (x.ofLp 1) 0 with hy0 | hy0
    · exact ⟨Tb, hTb_m, (mem_diamondBotTri_closed x).mpr ⟨hy0, (hneg hy0).1, (hneg hy0).2⟩⟩
    · rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · rcases le_total (x.ofLp 1) (ε * x.ofLp 0) with hcap | hup
        · exact ⟨Tc, hTc_m, (mem_diamondCapTri_closed hε x).mpr
            ⟨hy0.le, hcap, hcap.trans (mul_le_mul_of_nonneg_left (by linarith) hε.le)⟩⟩
        · exact ⟨Tl, hTl_m, (mem_diamondLeftTri_closed hε1 x).mpr ⟨hx1, hup, (hpos hy0.le).1⟩⟩
      · rcases le_total (x.ofLp 1) (ε * (2 - x.ofLp 0)) with hcap | hup
        · exact ⟨Tc, hTc_m, (mem_diamondCapTri_closed hε x).mpr
            ⟨hy0.le, hcap.trans (mul_le_mul_of_nonneg_left (by linarith) hε.le), hcap⟩⟩
        · exact ⟨Tr, hTr_m, (mem_diamondRightTri_closed hε1 x).mpr ⟨hx1, hup, (hpos hy0.le).2⟩⟩
  have hint_sub : ∀ {T}, T ∈ diamondMesh hε hε1 → interior T.closedInterior ⊆ diamondOpen := by
    intro T hT x hx
    have hx_cl : x ∈ diamondClosed := hmem_cl T hT (interior_subset hx)
    rw [mem_diamondOpen_iff]
    by_contra hnot
    have heq : |x.ofLp 0 - 1| + |x.ofLp 1| = 1 :=
      le_antisymm ((mem_diamondClosed_iff x).mp hx_cl) (not_lt.mp hnot)
    rw [mem_diamondMesh_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · obtain ⟨hy0, hyx, hy2⟩ := (mem_diamondCapTri_int hε x).mp hx
      rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0.le] at heq
        have : x.ofLp 1 < x.ofLp 0 := hyx.trans (mul_lt_of_lt_one_left (by linarith) hε1)
        linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0.le] at heq
        have : x.ofLp 1 < 2 - x.ofLp 0 := hy2.trans (mul_lt_of_lt_one_left (by linarith) hε1)
        linarith
    · obtain ⟨hy0, hyx, hy2⟩ := (mem_diamondBotTri_int x).mp hx
      rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0.le] at heq; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0.le] at heq; linarith
    · obtain ⟨hx1, hyx, hyx0⟩ := (mem_diamondLeftTri_int hε1 x).mp hx
      have hy0 : 0 ≤ x.ofLp 1 := by nlinarith
      rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0] at heq; linarith
    · obtain ⟨hx1, hyx, hy2⟩ := (mem_diamondRightTri_int hε1 x).mp hx
      have hy0 : 0 ≤ x.ofLp 1 := by nlinarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0] at heq; linarith
  have hneq_cb : Tc ≠ Tb := fun h ↦ by
    have := congrArg (fun T : Affine.Triangle ℝ Euc[2] ↦ (T.points 2).ofLp 1) h
    simp only [Tc, Tb, diamondCapTri_p2, diamondBotTri_p2, p2_1] at this; linarith
  have hneq_cl : Tc ≠ Tl := fun h ↦ by
    have := congrArg (fun T : Affine.Triangle ℝ Euc[2] ↦ (T.points 1).ofLp 0) h
    simp only [Tc, Tl, diamondCapTri_p1, diamondLeftTri_p1, p2_0] at this; norm_num at this
  have hneq_cr : Tc ≠ Tr := fun h ↦ by
    have := congrArg (fun T : Affine.Triangle ℝ Euc[2] ↦ (T.points 0).ofLp 0) h
    simp only [Tc, Tr, diamondCapTri_p0, diamondRightTri_p0, p2_0] at this; norm_num at this
  have hneq_bl : Tb ≠ Tl := fun h ↦ by
    have := congrArg (fun T : Affine.Triangle ℝ Euc[2] ↦ (T.points 1).ofLp 0) h
    simp only [Tb, Tl, diamondBotTri_p1, diamondLeftTri_p1, p2_0] at this; norm_num at this
  have hneq_br : Tb ≠ Tr := fun h ↦ by
    have := congrArg (fun T : Affine.Triangle ℝ Euc[2] ↦ (T.points 0).ofLp 0) h
    simp only [Tb, Tr, diamondBotTri_p0, diamondRightTri_p0, p2_0] at this; norm_num at this
  have hneq_lr : Tl ≠ Tr := fun h ↦ by
    have := congrArg (fun T : Affine.Triangle ℝ Euc[2] ↦ (T.points 0).ofLp 0) h
    simp only [Tl, Tr, diamondLeftTri_p0, diamondRightTri_p0, p2_0] at this; norm_num at this
  have hd_cb' : Disjoint (interior Tc.closedInterior) (interior Tb.closedInterior) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have h1 := (mem_diamondCapTri_int hε x).mp hx1
      have h2 := (mem_diamondBotTri_int x).mp hx2
      linarith
  have hd_cl' : Disjoint (interior Tc.closedInterior) (interior Tl.closedInterior) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have h1 := (mem_diamondCapTri_int hε x).mp hx1
      have h2 := (mem_diamondLeftTri_int hε1 x).mp hx2
      linarith
  have hd_cr' : Disjoint (interior Tc.closedInterior) (interior Tr.closedInterior) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have h1 := (mem_diamondCapTri_int hε x).mp hx1
      have h2 := (mem_diamondRightTri_int hε1 x).mp hx2
      linarith
  have hd_bl' : Disjoint (interior Tb.closedInterior) (interior Tl.closedInterior) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have h1 := (mem_diamondBotTri_int x).mp hx1
      have h2 := (mem_diamondLeftTri_int hε1 x).mp hx2
      nlinarith
  have hd_br' : Disjoint (interior Tb.closedInterior) (interior Tr.closedInterior) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have h1 := (mem_diamondBotTri_int x).mp hx1
      have h2 := (mem_diamondRightTri_int hε1 x).mp hx2
      nlinarith
  have hd_lr' : Disjoint (interior Tl.closedInterior) (interior Tr.closedInterior) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have h1 := (mem_diamondLeftTri_int hε1 x).mp hx1
      have h2 := (mem_diamondRightTri_int hε1 x).mp hx2
      linarith
  have hdisj : ∀ {T₁}, T₁ ∈ diamondMesh hε hε1 → ∀ {T₂}, T₂ ∈ diamondMesh hε hε1 →
      T₁ ≠ T₂ → Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior) := by
    intro T₁ h₁ T₂ h₂ hne
    rw [mem_diamondMesh_iff] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hd_cb'
    · exact hd_cl'
    · exact hd_cr'
    · exact hd_cb'.symm
    · exact absurd rfl hne
    · exact hd_bl'
    · exact hd_br'
    · exact hd_cl'.symm
    · exact hd_bl'.symm
    · exact absurd rfl hne
    · exact hd_lr'
    · exact hd_cr'.symm
    · exact hd_br'.symm
    · exact hd_lr'.symm
    · exact absurd rfl hne
  have hface_pair : ∀ {T₁ T₂ : Affine.Triangle ℝ Euc[2]} {i₁ i₂ : Fin 3},
      T₁ ∈ diamondMesh hε hε1 → T₂ ∈ diamondMesh hε hε1 → T₁ ≠ T₂ →
      (∀ x, (x ∈ T₁.closedInterior ∧ FiniteElement.barycentricCoord T₁ i₁ x = 0) ↔
        (x ∈ T₂.closedInterior ∧ FiniteElement.barycentricCoord T₂ i₂ x = 0)) →
      FiniteElement.simplexFace T₁ i₁ = FiniteElement.simplexFace T₂ i₂ ∧
        FiniteElement.simplexOutwardNormal T₂ i₂ = -FiniteElement.simplexOutwardNormal T₁ i₁ := by
    intro T₁ T₂ i₁ i₂ h₁ h₂ hne hiff
    have hf : FiniteElement.simplexFace T₁ i₁ = FiniteElement.simplexFace T₂ i₂ := by
      ext x; exact hiff x
    exact ⟨hf, by
      rw [FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq (hdisj h₁ h₂ hne) hf,
        neg_neg]⟩
  have hfront_sub_tc_bot_0 : FiniteElement.simplexFace Tb 0 ⊆ frontier diamondOpen := by
    intro x hx; rw [frontier_diamondOpen, mem_ofPred_eq]
    obtain ⟨hcx, hb0⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hy0, _, hy2⟩ := (mem_diamondBotTri_closed x).mp hcx
    rw [(barycentricCoord_diamondBotTri x).1] at hb0
    rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0]; linarith
  have hfront_sub_tc_bot_1 : FiniteElement.simplexFace Tb 1 ⊆ frontier diamondOpen := by
    intro x hx; rw [frontier_diamondOpen, mem_ofPred_eq]
    obtain ⟨hcx, hb1⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hy0, hyx, _⟩ := (mem_diamondBotTri_closed x).mp hcx
    rw [(barycentricCoord_diamondBotTri x).2.1] at hb1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0]; linarith
  have hfront_sub_tl_1 : FiniteElement.simplexFace Tl 1 ⊆ frontier diamondOpen := by
    intro x hx; rw [frontier_diamondOpen, mem_ofPred_eq]
    obtain ⟨hcx, hb1⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hx1, hyx, _⟩ := (mem_diamondLeftTri_closed hε1 x).mp hcx
    rw [(barycentricCoord_diamondLeftTri hε1 x).2.1] at hb1
    have hxy : x.ofLp 0 = x.ofLp 1 := by
      have : x.ofLp 0 - x.ofLp 1 = 0 := (div_eq_zero_iff.mp hb1).resolve_right (by linarith)
      linarith
    have hy0 : 0 ≤ x.ofLp 1 := by nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0]; linarith
  have hfront_sub_tr_1 : FiniteElement.simplexFace Tr 1 ⊆ frontier diamondOpen := by
    intro x hx; rw [frontier_diamondOpen, mem_ofPred_eq]
    obtain ⟨hcx, hb1⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hx1, _, _⟩ := (mem_diamondRightTri_closed hε1 x).mp hcx
    rw [(barycentricCoord_diamondRightTri hε1 x).2.1] at hb1
    have hxy : 2 - x.ofLp 0 = x.ofLp 1 := by
      have : 2 - x.ofLp 0 - x.ofLp 1 = 0 := (div_eq_zero_iff.mp hb1).resolve_right (by linarith)
      linarith
    have hy0 : 0 ≤ x.ofLp 1 := by nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0]; linarith
  have hfront : frontier diamondOpen = ⋃ T ∈ diamondMesh hε hε1,
      ⋃ (i : Fin 3) (_ : FiniteElement.simplexFace T i ⊆ frontier diamondOpen),
        FiniteElement.simplexFace T i := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (iUnion₂_subset fun _ _ ↦ iUnion₂_subset fun _ hsub ↦ hsub)
    rw [frontier_diamondOpen, mem_ofPred_eq] at hx
    obtain ⟨hx0, hx2, hpos, hneg⟩ := diamond_abs_bounds (hx.le : x ∈ diamondClosed)
    simp only [mem_iUnion, exists_prop]
    rcases le_or_gt (x.ofLp 1) 0 with hy0 | hy0
    · rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · have hxy : x.ofLp 0 + x.ofLp 1 = 0 := by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0] at hx; linarith
        refine ⟨Tb, hTb_m, 1, hfront_sub_tc_bot_1, FiniteElement.mem_simplexFace_iff.mpr
            ⟨(mem_diamondBotTri_closed x).mpr ⟨hy0, (hneg hy0).1, (hneg hy0).2⟩,
              by rw [(barycentricCoord_diamondBotTri x).2.1, hxy, zero_div]⟩⟩
      · have hxy : 2 - x.ofLp 0 + x.ofLp 1 = 0 := by
          rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0] at hx; linarith
        refine ⟨Tb, hTb_m, 0, hfront_sub_tc_bot_0, FiniteElement.mem_simplexFace_iff.mpr
            ⟨(mem_diamondBotTri_closed x).mpr ⟨hy0, (hneg hy0).1, (hneg hy0).2⟩,
              by rw [(barycentricCoord_diamondBotTri x).1, hxy, zero_div]⟩⟩
    · rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · have hxy : x.ofLp 0 = x.ofLp 1 := by
          rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0.le] at hx; linarith
        refine ⟨Tl, hTl_m, 1, hfront_sub_tl_1, FiniteElement.mem_simplexFace_iff.mpr
            ⟨(mem_diamondLeftTri_closed hε1 x).mpr ⟨hx1, by nlinarith, (hpos hy0.le).1⟩,
              by rw [(barycentricCoord_diamondLeftTri hε1 x).2.1, hxy, sub_self, zero_div]⟩⟩
      · have hxy : 2 - x.ofLp 0 = x.ofLp 1 := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0.le] at hx; linarith
        refine ⟨Tr, hTr_m, 1, hfront_sub_tr_1, FiniteElement.mem_simplexFace_iff.mpr
            ⟨(mem_diamondRightTri_closed hε1 x).mpr ⟨hx1, by nlinarith, (hpos hy0.le).2⟩,
              by rw [(barycentricCoord_diamondRightTri hε1 x).2.1, hxy, sub_self, zero_div]⟩⟩
  have hopen_tc_tb : FiniteElement.openSimplexFace Tc 2 ⊆ diamondOpen := fun x hx ↦ by
    obtain ⟨hb2, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h0 := hbpos 0 (by decide); have h1 := hbpos 1 (by decide)
    rw [(barycentricCoord_diamondCapTri hε x).2.2] at hb2
    rw [(barycentricCoord_diamondCapTri hε x).1] at h0
    rw [(barycentricCoord_diamondCapTri hε x).2.1] at h1
    have hy : x.ofLp 1 = 0 := (div_eq_zero_iff.mp hb2).resolve_right hε.ne'
    have hx0 : 0 < x.ofLp 0 := by
      have : 0 < ε * x.ofLp 0 - x.ofLp 1 :=
        (div_pos_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      nlinarith
    have hx2 : x.ofLp 0 < 2 := by
      have : 0 < ε * (2 - x.ofLp 0) - x.ofLp 1 :=
        (div_pos_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      nlinarith
    rw [mem_diamondOpen_iff, hy, abs_zero, add_zero, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hopen_tb_tc : FiniteElement.openSimplexFace Tb 2 ⊆ diamondOpen := fun x hx ↦ by
    obtain ⟨hb2, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h0 := hbpos 0 (by decide); have h1 := hbpos 1 (by decide)
    rw [(barycentricCoord_diamondBotTri x).2.2] at hb2
    rw [(barycentricCoord_diamondBotTri x).1] at h0
    rw [(barycentricCoord_diamondBotTri x).2.1] at h1
    rw [mem_diamondOpen_iff, show x.ofLp 1 = 0 by linarith, abs_zero, add_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hopen_tc_tl : FiniteElement.openSimplexFace Tc 1 ⊆ diamondOpen := fun x hx ↦ by
    obtain ⟨hb1, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h0 := hbpos 0 (by decide); have h2 := hbpos 2 (by decide)
    rw [(barycentricCoord_diamondCapTri hε x).2.1] at hb1
    rw [(barycentricCoord_diamondCapTri hε x).1] at h0
    rw [(barycentricCoord_diamondCapTri hε x).2.2] at h2
    have hy : x.ofLp 1 = ε * x.ofLp 0 := by
      have : ε * x.ofLp 0 - x.ofLp 1 = 0 := (div_eq_zero_iff.mp hb1).resolve_right (by linarith)
      linarith
    have hy0 : 0 < x.ofLp 1 := (div_pos_iff.mp h2).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    have hx1 : x.ofLp 0 < 1 := by
      have : 0 < ε * (2 - x.ofLp 0) - x.ofLp 1 :=
        (div_pos_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      nlinarith
    rw [mem_diamondOpen_iff, abs_of_nonpos (by linarith), abs_of_nonneg hy0.le]; nlinarith
  have hopen_tl_tc : FiniteElement.openSimplexFace Tl 2 ⊆ diamondOpen := fun x hx ↦ by
    obtain ⟨hb2, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h0 := hbpos 0 (by decide); have h1 := hbpos 1 (by decide)
    rw [(barycentricCoord_diamondLeftTri hε1 x).2.2] at hb2
    rw [(barycentricCoord_diamondLeftTri hε1 x).1] at h0
    rw [(barycentricCoord_diamondLeftTri hε1 x).2.1] at h1
    have hy : x.ofLp 1 = ε * x.ofLp 0 := by
      have : x.ofLp 1 - ε * x.ofLp 0 = 0 := (div_eq_zero_iff.mp hb2).resolve_right (by linarith)
      linarith
    have hx0 : 0 < x.ofLp 0 - x.ofLp 1 :=
      (div_pos_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    have hpos0 : 0 < x.ofLp 0 := by nlinarith
    rw [mem_diamondOpen_iff, abs_of_nonpos (by linarith), abs_of_nonneg (by nlinarith)]; nlinarith
  have hopen_tc_tr : FiniteElement.openSimplexFace Tc 0 ⊆ diamondOpen := fun x hx ↦ by
    obtain ⟨hb0, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h1 := hbpos 1 (by decide); have h2 := hbpos 2 (by decide)
    rw [(barycentricCoord_diamondCapTri hε x).1] at hb0
    rw [(barycentricCoord_diamondCapTri hε x).2.1] at h1
    rw [(barycentricCoord_diamondCapTri hε x).2.2] at h2
    have hy : x.ofLp 1 = ε * (2 - x.ofLp 0) := by
      have : ε * (2 - x.ofLp 0) - x.ofLp 1 = 0 :=
        (div_eq_zero_iff.mp hb0).resolve_right (by linarith)
      linarith
    have hy0 : 0 < x.ofLp 1 := (div_pos_iff.mp h2).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    have hx1 : 1 < x.ofLp 0 := by
      have : 0 < ε * x.ofLp 0 - x.ofLp 1 :=
        (div_pos_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      nlinarith
    rw [mem_diamondOpen_iff, abs_of_nonneg (by linarith), abs_of_nonneg hy0.le]; nlinarith
  have hopen_tr_tc : FiniteElement.openSimplexFace Tr 2 ⊆ diamondOpen := fun x hx ↦ by
    obtain ⟨hb2, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h0 := hbpos 0 (by decide); have h1 := hbpos 1 (by decide)
    rw [(barycentricCoord_diamondRightTri hε1 x).2.2] at hb2
    rw [(barycentricCoord_diamondRightTri hε1 x).1] at h0
    rw [(barycentricCoord_diamondRightTri hε1 x).2.1] at h1
    have hy : x.ofLp 1 = ε * (2 - x.ofLp 0) := by
      have : x.ofLp 1 - ε * (2 - x.ofLp 0) = 0 :=
        (div_eq_zero_iff.mp hb2).resolve_right (by linarith)
      linarith
    have hx2 : 0 < 2 - x.ofLp 0 - x.ofLp 1 :=
      (div_pos_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    rw [mem_diamondOpen_iff, abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]; nlinarith
  have hopen_tl_tr : FiniteElement.openSimplexFace Tl 0 ⊆ diamondOpen := fun x hx ↦ by
    obtain ⟨hb0, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h1 := hbpos 1 (by decide); have h2 := hbpos 2 (by decide)
    rw [(barycentricCoord_diamondLeftTri hε1 x).1] at hb0
    rw [(barycentricCoord_diamondLeftTri hε1 x).2.1] at h1
    rw [(barycentricCoord_diamondLeftTri hε1 x).2.2] at h2
    have hx1 : x.ofLp 0 = 1 := by linarith
    have hy1 : x.ofLp 1 < 1 := by
      have : 0 < x.ofLp 0 - x.ofLp 1 := (div_pos_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      linarith
    have hye : ε < x.ofLp 1 := by
      have : 0 < x.ofLp 1 - ε * x.ofLp 0 :=
        (div_pos_iff.mp h2).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      nlinarith
    rw [mem_diamondOpen_iff, hx1, sub_self, abs_zero, zero_add, abs_of_nonneg (by linarith)]
    exact hy1
  have hopen_tr_tl : FiniteElement.openSimplexFace Tr 0 ⊆ diamondOpen := fun x hx ↦ by
    obtain ⟨hb0, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h1 := hbpos 1 (by decide); have h2 := hbpos 2 (by decide)
    rw [(barycentricCoord_diamondRightTri hε1 x).1] at hb0
    rw [(barycentricCoord_diamondRightTri hε1 x).2.1] at h1
    rw [(barycentricCoord_diamondRightTri hε1 x).2.2] at h2
    have hx1 : x.ofLp 0 = 1 := by linarith
    have hy1 : x.ofLp 1 < 1 := by
      have : 0 < 2 - x.ofLp 0 - x.ofLp 1 :=
        (div_pos_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      linarith
    have hye : ε < x.ofLp 1 := by
      have : 0 < x.ofLp 1 - ε * (2 - x.ofLp 0) :=
        (div_pos_iff.mp h2).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      nlinarith
    rw [mem_diamondOpen_iff, hx1, sub_self, abs_zero, zero_add, abs_of_nonneg (by linarith)]
    exact hy1
  have hd_cb : ∀ x, (x ∈ Tc.closedInterior ∧ FiniteElement.barycentricCoord Tc 2 x = 0) ↔
      (x ∈ Tb.closedInterior ∧ FiniteElement.barycentricCoord Tb 2 x = 0) := fun x ↦ by
    rw [mem_diamondCapTri_closed, mem_diamondBotTri_closed,
      (barycentricCoord_diamondCapTri hε x).2.2, (barycentricCoord_diamondBotTri x).2.2]
    constructor <;> rintro ⟨⟨a, b, c⟩, heq⟩
    · have hy0 : x.ofLp 1 = 0 := (div_eq_zero_iff.mp heq).resolve_right hε.ne'
      exact ⟨⟨hy0.le, by nlinarith, by nlinarith⟩, by linarith⟩
    · have hy0 : x.ofLp 1 = 0 := by linarith
      exact ⟨⟨hy0.ge, by nlinarith, by nlinarith⟩, by simp [hy0]⟩
  have hd_cl : ∀ x, (x ∈ Tc.closedInterior ∧ FiniteElement.barycentricCoord Tc 1 x = 0) ↔
      (x ∈ Tl.closedInterior ∧ FiniteElement.barycentricCoord Tl 2 x = 0) := fun x ↦ by
    rw [mem_diamondCapTri_closed, mem_diamondLeftTri_closed,
      (barycentricCoord_diamondCapTri hε x).2.1, (barycentricCoord_diamondLeftTri hε1 x).2.2]
    constructor <;> rintro ⟨⟨a, b, c⟩, heq⟩
    · have hye : x.ofLp 1 = ε * x.ofLp 0 := by
        have h := (div_eq_zero_iff.mp heq).resolve_right (by linarith); linarith
      exact ⟨⟨by nlinarith, hye.ge, by nlinarith⟩, by rw [hye, sub_self, zero_div]⟩
    · have hye : x.ofLp 1 = ε * x.ofLp 0 := by
        have h := (div_eq_zero_iff.mp heq).resolve_right (by linarith); linarith
      exact ⟨⟨by nlinarith, hye.le, by nlinarith⟩, by rw [hye, sub_self, zero_div]⟩
  have hd_cr : ∀ x, (x ∈ Tc.closedInterior ∧ FiniteElement.barycentricCoord Tc 0 x = 0) ↔
      (x ∈ Tr.closedInterior ∧ FiniteElement.barycentricCoord Tr 2 x = 0) := fun x ↦ by
    rw [mem_diamondCapTri_closed, mem_diamondRightTri_closed,
      (barycentricCoord_diamondCapTri hε x).1, (barycentricCoord_diamondRightTri hε1 x).2.2]
    constructor <;> rintro ⟨⟨a, b, c⟩, heq⟩
    · have hye : x.ofLp 1 = ε * (2 - x.ofLp 0) := by
        have h := (div_eq_zero_iff.mp heq).resolve_right (by linarith); linarith
      exact ⟨⟨by nlinarith, hye.ge, by nlinarith⟩, by rw [hye, sub_self, zero_div]⟩
    · have hye : x.ofLp 1 = ε * (2 - x.ofLp 0) := by
        have h := (div_eq_zero_iff.mp heq).resolve_right (by linarith); linarith
      exact ⟨⟨by nlinarith, by nlinarith, hye.le⟩, by rw [hye, sub_self, zero_div]⟩
  have hd_lr : ∀ x, (x ∈ Tl.closedInterior ∧ FiniteElement.barycentricCoord Tl 0 x = 0) ↔
      (x ∈ Tr.closedInterior ∧ FiniteElement.barycentricCoord Tr 0 x = 0) := fun x ↦ by
    rw [mem_diamondLeftTri_closed, mem_diamondRightTri_closed,
      (barycentricCoord_diamondLeftTri hε1 x).1, (barycentricCoord_diamondRightTri hε1 x).1]
    constructor <;> rintro ⟨⟨a, b, c⟩, heq⟩
    · have hx1 : x.ofLp 0 = 1 := by linarith
      exact ⟨⟨hx1.ge, by nlinarith, by linarith⟩, by linarith⟩
    · have hx1 : x.ofLp 0 = 1 := by linarith
      exact ⟨⟨hx1.le, by nlinarith, by linarith⟩, by linarith⟩
  have hdich : ∀ {T}, T ∈ diamondMesh hε hε1 → ∀ i : Fin 3,
      FiniteElement.simplexFace T i ⊆ frontier diamondOpen ∨
        (FiniteElement.openSimplexFace T i ⊆ diamondOpen ∧ ∃ T' ∈ diamondMesh hε hε1,
          ∃ i' : Fin 3, FiniteElement.simplexFace T i = FiniteElement.simplexFace T' i' ∧
            FiniteElement.simplexOutwardNormal T' i' =
              -FiniteElement.simplexOutwardNormal T i) := by
    intro T hT i
    rw [mem_diamondMesh_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · obtain ⟨hf, hn⟩ := hface_pair (i₁ := 0) (i₂ := 2) hTc_m hTr_m hneq_cr hd_cr
      exact Or.inr ⟨hopen_tc_tr, Tr, hTr_m, 2, hf, hn⟩
    · obtain ⟨hf, hn⟩ := hface_pair (i₁ := 1) (i₂ := 2) hTc_m hTl_m hneq_cl hd_cl
      exact Or.inr ⟨hopen_tc_tl, Tl, hTl_m, 2, hf, hn⟩
    · obtain ⟨hf, hn⟩ := hface_pair (i₁ := 2) (i₂ := 2) hTc_m hTb_m hneq_cb hd_cb
      exact Or.inr ⟨hopen_tc_tb, Tb, hTb_m, 2, hf, hn⟩
    · exact Or.inl hfront_sub_tc_bot_0
    · exact Or.inl hfront_sub_tc_bot_1
    · obtain ⟨hf, hn⟩ := hface_pair (i₁ := 2) (i₂ := 2) hTc_m hTb_m hneq_cb hd_cb
      exact Or.inr ⟨hopen_tb_tc, Tc, hTc_m, 2, hf.symm, by rw [hn, neg_neg]⟩
    · obtain ⟨hf, hn⟩ := hface_pair (i₁ := 0) (i₂ := 0) hTl_m hTr_m hneq_lr hd_lr
      exact Or.inr ⟨hopen_tl_tr, Tr, hTr_m, 0, hf, hn⟩
    · exact Or.inl hfront_sub_tl_1
    · obtain ⟨hf, hn⟩ := hface_pair (i₁ := 1) (i₂ := 2) hTc_m hTl_m hneq_cl hd_cl
      exact Or.inr ⟨hopen_tl_tc, Tc, hTc_m, 1, hf.symm, by rw [hn, neg_neg]⟩
    · obtain ⟨hf, hn⟩ := hface_pair (i₁ := 0) (i₂ := 0) hTl_m hTr_m hneq_lr hd_lr
      exact Or.inr ⟨hopen_tr_tl, Tl, hTl_m, 0, hf.symm, by rw [hn, neg_neg]⟩
    · exact Or.inl hfront_sub_tr_1
    · obtain ⟨hf, hn⟩ := hface_pair (i₁ := 0) (i₂ := 2) hTc_m hTr_m hneq_cr hd_cr
      exact Or.inr ⟨hopen_tr_tc, Tc, hTc_m, 0, hf.symm, by rw [hn, neg_neg]⟩
  have hinter : ∀ {T₁}, T₁ ∈ diamondMesh hε hε1 → ∀ {T₂}, T₂ ∈ diamondMesh hε hε1 →
      T₁.closedInterior ∩ T₂.closedInterior ⊆
        convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points) := by
    have mem_pt : ∀ (T : Affine.Triangle ℝ Euc[2]) (i : Fin 3), T.points i ∈ Set.range T.points :=
      fun T i ↦ ⟨i, rfl⟩
    have pair_inter : ∀ {T₁ T₂ : Affine.Triangle ℝ Euc[2]} {u v x : Euc[2]}
        (hu₁ : u ∈ Set.range T₁.points) (hu₂ : u ∈ Set.range T₂.points)
        (hv₁ : v ∈ Set.range T₁.points) (hv₂ : v ∈ Set.range T₂.points)
        {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : x = (1 - a) • u + a • v),
        x ∈ convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points) :=
      fun {_ _ _ _ _} hu₁ hu₂ hv₁ hv₂ {a} ha0 ha1 hx ↦
        seg_mem_convexHull_pair (Set.mem_inter hu₁ hu₂) (Set.mem_inter hv₁ hv₂) a ha0 ha1 hx
    have single_inter : ∀ {T₁ T₂ : Affine.Triangle ℝ Euc[2]} {u : Euc[2]}
        (hu₁ : u ∈ Set.range T₁.points) (hu₂ : u ∈ Set.range T₂.points),
        u ∈ convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points) :=
      fun {_ _ _} hu₁ hu₂ ↦ subset_convexHull ℝ _ (Set.mem_inter hu₁ hu₂)
    have hcb : ∀ {x : Euc[2]}, x ∈ Tc.closedInterior ∩ Tb.closedInterior →
        x ∈ convexHull ℝ (Set.range Tc.points ∩ Set.range Tb.points) := fun {x} ⟨hx1, hx2⟩ ↦ by
      obtain ⟨hy0, hyx, hy2⟩ := (mem_diamondCapTri_closed hε x).mp hx1
      obtain ⟨hy0', _, _⟩ := (mem_diamondBotTri_closed x).mp hx2
      have hy : x.ofLp 1 = 0 := le_antisymm hy0' hy0
      refine pair_inter (u := p2 0 0) (v := p2 2 0) (mem_pt Tc 0) (mem_pt Tb 0)
        (mem_pt Tc 1) (mem_pt Tb 1) (a := x.ofLp 0 / 2) (by nlinarith) (by nlinarith) ?_
      ext i; fin_cases i <;> simp [diamondPt_def, hy]
    have hcl : ∀ {x : Euc[2]}, x ∈ Tc.closedInterior ∩ Tl.closedInterior →
        x ∈ convexHull ℝ (Set.range Tc.points ∩ Set.range Tl.points) := fun {x} ⟨hx1, hx2⟩ ↦ by
      obtain ⟨hy0, hyx, _⟩ := (mem_diamondCapTri_closed hε x).mp hx1
      obtain ⟨hx1', hyx', _⟩ := (mem_diamondLeftTri_closed hε1 x).mp hx2
      have hye : x.ofLp 1 = ε * x.ofLp 0 := le_antisymm hyx hyx'
      refine pair_inter (u := p2 0 0) (v := p2 1 ε) (mem_pt Tc 0) (mem_pt Tl 0)
        (mem_pt Tc 2) (mem_pt Tl 1) (a := x.ofLp 0) (by nlinarith) hx1' ?_
      ext i; fin_cases i <;> simp [diamondPt_def, hye]; ring
    have hcr : ∀ {x : Euc[2]}, x ∈ Tc.closedInterior ∩ Tr.closedInterior →
        x ∈ convexHull ℝ (Set.range Tc.points ∩ Set.range Tr.points) := fun {x} ⟨hx1, hx2⟩ ↦ by
      obtain ⟨hy0, _, hy2⟩ := (mem_diamondCapTri_closed hε x).mp hx1
      obtain ⟨hx1', hy2', _⟩ := (mem_diamondRightTri_closed hε1 x).mp hx2
      have hye : x.ofLp 1 = ε * (2 - x.ofLp 0) := le_antisymm hy2 hy2'
      refine pair_inter (u := p2 2 0) (v := p2 1 ε) (mem_pt Tc 1) (mem_pt Tr 0)
        (mem_pt Tc 2) (mem_pt Tr 1) (a := 2 - x.ofLp 0) (by nlinarith) (by linarith) ?_
      ext i; fin_cases i <;> simp [diamondPt_def, hye] <;> ring
    have hbl : ∀ {x : Euc[2]}, x ∈ Tb.closedInterior ∩ Tl.closedInterior →
        x ∈ convexHull ℝ (Set.range Tb.points ∩ Set.range Tl.points) := fun {x} ⟨hx1, hx2⟩ ↦ by
      obtain ⟨hy0, hyx, _⟩ := (mem_diamondBotTri_closed x).mp hx1
      obtain ⟨hx1', hyx', hyx0⟩ := (mem_diamondLeftTri_closed hε1 x).mp hx2
      have hxy : x.ofLp 0 = 0 ∧ x.ofLp 1 = 0 := ⟨by nlinarith, by nlinarith⟩
      have hx_eq : x = p2 0 0 := by ext i; fin_cases i <;> simp [diamondPt_def, hxy.1, hxy.2]
      rw [hx_eq]; exact single_inter (mem_pt Tb 0) (mem_pt Tl 0)
    have hbr : ∀ {x : Euc[2]}, x ∈ Tb.closedInterior ∩ Tr.closedInterior →
        x ∈ convexHull ℝ (Set.range Tb.points ∩ Set.range Tr.points) := fun {x} ⟨hx1, hx2⟩ ↦ by
      obtain ⟨hy0, _, hy2⟩ := (mem_diamondBotTri_closed x).mp hx1
      obtain ⟨hx1', hy2', hy22⟩ := (mem_diamondRightTri_closed hε1 x).mp hx2
      have hxy : x.ofLp 0 = 2 ∧ x.ofLp 1 = 0 := ⟨by nlinarith, by nlinarith⟩
      have hx_eq : x = p2 2 0 := by ext i; fin_cases i <;> simp [diamondPt_def, hxy.1, hxy.2]
      rw [hx_eq]; exact single_inter (mem_pt Tb 1) (mem_pt Tr 0)
    have hlr : ∀ {x : Euc[2]}, x ∈ Tl.closedInterior ∩ Tr.closedInterior →
        x ∈ convexHull ℝ (Set.range Tl.points ∩ Set.range Tr.points) := fun {x} ⟨hx1, hx2⟩ ↦ by
      obtain ⟨hx1', hyx', hyx0⟩ := (mem_diamondLeftTri_closed hε1 x).mp hx1
      obtain ⟨hx1'', hy2', hy22⟩ := (mem_diamondRightTri_closed hε1 x).mp hx2
      have hx1e : x.ofLp 0 = 1 := le_antisymm hx1' hx1''
      have h1e : 1 - ε ≠ 0 := by linarith
      refine pair_inter (u := p2 1 ε) (v := p2 1 1) (mem_pt Tl 1) (mem_pt Tr 1)
        (mem_pt Tl 2) (mem_pt Tr 2) (a := (x.ofLp 1 - ε) / (1 - ε))
        (div_nonneg (sub_nonneg.mpr (by nlinarith)) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith)) ?_
      ext i; fin_cases i <;> simp [diamondPt_def, hx1e]; field_simp [h1e]; ring
    intro T₁ h₁ T₂ h₂ x hx
    rw [mem_diamondMesh_iff] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl
    · rw [Set.inter_self]; exact closedInterior_subset_convexHull_range_tri _ hx.1
    · exact hcb hx
    · exact hcl hx
    · exact hcr hx
    · rw [Set.inter_comm] at hx ⊢; exact hcb hx
    · rw [Set.inter_self]; exact closedInterior_subset_convexHull_range_tri _ hx.1
    · exact hbl hx
    · exact hbr hx
    · rw [Set.inter_comm] at hx ⊢; exact hcl hx
    · rw [Set.inter_comm] at hx ⊢; exact hbl hx
    · rw [Set.inter_self]; exact closedInterior_subset_convexHull_range_tri _ hx.1
    · exact hlr hx
    · rw [Set.inter_comm] at hx ⊢; exact hcr hx
    · rw [Set.inter_comm] at hx ⊢; exact hbr hx
    · rw [Set.inter_comm] at hx ⊢; exact hlr hx
    · rw [Set.inter_self]; exact closedInterior_subset_convexHull_range_tri _ hx.1
  classical
  exact IsConformingSimplicialMesh.of_partition isOpen_diamondOpen
    (Finset.insert_nonempty _ _) hiUnion hint_sub
    (by rw [closure_diamondOpen, interior_diamondClosed]) hdisj hfront hdich hinter

private lemma dist_p2_le_two {a b c d : ℝ} (h : (a - c) ^ 2 + (b - d) ^ 2 ≤ 4) :
    dist (p2 a b) (p2 c d) ≤ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, h.trans_eq (by norm_num)⟩

private lemma diam_tri_le_two_of_edges (T : Affine.Triangle ℝ Euc[2])
    (h01 : dist (T.points 0) (T.points 1) ≤ 2) (h02 : dist (T.points 0) (T.points 2) ≤ 2)
    (h12 : dist (T.points 1) (T.points 2) ≤ 2) :
    Metric.diam T.closedInterior ≤ 2 := by
  rw [FiniteElement.diam_closedInterior_eq_sup_dist]
  refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dist_self]
  · norm_num
  · exact h01
  · exact h02
  · rw [dist_comm]; exact h01
  · norm_num
  · exact h12
  · rw [dist_comm]; exact h02
  · rw [dist_comm]; exact h12
  · norm_num

theorem diam_diamondCapTri_eq {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Metric.diam (diamondCapTri hε).closedInterior = 2 := by
  have hd01 : dist ((diamondCapTri hε).points 0) ((diamondCapTri hε).points 1) = 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [diamondCapTri_p0, diamondCapTri_p1, WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1,
      Real.norm_eq_abs, sq_abs]
    rw [show (0 - 2 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine le_antisymm (diam_tri_le_two_of_edges _ hd01.le
    (dist_p2_le_two (by nlinarith)) (dist_p2_le_two (by nlinarith))) ?_
  rw [FiniteElement.diam_closedInterior_eq_sup_dist, ← hd01]
  exact Finset.le_sup' (f := fun q : Fin 3 × Fin 3 ↦
    dist ((diamondCapTri hε).points q.1) ((diamondCapTri hε).points q.2))
    (Finset.mem_univ ((0 : Fin 3), (1 : Fin 3)))

theorem diam_diamondBulk_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Metric.diam diamondBotTri.closedInterior ≤ 2 ∧
    Metric.diam (diamondLeftTri (by linarith : ε < 1)).closedInterior ≤ 2 ∧
    Metric.diam (diamondRightTri (by linarith : ε < 1)).closedInterior ≤ 2 :=
  ⟨diam_tri_le_two_of_edges _ (dist_p2_le_two (by norm_num))
      (dist_p2_le_two (by norm_num)) (dist_p2_le_two (by norm_num)),
    diam_tri_le_two_of_edges _ (dist_p2_le_two (by nlinarith))
      (dist_p2_le_two (by norm_num)) (dist_p2_le_two (by nlinarith)),
    diam_tri_le_two_of_edges _ (dist_p2_le_two (by nlinarith))
      (dist_p2_le_two (by norm_num)) (dist_p2_le_two (by nlinarith))⟩

private lemma angle_le_three_quarter_pi_of_inner_nonneg_or_cos {u v : Euc[2]}
    (hu : u ≠ 0) (hv : v ≠ 0) (hcos : -(1 / Real.sqrt 2) * (‖u‖ * ‖v‖) ≤ ⟪u, v⟫) :
    InnerProductGeometry.angle u v ≤ 3 * Real.pi / 4 := by
  have hcos_eq : Real.cos (InnerProductGeometry.angle u v) = ⟪u, v⟫ / (‖u‖ * ‖v‖) := by
    rw [InnerProductGeometry.cos_angle]
  have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hcos_ge : Real.cos (3 * Real.pi / 4) ≤ Real.cos (InnerProductGeometry.angle u v) := by
    have hcos_34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    have hsqrt2 : -(Real.sqrt 2 / 2) = -(1 / Real.sqrt 2) := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; linarith
    rw [hcos_34, hsqrt2, hcos_eq, le_div_iff₀ hden]; exact hcos
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨InnerProductGeometry.angle_nonneg u v, InnerProductGeometry.angle_le_pi u v⟩).mp hcos_ge

theorem maxTriangleAngle_diamondBulk_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    FiniteElement.maxTriangleAngle diamondBotTri ≤ 3 * Real.pi / 4 ∧
    FiniteElement.maxTriangleAngle (diamondLeftTri (by linarith : ε < 1)) ≤ 3 * Real.pi / 4 ∧
    FiniteElement.maxTriangleAngle (diamondRightTri (by linarith : ε < 1)) ≤ 3 * Real.pi / 4 := by
  have hsq_le : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → (0 ≤ c ∨ 2 * c ^ 2 ≤ a * b) →
      -(1 / Real.sqrt 2) * (Real.sqrt a * Real.sqrt b) ≤ c := fun {a b c} ha hb hc ↦ by
    rcases hc with hpos | hsq
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (by positivity)) hpos
    · rw [← Real.sqrt_mul ha, neg_mul, neg_le, one_div,
        le_inv_mul_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two, neg_sq]; exact hsq
  have hang : ∀ T : Affine.Triangle ℝ Euc[2],
      (∀ i : Fin 3, -(1 / Real.sqrt 2) *
          (‖T.points (i + 1) - T.points i‖ * ‖T.points (i + 2) - T.points i‖) ≤
        ⟪T.points (i + 1) - T.points i, T.points (i + 2) - T.points i⟫) →
      FiniteElement.maxTriangleAngle T ≤ 3 * Real.pi / 4 := fun T hT ↦ by
    rw [FiniteElement.maxTriangleAngle_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [FiniteElement.triangleInteriorAngle_def, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    refine angle_le_three_quarter_pi_of_inner_nonneg_or_cos
      (sub_ne_zero.mpr (T.independent.injective.ne (by fin_cases i <;> decide)))
      (sub_ne_zero.mpr (T.independent.injective.ne (by fin_cases i <;> decide))) (hT i)
  refine ⟨hang diamondBotTri fun i ↦ ?_, hang (diamondLeftTri _) fun i ↦ ?_,
      hang (diamondRightTri _) fun i ↦ ?_⟩ <;>
    fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
      diamondBotTri_p0, diamondBotTri_p1, diamondBotTri_p2,
      diamondLeftTri_p0, diamondLeftTri_p1, diamondLeftTri_p2,
      diamondRightTri_p0, diamondRightTri_p1, diamondRightTri_p2,
      PiLp.inner_apply, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1,
      EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] <;>
    refine hsq_le (by positivity) (by positivity) ?_ <;>
    first
    | exact Or.inl (by linarith)
    | exact Or.inr (by nlinarith [mul_nonneg (sq_nonneg (1 - ε)) (show 0 ≤ 1 - ε ^ 2 by nlinarith)])

theorem simplexMinAltitude_diamondCapTri_ge {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ε / 2 ≤ FiniteElement.simplexMinAltitude (diamondCapTri hε) := by
  let Tc := diamondCapTri hε
  rw [FiniteElement.le_simplexMinAltitude_iff]
  have h00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by
    simp [EuclideanSpace.single]
  have h01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by
    simp [EuclideanSpace.single]
  have h10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by
    simp [EuclideanSpace.single]
  have h11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by
    simp [EuclideanSpace.single]
  have halt : ∀ i : Fin 3, ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord Tc i)‖ ≤
      2 / ε := fun i ↦ by
    have hinv (j : Fin 2) :
        (FiniteElement.affineGrad (FiniteElement.barycentricCoord Tc i)).ofLp j =
          FiniteElement.barycentricCoord Tc i (EuclideanSpace.single j 1) -
            FiniteElement.barycentricCoord Tc i 0 := by
      have hi := FiniteElement.inner_affineGrad_sub (FiniteElement.barycentricCoord Tc i) 0
        (EuclideanSpace.single j (1 : ℝ))
      rw [sub_zero, EuclideanSpace.inner_single_right] at hi
      simpa only [one_mul, RCLike.conj_to_real] using hi
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hinv 0, hinv 1]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [(barycentricCoord_diamondCapTri hε (EuclideanSpace.single 0 1)).1,
        (barycentricCoord_diamondCapTri hε (EuclideanSpace.single 1 1)).1,
        (barycentricCoord_diamondCapTri hε 0).1]
      simp only [WithLp.ofLp_zero, Pi.zero_apply]
      rw [h00, h01, h10, h11]; field_simp [hε.ne']; nlinarith
    · rw [(barycentricCoord_diamondCapTri hε (EuclideanSpace.single 0 1)).2.1,
        (barycentricCoord_diamondCapTri hε (EuclideanSpace.single 1 1)).2.1,
        (barycentricCoord_diamondCapTri hε 0).2.1]
      simp only [WithLp.ofLp_zero, Pi.zero_apply]
      rw [h00, h01, h10, h11]; field_simp [hε.ne']; nlinarith
    · rw [(barycentricCoord_diamondCapTri hε (EuclideanSpace.single 0 1)).2.2,
        (barycentricCoord_diamondCapTri hε (EuclideanSpace.single 1 1)).2.2,
        (barycentricCoord_diamondCapTri hε 0).2.2]
      simp only [WithLp.ofLp_zero, Pi.zero_apply]
      rw [h01, h11]; field_simp [hε.ne']; nlinarith
  intro i
  rw [FiniteElement.simplexAltitude_def]
  exact (le_inv_comm₀ (by positivity)
    (norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero Tc i))).mpr
    ((halt i).trans_eq (inv_div ε (2 : ℝ)).symm)

theorem volume_real_diamondCapTri {ε : ℝ} (hε : 0 < ε) :
    volume.real (diamondCapTri hε).closedInterior = ε := by
  have hj : |jacDet (diamondCapTri hε)| = 2 * ε := by
    rw [jacDet_def, jacMatrix_def, vertexJacMatrix_def, Matrix.det_fin_two]
    simp only [diamondCapTri, mkTri2D, Matrix.of_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1]
    rw [show (2 - 0) * (ε - 0) - (1 - 0) * (0 - 0) = 2 * ε by ring, abs_of_pos (by positivity)]
  linarith [abs_jacDet_eq_two_mul_area (diamondCapTri hε)]

end DiamondTriangulation

end Papers.arxiv_2411_17564

end

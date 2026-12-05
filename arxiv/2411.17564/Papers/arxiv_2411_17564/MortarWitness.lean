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

public import Papers.arxiv_2411_17564.BandWitness
public import Papers.arxiv_2411_17564.ZeroMeasureConvergence

/-!
# Concrete 3-Triangle Staggered Mortar Interface Witness (Theorems 12–14)

This module constructs a concrete 3-triangle staggered non-conforming `MortarInterfaceMesh` on the
planar unit diamond `diamondOpen` (`Ω⁻` split into two bottom triangles meeting at the staggered
interior node `(1, 0)` and `Ω⁺` consisting of the single top triangle across `[(0, 0), (2, 0)]`),
paired with the quartic Dirichlet solution `diamondQuarticFun`, verifying joint non-vacuity of
`existsUnique_mortarTFEMSolution`, `thm_FEM_zero`, `thm_FEM_zero_quadrature_sharp`,
`thm_FEM_zero_quadrature`, `thm_FEM_zero_opt`, and `thm_FEM_zero_opt2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.17564».mortarDiamondMesh`: concrete 3-triangle staggered
  `MortarInterfaceMesh` with `N = 1`, `h = 2`, `L = 2`.
* `Papers.«arxiv-2411.17564».mortarDiamond_joint_witness_thm11_thm13`: joint witness inhabiting
  every hypothesis and conclusion of Theorems 12–14 on `mortarDiamondMesh` and
  `diamondQuarticFun`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v2`): Section 3.2 and Appendix B
  (Theorems 12–14).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section StaggeredMortarDiamondWitness

private lemma p2_0 (a b : ℝ) : (diamondPt a b).ofLp 0 = a := rfl
private lemma p2_1 (a b : ℝ) : (diamondPt a b).ofLp 1 = b := rfl

private abbrev mortarDomMinus : Set Euc[2] := {x ∈ diamondOpen | x.ofLp 1 < 0}
private abbrev mortarDomPlus : Set Euc[2] := {x ∈ diamondOpen | 0 < x.ofLp 1}

private def mortarTriMinusLeft : Affine.Triangle ℝ Euc[2] :=
  mkTri2D (diamondPt 0 0) (diamondPt 1 0) (diamondPt 1 (-1)) (by simp [diamondPt_def])

private def mortarTriMinusRight : Affine.Triangle ℝ Euc[2] :=
  mkTri2D (diamondPt 1 0) (diamondPt 2 0) (diamondPt 1 (-1)) (by simp [diamondPt_def]; norm_num)

private def mortarTriPlusTop : Affine.Triangle ℝ Euc[2] :=
  mkTri2D (diamondPt 0 0) (diamondPt 2 0) (diamondPt 1 1) (by simp [diamondPt_def])

@[simp] private lemma mortarTriMinusLeft_p0 :
    mortarTriMinusLeft.points 0 = diamondPt 0 0 := rfl
@[simp] private lemma mortarTriMinusLeft_p1 :
    mortarTriMinusLeft.points 1 = diamondPt 1 0 := rfl
@[simp] private lemma mortarTriMinusLeft_p2 :
    mortarTriMinusLeft.points 2 = diamondPt 1 (-1) := rfl
@[simp] private lemma mortarTriMinusRight_p0 :
    mortarTriMinusRight.points 0 = diamondPt 1 0 := rfl
@[simp] private lemma mortarTriMinusRight_p1 :
    mortarTriMinusRight.points 1 = diamondPt 2 0 := rfl
@[simp] private lemma mortarTriMinusRight_p2 :
    mortarTriMinusRight.points 2 = diamondPt 1 (-1) := rfl
@[simp] private lemma mortarTriPlusTop_p0 :
    mortarTriPlusTop.points 0 = diamondPt 0 0 := rfl
@[simp] private lemma mortarTriPlusTop_p1 :
    mortarTriPlusTop.points 1 = diamondPt 2 0 := rfl
@[simp] private lemma mortarTriPlusTop_p2 :
    mortarTriPlusTop.points 2 = diamondPt 1 1 := rfl

private def mortarMeshMinus : Finset MeshSimplex[2] :=
  let _ : DecidableEq MeshSimplex[2] := Classical.decEq _
  {mortarTriMinusLeft, mortarTriMinusRight}

private def mortarMeshPlus : Finset MeshSimplex[2] := {mortarTriPlusTop}

private lemma mem_mortarMeshMinus_iff (T : MeshSimplex[2]) :
    T ∈ mortarMeshMinus ↔ T = mortarTriMinusLeft ∨ T = mortarTriMinusRight := by
  simp [mortarMeshMinus]

private lemma mem_mortarMeshPlus_iff (T : MeshSimplex[2]) :
    T ∈ mortarMeshPlus ↔ T = mortarTriPlusTop := by
  simp [mortarMeshPlus]

private lemma tri_barycentric_sum_eq_self (T : MeshSimplex[2]) (x : Euc[2]) :
    ∑ i : Fin 3, FiniteElement.barycentricCoord T i x • T.points i = x := by
  have hx : Finset.univ.affineCombination ℝ T.points
      (fun i ↦ FiniteElement.barycentricCoord T i x) = x := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  rwa [Finset.affineCombination_eq_linear_combination _ _ _
    (FiniteElement.sum_barycentricCoord T x)] at hx

private lemma barycentricCoord_mortarTriMinusLeft (x : Euc[2]) :
    FiniteElement.barycentricCoord mortarTriMinusLeft 0 x = 1 - x.ofLp 0 ∧
    FiniteElement.barycentricCoord mortarTriMinusLeft 1 x = x.ofLp 0 + x.ofLp 1 ∧
    FiniteElement.barycentricCoord mortarTriMinusLeft 2 x = -x.ofLp 1 := by
  have hb := tri_barycentric_sum_eq_self mortarTriMinusLeft x
  have hbx := congrArg (fun v : Euc[2] ↦ v.ofLp 0) hb
  have hby := congrArg (fun v : Euc[2] ↦ v.ofLp 1) hb
  have hs := FiniteElement.sum_barycentricCoord mortarTriMinusLeft x
  rw [Fin.sum_univ_three] at hbx hby hs
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mortarTriMinusLeft_p0,
    mortarTriMinusLeft_p1, mortarTriMinusLeft_p2, p2_0, p2_1, mul_zero, zero_add] at hbx hby
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma barycentricCoord_mortarTriMinusRight (x : Euc[2]) :
    FiniteElement.barycentricCoord mortarTriMinusRight 0 x = 2 - x.ofLp 0 + x.ofLp 1 ∧
    FiniteElement.barycentricCoord mortarTriMinusRight 1 x = x.ofLp 0 - 1 ∧
    FiniteElement.barycentricCoord mortarTriMinusRight 2 x = -x.ofLp 1 := by
  have hb := tri_barycentric_sum_eq_self mortarTriMinusRight x
  have hbx := congrArg (fun v : Euc[2] ↦ v.ofLp 0) hb
  have hby := congrArg (fun v : Euc[2] ↦ v.ofLp 1) hb
  have hs := FiniteElement.sum_barycentricCoord mortarTriMinusRight x
  rw [Fin.sum_univ_three] at hbx hby hs
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mortarTriMinusRight_p0,
    mortarTriMinusRight_p1, mortarTriMinusRight_p2, p2_0, p2_1, mul_zero, zero_add] at hbx hby
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma barycentricCoord_mortarTriPlusTop (x : Euc[2]) :
    FiniteElement.barycentricCoord mortarTriPlusTop 0 x = (2 - x.ofLp 0 - x.ofLp 1) / 2 ∧
    FiniteElement.barycentricCoord mortarTriPlusTop 1 x = (x.ofLp 0 - x.ofLp 1) / 2 ∧
    FiniteElement.barycentricCoord mortarTriPlusTop 2 x = x.ofLp 1 := by
  have hb := tri_barycentric_sum_eq_self mortarTriPlusTop x
  have hbx := congrArg (fun v : Euc[2] ↦ v.ofLp 0) hb
  have hby := congrArg (fun v : Euc[2] ↦ v.ofLp 1) hb
  have hs := FiniteElement.sum_barycentricCoord mortarTriPlusTop x
  rw [Fin.sum_univ_three] at hbx hby hs
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mortarTriPlusTop_p0,
    mortarTriPlusTop_p1, mortarTriPlusTop_p2, p2_0, p2_1, mul_zero, zero_add] at hbx hby
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma mem_interior_iff_barycentricCoord_pos (T : MeshSimplex[2]) (x : Euc[2]) :
    x ∈ interior T.closedInterior ↔
      ∀ i : Fin 3, 0 < FiniteElement.barycentricCoord T i x := by
  rw [FiniteElement.interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero T i)
  rw [FiniteElement.barycentricCoord_apply_eq_norm_mul_sub, mul_pos_iff_of_pos_left hpos, sub_pos]

private lemma mem_mortarTriMinusLeft_closed (x : Euc[2]) :
    x ∈ mortarTriMinusLeft.closedInterior ↔
      x.ofLp 0 ≤ 1 ∧ -x.ofLp 1 ≤ x.ofLp 0 ∧ x.ofLp 1 ≤ 0 := by
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_mortarTriMinusLeft x
  rw [h0, h1, h2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma mem_mortarTriMinusRight_closed (x : Euc[2]) :
    x ∈ mortarTriMinusRight.closedInterior ↔
      1 ≤ x.ofLp 0 ∧ -x.ofLp 1 ≤ 2 - x.ofLp 0 ∧ x.ofLp 1 ≤ 0 := by
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_mortarTriMinusRight x
  rw [h0, h1, h2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma mem_mortarTriPlusTop_closed (x : Euc[2]) :
    x ∈ mortarTriPlusTop.closedInterior ↔
      0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ x.ofLp 0 ∧ x.ofLp 1 ≤ 2 - x.ofLp 0 := by
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_mortarTriPlusTop x
  rw [h0, h1, h2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma mem_mortarTriMinusLeft_int (x : Euc[2]) :
    x ∈ interior mortarTriMinusLeft.closedInterior ↔
      x.ofLp 0 < 1 ∧ -x.ofLp 1 < x.ofLp 0 ∧ x.ofLp 1 < 0 := by
  rw [mem_interior_iff_barycentricCoord_pos, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_mortarTriMinusLeft x
  rw [h0, h1, h2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma mem_mortarTriMinusRight_int (x : Euc[2]) :
    x ∈ interior mortarTriMinusRight.closedInterior ↔
      1 < x.ofLp 0 ∧ -x.ofLp 1 < 2 - x.ofLp 0 ∧ x.ofLp 1 < 0 := by
  rw [mem_interior_iff_barycentricCoord_pos, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_mortarTriMinusRight x
  rw [h0, h1, h2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma mem_mortarTriPlusTop_int (x : Euc[2]) :
    x ∈ interior mortarTriPlusTop.closedInterior ↔
      0 < x.ofLp 1 ∧ x.ofLp 1 < x.ofLp 0 ∧ x.ofLp 1 < 2 - x.ofLp 0 := by
  rw [mem_interior_iff_barycentricCoord_pos, forall_fin_three]
  obtain ⟨h0, h1, h2⟩ := barycentricCoord_mortarTriPlusTop x
  rw [h0, h1, h2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma isOpen_mortarDomMinus : IsOpen mortarDomMinus :=
  isOpen_diamondOpen.inter (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)

private lemma isOpen_mortarDomPlus : IsOpen mortarDomPlus :=
  isOpen_diamondOpen.inter (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)

private lemma closure_mortarDomMinus :
    closure mortarDomMinus = {x : Euc[2] | |x.ofLp 0 - 1| + |x.ofLp 1| ≤ 1 ∧ x.ofLp 1 ≤ 0} := by
  refine Subset.antisymm (closure_minimal (fun x hx ↦ ?_) ?_) fun x ⟨hxd, hy0⟩ ↦ ?_
  · exact ⟨((mem_diamondOpen_iff x).mp hx.1).le, hx.2.le⟩
  · exact isClosed_diamondClosed.inter
      (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2 * δ < ε := by
      refine ⟨min (1 / 4) (ε / 4), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
      linarith [min_le_right (1 / 4 : ℝ) (ε / 4)]
    let y := diamondPt (1 + (1 - δ) * (x.ofLp 0 - 1)) ((1 - δ) * x.ofLp 1 - δ / 2)
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_diamondOpen_iff]
      simp only [y, diamondPt_0, diamondPt_1, add_sub_cancel_left]
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - δ),
        abs_of_nonpos (by nlinarith : (1 - δ) * x.ofLp 1 - δ / 2 ≤ 0),
        abs_of_nonpos hy0] at *
      nlinarith
    · simp only [y, diamondPt_1]; nlinarith
    · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (x - y).ofLp 0 = δ * (x.ofLp 0 - 1) := by simp [y, diamondPt_def]; ring
      have h1 : (x - y).ofLp 1 = δ * x.ofLp 1 + δ / 2 := by simp [y, diamondPt_def]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h0, h1]
      refine (Real.sqrt_lt' hε).mpr ?_
      have hx_le : |x.ofLp 0 - 1| ≤ 1 := by linarith [abs_nonneg (x.ofLp 1)]
      have hy_le : |x.ofLp 1| ≤ 1 := by linarith [abs_nonneg (x.ofLp 0 - 1)]
      have hx2 : (x.ofLp 0 - 1) ^ 2 ≤ 1 := by
        rw [← sq_abs (x.ofLp 0 - 1)]; nlinarith [abs_nonneg (x.ofLp 0 - 1)]
      have hy2 : x.ofLp 1 ^ 2 ≤ 1 := by
        rw [← sq_abs (x.ofLp 1)]; nlinarith [abs_nonneg (x.ofLp 1)]
      have hy_b : -1 ≤ x.ofLp 1 := by linarith [neg_abs_le (x.ofLp 1)]
      nlinarith [sq_nonneg δ, mul_nonneg hδ0.le hε.le]

private lemma closure_mortarDomPlus :
    closure mortarDomPlus = {x : Euc[2] | |x.ofLp 0 - 1| + |x.ofLp 1| ≤ 1 ∧ 0 ≤ x.ofLp 1} := by
  refine Subset.antisymm (closure_minimal (fun x hx ↦ ?_) ?_) fun x ⟨hxd, hy0⟩ ↦ ?_
  · exact ⟨((mem_diamondOpen_iff x).mp hx.1).le, hx.2.le⟩
  · exact isClosed_diamondClosed.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2 * δ < ε := by
      refine ⟨min (1 / 4) (ε / 4), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
      linarith [min_le_right (1 / 4 : ℝ) (ε / 4)]
    let y := diamondPt (1 + (1 - δ) * (x.ofLp 0 - 1)) ((1 - δ) * x.ofLp 1 + δ / 2)
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_diamondOpen_iff]
      simp only [y, diamondPt_0, diamondPt_1, add_sub_cancel_left]
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - δ),
        abs_of_nonneg (by nlinarith : 0 ≤ (1 - δ) * x.ofLp 1 + δ / 2),
        abs_of_nonneg hy0] at *
      nlinarith
    · simp only [y, diamondPt_1]; nlinarith
    · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (x - y).ofLp 0 = δ * (x.ofLp 0 - 1) := by simp [y, diamondPt_def]; ring
      have h1 : (x - y).ofLp 1 = δ * x.ofLp 1 - δ / 2 := by simp [y, diamondPt_def]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h0, h1]
      refine (Real.sqrt_lt' hε).mpr ?_
      have hx_le : |x.ofLp 0 - 1| ≤ 1 := by linarith [abs_nonneg (x.ofLp 1)]
      have hy_le : |x.ofLp 1| ≤ 1 := by linarith [abs_nonneg (x.ofLp 0 - 1)]
      have hx2 : (x.ofLp 0 - 1) ^ 2 ≤ 1 := by
        rw [← sq_abs (x.ofLp 0 - 1)]; nlinarith [abs_nonneg (x.ofLp 0 - 1)]
      have hy2 : x.ofLp 1 ^ 2 ≤ 1 := by
        rw [← sq_abs (x.ofLp 1)]; nlinarith [abs_nonneg (x.ofLp 1)]
      nlinarith [sq_nonneg δ, mul_nonneg hδ0.le hε.le]

private lemma interior_closure_mortarDomMinus :
    interior (closure mortarDomMinus) = mortarDomMinus := by
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure isOpen_mortarDomMinus)
  rw [closure_mortarDomMinus] at hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hcl := interior_subset hx
  have hx_le : |x.ofLp 0 - 1| + |x.ofLp 1| < 1 := by
    by_contra hnot
    have heq : |x.ofLp 0 - 1| + |x.ofLp 1| = 1 := le_antisymm hcl.1 (not_lt.mp hnot)
    let sx : ℝ := if x.ofLp 0 < 1 then -1 else 1
    let y := diamondPt (x.ofLp 0 + (r / 2) * sx) (x.ofLp 1)
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hdx : (y - x).ofLp 0 = (r / 2) * sx := by simp [y, diamondPt_def]
      have hdy : (y - x).ofLp 1 = 0 := by simp [y, diamondPt_def]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hdx, hdy, zero_pow two_ne_zero,
        add_zero]
      have hsx2 : sx ^ 2 = 1 := by dsimp only [sx]; split_ifs <;> norm_num
      rw [mul_pow, hsx2, mul_one, Real.sqrt_sq (by positivity)]
      linarith
    have hy_cl := (interior_subset (hball hy_ball)).1
    have hx_abs : |y.ofLp 0 - 1| = |x.ofLp 0 - 1| + r / 2 := by
      simp only [y, diamondPt_0]; dsimp only [sx]
      split_ifs <;> [rw [abs_of_neg (by linarith), abs_of_neg (by linarith)];
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]] <;> ring
    simp only [y, diamondPt_1] at hy_cl
    linarith
  have hy_lt : x.ofLp 1 < 0 := by
    by_contra hnot
    have heq : x.ofLp 1 = 0 := le_antisymm hcl.2 (not_lt.mp hnot)
    let y := diamondPt (x.ofLp 0) (r / 2)
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hdx : (y - x).ofLp 0 = 0 := by simp [y, diamondPt_def]
      have hdy : (y - x).ofLp 1 = r / 2 := by simp [y, diamondPt_def, heq]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hdx, hdy, zero_pow two_ne_zero,
        zero_add, Real.sqrt_sq (by positivity)]
      linarith
    have hy_cl := (interior_subset (hball hy_ball)).2
    simp only [y, diamondPt_1] at hy_cl
    linarith
  exact ⟨hx_le, hy_lt⟩

private lemma interior_closure_mortarDomPlus :
    interior (closure mortarDomPlus) = mortarDomPlus := by
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure isOpen_mortarDomPlus)
  rw [closure_mortarDomPlus] at hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hcl := interior_subset hx
  have hx_le : |x.ofLp 0 - 1| + |x.ofLp 1| < 1 := by
    by_contra hnot
    have heq : |x.ofLp 0 - 1| + |x.ofLp 1| = 1 := le_antisymm hcl.1 (not_lt.mp hnot)
    let sx : ℝ := if x.ofLp 0 < 1 then -1 else 1
    let y := diamondPt (x.ofLp 0 + (r / 2) * sx) (x.ofLp 1)
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hdx : (y - x).ofLp 0 = (r / 2) * sx := by simp [y, diamondPt_def]
      have hdy : (y - x).ofLp 1 = 0 := by simp [y, diamondPt_def]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hdx, hdy, zero_pow two_ne_zero,
        add_zero]
      have hsx2 : sx ^ 2 = 1 := by dsimp only [sx]; split_ifs <;> norm_num
      rw [mul_pow, hsx2, mul_one, Real.sqrt_sq (by positivity)]
      linarith
    have hy_cl := (interior_subset (hball hy_ball)).1
    have hx_abs : |y.ofLp 0 - 1| = |x.ofLp 0 - 1| + r / 2 := by
      simp only [y, diamondPt_0]; dsimp only [sx]
      split_ifs <;> [rw [abs_of_neg (by linarith), abs_of_neg (by linarith)];
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]] <;> ring
    simp only [y, diamondPt_1] at hy_cl
    linarith
  have hy_pos : 0 < x.ofLp 1 := by
    by_contra hnot
    have heq : x.ofLp 1 = 0 := le_antisymm (not_lt.mp hnot) hcl.2
    let y := diamondPt (x.ofLp 0) (-r / 2)
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hdx : (y - x).ofLp 0 = 0 := by simp [y, diamondPt_def]
      have hdy : (y - x).ofLp 1 = -r / 2 := by simp [y, diamondPt_def, heq]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hdx, hdy, zero_pow two_ne_zero,
        zero_add, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hy_cl := (interior_subset (hball hy_ball)).2
    simp only [y, diamondPt_1] at hy_cl
    linarith
  exact ⟨hx_le, hy_pos⟩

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

private lemma closedInterior_subset_convexHull_range_tri (T : MeshSimplex[2])
    {x : Euc[2]} (hx : x ∈ T.closedInterior) : x ∈ convexHull ℝ (Set.range T.points) := by
  have hx' : Finset.univ.affineCombination ℝ T.points
      (fun i ↦ FiniteElement.barycentricCoord T i x) = x := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  rw [← hx']
  exact affineCombination_mem_convexHull
    (fun i _ ↦ (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx i)
    (FiniteElement.sum_barycentricCoord T x)

private lemma isConformingSimplicialMesh_mortarMeshMinus :
    IsConformingSimplicialMesh mortarDomMinus mortarMeshMinus := by
  let Tl := mortarTriMinusLeft
  let Tr := mortarTriMinusRight
  have hTl_m : Tl ∈ mortarMeshMinus := (mem_mortarMeshMinus_iff Tl).mpr (Or.inl rfl)
  have hTr_m : Tr ∈ mortarMeshMinus := (mem_mortarMeshMinus_iff Tr).mpr (Or.inr rfl)
  have hcl_sub : ∀ T ∈ mortarMeshMinus, T.closedInterior ⊆ closure mortarDomMinus := by
    intro T hT x hx
    rw [closure_mortarDomMinus]; rw [mem_mortarMeshMinus_iff] at hT
    rcases hT with rfl | rfl
    · obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusLeft_closed x).mp hx
      refine ⟨?_, hy0⟩
      rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0]; linarith
    · obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusRight_closed x).mp hx
      refine ⟨?_, hy0⟩
      rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0]; linarith
  have hiUnion : (⋃ T ∈ mortarMeshMinus, T.closedInterior) = closure mortarDomMinus := by
    rw [closure_mortarDomMinus]
    refine Subset.antisymm (iUnion₂_subset fun T hT ↦ ?_) fun x ⟨hxd, hy0⟩ ↦ ?_
    · rw [← closure_mortarDomMinus]; exact hcl_sub T hT
    · simp only [mem_iUnion, exists_prop]
      rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · refine ⟨Tl, hTl_m, (mem_mortarTriMinusLeft_closed x).mpr ⟨hx1, ?_, hy0⟩⟩
        rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0] at hxd; linarith
      · refine ⟨Tr, hTr_m, (mem_mortarTriMinusRight_closed x).mpr ⟨hx1, ?_, hy0⟩⟩
        rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0] at hxd; linarith
  have hint_sub : ∀ {T}, T ∈ mortarMeshMinus → interior T.closedInterior ⊆ mortarDomMinus := by
    intro T hT x hx
    rw [mem_mortarMeshMinus_iff] at hT
    rcases hT with rfl | rfl
    · obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusLeft_int x).mp hx
      refine ⟨?_, hy0⟩
      rw [mem_diamondOpen_iff, abs_of_nonpos (by linarith), abs_of_nonpos hy0.le]; linarith
    · obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusRight_int x).mp hx
      refine ⟨?_, hy0⟩
      rw [mem_diamondOpen_iff, abs_of_nonneg (by linarith), abs_of_nonpos hy0.le]; linarith
  have hneq : Tl ≠ Tr := fun h ↦ by
    have := congrArg (fun T : MeshSimplex[2] ↦ (T.points 0).ofLp 0) h
    simp only [Tl, Tr, mortarTriMinusLeft_p0, mortarTriMinusRight_p0, p2_0] at this
    norm_num at this
  have hdisj_lt : Disjoint (interior Tl.closedInterior) (interior Tr.closedInterior) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      linarith [(mem_mortarTriMinusLeft_int x).mp h1, (mem_mortarTriMinusRight_int x).mp h2]
  have hdisj : ∀ {T₁}, T₁ ∈ mortarMeshMinus → ∀ {T₂}, T₂ ∈ mortarMeshMinus → T₁ ≠ T₂ →
      Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior) := by
    intro T₁ h₁ T₂ h₂ hne
    rw [mem_mortarMeshMinus_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hdisj_lt
    · exact hdisj_lt.symm
    · exact absurd rfl hne
  have hfront_tl_1 : FiniteElement.simplexFace Tl 1 ⊆ frontier mortarDomMinus := fun x hx ↦ by
    rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus]
    obtain ⟨hcx, hb1⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusLeft_closed x).mp hcx
    rw [(barycentricCoord_mortarTriMinusLeft x).2.1] at hb1
    refine ⟨⟨?_, hy0⟩, fun hmem ↦ ?_⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0]; linarith
    · have hxd := (mem_diamondOpen_iff x).mp hmem.1
      rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0] at hxd; linarith
  have hfront_tl_2 : FiniteElement.simplexFace Tl 2 ⊆ frontier mortarDomMinus := fun x hx ↦ by
    rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus]
    obtain ⟨hcx, hb2⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusLeft_closed x).mp hcx
    rw [(barycentricCoord_mortarTriMinusLeft x).2.2] at hb2
    have hy_eq : x.ofLp 1 = 0 := by linarith
    refine ⟨⟨?_, hy0⟩, fun hmem ↦ by linarith [hmem.2]⟩
    rw [abs_of_nonpos (by linarith), hy_eq, abs_zero]; linarith
  have hfront_tr_0 : FiniteElement.simplexFace Tr 0 ⊆ frontier mortarDomMinus := fun x hx ↦ by
    rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus]
    obtain ⟨hcx, hb0⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusRight_closed x).mp hcx
    rw [(barycentricCoord_mortarTriMinusRight x).1] at hb0
    refine ⟨⟨?_, hy0⟩, fun hmem ↦ ?_⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0]; linarith
    · have hxd := (mem_diamondOpen_iff x).mp hmem.1
      rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0] at hxd; linarith
  have hfront_tr_2 : FiniteElement.simplexFace Tr 2 ⊆ frontier mortarDomMinus := fun x hx ↦ by
    rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus]
    obtain ⟨hcx, hb2⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusRight_closed x).mp hcx
    rw [(barycentricCoord_mortarTriMinusRight x).2.2] at hb2
    have hy_eq : x.ofLp 1 = 0 := by linarith
    refine ⟨⟨?_, hy0⟩, fun hmem ↦ by linarith [hmem.2]⟩
    rw [abs_of_nonneg (by linarith), hy_eq, abs_zero]; linarith
  have hfront : frontier mortarDomMinus = ⋃ T ∈ mortarMeshMinus,
      ⋃ (i : Fin 3) (_ : FiniteElement.simplexFace T i ⊆ frontier mortarDomMinus),
        FiniteElement.simplexFace T i := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (iUnion₂_subset fun _ _ ↦ iUnion₂_subset fun _ hsub ↦ hsub)
    rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus] at hx
    obtain ⟨⟨hxd, hy0⟩, hnot⟩ := hx
    simp only [mem_iUnion, exists_prop]
    rcases eq_or_lt_of_le hy0 with hy_eq | hy_lt
    · rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · have h0_ge : 0 ≤ x.ofLp 0 := by
          rw [abs_of_nonpos (by linarith), hy_eq, abs_zero] at hxd; linarith
        refine ⟨Tl, hTl_m, 2, hfront_tl_2, FiniteElement.mem_simplexFace_iff.mpr
          ⟨(mem_mortarTriMinusLeft_closed x).mpr ⟨hx1, by linarith, hy0⟩,
            by rw [(barycentricCoord_mortarTriMinusLeft x).2.2, hy_eq, neg_zero]⟩⟩
      · have h0_le : x.ofLp 0 ≤ 2 := by
          rw [abs_of_nonneg (by linarith), hy_eq, abs_zero] at hxd; linarith
        refine ⟨Tr, hTr_m, 2, hfront_tr_2, FiniteElement.mem_simplexFace_iff.mpr
          ⟨(mem_mortarTriMinusRight_closed x).mpr ⟨hx1, by linarith, hy0⟩,
            by rw [(barycentricCoord_mortarTriMinusRight x).2.2, hy_eq, neg_zero]⟩⟩
    · have heq : |x.ofLp 0 - 1| + |x.ofLp 1| = 1 := by
        by_contra hne
        exact hnot ⟨lt_of_le_of_ne hxd hne, hy_lt⟩
      rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · have hxy : x.ofLp 0 + x.ofLp 1 = 0 := by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0] at heq; linarith
        refine ⟨Tl, hTl_m, 1, hfront_tl_1, FiniteElement.mem_simplexFace_iff.mpr
          ⟨(mem_mortarTriMinusLeft_closed x).mpr ⟨hx1, by linarith, hy0⟩,
            by rw [(barycentricCoord_mortarTriMinusLeft x).2.1, hxy]⟩⟩
      · have hxy : 2 - x.ofLp 0 + x.ofLp 1 = 0 := by
          rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0] at heq; linarith
        refine ⟨Tr, hTr_m, 0, hfront_tr_0, FiniteElement.mem_simplexFace_iff.mpr
          ⟨(mem_mortarTriMinusRight_closed x).mpr ⟨hx1, by linarith, hy0⟩,
            by rw [(barycentricCoord_mortarTriMinusRight x).1, hxy]⟩⟩
  have hopen_tl_tr : FiniteElement.openSimplexFace Tl 0 ⊆ mortarDomMinus := fun x hx ↦ by
    obtain ⟨hb0, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h1 := hbpos 1 (by decide)
    have h2 := hbpos 2 (by decide)
    rw [(barycentricCoord_mortarTriMinusLeft x).1] at hb0
    rw [(barycentricCoord_mortarTriMinusLeft x).2.1] at h1
    rw [(barycentricCoord_mortarTriMinusLeft x).2.2] at h2
    have hx_eq : x.ofLp 0 = 1 := by linarith
    refine ⟨?_, by linarith⟩
    rw [mem_diamondOpen_iff, hx_eq, sub_self, abs_zero, zero_add, abs_of_neg (by linarith)]
    linarith
  have hopen_tr_tl : FiniteElement.openSimplexFace Tr 1 ⊆ mortarDomMinus := fun x hx ↦ by
    obtain ⟨hb1, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx
    have h0 := hbpos 0 (by decide)
    have h2 := hbpos 2 (by decide)
    rw [(barycentricCoord_mortarTriMinusRight x).2.1] at hb1
    rw [(barycentricCoord_mortarTriMinusRight x).1] at h0
    rw [(barycentricCoord_mortarTriMinusRight x).2.2] at h2
    have hx_eq : x.ofLp 0 = 1 := by linarith
    refine ⟨?_, by linarith⟩
    rw [mem_diamondOpen_iff, hx_eq, sub_self, abs_zero, zero_add, abs_of_neg (by linarith)]
    linarith
  have hface_lr : FiniteElement.simplexFace Tl 0 = FiniteElement.simplexFace Tr 1 := by
    ext x
    rw [FiniteElement.mem_simplexFace_iff, FiniteElement.mem_simplexFace_iff,
      mem_mortarTriMinusLeft_closed, mem_mortarTriMinusRight_closed,
      (barycentricCoord_mortarTriMinusLeft x).1, (barycentricCoord_mortarTriMinusRight x).2.1]
    constructor <;> rintro ⟨⟨a, b, c⟩, h0⟩ <;> exact ⟨⟨by linarith, by linarith, c⟩, by linarith⟩
  have hnorm_lr : FiniteElement.simplexOutwardNormal Tr 1 =
      -FiniteElement.simplexOutwardNormal Tl 0 := by
    rw [FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq hdisj_lt hface_lr, neg_neg]
  have hdich : ∀ {T}, T ∈ mortarMeshMinus → ∀ i : Fin 3,
      FiniteElement.simplexFace T i ⊆ frontier mortarDomMinus ∨
        (FiniteElement.openSimplexFace T i ⊆ mortarDomMinus ∧ ∃ T' ∈ mortarMeshMinus,
          ∃ i' : Fin 3, FiniteElement.simplexFace T i = FiniteElement.simplexFace T' i' ∧
            FiniteElement.simplexOutwardNormal T' i' =
              -FiniteElement.simplexOutwardNormal T i) := by
    intro T hT i
    rw [mem_mortarMeshMinus_iff] at hT
    rcases hT with rfl | rfl <;> fin_cases i
    · exact Or.inr ⟨hopen_tl_tr, Tr, hTr_m, 1, hface_lr, hnorm_lr⟩
    · exact Or.inl hfront_tl_1
    · exact Or.inl hfront_tl_2
    · exact Or.inl hfront_tr_0
    · refine Or.inr ⟨hopen_tr_tl, Tl, hTl_m, 0, hface_lr.symm, ?_⟩
      change FiniteElement.simplexOutwardNormal Tl 0 = -FiniteElement.simplexOutwardNormal Tr 1
      rw [hnorm_lr, neg_neg]
    · exact Or.inl hfront_tr_2
  have hinter : ∀ {T₁}, T₁ ∈ mortarMeshMinus → ∀ {T₂}, T₂ ∈ mortarMeshMinus →
      T₁.closedInterior ∩ T₂.closedInterior ⊆
        convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points) := by
    intro T₁ h₁ T₂ h₂ x hx
    rw [mem_mortarMeshMinus_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · rw [Set.inter_self]; exact closedInterior_subset_convexHull_range_tri _ hx.1
    · obtain ⟨hx1, _, hy0⟩ := (mem_mortarTriMinusLeft_closed x).mp hx.1
      obtain ⟨hx2, _, _⟩ := (mem_mortarTriMinusRight_closed x).mp hx.2
      have hxe : x.ofLp 0 = 1 := le_antisymm hx1 hx2
      refine seg_mem_convexHull_pair
        (Set.mem_inter ⟨1, mortarTriMinusLeft_p1⟩ ⟨0, mortarTriMinusRight_p0⟩)
        (Set.mem_inter ⟨2, mortarTriMinusLeft_p2⟩ ⟨2, mortarTriMinusRight_p2⟩)
        (-x.ofLp 1) (by linarith) (by linarith) ?_
      ext i; fin_cases i <;> simp [diamondPt_def, hxe]
    · rw [Set.inter_comm] at hx ⊢
      obtain ⟨hx1, _, hy0⟩ := (mem_mortarTriMinusLeft_closed x).mp hx.1
      obtain ⟨hx2, _, _⟩ := (mem_mortarTriMinusRight_closed x).mp hx.2
      have hxe : x.ofLp 0 = 1 := le_antisymm hx1 hx2
      refine seg_mem_convexHull_pair
        (Set.mem_inter ⟨1, mortarTriMinusLeft_p1⟩ ⟨0, mortarTriMinusRight_p0⟩)
        (Set.mem_inter ⟨2, mortarTriMinusLeft_p2⟩ ⟨2, mortarTriMinusRight_p2⟩)
        (-x.ofLp 1) (by linarith) (by linarith) ?_
      ext i; fin_cases i <;> simp [diamondPt_def, hxe]
    · rw [Set.inter_self]; exact closedInterior_subset_convexHull_range_tri _ hx.1
  let _ : DecidableEq MeshSimplex[2] := Classical.decEq _
  exact IsConformingSimplicialMesh.of_partition isOpen_mortarDomMinus
    (Finset.insert_nonempty _ _) hiUnion hint_sub interior_closure_mortarDomMinus hdisj hfront
    hdich hinter

private lemma isConformingSimplicialMesh_mortarMeshPlus :
    IsConformingSimplicialMesh mortarDomPlus mortarMeshPlus := by
  let Tp := mortarTriPlusTop
  have hTp_m : Tp ∈ mortarMeshPlus := (mem_mortarMeshPlus_iff Tp).mpr rfl
  have hiUnion : (⋃ T ∈ mortarMeshPlus, T.closedInterior) = closure mortarDomPlus := by
    rw [mortarMeshPlus, Finset.set_biUnion_singleton, closure_mortarDomPlus]
    refine Subset.antisymm (fun x hx ↦ ?_) fun x ⟨hxd, hy0⟩ ↦ ?_
    · obtain ⟨hy0, hyx, hy2⟩ := (mem_mortarTriPlusTop_closed x).mp hx
      refine ⟨?_, hy0⟩
      rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0]; linarith
    · refine (mem_mortarTriPlusTop_closed x).mpr ⟨hy0, ?_, ?_⟩
      · rcases le_total (x.ofLp 0) 1 with hx1 | hx1
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0] at hxd; linarith
        · linarith [abs_nonneg (x.ofLp 0 - 1), abs_of_nonneg hy0]
      · rcases le_total (x.ofLp 0) 1 with hx1 | hx1
        · linarith [abs_nonneg (x.ofLp 0 - 1), abs_of_nonneg hy0]
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0] at hxd; linarith
  have hint_sub : ∀ {T}, T ∈ mortarMeshPlus → interior T.closedInterior ⊆ mortarDomPlus := by
    intro T hT x hx
    rw [(mem_mortarMeshPlus_iff T).mp hT] at hx
    obtain ⟨hy0, hyx, hy2⟩ := (mem_mortarTriPlusTop_int x).mp hx
    refine ⟨?_, hy0⟩
    rw [mem_diamondOpen_iff]
    rcases le_total (x.ofLp 0) 1 with hx1 | hx1
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0.le]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0.le]; linarith
  have hdisj : ∀ {T₁}, T₁ ∈ mortarMeshPlus → ∀ {T₂}, T₂ ∈ mortarMeshPlus → T₁ ≠ T₂ →
      Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior) := by
    intro T₁ h₁ T₂ h₂ hne
    exact (hne (((mem_mortarMeshPlus_iff T₁).mp h₁).trans
      ((mem_mortarMeshPlus_iff T₂).mp h₂).symm)).elim
  have hfront_sub : ∀ i : Fin 3, FiniteElement.simplexFace Tp i ⊆ frontier mortarDomPlus := by
    intro i x hx
    rw [isOpen_mortarDomPlus.frontier_eq, Set.mem_sdiff, closure_mortarDomPlus]
    obtain ⟨hcx, hbi⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hy0, hyx, hy2⟩ := (mem_mortarTriPlusTop_closed x).mp hcx
    refine ⟨?_, fun hmem ↦ ?_⟩
    · have hx_cl : x ∈ closure mortarDomPlus := hiUnion ▸ mem_biUnion hTp_m hcx
      rwa [closure_mortarDomPlus] at hx_cl
    · obtain ⟨hxd, hy_pos⟩ := hmem
      rw [mem_diamondOpen_iff] at hxd
      fin_cases i
      · change FiniteElement.barycentricCoord mortarTriPlusTop 0 x = 0 at hbi
        rw [(barycentricCoord_mortarTriPlusTop x).1] at hbi
        have hsum : x.ofLp 0 + x.ofLp 1 = 2 := by linarith
        have hx1 : 1 ≤ x.ofLp 0 := by linarith
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hy_pos.le] at hxd; linarith
      · change FiniteElement.barycentricCoord mortarTriPlusTop 1 x = 0 at hbi
        rw [(barycentricCoord_mortarTriPlusTop x).2.1] at hbi
        have hdiff : x.ofLp 0 = x.ofLp 1 := by linarith
        have hx1 : x.ofLp 0 ≤ 1 := by linarith
        rw [abs_of_nonpos (by linarith), abs_of_nonneg hy_pos.le] at hxd; linarith
      · change FiniteElement.barycentricCoord mortarTriPlusTop 2 x = 0 at hbi
        rw [(barycentricCoord_mortarTriPlusTop x).2.2] at hbi; linarith
  have hfront : frontier mortarDomPlus = ⋃ T ∈ mortarMeshPlus,
      ⋃ (i : Fin 3) (_ : FiniteElement.simplexFace T i ⊆ frontier mortarDomPlus),
        FiniteElement.simplexFace T i := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (iUnion₂_subset fun _ _ ↦ iUnion₂_subset fun _ hsub ↦ hsub)
    rw [isOpen_mortarDomPlus.frontier_eq, Set.mem_sdiff, closure_mortarDomPlus] at hx
    obtain ⟨⟨hxd, hy0⟩, hnot⟩ := hx
    simp only [mem_iUnion, exists_prop]
    have hcx : x ∈ Tp.closedInterior := by
      have hx_cl : x ∈ closure mortarDomPlus := by rw [closure_mortarDomPlus]; exact ⟨hxd, hy0⟩
      rw [← hiUnion, mortarMeshPlus, Finset.set_biUnion_singleton] at hx_cl; exact hx_cl
    rcases eq_or_lt_of_le hy0 with hy_eq | hy_lt
    · exact ⟨Tp, hTp_m, 2, hfront_sub 2, FiniteElement.mem_simplexFace_iff.mpr
        ⟨hcx, by rw [(barycentricCoord_mortarTriPlusTop x).2.2, hy_eq]⟩⟩
    · have heq : |x.ofLp 0 - 1| + |x.ofLp 1| = 1 := by
        by_contra hne
        exact hnot ⟨lt_of_le_of_ne hxd hne, hy_lt⟩
      rcases le_total (x.ofLp 0) 1 with hx1 | hx1
      · have hdiff : x.ofLp 0 - x.ofLp 1 = 0 := by
          rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0] at heq; linarith
        exact ⟨Tp, hTp_m, 1, hfront_sub 1, FiniteElement.mem_simplexFace_iff.mpr
          ⟨hcx, by rw [(barycentricCoord_mortarTriPlusTop x).2.1, hdiff, zero_div]⟩⟩
      · have hsum : 2 - x.ofLp 0 - x.ofLp 1 = 0 := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0] at heq; linarith
        exact ⟨Tp, hTp_m, 0, hfront_sub 0, FiniteElement.mem_simplexFace_iff.mpr
          ⟨hcx, by rw [(barycentricCoord_mortarTriPlusTop x).1, hsum, zero_div]⟩⟩
  have hdich : ∀ {T}, T ∈ mortarMeshPlus → ∀ i : Fin 3,
      FiniteElement.simplexFace T i ⊆ frontier mortarDomPlus ∨
        (FiniteElement.openSimplexFace T i ⊆ mortarDomPlus ∧ ∃ T' ∈ mortarMeshPlus,
          ∃ i' : Fin 3, FiniteElement.simplexFace T i = FiniteElement.simplexFace T' i' ∧
            FiniteElement.simplexOutwardNormal T' i' =
              -FiniteElement.simplexOutwardNormal T i) := fun {T} hT i ↦ by
    rw [(mem_mortarMeshPlus_iff T).mp hT]; exact Or.inl (hfront_sub i)
  have hinter : ∀ {T₁}, T₁ ∈ mortarMeshPlus → ∀ {T₂}, T₂ ∈ mortarMeshPlus →
      T₁.closedInterior ∩ T₂.closedInterior ⊆
        convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points) := by
    intro T₁ h₁ T₂ h₂ x hx
    rw [(mem_mortarMeshPlus_iff T₁).mp h₁, (mem_mortarMeshPlus_iff T₂).mp h₂, Set.inter_self]
      at hx ⊢
    exact closedInterior_subset_convexHull_range_tri _ hx
  exact IsConformingSimplicialMesh.of_partition isOpen_mortarDomPlus
    (Finset.singleton_nonempty _) hiUnion hint_sub interior_closure_mortarDomPlus hdisj hfront
    hdich hinter

private lemma convex_diamondOpen : Convex ℝ diamondOpen := by
  intro x hx y hy a b ha hb hab
  rw [mem_diamondOpen_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hx1 : a * (x.ofLp 0 - 1) + b * (y.ofLp 0 - 1) = a * x.ofLp 0 + b * y.ofLp 0 - 1 := by
    calc a * (x.ofLp 0 - 1) + b * (y.ofLp 0 - 1)
        = a * x.ofLp 0 + b * y.ofLp 0 - (a + b) := by ring
      _ = a * x.ofLp 0 + b * y.ofLp 0 - 1 := by rw [hab]
  rw [← hx1]
  calc |a * (x.ofLp 0 - 1) + b * (y.ofLp 0 - 1)| + |a * x.ofLp 1 + b * y.ofLp 1|
      ≤ (|a * (x.ofLp 0 - 1)| + |b * (y.ofLp 0 - 1)|) +
          (|a * x.ofLp 1| + |b * y.ofLp 1|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = a * (|x.ofLp 0 - 1| + |x.ofLp 1|) + b * (|y.ofLp 0 - 1| + |y.ofLp 1|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
    _ < a * 1 + b * 1 := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1; simpa using hx
          · exact add_lt_add (mul_lt_mul_of_pos_left hx ha_pos) (mul_lt_mul_of_pos_left hy hb_pos)
    _ = 1 := by linarith

private lemma convex_mortarDomMinus : Convex ℝ mortarDomMinus := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_diamondOpen hx.1 hy.1 ha hb hab, ?_⟩
  change a * x.ofLp 1 + b * y.ofLp 1 < 0
  have hx1 : x.ofLp 1 < 0 := hx.2
  have hy1 : y.ofLp 1 < 0 := hy.2
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy1
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hx1
    · linarith [mul_neg_of_pos_of_neg ha_pos hx1, mul_neg_of_pos_of_neg hb_pos hy1]

private lemma convex_mortarDomPlus : Convex ℝ mortarDomPlus := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_diamondOpen hx.1 hy.1 ha hb hab, ?_⟩
  change 0 < a * x.ofLp 1 + b * y.ofLp 1
  have hx1 : 0 < x.ofLp 1 := hx.2
  have hy1 : 0 < y.ofLp 1 := hy.2
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy1
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hx1
    · linarith [mul_pos ha_pos hx1, mul_pos hb_pos hy1]

private lemma isPreconnected_mortarDomMinus : IsPreconnected mortarDomMinus :=
  convex_mortarDomMinus.isPreconnected

private lemma isPreconnected_mortarDomPlus : IsPreconnected mortarDomPlus :=
  convex_mortarDomPlus.isPreconnected

private lemma dist_diamond00_20 : dist (diamondPt 0 0) (diamondPt 2 0) = 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1, Real.norm_eq_abs, sq_abs]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma diamondPt_notMem_seg02 {a b : ℝ} (hb : b ≠ 0) :
    diamondPt a b ∉ segment ℝ (diamondPt 0 0) (diamondPt 2 0) := by
  rw [segment_eq_image']; rintro ⟨t, _, ht⟩
  have h1 := congrArg (fun v : Euc[2] ↦ v.ofLp 1) ht
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, p2_1,
    sub_zero, mul_zero, add_zero] at h1
  exact hb h1.symm

private lemma mem_intFacetsPlus_top :
    (mortarTriPlusTop, (2 : Fin 3)) ∈ mortarIntFacets mortarDomPlus mortarMeshPlus
      (segment ℝ (diamondPt 0 0) (diamondPt 2 0)) := by
  rw [mem_mortarIntFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff]
  refine ⟨⟨(mem_mortarMeshPlus_iff _).mpr rfl, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [isOpen_mortarDomPlus.frontier_eq, Set.mem_sdiff, closure_mortarDomPlus]
    obtain ⟨hcx, hb2⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨hy0, hyx, hy2⟩ := (mem_mortarTriPlusTop_closed x).mp hcx
    rw [(barycentricCoord_mortarTriPlusTop x).2.2] at hb2
    refine ⟨⟨?_, hy0⟩, fun hmem ↦ by linarith [hmem.2]⟩
    rcases le_total (x.ofLp 0) 1 with hx1 | hx1
    · rw [abs_of_nonpos (by linarith), hb2, abs_zero]; linarith
    · rw [abs_of_nonneg (by linarith), hb2, abs_zero]; linarith
  · obtain ⟨hcx, hb2⟩ := FiniteElement.mem_simplexFace_iff.mp hx
    obtain ⟨_, hyx, hy2⟩ := (mem_mortarTriPlusTop_closed x).mp hcx
    rw [(barycentricCoord_mortarTriPlusTop x).2.2] at hb2
    rw [segment_eq_image']
    refine ⟨x.ofLp 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext i; fin_cases i <;> simp [diamondPt_def, hb2]

private lemma simplexFace_mortarTriPlusTop_two :
    FiniteElement.simplexFace mortarTriPlusTop 2 = segment ℝ (diamondPt 0 0) (diamondPt 2 0) := by
  ext x
  rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriPlusTop_closed,
    (barycentricCoord_mortarTriPlusTop x).2.2, segment_eq_image']
  constructor
  · rintro ⟨⟨_, hyx, hy2⟩, hy0⟩
    refine ⟨x.ofLp 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext i; fin_cases i <;> simp [diamondPt_def, hy0]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp [diamondPt_def] <;> linarith

/-- Concrete 3-triangle staggered mortar diamond mesh `mortarDiamondMesh : MortarInterfaceMesh`
on `diamondOpen` with `x₀ = (0, 0)`, `x_end = (2, 0)`, `N = 1`, `h = 2`, `L = 2`,
`mesh_minus = {[(0,0),(1,0),(1,-1)], [(1,0),(2,0),(1,-1)]}`, and
`mesh_plus = {[(0,0),(2,0),(1,1)]}`. -/
def mortarDiamondMesh : MortarInterfaceMesh where
  Ω := diamondOpen
  isOpen := isOpen_diamondOpen
  isBounded := diamondOpen_isBounded
  interior_closure := by rw [closure_diamondOpen, interior_diamondClosed]
  x₀ := diamondPt 0 0
  x_end := diamondPt 2 0
  x₀_mem_frontier := by
    rw [frontier_diamondOpen, mem_ofPred_eq]; norm_num [diamondPt_0, diamondPt_1]
  x_end_mem_frontier := by
    rw [frontier_diamondOpen, mem_ofPred_eq]; norm_num [diamondPt_0, diamondPt_1]
  L_pos := by rw [dist_diamond00_20]; norm_num
  n_Γ := diamondPt 0 1
  norm_n_Γ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [p2_0, p2_1, Real.norm_eq_abs]; norm_num
  inner_n_Γ_sub := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1, RCLike.inner_apply, conj_trivial]
    norm_num
  Ω_minus := mortarDomMinus
  Ω_plus := mortarDomPlus
  Ω_minus_eq := by
    ext x
    simp only [mortarDomMinus, Set.mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_two,
      WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1, RCLike.inner_apply, conj_trivial]
    norm_num
  Ω_plus_eq := by
    ext x
    simp only [mortarDomPlus, Set.mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_two,
      WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1, RCLike.inner_apply, conj_trivial]
    norm_num
  openSegment_subset := fun x hx ↦ by
    rw [openSegment_eq_image'] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [mem_diamondOpen_iff]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, p2_0, p2_1,
      sub_zero, mul_zero, add_zero, abs_zero]
    rw [abs_lt]; constructor <;> linarith
  diff_segment_eq := by
    ext x
    simp only [Set.mem_sdiff, mem_union, mortarDomMinus, mortarDomPlus, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxΩ, hxseg⟩
      have hne : x.ofLp 1 ≠ 0 := fun hy0 ↦ hxseg <| by
        have hx_d := (mem_diamondOpen_iff x).mp hxΩ
        rw [hy0, abs_zero, add_zero, abs_lt] at hx_d
        rw [segment_eq_image']
        refine ⟨x.ofLp 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i <;> simp [diamondPt_def, hy0]
      rcases hne.lt_or_gt with hy_lt | hy_gt
      · exact Or.inl ⟨hxΩ, hy_lt⟩
      · exact Or.inr ⟨hxΩ, hy_gt⟩
    · rintro (⟨hxΩ, hy⟩ | ⟨hxΩ, hy⟩)
      · refine ⟨hxΩ, fun hseg ↦ ?_⟩
        rw [segment_eq_image'] at hseg
        rcases hseg with ⟨t, _, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, p2_1,
          sub_zero, mul_zero, add_zero] at hy
        linarith
      · refine ⟨hxΩ, fun hseg ↦ ?_⟩
        rw [segment_eq_image'] at hseg
        rcases hseg with ⟨t, _, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, p2_1,
          sub_zero, mul_zero, add_zero] at hy
        linarith
  isPreconnected_minus := isPreconnected_mortarDomMinus
  isPreconnected_plus := isPreconnected_mortarDomPlus
  mesh_minus := mortarMeshMinus
  mesh_plus := mortarMeshPlus
  hmesh_minus := isConformingSimplicialMesh_mortarMeshMinus
  hmesh_plus := isConformingSimplicialMesh_mortarMeshPlus
  N := 1
  one_le_N := le_rfl
  h := 2
  h_pos := by norm_num
  L_eq := by rw [dist_diamond00_20]; norm_num
  extFacets_minus_subset_frontier := fun b hb x hx ↦ by
    rcases b with ⟨T, k⟩
    rw [mem_mortarExtFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff] at hb
    obtain ⟨⟨hb_m, hb_fr⟩, hb_nseg⟩ := hb
    dsimp only at hx hb_fr hb_nseg
    rw [mem_mortarMeshMinus_iff] at hb_m
    rcases hb_m with rfl | rfl
    · fin_cases k
      · exfalso
        have h12 : diamondPt 1 (-1 / 2) ∈ FiniteElement.simplexFace mortarTriMinusLeft 0 := by
          rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusLeft_closed,
            (barycentricCoord_mortarTriMinusLeft _).1]
          norm_num [p2_0, p2_1]
        have hf_fr := hb_fr h12
        rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus] at hf_fr
        apply hf_fr.2
        refine ⟨?_, by norm_num [p2_1]⟩
        rw [mem_diamondOpen_iff]; norm_num [p2_0, p2_1]
      · obtain ⟨hcx, hbx1⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusLeft_closed x).mp hcx
        change FiniteElement.barycentricCoord mortarTriMinusLeft 1 x = 0 at hbx1
        rw [(barycentricCoord_mortarTriMinusLeft x).2.1] at hbx1
        rw [frontier_diamondOpen, mem_ofPred_eq, abs_of_nonpos (by linarith), abs_of_nonpos hy0]
        linarith
      · exfalso; apply hb_nseg; intro y hy
        obtain ⟨hcy, hby2⟩ := FiniteElement.mem_simplexFace_iff.mp hy
        obtain ⟨hy1, hyx, hy0⟩ := (mem_mortarTriMinusLeft_closed y).mp hcy
        change FiniteElement.barycentricCoord mortarTriMinusLeft 2 y = 0 at hby2
        rw [(barycentricCoord_mortarTriMinusLeft y).2.2] at hby2
        have hy_eq : y.ofLp 1 = 0 := by linarith
        rw [segment_eq_image']
        refine ⟨y.ofLp 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i <;> simp [diamondPt_def, hy_eq]
    · fin_cases k
      · obtain ⟨hcx, hbx0⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusRight_closed x).mp hcx
        change FiniteElement.barycentricCoord mortarTriMinusRight 0 x = 0 at hbx0
        rw [(barycentricCoord_mortarTriMinusRight x).1] at hbx0
        rw [frontier_diamondOpen, mem_ofPred_eq, abs_of_nonneg (by linarith), abs_of_nonpos hy0]
        linarith
      · exfalso
        have h12 : diamondPt 1 (-1 / 2) ∈ FiniteElement.simplexFace mortarTriMinusRight 1 := by
          rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusRight_closed,
            (barycentricCoord_mortarTriMinusRight _).2.1]
          norm_num [p2_0, p2_1]
        have hf_fr := hb_fr h12
        rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus] at hf_fr
        apply hf_fr.2
        refine ⟨?_, by norm_num [p2_1]⟩
        rw [mem_diamondOpen_iff]; norm_num [p2_0, p2_1]
      · exfalso; apply hb_nseg; intro y hy
        obtain ⟨hcy, hby2⟩ := FiniteElement.mem_simplexFace_iff.mp hy
        obtain ⟨hy1, hyx, hy0⟩ := (mem_mortarTriMinusRight_closed y).mp hcy
        change FiniteElement.barycentricCoord mortarTriMinusRight 2 y = 0 at hby2
        rw [(barycentricCoord_mortarTriMinusRight y).2.2] at hby2
        have hy_eq : y.ofLp 1 = 0 := by linarith
        rw [segment_eq_image']
        refine ⟨y.ofLp 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i <;> simp [diamondPt_def, hy_eq]
  extFacets_plus_subset_frontier := fun b hb x hx ↦ by
    rcases b with ⟨T, k⟩
    rw [mem_mortarExtFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff] at hb
    obtain ⟨⟨hb_m, _⟩, hb_nseg⟩ := hb
    dsimp only at hx hb_nseg
    rw [(mem_mortarMeshPlus_iff T).mp hb_m] at hx hb_nseg
    fin_cases k
    · obtain ⟨hcx, hbx0⟩ := FiniteElement.mem_simplexFace_iff.mp hx
      obtain ⟨hy0, hyx, hy2⟩ := (mem_mortarTriPlusTop_closed x).mp hcx
      change FiniteElement.barycentricCoord mortarTriPlusTop 0 x = 0 at hbx0
      rw [(barycentricCoord_mortarTriPlusTop x).1] at hbx0
      have hsum : x.ofLp 0 + x.ofLp 1 = 2 := by linarith
      rw [frontier_diamondOpen, mem_ofPred_eq, abs_of_nonneg (by linarith), abs_of_nonneg hy0]
      linarith
    · obtain ⟨hcx, hbx1⟩ := FiniteElement.mem_simplexFace_iff.mp hx
      obtain ⟨hy0, hyx, hy2⟩ := (mem_mortarTriPlusTop_closed x).mp hcx
      change FiniteElement.barycentricCoord mortarTriPlusTop 1 x = 0 at hbx1
      rw [(barycentricCoord_mortarTriPlusTop x).2.1] at hbx1
      have hdiff : x.ofLp 0 = x.ofLp 1 := by linarith
      rw [frontier_diamondOpen, mem_ofPred_eq, abs_of_nonpos (by linarith), abs_of_nonneg hy0]
      linarith
    · exact absurd simplexFace_mortarTriPlusTop_two.subset hb_nseg
  x₀_mem_extFacets_minus := by
    refine ⟨(mortarTriMinusLeft, 1), ?_, ?_⟩
    · rw [mem_mortarExtFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff]
      refine ⟨⟨(mem_mortarMeshMinus_iff _).mpr (Or.inl rfl), fun x hx ↦ ?_⟩, fun hsub ↦ ?_⟩
      · rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus]
        obtain ⟨hcx, hb1⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusLeft_closed x).mp hcx
        rw [(barycentricCoord_mortarTriMinusLeft x).2.1] at hb1
        refine ⟨⟨?_, hy0⟩, fun hmem ↦ ?_⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0]; linarith
        · have hxd := (mem_diamondOpen_iff x).mp hmem.1
          rw [abs_of_nonpos (by linarith), abs_of_nonpos hy0] at hxd; linarith
      · refine diamondPt_notMem_seg02 (a := 1) (b := -1) (by norm_num) (hsub ?_)
        rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusLeft_closed,
          (barycentricCoord_mortarTriMinusLeft _).2.1]
        norm_num [p2_0, p2_1]
    · rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusLeft_closed,
        (barycentricCoord_mortarTriMinusLeft _).2.1]
      norm_num [p2_0, p2_1]
  x₀_mem_extFacets_plus := by
    refine ⟨(mortarTriPlusTop, 1), ?_, ?_⟩
    · rw [mem_mortarExtFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff]
      refine ⟨⟨(mem_mortarMeshPlus_iff _).mpr rfl, fun x hx ↦ ?_⟩, fun hsub ↦ ?_⟩
      · rw [isOpen_mortarDomPlus.frontier_eq, Set.mem_sdiff, closure_mortarDomPlus]
        obtain ⟨hcx, hb1⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hy0, hyx, hy2⟩ := (mem_mortarTriPlusTop_closed x).mp hcx
        rw [(barycentricCoord_mortarTriPlusTop x).2.1] at hb1
        have hdiff : x.ofLp 0 = x.ofLp 1 := by linarith
        refine ⟨⟨?_, hy0⟩, fun hmem ↦ ?_⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0]; linarith
        · have hxd := (mem_diamondOpen_iff x).mp hmem.1
          rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0] at hxd; linarith
      · refine diamondPt_notMem_seg02 (a := 1) (b := 1) one_ne_zero (hsub ?_)
        rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriPlusTop_closed,
          (barycentricCoord_mortarTriPlusTop _).2.1]
        norm_num [p2_0, p2_1]
    · rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriPlusTop_closed,
        (barycentricCoord_mortarTriPlusTop _).2.1]
      norm_num [p2_0, p2_1]
  x_end_mem_extFacets_minus := by
    refine ⟨(mortarTriMinusRight, 0), ?_, ?_⟩
    · rw [mem_mortarExtFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff]
      refine ⟨⟨(mem_mortarMeshMinus_iff _).mpr (Or.inr rfl), fun x hx ↦ ?_⟩, fun hsub ↦ ?_⟩
      · rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus]
        obtain ⟨hcx, hb0⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusRight_closed x).mp hcx
        rw [(barycentricCoord_mortarTriMinusRight x).1] at hb0
        refine ⟨⟨?_, hy0⟩, fun hmem ↦ ?_⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0]; linarith
        · have hxd := (mem_diamondOpen_iff x).mp hmem.1
          rw [abs_of_nonneg (by linarith), abs_of_nonpos hy0] at hxd; linarith
      · refine diamondPt_notMem_seg02 (a := 1) (b := -1) (by norm_num) (hsub ?_)
        rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusRight_closed,
          (barycentricCoord_mortarTriMinusRight _).1]
        norm_num [p2_0, p2_1]
    · rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusRight_closed,
        (barycentricCoord_mortarTriMinusRight _).1]
      norm_num [p2_0, p2_1]
  x_end_mem_extFacets_plus := by
    refine ⟨(mortarTriPlusTop, 0), ?_, ?_⟩
    · rw [mem_mortarExtFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff]
      refine ⟨⟨(mem_mortarMeshPlus_iff _).mpr rfl, fun x hx ↦ ?_⟩, fun hsub ↦ ?_⟩
      · rw [isOpen_mortarDomPlus.frontier_eq, Set.mem_sdiff, closure_mortarDomPlus]
        obtain ⟨hcx, hb0⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hy0, hyx, hy2⟩ := (mem_mortarTriPlusTop_closed x).mp hcx
        rw [(barycentricCoord_mortarTriPlusTop x).1] at hb0
        have hsum : x.ofLp 0 + x.ofLp 1 = 2 := by linarith
        refine ⟨⟨?_, hy0⟩, fun hmem ↦ ?_⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0]; linarith
        · have hxd := (mem_diamondOpen_iff x).mp hmem.1
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0] at hxd; linarith
      · refine diamondPt_notMem_seg02 (a := 1) (b := 1) one_ne_zero (hsub ?_)
        rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriPlusTop_closed,
          (barycentricCoord_mortarTriPlusTop _).1]
        norm_num [p2_0, p2_1]
    · rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriPlusTop_closed,
        (barycentricCoord_mortarTriPlusTop _).1]
      norm_num [p2_0, p2_1]
  intFacets_minus_edges := fun b hb ↦ by
    rcases b with ⟨T, k⟩
    have hd : dist (diamondPt 0 0) (diamondPt 2 0) = 2 := dist_diamond00_20
    rw [mem_mortarIntFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff] at hb
    obtain ⟨⟨hb_m, hb_fr⟩, hb_seg⟩ := hb
    rw [mem_mortarMeshMinus_iff] at hb_m
    rcases hb_m with rfl | rfl <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hb_seg ⊢
    · refine False.elim (diamondPt_notMem_seg02 (a := 1) (b := -1) (by norm_num) (hb_seg ?_))
      rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusLeft_closed,
        (barycentricCoord_mortarTriMinusLeft _).1]; norm_num [p2_0, p2_1]
    · refine False.elim (diamondPt_notMem_seg02 (a := 1) (b := -1) (by norm_num) (hb_seg ?_))
      rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusLeft_closed,
        (barycentricCoord_mortarTriMinusLeft _).2.1]; norm_num [p2_0, p2_1]
    · refine ⟨0, 1, by decide, by decide, ?_⟩
      ext x
      rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusLeft_closed]
      change _ ∧ FiniteElement.barycentricCoord mortarTriMinusLeft 2 x = 0 ↔ _
      rw [(barycentricCoord_mortarTriMinusLeft x).2.2, hd, segment_eq_image']
      constructor
      · rintro ⟨⟨hx1, hxy, hy0⟩, hb2⟩
        have hy_eq : x.ofLp 1 = 0 := by linarith
        refine ⟨x.ofLp 0, ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i <;> simp [diamondPt_def, hy_eq]
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp [diamondPt_def] <;> linarith
    · refine False.elim (diamondPt_notMem_seg02 (a := 1) (b := -1) (by norm_num) (hb_seg ?_))
      rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusRight_closed,
        (barycentricCoord_mortarTriMinusRight _).1]; norm_num [p2_0, p2_1]
    · refine False.elim (diamondPt_notMem_seg02 (a := 1) (b := -1) (by norm_num) (hb_seg ?_))
      rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusRight_closed,
        (barycentricCoord_mortarTriMinusRight _).2.1]; norm_num [p2_0, p2_1]
    · refine ⟨1, 2, by decide, by decide, ?_⟩
      ext x
      rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriMinusRight_closed]
      change _ ∧ FiniteElement.barycentricCoord mortarTriMinusRight 2 x = 0 ↔ _
      rw [(barycentricCoord_mortarTriMinusRight x).2.2, hd, segment_eq_image']
      constructor
      · rintro ⟨⟨hx1, hxy, hy0⟩, hb2⟩
        have hy_eq : x.ofLp 1 = 0 := by linarith
        refine ⟨x.ofLp 0 - 1, ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i <;> simp [diamondPt_def, hy_eq]; norm_num
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp [diamondPt_def] <;> norm_num <;> linarith
  intFacets_plus_edges := fun b hb ↦ by
    rcases b with ⟨T, k⟩
    have hd : dist (diamondPt 0 0) (diamondPt 2 0) = 2 := dist_diamond00_20
    rw [mem_mortarIntFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff] at hb
    obtain ⟨⟨hb_m, hb_fr⟩, hb_seg⟩ := hb
    rw [(mem_mortarMeshPlus_iff T).mp hb_m] at hb_seg ⊢
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hb_seg ⊢
    · refine False.elim (diamondPt_notMem_seg02 (a := 1) (b := 1) one_ne_zero (hb_seg ?_))
      rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriPlusTop_closed,
        (barycentricCoord_mortarTriPlusTop _).1]; norm_num [p2_0, p2_1]
    · refine False.elim (diamondPt_notMem_seg02 (a := 1) (b := 1) one_ne_zero (hb_seg ?_))
      rw [FiniteElement.mem_simplexFace_iff, mem_mortarTriPlusTop_closed,
        (barycentricCoord_mortarTriPlusTop _).2.1]; norm_num [p2_0, p2_1]
    · refine ⟨0, 2, by decide, by decide, ?_⟩
      change FiniteElement.simplexFace mortarTriPlusTop 2 = _
      rw [hd, simplexFace_mortarTriPlusTop_two]
      have hs0 : ((0 : Fin 3) : ℝ) * (2 / 2) * 2⁻¹ = 0 := by norm_num
      have hs2 : ((2 : Fin 3) : ℝ) * (2 / 2) * 2⁻¹ = 1 := by norm_num
      rw [hs0, hs2, zero_smul, one_smul, add_zero, add_sub_cancel]
  iUnion_intFacets_minus := by
    have hmem_l : (mortarTriMinusLeft, (2 : Fin 3)) ∈ mortarIntFacets mortarDomMinus
        mortarMeshMinus (segment ℝ (diamondPt 0 0) (diamondPt 2 0)) := by
      rw [mem_mortarIntFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff]
      refine ⟨⟨(mem_mortarMeshMinus_iff _).mpr (Or.inl rfl), fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
      · rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus]
        obtain ⟨hcx, hb2⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusLeft_closed x).mp hcx
        rw [(barycentricCoord_mortarTriMinusLeft x).2.2] at hb2
        have hy_eq : x.ofLp 1 = 0 := by linarith
        refine ⟨⟨?_, hy0⟩, fun hmem ↦ by linarith [hmem.2]⟩
        rw [abs_of_nonpos (by linarith), hy_eq, abs_zero]; linarith
      · obtain ⟨hcx, hb2⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hx1, hxy, _⟩ := (mem_mortarTriMinusLeft_closed x).mp hcx
        rw [(barycentricCoord_mortarTriMinusLeft x).2.2] at hb2
        have hy_eq : x.ofLp 1 = 0 := by linarith
        rw [segment_eq_image']
        refine ⟨x.ofLp 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i <;> simp [diamondPt_def, hy_eq]
    have hmem_r : (mortarTriMinusRight, (2 : Fin 3)) ∈ mortarIntFacets mortarDomMinus
        mortarMeshMinus (segment ℝ (diamondPt 0 0) (diamondPt 2 0)) := by
      rw [mem_mortarIntFacets_iff, FiniteElement.mem_boundaryMeshFacets_iff]
      refine ⟨⟨(mem_mortarMeshMinus_iff _).mpr (Or.inr rfl), fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
      · rw [isOpen_mortarDomMinus.frontier_eq, Set.mem_sdiff, closure_mortarDomMinus]
        obtain ⟨hcx, hb2⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hx1, hxy, hy0⟩ := (mem_mortarTriMinusRight_closed x).mp hcx
        rw [(barycentricCoord_mortarTriMinusRight x).2.2] at hb2
        have hy_eq : x.ofLp 1 = 0 := by linarith
        refine ⟨⟨?_, hy0⟩, fun hmem ↦ by linarith [hmem.2]⟩
        rw [abs_of_nonneg (by linarith), hy_eq, abs_zero]; linarith
      · obtain ⟨hcx, hb2⟩ := FiniteElement.mem_simplexFace_iff.mp hx
        obtain ⟨hx1, hxy, _⟩ := (mem_mortarTriMinusRight_closed x).mp hcx
        rw [(barycentricCoord_mortarTriMinusRight x).2.2] at hb2
        have hy_eq : x.ofLp 1 = 0 := by linarith
        rw [segment_eq_image']
        refine ⟨x.ofLp 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i <;> simp [diamondPt_def, hy_eq]
    refine Subset.antisymm
      (iUnion₂_subset fun b hb ↦ (mem_mortarIntFacets_iff.mp hb).2) fun x hx ↦ ?_
    rw [segment_eq_image'] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [mem_iUnion, exists_prop]
    rcases le_total t (1 / 2) with ht | ht
    · refine ⟨(mortarTriMinusLeft, 2), hmem_l, FiniteElement.mem_simplexFace_iff.mpr
        ⟨(mem_mortarTriMinusLeft_closed _).mpr ⟨?_, ?_, ?_⟩, ?_⟩⟩
      · simp [diamondPt_def]; linarith
      · simp [diamondPt_def]; linarith
      · simp [diamondPt_def]
      · rw [(barycentricCoord_mortarTriMinusLeft _).2.2]; simp [diamondPt_def]
    · refine ⟨(mortarTriMinusRight, 2), hmem_r, FiniteElement.mem_simplexFace_iff.mpr
        ⟨(mem_mortarTriMinusRight_closed _).mpr ⟨?_, ?_, ?_⟩, ?_⟩⟩
      · simp [diamondPt_def]; linarith
      · simp [diamondPt_def]; linarith
      · simp [diamondPt_def]
      · rw [(barycentricCoord_mortarTriMinusRight _).2.2]; simp [diamondPt_def]
  iUnion_intFacets_plus := by
    refine Subset.antisymm
      (iUnion₂_subset fun b hb ↦ (mem_mortarIntFacets_iff.mp hb).2) fun x hx ↦ ?_
    simp only [mem_iUnion, exists_prop]
    exact ⟨(mortarTriPlusTop, 2), mem_intFacetsPlus_top,
      simplexFace_mortarTriPlusTop_two.symm ▸ hx⟩
  staggered_nodes := fun i ↦ by
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hd : dist (diamondPt 0 0) (diamondPt 2 0) = 2 := dist_diamond00_20
    refine Or.inl ⟨⟨mortarTriMinusLeft, (mem_mortarMeshMinus_iff _).mpr (Or.inl rfl), 1, ?_⟩,
      ⟨(mortarTriPlusTop, 2), mem_intFacetsPlus_top, ?_⟩⟩
    · rw [hd]; ext j; fin_cases j <;> simp [diamondPt_def]
    · rw [hd, simplexFace_mortarTriPlusTop_two]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, zero_add, Nat.cast_zero,
        zero_mul, zero_smul, add_zero]
      rw [show (((1 + 1 : ℕ) : ℝ) * (2 / 2) * 2⁻¹) = 1 by norm_num, one_smul, add_sub_cancel]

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

private lemma mortar_angle_and_diam_bounds :
    (∀ K ∈ mortarDiamondMesh.mesh_minus, FiniteElement.maxTriangleAngle K ≤ 3 * Real.pi / 4) ∧
    (∀ K ∈ mortarDiamondMesh.mesh_plus, FiniteElement.maxTriangleAngle K ≤ 3 * Real.pi / 4) ∧
    (∀ K ∈ mortarDiamondMesh.mesh_minus, Metric.diam K.closedInterior ≤ mortarDiamondMesh.h) ∧
    (∀ K ∈ mortarDiamondMesh.mesh_plus, Metric.diam K.closedInterior ≤ mortarDiamondMesh.h) := by
  have hsq_le : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → (0 ≤ c ∨ 2 * c ^ 2 ≤ a * b) →
      -(1 / Real.sqrt 2) * (Real.sqrt a * Real.sqrt b) ≤ c := fun {a b c} ha hb hc ↦ by
    rcases hc with hpos | hsq
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (by positivity)) hpos
    · rw [← Real.sqrt_mul ha, neg_mul, neg_le, one_div,
        le_inv_mul_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two, neg_sq]; exact hsq
  have hang : ∀ T : MeshSimplex[2],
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
  have hdiam_le : ∀ T : MeshSimplex[2],
      dist (T.points 0) (T.points 1) ≤ 2 → dist (T.points 0) (T.points 2) ≤ 2 →
      dist (T.points 1) (T.points 2) ≤ 2 → Metric.diam T.closedInterior ≤ 2 :=
    fun T h01 h02 h12 ↦ by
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
  have hdist_le : ∀ a b c d : ℝ, (a - c) ^ 2 + (b - d) ^ 2 ≤ 4 →
      dist (diamondPt a b) (diamondPt c d) ≤ 2 := fun a b c d h ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, h.trans_eq (by norm_num)⟩
  have h_ang_tl : FiniteElement.maxTriangleAngle mortarTriMinusLeft ≤ 3 * Real.pi / 4 := by
    refine hang mortarTriMinusLeft fun i ↦ ?_
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
        mortarTriMinusLeft_p0, mortarTriMinusLeft_p1, mortarTriMinusLeft_p2,
        PiLp.inner_apply, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1,
        EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] <;>
      exact hsq_le (by positivity) (by positivity) (Or.inl (by norm_num))
  have h_ang_tr : FiniteElement.maxTriangleAngle mortarTriMinusRight ≤ 3 * Real.pi / 4 := by
    refine hang mortarTriMinusRight fun i ↦ ?_
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
        mortarTriMinusRight_p0, mortarTriMinusRight_p1, mortarTriMinusRight_p2,
        PiLp.inner_apply, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1,
        EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] <;>
      exact hsq_le (by positivity) (by positivity) (Or.inl (by norm_num))
  have h_ang_tp : FiniteElement.maxTriangleAngle mortarTriPlusTop ≤ 3 * Real.pi / 4 := by
    refine hang mortarTriPlusTop fun i ↦ ?_
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
        mortarTriPlusTop_p0, mortarTriPlusTop_p1, mortarTriPlusTop_p2,
        PiLp.inner_apply, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, p2_0, p2_1,
        EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] <;>
      exact hsq_le (by positivity) (by positivity) (Or.inl (by norm_num))
  refine ⟨fun K hK ↦ ?_, fun K hK ↦ ?_, fun K hK ↦ ?_, fun K hK ↦ ?_⟩
  · rcases (mem_mortarMeshMinus_iff K).mp hK with rfl | rfl <;> assumption
  · rw [(mem_mortarMeshPlus_iff K).mp hK]; exact h_ang_tp
  · rcases (mem_mortarMeshMinus_iff K).mp hK with rfl | rfl
    · exact hdiam_le _ (hdist_le _ _ _ _ (by norm_num)) (hdist_le _ _ _ _ (by norm_num))
        (hdist_le _ _ _ _ (by norm_num))
    · exact hdiam_le _ (hdist_le _ _ _ _ (by norm_num)) (hdist_le _ _ _ _ (by norm_num))
        (hdist_le _ _ _ _ (by norm_num))
  · rw [(mem_mortarMeshPlus_iff K).mp hK]
    exact hdiam_le _ (hdist_le _ _ _ _ (by norm_num)) (hdist_le _ _ _ _ (by norm_num))
      (hdist_le _ _ _ _ (by norm_num))

private lemma mortar_diamondQuarticFun_w1_w2_pos
    (u : TauCeti.Wkp volume mortarDiamondMesh.openDomain ∞ 2)
    (hu_q : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen]
      diamondQuarticFun) :
    0 < w1InfGamma mortarDiamondMesh u ∧ 0 < tangSecondDerivInfGamma mortarDiamondMesh u := by
  have hTl_int : interior mortarTriMinusLeft.closedInterior ⊆ mortarDiamondMesh.Ω :=
    (mortarDiamondMesh.hmesh_minus.interior_subset
      ((mem_mortarMeshMinus_iff _).mpr (Or.inl rfl))).trans mortarDiamondMesh.Ω_minus_subset
  have hL : mortarDiamondMesh.L = 2 := by
    rw [mortarDiamondMesh.L_def, mortarDiamondMesh.L_eq]; dsimp only [mortarDiamondMesh]; norm_num
  have ht_Γ : mortarDiamondMesh.t_Γ = diamondPt 1 0 := by
    rw [mortarDiamondMesh.t_Γ_def, hL]
    dsimp only [mortarDiamondMesh]
    ext i; fin_cases i <;> [norm_num [diamondPt_def]; simp [diamondPt_def]]
  have hx₀ : mortarDiamondMesh.x₀ = diamondPt 0 0 := rfl
  have hsub_01 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      mortarDiamondMesh.x₀ + s • mortarDiamondMesh.t_Γ ∈ mortarTriMinusLeft.closedInterior := by
    intro s hs
    rw [mem_mortarTriMinusLeft_closed, hx₀, ht_Γ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p2_0, p2_1, zero_add, mul_one,
      mul_zero, neg_zero]
    exact ⟨hs.2, hs.1, le_rfl⟩
  have hgrad_rep := mortarInterfaceGrad_eq_w2InfGradRep_on_Icc mortarDiamondMesh u hTl_int
    le_rfl zero_lt_one (by linarith [hL]) hsub_01
  have hu_loc : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → ℝ) =ᵐ[
      volume.restrict diamondOpen] diamondQuarticFun := by
    simpa only [TauCeti.Wkp.value_firstOrder] using hu_q
  have hu_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → Euc[2]) =ᵐ[
      volume.restrict diamondOpen] gradient diamondQuarticFun := by
    have hcl := ((TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder 1 u)).congr_ae
      hu_loc).ae_eq_fderiv
      ((contDiff_diamondQuarticFun.continuous_fderiv (by simp)).continuousOn.locallyIntegrableOn
        isOpen_diamondOpen.measurableSet)
      (fun x _ ↦ (contDiff_diamondQuarticFun.differentiable (by simp)).differentiableAt)
    filter_upwards [hcl] with x hx
    rw [gradient, ← hx]; exact ((InnerProductSpace.toDual ℝ Euc[2]).symm_apply_apply _).symm
  have hgrad_Tl : Set.EqOn
      (FiniteElement.w2InfGradRep mortarTriMinusLeft (cellW2Inf hTl_int u))
      (gradient diamondQuarticFun) mortarTriMinusLeft.closedInterior := by
    have hopen : Set.EqOn
        (FiniteElement.w2InfGradRep mortarTriMinusLeft (cellW2Inf hTl_int u))
        (gradient diamondQuarticFun) (interior mortarTriMinusLeft.closedInterior) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior
        ((FiniteElement.continuousOn_w2InfGradRep mortarTriMinusLeft _).mono interior_subset)
        contDiff_gradient_diamondQuarticFun.continuous.continuousOn
      exact (cellW2Inf_gradient_ae_eq hTl_int u).trans
        (ae_restrict_of_ae_restrict_of_subset hTl_int hu_grad)
    refine hopen.of_subset_closure
      (FiniteElement.continuousOn_w2InfGradRep mortarTriMinusLeft _)
      contDiff_gradient_diamondQuarticFun.continuous.continuousOn
      interior_subset (FiniteElement.closure_interior_closedInterior mortarTriMinusLeft).symm.subset
  have hgrad_at : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      mortarInterfaceGrad mortarDiamondMesh u s =
        gradient diamondQuarticFun (diamondPt s 0) := fun s hs ↦ by
    have hpt : mortarDiamondMesh.x₀ + s • mortarDiamondMesh.t_Γ = diamondPt s 0 := by
      rw [hx₀, ht_Γ]; ext i; fin_cases i <;> simp [diamondPt_def]
    rw [hgrad_rep s hs, hgrad_Tl (hsub_01 s hs), hpt]
  have hw1_pos : 0 < w1InfGamma mortarDiamondMesh u := by
    have hs12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) mortarDiamondMesh.L := by
      rw [hL]; norm_num
    have hle := norm_mortarInterfaceGrad_le_w1InfGamma mortarDiamondMesh u hs12
    rw [hgrad_at (1 / 2) (by norm_num)] at hle
    have hg12 : gradient diamondQuarticFun (diamondPt (1 / 2) 0) ≠ 0 := fun h0 ↦ by
      have hv := congrArg (fun v : Euc[2] ↦ v.ofLp 0) h0
      rw [gradient_diamondQuarticFun_eq] at hv
      norm_num [p2_0] at hv
    exact lt_of_lt_of_le (norm_pos_iff.mpr hg12) hle
  have hw2_pos : 0 < tangSecondDerivInfGamma mortarDiamondMesh u := by
    have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) mortarDiamondMesh.L := by rw [hL]; norm_num
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) mortarDiamondMesh.L := by rw [hL]; norm_num
    have hle := abs_tangGrad_sub_le_tangSecondDerivInfGamma mortarDiamondMesh u h12 h1
    rw [hgrad_at (1 / 2) (by norm_num), hgrad_at 1 (by norm_num),
      gradient_diamondQuarticFun_eq, gradient_diamondQuarticFun_eq, ht_Γ] at hle
    simp only [PiLp.inner_apply, Fin.sum_univ_two, p2_0, p2_1, RCLike.inner_apply,
      conj_trivial] at hle
    norm_num at hle
    linarith
  exact ⟨hw1_pos, hw2_pos⟩

private lemma exists_weak_diamondQuarticFun_of_opens (U : Opens Euc[2])
    (hU : (U : Set Euc[2]) = diamondOpen) :
    ∃ (f : Lp ℝ 2 (volume.restrict (U : Set Euc[2])))
      (u : TauCeti.Wkp volume U ∞ 2)
      (u₀ : TauCeti.w1p0Submodule volume U 2),
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen] diamondQuarticFun) ∧
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict (U : Set Euc[2])]
        TauCeti.W1p.value u₀.1) ∧
      IsWeakPoissonSolution U f u₀ := by
  have hUop : U = diamondOpens := Opens.ext hU
  cases hUop
  exact exists_weak_diamondQuarticFun

private lemma mortarDiamond_joint_witness_core (M : MortarInterfaceMesh)
    (hΩ : M.Ω = diamondOpen)
    (hang_m : ∀ K ∈ M.mesh_minus, FiniteElement.maxTriangleAngle K ≤ 3 * Real.pi / 4)
    (hang_p : ∀ K ∈ M.mesh_plus, FiniteElement.maxTriangleAngle K ≤ 3 * Real.pi / 4)
    (hdiam_m : ∀ K ∈ M.mesh_minus, Metric.diam K.closedInterior ≤ M.h)
    (hdiam_p : ∀ K ∈ M.mesh_plus, Metric.diam K.closedInterior ≤ M.h)
    (hw12_pos : ∀ (u : TauCeti.Wkp volume M.openDomain ∞ 2),
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen] diamondQuarticFun) →
      0 < w1InfGamma M u ∧ 0 < tangSecondDerivInfGamma M u) :
    ∃ (f : Lp ℝ 2 (volume.restrict M.Ω))
      (u : TauCeti.Wkp volume M.openDomain ∞ 2)
      (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
      (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω]
        TauCeti.W1p.value u₀.1)
      (u_opt u_quad : BrokenMortarP1Space M),
      let w1 := w1InfGamma M u
      let w2 := tangSecondDerivInfGamma M u
      let D_opt := mortarOptD M.h w1 w2
      let D_quad := mortarOptDQuad M.h w1 w2
      let C_I := FiniteElement.maxAngleInterpConst (3 * Real.pi / 4)
      IsWeakPoissonSolution M.openDomain f u₀ ∧
      0 < w1 ∧ 0 < w2 ∧
      0 < D_opt ∧
      IsMortarTFEMSolution M D_opt f u_opt ∧
      brokenH1Error M u u_opt +
          Real.sqrt (D_opt * ∫ s in (0 : ℝ)..M.L,
            mortarErrorJumpParam M u u₀ hu u_opt s ^ 2) ≤
        mortarErrorConst C_I M.L (h2BrokenBulk M u) w1 w2 * M.h ∧
      0 < D_quad ∧
      IsMortarTFEMSolution M D_quad f u_quad ∧
      brokenH1Error M u u_quad +
          Real.sqrt (D_quad * (M.h / 2) * ∑ i : Fin M.N,
            mortarErrorJumpAtNode M u u₀ hu u_quad (M.intNodeIdx i) ^ 2) ≤
        mortarErrorConstQuad C_I M.L (h2BrokenBulk M u) w1 w2 * M.h := by
  have h1 : ∃ (f : Lp ℝ 2 (volume.restrict M.Ω))
      (u : TauCeti.Wkp volume M.openDomain ∞ 2)
      (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2),
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict diamondOpen] diamondQuarticFun) ∧
      ((TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict (M.openDomain : Set Euc[2])]
        TauCeti.W1p.value u₀.1) ∧
      IsWeakPoissonSolution M.openDomain f u₀ :=
    exists_weak_diamondQuarticFun_of_opens M.openDomain (M.coe_openDomain.trans hΩ)
  rcases h1 with ⟨f, u, u₀, hu_q, hu, hweak⟩
  obtain ⟨hw1, hw2⟩ := hw12_pos u hu_q
  have hα₀ : (3 * Real.pi / 4 : ℝ) < Real.pi := by linarith [Real.pi_pos]
  let w1 := w1InfGamma M u
  let w2 := tangSecondDerivInfGamma M u
  let D_opt := mortarOptD M.h w1 w2
  let D_quad := mortarOptDQuad M.h w1 w2
  have hh : 0 < M.h := M.h_pos
  have hD_opt_pos : 0 < D_opt := by dsimp only [D_opt]; rw [mortarOptD_def]; positivity
  have hD_quad_pos : 0 < D_quad := by dsimp only [D_quad]; rw [mortarOptDQuad_def]; positivity
  have hopt_ex := existsUnique_mortarTFEMSolution M hD_opt_pos.le f
  have hquad_ex := existsUnique_mortarTFEMSolution M hD_quad_pos.le f
  rcases hopt_ex with ⟨u_opt, hu_opt, _⟩
  rcases hquad_ex with ⟨u_quad, hu_quad, _⟩
  have h12 := thm_FEM_zero_opt M hα₀ hang_m hang_p hdiam_m hdiam_p hu hweak hw1 hw2 hu_opt
  have h13 := thm_FEM_zero_opt2 M hα₀ hang_m hang_p hdiam_m hdiam_p hu hweak hw1 hw2 hu_quad
  refine ⟨f, u, u₀, hu, u_opt, u_quad, hweak, hw1, hw2, hD_opt_pos, hu_opt, ?_,
    hD_quad_pos, hu_quad, ?_⟩
  · exact h12.2
  · exact h13.2

/-- **Joint non-vacuity witness for Theorems 12–14**: the concrete 3-triangle staggered mortar
diamond triangulation `mortarDiamondMesh` (`N = 1`, `h = 2`, `L = 2`), paired with the quartic
Dirichlet Poisson solution `diamondQuarticFun` on `diamondOpen`, simultaneously satisfies EVERY
hypothesis and conclusion of `existsUnique_mortarTFEMSolution`, `thm_FEM_zero`,
`thm_FEM_zero_quadrature_sharp`, `thm_FEM_zero_quadrature`, `thm_FEM_zero_opt`, and
`thm_FEM_zero_opt2` under standard Lean axioms (`0 < w1InfGamma`, `0 < tangSecondDerivInfGamma`,
`0 < mortarOptD`, `0 < mortarOptDQuad`, `IsWeakPoissonSolution`, `IsMortarTFEMSolution`). -/
theorem mortarDiamond_joint_witness_thm11_thm13 :
    ∃ (f : Lp ℝ 2 (volume.restrict mortarDiamondMesh.Ω))
      (u : TauCeti.Wkp volume mortarDiamondMesh.openDomain ∞ 2)
      (u₀ : TauCeti.w1p0Submodule volume mortarDiamondMesh.openDomain 2)
      (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict mortarDiamondMesh.Ω]
        TauCeti.W1p.value u₀.1)
      (u_opt u_quad : BrokenMortarP1Space mortarDiamondMesh),
      let w1 := w1InfGamma mortarDiamondMesh u
      let w2 := tangSecondDerivInfGamma mortarDiamondMesh u
      let D_opt := mortarOptD mortarDiamondMesh.h w1 w2
      let D_quad := mortarOptDQuad mortarDiamondMesh.h w1 w2
      let C_I := FiniteElement.maxAngleInterpConst (3 * Real.pi / 4)
      IsWeakPoissonSolution mortarDiamondMesh.openDomain f u₀ ∧
      0 < w1 ∧ 0 < w2 ∧
      0 < D_opt ∧
      IsMortarTFEMSolution mortarDiamondMesh D_opt f u_opt ∧
      brokenH1Error mortarDiamondMesh u u_opt +
          Real.sqrt (D_opt * ∫ s in (0 : ℝ)..mortarDiamondMesh.L,
            mortarErrorJumpParam mortarDiamondMesh u u₀ hu u_opt s ^ 2) ≤
        mortarErrorConst C_I mortarDiamondMesh.L (h2BrokenBulk mortarDiamondMesh u) w1 w2 *
          mortarDiamondMesh.h ∧
      0 < D_quad ∧
      IsMortarTFEMSolution mortarDiamondMesh D_quad f u_quad ∧
      brokenH1Error mortarDiamondMesh u u_quad +
          Real.sqrt (D_quad * (mortarDiamondMesh.h / 2) * ∑ i : Fin mortarDiamondMesh.N,
            mortarErrorJumpAtNode mortarDiamondMesh u u₀ hu u_quad
              (mortarDiamondMesh.intNodeIdx i) ^ 2) ≤
        mortarErrorConstQuad C_I mortarDiamondMesh.L (h2BrokenBulk mortarDiamondMesh u) w1 w2 *
          mortarDiamondMesh.h :=
  mortarDiamond_joint_witness_core mortarDiamondMesh rfl
    mortar_angle_and_diam_bounds.1 mortar_angle_and_diam_bounds.2.1
    mortar_angle_and_diam_bounds.2.2.1 mortar_angle_and_diam_bounds.2.2.2
    mortar_diamondQuarticFun_w1_w2_pos

end StaggeredMortarDiamondWitness
end Papers.arxiv_2411_17564
end

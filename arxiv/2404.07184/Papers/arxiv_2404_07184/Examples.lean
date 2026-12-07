/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoe Cooperband, Allan McRobie, Cameron Millar, and Bernd Schulze, "Homology of Moment Frames",
arXiv:2404.07184 (v1), https://arxiv.org/abs/2404.07184v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_07184.Homology

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worked Frame Examples: Horizontal Beam and Square Box Frame

This module formalizes the horizontal beam and unit square box frame examples in Sections 3 and 5
of Cooperband, McRobie, Millar, and Schulze, *Homology of Moment Frames* (`arXiv:2404.07184v1`):

1. **Plane frame element boundary matrix (`horizontalEdgeFramework`,
   `horizontalEdge_momentBoundary_endpoints`)**: verifies the `3 × 3` force-couple boundary
   matrices of Equation (6) for a horizontal beam along the
   `x`-axis in `ℝ^2`.
2. **Box frame (`boxGraph`, `boxFramework`, `box_homology_dimensions`,
   `boxMomentH1_injective_to_anchored`, `boxShearAnchoredCycle`,
   `box_shear_mechanism_from_anchored`)**: verifies all six cosheaf homology dimensions in
   Figure 3(c) (`dim H_1(F) = 0`, `dim H_0(F) = 4`, `dim H_1(M) = 3`, `dim H_0(M) = 3`,
   `dim H_1(N) = 4`, `dim H_0(N) = 0`), injectivity of `π_* : H_1(M) → H_1(N)`, and the explicit
   anchored-frame self-stress generating the parallelogram shear mechanism.

## Main declarations

* `Papers.arxiv_2404_07184.vec2`, `Papers.arxiv_2404_07184.clockBivector2`,
  `Papers.arxiv_2404_07184.wedge2_vec2_eq_clock`: `ℝ^2` coordinate helpers and clockwise
  bivector basis.
* `Papers.arxiv_2404_07184.horizontalEdgeFramework`,
  `Papers.arxiv_2404_07184.horizontalEdge_momentBoundary_endpoints`: plane frame boundary
  matrix verification (Example 4, Equation (6)).
* `Papers.arxiv_2404_07184.boxGraph`, `Papers.arxiv_2404_07184.boxFramework`,
  `Papers.arxiv_2404_07184.box_homology_dimensions`,
  `Papers.arxiv_2404_07184.boxMomentH1_injective_to_anchored`,
  `Papers.arxiv_2404_07184.boxShearCycleChain`,
  `Papers.arxiv_2404_07184.boxShearAnchoredCycle`,
  `Papers.arxiv_2404_07184.box_shear_mechanism_from_anchored`: unit square box frame homology
  dimensions and parallelogram mechanism (Example 10, Figure 3).

## Source correspondence

* `main2.tex` (`arXiv:2404.07184v1`):
  - Section 3, Example 4, Equation (6):
    `horizontalEdgeFramework`, `horizontalEdge_momentBoundary_endpoints`.
  - Section 5, Example 10, Figure 3:
    `boxGraph`, `boxFramework`, `box_homology_dimensions`, `boxMomentH1_injective_to_anchored`,
    `boxShearAnchoredCycle`, `box_shear_mechanism_from_anchored`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07184

open SimpleGraph PaperLib.SimpleGraph

/-! ### Helper Constructors for `ℝ^2` Coordinates -/

section Helpers

/-- Construct a vector `(x, y) ∈ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp]
theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

@[simp]
theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- The engineering clockwise basis bivector `e_1 ∧ e_0 ∈ ⋀^2 ℝ^2` used in Equation (6). -/
noncomputable def clockBivector2 : Bivector 2 :=
  wedge2 (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)

theorem clockBivector2_ne_zero : clockBivector2 ≠ 0 := by
  intro h0
  apply wedge2_basis_fin_two_ne_zero
  have hswap := wedge2_swap (EuclideanSpace.single (1 : Fin 2) 1)
    (EuclideanSpace.single (0 : Fin 2) 1)
  rw [clockBivector2] at h0
  rw [h0, zero_eq_neg] at hswap
  exact hswap

theorem wedge2_vec2_eq_clock (fx fy lx ly : ℝ) :
    wedge2 (vec2 fx fy) (vec2 lx ly) = (fy * lx - fx * ly) • clockBivector2 := by
  rw [wedge2_fin_two_eq, clockBivector2,
    wedge2_swap (EuclideanSpace.single (1 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1),
    smul_neg, ← neg_smul]
  simp only [vec2_zero, vec2_one]
  congr 1
  ring

end Helpers

/-! ### Example 4 (Equation 6): Horizontal Frame Beam Boundary Matrix -/

section HorizontalBeam

private lemma vec2_eq_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

/-- A single horizontal bar on `K_2` with endpoints `p_0 = (a, 0)` and `p_1 = (-a, 0)` (`a > 0`),
oriented from vertex `1` (`v`) to vertex `0` (`u`). -/
noncomputable def horizontalEdgeFramework (a : ℝ) (ha : 0 < a) :
    BarJointFramework (Fin 2) (⊤ : SimpleGraph (Fin 2)) 2 where
  pos i := if i = 0 then vec2 a 0 else vec2 (-a) 0
  nondegenerate := by
    intro i j hij hpos
    rw [vec2_eq_iff] at hpos
    fin_cases i <;> fin_cases j <;> simp at hij hpos
    · linarith
    · linarith

@[simp]
theorem horizontalEdgeFramework_pos_zero (a : ℝ) (ha : 0 < a) :
    (horizontalEdgeFramework a ha).pos 0 = vec2 a 0 := by rfl

@[simp]
theorem horizontalEdgeFramework_pos_one (a : ℝ) (ha : 0 < a) :
    (horizontalEdgeFramework a ha).pos 1 = vec2 (-a) 0 := by rfl

/-- Orientation directing the single edge of `K_2` from vertex `1` (`v`) towards
vertex `0` (`u`). -/
def horizontalEdgeOrient : (⊤ : SimpleGraph (Fin 2)).EdgeOrientation where
  src _ := 1
  dst _ := 0
  mk_eq e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
      fin_cases x <;> fin_cases y
      · exact (hs rfl).elim
      · exact Sym2.eq_swap
      · rfl
      · exact (hs rfl).elim

/-- **Example 4 (`eq:moment_boundary`)**: for a horizontal bar of half-length `a > 0` oriented
towards `u = 0`, the moment cosheaf boundary of `w_e = (M • clockBivector2, (F_x, F_y))` evaluates
to `(M + a * F_y, F_x, F_y)` at `u = 0` and `-(M - a * F_y, F_x, F_y)` at `v = 1`. -/
theorem horizontalEdge_momentBoundary_endpoints (a : ℝ) (ha : 0 < a) (M fx fy : ℝ) :
    let F := horizontalEdgeFramework a ha
    let w : (momentCosheaf F).Chain1 := fun _ ↦ (M • clockBivector2, vec2 fx fy)
    (momentCosheaf F).boundary horizontalEdgeOrient w 0 =
        ((M + a * fy) • clockBivector2, vec2 fx fy) ∧
      (momentCosheaf F).boundary horizontalEdgeOrient w 1 =
        (-((M - a * fy) • clockBivector2), -vec2 fx fy) := by
  intro F w
  let e : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(1, 0), by decide⟩
  have huniv : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 2)).edgeSet) = {e} := by
    ext x
    rcases x with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
      fin_cases i <;> fin_cases j
      · exact (hs rfl).elim
      · simp [e, Sym2.eq_swap]
      · simp [e]
      · exact (hs rfl).elim
  have hother0 : Sym2.Mem.other (horizontalEdgeOrient.dst_mem e) = 1 := by
    have hmk : s((0 : Fin 2), Sym2.Mem.other (horizontalEdgeOrient.dst_mem e)) = s(0, 1) :=
      (Sym2.other_spec (horizontalEdgeOrient.dst_mem e)).trans Sym2.eq_swap
    exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)
  have hother1 : Sym2.Mem.other (horizontalEdgeOrient.src_mem e) = 0 := by
    have hmk : s((1 : Fin 2), Sym2.Mem.other (horizontalEdgeOrient.src_mem e)) = s(1, 0) :=
      Sym2.other_spec (horizontalEdgeOrient.src_mem e)
    exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)
  constructor
  · rw [CellularCosheaf.boundary_apply, huniv, Finset.sum_singleton]
    have hdst : horizontalEdgeOrient.dst e = 0 := rfl
    rw [← hdst, CellularCosheaf.edgeContribution_dst, momentCosheaf_extendMap_apply, hother0, hdst]
    apply Prod.ext
    · dsimp only [w]
      have hdiff : (1 / 2 : ℝ) • (F.pos 0 - F.pos 1) = vec2 a 0 := by
        ext i; fin_cases i <;> simp [F, horizontalEdgeFramework, vec2]; ring
      rw [hdiff, wedge2_vec2_eq_clock]
      simp only [mul_zero, sub_zero, mul_comm fy a]
      rw [← add_smul]
    · rfl
  · rw [CellularCosheaf.boundary_apply, huniv, Finset.sum_singleton]
    have hsrc : horizontalEdgeOrient.src e = 1 := rfl
    rw [← hsrc, CellularCosheaf.edgeContribution_src, momentCosheaf_extendMap_apply, hother1, hsrc]
    apply Prod.ext
    · dsimp only [Prod.fst_neg, w]
      have hdiff : (1 / 2 : ℝ) • (F.pos 1 - F.pos 0) = vec2 (-a) 0 := by
        ext i; fin_cases i <;> simp [F, horizontalEdgeFramework, vec2]; ring
      rw [hdiff, wedge2_vec2_eq_clock]
      congr 1
      rw [← add_smul]
      congr 1
      ring
    · rfl

end HorizontalBeam

/-! ### Example 10 (Figure 3): 2D Unit Square Box Frame -/

section BoxFrame

private lemma box_vec2_eq_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma box_edgeContribution_dst {V : Type*} {G : SimpleGraph V} {R : Type*} [CommRing R]
    (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) {v : V} (hv : orient.dst e = v) (x : K.edgeStalk e) :
    K.edgeContribution orient e x v =
      K.extendMap e v (hv ▸ orient.dst_mem e) x := by
  subst hv
  exact K.edgeContribution_dst orient e x

private lemma box_edgeContribution_src {V : Type*} {G : SimpleGraph V} {R : Type*} [CommRing R]
    (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) {v : V} (hv : orient.src e = v) (x : K.edgeStalk e) :
    K.edgeContribution orient e x v =
      - K.extendMap e v (hv ▸ orient.src_mem e) x := by
  subst hv
  exact K.edgeContribution_src orient e x

/-- The `4`-cycle graph `C_4` on `Fin 4` (`0 - 1 - 2 - 3 - 0`). -/
@[expose] def boxGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j : Fin 4 ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)

instance : DecidableRel boxGraph.Adj := fun i j ↦ by
  unfold boxGraph SimpleGraph.fromRel
  infer_instance

theorem boxGraph_connected : boxGraph.Connected where
  preconnected i j := by
    have h01 : boxGraph.Adj 0 1 := by decide
    have h12 : boxGraph.Adj 1 2 := by decide
    have h23 : boxGraph.Adj 2 3 := by decide
    have hr0 : ∀ k : Fin 4, boxGraph.Reachable 0 k := by
      intro k
      fin_cases k
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    exact (hr0 i).symm.trans (hr0 j)
  nonempty := ⟨0⟩

theorem card_boxGraph_edgeSet : Fintype.card boxGraph.edgeSet = 4 := by
  decide

private def boxE01 : boxGraph.edgeSet := ⟨s(0, 1), by decide⟩
private def boxE12 : boxGraph.edgeSet := ⟨s(1, 2), by decide⟩
private def boxE23 : boxGraph.edgeSet := ⟨s(2, 3), by decide⟩
private def boxE30 : boxGraph.edgeSet := ⟨s(3, 0), by decide⟩

private lemma boxGraph_univ_edgeSet :
    (Finset.univ : Finset boxGraph.edgeSet) = {boxE01, boxE12, boxE23, boxE30} := by
  ext ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ i j =>
    rw [SimpleGraph.mem_edgeSet] at hs
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hs (by decide)
      | simp [boxE01, boxE12, boxE23, boxE30, Sym2.eq_swap]

private lemma boxEdge_cases (e : boxGraph.edgeSet) :
    e = boxE01 ∨ e = boxE12 ∨ e = boxE23 ∨ e = boxE30 := by
  have hmem : e ∈ (Finset.univ : Finset boxGraph.edgeSet) := Finset.mem_univ e
  rw [boxGraph_univ_edgeSet] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma box_sum_edges {M : Type*} [AddCommMonoid M]
    (f : boxGraph.edgeSet → M) :
    ∑ e : boxGraph.edgeSet, f e = f boxE01 + f boxE12 + f boxE23 + f boxE30 := by
  rw [boxGraph_univ_edgeSet,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- The unit square realization `p_0 = (0,0), p_1 = (1,0), p_2 = (1,1), p_3 = (0,1)` in `ℝ^2`. -/
noncomputable def boxFramework : BarJointFramework (Fin 4) boxGraph 2 where
  pos i := match i with
    | 0 => vec2 0 0
    | 1 => vec2 1 0
    | 2 => vec2 1 1
    | 3 => vec2 0 1
  nondegenerate := by
    intro i j hij hpos
    rw [box_vec2_eq_iff] at hpos
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [vec2_zero, vec2_one] at hpos; linarith)

/-- Canonical cyclic orientation `0 → 1 → 2 → 3 → 0` of `boxGraph`. -/
def boxOrient : boxGraph.EdgeOrientation where
  src e :=
    if s(0, 1) = e.1 then 0
    else if s(1, 2) = e.1 then 1
    else if s(2, 3) = e.1 then 2
    else 3
  dst e :=
    if s(0, 1) = e.1 then 1
    else if s(1, 2) = e.1 then 2
    else if s(2, 3) = e.1 then 3
    else 0
  mk_eq e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeSet] at hs
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hs (by decide)
        | simp [Sym2.eq_swap]

private lemma boxOrient_src_e01 : boxOrient.src boxE01 = 0 := by decide
private lemma boxOrient_src_e12 : boxOrient.src boxE12 = 1 := by decide
private lemma boxOrient_dst_e12 : boxOrient.dst boxE12 = 2 := by decide
private lemma boxOrient_src_e23 : boxOrient.src boxE23 = 2 := by decide
private lemma boxOrient_src_e30 : boxOrient.src boxE30 = 3 := by decide
private lemma boxOrient_dst_e30 : boxOrient.dst boxE30 = 0 := by decide

private lemma boxEdgeDir_e01 : edgeDirection boxFramework boxOrient boxE01 = vec2 1 0 := by
  ext i; fin_cases i <;> simp [boxFramework, boxOrient, boxE01]

private lemma boxEdgeDir_e12 : edgeDirection boxFramework boxOrient boxE12 = vec2 0 1 := by
  ext i; fin_cases i <;> simp [boxFramework, boxOrient, boxE12]

private lemma boxEdgeDir_e23 : edgeDirection boxFramework boxOrient boxE23 = vec2 (-1) 0 := by
  ext i; fin_cases i <;> simp [boxFramework, boxOrient, boxE23]

private lemma boxEdgeDir_e30 : edgeDirection boxFramework boxOrient boxE30 = vec2 0 (-1) := by
  ext i; fin_cases i <;> simp [boxFramework, boxOrient, boxE30]

private lemma boxFramework_forceH1_subsingleton :
    Subsingleton ((forceCosheaf boxFramework boxOrient).H1 boxOrient) := by
  rw [subsingleton_iff]
  intro w₁ w₂
  suffices hzero : ∀ w : (forceCosheaf boxFramework boxOrient).H1 boxOrient, w = 0 by
    rw [hzero w₁, hzero w₂]
  intro w
  ext e
  have hbd := (CellularCosheaf.mem_h1_iff _ _ _).mp w.2
  have h0 := congr_fun hbd 0
  have h2 := congr_fun hbd 2
  rw [CellularCosheaf.boundary_apply, box_sum_edges] at h0 h2
  rw [box_vec2_eq_iff] at h0 h2
  rcases h0 with ⟨h0x, h0y⟩
  rcases h2 with ⟨h2x, h2y⟩
  have h0_12 : (forceCosheaf boxFramework boxOrient).edgeContribution boxOrient
      boxE12 (w.1 boxE12) 0 = 0 :=
    CellularCosheaf.edgeContribution_of_notMem _ _ (by decide) _
  have h0_23 : (forceCosheaf boxFramework boxOrient).edgeContribution boxOrient
      boxE23 (w.1 boxE23) 0 = 0 :=
    CellularCosheaf.edgeContribution_of_notMem _ _ (by decide) _
  have h2_01 : (forceCosheaf boxFramework boxOrient).edgeContribution boxOrient
      boxE01 (w.1 boxE01) 2 = 0 :=
    CellularCosheaf.edgeContribution_of_notMem _ _ (by decide) _
  have h2_30 : (forceCosheaf boxFramework boxOrient).edgeContribution boxOrient
      boxE30 (w.1 boxE30) 2 = 0 :=
    CellularCosheaf.edgeContribution_of_notMem _ _ (by decide) _
  rw [box_edgeContribution_src _ _ boxE01 boxOrient_src_e01,
    box_edgeContribution_dst _ _ boxE30 boxOrient_dst_e30,
    h0_12, h0_23, forceCosheaf_extendMap_apply, forceCosheaf_extendMap_apply,
    boxEdgeDir_e01, boxEdgeDir_e30] at h0x h0y
  rw [box_edgeContribution_dst _ _ boxE12 boxOrient_dst_e12,
    box_edgeContribution_src _ _ boxE23 boxOrient_src_e23,
    h2_01, h2_30, forceCosheaf_extendMap_apply, forceCosheaf_extendMap_apply,
    boxEdgeDir_e12, boxEdgeDir_e23] at h2x h2y
  simp only [Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, vec2_zero, vec2_one] at h0x h0y h2x h2y
  have hw01 : w.1 boxE01 = 0 := by linarith
  have hw30 : w.1 boxE30 = 0 := by linarith
  have hw12 : w.1 boxE12 = 0 := by linarith
  have hw23 : w.1 boxE23 = 0 := by linarith
  rcases boxEdge_cases e with rfl | rfl | rfl | rfl
  · exact hw01
  · exact hw12
  · exact hw23
  · exact hw30

/-- **Example 10 (Figure 3(c))**: exact homology dimensions of `(F, M, N)` over the unit square
box frame (`dim H_1(F) = 0, dim H_0(F) = 4, dim H_1(M) = 3, dim H_0(M) = 3, dim H_1(N) = 4,
dim H_0(N) = 0`). -/
theorem box_homology_dimensions :
    Module.finrank ℝ ((forceCosheaf boxFramework boxOrient).H1 boxOrient) = 0 ∧
      Module.finrank ℝ ((forceCosheaf boxFramework boxOrient).H0 boxOrient) = 4 ∧
      Module.finrank ℝ ((momentCosheaf boxFramework).H1 boxOrient) = 3 ∧
      Module.finrank ℝ ((momentCosheaf boxFramework).H0 boxOrient) = 3 ∧
      Module.finrank ℝ ((anchoredCosheaf boxFramework).H1 boxOrient) = 4 ∧
      Module.finrank ℝ ((anchoredCosheaf boxFramework).H0 boxOrient) = 0 := by
  have _ := boxFramework_forceH1_subsingleton
  have hf1 : Module.finrank ℝ ((forceCosheaf boxFramework boxOrient).H1 boxOrient) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hf0 : Module.finrank ℝ ((forceCosheaf boxFramework boxOrient).H0 boxOrient) = 4 := by
    have heuler := (forceCosheaf boxFramework boxOrient).finrank_chain0_add_finrank_h1 boxOrient
    rw [CellularCosheaf.finrank_chain0, CellularCosheaf.finrank_chain1, hf1, add_zero] at heuler
    have hc0 : ∑ v : Fin 4,
        Module.finrank ℝ ((forceCosheaf boxFramework boxOrient).vertexStalk v) = 8 := by
      simp [finrank_euclideanSpace]
    have hc1 : ∑ e : boxGraph.edgeSet,
        Module.finrank ℝ ((forceCosheaf boxFramework boxOrient).edgeStalk e) = 4 := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_boxGraph_edgeSet,
        Module.finrank_self, mul_one]
    rw [hc0, hc1] at heuler
    omega
  have hm0 : Module.finrank ℝ ((momentCosheaf boxFramework).H0 boxOrient) = 3 := by
    rw [finrank_momentH0_eq boxFramework boxGraph_connected boxOrient]
    decide
  have hm1 : Module.finrank ℝ ((momentCosheaf boxFramework).H1 boxOrient) = 3 := by
    have h := finrank_momentH1_two_eq boxFramework boxGraph_connected boxOrient
    rw [Fintype.card_fin, card_boxGraph_edgeSet] at h
    omega
  have _ := subsingleton_anchoredH0_two_of_connected boxFramework boxGraph_connected
    (by decide) boxOrient
  have hn0 : Module.finrank ℝ ((anchoredCosheaf boxFramework).H0 boxOrient) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hn1 : Module.finrank ℝ ((anchoredCosheaf boxFramework).H1 boxOrient) = 4 := by
    have h := (anchor_frame_stress_count_two boxFramework boxGraph_connected
      (by decide) boxOrient).2
    rw [Fintype.card_fin, card_boxGraph_edgeSet] at h
    omega
  exact ⟨hf1, hf0, hm1, hm0, hn1, hn0⟩

/-- **Example 10 (Figure 3(a))**: since `H_1(F) = 0` on the box frame, `π_* : H_1(M) → H_1(N)` is
injective, so any three basis cycles of `H_1(M)` pass to linearly independent cycles in `H_1(N)`. -/
theorem boxMomentH1_injective_to_anchored :
    Function.Injective ((momentToAnchoredCosheafMap boxFramework).h1Map boxOrient) := by
  have _ := boxFramework_forceH1_subsingleton
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [← (forceMomentAnchoredShortExact boxFramework boxOrient).range_h1Map_eq_ker boxOrient,
    LinearMap.mem_range] at hx
  rcases hx with ⟨z, rfl⟩
  rw [Subsingleton.elim z 0, map_zero]

private lemma boxE01_other_zero (h : (0 : Fin 4) ∈ boxE01.1) :
    Sym2.Mem.other h = 1 := by
  have hmk : s((0 : Fin 4), Sym2.Mem.other h) = s(0, 1) := Sym2.other_spec h
  exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)

private lemma boxE01_other_one (h : (1 : Fin 4) ∈ boxE01.1) :
    Sym2.Mem.other h = 0 := by
  have hmk : s((1 : Fin 4), Sym2.Mem.other h) = s(1, 0) :=
    (Sym2.other_spec h).trans Sym2.eq_swap
  exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)

private lemma boxE23_other_two (h : (2 : Fin 4) ∈ boxE23.1) :
    Sym2.Mem.other h = 3 := by
  have hmk : s((2 : Fin 4), Sym2.Mem.other h) = s(2, 3) := Sym2.other_spec h
  exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)

private lemma boxE23_other_three (h : (3 : Fin 4) ∈ boxE23.1) :
    Sym2.Mem.other h = 2 := by
  have hmk : s((3 : Fin 4), Sym2.Mem.other h) = s(3, 2) :=
    (Sym2.other_spec h).trans Sym2.eq_swap
  exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)

private lemma boxE12_other_one (h : (1 : Fin 4) ∈ boxE12.1) :
    Sym2.Mem.other h = 2 := by
  have hmk : s((1 : Fin 4), Sym2.Mem.other h) = s(1, 2) := Sym2.other_spec h
  exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)

private lemma boxE12_other_two (h : (2 : Fin 4) ∈ boxE12.1) :
    Sym2.Mem.other h = 1 := by
  have hmk : s((2 : Fin 4), Sym2.Mem.other h) = s(2, 1) :=
    (Sym2.other_spec h).trans Sym2.eq_swap
  exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)

private lemma boxE30_other_three (h : (3 : Fin 4) ∈ boxE30.1) :
    Sym2.Mem.other h = 0 := by
  have hmk : s((3 : Fin 4), Sym2.Mem.other h) = s(3, 0) := Sym2.other_spec h
  exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)

private lemma boxE30_other_zero (h : (0 : Fin 4) ∈ boxE30.1) :
    Sym2.Mem.other h = 3 := by
  have hmk : s((0 : Fin 4), Sym2.Mem.other h) = s(0, 3) :=
    (Sym2.other_spec h).trans Sym2.eq_swap
  exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)

private lemma boxOrient_dst_e01 : boxOrient.dst boxE01 = 1 := by decide
private lemma boxOrient_dst_e23 : boxOrient.dst boxE23 = 3 := by decide

/-- The `1`-cochain in `C_1(N)` carrying unit counter-clockwise transverse shear on each of the
four bars of the unit square box frame (`(0, 1)` on `{0, 1}`, `(1, 0)` on `{1, 2}`, `(0, -1)` on
`{2, 3}`, and `(-1, 0)` on `{3, 0}`) with zero mid-span bending moments. -/
noncomputable def boxShearCycleChain : (anchoredCosheaf boxFramework).Chain1 := fun e ↦
  if s(0, 1) = e.1 then (0, Submodule.Quotient.mk (vec2 0 1))
  else if s(1, 2) = e.1 then (0, Submodule.Quotient.mk (vec2 1 0))
  else if s(2, 3) = e.1 then (0, Submodule.Quotient.mk (vec2 0 (-1)))
  else (0, Submodule.Quotient.mk (vec2 (-1) 0))

private lemma boxShearCycleChain_e01 :
    boxShearCycleChain boxE01 = (0, Submodule.Quotient.mk (vec2 0 1)) := by
  dsimp [boxShearCycleChain, boxE01]

private lemma boxShearCycleChain_e12 :
    boxShearCycleChain boxE12 = (0, Submodule.Quotient.mk (vec2 1 0)) := by
  dsimp [boxShearCycleChain, boxE12]

private lemma boxShearCycleChain_e23 :
    boxShearCycleChain boxE23 = (0, Submodule.Quotient.mk (vec2 0 (-1))) := by
  dsimp [boxShearCycleChain, boxE23]

private lemma boxShearCycleChain_e30 :
    boxShearCycleChain boxE30 = (0, Submodule.Quotient.mk (vec2 (-1) 0)) := by
  dsimp [boxShearCycleChain, boxE30]

private lemma smul_sub_vec2 (c x₁ y₁ x₂ y₂ : ℝ) :
    c • (vec2 x₁ y₁ - vec2 x₂ y₂) = vec2 (c * (x₁ - x₂)) (c * (y₁ - y₂)) := by
  ext i; fin_cases i <;> simp [vec2]

/-- The fourth generator of `H_1(N)` over the unit square box frame (Figure 3(b)), carrying unit
transverse shear around the four bars so that corner moments equilibrate while net corner shear
reactions remain. -/
noncomputable def boxShearAnchoredCycle : (anchoredCosheaf boxFramework).H1 boxOrient :=
  ⟨boxShearCycleChain, by
    rw [CellularCosheaf.mem_h1_iff]
    funext v
    fin_cases v
    · change (anchoredCosheaf boxFramework).boundary boxOrient boxShearCycleChain 0 = 0
      rw [CellularCosheaf.boundary_apply, box_sum_edges,
        box_edgeContribution_src _ _ boxE01 boxOrient_src_e01,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        box_edgeContribution_dst _ _ boxE30 boxOrient_dst_e30,
        boxShearCycleChain_e01, boxShearCycleChain_e30,
        anchoredCosheaf_extendMap_apply, anchoredCosheaf_extendMap_apply,
        boxE01_other_zero, boxE30_other_zero]
      dsimp [boxFramework]
      rw [smul_sub_vec2, smul_sub_vec2, wedge2_vec2_eq_clock, wedge2_vec2_eq_clock]
      simp only [zero_add, add_zero, ← neg_smul, ← add_smul]
      convert zero_smul ℝ clockBivector2 using 2
      ring
    · change (anchoredCosheaf boxFramework).boundary boxOrient boxShearCycleChain 1 = 0
      rw [CellularCosheaf.boundary_apply, box_sum_edges,
        box_edgeContribution_dst _ _ boxE01 boxOrient_dst_e01,
        box_edgeContribution_src _ _ boxE12 boxOrient_src_e12,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        boxShearCycleChain_e01, boxShearCycleChain_e12,
        anchoredCosheaf_extendMap_apply, anchoredCosheaf_extendMap_apply,
        boxE01_other_one, boxE12_other_one]
      dsimp [boxFramework]
      rw [smul_sub_vec2, smul_sub_vec2, wedge2_vec2_eq_clock, wedge2_vec2_eq_clock]
      simp only [zero_add, add_zero, ← neg_smul, ← add_smul]
      convert zero_smul ℝ clockBivector2 using 2
      ring
    · change (anchoredCosheaf boxFramework).boundary boxOrient boxShearCycleChain 2 = 0
      rw [CellularCosheaf.boundary_apply, box_sum_edges,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        box_edgeContribution_dst _ _ boxE12 boxOrient_dst_e12,
        box_edgeContribution_src _ _ boxE23 boxOrient_src_e23,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        boxShearCycleChain_e12, boxShearCycleChain_e23,
        anchoredCosheaf_extendMap_apply, anchoredCosheaf_extendMap_apply,
        boxE12_other_two, boxE23_other_two]
      dsimp [boxFramework]
      rw [smul_sub_vec2, smul_sub_vec2, wedge2_vec2_eq_clock, wedge2_vec2_eq_clock]
      simp only [zero_add, add_zero, ← neg_smul, ← add_smul]
      convert zero_smul ℝ clockBivector2 using 2
      ring
    · change (anchoredCosheaf boxFramework).boundary boxOrient boxShearCycleChain 3 = 0
      rw [CellularCosheaf.boundary_apply, box_sum_edges,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        box_edgeContribution_dst _ _ boxE23 boxOrient_dst_e23,
        box_edgeContribution_src _ _ boxE30 boxOrient_src_e30,
        boxShearCycleChain_e23, boxShearCycleChain_e30,
        anchoredCosheaf_extendMap_apply, anchoredCosheaf_extendMap_apply,
        boxE23_other_three, boxE30_other_three]
      dsimp [boxFramework]
      rw [smul_sub_vec2, smul_sub_vec2, wedge2_vec2_eq_clock, wedge2_vec2_eq_clock]
      simp only [zero_add, add_zero, ← neg_smul, ← add_smul]
      convert zero_smul ℝ clockBivector2 using 2
      ring⟩

/-- **Example 10 (Figure 3(b))**: the connecting homomorphism `ϑ : H_1(N) → M(F)` maps
`boxShearAnchoredCycle` to the nonzero parallelogram shear mechanism `(-1, -1), (-1, 1), (1, 1),
(1, -1)` on the unit square frame. -/
theorem box_shear_mechanism_from_anchored :
    let x : (forceCosheaf boxFramework boxOrient).Chain0 := fun v : Fin 4 ↦
      match v with
      | 0 => vec2 (-1) (-1)
      | 1 => vec2 (-1) 1
      | 2 => vec2 1 1
      | 3 => vec2 1 (-1)
    (connectingToMechanism boxFramework boxOrient boxShearAnchoredCycle :
        (forceCosheaf boxFramework boxOrient).H0 boxOrient) =
      Submodule.Quotient.mk x ∧
      (Submodule.Quotient.mk x : (forceCosheaf boxFramework boxOrient).H0 boxOrient) ≠ 0 := by
  intro x
  let y : (momentCosheaf boxFramework).Chain1 := fun e ↦
    if s(0, 1) = e.1 then (0, vec2 0 1)
    else if s(1, 2) = e.1 then (0, vec2 1 0)
    else if s(2, 3) = e.1 then (0, vec2 0 (-1))
    else (0, vec2 (-1) 0)
  have hy01 : y boxE01 = (0, vec2 0 1) := by dsimp [y, boxE01]
  have hy12 : y boxE12 = (0, vec2 1 0) := by dsimp [y, boxE12]
  have hy23 : y boxE23 = (0, vec2 0 (-1)) := by dsimp [y, boxE23]
  have hy30 : y boxE30 = (0, vec2 (-1) 0) := by dsimp [y, boxE30]
  have hy : (momentToAnchoredCosheafMap boxFramework).chain1Map y =
      boxShearAnchoredCycle.1 := by
    funext e
    rw [CellularCosheaf.Hom.chain1Map_apply]
    dsimp [y, boxShearAnchoredCycle, boxShearCycleChain]
    split_ifs <;> rw [momentToAnchoredCosheafMap_onEdge_apply]
  have hx : (forceToMomentCosheafMap boxFramework boxOrient).chain0Map x =
      (momentCosheaf boxFramework).boundary boxOrient y := by
    funext v
    rw [CellularCosheaf.Hom.chain0Map_apply]
    fin_cases v
    · change (forceToMomentCosheafMap boxFramework boxOrient).onVertex 0 (x 0) =
        (momentCosheaf boxFramework).boundary boxOrient y 0
      rw [CellularCosheaf.boundary_apply, box_sum_edges, hy01, hy30,
        box_edgeContribution_src _ _ boxE01 boxOrient_src_e01,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        box_edgeContribution_dst _ _ boxE30 boxOrient_dst_e30,
        momentCosheaf_extendMap_apply, momentCosheaf_extendMap_apply,
        forceToMomentCosheafMap_onVertex_apply, boxE01_other_zero, boxE30_other_zero]
      apply Prod.ext
      · dsimp [boxFramework]
        rw [smul_sub_vec2, smul_sub_vec2, wedge2_vec2_eq_clock, wedge2_vec2_eq_clock]
        module
      · ext i; fin_cases i <;> simp [x, vec2]
    · change (forceToMomentCosheafMap boxFramework boxOrient).onVertex 1 (x 1) =
        (momentCosheaf boxFramework).boundary boxOrient y 1
      rw [CellularCosheaf.boundary_apply, box_sum_edges, hy01, hy12,
        box_edgeContribution_dst _ _ boxE01 boxOrient_dst_e01,
        box_edgeContribution_src _ _ boxE12 boxOrient_src_e12,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        momentCosheaf_extendMap_apply, momentCosheaf_extendMap_apply,
        forceToMomentCosheafMap_onVertex_apply, boxE01_other_one, boxE12_other_one]
      apply Prod.ext
      · dsimp [boxFramework]
        rw [smul_sub_vec2, smul_sub_vec2, wedge2_vec2_eq_clock, wedge2_vec2_eq_clock]
        module
      · ext i; fin_cases i <;> simp [x, vec2]
    · change (forceToMomentCosheafMap boxFramework boxOrient).onVertex 2 (x 2) =
        (momentCosheaf boxFramework).boundary boxOrient y 2
      rw [CellularCosheaf.boundary_apply, box_sum_edges, hy12, hy23,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        box_edgeContribution_dst _ _ boxE12 boxOrient_dst_e12,
        box_edgeContribution_src _ _ boxE23 boxOrient_src_e23,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        momentCosheaf_extendMap_apply, momentCosheaf_extendMap_apply,
        forceToMomentCosheafMap_onVertex_apply, boxE12_other_two, boxE23_other_two]
      apply Prod.ext
      · dsimp [boxFramework]
        rw [smul_sub_vec2, smul_sub_vec2, wedge2_vec2_eq_clock, wedge2_vec2_eq_clock]
        module
      · ext i; fin_cases i <;> simp [x, vec2]
    · change (forceToMomentCosheafMap boxFramework boxOrient).onVertex 3 (x 3) =
        (momentCosheaf boxFramework).boundary boxOrient y 3
      rw [CellularCosheaf.boundary_apply, box_sum_edges, hy23, hy30,
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
        box_edgeContribution_dst _ _ boxE23 boxOrient_dst_e23,
        box_edgeContribution_src _ _ boxE30 boxOrient_src_e30,
        momentCosheaf_extendMap_apply, momentCosheaf_extendMap_apply,
        forceToMomentCosheafMap_onVertex_apply, boxE23_other_three, boxE30_other_three]
      apply Prod.ext
      · dsimp [boxFramework]
        rw [smul_sub_vec2, smul_sub_vec2, wedge2_vec2_eq_clock, wedge2_vec2_eq_clock]
        module
      · ext i; fin_cases i <;> simp [x, vec2]
  refine ⟨by
    rw [coe_connectingToMechanism_apply]
    exact (forceMomentAnchoredShortExact boxFramework boxOrient).connectingHom_apply_of_lift
      boxOrient hy hx, ?_⟩
  intro hzero
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hzero
  rcases hzero with ⟨w, hw⟩
  have h0 := congr_fun hw 0
  have h1 := congr_fun hw 1
  rw [CellularCosheaf.boundary_apply, box_sum_edges,
    box_edgeContribution_src _ _ boxE01 boxOrient_src_e01,
    CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
    CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
    box_edgeContribution_dst _ _ boxE30 boxOrient_dst_e30,
    forceCosheaf_extendMap_apply, forceCosheaf_extendMap_apply,
    boxEdgeDir_e01, boxEdgeDir_e30] at h0
  rw [CellularCosheaf.boundary_apply, box_sum_edges,
    box_edgeContribution_dst _ _ boxE01 boxOrient_dst_e01,
    box_edgeContribution_src _ _ boxE12 boxOrient_src_e12,
    CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
    CellularCosheaf.edgeContribution_of_notMem _ _ (by decide),
    forceCosheaf_extendMap_apply, forceCosheaf_extendMap_apply,
    boxEdgeDir_e01, boxEdgeDir_e12] at h1
  have h0x := congr_arg (fun v ↦ v 0) h0
  have h1x := congr_arg (fun v ↦ v 0) h1
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, x, vec2_zero] at h0x h1x
  linarith

end BoxFrame

end Papers.arxiv_2404_07184

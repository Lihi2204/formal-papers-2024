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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import PaperLib.AlgebraicTopology.Cellular.Cosheaf.Basic
public import PaperLib.AlgebraicTopology.Cellular.Cosheaf.ExactSequence

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exterior Bivectors and Non-Degenerate Bar-Joint Frameworks

This module introduces the geometric definitions for Sections 2–3 of Cooperband, McRobie, Millar,
and Schulze, *Homology of Moment Frames* (`arXiv:2404.07184v1`):

1. **Exterior product space (`Bivector`, `wedge2`)**: models moments and force couples in
   `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin n))` of dimension `n.choose 2`, together with bilinearity,
   skew-symmetry, and explicit `ℝ^2` coordinate expansion.
2. **Non-degenerate bar-joint frameworks (`BarJointFramework`, `edgeDirection`,
   `edgeLineSubmodule`)**: a simple graph `G` with vertex placement
   `pos : V → EuclideanSpace ℝ (Fin n)` satisfying `pos u ≠ pos v` along every edge `{u, v}`,
   together with oriented edge direction vectors and `1`-dimensional bar line subspaces.

## Main declarations

* `Papers.arxiv_2404_07184.Bivector`, `Papers.arxiv_2404_07184.wedge2`: exterior bivector space
  `⋀^2 ℝ^n` and wedge product `x ∧ y`.
* `Papers.arxiv_2404_07184.BarJointFramework`: geometric realization `(G, p)` in `ℝ^n` with
  non-degenerate bar lengths.
* `Papers.arxiv_2404_07184.edgeDirection`, `Papers.arxiv_2404_07184.edgeLineSubmodule`:
  oriented bar direction vector `p(dst e) - p(src e)` and `1`-dimensional bar line subspace
  `e ⊂ ℝ^n`.

## Source correspondence

* `main2.tex` (`arXiv:2404.07184v1`):
  - Section 2 (`Cosheaves and Truss Statics`, Example 2): `BarJointFramework`, `edgeDirection`,
    `edgeLineSubmodule`.
  - Section 3 (`Frame Statics`, exterior product `⋀^2 ℝ^n`): `Bivector`, `wedge2`,
    `finrank_bivector`, `wedge2_fin_two_eq`.

## Compatibility re-exports

Legacy `SimpleGraph.EdgeOrientation` and `SimpleGraph.CellularCosheaf` theorem names are
preserved under `Papers.arxiv_2404_07184.CosheafCompat` delegating to `PaperLib`:
`adj_src_dst`, `src_ne_dst`, `src_mem`, `dst_mem`, `mem_iff`, `dst_eq_of_src_eq`,
`dst_eq_src_of_src_ne`, `src_eq_dst_of_src_ne`, `orientAt_src_of_mem`, `edgeContribution_dst`,
`edgeContribution_src`, `edgeContribution_of_notMem`, `boundary_apply`, `boundary_single`,
`mem_h1_iff`, `finrank_chain0`, `finrank_chain1`, `finrank_chain0_add_finrank_h1`,
`eulerChar_chain_eq_homology`, `chain0Map_apply`, `chain1Map_apply`, `boundary_comp_chain1Map`,
`h0Map_mk`, `h1Map_apply`, `chain0Equiv_apply`, `chain0Map_injective`, `chain1Map_injective`,
`chain1Map_surjective`, `range_chain0Map_eq_ker`, `range_chain1Map_eq_ker`,
`exists_connecting_lift`, `connectingHom_apply_of_lift`, `h1Map_injective`, `range_h1Map_eq_ker`,
`range_h1Map_pi_eq_ker_connectingHom`, `range_connectingHom_eq_ker_h0Map`,
`mem_range_boundary_constantCosheaf_iff`, `finrank_constantCosheafH0`,
`finrank_constantCosheafH1_add`, `finrank_constantCosheafH1_eq_mul_cyclomaticNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07184

open SimpleGraph PaperLib.SimpleGraph

/-! ### Exterior Bivectors on `ℝ^n` -/

section ExteriorBivectors

/-- The exterior square `⋀^2 ℝ^n` modeling moments and force couples in `n`-dimensional Euclidean
space. -/
abbrev Bivector (n : ℕ) : Type :=
  ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin n))

/-- The exterior wedge product `x ∧ y ∈ ⋀^2 ℝ^n` of two vectors `x, y ∈ ℝ^n`. -/
noncomputable def wedge2 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Bivector n :=
  exteriorPower.ιMulti ℝ 2 ![x, y]

theorem wedge2_eq_ιMulti {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 x y = exteriorPower.ιMulti ℝ 2 ![x, y] := by rfl

@[simp]
theorem wedge2_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : wedge2 x x = 0 :=
  (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

theorem wedge2_swap {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 x y = - wedge2 y x := by
  have h := (exteriorPower.ιMulti ℝ 2).map_swap ![y, x] (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (by decide)
  have hvec : ![y, x] ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2) = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec] at h
  exact h

theorem wedge2_add_left {n : ℕ} (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    wedge2 (x₁ + x₂) y = wedge2 x₁ y + wedge2 x₂ y := by
  have h := (exteriorPower.ιMulti ℝ 2).map_update_add ![x₁, y] 0 x₁ x₂
  have h0 : Function.update ![x₁, y] 0 (x₁ + x₂) = ![x₁ + x₂, y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h
  exact h

theorem wedge2_add_right {n : ℕ} (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    wedge2 x (y₁ + y₂) = wedge2 x y₁ + wedge2 x y₂ := by
  have h := (exteriorPower.ιMulti ℝ 2).map_update_add ![x, y₁] 1 y₁ y₂
  have h0 : Function.update ![x, y₁] 1 (y₁ + y₂) = ![x, y₁ + y₂] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y₁] 1 y₁ = ![x, y₁] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y₁] 1 y₂ = ![x, y₂] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h
  exact h

theorem wedge2_smul_left {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 (c • x) y = c • wedge2 x y := by
  have h := (exteriorPower.ιMulti ℝ 2).map_update_smul ![x, y] 0 c x
  have h0 : Function.update ![x, y] 0 (c • x) = ![c • x, y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 0 x = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1] at h
  exact h

theorem wedge2_smul_right {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 x (c • y) = c • wedge2 x y := by
  have h := (exteriorPower.ιMulti ℝ 2).map_update_smul ![x, y] 1 c y
  have h0 : Function.update ![x, y] 1 (c • y) = ![x, c • y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 1 y = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1] at h
  exact h

@[simp]
theorem wedge2_zero_left {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : wedge2 0 y = 0 := by
  simpa using wedge2_smul_left (0 : ℝ) 0 y

@[simp]
theorem wedge2_zero_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : wedge2 x 0 = 0 := by
  simpa using wedge2_smul_right (0 : ℝ) x 0

theorem wedge2_neg_left {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 (-x) y = - wedge2 x y := by
  simpa using wedge2_smul_left (-1 : ℝ) x y

theorem wedge2_neg_right {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 x (-y) = - wedge2 x y := by
  simpa using wedge2_smul_right (-1 : ℝ) x y

theorem wedge2_sub_left {n : ℕ} (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    wedge2 (x₁ - x₂) y = wedge2 x₁ y - wedge2 x₂ y := by
  rw [sub_eq_add_neg, wedge2_add_left, wedge2_neg_left, ← sub_eq_add_neg]

theorem wedge2_sub_right {n : ℕ} (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    wedge2 x (y₁ - y₂) = wedge2 x y₁ - wedge2 x y₂ := by
  rw [sub_eq_add_neg, wedge2_add_right, wedge2_neg_right, ← sub_eq_add_neg]

/-- The dimension of `⋀^2 ℝ^n` is `n.choose 2`. -/
theorem finrank_bivector (n : ℕ) : Module.finrank ℝ (Bivector n) = n.choose 2 := by
  simp

/-- In `ℝ^2`, `x ∧ y = (x_0 y_1 - x_1 y_0) • (e_0 ∧ e_1)`. -/
theorem wedge2_fin_two_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    wedge2 x y = (x 0 * y 1 - x 1 * y 0) •
      wedge2 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx : x = x 0 • e0 + x 1 • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  have hy : y = y 0 • e0 + y 1 • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  conv_lhs => rw [hx, hy]
  rw [wedge2_add_left, wedge2_add_right, wedge2_add_right,
    wedge2_smul_left, wedge2_smul_right, wedge2_self, smul_zero, smul_zero, zero_add,
    wedge2_smul_left, wedge2_smul_right, smul_smul,
    wedge2_smul_left, wedge2_smul_right, smul_smul, wedge2_swap e1 e0, smul_neg,
    wedge2_smul_left, wedge2_smul_right, wedge2_self, smul_zero, smul_zero, add_zero,
    ← sub_eq_add_neg, ← sub_smul]

/-- The standard basis bivector `e_0 ∧ e_1` in `⋀^2 ℝ^2` is nonzero. -/
theorem wedge2_basis_fin_two_ne_zero :
    wedge2 (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (1 : Fin 2) 1) ≠ 0 := by
  intro h0
  have hall : ∀ w : Bivector 2, w = 0 := by
    intro w
    have hsp : ∀ x y : EuclideanSpace ℝ (Fin 2), wedge2 x y = 0 := by
      intro x y
      rw [wedge2_fin_two_eq, h0, smul_zero]
    have htop : (⊤ : Submodule ℝ (Bivector 2)) ≤ ⊥ := by
      rw [← exteriorPower.ιMulti_span ℝ 2, Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      have hv : v = ![v 0, v 1] := by
        ext i; fin_cases i <;> rfl
      rw [hv]
      exact hsp (v 0) (v 1)
    exact (Submodule.mem_bot ℝ).mp (htop Submodule.mem_top)
  have h1 : Module.finrank ℝ (Bivector 2) = 1 := by simp
  have h0' : Module.finrank ℝ (Bivector 2) = 0 := by
    have : Subsingleton (Bivector 2) := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    exact Module.finrank_zero_of_subsingleton
  omega

end ExteriorBivectors

/-! ### Non-Degenerate Bar-Joint Frameworks in `ℝ^n` -/

section Frameworks

/-- A bar-joint framework `(G, p)` in `ℝ^n` whose edges are realized as straight line segments of
strictly positive length (`pos u ≠ pos v` for every edge `{u, v}`). -/
@[ext]
structure BarJointFramework (V : Type*) (G : SimpleGraph V) (n : ℕ) where
  /-- Geometric realization assigning coordinates in `ℝ^n` to every vertex. -/
  pos : V → EuclideanSpace ℝ (Fin n)
  /-- Non-degeneracy: every edge of `G` connects distinct points in `ℝ^n`. -/
  nondegenerate : ∀ ⦃u v : V⦄, G.Adj u v → pos u ≠ pos v

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- The oriented edge vector `p(dst e) - p(src e) ∈ ℝ^n` along an edge `e`. -/
def edgeDirection (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (e : G.edgeSet) : EuclideanSpace ℝ (Fin n) :=
  F.pos (orient.dst e) - F.pos (orient.src e)

@[simp]
theorem edgeDirection_apply (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (e : G.edgeSet) :
    edgeDirection F orient e = F.pos (orient.dst e) - F.pos (orient.src e) := by rfl

theorem edgeDirection_ne_zero (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (e : G.edgeSet) : edgeDirection F orient e ≠ 0 :=
  sub_ne_zero.mpr (F.nondegenerate (orient.adj_src_dst e)).symm

/-- The `1`-dimensional subspace `e ⊂ ℝ^n` parallel to the bar `e` (independent of orientation). -/
noncomputable def edgeLineSubmodule (F : BarJointFramework V G n) (e : G.edgeSet) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {edgeDirection F G.defaultOrientation e}

theorem edgeLineSubmodule_def (F : BarJointFramework V G n) (e : G.edgeSet) :
    edgeLineSubmodule F e = Submodule.span ℝ {edgeDirection F G.defaultOrientation e} := by rfl

@[simp]
theorem finrank_edgeLineSubmodule (F : BarJointFramework V G n) (e : G.edgeSet) :
    Module.finrank ℝ (edgeLineSubmodule F e) = 1 :=
  finrank_span_singleton (edgeDirection_ne_zero F G.defaultOrientation e)

theorem edgeDirection_mem_edgeLineSubmodule (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) (e : G.edgeSet) :
    edgeDirection F orient e ∈ edgeLineSubmodule F e := by
  let o₀ := G.defaultOrientation
  by_cases hsrc : orient.src e = o₀.src e
  · have hdst : orient.dst e = o₀.dst e := (o₀.dst_eq_of_src_eq hsrc.symm).symm
    have heq : edgeDirection F orient e = edgeDirection F o₀ e := by
      simp [edgeDirection, hsrc, hdst]
    rw [heq]
    exact Submodule.subset_span (Set.mem_singleton _)
  · have hsrc' : orient.src e = o₀.dst e := (o₀.dst_eq_src_of_src_ne (Ne.symm hsrc)).symm
    have hdst' : orient.dst e = o₀.src e := (o₀.src_eq_dst_of_src_ne (Ne.symm hsrc)).symm
    have heq : edgeDirection F orient e = - edgeDirection F o₀ e := by
      simp [edgeDirection, hsrc', hdst', neg_sub]
    rw [heq]
    exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))

theorem sub_mem_edgeLineSubmodule (F : BarJointFramework V G n)
    {e : G.edgeSet} {v : V} (hv : v ∈ e.1) :
    F.pos v - F.pos (Sym2.Mem.other hv) ∈ edgeLineSubmodule F e := by
  let orient := G.orientAt v
  have hsrc : orient.src e = v := orientAt_src_of_mem hv
  have hother : orient.dst e = Sym2.Mem.other hv := by
    have hmk : s(v, orient.dst e) = s(v, Sym2.Mem.other hv) := by
      calc
        s(v, orient.dst e) = s(orient.src e, orient.dst e) := by rw [hsrc]
        _ = e.1 := orient.mk_eq e
        _ = s(v, Sym2.Mem.other hv) := (Sym2.other_spec hv).symm
    exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨_, h2⟩ ↦
      absurd (hsrc.trans h2.symm) (orient.src_ne_dst e)
  have heq : F.pos v - F.pos (Sym2.Mem.other hv) = - edgeDirection F orient e := by
    simp [edgeDirection, hsrc, hother, neg_sub]
  rw [heq]
  exact Submodule.neg_mem _ (edgeDirection_mem_edgeLineSubmodule F orient e)

theorem mem_edgeLineSubmodule_iff (F : BarJointFramework V G n)
    {e : G.edgeSet} {v : V} (hv : v ∈ e.1) (f : EuclideanSpace ℝ (Fin n)) :
    f ∈ edgeLineSubmodule F e ↔
      ∃ t : ℝ, t • (F.pos v - F.pos (Sym2.Mem.other hv)) = f := by
  let d := F.pos v - F.pos (Sym2.Mem.other hv)
  have hd_ne : d ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hadj : G.Adj v (Sym2.Mem.other hv) := by
      rw [← G.mem_edgeSet, Sym2.other_spec hv]
      exact e.2
    exact F.nondegenerate hadj heq
  have hspan : edgeLineSubmodule F e = Submodule.span ℝ {d} := by
    apply le_antisymm
    · conv_lhs => rw [edgeLineSubmodule]
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hmem := sub_mem_edgeLineSubmodule F hv
      rw [edgeLineSubmodule, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hc
        exact hd_ne hc.symm
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨c⁻¹, ?_⟩
      dsimp [d]
      rw [← hc, inv_smul_smul₀ hc0]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact sub_mem_edgeLineSubmodule F hv
  rw [hspan, Submodule.mem_span_singleton]

end Frameworks

section CosheafCompat

namespace CosheafCompat

section EdgeOrientationCompat

variable {V : Type*} {G : SimpleGraph V}

theorem adj_src_dst (orient : G.EdgeOrientation) (e : G.edgeSet) :
    G.Adj (orient.src e) (orient.dst e) :=
  SimpleGraph.EdgeOrientation.adj_src_dst orient e

theorem src_ne_dst (orient : G.EdgeOrientation) (e : G.edgeSet) :
    orient.src e ≠ orient.dst e :=
  SimpleGraph.EdgeOrientation.src_ne_dst orient e

theorem src_mem (orient : G.EdgeOrientation) (e : G.edgeSet) :
    orient.src e ∈ e.1 :=
  SimpleGraph.EdgeOrientation.src_mem orient e

theorem dst_mem (orient : G.EdgeOrientation) (e : G.edgeSet) :
    orient.dst e ∈ e.1 :=
  SimpleGraph.EdgeOrientation.dst_mem orient e

theorem mem_iff (orient : G.EdgeOrientation) {e : G.edgeSet} {v : V} :
    v ∈ e.1 ↔ v = orient.src e ∨ v = orient.dst e :=
  SimpleGraph.EdgeOrientation.mem_iff orient

theorem dst_eq_of_src_eq {o₁ o₂ : G.EdgeOrientation} {e : G.edgeSet}
    (h : o₁.src e = o₂.src e) : o₁.dst e = o₂.dst e :=
  SimpleGraph.EdgeOrientation.dst_eq_of_src_eq h

theorem dst_eq_src_of_src_ne {o₁ o₂ : G.EdgeOrientation} {e : G.edgeSet}
    (h : o₁.src e ≠ o₂.src e) : o₁.dst e = o₂.src e :=
  SimpleGraph.EdgeOrientation.dst_eq_src_of_src_ne h

theorem src_eq_dst_of_src_ne {o₁ o₂ : G.EdgeOrientation} {e : G.edgeSet}
    (h : o₁.src e ≠ o₂.src e) : o₁.src e = o₂.dst e :=
  SimpleGraph.EdgeOrientation.src_eq_dst_of_src_ne h

theorem orientAt_src_of_mem {G : SimpleGraph V} {e : G.edgeSet} {v : V} (hv : v ∈ e.1) :
    (G.orientAt v).src e = v :=
  SimpleGraph.orientAt_src_of_mem hv

end EdgeOrientationCompat

section CellularCosheafCompat

variable {V : Type*} {G : SimpleGraph V} {R : Type*} [CommRing R]

theorem edgeContribution_dst (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x : K.edgeStalk e) :
    K.edgeContribution orient e x (orient.dst e) =
      K.extendMap e (orient.dst e) (orient.dst_mem e) x :=
  CellularCosheaf.edgeContribution_dst K orient e x

theorem edgeContribution_src (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x : K.edgeStalk e) :
    K.edgeContribution orient e x (orient.src e) =
      - K.extendMap e (orient.src e) (orient.src_mem e) x :=
  CellularCosheaf.edgeContribution_src K orient e x

theorem edgeContribution_of_notMem (K : CellularCosheaf G R) (orient : G.EdgeOrientation)
    {e : G.edgeSet} {v : V} (hv : v ∉ e.1) (x : K.edgeStalk e) :
    K.edgeContribution orient e x v = 0 :=
  CellularCosheaf.edgeContribution_of_notMem K orient hv x

theorem boundary_apply [Fintype G.edgeSet] (K : CellularCosheaf G R)
    (orient : G.EdgeOrientation) (w : K.Chain1) (v : V) :
    K.boundary orient w v = ∑ e : G.edgeSet, K.edgeContribution orient e (w e) v :=
  CellularCosheaf.boundary_apply K orient w v

theorem boundary_single [Fintype G.edgeSet] [DecidableEq G.edgeSet] (K : CellularCosheaf G R)
    (orient : G.EdgeOrientation) (e : G.edgeSet) (x : K.edgeStalk e) (v : V) :
    K.boundary orient (Pi.single e x) v = K.edgeContribution orient e x v :=
  CellularCosheaf.boundary_single K orient e x v

theorem mem_h1_iff [Fintype G.edgeSet] (K : CellularCosheaf G R)
    (orient : G.EdgeOrientation) (w : K.Chain1) :
    w ∈ K.H1 orient ↔ K.boundary orient w = 0 :=
  CellularCosheaf.mem_h1_iff K orient w

theorem finrank_chain0 {k : Type*} [Field k] [Fintype V] (K : CellularCosheaf G k)
    [∀ v, FiniteDimensional k (K.vertexStalk v)] :
    Module.finrank k K.Chain0 = ∑ v : V, Module.finrank k (K.vertexStalk v) :=
  CellularCosheaf.finrank_chain0 K

theorem finrank_chain1 {k : Type*} [Field k] [Fintype G.edgeSet] (K : CellularCosheaf G k)
    [∀ e, FiniteDimensional k (K.edgeStalk e)] :
    Module.finrank k K.Chain1 = ∑ e : G.edgeSet, Module.finrank k (K.edgeStalk e) :=
  CellularCosheaf.finrank_chain1 K

theorem finrank_chain0_add_finrank_h1 {k : Type*} [Field k] [Finite V] [Fintype G.edgeSet]
    (K : CellularCosheaf G k) [∀ v, FiniteDimensional k (K.vertexStalk v)]
    [∀ e, FiniteDimensional k (K.edgeStalk e)] (orient : G.EdgeOrientation) :
    Module.finrank k K.Chain0 + Module.finrank k (K.H1 orient) =
      Module.finrank k K.Chain1 + Module.finrank k (K.H0 orient) :=
  CellularCosheaf.finrank_chain0_add_finrank_h1 K orient

theorem eulerChar_chain_eq_homology {k : Type*} [Field k] [Finite V] [Fintype G.edgeSet]
    (K : CellularCosheaf G k) [∀ v, FiniteDimensional k (K.vertexStalk v)]
    [∀ e, FiniteDimensional k (K.edgeStalk e)] (orient : G.EdgeOrientation) :
    (Module.finrank k K.Chain0 : ℤ) - (Module.finrank k K.Chain1 : ℤ) =
      (Module.finrank k (K.H0 orient) : ℤ) - (Module.finrank k (K.H1 orient) : ℤ) :=
  CellularCosheaf.eulerChar_chain_eq_homology K orient

theorem chain0Map_apply {K L : CellularCosheaf G R} (φ : CellularCosheaf.Hom K L)
    (f : K.Chain0) (v : V) :
    φ.chain0Map f v = φ.onVertex v (f v) :=
  CellularCosheaf.Hom.chain0Map_apply φ f v

theorem chain1Map_apply {K L : CellularCosheaf G R} (φ : CellularCosheaf.Hom K L)
    (w : K.Chain1) (e : G.edgeSet) :
    φ.chain1Map w e = φ.onEdge e (w e) :=
  CellularCosheaf.Hom.chain1Map_apply φ w e

theorem boundary_comp_chain1Map [Fintype G.edgeSet] {K L : CellularCosheaf G R}
    (φ : CellularCosheaf.Hom K L) (orient : G.EdgeOrientation) :
    (L.boundary orient).comp φ.chain1Map = φ.chain0Map.comp (K.boundary orient) :=
  CellularCosheaf.Hom.boundary_comp_chain1Map φ orient

theorem h0Map_mk [Fintype G.edgeSet] {K L : CellularCosheaf G R}
    (φ : CellularCosheaf.Hom K L) (orient : G.EdgeOrientation) (f : K.Chain0) :
    φ.h0Map orient (Submodule.Quotient.mk f) = Submodule.Quotient.mk (φ.chain0Map f) :=
  CellularCosheaf.Hom.h0Map_mk φ orient f

theorem h1Map_apply [Fintype G.edgeSet] {K L : CellularCosheaf G R}
    (φ : CellularCosheaf.Hom K L) (orient : G.EdgeOrientation) (w : K.H1 orient) :
    (φ.h1Map orient w : L.Chain1) = φ.chain1Map w.1 :=
  CellularCosheaf.Hom.coe_h1Map_apply φ orient w

theorem chain0Equiv_apply {K L : CellularCosheaf G R} (ψ : CellularCosheaf.Iso K L)
    (f : K.Chain0) (v : V) :
    ψ.chain0Equiv f v = ψ.vertexEquiv v (f v) :=
  CellularCosheaf.Iso.chain0Equiv_apply ψ f v

section ShortExactCompat

variable {K L M : CellularCosheaf G R} {φ : CellularCosheaf.Hom K L} {π : CellularCosheaf.Hom L M}

theorem chain0Map_injective (hse : CellularCosheaf.IsShortExact φ π) :
    Function.Injective φ.chain0Map :=
  CellularCosheaf.IsShortExact.chain0Map_injective hse

theorem chain1Map_injective (hse : CellularCosheaf.IsShortExact φ π) :
    Function.Injective φ.chain1Map :=
  CellularCosheaf.IsShortExact.chain1Map_injective hse

theorem chain1Map_surjective (hse : CellularCosheaf.IsShortExact φ π) :
    Function.Surjective π.chain1Map :=
  CellularCosheaf.IsShortExact.chain1Map_surjective hse

theorem range_chain0Map_eq_ker (hse : CellularCosheaf.IsShortExact φ π) :
    LinearMap.range φ.chain0Map = LinearMap.ker π.chain0Map :=
  CellularCosheaf.IsShortExact.range_chain0Map_eq_ker hse

theorem range_chain1Map_eq_ker (hse : CellularCosheaf.IsShortExact φ π) :
    LinearMap.range φ.chain1Map = LinearMap.ker π.chain1Map :=
  CellularCosheaf.IsShortExact.range_chain1Map_eq_ker hse

theorem exists_connecting_lift [Fintype G.edgeSet] (hse : CellularCosheaf.IsShortExact φ π)
    (orient : G.EdgeOrientation) (z : M.H1 orient) :
    ∃ (y : L.Chain1) (x : K.Chain0),
      π.chain1Map y = z.1 ∧ φ.chain0Map x = L.boundary orient y := by
  rcases CellularCosheaf.IsShortExact.exists_lift_boundary hse orient z with ⟨x, y, hy, hx⟩
  exact ⟨y, x, hy, hx⟩

theorem connectingHom_apply_of_lift [Fintype G.edgeSet] (hse : CellularCosheaf.IsShortExact φ π)
    (orient : G.EdgeOrientation) {z : M.H1 orient} {y : L.Chain1} {x : K.Chain0}
    (hy : π.chain1Map y = z.1) (hx : φ.chain0Map x = L.boundary orient y) :
    hse.connectingHom orient z = Submodule.Quotient.mk x :=
  CellularCosheaf.IsShortExact.connectingHom_apply_of_lift hse orient hy hx

theorem h1Map_injective [Fintype G.edgeSet] (hse : CellularCosheaf.IsShortExact φ π)
    (orient : G.EdgeOrientation) : Function.Injective (φ.h1Map orient) :=
  CellularCosheaf.IsShortExact.h1Map_injective hse orient

theorem range_h1Map_eq_ker [Fintype G.edgeSet] (hse : CellularCosheaf.IsShortExact φ π)
    (orient : G.EdgeOrientation) :
    LinearMap.range (φ.h1Map orient) = LinearMap.ker (π.h1Map orient) :=
  CellularCosheaf.IsShortExact.range_h1Map_eq_ker hse orient

theorem range_h1Map_pi_eq_ker_connectingHom [Fintype G.edgeSet]
    (hse : CellularCosheaf.IsShortExact φ π) (orient : G.EdgeOrientation) :
    LinearMap.range (π.h1Map orient) = LinearMap.ker (hse.connectingHom orient) :=
  CellularCosheaf.IsShortExact.range_h1Map_pi_eq_ker_connectingHom hse orient

theorem range_connectingHom_eq_ker_h0Map [Fintype G.edgeSet]
    (hse : CellularCosheaf.IsShortExact φ π) (orient : G.EdgeOrientation) :
    LinearMap.range (hse.connectingHom orient) = LinearMap.ker (φ.h0Map orient) :=
  CellularCosheaf.IsShortExact.range_connectingHom_eq_ker_h0Map hse orient

end ShortExactCompat

end CellularCosheafCompat

section ConstantCosheafCompat

variable {V : Type*}

theorem mem_range_boundary_constantCosheaf_iff {G : SimpleGraph V} {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Fintype V] [Fintype G.edgeSet]
    (hconn : G.Connected) (orient : G.EdgeOrientation)
    (f : (constantCosheaf G R M).Chain0) :
    f ∈ LinearMap.range ((constantCosheaf G R M).boundary orient) ↔ ∑ v : V, f v = 0 :=
  PaperLib.SimpleGraph.mem_range_boundary_constantCosheaf_iff hconn orient f

theorem finrank_constantCosheafH0 {G : SimpleGraph V} {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M] [Finite V] [Fintype G.edgeSet]
    (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank k ((constantCosheaf G k M).H0 orient) = Module.finrank k M :=
  PaperLib.SimpleGraph.finrank_constantCosheafH0 hconn orient

theorem finrank_constantCosheafH1_add {G : SimpleGraph V} {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [Fintype V] [Fintype G.edgeSet]
    (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank k ((constantCosheaf G k M).H1 orient) +
        Module.finrank k M * Fintype.card V =
      Module.finrank k M * (Fintype.card G.edgeSet + 1) :=
  PaperLib.SimpleGraph.finrank_constantCosheafH1_add hconn orient

theorem finrank_constantCosheafH1_eq_mul_cyclomaticNumber {G : SimpleGraph V} {k : Type*}
    [Field k] {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [Fintype V] [Fintype G.edgeSet]
    (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank k ((constantCosheaf G k M).H1 orient) =
      Module.finrank k M * G.cyclomaticNumber :=
  PaperLib.SimpleGraph.finrank_constantCosheafH1_eq_mul_cyclomaticNumber hconn orient

end ConstantCosheafCompat

end CosheafCompat

end CosheafCompat

end Papers.arxiv_2404_07184

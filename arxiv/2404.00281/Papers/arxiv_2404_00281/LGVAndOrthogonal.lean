/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Combinatorics.Network.GesselViennot
public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet

import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Lindström–Gessel–Viennot Lemma, Brownian Kernel, and Andréief Identity

Formalization of the first half of Section 2 of Zong-Jun Yao and Shi-Hao Li,
*Non-intersecting path explanation for block Pfaffians and applications into skew-orthogonal
polynomials* (`arXiv:2404.00281v1`, `stembridge_Mar29.tex`),
covering:

1. **The Lindström–Gessel–Viennot (LGV) Lemma**:
   $D$-compatibility (`Digraph.IsDCompatible`) for ordered vertex tuples in a digraph,
   reduction to `_root_.Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_id` yielding
   `Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_of_isDCompatible`, and
   positive/negative witnesses on a `Fin 4` grid digraph with positive edge weights.
2. **Non-intersecting Brownian motion and Andréief's identity**:
   `NonIntersectingWalks.brownianKernel a x t := ProbabilityTheory.brownianHeatKernel t (x - a)`,
   the Chapman–Kolmogorov semigroup integral, Andréief's identity on $\mathbb{R}^N$ and on the
   ordered Weyl chamber `NonIntersectingWalks.orderedChamber`, and the Brownian-kernel
   specialization.

Biorthogonal functions and confluent mixed multiple orthogonal polynomials are formalized in
`Papers.arxiv_2404_00281.BiorthogonalMixedOrtho`; discrete-time vicious random walkers and
unit-circle OPUC are formalized in
`Papers.arxiv_2404_00281.ViciousWalkersOPUC` and `Papers.arxiv_2404_00281.UnitCircleOPUC`.

## Main declarations

* `Digraph.IsDCompatible`, `Digraph.isDCompatible_def`, `Digraph.isDCompatible_iff`,
  `Digraph.isDCompatible_of_preorder`,
  `Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_of_isDCompatible`,
  `Digraph.exists_fin_four_isDCompatible_pos_weights_lgv`
* `NonIntersectingWalks.brownianKernel`, `NonIntersectingWalks.brownianKernel_def`,
  `NonIntersectingWalks.brownianKernel_eq_of_pos`, `NonIntersectingWalks.brownianKernel_symm`,
  `NonIntersectingWalks.brownianKernel_pos`, `NonIntersectingWalks.brownianKernel_nonneg`,
  `NonIntersectingWalks.continuous_brownianKernel`,
  `NonIntersectingWalks.measurable_brownianKernel`,
  `NonIntersectingWalks.continuous_brownianKernel_left`,
  `NonIntersectingWalks.integrable_brownianKernel`,
  `NonIntersectingWalks.integral_brownianKernel`,
  `NonIntersectingWalks.integrable_pow_mul_brownianKernel`,
  `NonIntersectingWalks.integrable_pow_mul_brownianKernel_mul_brownianKernel`,
  `NonIntersectingWalks.integral_brownianKernel_mul_brownianKernel`
* `NonIntersectingWalks.orderedChamber`, `NonIntersectingWalks.orderedChamber_def`,
  `NonIntersectingWalks.mem_orderedChamber_iff`, `NonIntersectingWalks.integral_det_mul_det`,
  `NonIntersectingWalks.setIntegral_orderedChamber_det_mul_det`,
  `NonIntersectingWalks.integral_orderedChamber_det_mul_det`

## Source correspondence

From `stembridge_Mar29.tex` Section 2:
* Lines 148–185: `Digraph.IsDCompatible`,
  `Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_of_isDCompatible`,
  `Digraph.exists_fin_four_isDCompatible_pos_weights_lgv`.
* Lines 190–206: `NonIntersectingWalks.brownianKernel`,
  `NonIntersectingWalks.integral_brownianKernel_mul_brownianKernel`,
  `NonIntersectingWalks.orderedChamber`,
  `NonIntersectingWalks.setIntegral_orderedChamber_det_mul_det`,
  `NonIntersectingWalks.integral_orderedChamber_det_mul_det`.

## Formalization Notes

None for the definitions and theorems in this module (see
`Papers.arxiv_2404_00281.BiorthogonalMixedOrtho` for Section 2 confluent mixed orthogonality
errata).
-/

@[expose] public section

namespace Papers.arxiv_2404_00281

open scoped BigOperators Matrix ComplexConjugate Real

/-! ### 1. D-Compatibility and the Lindström–Gessel–Viennot Lemma -/

namespace Digraph

open TauCeti

section DCompatible

variable {V : Type*}

/-- Two ordered vertex tuples `u, v : Fin r → V` in a digraph `D` are **`D`-compatible**
if for all indices `i < i'` and `j' < j` (representing `u_i < u_{i'}` and `v_j > v_{j'}`),
every directed walk from `u i` to `v j` shares at least one vertex with every directed walk
from `u i'` to `v j'`. -/
def IsDCompatible (D : _root_.Digraph V) {r : ℕ} (u v : Fin r → V) : Prop :=
  ∀ ⦃i i' j j' : Fin r⦄, i < i' → j' < j →
    ∀ (p : ArrowWalk D.AdjHom (u i) (v j)) (q : ArrowWalk D.AdjHom (u i') (v j')),
      ¬ AreVertexDisjoint p q

/-- Definitional unfolding of `Digraph.IsDCompatible`. -/
theorem isDCompatible_def (D : _root_.Digraph V) {r : ℕ} (u v : Fin r → V) :
    IsDCompatible D u v =
      (∀ ⦃i i' j j' : Fin r⦄, i < i' → j' < j →
        ∀ (p : ArrowWalk D.AdjHom (u i) (v j)) (q : ArrowWalk D.AdjHom (u i') (v j')),
          ¬ AreVertexDisjoint p q) := rfl

/-- Characterization of `Digraph.IsDCompatible`. -/
@[simp, grind =]
theorem isDCompatible_iff (D : _root_.Digraph V) {r : ℕ} {u v : Fin r → V} :
    IsDCompatible D u v ↔
      ∀ ⦃i i' j j' : Fin r⦄, i < i' → j' < j →
        ∀ (p : ArrowWalk D.AdjHom (u i) (v j)) (q : ArrowWalk D.AdjHom (u i') (v j')),
          ¬ AreVertexDisjoint p q := Iff.rfl

/-- An order-based reformulation of `Digraph.IsDCompatible` when `[Preorder V]` is available and
`u` and `v` are strictly increasing tuples. -/
theorem isDCompatible_of_preorder [Preorder V] (D : _root_.Digraph V) {r : ℕ} {u v : Fin r → V}
    (hu : StrictMono u) (hv : StrictMono v)
    (hcross : ∀ ⦃i i' j j' : Fin r⦄, u i < u i' → v j' < v j →
      ∀ (p : ArrowWalk D.AdjHom (u i) (v j)) (q : ArrowWalk D.AdjHom (u i') (v j')),
        ¬ AreVertexDisjoint p q) :
    IsDCompatible D u v :=
  fun _ _ _ _ hii' hj'j p q ↦ hcross (hu hii') (hv hj'j) p q

private lemma exists_inversion_of_perm_ne_one {r : ℕ} {σ : Equiv.Perm (Fin r)} (hσ : σ ≠ 1) :
    ∃ i i' : Fin r, i < i' ∧ σ i' < σ i := by
  classical
  have hex : ∃ x : Fin r, σ x ≠ x := by
    by_contra! h
    exact hσ (Equiv.Perm.ext h)
  let i : Fin r := Fin.find (fun x : Fin r ↦ σ x ≠ x) hex
  have hi : σ i ≠ i := Fin.find_spec hex
  have hmin : ∀ m < i, σ m = m := fun m hm ↦ not_not.mp (Fin.find_min hex hm)
  have hlt_σi : i < σ i := lt_of_le_of_ne (by
    by_contra! hlt
    exact hi (σ.injective (hmin (σ i) hlt))) hi.symm
  refine ⟨i, σ.symm i, ?_, by simpa using hlt_σi⟩
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hi (by simpa [heq] using σ.apply_symm_apply i)
  · exact (ne_of_lt hlt) ((σ.apply_symm_apply i).symm.trans (hmin (σ.symm i) hlt)).symm

/-- **Lindström–Gessel–Viennot Lemma under `D`-compatibility**: if `D` is a finite acyclic
digraph and `u` is `D`-compatible with `v`, then the determinant of the total path weight matrix
`Matrix.of (fun i j ↦ totalPathWeight hD w (u i) (v j))` equals the sum of path-tuple weights
over all non-intersecting `r`-tuples of paths from `u i` to `v i`. -/
theorem IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_of_isDCompatible
    [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {r : ℕ} {u v : Fin r → V} (hcomp : IsDCompatible D u v) :
    (Matrix.of fun i j : Fin r ↦
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u i) (v j)).det =
      ∑ P ∈ nonIntersectingFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) u v 1,
        pathTupleWeight w P := by
  refine hD.det_totalPathWeight_eq_sum_nonIntersecting_id w u v fun σ hσ P hP ↦ ?_
  obtain ⟨i, i', hii', hinv⟩ := exists_inversion_of_perm_ne_one hσ
  exact hcomp hii' hinv (P i) (P i') ((isNonIntersecting_iff.mp hP) hii'.ne)

/-- Concrete positive and negative witnesses on a `Fin 4` acyclic grid digraph with strictly
positive edge weights: `(0, 1)` is `D`-compatible with `(2, 3)` (yielding LGV determinant =
`pathTupleWeight` sum), while `(0, 1)` is not `D`-compatible with `(3, 2)`. -/
theorem exists_fin_four_isDCompatible_pos_weights_lgv :
    ∃ (D : _root_.Digraph (Fin 4)) (hD : D.IsAcyclic) (w : ∀ x y, D.AdjHom x y → ℤ),
      (∀ x y e, 0 < w x y e) ∧
      IsDCompatible D ![0, 1] ![2, 3] ∧
      ¬ IsDCompatible D ![0, 1] ![3, 2] ∧
      (Matrix.of fun i j : Fin 2 ↦
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (![0, 1] i) (![2, 3] j)).det =
        ∑ P ∈ nonIntersectingFinset (D.isAcyclic_iff_quiverIsAcyclic.mp hD) ![0, 1] ![2, 3] 1,
          pathTupleWeight w P := by
  let D : _root_.Digraph (Fin 4) := ⟨fun x y ↦
    (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3)⟩
  let _ : _root_.Quiver (Fin 4) := ⟨D.AdjHom⟩
  have hlt : ∀ {x y : Fin 4}, D.Adj x y → x < y := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hlt_trans : ∀ {x y : Fin 4}, Relation.TransGen D.Adj x y → x < y := by
    intro x y hxy
    induction hxy with
    | single h => exact hlt h
    | tail _ h ih => exact ih.trans (hlt h)
  have hD : D.IsAcyclic := fun x hx ↦ lt_irrefl x (hlt_trans hx)
  let w : ∀ x y, D.AdjHom x y → ℤ := fun x y _ ↦ (x.val + 1) * (y.val + 1)
  have hw_pos : ∀ x y e, 0 < w x y e := fun x y _ ↦ by positivity
  have hcomp : IsDCompatible D ![0, 1] ![2, 3] := by
    intro i i' j j' hii' hj'j p q hdisj
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j'
    all_goals try exact absurd hii' (by decide)
    all_goals try exact absurd hj'j (by decide)
    have hp_one : (1 : Fin 4) ∈ p.vertices := by
      cases p with
      | @cons a _ p' e =>
        rcases e.down with ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨rfl, _⟩
        · exact absurd h3 (by decide)
        · exact absurd h3 (by decide)
        · exact absurd h3 (by decide)
        · change (1 : Fin 4) ∈ (ArrowWalk.cons p' e).vertices
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
          exact Or.inl (_root_.Quiver.Path.end_mem_vertices p')
    exact areVertexDisjoint_iff.mp hdisj 1 hp_one (_root_.Quiver.Path.start_mem_vertices q)
  have hnot : ¬ IsDCompatible D ![0, 1] ![3, 2] := by
    intro h
    let p02 : ArrowWalk D.AdjHom (![0, 1] 0) (![3, 2] 1) :=
      (ArrowWalk.nil 0).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    let q13 : ArrowWalk D.AdjHom (![0, 1] 1) (![3, 2] 0) :=
      (ArrowWalk.nil 1).cons ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    apply h (i := 0) (i' := 1) (j := 1) (j' := 0) (by decide) (by decide) p02 q13
    rw [areVertexDisjoint_iff]
    intro v hv1 hv2
    change v ∈ [0, 2] at hv1
    change v ∈ [1, 3] at hv2
    fin_cases v <;> simp_all
  refine ⟨D, hD, w, hw_pos, hcomp, hnot, ?_⟩
  exact IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_of_isDCompatible hD w hcomp

end DCompatible

end Digraph

/-! ### 2. Brownian Motion Transition Kernel and Andréief Identity -/

namespace NonIntersectingWalks

open MeasureTheory Real

section BrownianKernel

/-- Standard 1D Brownian motion transition density `p(a, x; t) = (2πt)^(-1/2) exp(-(x-a)^2/(2t))`,
defined via `ProbabilityTheory.brownianHeatKernel t (x - a)`. -/
noncomputable def brownianKernel (a x t : ℝ) : ℝ :=
  ProbabilityTheory.brownianHeatKernel t (x - a)

/-- Definitional expansion of `brownianKernel`. -/
theorem brownianKernel_def (a x t : ℝ) :
    brownianKernel a x t = ProbabilityTheory.brownianHeatKernel t (x - a) := rfl

/-- Closed-form expression of `brownianKernel a x t` for `0 < t`. -/
theorem brownianKernel_eq_of_pos (a x : ℝ) {t : ℝ} (ht : 0 < t) :
    brownianKernel a x t =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - a) ^ 2 / (2 * t)) :=
  ProbabilityTheory.brownianHeatKernel_eq_of_pos ht (x - a)

/-- Spatial symmetry `brownianKernel a b t = brownianKernel b a t`. -/
theorem brownianKernel_symm (a b t : ℝ) :
    brownianKernel a b t = brownianKernel b a t := by
  rw [brownianKernel_def, brownianKernel_def, ← neg_sub a b,
    ProbabilityTheory.brownianHeatKernel_neg]

/-- Strict positivity of `brownianKernel a x t` for `0 < t`. -/
theorem brownianKernel_pos (a x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < brownianKernel a x t :=
  ProbabilityTheory.brownianHeatKernel_pos ht (x - a)

/-- Nonnegativity of `brownianKernel a x t`. -/
theorem brownianKernel_nonneg (a x t : ℝ) : 0 ≤ brownianKernel a x t :=
  ProbabilityTheory.brownianHeatKernel_nonneg t (x - a)

/-- Continuity of `x ↦ brownianKernel a x t`. -/
theorem continuous_brownianKernel (a t : ℝ) : Continuous (fun x : ℝ ↦ brownianKernel a x t) :=
  (ProbabilityTheory.contDiff_brownianHeatKernel (k := 0) t).continuous.comp
    (continuous_id.sub continuous_const)

/-- Measurability of `x ↦ brownianKernel a x t`. -/
@[fun_prop]
theorem measurable_brownianKernel (a t : ℝ) : Measurable (fun x : ℝ ↦ brownianKernel a x t) :=
  (continuous_brownianKernel a t).measurable

/-- Continuity of `x ↦ brownianKernel x b t`. -/
theorem continuous_brownianKernel_left (b t : ℝ) :
    Continuous (fun x : ℝ ↦ brownianKernel x b t) := by
  simpa [brownianKernel_symm] using continuous_brownianKernel b t

/-- Integrability of `x ↦ brownianKernel a x t` for `0 < t`. -/
theorem integrable_brownianKernel (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ brownianKernel a x t) := by
  simpa [brownianKernel_def, sub_eq_add_neg] using
    (ProbabilityTheory.integrable_brownianHeatKernel ht).comp_add_right (-a)

/-- Unit integral `∫ x : ℝ, brownianKernel a x t = 1` for `0 < t`. -/
@[simp]
theorem integral_brownianKernel (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, brownianKernel a x t = 1 := by
  simpa [brownianKernel_def, sub_eq_add_neg] using
    (integral_add_right_eq_self (ProbabilityTheory.brownianHeatKernel t) (-a)).trans
      (ProbabilityTheory.integral_brownianHeatKernel ht)

/-- Integrability of `x ↦ x ^ k * brownianKernel a x t` for `0 < t` and `k : ℕ`. -/
theorem integrable_pow_mul_brownianKernel (k : ℕ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ x ^ k * brownianKernel a x t) := by
  have hbase : Integrable (fun u : ℝ ↦ (u + a) ^ k * Real.exp (-(2 * t)⁻¹ * u ^ 2)) := by
    have hexp : (fun u : ℝ ↦ (u + a) ^ k * Real.exp (-(2 * t)⁻¹ * u ^ 2)) =
        fun u ↦ ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℝ) * a ^ (k - j)) * (u ^ j * Real.exp (-(2 * t)⁻¹ * u ^ 2)) := by
      ext u
      rw [add_pow u a k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    exact (integrable_pow_mul_exp_neg_mul_sq j (by positivity : (0 : ℝ) < (2 * t)⁻¹)).const_mul _
  have hshift := hbase.comp_sub_right a
  refine (hshift.const_mul (Real.sqrt (2 * Real.pi * t))⁻¹).congr (Filter.Eventually.of_forall
    fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [brownianKernel_eq_of_pos a x ht, sub_add_cancel, show -(x - a) ^ 2 / (2 * t) =
    -(2 * t)⁻¹ * (x - a) ^ 2 by ring]
  ring

/-- Integrability of `x ↦ x ^ k * brownianKernel a x t * brownianKernel x b s` for
`0 < t`, `0 < s`. -/
theorem integrable_pow_mul_brownianKernel_mul_brownianKernel (k : ℕ) (a b : ℝ) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ x ^ k * brownianKernel a x t * brownianKernel x b s) := by
  have hbnd : ∃ C : ℝ, ∀ x : ℝ, brownianKernel x b s ≤ C :=
    ⟨(Real.sqrt (2 * Real.pi * s))⁻¹, fun x ↦ by
      rw [brownianKernel_def]; exact ProbabilityTheory.brownianHeatKernel_le_of_pos hs (b - x)⟩
  obtain ⟨C, hC⟩ := hbnd
  refine ((integrable_pow_mul_brownianKernel k a ht).norm.const_mul C).mono' ?_ ?_
  · exact ((continuous_pow k |>.mul (continuous_brownianKernel a t)).mul
      (continuous_brownianKernel_left b s)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianKernel_nonneg x b s), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

/-- **Chapman–Kolmogorov semigroup integral** for the 1D Brownian kernel:
`∫ x : ℝ, brownianKernel a x t * brownianKernel x b s = brownianKernel a b (t + s)` for
`0 < t, 0 < s`, proved directly by completing the square in the exponent and `integral_gaussian`.
-/
theorem integral_brownianKernel_mul_brownianKernel (a b : ℝ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∫ x : ℝ, brownianKernel a x t * brownianKernel x b s = brownianKernel a b (t + s) := by
  let α : ℝ := (t + s) / (2 * t * s)
  let c : ℝ := (t * b + s * a) / (t + s)
  have hα : 0 < α := by positivity
  have hts : 0 < t + s := add_pos ht hs
  have hcsq : ∀ x : ℝ, -(x - a) ^ 2 / (2 * t) + -(b - x) ^ 2 / (2 * s) =
      -(b - a) ^ 2 / (2 * (t + s)) - α * (x - c) ^ 2 := fun x ↦ by
    dsimp only [α, c]
    field_simp
    ring
  have hprod : ∀ x : ℝ, brownianKernel a x t * brownianKernel x b s =
      ((Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt (2 * Real.pi * s))⁻¹ *
        Real.exp (-(b - a) ^ 2 / (2 * (t + s)))) * Real.exp (-α * (x - c) ^ 2) := fun x ↦ by
    rw [brownianKernel_eq_of_pos a x ht, brownianKernel_eq_of_pos x b hs,
      mul_mul_mul_comm, ← Real.exp_add, hcsq x, sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  simp_rw [hprod, integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-α * y ^ 2)) c, integral_gaussian α]
  rw [brownianKernel_eq_of_pos a b hts]
  have hsqrt : Real.sqrt (Real.pi / α) =
      Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * s) /
        Real.sqrt (2 * Real.pi * (t + s)) := by
    have hrad : Real.pi / α = (2 * Real.pi * t) * (2 * Real.pi * s) / (2 * Real.pi * (t + s)) := by
      dsimp only [α]
      field_simp
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  rw [hsqrt]
  have h1 : Real.sqrt (2 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : Real.sqrt (2 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : Real.sqrt (2 * Real.pi * (t + s)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

end BrownianKernel

section AndreiefChamber

/-- The ordered Weyl chamber `{x : Fin N → ℝ | ∀ i j : Fin N, i < j → x i < x j}` in `ℝ^N`. -/
def orderedChamber (N : ℕ) : Set (Fin N → ℝ) :=
  {x : Fin N → ℝ | StrictMono x}

/-- Definitional equation for `orderedChamber`. -/
theorem orderedChamber_def (N : ℕ) :
    orderedChamber N = {x : Fin N → ℝ | StrictMono x} := rfl

@[simp, grind =]
theorem mem_orderedChamber_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ orderedChamber N ↔ StrictMono x := Iff.rfl

private lemma measurableSet_orderedChamber (N : ℕ) : MeasurableSet (orderedChamber N) := by
  have heq : orderedChamber N =
      ⋂ p : {p : Fin N × Fin N // p.1 < p.2}, {x : Fin N → ℝ | x p.1.1 < x p.1.2} := by
    ext x
    simp only [mem_orderedChamber_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall,
      Prod.forall]
    exact ⟨fun h i j hij ↦ h hij, fun h i j hij ↦ h i j hij⟩
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ ?_
  exact isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2) |>.measurableSet

private lemma volume_eq_zero_of_coord_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    volume {x : Fin N → ℝ | x i = x j} = 0 := by
  let S : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {x : Fin N → ℝ | x i = x j}
      add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, Pi.add_apply] at hx hy ⊢; linarith
      zero_mem' := rfl
      smul_mem' := fun c _ hx ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx] }
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : (Function.update (0 : Fin N → ℝ) i 1) ∈ S := htop ▸ Submodule.mem_top
    simp [S, hij.symm] at hmem
  exact Measure.addHaar_submodule volume S hne

private lemma pairwiseDisjoint_perm_orderedChamber (N : ℕ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin N))) : Set (Equiv.Perm (Fin N))).PairwiseDisjoint
      fun σ : Equiv.Perm (Fin N) ↦ {x : Fin N → ℝ | StrictMono (fun i ↦ x (σ i))} := by
  intro σ₁ _ σ₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have hrank : ∀ τ : Equiv.Perm (Fin N), StrictMono (fun k ↦ x (τ k)) →
      ∀ k : Fin N, (Finset.univ.filter fun m : Fin N ↦ x m < x (τ k)).card = k.val := by
    intro τ hτ k
    have hfilt : (Finset.univ.filter fun m : Fin N ↦ x m < x (τ k)) =
        (Finset.univ.filter fun a : Fin N ↦ a < k).image τ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hm
        refine ⟨τ.symm m, ?_, τ.apply_symm_apply m⟩
        exact hτ.lt_iff_lt.mp (by simpa using hm)
      · rintro ⟨a, ha, rfl⟩
        exact hτ ha
    rw [hfilt, Finset.card_image_of_injective _ τ.injective]
    have hcard : (Finset.univ.filter fun a : Fin N ↦ a < k) = Finset.Iio k := by
      ext a; simp
    rw [hcard, Fin.card_Iio]
  have hcard_lt : ∀ a b : Fin N, x a < x b →
      (Finset.univ.filter fun m ↦ x m < x a).card <
        (Finset.univ.filter fun m ↦ x m < x b).card := by
    intro a b hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, by simp [hab], by simp⟩
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact hm.trans hab
  have hr₁ := hrank σ₁ hx₁ i
  have hr₂ := hrank σ₂ hx₂ i
  have hinj : Function.Injective x := fun a b hab ↦ by
    have := hx₁.injective (by simpa using hab : (fun k ↦ x (σ₁ k)) (σ₁.symm a) =
      (fun k ↦ x (σ₁ k)) (σ₁.symm b))
    simpa using σ₁.symm.injective this
  rcases lt_trichotomy (x (σ₁ i)) (x (σ₂ i)) with hlt | heq | hgt
  · have hclt := hcard_lt _ _ hlt; omega
  · exact congrArg Fin.val (hinj heq)
  · have hclt := hcard_lt _ _ hgt; omega

/-- **Andréief identity on $\mathbb{R}^N$** (full-space form):
for integrable functions `f i` and `g j` (`i, j : Fin N`) such that every product
`x ↦ f i x * g j x` is integrable,
`∫ x : Fin N → ℝ, (Matrix.of fun i j ↦ f i (x j)).det * (Matrix.of fun i j ↦ g i (x j)).det =`
`(N! : ℝ) * (Matrix.of fun i j ↦ ∫ t, f i t * g j t).det`. -/
theorem integral_det_mul_det {N : ℕ} (f g : Fin N → ℝ → ℝ)
    (hfg : ∀ i j : Fin N, Integrable (fun t : ℝ ↦ f i t * g j t)) :
    ∫ x : Fin N → ℝ,
        (Matrix.of fun i j : Fin N ↦ f i (x j)).det *
          (Matrix.of fun i j : Fin N ↦ g i (x j)).det =
      (Nat.factorial N : ℝ) *
        (Matrix.of fun i j : Fin N ↦ ∫ t : ℝ, f i t * g j t).det := by
  have hint_prod : ∀ σ τ : Equiv.Perm (Fin N),
      Integrable (fun x : Fin N → ℝ ↦ ∏ k : Fin N, f (σ k) (x k) * g (τ k) (x k)) := fun σ τ ↦
    Integrable.fintype_prod (fun k ↦ hfg (σ k) (τ k))
  have hexpand : (fun x : Fin N → ℝ ↦
      (Matrix.of fun i j : Fin N ↦ f i (x j)).det *
        (Matrix.of fun i j : Fin N ↦ g i (x j)).det) =
      fun x : Fin N → ℝ ↦ ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ k : Fin N, f (σ k) (x k) * g (τ k) (x k) := by
    ext x
    rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  rw [hexpand, integral_finsetSum _ fun σ _ ↦
    integrable_finsetSum _ fun τ _ ↦ (hint_prod σ τ).const_mul _]
  simp_rw [integral_finsetSum _ fun τ _ ↦ (hint_prod _ τ).const_mul _, integral_const_mul]
  have hprod_int : ∀ σ τ : Equiv.Perm (Fin N),
      ∫ x : Fin N → ℝ, ∏ k : Fin N, f (σ k) (x k) * g (τ k) (x k) =
        ∏ k : Fin N, ∫ t : ℝ, f (σ k) t * g (τ k) t := fun σ τ ↦
    integral_fintype_prod_volume_eq_prod fun k t ↦ f (σ k) t * g (τ k) t
  simp_rw [hprod_int]
  have hrhs : (Nat.factorial N : ℝ) *
      (Matrix.of fun i j : Fin N ↦ ∫ t : ℝ, f i t * g j t).det =
      ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ k : Fin N, ∫ t : ℝ, f (σ k) t * g (τ k) t := by
    let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j : Fin N ↦ ∫ t : ℝ, f i t * g j t
    have hperm_step : ∀ σ : Equiv.Perm (Fin N),
        M.det = ∑ τ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
            ∏ k : Fin N, M (σ k) (τ k) := fun σ ↦ by
      have hdet : M.det = ∑ rho : Equiv.Perm (Fin N), ((Equiv.Perm.sign rho : ℤ) : ℝ) *
          ∏ k : Fin N, M (σ k) (rho (σ k)) := by
        rw [← Matrix.det_transpose, Matrix.det_apply']
        refine Finset.sum_congr rfl fun rho _ ↦ ?_
        simp only [Matrix.transpose_apply]
        congr 1
        exact (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm
      rw [hdet]
      refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun rho ↦ ?_
      change ((Equiv.Perm.sign rho : ℤ) : ℝ) * ∏ k : Fin N, M (σ k) (rho (σ k)) =
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign (rho * σ) : ℤ) : ℝ)) *
          ∏ k : Fin N, M (σ k) ((rho * σ) k)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, map_mul, Units.val_mul, Int.cast_mul]
      have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
        cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
        | inl h => simp [h]
        | inr h => simp [h]
      have hlhs : ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (((Equiv.Perm.sign rho : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) =
          ((Equiv.Perm.sign rho : ℤ) : ℝ) := by
        rw [mul_left_comm, hsign_sq, mul_one]
      rw [hlhs]
    calc
      (Nat.factorial N : ℝ) * M.det
          = ∑ σ : Equiv.Perm (Fin N), M.det := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
              ∏ k : Fin N, ∫ t : ℝ, f (σ k) t * g (τ k) t := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [hperm_step σ]
            rfl
  exact hrhs.symm

/-- **Andréief identity on the ordered Weyl chamber** `orderedChamber N = {x_1 < ⋯ < x_N}`:
for integrable `f i` and `g j` with integrable products `f i * g j`,
`∫ x in orderedChamber N, det(f i (x j)) * det(g i (x j)) = det(∫ t, f i t * g j t)`. -/
theorem setIntegral_orderedChamber_det_mul_det {N : ℕ} (f g : Fin N → ℝ → ℝ)
    (hfg : ∀ i j : Fin N, Integrable (fun t : ℝ ↦ f i t * g j t)) :
    ∫ x in orderedChamber N,
        (Matrix.of fun i j : Fin N ↦ f i (x j)).det *
          (Matrix.of fun i j : Fin N ↦ g i (x j)).det =
      (Matrix.of fun i j : Fin N ↦ ∫ t : ℝ, f i t * g j t).det := by
  let F : (Fin N → ℝ) → ℝ := fun x ↦
    (Matrix.of fun i j : Fin N ↦ f i (x j)).det *
      (Matrix.of fun i j : Fin N ↦ g i (x j)).det
  have hF_perm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ),
      F (fun j ↦ x (σ j)) = F x := fun σ x ↦ by
    dsimp only [F]
    have h1 : (Matrix.of fun i j : Fin N ↦ f i (x (σ j))).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of fun i j : Fin N ↦ f i (x j)).det := by
      have hm : (Matrix.of fun i j : Fin N ↦ f i (x (σ j))) =
          (Matrix.of fun i j : Fin N ↦ f i (x j)).submatrix id σ := by
        ext i j; rfl
      rw [hm]
      simpa [zsmul_eq_mul] using Matrix.det_permute' σ (Matrix.of fun i j : Fin N ↦ f i (x j))
    have h2 : (Matrix.of fun i j : Fin N ↦ g i (x (σ j))).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of fun i j : Fin N ↦ g i (x j)).det := by
      have hm : (Matrix.of fun i j : Fin N ↦ g i (x (σ j))) =
          (Matrix.of fun i j : Fin N ↦ g i (x j)).submatrix id σ := by
        ext i j; rfl
      rw [hm]
      simpa [zsmul_eq_mul] using Matrix.det_permute' σ (Matrix.of fun i j : Fin N ↦ g i (x j))
    have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [h1, h2]
    linear_combination ((Matrix.of fun i j : Fin N ↦ f i (x j)).det *
      (Matrix.of fun i j : Fin N ↦ g i (x j)).det) * hsign_sq
  have hF_int : Integrable F := by
    have hexpand : F = fun x : Fin N → ℝ ↦ ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ k : Fin N, f (σ k) (x k) * g (τ k) (x k) := by
      ext x
      dsimp only [F]
      rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp only [Matrix.of_apply, Finset.prod_mul_distrib]
      ring
    rw [hexpand]
    exact integrable_finsetSum _ fun σ _ ↦
      integrable_finsetSum _ fun τ _ ↦
        (Integrable.fintype_prod (fun k ↦ hfg (σ k) (τ k))).const_mul _
  let S : Equiv.Perm (Fin N) → Set (Fin N → ℝ) :=
    fun σ ↦ {x : Fin N → ℝ | StrictMono (fun i ↦ x (σ i))}
  have hS_meas : ∀ σ, MeasurableSet (S σ) := fun σ ↦ by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm
    have he_apply : ∀ (x : Fin N → ℝ) (i : Fin N), e x i = x (σ i) := fun x i ↦ by
      change (Equiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm x) i = x (σ i)
      simpa using Equiv.piCongrLeft_apply_apply (P := fun _ : Fin N ↦ ℝ) σ.symm x (σ i)
    have hpre : S σ = e ⁻¹' orderedChamber N := by
      ext x
      simp only [S, Set.mem_preimage, mem_orderedChamber_iff, Set.mem_ofPred_eq]
      have hfun : e x = fun i ↦ x (σ i) := funext (he_apply x)
      rw [hfun]
    rw [hpre]
    exact (measurableSet_orderedChamber N).preimage e.measurable
  have hS_int : ∀ σ : Equiv.Perm (Fin N),
      ∫ x in S σ, F x = ∫ x in orderedChamber N, F x := fun σ ↦ by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm
    have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm
    have he_apply : ∀ (x : Fin N → ℝ) (i : Fin N), e x i = x (σ i) := fun x i ↦ by
      change (Equiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm x) i = x (σ i)
      simpa using Equiv.piCongrLeft_apply_apply (P := fun _ : Fin N ↦ ℝ) σ.symm x (σ i)
    have hmap : S σ = e ⁻¹' orderedChamber N := by
      ext x
      simp only [S, Set.mem_preimage, mem_orderedChamber_iff, Set.mem_ofPred_eq]
      have hfun : e x = fun i ↦ x (σ i) := funext (he_apply x)
      rw [hfun]
    rw [hmap, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding e) F
      (orderedChamber N)]
    refine setIntegral_congr_fun ((measurableSet_orderedChamber N).preimage e.measurable)
      fun x _ ↦ ?_
    have hfun : e x = fun i ↦ x (σ i) := funext (he_apply x)
    rw [hfun, hF_perm]
  have hcompl_null : volume (⋃ σ : Equiv.Perm (Fin N), S σ)ᶜ = 0 := by
    let diag := ⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2}, {x : Fin N → ℝ | x p.1.1 = x p.1.2}
    have hdiag_null : volume diag = 0 :=
      measure_iUnion_null fun p ↦ volume_eq_zero_of_coord_eq p.2
    refine measure_mono_null (fun x hx ↦ ?_) hdiag_null
    rw [Set.mem_compl_iff, Set.mem_iUnion] at hx
    push Not at hx
    by_contra hnot_diag
    simp only [diag, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, Prod.exists, not_exists]
      at hnot_diag
    have hinj : Function.Injective x := fun i j hij ↦ by
      by_contra hne
      exact hnot_diag i j hne hij
    have hmem_ex : ∃ σ : Equiv.Perm (Fin N), x ∈ S σ := by
      let rnk : Fin N → Fin N := fun i ↦
        ⟨(Finset.univ.filter fun m : Fin N ↦ x m < x i).card,
          (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq ↦ by
              have hmem : i ∈ Finset.univ.filter fun m : Fin N ↦ x m < x i := by
                rw [heq]; exact Finset.mem_univ i
              exact lt_irrefl (x i) (Finset.mem_filter.mp hmem).2⟩)).trans_eq
            (by rw [Finset.card_univ, Fintype.card_fin])⟩
      have hrnk_inj : Function.Injective rnk := by
        intro i j hij
        have hcard : (Finset.univ.filter fun m : Fin N ↦ x m < x i).card =
            (Finset.univ.filter fun m : Fin N ↦ x m < x j).card := congrArg Fin.val hij
        have hcard_lt : ∀ a b : Fin N, x a < x b →
            (Finset.univ.filter fun m : Fin N ↦ x m < x a).card <
              (Finset.univ.filter fun m : Fin N ↦ x m < x b).card := fun a b hab ↦ by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨a, by simp [hab], by simp⟩
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact hm.trans hab
        rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
        · have := hcard_lt i j hlt; omega
        · exact hinj heq
        · have := hcard_lt j i hgt; omega
      let τ : Equiv.Perm (Fin N) :=
        Equiv.ofBijective rnk (Finite.injective_iff_bijective.mp hrnk_inj)
      refine ⟨τ.symm, fun i j hij ↦ ?_⟩
      by_contra! hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact hij.ne (τ.symm.injective (hinj heq.symm))
      · have hle_card : (Finset.univ.filter fun m : Fin N ↦ x m < x (τ.symm j)).card <
            (Finset.univ.filter fun m : Fin N ↦ x m < x (τ.symm i)).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨τ.symm j, by simp [hlt], by simp⟩
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact hm.trans hlt
        have hi_eq : (rnk (τ.symm i)).val = i.val := congrArg Fin.val (τ.apply_symm_apply i)
        have hj_eq : (rnk (τ.symm j)).val = j.val := congrArg Fin.val (τ.apply_symm_apply j)
        change (rnk (τ.symm j)).val < (rnk (τ.symm i)).val at hle_card
        have : i.val < j.val := hij
        omega
    obtain ⟨σ, hmem⟩ := hmem_ex
    exact hx σ hmem
  have hS_ae_univ : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), S σ) =ᵐ[volume]
      Set.univ := by
    have huniv : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), S σ) =
        ⋃ σ : Equiv.Perm (Fin N), S σ := by
      ext x; simp
    rw [huniv]
    exact ae_eq_univ.mpr hcompl_null
  have hsum_eq : (Nat.factorial N : ℝ) * (∫ x in orderedChamber N, F x) =
      ∫ x : Fin N → ℝ, F x := by
    calc
      (Nat.factorial N : ℝ) * (∫ x in orderedChamber N, F x)
          = ∑ σ : Equiv.Perm (Fin N), ∫ x in S σ, F x := by
            simp_rw [hS_int]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
      _ = ∫ x in ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), S σ, F x := by
            rw [← integral_biUnion_finset Finset.univ (fun σ _ ↦ hS_meas σ)
              (pairwiseDisjoint_perm_orderedChamber N)
              (fun σ _ ↦ hF_int.integrableOn)]
      _ = ∫ x : Fin N → ℝ, F x := by
            rw [setIntegral_congr_set hS_ae_univ, setIntegral_univ]
  have hfull := integral_det_mul_det f g hfg
  change ∫ x : Fin N → ℝ, F x = _ at hfull
  rw [hfull] at hsum_eq
  have hfact_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by positivity
  exact mul_left_cancel₀ hfact_pos.ne' hsum_eq

/-- Specialization of Andréief's identity on the ordered Weyl chamber to the 1D Brownian
transition kernel:
`∫ x in orderedChamber N, det(p(α_i, x_j; t)) * det(p(x_j, β_k; 2T - t)) = det(p(α_i, β_k; 2T))`. -/
theorem integral_orderedChamber_det_mul_det {N : ℕ} (α β : Fin N → ℝ) {t T : ℝ}
    (ht : 0 < t) (htT : t < 2 * T) :
    ∫ x in orderedChamber N,
        (Matrix.of fun i j : Fin N ↦ brownianKernel (α i) (x j) t).det *
          (Matrix.of fun i j : Fin N ↦ brownianKernel (x j) (β i) (2 * T - t)).det =
      (Matrix.of fun i j : Fin N ↦ brownianKernel (α i) (β j) (2 * T)).det := by
  have h2T : 0 < 2 * T - t := sub_pos.mpr htT
  have h := setIntegral_orderedChamber_det_mul_det
    (fun i x ↦ brownianKernel (α i) x t)
    (fun j x ↦ brownianKernel x (β j) (2 * T - t))
    (fun i j ↦ by
      simpa using integrable_pow_mul_brownianKernel_mul_brownianKernel 0 (α i) (β j) ht h2T)
  refine h.trans ?_
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [integral_brownianKernel_mul_brownianKernel (α i) (β j) ht h2T, add_sub_cancel]

end AndreiefChamber

end NonIntersectingWalks

end Papers.arxiv_2404_00281

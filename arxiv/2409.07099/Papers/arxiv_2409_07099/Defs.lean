/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Hasan Barzegar, "New
   boundes for Sombor index of Graphs", arXiv:2409.07099, https://arxiv.org/abs/2409.07099.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SomborIndex
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.Ratio
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for `arXiv:2409.07099`

Definitions and basic API for *New Boundes for Sombor Index of Graphs* by Maryam Mohammadi and
Hasan Barzegar (`arXiv:2409.07099`), built on canonical shared carriers (`SimpleGraph`,
`SimpleGraph.somborIndex`, `SimpleGraph.reducedSomborIndex`, `SimpleGraph.averageSomborIndex`,
`SimpleGraph.forgottenIndex`, `SimpleGraph.degreeTopologicalIndex`, `SimpleGraph.agWeight`,
`SimpleGraph.geometricArithmeticIndex`, `SimpleGraph.symmetricDivisionDegIndex`,
`EuclideanSpace ℝ (Fin 2)`, and `ProbabilityTheory.{sampleMean,sampleVariance,sampleStdDev}`).

## Main declarations

- **Degree-points and degree-radii (Section 2)**: `dPoint`, `dualDPoint`, `reducedDPoint`,
  `averageDPoint`, `dRadius`, `norm_dPoint_eq_dRadius`, `sum_dRadius_eq_somborIndex`,
  `sqrt_two_le_dRadius`, `dRadius_pos`.
- **Classical means and edge-radius statistics (Sections 3–6)**: `geomMean`, `harmMean`,
  `somborArithMean`, `somborGeomMean`, `somborHarmMean`, `somborVariance`, `somborSqrtVariance`,
  `somborStdDev`, `somborRatio`, together with unfolding, positivity, constant-sequence, and
  index-bridge API lemmas.
-/

public section

open scoped BigOperators Finset
open ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2409_07099

/-! ### Degree-points and degree-radii (Section 2) -/

section DegreePoints

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree-point (d-point) $z = (d(u), d(v)) \in \mathbb{R}^2$ associated with an ordered pair
of vertices `(u, v)` (Section 2, Definition 2.1). -/
noncomputable def dPoint (u v : V) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(G.degree u : ℝ), (G.degree v : ℝ)]

/-- The dual degree-point (dd-point) $(d(v), d(u)) \in \mathbb{R}^2$ (Section 2,
Definition 2.1). -/
noncomputable def dualDPoint (u v : V) : EuclideanSpace ℝ (Fin 2) :=
  dPoint G v u

/-- The shifted degree-point $z' = (d(u) - 1, d(v) - 1) \in \mathbb{R}^2$ for the reduced Sombor
index (Section 2, Remark 2.3). -/
noncomputable def reducedDPoint (u v : V) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((G.degree u : ℝ) - 1), ((G.degree v : ℝ) - 1)]

/-- The shifted degree-point $z'' = (d(u) - \frac{2m}{n}, d(v) - \frac{2m}{n}) \in \mathbb{R}^2$
for the averaged Sombor index (Section 2, Remark 2.3). -/
noncomputable def averageDPoint (u v : V) : EuclideanSpace ℝ (Fin 2) :=
  let avg : ℝ := 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((G.degree u : ℝ) - avg), ((G.degree v : ℝ) - avg)]

/-- The degree-radius (d-radius) $|z| = \sqrt{d(u)^2 + d(v)^2}$ of an unordered edge
$e = \{u, v\} \in E(G)$ (Section 2, Definition 2.2). -/
noncomputable def dRadius (e : G.edgeFinset) : ℝ :=
  Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
    fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e.1

/-- Unfolding formula for `dPoint`. -/
theorem dPoint_def (u v : V) :
    dPoint G u v =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(G.degree u : ℝ), (G.degree v : ℝ)] := by
  rfl

/-- Unfolding formula for `dualDPoint`. -/
theorem dualDPoint_def (u v : V) : dualDPoint G u v = dPoint G v u := by
  rfl

/-- Unfolding formula for `reducedDPoint`. -/
theorem reducedDPoint_def (u v : V) :
    reducedDPoint G u v =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((G.degree u : ℝ) - 1), ((G.degree v : ℝ) - 1)] := by
  rfl

/-- Unfolding formula for `averageDPoint`. -/
theorem averageDPoint_def (u v : V) :
    averageDPoint G u v =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![((G.degree u : ℝ) - 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)),
          ((G.degree v : ℝ) - 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ))] := by
  rfl

/-- Unfolding formula for `dRadius`. -/
theorem dRadius_def (e : G.edgeFinset) :
    dRadius G e = Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
      fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e.1 := by
  rfl

/-- First coordinate of `dPoint`. -/
@[simp]
theorem dPoint_apply_zero (u v : V) : dPoint G u v 0 = (G.degree u : ℝ) := by
  rfl

/-- Second coordinate of `dPoint`. -/
@[simp]
theorem dPoint_apply_one (u v : V) : dPoint G u v 1 = (G.degree v : ℝ) := by
  rfl

/-- First coordinate of `reducedDPoint`. -/
@[simp]
theorem reducedDPoint_apply_zero (u v : V) : reducedDPoint G u v 0 = (G.degree u : ℝ) - 1 := by
  rfl

/-- Second coordinate of `reducedDPoint`. -/
@[simp]
theorem reducedDPoint_apply_one (u v : V) : reducedDPoint G u v 1 = (G.degree v : ℝ) - 1 := by
  rfl

/-- First coordinate of `averageDPoint`. -/
@[simp]
theorem averageDPoint_apply_zero (u v : V) :
    averageDPoint G u v 0 =
      (G.degree u : ℝ) - 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- Second coordinate of `averageDPoint`. -/
@[simp]
theorem averageDPoint_apply_one (u v : V) :
    averageDPoint G u v 1 =
      (G.degree v : ℝ) - 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- Evaluation of `dRadius` on an explicit edge `s(u, v)`. -/
@[simp]
theorem dRadius_mk {u v : V} (h : s(u, v) ∈ G.edgeFinset) :
    dRadius G ⟨s(u, v), h⟩ = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by
  rfl

/-- Euclidean norm of a `Fin 2` vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_euclidean_fin2 (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm of `dPoint G u v`. -/
theorem norm_dPoint (u v : V) :
    ‖dPoint G u v‖ = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by
  rw [norm_euclidean_fin2, dPoint_apply_zero, dPoint_apply_one]

/-- The norm of `dualDPoint G u v` equals the norm of `dPoint G u v`. -/
theorem norm_dualDPoint (u v : V) : ‖dualDPoint G u v‖ = ‖dPoint G u v‖ := by
  rw [dualDPoint_def, norm_dPoint, norm_dPoint, add_comm]

/-- The norm of `dPoint G u v` agrees with `dRadius G e` whenever `s(u, v) = e`. -/
theorem norm_dPoint_eq_dRadius {u v : V} {e : G.edgeFinset} (h : s(u, v) = e.1) :
    ‖dPoint G u v‖ = dRadius G e := by
  cases e with
  | mk e he =>
    subst h
    exact norm_dPoint G u v

/-- Euclidean norm of `reducedDPoint G u v`. -/
theorem norm_reducedDPoint (u v : V) :
    ‖reducedDPoint G u v‖ =
      Real.sqrt (((G.degree u : ℝ) - 1) ^ 2 + ((G.degree v : ℝ) - 1) ^ 2) := by
  rw [norm_euclidean_fin2, reducedDPoint_apply_zero, reducedDPoint_apply_one]

/-- Euclidean norm of `averageDPoint G u v`. -/
theorem norm_averageDPoint (u v : V) :
    ‖averageDPoint G u v‖ =
      Real.sqrt (((G.degree u : ℝ) - 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ^ 2 +
        ((G.degree v : ℝ) - 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ^ 2) := by
  rw [norm_euclidean_fin2, averageDPoint_apply_zero, averageDPoint_apply_one]

/-- Every edge has degree-radius at least $\sqrt{2}$ (since adjacent vertices have degree $\ge 1$).
-/
theorem sqrt_two_le_dRadius (e : G.edgeFinset) : Real.sqrt 2 ≤ dRadius G e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [dRadius_mk]
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : (1 : ℝ) ≤ (G.degree u : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt
        (Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩)
    have hv : (1 : ℝ) ≤ (G.degree v : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt
        (Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩)
    have h2 : (2 : ℝ) ≤ (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := by nlinarith
    exact Real.sqrt_le_sqrt h2

/-- Every edge has strictly positive degree-radius. -/
theorem dRadius_pos (e : G.edgeFinset) : 0 < dRadius G e :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (sqrt_two_le_dRadius G e)

/-- Every edge has nonnegative degree-radius. -/
theorem dRadius_nonneg (e : G.edgeFinset) : 0 ≤ dRadius G e :=
  (dRadius_pos G e).le

/-- The sum of all edge degree-radii equals the canonical Sombor index `G.somborIndex`. -/
theorem sum_dRadius_eq_somborIndex : ∑ e : G.edgeFinset, dRadius G e = G.somborIndex := by
  rw [G.somborIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]
  rw [← Finset.sum_attach (s := G.edgeFinset)]
  rfl

/-- The sum of squared edge degree-radii equals the canonical forgotten index `G.forgottenIndex`. -/
theorem sum_dRadius_sq_eq_forgottenIndex :
    ∑ e : G.edgeFinset, dRadius G e ^ 2 = G.forgottenIndex := by
  rw [G.forgottenIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]
  rw [← Finset.sum_attach (s := G.edgeFinset)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [dRadius_mk]
    simp only [Sym2.lift_mk]
    exact Real.sq_sqrt (by positivity)

/-- Every finite graph with at least one edge has strictly positive Sombor index. -/
theorem somborIndex_pos (hne : G.edgeFinset.Nonempty) : 0 < G.somborIndex := by
  rw [← sum_dRadius_eq_somborIndex]
  have : Nonempty G.edgeFinset := hne.to_subtype
  exact Finset.sum_pos (fun e _ ↦ dRadius_pos G e) Finset.univ_nonempty

end DegreePoints

/-! ### Classical means and edge-radius statistics (Sections 3–6) -/

section Means

variable {ι : Type*} [Fintype ι]

/-- The geometric mean $R_g(x) = \prod_{i} x_i^{1/m}$ of a finite family of reals (Section 3,
Definition 3.1). -/
noncomputable def geomMean (x : ι → ℝ) : ℝ :=
  ∏ i : ι, x i ^ ((Fintype.card ι : ℝ)⁻¹)

/-- The harmonic mean $R_h(x) = m / \sum_{i} x_i^{-1}$ of a finite family of reals (Section 3,
Definition 3.1). -/
noncomputable def harmMean (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) / ∑ i : ι, (x i)⁻¹

/-- Unfolding formula for `geomMean`. -/
theorem geomMean_def (x : ι → ℝ) :
    geomMean x = ∏ i : ι, x i ^ ((Fintype.card ι : ℝ)⁻¹) := by
  rfl

/-- Unfolding formula for `harmMean`. -/
theorem harmMean_def (x : ι → ℝ) :
    harmMean x = (Fintype.card ι : ℝ) / ∑ i : ι, (x i)⁻¹ := by
  rfl

/-- Nonnegativity of `geomMean` for nonnegative inputs. -/
theorem geomMean_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ geomMean x := by
  rw [geomMean_def]
  exact Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _

/-- Positivity of `geomMean` for strictly positive inputs. -/
theorem geomMean_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) : 0 < geomMean x := by
  rw [geomMean_def]
  exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _

/-- Geometric mean of a constant nonnegative sequence on a nonempty index type. -/
theorem geomMean_const [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) :
    geomMean (fun _ : ι ↦ c) = c := by
  rw [geomMean_def, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
    ← Real.rpow_mul hc]
  have hm : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hm, Real.rpow_one]

/-- Geometric mean is invariant under reindexing by an equivalence. -/
theorem geomMean_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) :
    geomMean (x ∘ e) = geomMean x := by
  rw [geomMean_def, geomMean_def, Fintype.card_congr e]
  exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)

/-- Positivity of `harmMean` for strictly positive inputs on a nonempty index type. -/
theorem harmMean_pos [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) : 0 < harmMean x := by
  rw [harmMean_def]
  have hm : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : (0 : ℝ) < ∑ i : ι, (x i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hx i)) Finset.univ_nonempty
  exact div_pos hm hs

/-- Harmonic mean of a constant positive sequence on a nonempty index type. -/
theorem harmMean_const [Nonempty ι] {c : ℝ} (hc : c ≠ 0) :
    harmMean (fun _ : ι ↦ c) = c := by
  rw [harmMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hm, hc]

/-- Harmonic mean is invariant under reindexing by an equivalence. -/
theorem harmMean_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) :
    harmMean (x ∘ e) = harmMean x := by
  rw [harmMean_def, harmMean_def, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

end Means

section GraphStats

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Arithmetic mean $\mu = R_a = \frac{1}{m}\sum_{e \in E(G)} |z_e| = SO(G)/m$ of the edge
degree-radii of `G` (Sections 3 & 5). -/
noncomputable def somborArithMean : ℝ :=
  sampleMean (dRadius G)

/-- Geometric mean $R_g = \prod_{e \in E(G)} |z_e|^{1/m}$ of the edge degree-radii of `G`
(Sections 3–5). -/
noncomputable def somborGeomMean : ℝ :=
  geomMean (dRadius G)

/-- Harmonic mean $R_h = m / \sum_{e \in E(G)} |z_e|^{-1}$ of the edge degree-radii of `G`
(Section 6). -/
noncomputable def somborHarmMean : ℝ :=
  harmMean (dRadius G)

/-- Variance $\sigma^2(z) = \frac{1}{m}\sum_{e \in E(G)} (|z_e| - \mu)^2$ of the edge
degree-radii of `G` (Sections 4–5). -/
noncomputable def somborVariance : ℝ :=
  sampleVariance (dRadius G)

/-- Variance $\sigma^2(z^{1/2}) = \frac{1}{m}\sum_{e \in E(G)} (\sqrt{|z_e|} - \mu_{1/2})^2$
of the square-rooted edge degree-radii of `G` (Section 4, Theorem 4.1). -/
noncomputable def somborSqrtVariance : ℝ :=
  sampleVariance (fun e : G.edgeFinset ↦ Real.sqrt (dRadius G e))

/-- Standard deviation $\sigma = \sqrt{\sigma^2(z)}$ of the edge degree-radii of `G`
(Section 5). -/
noncomputable def somborStdDev : ℝ :=
  sampleStdDev (dRadius G)

/-- The geometric-to-arithmetic ratio $r_m(z) = \frac{m R_g}{SO(G)}$ of `G` (Section 5,
Theorem 5.4). -/
noncomputable def somborRatio : ℝ :=
  (#G.edgeFinset : ℝ) * somborGeomMean G / G.somborIndex

/-- Unfolding formula for `somborArithMean`. -/
theorem somborArithMean_def : somborArithMean G = sampleMean (dRadius G) := by
  rfl

/-- Unfolding formula for `somborGeomMean`. -/
theorem somborGeomMean_def : somborGeomMean G = geomMean (dRadius G) := by
  rfl

/-- Unfolding formula for `somborHarmMean`. -/
theorem somborHarmMean_def : somborHarmMean G = harmMean (dRadius G) := by
  rfl

/-- Unfolding formula for `somborVariance`. -/
theorem somborVariance_def : somborVariance G = sampleVariance (dRadius G) := by
  rfl

/-- Unfolding formula for `somborSqrtVariance`. -/
theorem somborSqrtVariance_def :
    somborSqrtVariance G = sampleVariance (fun e : G.edgeFinset ↦ Real.sqrt (dRadius G e)) := by
  rfl

/-- Unfolding formula for `somborStdDev`. -/
theorem somborStdDev_def : somborStdDev G = sampleStdDev (dRadius G) := by
  rfl

/-- Unfolding formula for `somborRatio`. -/
theorem somborRatio_def :
    somborRatio G = (#G.edgeFinset : ℝ) * somborGeomMean G / G.somborIndex := by
  rfl

/-- The arithmetic mean of the edge degree-radii equals $SO(G) / m$. -/
theorem somborArithMean_eq_div :
    somborArithMean G = G.somborIndex / (#G.edgeFinset : ℝ) := by
  rw [somborArithMean_def, sampleMean_def]
  dsimp only
  rw [sum_dRadius_eq_somborIndex, Fintype.card_coe]

/-- Multiplying the arithmetic mean of edge degree-radii by `m` recovers `SO(G)` when `m ≥ 1`. -/
theorem card_mul_somborArithMean (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) * somborArithMean G = G.somborIndex := by
  rw [somborArithMean_eq_div]
  have hm : (#G.edgeFinset : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  field_simp [hm]

/-- Positivity of `somborGeomMean`. -/
theorem somborGeomMean_pos : 0 < somborGeomMean G :=
  geomMean_pos (dRadius_pos G)

/-- Positivity of `somborHarmMean` on a graph with at least one edge. -/
theorem somborHarmMean_pos (hne : G.edgeFinset.Nonempty) : 0 < somborHarmMean G := by
  have : Nonempty G.edgeFinset := hne.to_subtype
  exact harmMean_pos (dRadius_pos G)

/-- Nonnegativity of `somborVariance`. -/
theorem somborVariance_nonneg : 0 ≤ somborVariance G :=
  sampleVariance_nonneg (dRadius G)

/-- Nonnegativity of `somborSqrtVariance`. -/
theorem somborSqrtVariance_nonneg : 0 ≤ somborSqrtVariance G :=
  sampleVariance_nonneg _

/-- Nonnegativity of `somborStdDev`. -/
theorem somborStdDev_nonneg : 0 ≤ somborStdDev G :=
  sampleStdDev_nonneg (dRadius G)

/-- Relation $\sigma^2 = \sigma \cdot \sigma$ for `somborStdDev` and `somborVariance`. -/
theorem somborStdDev_sq : somborStdDev G ^ 2 = somborVariance G :=
  sampleStdDev_sq (dRadius G)

end GraphStats

end Papers.arxiv_2409_07099

end

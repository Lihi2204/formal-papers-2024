module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tod, "Rod Structures and Patching
   Matrices: a review", arXiv:2411.02096, https://arxiv.org/abs/2411.02096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_02096.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# C-Metric, Plebański–Demiański, and Chen–Teo Metrics

This module formalizes Sections 4.7, 4.8, and 4.9 of Paul Tod, *Rod Structures and Patching
Matrices: a review* (`arXiv:2411.02096`):

- **Section 4.7 (C-metric)**: Cubic metric functions `G`, `F`, existence and factorization of
  three real roots `β₁ < β₂ < 0 < β` for `0 < α` and `α² < 4 / 27`, closedness of the rescaled
  Kähler 2-forms `ω_± = dt ∧ dy ± dφ ∧ dx`, Weyl–Papapetrou coordinates, exact node `z`-values
  `μ < ν < 0 < ξ`, Möbius reduction and patching function (66), node-passing chain around all
  three nodes recovering `P_+⁻¹` on the bottom rod, and conicality impossibility (`§4.7.1`).
- **Section 4.8 (Plebański–Demiański)**: Quartic metric functions (68), Riemannian Gram
  matrix (67) and determinant (69), Weyl–Papapetrou axial coordinate (70), Möbius
  reductions and exact derivatives along the rods, node `z`-values, twist potential (71)–(72)
  satisfying the `(p, q)` twist PDEs, and rod kernel vectors.
- **Section 4.9 (Chen–Teo)**: Quartic metric functions (75)–(79), Gram matrix (74) and
  determinant (80), Möbius reductions of `z` on the top and bottom rods, node `z`-values with
  `z₃ > z₁`, and twist potential (81) satisfying the `(x, y)` twist PDEs.

All results are proved under standard Lean axioms with zero `sorry`.
-/

namespace Papers.arxiv_2411_02096

noncomputable section

public section

open Matrix

/-! ### Section 4.7: C-Metric -/

/-- Cubic metric function `G(x) = 1 - x² - α x³` of the Riemannian C-metric (Section 4.7). -/
def cMetricG (α x : ℝ) : ℝ :=
  1 - x ^ 2 - α * x ^ 3

theorem cMetricG_def (α x : ℝ) :
    cMetricG α x = 1 - x ^ 2 - α * x ^ 3 := by rfl

/-- Cubic metric function `F(y) = -1 + y² - α y³` of the Riemannian C-metric (Section 4.7). -/
def cMetricF (α y : ℝ) : ℝ :=
  -1 + y ^ 2 - α * y ^ 3

theorem cMetricF_def (α y : ℝ) :
    cMetricF α y = -1 + y ^ 2 - α * y ^ 3 := by rfl

/-- Symmetry relation `F(y) = -G(-y)`. -/
theorem cMetricF_eq_neg_cMetricG_neg (α y : ℝ) :
    cMetricF α y = -cMetricG α (-y) := by
  rw [cMetricF_def, cMetricG_def]
  ring

/-- Weyl–Papapetrou radial coordinate `r = √(F(y) G(x)) / (A² (x + y)²)` for the C-metric. -/
def cMetricR (α A x y : ℝ) : ℝ :=
  Real.sqrt (cMetricF α y * cMetricG α x) / (A ^ 2 * (x + y) ^ 2)

theorem cMetricR_def (α A x y : ℝ) :
    cMetricR α A x y = Real.sqrt (cMetricF α y * cMetricG α x) / (A ^ 2 * (x + y) ^ 2) := by rfl

/-- Weyl–Papapetrou axial coordinate `z = (α x y² - α x² y - 2 x y - 2) / (2 A² (x + y)²)`. -/
def cMetricZ (α A x y : ℝ) : ℝ :=
  (α * x * y ^ 2 - α * x ^ 2 * y - 2 * x * y - 2) / (2 * A ^ 2 * (x + y) ^ 2)

theorem cMetricZ_def (α A x y : ℝ) :
    cMetricZ α A x y =
      (α * x * y ^ 2 - α * x ^ 2 * y - 2 * x * y - 2) / (2 * A ^ 2 * (x + y) ^ 2) := by rfl

/-- Whenever `0 < α` and `α² < 4 / 27`, `cMetricG α` has three distinct real roots
`β₁ < β₂ < 0 < β` and factors as `G(x) = -α (x - β) (x - β₁) (x - β₂)`. -/
theorem cMetricG_three_real_roots {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 4 / 27) :
    ∃ β₁ β₂ β : ℝ,
      β₁ < β₂ ∧ β₂ < 0 ∧ 0 < β ∧
      cMetricG α β₁ = 0 ∧ cMetricG α β₂ = 0 ∧ cMetricG α β = 0 ∧
      ∀ x : ℝ, cMetricG α x = -α * (x - β) * (x - β₁) * (x - β₂) := by
  have hcont : Continuous (cMetricG α) := by
    unfold cMetricG
    fun_prop
  let a : ℝ := -(1 / α + 1)
  let b : ℝ := -(2 / (3 * α))
  have hab : a ≤ b := by
    dsimp [a, b]
    have h1 : 2 / (3 * α) < 1 / α := by
      rw [div_lt_div_iff₀ (by positivity) hα]
      linarith
    linarith
  have hb0 : b ≤ 0 := by
    dsimp [b]
    have h1 : 0 < 2 / (3 * α) := by positivity
    linarith
  have hGa : 0 < cMetricG α a := by
    dsimp [a]
    rw [cMetricG_def]
    have h1 : 1 - (-(1 / α + 1)) ^ 2 - α * (-(1 / α + 1)) ^ 3 = 1 + α * (1 / α + 1) ^ 2 := by
      field_simp [hα.ne']
      ring
    rw [h1]
    positivity
  have hGb : cMetricG α b < 0 := by
    dsimp [b]
    rw [cMetricG_def]
    have h1 : 1 - (-(2 / (3 * α))) ^ 2 - α * (-(2 / (3 * α))) ^ 3 =
        (27 * α ^ 2 - 4) / (27 * α ^ 2) := by
      field_simp [hα.ne']
      ring
    rw [h1]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hG0 : cMetricG α 0 = 1 := by norm_num [cMetricG_def]
  have hG1 : cMetricG α 1 < 0 := by
    rw [cMetricG_def]
    linarith
  have h0mem1 : (0 : ℝ) ∈ Set.Icc (cMetricG α b) (cMetricG α a) := ⟨hGb.le, hGa.le⟩
  obtain ⟨β₁, hβ₁I, hβ₁⟩ := intermediate_value_Icc' hab hcont.continuousOn h0mem1
  have h0mem2 : (0 : ℝ) ∈ Set.Icc (cMetricG α b) (cMetricG α 0) := ⟨hGb.le, by linarith⟩
  obtain ⟨β₂, hβ₂I, hβ₂⟩ := intermediate_value_Icc hb0 hcont.continuousOn h0mem2
  have h0mem3 : (0 : ℝ) ∈ Set.Icc (cMetricG α 1) (cMetricG α 0) := ⟨hG1.le, by linarith⟩
  obtain ⟨β, hβI, hβ⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn h0mem3
  have hβ₁_lt_b : β₁ < b := lt_of_le_of_ne hβ₁I.2 fun h ↦ by rw [h] at hβ₁; linarith
  have hb_lt_β₂ : b < β₂ := lt_of_le_of_ne hβ₂I.1 fun h ↦ by rw [← h] at hβ₂; linarith
  have hβ₂_lt_0 : β₂ < 0 := lt_of_le_of_ne hβ₂I.2 fun h ↦ by rw [h] at hβ₂; linarith
  have h0_lt_β : 0 < β := lt_of_le_of_ne hβI.1 fun h ↦ by rw [← h] at hβ; linarith
  have hβ₁_lt_β₂ : β₁ < β₂ := hβ₁_lt_b.trans hb_lt_β₂
  have hfac : ∀ x : ℝ, cMetricG α x = -α * (x - β) * (x - β₁) * (x - β₂) := by
    have hr1 : cMetricG α β₁ = 0 := hβ₁
    have hr2 : cMetricG α β₂ = 0 := hβ₂
    have hr3 : cMetricG α β = 0 := hβ
    rw [cMetricG_def] at hr1 hr2 hr3
    have h12 : -(β₁ + β₂) - α * (β₁ ^ 2 + β₁ * β₂ + β₂ ^ 2) = 0 := by
      have hsub : (β₁ - β₂) * (-(β₁ + β₂) - α * (β₁ ^ 2 + β₁ * β₂ + β₂ ^ 2)) = 0 := by
        linear_combination hr1 - hr2
      rcases mul_eq_zero.mp hsub with h | h
      · exact absurd h (sub_ne_zero.mpr hβ₁_lt_β₂.ne)
      · exact h
    have h23 : -(β₂ + β) - α * (β₂ ^ 2 + β₂ * β + β ^ 2) = 0 := by
      have hsub : (β₂ - β) * (-(β₂ + β) - α * (β₂ ^ 2 + β₂ * β + β ^ 2)) = 0 := by
        linear_combination hr2 - hr3
      rcases mul_eq_zero.mp hsub with h | h
      · exact absurd h (sub_ne_zero.mpr (hβ₂_lt_0.trans h0_lt_β).ne)
      · exact h
    have hsum : -1 - α * (β₁ + β₂ + β) = 0 := by
      have hsub : (β₁ - β) * (-1 - α * (β₁ + β₂ + β)) = 0 := by
        linear_combination h12 - h23
      rcases mul_eq_zero.mp hsub with h | h
      · exact absurd h (sub_ne_zero.mpr (hβ₁_lt_β₂.trans (hβ₂_lt_0.trans h0_lt_β)).ne)
      · exact h
    have hpair : β * β₁ + β * β₂ + β₁ * β₂ = 0 := by
      have hmul : α * (β * β₁ + β * β₂ + β₁ * β₂) = 0 := by
        linear_combination -(β₁ + β₂) * hsum + h12
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hα.ne'
      · exact h
    have hprod : α * β * β₁ * β₂ = 1 := by
      linear_combination -hr3 + β ^ 2 * hsum + α * β * hpair
    intro x
    rw [cMetricG_def]
    linear_combination x ^ 2 * hsum + α * x * hpair - hprod
  exact ⟨β₁, β₂, β, hβ₁_lt_β₂, hβ₂_lt_0, h0_lt_β, hβ₁, hβ₂, hβ, hfac⟩

private def cMetricCoordOneForm (i : Fin 4) :
    EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (0 : Fin 1)
    (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) i)

/-- Rescaled Kähler 2-form `ω_+ = dt ∧ dy + dφ ∧ dx` on `ℝ⁴` with coordinates
`(t, φ, x, y) = (p 0, p 1, p 2, p 3)` (Section 4.7). -/
def cMetricOmegaPlus (_ : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ :=
  (cMetricCoordOneForm 0).wedge (cMetricCoordOneForm 3) +
    (cMetricCoordOneForm 1).wedge (cMetricCoordOneForm 2)

/-- Rescaled Kähler 2-form `ω_- = dt ∧ dy - dφ ∧ dx` on `ℝ⁴` with coordinates
`(t, φ, x, y) = (p 0, p 1, p 2, p 3)` (Section 4.7). -/
def cMetricOmegaMinus (_ : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ :=
  (cMetricCoordOneForm 0).wedge (cMetricCoordOneForm 3) -
    (cMetricCoordOneForm 1).wedge (cMetricCoordOneForm 2)

/-- The rescaled Kähler 2-form `ω_+` of the C-metric is closed (`dω_+ = 0`). -/
theorem extDeriv_cMetricOmegaPlus (x : EuclideanSpace ℝ (Fin 4)) :
    extDeriv cMetricOmegaPlus x = 0 := by
  have hconst : cMetricOmegaPlus = fun _ ↦ cMetricOmegaPlus x := rfl
  rw [extDeriv, hconst, fderiv_const_apply]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- The rescaled Kähler 2-form `ω_-` of the C-metric is closed (`dω_- = 0`). -/
theorem extDeriv_cMetricOmegaMinus (x : EuclideanSpace ℝ (Fin 4)) :
    extDeriv cMetricOmegaMinus x = 0 := by
  have hconst : cMetricOmegaMinus = fun _ ↦ cMetricOmegaMinus x := rfl
  rw [extDeriv, hconst, fderiv_const_apply]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private lemma cMetricG_vieta {α β₁ β₂ β : ℝ} (hα : α ≠ 0)
    (hfac : ∀ x : ℝ, cMetricG α x = -α * (x - β) * (x - β₁) * (x - β₂)) :
    α * (β + β₁ + β₂) = -1 ∧
    β * β₁ + β * β₂ + β₁ * β₂ = 0 ∧
    α * β * β₁ * β₂ = 1 := by
  have h0 := hfac 0
  have h1 := hfac 1
  have hm1 := hfac (-1)
  rw [cMetricG_def] at h0 h1 hm1
  have hprod : α * β * β₁ * β₂ = 1 := by linarith
  have hsum : α * (β + β₁ + β₂) = -1 := by linarith
  have hpair_mul : α * (β * β₁ + β * β₂ + β₁ * β₂) = 0 := by linarith
  have hpair : β * β₁ + β * β₂ + β₁ * β₂ = 0 := by
    rcases mul_eq_zero.mp hpair_mul with h | h
    · exact absurd h hα
    · exact h
  exact ⟨hsum, hpair, hprod⟩

/-- Exact `z`-coordinates of the three C-metric nodes `(β, -β₂)`, `(β, -β₁)`, and `(β₂, -β₁)`
equal `μ = α β₁ / (2 A²)`, `ν = α β₂ / (2 A²)`, and `ξ = α β / (2 A²)` (Section 4.7). -/
theorem cMetricZ_nodes {α A β₁ β₂ β : ℝ} (hα : α ≠ 0) (hA : A ≠ 0)
    (hfac : ∀ x : ℝ, cMetricG α x = -α * (x - β) * (x - β₁) * (x - β₂))
    (h12 : β₁ ≠ β₂) (h13 : β₁ ≠ β) (h23 : β₂ ≠ β) :
    cMetricZ α A β (-β₂) = α * β₁ / (2 * A ^ 2) ∧
    cMetricZ α A β (-β₁) = α * β₂ / (2 * A ^ 2) ∧
    cMetricZ α A β₂ (-β₁) = α * β / (2 * A ^ 2) := by
  obtain ⟨hsum, hpair, hprod⟩ := cMetricG_vieta hα hfac
  have hd1 : β + -β₂ ≠ 0 := by intro h; exact h23 (by linarith)
  have hd2 : β + -β₁ ≠ 0 := by intro h; exact h13 (by linarith)
  have hd3 : β₂ + -β₁ ≠ 0 := by intro h; exact h12 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [cMetricZ_def]
    field_simp [hA, hd1]
    linear_combination 2 * β * β₂ * hsum - α * (β + β₂) * hpair + 2 * hprod
  · rw [cMetricZ_def]
    field_simp [hA, hd2]
    linear_combination 2 * β * β₁ * hsum - α * (β + β₁) * hpair + 2 * hprod
  · rw [cMetricZ_def]
    field_simp [hA, hd3]
    linear_combination 2 * β₂ * β₁ * hsum - α * (β₂ + β₁) * hpair + 2 * hprod

/-- Ordering of the three C-metric node positions `μ < ν < 0 < ξ` when `0 < α` and `A ≠ 0`. -/
theorem cMetricZ_nodes_order {α A β₁ β₂ β : ℝ} (hα : 0 < α) (hA : A ≠ 0)
    (h12 : β₁ < β₂) (h20 : β₂ < 0) (h03 : 0 < β) :
    α * β₁ / (2 * A ^ 2) < α * β₂ / (2 * A ^ 2) ∧
    α * β₂ / (2 * A ^ 2) < 0 ∧
    0 < α * β / (2 * A ^ 2) := by
  have hden : 0 < 2 * A ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h12 hα) hden
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα h20) hden
  · exact div_pos (mul_pos hα h03) hden

/-- Möbius reduction of `cMetricZ` on the top rod `x = β₂` (Section 4.7). -/
theorem cMetricZ_on_rod {α A β₂ y : ℝ} (hroot : cMetricG α β₂ = 0)
    (hA : A ≠ 0) (hβ₂ : β₂ ≠ 0) (hy : y + β₂ ≠ 0) :
    cMetricZ α A β₂ y = (α * β₂ ^ 2 * y - 2) / (2 * A ^ 2 * β₂ * (y + β₂)) := by
  rw [cMetricG_def] at hroot
  rw [cMetricZ_def, add_comm β₂ y]
  field_simp [hA, hβ₂, hy]
  linear_combination 2 * y * hroot

/-- Exact top-rod patching function (equation (66)):
on `x = β₂`, `F(y) / (A² (β₂ + y)²) = 2 (z - μ) (z - ξ) / (z - ν)` where `z = cMetricZ α A β₂ y`. -/
theorem cMetric_eq_c2 {α A β₁ β₂ β y : ℝ} (hα : α ≠ 0) (hA : A ≠ 0)
    (hfac : ∀ x : ℝ, cMetricG α x = -α * (x - β) * (x - β₁) * (x - β₂))
    (h12 : β₁ ≠ β₂) (h23 : β₂ ≠ β) (hβ₂ : β₂ ≠ 0) (hy : y + β₂ ≠ 0) :
    let z := cMetricZ α A β₂ y
    let μ := α * β₁ / (2 * A ^ 2)
    let ν := α * β₂ / (2 * A ^ 2)
    let ξ := α * β / (2 * A ^ 2)
    cMetricF α y / (A ^ 2 * (β₂ + y) ^ 2) = 2 * (z - μ) * (z - ξ) / (z - ν) := by
  intro z μ ν ξ
  obtain ⟨hsum, hpair, hprod⟩ := cMetricG_vieta hα hfac
  have hroot : cMetricG α β₂ = 0 := by rw [hfac]; ring
  have hz : z = (α * β₂ ^ 2 * y - 2) / (2 * A ^ 2 * β₂ * (y + β₂)) :=
    cMetricZ_on_rod hroot hA hβ₂ hy
  have hF : cMetricF α y = -α * (y + β) * (y + β₁) * (y + β₂) := by
    rw [cMetricF_eq_neg_cMetricG_neg, hfac (-y)]
    ring
  have hzm : z - μ = α * (β₂ - β₁) * (y + β) / (2 * A ^ 2 * (y + β₂)) := by
    rw [hz]; dsimp only [μ]
    field_simp [hA, hβ₂, hy]
    linear_combination 2 * hprod - α * β₂ * hpair
  have hzx : z - ξ = α * (β₂ - β) * (y + β₁) / (2 * A ^ 2 * (y + β₂)) := by
    rw [hz]; dsimp only [ξ]
    field_simp [hA, hβ₂, hy]
    linear_combination 2 * hprod - α * β₂ * hpair
  have hzn : z - ν = -α * (β₂ - β) * (β₂ - β₁) / (2 * A ^ 2 * (y + β₂)) := by
    rw [hz]; dsimp only [ν]
    field_simp [hA, hβ₂, hy]
    linear_combination 2 * hprod - α * β₂ * hpair
  have hy' : β₂ + y ≠ 0 := by rwa [add_comm]
  rw [hF, hzm, hzx, hzn]
  have h1 : β₂ - β ≠ 0 := sub_ne_zero.mpr h23
  have h2 : β₂ - β₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  field_simp [hα, hA, h1, h2, hy, hy']
  ring

/-- Passing sequentially across the three C-metric nodes `ξ`, `ν`, `μ` produces the three
patching functions of Section 4.7 and arrives at the inverse of the top-rod patching matrix. -/
theorem cMetric_node_passing {μ ν ξ z : ℝ} (hμ : z ≠ μ) (hν : z ≠ ν) (hξ : z ≠ ξ) :
    let P0 := riemannianErnst (2 * (z - μ) * (z - ξ) / (z - ν)) 0
    let P1 := passNode ξ z P0
    let P2 := passNodeInv ν z P1
    let P3 := passNode μ z P2
    P1 = riemannianErnst ((z - μ) / (2 * (z - ξ) * (z - ν))) 0 ∧
    P2 = riemannianErnst (2 * (z - μ) * (z - ν) / (z - ξ)) 0 ∧
    P3 = riemannianErnst ((z - ν) / (2 * (z - μ) * (z - ξ))) 0 ∧
    P3 * P0 = 1 := by
  have hm : z - μ ≠ 0 := sub_ne_zero.mpr hμ
  have hn : z - ν ≠ 0 := sub_ne_zero.mpr hν
  have hx : z - ξ ≠ 0 := sub_ne_zero.mpr hξ
  intro P0 P1 P2 P3
  have hP1 : P1 = riemannianErnst ((z - μ) / (2 * (z - ξ) * (z - ν))) 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P1, P0, passNode_def] <;>
      field_simp [hm, hn, hx]
  have hP2 : P2 = riemannianErnst (2 * (z - μ) * (z - ν) / (z - ξ)) 0 := by
    rw [show P2 = passNodeInv ν z P1 from rfl, hP1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [passNodeInv_def] <;>
      field_simp [hm, hn, hx]
  have hP3 : P3 = riemannianErnst ((z - ν) / (2 * (z - μ) * (z - ξ))) 0 := by
    rw [show P3 = passNode μ z P2 from rfl, hP2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [passNode_def] <;>
      field_simp [hm, hn, hx]
  refine ⟨hP1, hP2, hP3, ?_⟩
  rw [hP3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P0, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hm, hn, hx]

/-- Derivative of `cMetricG α` at any `x`: `G'(x) = -2 x - 3 α x²`. -/
theorem hasDerivAt_cMetricG (α x : ℝ) :
    HasDerivAt (cMetricG α) (-2 * x - 3 * α * x ^ 2) x := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun t : ℝ ↦ α * t ^ 3) (3 * α * x ^ 2) x := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_pow 3 x).const_mul α
  have h1 := ((hasDerivAt_const x (1 : ℝ)).fun_sub h2).fun_sub h3
  have heq : cMetricG α = fun t : ℝ ↦ 1 - t ^ 2 - α * t ^ 3 := by
    funext t; exact cMetricG_def α t
  rw [heq]
  convert h1 using 1
  ring

/-- Section 4.7.1 (Conicality impossibility on the `φ`-rods):
`G'(β) + G'(β₂) = -α (β - β₂)² ≠ 0`. -/
theorem cMetric_conicality_phi {α β₁ β₂ β : ℝ} (hα : α ≠ 0) (h23 : β ≠ β₂)
    (hfac : ∀ x : ℝ, cMetricG α x = -α * (x - β) * (x - β₁) * (x - β₂)) :
    deriv (cMetricG α) β + deriv (cMetricG α) β₂ = -α * (β - β₂) ^ 2 ∧
    deriv (cMetricG α) β + deriv (cMetricG α) β₂ ≠ 0 := by
  obtain ⟨hsum, hpair, _⟩ := cMetricG_vieta hα hfac
  have heq : deriv (cMetricG α) β + deriv (cMetricG α) β₂ = -α * (β - β₂) ^ 2 := by
    rw [(hasDerivAt_cMetricG α β).deriv, (hasDerivAt_cMetricG α β₂).deriv]
    linear_combination -2 * (β + β₂) * hsum + 2 * α * hpair
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_ne_zero (neg_ne_zero.mpr hα) (pow_ne_zero 2 (sub_ne_zero.mpr h23))

/-- Section 4.7.1 (Conicality impossibility on the `t`-rods):
`G'(β₁) + G'(β₂) = -α (β₁ - β₂)² ≠ 0`. -/
theorem cMetric_conicality_t {α β₁ β₂ β : ℝ} (hα : α ≠ 0) (h12 : β₁ ≠ β₂)
    (hfac : ∀ x : ℝ, cMetricG α x = -α * (x - β) * (x - β₁) * (x - β₂)) :
    deriv (cMetricG α) β₁ + deriv (cMetricG α) β₂ = -α * (β₁ - β₂) ^ 2 ∧
    deriv (cMetricG α) β₁ + deriv (cMetricG α) β₂ ≠ 0 := by
  obtain ⟨hsum, hpair, _⟩ := cMetricG_vieta hα hfac
  have heq : deriv (cMetricG α) β₁ + deriv (cMetricG α) β₂ = -α * (β₁ - β₂) ^ 2 := by
    rw [(hasDerivAt_cMetricG α β₁).deriv, (hasDerivAt_cMetricG α β₂).deriv]
    linear_combination -2 * (β₁ + β₂) * hsum + 2 * α * hpair
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_ne_zero (neg_ne_zero.mpr hα) (pow_ne_zero 2 (sub_ne_zero.mpr h12))

/-- Derivative of `cMetricF α` at any `y`: `F'(y) = 2 y - 3 α y²`. -/
theorem hasDerivAt_cMetricF (α y : ℝ) :
    HasDerivAt (cMetricF α) (2 * y - 3 * α * y ^ 2) y := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    simpa [pow_one] using hasDerivAt_pow 2 y
  have h3 : HasDerivAt (fun t : ℝ ↦ α * t ^ 3) (3 * α * y ^ 2) y := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_pow 3 y).const_mul α
  have h1 := ((hasDerivAt_const y (-1 : ℝ)).fun_add h2).fun_sub h3
  have heq : cMetricF α = fun t : ℝ ↦ -1 + t ^ 2 - α * t ^ 3 := by
    funext t; exact cMetricF_def α t
  rw [heq]
  convert h1 using 1
  ring

/-- Section 4.7 (AE slope positivity, L921): `k = G'(β₂) = F'(-β₂) > 0` for `α > 0`
and ordered roots `β₁ < β₂ < 0 < β`. -/
theorem cMetric_ae_slope_pos {α β₁ β₂ β : ℝ} (hα : 0 < α)
    (h12 : β₁ < β₂) (h23 : β₂ < β)
    (hfac : ∀ x : ℝ, cMetricG α x = -α * (x - β) * (x - β₁) * (x - β₂)) :
    deriv (cMetricG α) β₂ = deriv (cMetricF α) (-β₂) ∧ 0 < deriv (cMetricG α) β₂ := by
  have hG : deriv (cMetricG α) β₂ = -2 * β₂ - 3 * α * β₂ ^ 2 :=
    (hasDerivAt_cMetricG α β₂).deriv
  have hF : deriv (cMetricF α) (-β₂) = -2 * β₂ - 3 * α * β₂ ^ 2 := by
    rw [(hasDerivAt_cMetricF α (-β₂)).deriv]
    ring
  have hfac_deriv : deriv (cMetricG α) β₂ = -α * (β₂ - β) * (β₂ - β₁) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -α * (x - β) * (x - β₁) * (x - β₂))
        (-α * (β₂ - β) * (β₂ - β₁)) β₂ := by
      have ha : HasDerivAt (fun x : ℝ ↦ -α * (x - β) * (x - β₁))
          (-α * (β₂ - β₁) + -α * (β₂ - β)) β₂ := by
        have h1' : HasDerivAt (fun x : ℝ ↦ -α * (x - β)) (-α) β₂ := by
          simpa using ((hasDerivAt_id' β₂).sub_const β).const_mul (-α)
        have h2' : HasDerivAt (fun x : ℝ ↦ x - β₁) 1 β₂ := (hasDerivAt_id' β₂).sub_const β₁
        convert h1'.mul h2' using 1; ring
      have hb : HasDerivAt (fun x : ℝ ↦ x - β₂) 1 β₂ := (hasDerivAt_id' β₂).sub_const β₂
      convert ha.mul hb using 1; ring
    have heq : cMetricG α = fun x : ℝ ↦ -α * (x - β) * (x - β₁) * (x - β₂) := funext hfac
    rw [heq]
    exact h1.deriv
  refine ⟨by rw [hG, hF], ?_⟩
  rw [hfac_deriv]
  have hba : 0 < β - β₂ := sub_pos.mpr h23
  have h21 : 0 < β₂ - β₁ := sub_pos.mpr h12
  have : -α * (β₂ - β) * (β₂ - β₁) = α * (β - β₂) * (β₂ - β₁) := by ring
  rw [this]
  positivity

/-- Section 4.7 (AE flat-space asymptotic limit, L918–923):
Near `(β₂, -β₂)` with `x = β₂ + (c / R²) cos²(θ/2)`, `y = -β₂ + (c / R²) sin²(θ/2)`,
`k = G'(β₂) = F'(-β₂) > 0`, and rescaled Killing differentials `dt = (dα - dβ) / k`,
`dφ = (dα + dβ) / k`, the leading-order Riemannian C-metric (65) equals
`(4 / (A² c k)) (dR² + (1/4) R² (dθ² + sin²θ dβ² + (dα + cosθ dβ)²))`,
recovering the standard flat metric on `ℝ⁴` when `c = 4 / (A² k)`. -/
theorem cMetric_ae_flat_metric {A c k R θ dR dθ dα dβ : ℝ}
    (hA : A ≠ 0) (hc : c ≠ 0) (hk : k ≠ 0) (hR : R ≠ 0)
    (hcos : Real.cos (θ / 2) ≠ 0) (hsin : Real.sin (θ / 2) ≠ 0) :
    let u := c / R ^ 2 * Real.cos (θ / 2) ^ 2
    let v := c / R ^ 2 * Real.sin (θ / 2) ^ 2
    let G₀ := k * u
    let F₀ := k * v
    let dx := -(2 * c / R ^ 3) * Real.cos (θ / 2) ^ 2 * dR -
      (c / R ^ 2) * Real.sin (θ / 2) * Real.cos (θ / 2) * dθ
    let dy := -(2 * c / R ^ 3) * Real.sin (θ / 2) ^ 2 * dR +
      (c / R ^ 2) * Real.sin (θ / 2) * Real.cos (θ / 2) * dθ
    let dt := (dα - dβ) / k
    let dφ := (dα + dβ) / k
    (1 / (A ^ 2 * (u + v) ^ 2)) * (F₀ * dt ^ 2 + G₀ * dφ ^ 2 + dx ^ 2 / G₀ + dy ^ 2 / F₀) =
      (4 / (A ^ 2 * c * k)) *
        (dR ^ 2 + (1 / 4 : ℝ) * R ^ 2 *
          (dθ ^ 2 + Real.sin θ ^ 2 * dβ ^ 2 + (dα + Real.cos θ * dβ) ^ 2)) := by
  intro u v G₀ F₀ dx dy dt dφ
  have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have huv : u + v = c / R ^ 2 := by
    dsimp only [u, v]
    linear_combination (c / R ^ 2) * hsc
  have hsin_dbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [mul_div_cancel₀ θ two_ne_zero] at h
  have hcos_dbl : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rwa [mul_div_cancel₀ θ two_ne_zero] at h
  have hG₀ : G₀ ≠ 0 := by
    dsimp only [G₀, u]
    exact mul_ne_zero hk (mul_ne_zero (div_ne_zero hc (pow_ne_zero 2 hR)) (pow_ne_zero 2 hcos))
  have hF₀ : F₀ ≠ 0 := by
    dsimp only [F₀, v]
    exact mul_ne_zero hk (mul_ne_zero (div_ne_zero hc (pow_ne_zero 2 hR)) (pow_ne_zero 2 hsin))
  rw [huv, hsin_dbl, hcos_dbl]
  dsimp only [G₀, F₀, u, v, dx, dy, dt, dφ]
  set s := Real.sin (θ / 2) with hs_def
  set co := Real.cos (θ / 2) with hco_def
  have hs2 : s ^ 2 = 1 - co ^ 2 := by linarith [hsc]
  have hs4 : s ^ 4 = (1 - co ^ 2) ^ 2 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (1 - co ^ 2) ^ 2 := by rw [hs2]
  field_simp [hA, hc, hk, hR, hcos, hsin]
  ring_nf
  simp only [hs4, hs2]
  ring

/-- **Erratum 8** (`SomeRodStructuresRev.tex:921–923`):
Using unrescaled `dt = dα - dβ, dφ = dα + dβ`, the leading `(dR, dθ)` term of (65) carries
factor `4 / (A² c k)` rather than `4 k / (A² c)`, which disagrees whenever `k = G'(β₂) ≠ 1`.
Demonstrated at the regular C-metric root `α = 36/125` (`0 < α`, `α² < 4/27`), `β₂ = -5/4`
where `k = G'(β₂) = 23/20 ≠ 1`. -/
theorem erratum_cMetric_ae_k_factor :
    let α : ℝ := 36 / 125
    let β₂ : ℝ := -5 / 4
    let k : ℝ := deriv (cMetricG α) β₂
    0 < α ∧ α ^ 2 < 4 / 27 ∧ cMetricG α β₂ = 0 ∧ k = 23 / 20 ∧
      (4 : ℝ) / (1 ^ 2 * 1 * k) ≠ 4 * k / (1 ^ 2 * 1) := by
  intro α β₂ k
  have hk : k = 23 / 20 := by
    dsimp only [k, α, β₂]
    rw [(hasDerivAt_cMetricG (36 / 125) (-5 / 4)).deriv]
    norm_num
  refine ⟨by norm_num [α], by norm_num [α], ?_, hk, ?_⟩
  · dsimp only [α, β₂]
    rw [cMetricG_def]
    norm_num
  · rw [hk]
    norm_num

/-! ### Section 4.8: Plebański–Demiański Metrics -/

/-- The Plebański–Demiański quartic metric polynomial `P(p) = γ + 2 n p - ε p² + 2 m p³ + γ p⁴`
(equation (68)). -/
def pdPoly (γ n ε m p : ℝ) : ℝ :=
  γ + 2 * n * p - ε * p ^ 2 + 2 * m * p ^ 3 + γ * p ^ 4

theorem pdPoly_def (γ n ε m p : ℝ) :
    pdPoly γ n ε m p = γ + 2 * n * p - ε * p ^ 2 + 2 * m * p ^ 3 + γ * p ^ 4 := by rfl

/-- Derivative of `pdPoly`: `P'(p) = 2 n - 2 ε p + 6 m p² + 4 γ p³`. -/
theorem hasDerivAt_pdPoly (γ n ε m p : ℝ) :
    HasDerivAt (pdPoly γ n ε m) (2 * n - 2 * ε * p + 6 * m * p ^ 2 + 4 * γ * p ^ 3) p := by
  have h1 : HasDerivAt (fun t : ℝ ↦ γ + 2 * n * t) (2 * n) p := by
    simpa using ((hasDerivAt_id' p).const_mul (2 * n)).const_add γ
  have h2 : HasDerivAt (fun t : ℝ ↦ ε * t ^ 2) (2 * ε * p) p := by
    simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_pow 2 p).const_mul ε
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * m * t ^ 3) (6 * m * p ^ 2) p := by
    have hp := (hasDerivAt_pow 3 p).const_mul (2 * m)
    convert hp using 1
    ring
  have h4 : HasDerivAt (fun t : ℝ ↦ γ * t ^ 4) (4 * γ * p ^ 3) p := by
    have hp := (hasDerivAt_pow 4 p).const_mul γ
    convert hp using 1
    ring
  have heq : pdPoly γ n ε m = fun t : ℝ ↦ γ + 2 * n * t - ε * t ^ 2 + 2 * m * t ^ 3 + γ * t ^ 4 :=
    funext (pdPoly_def γ n ε m)
  rw [heq]
  exact ((h1.fun_sub h2).fun_add h3).fun_add h4

/-- The Weyl–Papapetrou axial coordinate `z` for Plebański–Demiański (equation (70)). -/
def pdZ (γ n ε m p q : ℝ) : ℝ :=
  (-γ - n * (p + q) + ε * p * q - γ * p ^ 2 * q ^ 2 - m * p * q * (p + q)) / (p - q) ^ 2

theorem pdZ_def (γ n ε m p q : ℝ) :
    pdZ γ n ε m p q =
      (-γ - n * (p + q) + ε * p * q - γ * p ^ 2 * q ^ 2 - m * p * q * (p + q)) /
        (p - q) ^ 2 := by rfl

/-- Numerator `F(p, q)` of the Plebański–Demiański twist potential (equation (72)). -/
def pdF (γ n m p q : ℝ) : ℝ :=
  -2 * γ * q - 2 * n * q ^ 2 + 2 * m * p * q ^ 3 + 2 * γ * p ^ 2 * q ^ 3

theorem pdF_def (γ n m p q : ℝ) :
    pdF γ n m p q =
      -2 * γ * q - 2 * n * q ^ 2 + 2 * m * p * q ^ 3 + 2 * γ * p ^ 2 * q ^ 3 := by rfl

/-- Twist potential `ψ = F(p, q) / ((p - q) (1 - p² q²))` for Plebański–Demiański (71). -/
def pdPsi (γ n m p q : ℝ) : ℝ :=
  pdF γ n m p q / ((p - q) * (1 - p ^ 2 * q ^ 2))

theorem pdPsi_def (γ n m p q : ℝ) :
    pdPsi γ n m p q = pdF γ n m p q / ((p - q) * (1 - p ^ 2 * q ^ 2)) := by rfl

/-- The Riemannian `2 × 2` Gram matrix `J` for Plebański–Demiański (equation (67)). -/
def pdGram (γ n ε m p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let P := pdPoly γ n ε m p
  let Q := pdPoly γ n ε m q
  let D := (p - q) ^ 2 * (1 - p ^ 2 * q ^ 2)
  !![(q ^ 4 * P - Q) / D, (-q ^ 2 * P + p ^ 2 * Q) / D;
     (-q ^ 2 * P + p ^ 2 * Q) / D, (P - p ^ 4 * Q) / D]

theorem pdGram_def (γ n ε m p q : ℝ) :
    pdGram γ n ε m p q =
      !![(q ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q) / ((p - q) ^ 2 * (1 - p ^ 2 * q ^ 2)),
         (-q ^ 2 * pdPoly γ n ε m p + p ^ 2 * pdPoly γ n ε m q) /
           ((p - q) ^ 2 * (1 - p ^ 2 * q ^ 2));
         (-q ^ 2 * pdPoly γ n ε m p + p ^ 2 * pdPoly γ n ε m q) /
           ((p - q) ^ 2 * (1 - p ^ 2 * q ^ 2)),
         (pdPoly γ n ε m p - p ^ 4 * pdPoly γ n ε m q) /
           ((p - q) ^ 2 * (1 - p ^ 2 * q ^ 2))] := by rfl

/-- Rotation function `ω = -(J 0 1) / (J 0 0)` for Plebański–Demiański. -/
def pdOmega (γ n ε m p q : ℝ) : ℝ :=
  -(pdGram γ n ε m p q 0 1) / pdGram γ n ε m p q 0 0

theorem pdOmega_def (γ n ε m p q : ℝ) :
    pdOmega γ n ε m p q = -(pdGram γ n ε m p q 0 1) / pdGram γ n ε m p q 0 0 := by rfl

/-- Determinant of `pdGram`: `det J = -P(p) Q(q) / (p - q)⁴` (equation (69)). -/
theorem det_pdGram {p q : ℝ} (hpq : p - q ≠ 0) (h1 : 1 - p ^ 2 * q ^ 2 ≠ 0)
    (γ n ε m : ℝ) :
    (pdGram γ n ε m p q).det = -(pdPoly γ n ε m p * pdPoly γ n ε m q) / (p - q) ^ 4 := by
  rw [pdGram_def, Matrix.det_fin_two_of]
  have hnum : (q ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q) *
      (pdPoly γ n ε m p - p ^ 4 * pdPoly γ n ε m q) -
      (-q ^ 2 * pdPoly γ n ε m p + p ^ 2 * pdPoly γ n ε m q) *
      (-q ^ 2 * pdPoly γ n ε m p + p ^ 2 * pdPoly γ n ε m q) =
      -((1 - p ^ 2 * q ^ 2) ^ 2 * (pdPoly γ n ε m p * pdPoly γ n ε m q)) := by ring
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, hnum]
  field_simp [hpq, h1]

/-- Möbius reduction of `pdZ` on a rod where `P(p) = 0` (Section 4.8). -/
theorem pdZ_on_P_zero {γ n ε m p q : ℝ} (hP : pdPoly γ n ε m p = 0) (hpq : p - q ≠ 0) :
    pdZ γ n ε m p q =
      ((n - ε * p + 2 * m * p ^ 2 + γ * p ^ 3) + (m * p + γ * p ^ 2) * q) / (p - q) := by
  rw [pdPoly_def] at hP
  rw [pdZ_def]
  field_simp [hpq]
  linear_combination -hP

/-- Möbius reduction of `pdZ` on a rod where `Q(q) = 0` (Section 4.8). -/
theorem pdZ_on_Q_zero {γ n ε m p q : ℝ} (hQ : pdPoly γ n ε m q = 0) (hpq : p - q ≠ 0) :
    pdZ γ n ε m p q =
      ((-n + ε * q - 2 * m * q ^ 2 - γ * q ^ 3) - (m * q + γ * q ^ 2) * p) / (p - q) := by
  rw [pdPoly_def] at hQ
  rw [pdZ_def]
  field_simp [hpq]
  linear_combination -hQ

/-- Along a rod `P(p) = 0`, `dz/dq = P'(p) / (2 (p - q)²)` (Section 4.8). -/
theorem hasDerivAt_pdZ_on_P_zero {γ n ε m p q : ℝ} (hP : pdPoly γ n ε m p = 0)
    (hpq : p - q ≠ 0) :
    HasDerivAt (fun q' ↦ pdZ γ n ε m p q')
      (deriv (pdPoly γ n ε m) p / (2 * (p - q) ^ 2)) q := by
  have hcont : ContinuousAt (fun q' : ℝ ↦ p - q') q := by fun_prop
  have hev : (fun q' ↦ pdZ γ n ε m p q') =ᶠ[nhds q]
      (fun q' ↦ ((n - ε * p + 2 * m * p ^ 2 + γ * p ^ 3) + (m * p + γ * p ^ 2) * q') /
        (p - q')) := by
    filter_upwards [hcont.eventually_ne hpq] with q' hq'
    exact pdZ_on_P_zero hP hq'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt
      (fun q' ↦ (n - ε * p + 2 * m * p ^ 2 + γ * p ^ 3) + (m * p + γ * p ^ 2) * q')
      (m * p + γ * p ^ 2) q := by
    simpa using ((hasDerivAt_id' q).const_mul (m * p + γ * p ^ 2)).const_add
      (n - ε * p + 2 * m * p ^ 2 + γ * p ^ 3)
  have hden : HasDerivAt (fun q' ↦ p - q') (-1) q := by
    simpa using (hasDerivAt_id' q).const_sub p
  have hq := hnum.fun_div hden hpq
  rw [(hasDerivAt_pdPoly γ n ε m p).deriv]
  convert hq using 1
  field_simp [hpq]
  ring

/-- Along a rod `Q(q) = 0`, `dz/dp = Q'(q) / (2 (p - q)²)` (Section 4.8). -/
theorem hasDerivAt_pdZ_on_Q_zero {γ n ε m p q : ℝ} (hQ : pdPoly γ n ε m q = 0)
    (hpq : p - q ≠ 0) :
    HasDerivAt (fun p' ↦ pdZ γ n ε m p' q)
      (deriv (pdPoly γ n ε m) q / (2 * (p - q) ^ 2)) p := by
  have hcont : ContinuousAt (fun p' : ℝ ↦ p' - q) p := by fun_prop
  have hev : (fun p' ↦ pdZ γ n ε m p' q) =ᶠ[nhds p]
      (fun p' ↦ ((-n + ε * q - 2 * m * q ^ 2 - γ * q ^ 3) - (m * q + γ * q ^ 2) * p') /
        (p' - q)) := by
    filter_upwards [hcont.eventually_ne hpq] with p' hp'
    exact pdZ_on_Q_zero hQ hp'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt
      (fun p' ↦ (-n + ε * q - 2 * m * q ^ 2 - γ * q ^ 3) - (m * q + γ * q ^ 2) * p')
      (-(m * q + γ * q ^ 2)) p := by
    have h1 := ((hasDerivAt_id' p).const_mul (m * q + γ * q ^ 2)).const_sub
      (-n + ε * q - 2 * m * q ^ 2 - γ * q ^ 3)
    simpa using h1
  have hden : HasDerivAt (fun p' ↦ p' - q) 1 p := (hasDerivAt_id' p).sub_const q
  have hq := hnum.fun_div hden hpq
  rw [(hasDerivAt_pdPoly γ n ε m q).deriv]
  convert hq using 1
  field_simp [hpq]
  ring

/-- Node `z`-value formula for Plebański–Demiański (Section 4.8):
whenever `P(p) = 0` and `Q(q) = 0` with `p ≠ q`,
`z(p, q) = -ε / 2 + m (p + q) + (γ / 2) (p + q)²`. -/
theorem pdZ_at_node {γ n ε m p q : ℝ} (hP : pdPoly γ n ε m p = 0)
    (hQ : pdPoly γ n ε m q = 0) (hpq : p ≠ q) :
    pdZ γ n ε m p q = -ε / 2 + m * (p + q) + γ / 2 * (p + q) ^ 2 := by
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  rw [pdZ_on_P_zero hP hne]
  rw [pdPoly_def] at hP hQ
  have hdiff : 2 * n - ε * (p + q) + 2 * m * (p ^ 2 + p * q + q ^ 2) +
      γ * (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3) = 0 := by
    have h1 : (p - q) * (2 * n - ε * (p + q) + 2 * m * (p ^ 2 + p * q + q ^ 2) +
        γ * (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3)) = 0 := by
      linear_combination hP - hQ
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hne
    · exact h
  field_simp [hne]
  linear_combination hdiff

private lemma pdOmega_eq {γ n ε m p q : ℝ} (hpq : p - q ≠ 0) (h1 : 1 - p ^ 2 * q ^ 2 ≠ 0) :
    pdOmega γ n ε m p q =
      (q ^ 2 * pdPoly γ n ε m p - p ^ 2 * pdPoly γ n ε m q) /
        (q ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q) := by
  have hD : (p - q) ^ 2 * (1 - p ^ 2 * q ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hpq) h1
  rw [pdOmega_def, pdGram_def]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← neg_div, div_div_div_cancel_right₀ hD]
  congr 1
  ring

/-- The Plebański–Demiański twist potential `pdPsi` (71)–(72) satisfies both `(p, q)` twist
PDEs `∂_p ψ = -(f² (p - q)² / P) ∂_q ω` and `∂_q ψ = -(f² (p - q)² / Q) ∂_p ω`. -/
theorem pdPsi_twist_pdes {γ n ε m p q : ℝ} (hpq : p - q ≠ 0) (h1 : 1 - p ^ 2 * q ^ 2 ≠ 0)
    (hP : pdPoly γ n ε m p ≠ 0) (hQ : pdPoly γ n ε m q ≠ 0)
    (hU : q ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q ≠ 0) :
    deriv (fun p' ↦ pdPsi γ n m p' q) p =
      -(pdGram γ n ε m p q 0 0 ^ 2 * (p - q) ^ 2 / pdPoly γ n ε m p) *
        deriv (fun q' ↦ pdOmega γ n ε m p q') q ∧
    deriv (fun q' ↦ pdPsi γ n m p q') q =
      -(pdGram γ n ε m p q 0 0 ^ 2 * (p - q) ^ 2 / pdPoly γ n ε m q) *
        deriv (fun p' ↦ pdOmega γ n ε m p' q) p := by
  have hden1 : (p - q) * (1 - p ^ 2 * q ^ 2) ≠ 0 := mul_ne_zero hpq h1
  have hψp : HasDerivAt (fun p' ↦ pdPsi γ n m p' q)
      (((2 * m * q ^ 3 + 4 * γ * p * q ^ 3) * ((p - q) * (1 - p ^ 2 * q ^ 2)) -
        pdF γ n m p q * ((1 - p ^ 2 * q ^ 2) + (p - q) * (-2 * p * q ^ 2))) /
        ((p - q) * (1 - p ^ 2 * q ^ 2)) ^ 2) p := by
    have hFp : HasDerivAt (fun p' ↦ pdF γ n m p' q) (2 * m * q ^ 3 + 4 * γ * p * q ^ 3) p := by
      simp only [pdF_def]
      have ha : HasDerivAt (fun p' : ℝ ↦ 2 * m * p' * q ^ 3) (2 * m * q ^ 3) p := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          ((hasDerivAt_id' p).const_mul (2 * m)).mul_const (q ^ 3)
      have hb : HasDerivAt (fun p' : ℝ ↦ 2 * γ * p' ^ 2 * q ^ 3) (4 * γ * p * q ^ 3) p := by
        have h := ((hasDerivAt_pow 2 p).const_mul (2 * γ)).mul_const (q ^ 3)
        convert h using 1
        ring
      have h0 := ((hasDerivAt_const p (-2 * γ * q - 2 * n * q ^ 2)).fun_add ha).fun_add hb
      convert h0 using 1
      ring
    have hDp : HasDerivAt (fun p' ↦ (p' - q) * (1 - p' ^ 2 * q ^ 2))
        ((1 - p ^ 2 * q ^ 2) + (p - q) * (-2 * p * q ^ 2)) p := by
      have ha : HasDerivAt (fun p' : ℝ ↦ p' - q) 1 p := (hasDerivAt_id' p).sub_const q
      have hb : HasDerivAt (fun p' : ℝ ↦ 1 - p' ^ 2 * q ^ 2) (-2 * p * q ^ 2) p := by
        have h := (hasDerivAt_const p (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 p).mul_const (q ^ 2))
        convert h using 1
        ring
      simpa using ha.fun_mul hb
    simp only [pdPsi_def]
    exact hFp.fun_div hDp hden1
  have hψq : HasDerivAt (fun q' ↦ pdPsi γ n m p q')
      (((-2 * γ - 4 * n * q + 6 * m * p * q ^ 2 + 6 * γ * p ^ 2 * q ^ 2) *
          ((p - q) * (1 - p ^ 2 * q ^ 2)) -
        pdF γ n m p q * (-(1 - p ^ 2 * q ^ 2) + (p - q) * (-2 * p ^ 2 * q))) /
        ((p - q) * (1 - p ^ 2 * q ^ 2)) ^ 2) q := by
    have hFq : HasDerivAt (fun q' ↦ pdF γ n m p q')
        (-2 * γ - 4 * n * q + 6 * m * p * q ^ 2 + 6 * γ * p ^ 2 * q ^ 2) q := by
      simp only [pdF_def]
      have ha : HasDerivAt (fun q' : ℝ ↦ -2 * γ * q') (-2 * γ) q := by
        simpa using (hasDerivAt_id' q).const_mul (-2 * γ)
      have hb : HasDerivAt (fun q' : ℝ ↦ 2 * n * q' ^ 2) (4 * n * q) q := by
        have h := (hasDerivAt_pow 2 q).const_mul (2 * n)
        convert h using 1
        ring
      have hc : HasDerivAt (fun q' : ℝ ↦ 2 * m * p * q' ^ 3) (6 * m * p * q ^ 2) q := by
        have h := (hasDerivAt_pow 3 q).const_mul (2 * m * p)
        convert h using 1
        ring
      have hd : HasDerivAt (fun q' : ℝ ↦ 2 * γ * p ^ 2 * q' ^ 3) (6 * γ * p ^ 2 * q ^ 2) q := by
        have h := (hasDerivAt_pow 3 q).const_mul (2 * γ * p ^ 2)
        convert h using 1
        ring
      exact ((ha.fun_sub hb).fun_add hc).fun_add hd
    have hDq : HasDerivAt (fun q' ↦ (p - q') * (1 - p ^ 2 * q' ^ 2))
        (-(1 - p ^ 2 * q ^ 2) + (p - q) * (-2 * p ^ 2 * q)) q := by
      have ha : HasDerivAt (fun q' : ℝ ↦ p - q') (-1) q := by
        simpa using (hasDerivAt_id' q).const_sub p
      have hb : HasDerivAt (fun q' : ℝ ↦ 1 - p ^ 2 * q' ^ 2) (-2 * p ^ 2 * q) q := by
        have h := (hasDerivAt_const q (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 q).const_mul (p ^ 2))
        convert h using 1
        ring
      simpa using ha.fun_mul hb
    simp only [pdPsi_def]
    exact hFq.fun_div hDq hden1
  let Pp := 2 * n - 2 * ε * p + 6 * m * p ^ 2 + 4 * γ * p ^ 3
  let Qq := 2 * n - 2 * ε * q + 6 * m * q ^ 2 + 4 * γ * q ^ 3
  have hωq : HasDerivAt (fun q' ↦ pdOmega γ n ε m p q')
      (((2 * q * pdPoly γ n ε m p - p ^ 2 * Qq) *
          (q ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q) -
        (q ^ 2 * pdPoly γ n ε m p - p ^ 2 * pdPoly γ n ε m q) *
          (4 * q ^ 3 * pdPoly γ n ε m p - Qq)) /
        (q ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q) ^ 2) q := by
    have hcpq : ContinuousAt (fun q' : ℝ ↦ p - q') q := by fun_prop
    have hc1 : ContinuousAt (fun q' : ℝ ↦ 1 - p ^ 2 * q' ^ 2) q := by fun_prop
    have hev : (fun q' ↦ pdOmega γ n ε m p q') =ᶠ[nhds q]
        (fun q' ↦ (q' ^ 2 * pdPoly γ n ε m p - p ^ 2 * pdPoly γ n ε m q') /
          (q' ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q')) := by
      filter_upwards [hcpq.eventually_ne hpq, hc1.eventually_ne h1] with q' hq1 hq2
      exact pdOmega_eq hq1 hq2
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hnum : HasDerivAt (fun q' ↦ q' ^ 2 * pdPoly γ n ε m p - p ^ 2 * pdPoly γ n ε m q')
        (2 * q * pdPoly γ n ε m p - p ^ 2 * Qq) q := by
      have ha : HasDerivAt (fun q' : ℝ ↦ q' ^ 2 * pdPoly γ n ε m p)
          (2 * q * pdPoly γ n ε m p) q := by
        simpa [pow_one] using (hasDerivAt_pow 2 q).mul_const (pdPoly γ n ε m p)
      exact ha.fun_sub ((hasDerivAt_pdPoly γ n ε m q).const_mul (p ^ 2))
    have hden : HasDerivAt (fun q' ↦ q' ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q')
        (4 * q ^ 3 * pdPoly γ n ε m p - Qq) q := by
      have ha : HasDerivAt (fun q' : ℝ ↦ q' ^ 4 * pdPoly γ n ε m p)
          (4 * q ^ 3 * pdPoly γ n ε m p) q := by
        simpa using (hasDerivAt_pow 4 q).mul_const (pdPoly γ n ε m p)
      exact ha.fun_sub (hasDerivAt_pdPoly γ n ε m q)
    exact hnum.fun_div hden hU
  have hωp : HasDerivAt (fun p' ↦ pdOmega γ n ε m p' q)
      (((q ^ 2 * Pp - 2 * p * pdPoly γ n ε m q) *
          (q ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q) -
        (q ^ 2 * pdPoly γ n ε m p - p ^ 2 * pdPoly γ n ε m q) *
          (q ^ 4 * Pp)) /
        (q ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q) ^ 2) p := by
    have hcpq : ContinuousAt (fun p' : ℝ ↦ p' - q) p := by fun_prop
    have hc1 : ContinuousAt (fun p' : ℝ ↦ 1 - p' ^ 2 * q ^ 2) p := by fun_prop
    have hev : (fun p' ↦ pdOmega γ n ε m p' q) =ᶠ[nhds p]
        (fun p' ↦ (q ^ 2 * pdPoly γ n ε m p' - p' ^ 2 * pdPoly γ n ε m q) /
          (q ^ 4 * pdPoly γ n ε m p' - pdPoly γ n ε m q)) := by
      filter_upwards [hcpq.eventually_ne hpq, hc1.eventually_ne h1] with p' hp1 hp2
      exact pdOmega_eq hp1 hp2
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hnum : HasDerivAt (fun p' ↦ q ^ 2 * pdPoly γ n ε m p' - p' ^ 2 * pdPoly γ n ε m q)
        (q ^ 2 * Pp - 2 * p * pdPoly γ n ε m q) p := by
      have hb : HasDerivAt (fun p' : ℝ ↦ p' ^ 2 * pdPoly γ n ε m q)
          (2 * p * pdPoly γ n ε m q) p := by
        simpa [pow_one] using (hasDerivAt_pow 2 p).mul_const (pdPoly γ n ε m q)
      exact ((hasDerivAt_pdPoly γ n ε m p).const_mul (q ^ 2)).fun_sub hb
    have hden : HasDerivAt (fun p' ↦ q ^ 4 * pdPoly γ n ε m p' - pdPoly γ n ε m q)
        (q ^ 4 * Pp) p :=
      ((hasDerivAt_pdPoly γ n ε m p).const_mul (q ^ 4)).sub_const (pdPoly γ n ε m q)
    exact hnum.fun_div hden hU
  have hf : pdGram γ n ε m p q 0 0 =
      (q ^ 4 * pdPoly γ n ε m p - pdPoly γ n ε m q) / ((p - q) ^ 2 * (1 - p ^ 2 * q ^ 2)) := by
    simp [pdGram_def]
  rw [hψp.deriv, hψq.deriv, hωq.deriv, hωp.deriv, hf]
  constructor
  · field_simp [hpq, h1, hP, hU]
    dsimp [Qq]
    rw [pdF_def, pdPoly_def, pdPoly_def]
    ring
  · field_simp [hpq, h1, hQ, hU]
    dsimp [Pp]
    rw [pdF_def, pdPoly_def, pdPoly_def]
    ring

/-- Rod kernel on `P(p) = 0`: `p² ∂_τ + ∂_φ` lies in the kernel of `pdGram`. -/
theorem pdGram_mulVec_P_zero {γ n ε m p q : ℝ} (hP : pdPoly γ n ε m p = 0) :
    pdGram γ n ε m p q *ᵥ ![p ^ 2, 1] = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pdGram_def, hP] <;>
    ring

/-- Rod kernel on `Q(q) = 0`: `∂_τ + q² ∂_φ` lies in the kernel of `pdGram`. -/
theorem pdGram_mulVec_Q_zero {γ n ε m p q : ℝ} (hQ : pdPoly γ n ε m q = 0) :
    pdGram γ n ε m p q *ᵥ ![1, q ^ 2] = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pdGram_def, hQ] <;>
    ring

/-- **Erratum 9** (`SomeRodStructuresRev.tex:1034` vs `955–956`):
Under the sign conditions `α β < 0, λ μ < 0` of lines 955–956 (also required by the twist
potential (71)–(72)), the vanishing Killing vectors on `P(p) = 0` and `Q(q) = 0` are
`p² ∂_τ + ∂_φ` and `∂_τ + q² ∂_φ` (proved above), rather than `p² ∂_τ - ∂_φ` and
`∂_τ - q² ∂_φ` as written on line 1034. Demonstrated on the regular four-root quartic
`P(t) = (t + 2)(t + 1/2)(t - 2/5)(t - 5/2)` (`γ = 1 > 0`). -/
theorem erratum_pd_rod_kernel_sign :
    let γ : ℝ := 1
    let n : ℝ := -1 / 5
    let ε : ℝ := 21 / 4
    let m : ℝ := -1 / 5
    let p₃ : ℝ := 2 / 5
    let q₀ : ℝ := 1
    pdPoly γ n ε m p₃ = 0 ∧ pdPoly γ n ε m q₀ < 0 ∧
      pdGram γ n ε m p₃ q₀ *ᵥ ![p₃ ^ 2, -1] ≠ 0 ∧
      0 < pdPoly γ n ε m 0 ∧ pdGram γ n ε m 0 p₃ *ᵥ ![1, -(p₃ ^ 2)] ≠ 0 := by
  intro γ n ε m p₃ q₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [γ, n, ε, m, p₃]; rw [pdPoly_def]; norm_num
  · dsimp only [γ, n, ε, m, q₀]; rw [pdPoly_def]; norm_num
  · intro h
    have h0 := congr_fun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pdGram_def, pdPoly_def,
      Pi.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, γ, n, ε, m, p₃, q₀] at h0
    norm_num at h0
  · dsimp only [γ, n, ε, m]; rw [pdPoly_def]; norm_num
  · intro h
    have h0 := congr_fun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pdGram_def, pdPoly_def,
      Pi.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, γ, n, ε, m, p₃] at h0
    norm_num at h0

/-! ### Section 4.9: The Chen–Teo Metric -/

/-- The Chen–Teo quartic metric polynomial `X(x) = a₀ + a₁ x + a₂ x² + a₃ x³ + a₄ x⁴`
(equations (75)–(76)). -/
def ctPoly (a₀ a₁ a₂ a₃ a₄ x : ℝ) : ℝ :=
  a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4

theorem ctPoly_def (a₀ a₁ a₂ a₃ a₄ x : ℝ) :
    ctPoly a₀ a₁ a₂ a₃ a₄ x = a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 := by rfl

/-- The Chen–Teo function `F = x² Y - y² X` (equation (77)). -/
def ctF (a₀ a₁ a₂ a₃ a₄ x y : ℝ) : ℝ :=
  x ^ 2 * ctPoly a₀ a₁ a₂ a₃ a₄ y - y ^ 2 * ctPoly a₀ a₁ a₂ a₃ a₄ x

theorem ctF_def (a₀ a₁ a₂ a₃ a₄ x y : ℝ) :
    ctF a₀ a₁ a₂ a₃ a₄ x y =
      x ^ 2 * ctPoly a₀ a₁ a₂ a₃ a₄ y - y ^ 2 * ctPoly a₀ a₁ a₂ a₃ a₄ x := by
  rfl

/-- The Chen–Teo function `H` (equation (78)). -/
def ctH (ν a₀ a₁ a₃ a₄ x y : ℝ) : ℝ :=
  (ν * x + y) *
    ((ν * x - y) * (a₁ - a₃ * x * y) - 2 * (1 - ν) * (a₀ - a₄ * x ^ 2 * y ^ 2))

theorem ctH_def (ν a₀ a₁ a₃ a₄ x y : ℝ) :
    ctH ν a₀ a₁ a₃ a₄ x y =
      (ν * x + y) *
        ((ν * x - y) * (a₁ - a₃ * x * y) - 2 * (1 - ν) * (a₀ - a₄ * x ^ 2 * y ^ 2)) := by rfl

/-- The Chen–Teo function `G` (equation (79)). -/
def ctG (ν a₀ a₁ a₂ a₃ a₄ x y : ℝ) : ℝ :=
  (ν ^ 2 * a₀ + 2 * ν * a₃ * y ^ 3 + 2 * ν * a₄ * y ^ 4 - a₄ * y ^ 4) *
      ctPoly a₀ a₁ a₂ a₃ a₄ x +
    (a₀ - 2 * ν * a₀ - 2 * ν * a₁ * x - ν ^ 2 * a₄ * x ^ 4) *
      ctPoly a₀ a₁ a₂ a₃ a₄ y

theorem ctG_def (ν a₀ a₁ a₂ a₃ a₄ x y : ℝ) :
    ctG ν a₀ a₁ a₂ a₃ a₄ x y =
      (ν ^ 2 * a₀ + 2 * ν * a₃ * y ^ 3 + 2 * ν * a₄ * y ^ 4 - a₄ * y ^ 4) *
          ctPoly a₀ a₁ a₂ a₃ a₄ x +
        (a₀ - 2 * ν * a₀ - 2 * ν * a₁ * x - ν ^ 2 * a₄ * x ^ 4) *
          ctPoly a₀ a₁ a₂ a₃ a₄ y := by rfl

/-- The Riemannian `2 × 2` Gram matrix `J` for the Chen–Teo metric (equation (74)). -/
def ctGram (k ν a₀ a₁ a₂ a₃ a₄ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let X := ctPoly a₀ a₁ a₂ a₃ a₄ x
  let Y := ctPoly a₀ a₁ a₂ a₃ a₄ y
  let F := ctF a₀ a₁ a₂ a₃ a₄ x y
  let H := ctH ν a₀ a₁ a₃ a₄ x y
  let G := ctG ν a₀ a₁ a₂ a₃ a₄ x y
  !![F / ((x - y) * H), G / ((x - y) * H);
     G / ((x - y) * H),
     G ^ 2 / ((x - y) * H * F) - (k * H / (x - y) ^ 3) * (X * Y / (k * F))]

theorem ctGram_def (k ν a₀ a₁ a₂ a₃ a₄ x y : ℝ) :
    ctGram k ν a₀ a₁ a₂ a₃ a₄ x y =
      !![ctF a₀ a₁ a₂ a₃ a₄ x y / ((x - y) * ctH ν a₀ a₁ a₃ a₄ x y),
         ctG ν a₀ a₁ a₂ a₃ a₄ x y / ((x - y) * ctH ν a₀ a₁ a₃ a₄ x y);
         ctG ν a₀ a₁ a₂ a₃ a₄ x y / ((x - y) * ctH ν a₀ a₁ a₃ a₄ x y),
         ctG ν a₀ a₁ a₂ a₃ a₄ x y ^ 2 /
             ((x - y) * ctH ν a₀ a₁ a₃ a₄ x y * ctF a₀ a₁ a₂ a₃ a₄ x y) -
           (k * ctH ν a₀ a₁ a₃ a₄ x y / (x - y) ^ 3) *
             (ctPoly a₀ a₁ a₂ a₃ a₄ x * ctPoly a₀ a₁ a₂ a₃ a₄ y /
               (k * ctF a₀ a₁ a₂ a₃ a₄ x y))] := by rfl

/-- Rotation function `ω = -(J 0 1) / (J 0 0)` for the Chen–Teo metric. -/
def ctOmega (k ν a₀ a₁ a₂ a₃ a₄ x y : ℝ) : ℝ :=
  -(ctGram k ν a₀ a₁ a₂ a₃ a₄ x y 0 1) / ctGram k ν a₀ a₁ a₂ a₃ a₄ x y 0 0

theorem ctOmega_def (k ν a₀ a₁ a₂ a₃ a₄ x y : ℝ) :
    ctOmega k ν a₀ a₁ a₂ a₃ a₄ x y =
      -(ctGram k ν a₀ a₁ a₂ a₃ a₄ x y 0 1) / ctGram k ν a₀ a₁ a₂ a₃ a₄ x y 0 0 := by rfl

/-- Determinant of `ctGram`: `det J = -X Y / (x - y)⁴` (equation (80)). -/
theorem det_ctGram {k ν a₀ a₁ a₂ a₃ a₄ x y : ℝ} (hk : k ≠ 0) (hxy : x - y ≠ 0)
    (hH : ctH ν a₀ a₁ a₃ a₄ x y ≠ 0) (hF : ctF a₀ a₁ a₂ a₃ a₄ x y ≠ 0) :
    (ctGram k ν a₀ a₁ a₂ a₃ a₄ x y).det =
      -(ctPoly a₀ a₁ a₂ a₃ a₄ x * ctPoly a₀ a₁ a₂ a₃ a₄ y) / (x - y) ^ 4 := by
  rw [ctGram_def, Matrix.det_fin_two_of]
  field_simp [hk, hxy, hH, hF]
  ring

/-- The Weyl–Papapetrou axial coordinate `z` for the Chen–Teo metric (equation (80)). -/
def ctZ (a₀ a₁ a₂ a₃ a₄ x y : ℝ) : ℝ :=
  (2 * (a₀ + a₂ * x * y + a₄ * x ^ 2 * y ^ 2) + (x + y) * (a₁ + a₃ * x * y)) /
    (2 * (x - y) ^ 2)

theorem ctZ_def (a₀ a₁ a₂ a₃ a₄ x y : ℝ) :
    ctZ a₀ a₁ a₂ a₃ a₄ x y =
      (2 * (a₀ + a₂ * x * y + a₄ * x ^ 2 * y ^ 2) + (x + y) * (a₁ + a₃ * x * y)) /
        (2 * (x - y) ^ 2) := by rfl

/-- `ctZ` is symmetric in `x` and `y`. -/
theorem ctZ_symm (a₀ a₁ a₂ a₃ a₄ x y : ℝ) :
    ctZ a₀ a₁ a₂ a₃ a₄ x y = ctZ a₀ a₁ a₂ a₃ a₄ y x := by
  rw [ctZ_def, ctZ_def]
  congr 1 <;> ring

/-- Möbius reduction of `ctZ` on the top rod `y = x₂` where `Y(x₂) = 0` (Section 4.9). -/
theorem ctZ_on_y_root {a₀ a₁ a₂ a₃ a₄ x x₂ : ℝ} (hY : ctPoly a₀ a₁ a₂ a₃ a₄ x₂ = 0)
    (hxy : x - x₂ ≠ 0) :
    ctZ a₀ a₁ a₂ a₃ a₄ x x₂ =
      ((a₁ + 2 * a₂ * x₂ + 2 * a₃ * x₂ ^ 2 + 2 * a₄ * x₂ ^ 3) +
        x * (a₃ * x₂ + 2 * a₄ * x₂ ^ 2)) / (2 * (x - x₂)) := by
  rw [ctPoly_def] at hY
  rw [ctZ_def]
  field_simp [hxy]
  linear_combination 2 * hY

/-- Möbius reduction of `ctZ` on the bottom rod `x = x₂` where `X(x₂) = 0` (Section 4.9). -/
theorem ctZ_on_x_root {a₀ a₁ a₂ a₃ a₄ x₂ y : ℝ} (hX : ctPoly a₀ a₁ a₂ a₃ a₄ x₂ = 0)
    (hyx : y - x₂ ≠ 0) :
    ctZ a₀ a₁ a₂ a₃ a₄ x₂ y =
      ((a₁ + 2 * a₂ * x₂ + 2 * a₃ * x₂ ^ 2 + 2 * a₄ * x₂ ^ 3) +
        y * (a₃ * x₂ + 2 * a₄ * x₂ ^ 2)) / (2 * (y - x₂)) := by
  rw [ctZ_symm]
  exact ctZ_on_y_root hX hyx

/-- Node `z`-value formula for the Chen–Teo metric (Section 4.9):
whenever `X(x) = 0` and `Y(y) = 0` with `x ≠ y`,
`z(x, y) = -(1 / 2) (a₂ + a₃ (x + y) + a₄ (x + y)²)`. -/
theorem ctZ_at_node {a₀ a₁ a₂ a₃ a₄ x y : ℝ} (hX : ctPoly a₀ a₁ a₂ a₃ a₄ x = 0)
    (hY : ctPoly a₀ a₁ a₂ a₃ a₄ y = 0) (hxy : x ≠ y) :
    ctZ a₀ a₁ a₂ a₃ a₄ x y = -(1 / 2 : ℝ) * (a₂ + a₃ * (x + y) + a₄ * (x + y) ^ 2) := by
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [ctZ_on_y_root hY hne]
  rw [ctPoly_def] at hX hY
  have hdiff : a₁ + a₂ * (x + y) + a₃ * (x ^ 2 + x * y + y ^ 2) +
      a₄ * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) = 0 := by
    have h1 : (x - y) * (a₁ + a₂ * (x + y) + a₃ * (x ^ 2 + x * y + y ^ 2) +
        a₄ * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3)) = 0 := by
      linear_combination hX - hY
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hne
    · exact h
  field_simp [hne]
  linear_combination hdiff

/-- Ordering `z₃ > z₁` of the topmost and bottom-most Chen–Teo nodes for ordered roots
`x₁ < x₂ < 0 < x₃ < x₄` with `a₄ > 0` (Section 4.9). -/
theorem ctZ_node_order {a₀ a₁ a₂ a₃ a₄ x₁ x₂ x₃ x₄ : ℝ} (ha₄ : 0 < a₄)
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (hfac : ∀ x : ℝ, ctPoly a₀ a₁ a₂ a₃ a₄ x =
      a₄ * (x - x₁) * (x - x₂) * (x - x₃) * (x - x₄)) :
    ctZ a₀ a₁ a₂ a₃ a₄ x₂ x₁ < ctZ a₀ a₁ a₂ a₃ a₄ x₃ x₂ := by
  have hX1 : ctPoly a₀ a₁ a₂ a₃ a₄ x₁ = 0 := by rw [hfac]; ring
  have hX2 : ctPoly a₀ a₁ a₂ a₃ a₄ x₂ = 0 := by rw [hfac]; ring
  have hX3 : ctPoly a₀ a₁ a₂ a₃ a₄ x₃ = 0 := by rw [hfac]; ring
  rw [ctZ_at_node hX2 hX1 h12.ne', ctZ_at_node hX3 hX2 h23.ne']
  have ha3 : a₃ = -a₄ * (x₁ + x₂ + x₃ + x₄) := by
    have h0 := hfac 0
    have h1 := hfac 1
    have hm1 := hfac (-1)
    have h2 := hfac 2
    have hm2 := hfac (-2)
    rw [ctPoly_def] at h0 h1 hm1 h2 hm2
    linarith
  have hdiff :
      -(1 / 2 : ℝ) * (a₂ + a₃ * (x₃ + x₂) + a₄ * (x₃ + x₂) ^ 2) -
        (-(1 / 2 : ℝ) * (a₂ + a₃ * (x₂ + x₁) + a₄ * (x₂ + x₁) ^ 2)) =
      (a₄ / 2) * (x₃ - x₁) * (x₄ - x₂) := by
    rw [ha3]
    ring
  have hpos : 0 < (a₄ / 2) * (x₃ - x₁) * (x₄ - x₂) := by
    have h13 : 0 < x₃ - x₁ := by linarith
    have h24 : 0 < x₄ - x₂ := by linarith
    positivity
  linarith

/-- Numerator of the Chen–Teo twist potential (81). -/
def ctPsiNum (ν a₀ a₁ a₃ a₄ x y : ℝ) : ℝ :=
  a₀ * y + (2 * ν - 1) * a₀ * x + (a₁ * ν - a₄ * y ^ 3) * x ^ 2 +
    (-ν * a₃ * y - 2 * ν * a₄ * y ^ 2 + a₄ * y ^ 2) * x ^ 3

theorem ctPsiNum_def (ν a₀ a₁ a₃ a₄ x y : ℝ) :
    ctPsiNum ν a₀ a₁ a₃ a₄ x y =
      a₀ * y + (2 * ν - 1) * a₀ * x + (a₁ * ν - a₄ * y ^ 3) * x ^ 2 +
        (-ν * a₃ * y - 2 * ν * a₄ * y ^ 2 + a₄ * y ^ 2) * x ^ 3 := by rfl

/-- The Chen–Teo twist potential `ψ` for `K = ∂_τ` (equation (81)). -/
def ctPsi (ν a₀ a₁ a₃ a₄ x y : ℝ) : ℝ :=
  ctPsiNum ν a₀ a₁ a₃ a₄ x y / ctH ν a₀ a₁ a₃ a₄ x y

theorem ctPsi_def (ν a₀ a₁ a₃ a₄ x y : ℝ) :
    ctPsi ν a₀ a₁ a₃ a₄ x y = ctPsiNum ν a₀ a₁ a₃ a₄ x y / ctH ν a₀ a₁ a₃ a₄ x y := by rfl

private lemma ctOmega_eq {k ν a₀ a₁ a₂ a₃ a₄ x y : ℝ} (hxy : x - y ≠ 0)
    (hH : ctH ν a₀ a₁ a₃ a₄ x y ≠ 0) :
    ctOmega k ν a₀ a₁ a₂ a₃ a₄ x y =
      -(ctG ν a₀ a₁ a₂ a₃ a₄ x y) / ctF a₀ a₁ a₂ a₃ a₄ x y := by
  have hD : (x - y) * ctH ν a₀ a₁ a₃ a₄ x y ≠ 0 := mul_ne_zero hxy hH
  rw [ctOmega_def, ctGram_def]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← neg_div, div_div_div_cancel_right₀ hD]

private lemma hasDerivAt_ctPoly (a₀ a₁ a₂ a₃ a₄ x : ℝ) :
    HasDerivAt (ctPoly a₀ a₁ a₂ a₃ a₄)
      (a₁ + 2 * a₂ * x + 3 * a₃ * x ^ 2 + 4 * a₄ * x ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a₀ + a₁ * t) a₁ x := by
    simpa using ((hasDerivAt_id' x).const_mul a₁).const_add a₀
  have h2 : HasDerivAt (fun t : ℝ ↦ a₂ * t ^ 2) (2 * a₂ * x) x := by
    simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_pow 2 x).const_mul a₂
  have h3 : HasDerivAt (fun t : ℝ ↦ a₃ * t ^ 3) (3 * a₃ * x ^ 2) x := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_pow 3 x).const_mul a₃
  have h4 : HasDerivAt (fun t : ℝ ↦ a₄ * t ^ 4) (4 * a₄ * x ^ 3) x := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_pow 4 x).const_mul a₄
  have heq : ctPoly a₀ a₁ a₂ a₃ a₄ =
      fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 :=
    funext (ctPoly_def a₀ a₁ a₂ a₃ a₄)
  rw [heq]
  exact ((h1.fun_add h2).fun_add h3).fun_add h4

/-- The Chen–Teo twist potential `ctPsi` (81) satisfies both `(x, y)` twist PDEs
`∂_x ψ = -(f² (x - y)² / X) ∂_y ω` and `∂_y ψ = -(f² (x - y)² / Y) ∂_x ω`. -/
theorem ctPsi_twist_pdes {ν a₀ a₁ a₂ a₃ a₄ x y : ℝ} (hxy : x - y ≠ 0)
    (hX : ctPoly a₀ a₁ a₂ a₃ a₄ x ≠ 0) (hY : ctPoly a₀ a₁ a₂ a₃ a₄ y ≠ 0)
    (hH : ctH ν a₀ a₁ a₃ a₄ x y ≠ 0) (hF : ctF a₀ a₁ a₂ a₃ a₄ x y ≠ 0) :
    deriv (fun x' ↦ ctPsi ν a₀ a₁ a₃ a₄ x' y) x =
      -(ctGram 1 ν a₀ a₁ a₂ a₃ a₄ x y 0 0 ^ 2 * (x - y) ^ 2 / ctPoly a₀ a₁ a₂ a₃ a₄ x) *
        deriv (fun y' ↦ ctOmega 1 ν a₀ a₁ a₂ a₃ a₄ x y') y ∧
    deriv (fun y' ↦ ctPsi ν a₀ a₁ a₃ a₄ x y') y =
      -(ctGram 1 ν a₀ a₁ a₂ a₃ a₄ x y 0 0 ^ 2 * (x - y) ^ 2 / ctPoly a₀ a₁ a₂ a₃ a₄ y) *
        deriv (fun x' ↦ ctOmega 1 ν a₀ a₁ a₂ a₃ a₄ x' y) x := by
  let X := ctPoly a₀ a₁ a₂ a₃ a₄ x
  let Y := ctPoly a₀ a₁ a₂ a₃ a₄ y
  let Xp := a₁ + 2 * a₂ * x + 3 * a₃ * x ^ 2 + 4 * a₄ * x ^ 3
  let Yp := a₁ + 2 * a₂ * y + 3 * a₃ * y ^ 2 + 4 * a₄ * y ^ 3
  let Nx := (2 * ν - 1) * a₀ + 2 * (a₁ * ν - a₄ * y ^ 3) * x +
    3 * (-ν * a₃ * y - 2 * ν * a₄ * y ^ 2 + a₄ * y ^ 2) * x ^ 2
  let Ny := a₀ - 3 * a₄ * y ^ 2 * x ^ 2 +
    (-ν * a₃ - 4 * ν * a₄ * y + 2 * a₄ * y) * x ^ 3
  let Hx := ν * ((ν * x - y) * (a₁ - a₃ * x * y) - 2 * (1 - ν) * (a₀ - a₄ * x ^ 2 * y ^ 2)) +
    (ν * x + y) * (ν * (a₁ - a₃ * x * y) + (ν * x - y) * (-a₃ * y) +
      4 * (1 - ν) * a₄ * x * y ^ 2)
  let Hy := ((ν * x - y) * (a₁ - a₃ * x * y) - 2 * (1 - ν) * (a₀ - a₄ * x ^ 2 * y ^ 2)) +
    (ν * x + y) * (-(a₁ - a₃ * x * y) + (ν * x - y) * (-a₃ * x) +
      4 * (1 - ν) * a₄ * x ^ 2 * y)
  let Fx := 2 * x * Y - y ^ 2 * Xp
  let Fy := x ^ 2 * Yp - 2 * y * X
  let Gx := (ν ^ 2 * a₀ + 2 * ν * a₃ * y ^ 3 + 2 * ν * a₄ * y ^ 4 - a₄ * y ^ 4) * Xp +
    (-2 * ν * a₁ - 4 * ν ^ 2 * a₄ * x ^ 3) * Y
  let Gy := (6 * ν * a₃ * y ^ 2 + 8 * ν * a₄ * y ^ 3 - 4 * a₄ * y ^ 3) * X +
    (a₀ - 2 * ν * a₀ - 2 * ν * a₁ * x - ν ^ 2 * a₄ * x ^ 4) * Yp
  have hNx : HasDerivAt (fun x' ↦ ctPsiNum ν a₀ a₁ a₃ a₄ x' y) Nx x := by
    simp only [ctPsiNum_def]
    have h1 : HasDerivAt (fun x' : ℝ ↦ a₀ * y + (2 * ν - 1) * a₀ * x') ((2 * ν - 1) * a₀) x := by
      simpa using ((hasDerivAt_id' x).const_mul ((2 * ν - 1) * a₀)).const_add (a₀ * y)
    have h2 : HasDerivAt (fun x' : ℝ ↦ (a₁ * ν - a₄ * y ^ 3) * x' ^ 2)
        (2 * (a₁ * ν - a₄ * y ^ 3) * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (a₁ * ν - a₄ * y ^ 3)
      convert h using 1; ring
    have h3 : HasDerivAt
        (fun x' : ℝ ↦ (-ν * a₃ * y - 2 * ν * a₄ * y ^ 2 + a₄ * y ^ 2) * x' ^ 3)
        (3 * (-ν * a₃ * y - 2 * ν * a₄ * y ^ 2 + a₄ * y ^ 2) * x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).const_mul (-ν * a₃ * y - 2 * ν * a₄ * y ^ 2 + a₄ * y ^ 2)
      convert h using 1; ring
    exact (h1.fun_add h2).fun_add h3
  have hNy : HasDerivAt (fun y' ↦ ctPsiNum ν a₀ a₁ a₃ a₄ x y') Ny y := by
    simp only [ctPsiNum_def]
    have h1 : HasDerivAt (fun y' : ℝ ↦ a₀ * y' + (2 * ν - 1) * a₀ * x) a₀ y := by
      simpa using ((hasDerivAt_id' y).const_mul a₀).add_const ((2 * ν - 1) * a₀ * x)
    have h2 : HasDerivAt (fun y' : ℝ ↦ (a₁ * ν - a₄ * y' ^ 3) * x ^ 2)
        (-3 * a₄ * y ^ 2 * x ^ 2) y := by
      have h := ((hasDerivAt_const y (a₁ * ν)).fun_sub
        ((hasDerivAt_pow 3 y).const_mul a₄)).mul_const (x ^ 2)
      convert h using 1; ring
    have h3 : HasDerivAt
        (fun y' : ℝ ↦ (-ν * a₃ * y' - 2 * ν * a₄ * y' ^ 2 + a₄ * y' ^ 2) * x ^ 3)
        ((-ν * a₃ - 4 * ν * a₄ * y + 2 * a₄ * y) * x ^ 3) y := by
      have ha : HasDerivAt (fun y' : ℝ ↦ -ν * a₃ * y') (-ν * a₃) y := by
        simpa using (hasDerivAt_id' y).const_mul (-ν * a₃)
      have hb : HasDerivAt (fun y' : ℝ ↦ 2 * ν * a₄ * y' ^ 2) (4 * ν * a₄ * y) y := by
        have h := (hasDerivAt_pow 2 y).const_mul (2 * ν * a₄)
        convert h using 1; ring
      have hc : HasDerivAt (fun y' : ℝ ↦ a₄ * y' ^ 2) (2 * a₄ * y) y := by
        have h := (hasDerivAt_pow 2 y).const_mul a₄
        convert h using 1; ring
      exact ((ha.fun_sub hb).fun_add hc).mul_const (x ^ 3)
    have htot := (h1.fun_add h2).fun_add h3
    convert htot using 1; ring
  have hHx : HasDerivAt (fun x' ↦ ctH ν a₀ a₁ a₃ a₄ x' y) Hx x := by
    simp only [ctH_def]
    have ha : HasDerivAt (fun x' : ℝ ↦ ν * x' + y) ν x := by
      simpa using ((hasDerivAt_id' x).const_mul ν).add_const y
    have hb1 : HasDerivAt (fun x' : ℝ ↦ ν * x' - y) ν x := by
      simpa using ((hasDerivAt_id' x).const_mul ν).sub_const y
    have hb2 : HasDerivAt (fun x' : ℝ ↦ a₁ - a₃ * x' * y) (-a₃ * y) x := by
      have h := (hasDerivAt_const x a₁).fun_sub (((hasDerivAt_id' x).const_mul a₃).mul_const y)
      convert h using 1; ring
    have hb3 : HasDerivAt (fun x' : ℝ ↦ 2 * (1 - ν) * (a₀ - a₄ * x' ^ 2 * y ^ 2))
        (-4 * (1 - ν) * a₄ * x * y ^ 2) x := by
      have h := ((hasDerivAt_const x a₀).fun_sub
        (((hasDerivAt_pow 2 x).const_mul a₄).mul_const (y ^ 2))).const_mul (2 * (1 - ν))
      convert h using 1; ring
    have htot := ha.fun_mul ((hb1.fun_mul hb2).fun_sub hb3)
    convert htot using 1; ring
  have hHy : HasDerivAt (fun y' ↦ ctH ν a₀ a₁ a₃ a₄ x y') Hy y := by
    simp only [ctH_def]
    have ha : HasDerivAt (fun y' : ℝ ↦ ν * x + y') 1 y := (hasDerivAt_id' y).const_add (ν * x)
    have hb1 : HasDerivAt (fun y' : ℝ ↦ ν * x - y') (-1) y := by
      simpa using (hasDerivAt_id' y).const_sub (ν * x)
    have hb2 : HasDerivAt (fun y' : ℝ ↦ a₁ - a₃ * x * y') (-a₃ * x) y := by
      have h := (hasDerivAt_const y a₁).fun_sub ((hasDerivAt_id' y).const_mul (a₃ * x))
      convert h using 1; ring
    have hb3 : HasDerivAt (fun y' : ℝ ↦ 2 * (1 - ν) * (a₀ - a₄ * x ^ 2 * y' ^ 2))
        (-4 * (1 - ν) * a₄ * x ^ 2 * y) y := by
      have h := ((hasDerivAt_const y a₀).fun_sub
        ((hasDerivAt_pow 2 y).const_mul (a₄ * x ^ 2))).const_mul (2 * (1 - ν))
      convert h using 1; ring
    have htot := ha.fun_mul ((hb1.fun_mul hb2).fun_sub hb3)
    convert htot using 1; ring
  have hFx : HasDerivAt (fun x' ↦ ctF a₀ a₁ a₂ a₃ a₄ x' y) Fx x := by
    simp only [ctF_def]
    have ha : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 * Y) (2 * x * Y) x := by
      simpa [pow_one] using (hasDerivAt_pow 2 x).mul_const Y
    exact ha.fun_sub ((hasDerivAt_ctPoly a₀ a₁ a₂ a₃ a₄ x).const_mul (y ^ 2))
  have hFy : HasDerivAt (fun y' ↦ ctF a₀ a₁ a₂ a₃ a₄ x y') Fy y := by
    simp only [ctF_def]
    have hb : HasDerivAt (fun y' : ℝ ↦ y' ^ 2 * X) (2 * y * X) y := by
      simpa [pow_one] using (hasDerivAt_pow 2 y).mul_const X
    exact ((hasDerivAt_ctPoly a₀ a₁ a₂ a₃ a₄ y).const_mul (x ^ 2)).fun_sub hb
  have hGx : HasDerivAt (fun x' ↦ ctG ν a₀ a₁ a₂ a₃ a₄ x' y) Gx x := by
    simp only [ctG_def]
    have ha := (hasDerivAt_ctPoly a₀ a₁ a₂ a₃ a₄ x).const_mul
      (ν ^ 2 * a₀ + 2 * ν * a₃ * y ^ 3 + 2 * ν * a₄ * y ^ 4 - a₄ * y ^ 4)
    have hb1 : HasDerivAt (fun x' : ℝ ↦ a₀ - 2 * ν * a₀ - 2 * ν * a₁ * x') (-2 * ν * a₁) x := by
      have h := (hasDerivAt_const x (a₀ - 2 * ν * a₀)).fun_sub
        ((hasDerivAt_id' x).const_mul (2 * ν * a₁))
      convert h using 1; ring
    have hb2 : HasDerivAt (fun x' : ℝ ↦ ν ^ 2 * a₄ * x' ^ 4) (4 * ν ^ 2 * a₄ * x ^ 3) x := by
      have h := (hasDerivAt_pow 4 x).const_mul (ν ^ 2 * a₄)
      convert h using 1; ring
    exact ha.fun_add ((hb1.fun_sub hb2).mul_const Y)
  have hGy : HasDerivAt (fun y' ↦ ctG ν a₀ a₁ a₂ a₃ a₄ x y') Gy y := by
    simp only [ctG_def]
    have ha1 : HasDerivAt (fun y' : ℝ ↦ ν ^ 2 * a₀ + 2 * ν * a₃ * y' ^ 3)
        (6 * ν * a₃ * y ^ 2) y := by
      have h := ((hasDerivAt_pow 3 y).const_mul (2 * ν * a₃)).const_add (ν ^ 2 * a₀)
      convert h using 1; ring
    have ha2 : HasDerivAt (fun y' : ℝ ↦ 2 * ν * a₄ * y' ^ 4) (8 * ν * a₄ * y ^ 3) y := by
      have h := (hasDerivAt_pow 4 y).const_mul (2 * ν * a₄)
      convert h using 1; ring
    have ha3 : HasDerivAt (fun y' : ℝ ↦ a₄ * y' ^ 4) (4 * a₄ * y ^ 3) y := by
      have h := (hasDerivAt_pow 4 y).const_mul a₄
      convert h using 1; ring
    have hb := (hasDerivAt_ctPoly a₀ a₁ a₂ a₃ a₄ y).const_mul
      (a₀ - 2 * ν * a₀ - 2 * ν * a₁ * x - ν ^ 2 * a₄ * x ^ 4)
    exact (((ha1.fun_add ha2).fun_sub ha3).mul_const X).fun_add hb
  have hψx : HasDerivAt (fun x' ↦ ctPsi ν a₀ a₁ a₃ a₄ x' y)
      ((Nx * ctH ν a₀ a₁ a₃ a₄ x y - ctPsiNum ν a₀ a₁ a₃ a₄ x y * Hx) /
        ctH ν a₀ a₁ a₃ a₄ x y ^ 2) x := by
    simp only [ctPsi_def]
    exact hNx.fun_div hHx hH
  have hψy : HasDerivAt (fun y' ↦ ctPsi ν a₀ a₁ a₃ a₄ x y')
      ((Ny * ctH ν a₀ a₁ a₃ a₄ x y - ctPsiNum ν a₀ a₁ a₃ a₄ x y * Hy) /
        ctH ν a₀ a₁ a₃ a₄ x y ^ 2) y := by
    simp only [ctPsi_def]
    exact hNy.fun_div hHy hH
  have hωy : HasDerivAt (fun y' ↦ ctOmega 1 ν a₀ a₁ a₂ a₃ a₄ x y')
      (((-Gy) * ctF a₀ a₁ a₂ a₃ a₄ x y - (-ctG ν a₀ a₁ a₂ a₃ a₄ x y) * Fy) /
        ctF a₀ a₁ a₂ a₃ a₄ x y ^ 2) y := by
    have hc1 : ContinuousAt (fun y' : ℝ ↦ x - y') y := by fun_prop
    have hc2 : ContinuousAt (fun y' ↦ ctH ν a₀ a₁ a₃ a₄ x y') y := hHy.continuousAt
    have hev : (fun y' ↦ ctOmega 1 ν a₀ a₁ a₂ a₃ a₄ x y') =ᶠ[nhds y]
        (fun y' ↦ -(ctG ν a₀ a₁ a₂ a₃ a₄ x y') / ctF a₀ a₁ a₂ a₃ a₄ x y') := by
      filter_upwards [hc1.eventually_ne hxy, hc2.eventually_ne hH] with y' hy1 hy2
      exact ctOmega_eq hy1 hy2
    exact (hGy.fun_neg.fun_div hFy hF).congr_of_eventuallyEq hev
  have hωx : HasDerivAt (fun x' ↦ ctOmega 1 ν a₀ a₁ a₂ a₃ a₄ x' y)
      (((-Gx) * ctF a₀ a₁ a₂ a₃ a₄ x y - (-ctG ν a₀ a₁ a₂ a₃ a₄ x y) * Fx) /
        ctF a₀ a₁ a₂ a₃ a₄ x y ^ 2) x := by
    have hc1 : ContinuousAt (fun x' : ℝ ↦ x' - y) x := by fun_prop
    have hc2 : ContinuousAt (fun x' ↦ ctH ν a₀ a₁ a₃ a₄ x' y) x := hHx.continuousAt
    have hev : (fun x' ↦ ctOmega 1 ν a₀ a₁ a₂ a₃ a₄ x' y) =ᶠ[nhds x]
        (fun x' ↦ -(ctG ν a₀ a₁ a₂ a₃ a₄ x' y) / ctF a₀ a₁ a₂ a₃ a₄ x' y) := by
      filter_upwards [hc1.eventually_ne hxy, hc2.eventually_ne hH] with x' hx1 hx2
      exact ctOmega_eq hx1 hx2
    exact (hGx.fun_neg.fun_div hFx hF).congr_of_eventuallyEq hev
  have hf : ctGram 1 ν a₀ a₁ a₂ a₃ a₄ x y 0 0 =
      ctF a₀ a₁ a₂ a₃ a₄ x y / ((x - y) * ctH ν a₀ a₁ a₃ a₄ x y) := by
    simp [ctGram_def]
  rw [hψx.deriv, hψy.deriv, hωy.deriv, hωx.deriv, hf]
  constructor
  · field_simp [hxy, hX, hH, hF]
    dsimp [Nx, Hx, Fy, Gy, X, Y, Yp]
    rw [ctH_def, ctPsiNum_def, ctF_def, ctG_def, ctPoly_def, ctPoly_def]
    ring
  · field_simp [hxy, hY, hH, hF]
    dsimp [Ny, Hy, Fx, Gx, X, Y, Xp]
    rw [ctH_def, ctPsiNum_def, ctF_def, ctG_def, ctPoly_def, ctPoly_def]
    ring

end

end

end Papers.arxiv_2411_02096

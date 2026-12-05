module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toon Ingelaere, Vince Maes, Giovanni
   Samaey, "Cell Escape Probabilities for Markov Processes on a Grid", arXiv:2404.00314 (v1),
   https://arxiv.org/abs/2404.00314v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2404_00314.GeneralFramework

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Escape Probability for Two-Dimensional Triangular and Parallelogrammatic Elements

Formalization of Section 3.2 of Toon Ingelaere, Vince Maes, and Giovanni Samaey,
*Cell Escape Probabilities for Markov Processes on a Grid* (`arXiv:2404.00314v1`).

## Main declarations

- `Papers.arxiv_2404_00314.unitTriangleCell`: reference 2D unit triangle
  $T_2 = \{(\xi_0, \xi_1) \in \mathbb{R}^2 \mid 0 \le \xi_0,\, 0 \le \xi_1,\,
  \xi_0 + \xi_1 \le 1\}$.
- `Papers.arxiv_2404_00314.unitSquareCell`: reference 2D unit square $S_2 = [0, 1]^2$.
- `Papers.arxiv_2404_00314.volume_real_rightTriangle`: exact area
  $\frac{1}{2}\max(0, c - a - b)^2$ of a right-isosceles triangle
  $\{(\xi_0, \xi_1) \mid a \le \xi_0,\, b \le \xi_1,\, \xi_0 + \xi_1 \le c\}$.
- `Papers.arxiv_2404_00314.volume_real_unitTriangleCell_inter_translateBack`: unconditional
  intersection area $V(T_2 \cap (T_2 - \Delta\boldsymbol\xi))$ for any
  $\Delta\boldsymbol\xi \in \mathbb{R}^2$.
- `Papers.arxiv_2404_00314.unitTrianglePiecewiseInterArea`,
  `Papers.arxiv_2404_00314.unitTrianglePiecewiseCondEscapeProb`: four-branch piecewise formulas
  from Section 3.2.1, together with pointwise agreement off the diagonal
  $\Delta\xi_0 + \Delta\xi_1 = 0$, almost-everywhere agreement, and integral equality.
- `Papers.arxiv_2404_00314.volume_real_unitSquareCell_inter_translateBack`,
  `Papers.arxiv_2404_00314.condEscapeProb_unitSquareCell`: intersection area and conditional
  escape probability for the unit square $S_2$.
- `Papers.arxiv_2404_00314.cellMatrix2D`, `Papers.arxiv_2404_00314.cellAffine2D`: affine
  coordinate transformation mapping $T_2$ to $\mathrm{conv}\{A, B, C\}$ and $S_2$ to
  $\mathrm{conv}\{A, B, C, B + C - A\}$, yielding conditional escape probabilities for general
  2D triangles (`condEscapeProb_triangleCell`) and parallelograms
  (`condEscapeProb_parallelogramCell`).

## Source correspondence

- Section 3.2.1 (`\label{sec:cond_escp_prob}`, lines 341–385): affine map
  `\eqref{eq:affine_triangles}`, unit-triangle image `\eqref{eq:356}`, four-branch intersection
  area `\eqref{eq:363}`, unit triangle area `\eqref{eq:372}`, and triangular conditional escape
  probability `\eqref{eq:379}`.
- Section 3.2.2 (`\label{sec:cond_escp_prob}`, lines 388–414): unit-square image `\eqref{eq:392}`,
  intersection area `\eqref{eq:399}`, and parallelogrammatic conditional escape probability
  `\eqref{eq:409}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00314

open MeasureTheory Set
open scoped Matrix

section UnitSquare

/-- Reference two-dimensional unit square $S_2 = [0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquareCell : Set (Fin 2 → ℝ) :=
  {ξ | 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 ∧ 0 ≤ ξ 1 ∧ ξ 1 ≤ 1}

lemma unitSquareCell_def :
    unitSquareCell = {ξ | 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 ∧ 0 ≤ ξ 1 ∧ ξ 1 ≤ 1} := rfl

@[simp]
lemma mem_unitSquareCell {ξ : Fin 2 → ℝ} :
    ξ ∈ unitSquareCell ↔ 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 ∧ 0 ≤ ξ 1 ∧ ξ 1 ≤ 1 := Iff.rfl

private def box2D (a₀ b₀ a₁ b₁ : ℝ) : Set (Fin 2 → ℝ) :=
  {ξ | a₀ ≤ ξ 0 ∧ ξ 0 ≤ b₀ ∧ a₁ ≤ ξ 1 ∧ ξ 1 ≤ b₁}

private lemma box2D_eq_univ_pi (a₀ b₀ a₁ b₁ : ℝ) :
    box2D a₀ b₀ a₁ b₁ = Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁] := by
  ext ξ
  simp only [box2D, mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc]
  tauto

private lemma measurableSet_box2D (a₀ b₀ a₁ b₁ : ℝ) :
    MeasurableSet (box2D a₀ b₀ a₁ b₁) := by
  rw [box2D_eq_univ_pi]
  refine MeasurableSet.univ_pi fun i ↦ ?_
  fin_cases i <;> exact measurableSet_Icc

private lemma volume_real_box2D (a₀ b₀ a₁ b₁ : ℝ) :
    volume.real (box2D a₀ b₀ a₁ b₁) = max 0 (b₀ - a₀) * max 0 (b₁ - a₁) := by
  rw [box2D_eq_univ_pi, measureReal_def, volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal', max_comm]

private lemma unitSquareCell_eq_box2D : unitSquareCell = box2D 0 1 0 1 := rfl

lemma measurableSet_unitSquareCell : MeasurableSet unitSquareCell :=
  measurableSet_box2D 0 1 0 1

lemma volume_unitSquareCell_ne_top : volume unitSquareCell ≠ ⊤ := by
  rw [unitSquareCell_eq_box2D, box2D_eq_univ_pi, volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc]

/-- Area of the reference unit square $V(S_2) = 1$. -/
@[simp]
lemma volume_real_unitSquareCell : volume.real unitSquareCell = 1 := by
  rw [unitSquareCell_eq_box2D, volume_real_box2D]
  norm_num

private lemma unitSquareCell_inter_translateBack_eq_box2D (δ : Fin 2 → ℝ) :
    unitSquareCell ∩ translateBack unitSquareCell δ =
      box2D (max 0 (-δ 0)) (min 1 (1 - δ 0)) (max 0 (-δ 1)) (min 1 (1 - δ 1)) := by
  ext ξ
  simp only [mem_inter_iff, mem_unitSquareCell, mem_translateBack, Pi.add_apply, box2D,
    mem_ofPred_eq, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h0a, h0b, h1a, h1b⟩, ⟨h0c, h0d, h1c, h1d⟩⟩
    exact ⟨⟨h0a, by linarith⟩, ⟨h0b, by linarith⟩, ⟨h1a, by linarith⟩, ⟨h1b, by linarith⟩⟩
  · rintro ⟨⟨h0a, h0c⟩, ⟨h0b, h0d⟩, ⟨h1a, h1c⟩, ⟨h1b, h1d⟩⟩
    exact ⟨⟨h0a, h0b, h1a, h1b⟩, ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma min_one_sub_max_zero_neg (t : ℝ) :
    min 1 (1 - t) - max 0 (-t) = 1 - |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos ht, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- Intersection area of the unit square $S_2$ with its backward translate
$S_2 - \Delta\boldsymbol\xi$ (Section 3.2.2):
$V(S_2 \cap (S_2 - \Delta\boldsymbol\xi))
  = \text{if } \max(|\Delta\xi_0|, |\Delta\xi_1|) \le 1 \text{ then }
    (1 - |\Delta\xi_0|)(1 - |\Delta\xi_1|) \text{ else } 0$. -/
theorem volume_real_unitSquareCell_inter_translateBack (δ : Fin 2 → ℝ) :
    volume.real (unitSquareCell ∩ translateBack unitSquareCell δ) =
      if max |δ 0| |δ 1| ≤ 1 then (1 - |δ 0|) * (1 - |δ 1|) else 0 := by
  rw [unitSquareCell_inter_translateBack_eq_box2D, volume_real_box2D,
    min_one_sub_max_zero_neg, min_one_sub_max_zero_neg]
  split_ifs with hδ
  · rw [max_le_iff] at hδ
    have h0 : max 0 (1 - |δ 0|) = 1 - |δ 0| := max_eq_right (by linarith [hδ.1])
    have h1 : max 0 (1 - |δ 1|) = 1 - |δ 1| := max_eq_right (by linarith [hδ.2])
    rw [h0, h1]
  · push Not at hδ
    rw [lt_max_iff] at hδ
    rcases hδ with h0 | h1
    · have h0' : max 0 (1 - |δ 0|) = 0 := max_eq_left (by linarith)
      rw [h0', zero_mul]
    · have h1' : max 0 (1 - |δ 1|) = 0 := max_eq_left (by linarith)
      rw [h1', mul_zero]

/-- Conditional escape probability for the reference unit square $S_2 = [0, 1]^2$
(Section 3.2.2):
$P(\boldsymbol\xi_{k+1} \notin S_2 \mid \boldsymbol\xi_k \in S_2, \Delta\boldsymbol\xi_k)
  = \text{if } \max(|\Delta\xi_0|, |\Delta\xi_1|) \le 1 \text{ then }
    1 - (1 - |\Delta\xi_0|)(1 - |\Delta\xi_1|) \text{ else } 1$. -/
theorem condEscapeProb_unitSquareCell (δ : Fin 2 → ℝ) :
    condEscapeProb unitSquareCell δ =
      if max |δ 0| |δ 1| ≤ 1 then 1 - (1 - |δ 0|) * (1 - |δ 1|) else 1 := by
  rw [condEscapeProb_eq_one_sub_condTransitionProb measurableSet_unitSquareCell
    (by simp) volume_unitSquareCell_ne_top δ,
    condTransitionProb_def, volume_real_unitSquareCell, div_one,
    volume_real_unitSquareCell_inter_translateBack]
  split_ifs <;> ring

end UnitSquare

section UnitTriangle

/-- Reference two-dimensional unit triangle
$T_2 = \{(\xi_0, \xi_1) \in \mathbb{R}^2 \mid 0 \le \xi_0,\, 0 \le \xi_1,\,
\xi_0 + \xi_1 \le 1\}$. -/
def unitTriangleCell : Set (Fin 2 → ℝ) :=
  {ξ | 0 ≤ ξ 0 ∧ 0 ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ 1}

lemma unitTriangleCell_def :
    unitTriangleCell = {ξ | 0 ≤ ξ 0 ∧ 0 ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ 1} := rfl

@[simp]
lemma mem_unitTriangleCell {ξ : Fin 2 → ℝ} :
    ξ ∈ unitTriangleCell ↔ 0 ≤ ξ 0 ∧ 0 ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ 1 := Iff.rfl

private def rightTriangleSet (a b c : ℝ) : Set (Fin 2 → ℝ) :=
  {ξ | a ≤ ξ 0 ∧ b ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ c}

private def rightTriangleProd (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 ≤ c}

private lemma measurableSet_rightTriangleProd (a b c : ℝ) :
    MeasurableSet (rightTriangleProd a b c) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

private lemma measurableSet_rightTriangleSet (a b c : ℝ) :
    MeasurableSet (rightTriangleSet a b c) :=
  (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
      (measurableSet_le ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const))

private lemma unitTriangleCell_eq_rightTriangleSet :
    unitTriangleCell = rightTriangleSet 0 0 1 := rfl

lemma measurableSet_unitTriangleCell : MeasurableSet unitTriangleCell :=
  measurableSet_rightTriangleSet 0 0 1

/-- Exact area of a right-isosceles triangle
$\{(\xi_0, \xi_1) \in \mathbb{R}^2 \mid a \le \xi_0,\, b \le \xi_1,\, \xi_0 + \xi_1 \le c\}$,
computed via Fubini/Tonelli integration on $\mathbb{R} \times \mathbb{R}$. -/
theorem volume_real_rightTriangle (a b c : ℝ) :
    volume.real {ξ : Fin 2 → ℝ | a ≤ ξ 0 ∧ b ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ c} =
      (1 / 2) * (max 0 (c - a - b)) ^ 2 := by
  have h_pre : MeasurableEquiv.finTwoArrow ⁻¹' rightTriangleProd a b c =
      {ξ : Fin 2 → ℝ | a ≤ ξ 0 ∧ b ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ c} := rfl
  have h_vol_eq : volume {ξ : Fin 2 → ℝ | a ≤ ξ 0 ∧ b ≤ ξ 1 ∧ ξ 0 + ξ 1 ≤ c} =
      volume (rightTriangleProd a b c) := by
    rw [← h_pre, (volume_preserving_finTwoArrow ℝ).measure_preimage
      (measurableSet_rightTriangleProd a b c).nullMeasurableSet]
  rw [measureReal_def, h_vol_eq]
  rcases le_or_gt (c - a - b) 0 with h_le | h_gt
  · rw [max_eq_left h_le]
    have h_zero : volume (rightTriangleProd a b c) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_rightTriangleProd a b c)]
      have h_sec0 : ∀ x : ℝ, volume ((fun y ↦ (x, y)) ⁻¹' rightTriangleProd a b c) = 0 := by
        intro x
        by_cases hxa : a ≤ x
        · have h_sub : (fun y ↦ (x, y)) ⁻¹' rightTriangleProd a b c ⊆ {b} := by
            intro y hy
            simp only [mem_preimage, rightTriangleProd, mem_ofPred_eq, mem_singleton_iff] at hy ⊢
            linarith
          exact measure_mono_null h_sub Real.volume_singleton
        · have h_emp : (fun y ↦ (x, y)) ⁻¹' rightTriangleProd a b c = ∅ := by
            ext y
            simp only [mem_preimage, rightTriangleProd, mem_ofPred_eq, mem_empty_iff_false,
              iff_false]
            exact fun hy ↦ hxa hy.1
          rw [h_emp, measure_empty]
      simp_rw [h_sec0]
      simp
    rw [h_zero, ENNReal.toReal_zero]
    ring
  · rw [max_eq_right h_gt.le]
    have h_sec : ∀ x : ℝ,
        volume ((fun y ↦ (x, y)) ⁻¹' rightTriangleProd a b c) =
          (Icc a (c - b)).indicator (fun x ↦ ENNReal.ofReal (c - x - b)) x := by
      intro x
      by_cases hx : x ∈ Icc a (c - b)
      · rw [indicator_of_mem hx]
        have h_eq : (fun y ↦ (x, y)) ⁻¹' rightTriangleProd a b c = Icc b (c - x) := by
          ext y
          simp only [mem_preimage, rightTriangleProd, mem_ofPred_eq, mem_Icc]
          constructor
          · rintro ⟨_, hby, hxy⟩
            exact ⟨hby, by linarith⟩
          · rintro ⟨hby, hcy⟩
            exact ⟨hx.1, hby, le_sub_iff_add_le'.mp hcy⟩
        rw [h_eq, Real.volume_Icc]
      · rw [indicator_of_notMem hx]
        have h_emp : (fun y ↦ (x, y)) ⁻¹' rightTriangleProd a b c = ∅ := by
          ext y
          simp only [mem_preimage, rightTriangleProd, mem_ofPred_eq, mem_empty_iff_false,
            iff_false]
          exact fun ⟨hax, hby, hxy⟩ ↦ hx ⟨hax, by linarith⟩
        rw [h_emp, measure_empty]
    have h_tonelli : volume (rightTriangleProd a b c) =
        ∫⁻ x in Icc a (c - b), ENNReal.ofReal (c - x - b) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_rightTriangleProd a b c)]
      simp_rw [h_sec]
      exact lintegral_indicator measurableSet_Icc _
    have h_cont : Continuous (fun x : ℝ ↦ c - x - b) := by fun_prop
    have h_int_on : IntegrableOn (fun x : ℝ ↦ c - x - b) (Icc a (c - b)) :=
      h_cont.integrableOn_Icc
    have h_nonneg : ∀ᵐ x ∂(volume.restrict (Icc a (c - b))), 0 ≤ c - x - b := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine ae_of_all _ fun x hx ↦ ?_
      linarith [hx.2]
    rw [h_tonelli, ← ofReal_integral_eq_lintegral_ofReal h_int_on h_nonneg,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x hx ↦ by linarith [hx.2]),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have h_deriv : ∀ x ∈ uIcc a (c - b),
        HasDerivAt (fun t : ℝ ↦ -(1 / 2) * (c - t - b) ^ 2) (c - x - b) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ c - t - b) (-1) x := by
        simpa using ((hasDerivAt_const x c).sub (hasDerivAt_id x)).sub_const b
      convert (h1.pow 2).const_mul (-(1 / 2 : ℝ)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (h_cont.intervalIntegrable a (c - b))]
    ring

lemma volume_unitTriangleCell_ne_top : volume unitTriangleCell ≠ ⊤ := by
  have h_sub : unitTriangleCell ⊆ unitSquareCell := by
    intro ξ hξ
    simp only [mem_unitTriangleCell] at hξ
    simp only [mem_unitSquareCell]
    exact ⟨hξ.1, by linarith, hξ.2.1, by linarith⟩
  exact ne_top_of_le_ne_top volume_unitSquareCell_ne_top (measure_mono h_sub)

/-- Area of the reference unit triangle $V(T_2) = 1 / 2$ (Section 3.2.1). -/
@[simp]
lemma volume_real_unitTriangleCell : volume.real unitTriangleCell = 1 / 2 := by
  have h := volume_real_rightTriangle 0 0 1
  simpa [unitTriangleCell] using h

private lemma min_one_sub_eq_one_sub_max_zero (t : ℝ) :
    min 1 (1 - t) = 1 - max 0 t := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht, min_eq_right (by linarith)]
  · rw [max_eq_left ht, min_eq_left (by linarith), sub_zero]

/-- Unconditional intersection area of the unit triangle $T_2$ with its backward translate
$T_2 - \Delta\boldsymbol\xi$ for any displacement $\Delta\boldsymbol\xi \in \mathbb{R}^2$:
$V(T_2 \cap (T_2 - \Delta\boldsymbol\xi))
  = \frac{1}{2}\max(0, 1 - \max(0, \Delta\xi_0 + \Delta\xi_1)
    - \max(0, -\Delta\xi_0) - \max(0, -\Delta\xi_1))^2$. -/
theorem volume_real_unitTriangleCell_inter_translateBack (δ : Fin 2 → ℝ) :
    volume.real (unitTriangleCell ∩ translateBack unitTriangleCell δ) =
      (1 / 2) * (max 0 (1 - max 0 (δ 0 + δ 1) - max 0 (-δ 0) - max 0 (-δ 1))) ^ 2 := by
  have h_set : unitTriangleCell ∩ translateBack unitTriangleCell δ =
      {ξ : Fin 2 → ℝ | max 0 (-δ 0) ≤ ξ 0 ∧ max 0 (-δ 1) ≤ ξ 1 ∧
        ξ 0 + ξ 1 ≤ 1 - max 0 (δ 0 + δ 1)} := by
    ext ξ
    rw [← min_one_sub_eq_one_sub_max_zero]
    simp only [mem_inter_iff, mem_unitTriangleCell, mem_translateBack, Pi.add_apply,
      mem_ofPred_eq, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1, h01⟩, ⟨h0', h1', h01'⟩⟩
      exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩, ⟨h01, by linarith⟩⟩
    · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h01, h01'⟩⟩
      exact ⟨⟨h0, h1, h01⟩, ⟨by linarith, by linarith, by linarith⟩⟩
  rw [h_set, volume_real_rightTriangle]

/-- Unconditional conditional escape probability for the reference unit triangle $T_2$ for any
displacement $\Delta\boldsymbol\xi \in \mathbb{R}^2$. -/
theorem condEscapeProb_unitTriangleCell (δ : Fin 2 → ℝ) :
    condEscapeProb unitTriangleCell δ =
      1 - (max 0 (1 - max 0 (δ 0 + δ 1) - max 0 (-δ 0) - max 0 (-δ 1))) ^ 2 := by
  rw [condEscapeProb_eq_one_sub_condTransitionProb measurableSet_unitTriangleCell
    (by simp) volume_unitTriangleCell_ne_top δ,
    condTransitionProb_def, volume_real_unitTriangleCell,
    volume_real_unitTriangleCell_inter_translateBack]
  ring

/-- Four-branch piecewise intersection area formula $V(T_2 \cap (T_2 - \Delta\boldsymbol\xi))$
from Section 3.2.1. -/
noncomputable def unitTrianglePiecewiseInterArea (δ : Fin 2 → ℝ) : ℝ :=
  if 0 ≤ δ 0 * δ 1 ∧ |δ 0 + δ 1| ≤ 1 then
    (1 / 2) * (1 - |δ 0| - |δ 1|) ^ 2
  else if δ 1 * (δ 0 + δ 1) < 0 ∧ |δ 0| ≤ 1 then
    (1 / 2) * (1 - |δ 0|) ^ 2
  else if δ 0 * (δ 0 + δ 1) < 0 ∧ |δ 1| ≤ 1 then
    (1 / 2) * (1 - |δ 1|) ^ 2
  else
    0

/-- Four-branch piecewise conditional escape probability formula for $T_2$ from Section 3.2.1. -/
noncomputable def unitTrianglePiecewiseCondEscapeProb (δ : Fin 2 → ℝ) : ℝ :=
  if 0 ≤ δ 0 * δ 1 ∧ |δ 0 + δ 1| ≤ 1 then
    1 - (1 - |δ 0| - |δ 1|) ^ 2
  else if δ 1 * (δ 0 + δ 1) < 0 ∧ |δ 0| ≤ 1 then
    1 - (1 - |δ 0|) ^ 2
  else if δ 0 * (δ 0 + δ 1) < 0 ∧ |δ 1| ≤ 1 then
    1 - (1 - |δ 1|) ^ 2
  else
    1

lemma unitTrianglePiecewiseCondEscapeProb_eq_one_sub (δ : Fin 2 → ℝ) :
    unitTrianglePiecewiseCondEscapeProb δ = 1 - 2 * unitTrianglePiecewiseInterArea δ := by
  simp only [unitTrianglePiecewiseCondEscapeProb, unitTrianglePiecewiseInterArea]
  split_ifs <;> ring

private lemma ite_three_eq_first {p₁ p₂ p₃ : Prop} [Decidable p₁] [Decidable p₂] [Decidable p₃]
    {a b c d : ℝ} (h₁ : p₁) :
    (if p₁ then a else if p₂ then b else if p₃ then c else d) = a := by
  simp [h₁]

private lemma ite_three_eq_second {p₁ p₂ p₃ : Prop} [Decidable p₁] [Decidable p₂] [Decidable p₃]
    {a b c d : ℝ} (h₁ : ¬ p₁) (h₂ : p₂) :
    (if p₁ then a else if p₂ then b else if p₃ then c else d) = b := by
  simp [h₁, h₂]

private lemma ite_three_eq_third {p₁ p₂ p₃ : Prop} [Decidable p₁] [Decidable p₂] [Decidable p₃]
    {a b c d : ℝ} (h₁ : ¬ p₁) (h₂ : ¬ p₂) (h₃ : p₃) :
    (if p₁ then a else if p₂ then b else if p₃ then c else d) = c := by
  simp [h₁, h₂, h₃]

private lemma ite_three_eq_none {p₁ p₂ p₃ : Prop} [Decidable p₁] [Decidable p₂] [Decidable p₃]
    {a b c d : ℝ} (h₁ : ¬ p₁) (h₂ : ¬ p₂) (h₃ : ¬ p₃) :
    (if p₁ then a else if p₂ then b else if p₃ then c else d) = d := by
  simp [h₁, h₂, h₃]

private lemma piecewise_algebra_eq_off_diag {x y : ℝ} (hxy : x + y ≠ 0) :
    (if 0 ≤ x * y ∧ |x + y| ≤ 1 then (1 / 2) * (1 - |x| - |y|) ^ 2
      else if y * (x + y) < 0 ∧ |x| ≤ 1 then (1 / 2) * (1 - |x|) ^ 2
      else if x * (x + y) < 0 ∧ |y| ≤ 1 then (1 / 2) * (1 - |y|) ^ 2
      else 0) =
    (1 / 2) * (max 0 (1 - max 0 (x + y) - max 0 (-x) - max 0 (-y))) ^ 2 := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos <;>
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hsum : x + y < 0 := by linarith
    have hprod : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos hx_neg.le hy_neg.le
    have h1 : ¬ y * (x + y) < 0 := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hy_neg.le hsum.le)
    have h2 : ¬ x * (x + y) < 0 := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hx_neg.le hsum.le)
    have hmx : max 0 (-x) = -x := max_eq_right (by linarith)
    have hmy : max 0 (-y) = -y := max_eq_right (by linarith)
    have hms : max 0 (x + y) = 0 := max_eq_left hsum.le
    rw [abs_of_neg hx_neg, abs_of_neg hy_neg, abs_of_neg hsum, hms, hmx, hmy]
    by_cases hb : -(x + y) ≤ 1
    · rw [ite_three_eq_first ⟨hprod, hb⟩, max_eq_right (by linarith)]
      ring
    · rw [ite_three_eq_none (by tauto) (by tauto) (by tauto), max_eq_left (by linarith)]
      ring
  · have hsum : x + 0 < 0 := by linarith
    have hmy : max 0 (-(0 : ℝ)) = 0 := by simp
    have hmx : max 0 (-x) = -x := max_eq_right (by linarith)
    have hms : max 0 (x + 0) = 0 := max_eq_left hsum.le
    rw [abs_of_neg hx_neg, abs_zero, abs_of_neg hsum, hms, hmx, hmy]
    by_cases hb : -(x + 0) ≤ 1
    · rw [ite_three_eq_first ⟨by simp, hb⟩, max_eq_right (by linarith)]
      ring
    · rw [ite_three_eq_none (by tauto) (by simp) (by intro h; nlinarith [h.1]),
        max_eq_left (by linarith)]
      ring
  · rcases lt_or_gt_of_ne hxy with hsum | hsum
    · have hprod : ¬ 0 ≤ x * y := not_le.mpr (mul_neg_of_neg_of_pos hx_neg hy_pos)
      have h1 : y * (x + y) < 0 := mul_neg_of_pos_of_neg hy_pos hsum
      have hmx : max 0 (-x) = -x := max_eq_right (by linarith)
      have hmy : max 0 (-y) = 0 := max_eq_left (by linarith)
      have hms : max 0 (x + y) = 0 := max_eq_left hsum.le
      rw [abs_of_neg hx_neg, abs_of_pos hy_pos, hms, hmx, hmy]
      by_cases hb : -x ≤ 1
      · rw [ite_three_eq_second (by tauto) ⟨h1, hb⟩, max_eq_right (by linarith)]
        ring
      · have h2 : ¬ x * (x + y) < 0 :=
          not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hx_neg.le hsum.le)
        rw [ite_three_eq_none (by tauto) (by tauto) (by tauto), max_eq_left (by linarith)]
        ring
    · have hprod : ¬ 0 ≤ x * y := not_le.mpr (mul_neg_of_neg_of_pos hx_neg hy_pos)
      have h1 : ¬ y * (x + y) < 0 := not_lt.mpr (mul_nonneg hy_pos.le hsum.le)
      have h2 : x * (x + y) < 0 := mul_neg_of_neg_of_pos hx_neg hsum
      have hmx : max 0 (-x) = -x := max_eq_right (by linarith)
      have hmy : max 0 (-y) = 0 := max_eq_left (by linarith)
      have hms : max 0 (x + y) = x + y := max_eq_right hsum.le
      rw [abs_of_neg hx_neg, abs_of_pos hy_pos, hms, hmx, hmy]
      by_cases hb : y ≤ 1
      · rw [ite_three_eq_third (by tauto) (by tauto) ⟨h2, hb⟩, max_eq_right (by linarith)]
        ring
      · rw [ite_three_eq_none (by tauto) (by tauto) (by tauto), max_eq_left (by linarith)]
        ring
  · have hsum : 0 + y < 0 := by linarith
    have hmx : max 0 (-(0 : ℝ)) = 0 := by simp
    have hmy : max 0 (-y) = -y := max_eq_right (by linarith)
    have hms : max 0 (0 + y) = 0 := max_eq_left hsum.le
    rw [abs_zero, abs_of_neg hy_neg, abs_of_neg hsum, hms, hmx, hmy]
    by_cases hb : -(0 + y) ≤ 1
    · rw [ite_three_eq_first ⟨by simp, hb⟩, max_eq_right (by linarith)]
      ring
    · rw [ite_three_eq_none (by tauto) (by intro h; nlinarith [h.1]) (by simp),
        max_eq_left (by linarith)]
      ring
  · exact absurd (add_zero (0 : ℝ)) hxy
  · have hsum : 0 < 0 + y := by linarith
    have hmx : max 0 (-(0 : ℝ)) = 0 := by simp
    have hmy : max 0 (-y) = 0 := max_eq_left (by linarith)
    have hms : max 0 (0 + y) = 0 + y := max_eq_right hsum.le
    rw [abs_zero, abs_of_pos hy_pos, abs_of_pos hsum, hms, hmx, hmy]
    by_cases hb : 0 + y ≤ 1
    · rw [ite_three_eq_first ⟨by simp, hb⟩, max_eq_right (by linarith)]
      ring
    · rw [ite_three_eq_none (by tauto) (by intro h; nlinarith [h.1]) (by simp),
        max_eq_left (by linarith)]
      ring
  · rcases lt_or_gt_of_ne hxy with hsum | hsum
    · have hprod : ¬ 0 ≤ x * y := not_le.mpr (mul_neg_of_pos_of_neg hx_pos hy_neg)
      have h1 : ¬ y * (x + y) < 0 := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hy_neg.le hsum.le)
      have h2 : x * (x + y) < 0 := mul_neg_of_pos_of_neg hx_pos hsum
      have hmx : max 0 (-x) = 0 := max_eq_left (by linarith)
      have hmy : max 0 (-y) = -y := max_eq_right (by linarith)
      have hms : max 0 (x + y) = 0 := max_eq_left hsum.le
      rw [abs_of_pos hx_pos, abs_of_neg hy_neg, hms, hmx, hmy]
      by_cases hb : -y ≤ 1
      · rw [ite_three_eq_third (by tauto) (by tauto) ⟨h2, hb⟩, max_eq_right (by linarith)]
        ring
      · rw [ite_three_eq_none (by tauto) (by tauto) (by tauto), max_eq_left (by linarith)]
        ring
    · have hprod : ¬ 0 ≤ x * y := not_le.mpr (mul_neg_of_pos_of_neg hx_pos hy_neg)
      have h1 : y * (x + y) < 0 := mul_neg_of_neg_of_pos hy_neg hsum
      have hmx : max 0 (-x) = 0 := max_eq_left (by linarith)
      have hmy : max 0 (-y) = -y := max_eq_right (by linarith)
      have hms : max 0 (x + y) = x + y := max_eq_right hsum.le
      rw [abs_of_pos hx_pos, abs_of_neg hy_neg, hms, hmx, hmy]
      by_cases hb : x ≤ 1
      · rw [ite_three_eq_second (by tauto) ⟨h1, hb⟩, max_eq_right (by linarith)]
        ring
      · have h2 : ¬ x * (x + y) < 0 := not_lt.mpr (mul_nonneg hx_pos.le hsum.le)
        rw [ite_three_eq_none (by tauto) (by tauto) (by tauto), max_eq_left (by linarith)]
        ring
  · have hsum : 0 < x + 0 := by linarith
    have hmy : max 0 (-(0 : ℝ)) = 0 := by simp
    have hmx : max 0 (-x) = 0 := max_eq_left (by linarith)
    have hms : max 0 (x + 0) = x + 0 := max_eq_right hsum.le
    rw [abs_of_pos hx_pos, abs_zero, abs_of_pos hsum, hms, hmx, hmy]
    by_cases hb : x + 0 ≤ 1
    · rw [ite_three_eq_first ⟨by simp, hb⟩, max_eq_right (by linarith)]
      ring
    · rw [ite_three_eq_none (by tauto) (by simp) (by intro h; nlinarith [h.1]),
        max_eq_left (by linarith)]
      ring
  · have hsum : 0 < x + y := by linarith
    have hprod : 0 ≤ x * y := mul_nonneg hx_pos.le hy_pos.le
    have h1 : ¬ y * (x + y) < 0 := not_lt.mpr (mul_nonneg hy_pos.le hsum.le)
    have h2 : ¬ x * (x + y) < 0 := not_lt.mpr (mul_nonneg hx_pos.le hsum.le)
    have hmx : max 0 (-x) = 0 := max_eq_left (by linarith)
    have hmy : max 0 (-y) = 0 := max_eq_left (by linarith)
    have hms : max 0 (x + y) = x + y := max_eq_right hsum.le
    rw [abs_of_pos hx_pos, abs_of_pos hy_pos, abs_of_pos hsum, hms, hmx, hmy]
    by_cases hb : x + y ≤ 1
    · rw [ite_three_eq_first ⟨hprod, hb⟩, max_eq_right (by linarith)]
      ring
    · rw [ite_three_eq_none (by tauto) (by tauto) (by tauto), max_eq_left (by linarith)]
      ring

/-- Pointwise agreement between the geometric intersection area
$V(T_2 \cap (T_2 - \Delta\boldsymbol\xi))$ and the four-branch piecewise formula
(`\eqref{eq:363}`) off the diagonal $\Delta\xi_0 + \Delta\xi_1 = 0$. -/
theorem volume_real_unitTriangleCell_inter_translateBack_eq_piecewise {δ : Fin 2 → ℝ}
    (h_sum : δ 0 + δ 1 ≠ 0) :
    volume.real (unitTriangleCell ∩ translateBack unitTriangleCell δ) =
      unitTrianglePiecewiseInterArea δ := by
  rw [volume_real_unitTriangleCell_inter_translateBack, unitTrianglePiecewiseInterArea,
    piecewise_algebra_eq_off_diag h_sum]

/-- Pointwise agreement between the conditional escape probability of $T_2$ and the four-branch
piecewise formula (`\eqref{eq:379}`) off the diagonal $\Delta\xi_0 + \Delta\xi_1 = 0$. -/
theorem condEscapeProb_unitTriangleCell_eq_piecewise {δ : Fin 2 → ℝ}
    (h_sum : δ 0 + δ 1 ≠ 0) :
    condEscapeProb unitTriangleCell δ = unitTrianglePiecewiseCondEscapeProb δ := by
  rw [condEscapeProb_unitTriangleCell, unitTrianglePiecewiseCondEscapeProb_eq_one_sub,
    ← volume_real_unitTriangleCell_inter_translateBack_eq_piecewise h_sum,
    volume_real_unitTriangleCell_inter_translateBack]
  ring

private lemma volume_diag_eq_zero :
    volume {δ : Fin 2 → ℝ | δ 0 + δ 1 = 0} = 0 := by
  have h_meas : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = 0} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have h_pre : MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0} =
      {δ : Fin 2 → ℝ | δ 0 + δ 1 = 0} := rfl
  rw [← h_pre, (volume_preserving_finTwoArrow ℝ).measure_preimage h_meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply h_meas]
  have h_sec : ∀ x : ℝ, volume ((fun y ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0}) = 0 := by
    intro x
    have h_eq : (fun y ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0} = {-x} := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [h_eq, Real.volume_singleton]
  simp_rw [h_sec]
  simp

/-- Almost-everywhere agreement of the unit-triangle intersection area with its four-branch
piecewise formula (`\eqref{eq:363}`). -/
theorem volume_real_unitTriangleCell_inter_translateBack_ae :
    (fun δ ↦ volume.real (unitTriangleCell ∩ translateBack unitTriangleCell δ)) =ᵐ[volume]
      unitTrianglePiecewiseInterArea := by
  rw [Filter.EventuallyEq, ae_iff]
  have h_sub : {δ : Fin 2 → ℝ |
      ¬ volume.real (unitTriangleCell ∩ translateBack unitTriangleCell δ) =
        unitTrianglePiecewiseInterArea δ} ⊆ {δ : Fin 2 → ℝ | δ 0 + δ 1 = 0} := by
    intro δ hδ
    simp only [mem_ofPred_eq] at hδ ⊢
    by_contra h_sum
    exact hδ (volume_real_unitTriangleCell_inter_translateBack_eq_piecewise h_sum)
  exact measure_mono_null h_sub volume_diag_eq_zero

/-- Almost-everywhere agreement of the unit-triangle conditional escape probability with its
four-branch piecewise formula (`\eqref{eq:379}`). -/
theorem condEscapeProb_unitTriangleCell_ae :
    condEscapeProb unitTriangleCell =ᵐ[volume] unitTrianglePiecewiseCondEscapeProb := by
  filter_upwards [volume_real_unitTriangleCell_inter_translateBack_ae] with δ hδ
  rw [condEscapeProb_eq_one_sub_condTransitionProb measurableSet_unitTriangleCell
    (by simp) volume_unitTriangleCell_ne_top δ,
    condTransitionProb_def, volume_real_unitTriangleCell,
    unitTrianglePiecewiseCondEscapeProb_eq_one_sub, ← hδ]
  ring

/-- Integral equality on $\mathbb{R}^2$ between the geometric conditional escape probability of
$T_2$ and its four-branch piecewise formula (`\eqref{eq:379}`) against any weight function $f$. -/
theorem integral_condEscapeProb_unitTriangleCell_eq_piecewise (f : (Fin 2 → ℝ) → ℝ) :
    ∫ δ : Fin 2 → ℝ, condEscapeProb unitTriangleCell δ * f δ =
      ∫ δ : Fin 2 → ℝ, unitTrianglePiecewiseCondEscapeProb δ * f δ := by
  refine integral_congr_ae ?_
  filter_upwards [condEscapeProb_unitTriangleCell_ae] with δ hδ
  rw [hδ]

end UnitTriangle

section Affine2DCells

/-- Local-to-global Jacobian matrix
$A = \begin{bmatrix} x_B - x_A & x_C - x_A \\ y_B - y_A & y_C - y_A \end{bmatrix}$
for 2D triangular and parallelogrammatic mesh elements (`\eqref{eq:affine_triangles}`). -/
def cellMatrix2D (A B C : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![B 0 - A 0, C 0 - A 0; B 1 - A 1, C 1 - A 1]

/-- Local-to-global affine map $g(\xi) = A\xi + b$ with $b = A$ (`\eqref{eq:affine_triangles}`). -/
def cellAffine2D (A B C : Fin 2 → ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  affineTransform (cellMatrix2D A B C) A

lemma cellMatrix2D_def (A B C : Fin 2 → ℝ) :
    cellMatrix2D A B C = !![B 0 - A 0, C 0 - A 0; B 1 - A 1, C 1 - A 1] := rfl

lemma cellAffine2D_def (A B C : Fin 2 → ℝ) :
    cellAffine2D A B C = affineTransform (cellMatrix2D A B C) A := rfl

lemma cellMatrix2D_det (A B C : Fin 2 → ℝ) :
    (cellMatrix2D A B C).det = (B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1) := by
  simp [cellMatrix2D, Matrix.det_fin_two]

lemma cellAffine2D_apply (A B C ξ : Fin 2 → ℝ) :
    cellAffine2D A B C ξ = A + ξ 0 • (B - A) + ξ 1 • (C - A) := by
  ext i
  fin_cases i <;>
    simp [cellAffine2D, affineTransform_def, cellMatrix2D, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- Image of the local origin $(0, 0)$ under `cellAffine2D A B C` is vertex $A$. -/
@[simp]
lemma cellAffine2D_zero_zero (A B C : Fin 2 → ℝ) :
    cellAffine2D A B C ![0, 0] = A := by
  simp [cellAffine2D_apply]

/-- Image of $(1, 0)$ under `cellAffine2D A B C` is vertex $B$. -/
@[simp]
lemma cellAffine2D_one_zero (A B C : Fin 2 → ℝ) :
    cellAffine2D A B C ![1, 0] = B := by
  simp [cellAffine2D_apply]

/-- Image of $(0, 1)$ under `cellAffine2D A B C` is vertex $C$. -/
@[simp]
lemma cellAffine2D_zero_one (A B C : Fin 2 → ℝ) :
    cellAffine2D A B C ![0, 1] = C := by
  simp [cellAffine2D_apply]

/-- Image of $(1, 1)$ under `cellAffine2D A B C` is the opposite parallelogram vertex
$D = B + C - A$. -/
@[simp]
lemma cellAffine2D_one_one (A B C : Fin 2 → ℝ) :
    cellAffine2D A B C ![1, 1] = B + C - A := by
  rw [cellAffine2D_apply]
  ext i
  fin_cases i <;> simp <;> ring

private def cellAffineMap2D (A B C : Fin 2 → ℝ) : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  (Matrix.toLin' (cellMatrix2D A B C)).toAffineMap + AffineMap.const ℝ (Fin 2 → ℝ) A

private lemma coe_cellAffineMap2D (A B C : Fin 2 → ℝ) :
    (cellAffineMap2D A B C : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = cellAffine2D A B C := by
  ext ξ
  simp [cellAffineMap2D, cellAffine2D_def, affineTransform_def, Matrix.toLin'_apply]

private lemma convex_unitTriangleCell : Convex ℝ unitTriangleCell := by
  intro ξ hξ η hη a b ha hb hab
  simp only [mem_unitTriangleCell, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hξ hη ⊢
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith

private lemma convex_unitSquareCell : Convex ℝ unitSquareCell := by
  intro ξ hξ η hη a b ha hb hab
  simp only [mem_unitSquareCell, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hξ hη ⊢
  refine ⟨by nlinarith, ?_, by nlinarith, ?_⟩ <;> nlinarith

/-- The affine map `cellAffine2D A B C` sends the reference unit triangle $T_2$ onto the
closed triangle $\mathrm{conv}\{A, B, C\}$ (`\eqref{eq:356}`). -/
theorem cellAffine2D_image_unitTriangleCell (A B C : Fin 2 → ℝ) :
    cellAffine2D A B C '' unitTriangleCell = convexHull ℝ {A, B, C} := by
  apply Subset.antisymm
  · rintro _ ⟨ξ, hξ, rfl⟩
    simp only [mem_unitTriangleCell] at hξ
    have hA : A ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ {A, B, C} (by simp)
    have hB : B ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ {A, B, C} (by simp)
    have hC : C ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ {A, B, C} (by simp)
    have hconv := convex_convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ))
    have h_comb : cellAffine2D A B C ξ =
        (1 - ξ 0 - ξ 1) • A + ξ 0 • B + ξ 1 • C := by
      rw [cellAffine2D_apply]
      ext i
      fin_cases i <;> simp <;> ring
    rw [h_comb]
    rcases eq_or_lt_of_le (add_nonneg hξ.1 hξ.2.1) with hs0 | hs_pos
    · have h0 : ξ 0 = 0 := by linarith [hξ.1, hξ.2.1]
      have h1 : ξ 1 = 0 := by linarith [hξ.1, hξ.2.1]
      simpa [h0, h1] using hA
    · let s := ξ 0 + ξ 1
      have hBC : (ξ 0 / s) • B + (ξ 1 / s) • C ∈ convexHull ℝ {A, B, C} :=
        hconv hB hC (div_nonneg hξ.1 hs_pos.le) (div_nonneg hξ.2.1 hs_pos.le)
          (by rw [← add_div, div_self hs_pos.ne'])
      have hABC : (1 - ξ 0 - ξ 1) • A + s • ((ξ 0 / s) • B + (ξ 1 / s) • C) ∈
          convexHull ℝ {A, B, C} :=
        hconv hA hBC (by linarith [hξ.2.2]) hs_pos.le (by dsimp only [s]; ring)
      convert hABC using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
        mul_div_cancel₀ _ hs_pos.ne', ← add_assoc]
  · refine convexHull_min ?_ ?_
    · intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with hxA | hxB | hxC
      · exact ⟨![0, 0], by simp [mem_unitTriangleCell], hxA ▸ cellAffine2D_zero_zero A B C⟩
      · exact ⟨![1, 0], by simp [mem_unitTriangleCell], hxB ▸ cellAffine2D_one_zero A B C⟩
      · exact ⟨![0, 1], by simp [mem_unitTriangleCell], hxC ▸ cellAffine2D_zero_one A B C⟩
    · rw [← coe_cellAffineMap2D]
      exact convex_unitTriangleCell.affine_image (cellAffineMap2D A B C)

/-- The affine map `cellAffine2D A B C` sends the reference unit square $S_2$ onto the
parallelogram $\mathrm{conv}\{A, B, C, B + C - A\}$ (`\eqref{eq:392}`). -/
theorem cellAffine2D_image_unitSquareCell (A B C : Fin 2 → ℝ) :
    cellAffine2D A B C '' unitSquareCell = convexHull ℝ {A, B, C, B + C - A} := by
  apply Subset.antisymm
  · rintro _ ⟨ξ, hξ, rfl⟩
    simp only [mem_unitSquareCell] at hξ
    have hA : A ∈ convexHull ℝ {A, B, C, B + C - A} :=
      subset_convexHull ℝ {A, B, C, B + C - A} (by simp)
    have hB : B ∈ convexHull ℝ {A, B, C, B + C - A} :=
      subset_convexHull ℝ {A, B, C, B + C - A} (by simp)
    have hC : C ∈ convexHull ℝ {A, B, C, B + C - A} :=
      subset_convexHull ℝ {A, B, C, B + C - A} (by simp)
    have hD : B + C - A ∈ convexHull ℝ {A, B, C, B + C - A} :=
      subset_convexHull ℝ {A, B, C, B + C - A} (by simp)
    have hconv := convex_convexHull ℝ ({A, B, C, B + C - A} : Set (Fin 2 → ℝ))
    have hAC : (1 - ξ 1) • A + ξ 1 • C ∈ convexHull ℝ {A, B, C, B + C - A} :=
      hconv hA hC (by linarith [hξ.2.2.2]) hξ.2.2.1 (by ring)
    have hBD : (1 - ξ 1) • B + ξ 1 • (B + C - A) ∈ convexHull ℝ {A, B, C, B + C - A} :=
      hconv hB hD (by linarith [hξ.2.2.2]) hξ.2.2.1 (by ring)
    have h_comb : cellAffine2D A B C ξ =
        (1 - ξ 0) • ((1 - ξ 1) • A + ξ 1 • C) +
          ξ 0 • ((1 - ξ 1) • B + ξ 1 • (B + C - A)) := by
      rw [cellAffine2D_apply]
      ext i
      fin_cases i <;> simp <;> ring
    rw [h_comb]
    exact hconv hAC hBD (by linarith [hξ.2.1]) hξ.1 (by ring)
  · refine convexHull_min ?_ ?_
    · intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with hxA | hxB | hxC | hxD
      · exact ⟨![0, 0], by simp [mem_unitSquareCell], hxA ▸ cellAffine2D_zero_zero A B C⟩
      · exact ⟨![1, 0], by simp [mem_unitSquareCell], hxB ▸ cellAffine2D_one_zero A B C⟩
      · exact ⟨![0, 1], by simp [mem_unitSquareCell], hxC ▸ cellAffine2D_zero_one A B C⟩
      · exact ⟨![1, 1], by simp [mem_unitSquareCell], hxD ▸ cellAffine2D_one_one A B C⟩
    · rw [← coe_cellAffineMap2D]
      exact convex_unitSquareCell.affine_image (cellAffineMap2D A B C)

/-- Conditional escape probability for a non-degenerate two-dimensional triangular cell
$\Omega_j = \mathrm{conv}\{A, B, C\}$ (`\eqref{eq:379}`), expressed in local coordinates
$\Delta\boldsymbol\xi = A^{-1}\Delta\boldsymbol x_k$. -/
theorem condEscapeProb_triangleCell {A B C : Fin 2 → ℝ}
    (hdet : (cellMatrix2D A B C).det ≠ 0) (δ : Fin 2 → ℝ) :
    condEscapeProb (convexHull ℝ {A, B, C}) δ =
      let dξ := (cellMatrix2D A B C)⁻¹.mulVec δ
      1 - (max 0 (1 - max 0 (dξ 0 + dξ 1) - max 0 (-dξ 0) - max 0 (-dξ 1))) ^ 2 := by
  rw [← cellAffine2D_image_unitTriangleCell, cellAffine2D_def,
    condEscapeProb_affineTransform hdet A unitTriangleCell δ,
    condEscapeProb_unitTriangleCell]

/-- Agreement of the triangular cell conditional escape probability with the four-branch
piecewise formula (`\eqref{eq:379}`) off the local diagonal
$(A^{-1}\Delta\boldsymbol x_k)_0 + (A^{-1}\Delta\boldsymbol x_k)_1 = 0$. -/
theorem condEscapeProb_triangleCell_eq_piecewise {A B C : Fin 2 → ℝ}
    (hdet : (cellMatrix2D A B C).det ≠ 0) {δ : Fin 2 → ℝ}
    (h_sum : ((cellMatrix2D A B C)⁻¹.mulVec δ) 0 +
      ((cellMatrix2D A B C)⁻¹.mulVec δ) 1 ≠ 0) :
    condEscapeProb (convexHull ℝ {A, B, C}) δ =
      unitTrianglePiecewiseCondEscapeProb ((cellMatrix2D A B C)⁻¹.mulVec δ) := by
  rw [← cellAffine2D_image_unitTriangleCell, cellAffine2D_def,
    condEscapeProb_affineTransform hdet A unitTriangleCell δ,
    condEscapeProb_unitTriangleCell_eq_piecewise h_sum]

/-- Almost-everywhere agreement of the triangular cell conditional escape probability with the
four-branch piecewise formula (`\eqref{eq:379}`). -/
theorem condEscapeProb_triangleCell_ae {A B C : Fin 2 → ℝ}
    (hdet : (cellMatrix2D A B C).det ≠ 0) :
    condEscapeProb (convexHull ℝ {A, B, C}) =ᵐ[volume]
      fun δ ↦ unitTrianglePiecewiseCondEscapeProb ((cellMatrix2D A B C)⁻¹.mulVec δ) := by
  rw [Filter.EventuallyEq, ae_iff]
  let M := cellMatrix2D A B C
  have h_sub : {δ : Fin 2 → ℝ | ¬ condEscapeProb (convexHull ℝ {A, B, C}) δ =
      unitTrianglePiecewiseCondEscapeProb (M⁻¹.mulVec δ)} ⊆
      affineTransform M 0 '' {dξ : Fin 2 → ℝ | dξ 0 + dξ 1 = 0} := by
    intro δ hδ
    simp only [mem_ofPred_eq] at hδ
    have h_sum0 : (M⁻¹.mulVec δ) 0 + (M⁻¹.mulVec δ) 1 = 0 := by
      by_contra h_ne
      exact hδ (condEscapeProb_triangleCell_eq_piecewise hdet h_ne)
    refine ⟨M⁻¹.mulVec δ, h_sum0, ?_⟩
    simp [affineTransform_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet.isUnit]
  have h_img_eq : affineTransform M 0 '' {dξ : Fin 2 → ℝ | dξ 0 + dξ 1 = 0} =
      (Matrix.toLin' M) '' {dξ : Fin 2 → ℝ | dξ 0 + dξ 1 = 0} := by
    ext x
    simp [affineTransform_def, Matrix.toLin'_apply]
  have h_null : volume (affineTransform M 0 '' {dξ : Fin 2 → ℝ | dξ 0 + dξ 1 = 0}) = 0 := by
    rw [h_img_eq, Measure.addHaar_image_linearMap volume (Matrix.toLin' M),
      volume_diag_eq_zero, mul_zero]
  exact measure_mono_null h_sub h_null

/-- Integral equality on $\mathbb{R}^2$ between the triangular cell conditional escape
probability and its four-branch piecewise formula (`\eqref{eq:379}`) against any weight $f$. -/
theorem integral_condEscapeProb_triangleCell_eq_piecewise {A B C : Fin 2 → ℝ}
    (hdet : (cellMatrix2D A B C).det ≠ 0) (f : (Fin 2 → ℝ) → ℝ) :
    ∫ δ : Fin 2 → ℝ, condEscapeProb (convexHull ℝ {A, B, C}) δ * f δ =
      ∫ δ : Fin 2 → ℝ,
        unitTrianglePiecewiseCondEscapeProb ((cellMatrix2D A B C)⁻¹.mulVec δ) * f δ := by
  refine integral_congr_ae ?_
  filter_upwards [condEscapeProb_triangleCell_ae hdet] with δ hδ
  rw [hδ]

/-- Conditional escape probability for a non-degenerate two-dimensional parallelogrammatic cell
$\Omega_j = \mathrm{conv}\{A, B, C, B + C - A\}$ (`\eqref{eq:409}`), expressed in local
coordinates $\Delta\boldsymbol\xi = A^{-1}\Delta\boldsymbol x_k$. -/
theorem condEscapeProb_parallelogramCell {A B C : Fin 2 → ℝ}
    (hdet : (cellMatrix2D A B C).det ≠ 0) (δ : Fin 2 → ℝ) :
    condEscapeProb (convexHull ℝ {A, B, C, B + C - A}) δ =
      let dξ := (cellMatrix2D A B C)⁻¹.mulVec δ
      if max |dξ 0| |dξ 1| ≤ 1 then 1 - (1 - |dξ 0|) * (1 - |dξ 1|) else 1 := by
  rw [← cellAffine2D_image_unitSquareCell, cellAffine2D_def,
    condEscapeProb_affineTransform hdet A unitSquareCell δ,
    condEscapeProb_unitSquareCell]

end Affine2DCells

end Papers.arxiv_2404_00314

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
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Conditional Escape Probability for 3D Tetrahedral and Parallelepipedal Mesh Elements

Formalization of Section 3.3 of Toon Ingelaere, Vince Maes, and Giovanni Samaey,
*Cell Escape Probabilities for Markov Processes on a Grid* (`arXiv:2404.00314v1`).

## Main declarations

- `Papers.arxiv_2404_00314.unitCubeCell`: reference 3D unit cube $C_3 = [0, 1]^3$.
- `Papers.arxiv_2404_00314.volume_real_unitCubeCell_inter_translateBack`: exact intersection
  volume $V(C_3 \cap (C_3 - \Delta\boldsymbol\xi))$.
- `Papers.arxiv_2404_00314.condEscapeProb_unitCubeCell`: conditional escape probability on $C_3$.
- `Papers.arxiv_2404_00314.unitTetrahedronCell`: reference 3D unit tetrahedron
  $T_3 = \{(\xi, \eta, \zeta) \ge 0 \mid \xi + \eta + \zeta \le 1\}$.
- `Papers.arxiv_2404_00314.volume_real_simplex3D`: volume $(1/6)\max(0, d - a - b - c)^3$ of an
  orthogonal 3D simplex $\{a \le \xi_0, b \le \xi_1, c \le \xi_2, \xi_0 + \xi_1 + \xi_2 \le d\}$.
- `Papers.arxiv_2404_00314.volume_real_unitTetrahedronCell_inter_translateBack`: closed-form
  intersection volume $V(T_3 \cap (T_3 - \Delta\boldsymbol\xi))$ for all
  $\Delta\boldsymbol\xi \in \mathbb{R}^3$.
- `Papers.arxiv_2404_00314.unitTetrahedronPiecewiseInterVol`,
  `Papers.arxiv_2404_00314.unitTetrahedronPiecewiseCondEscapeProb`: 8-branch piecewise formulas
  for $T_3$, proved equal to the exact quantities off the four coordinate/diagonal hyperplanes
  and `volume`-almost everywhere on $\mathbb{R}^3$.
- `Papers.arxiv_2404_00314.cellMatrix3D`, `Papers.arxiv_2404_00314.cellAffine3D`,
  `Papers.arxiv_2404_00314.parallelepipedCell`: local-to-global 3D affine transformation, vertex
  images, `cellAffine3D_image_unitTetrahedronCell`, and conditional escape probabilities for
  general tetrahedral and parallelepipedal cells.

## Source correspondence

- Section 3.3.1: affine transformation
  `\eqref{eq:affine_tetrahedral}`, image of unit tetrahedron (lines 430–433), 8-branch
  intersection volume (lines 438–452), $V(T_3) = 1/6$ (line 455), and 8-branch conditional
  escape probability (lines 461–475).
- Section 3.3.2: affine image of unit cube $C_3$ (lines 478–481), intersection volume
  (lines 486–491), and conditional escape probability (lines 496–501) for parallelepipeds.

## Formalization Notes

In `arXiv:2404.00314v1`, lines 444–445 transpose the third and fourth branch numerators
$(1 - |\Delta\xi| - |\Delta\eta|)^3$ and $(1 - |\Delta\xi| - |\Delta\zeta|)^3$ of
$V(T_3 \cap (T_3 - \Delta\boldsymbol\xi))$ relative to the conditional escape probability formula in
lines 467–468 (e.g., at $\Delta\boldsymbol\xi = (1/4, -1/8, 1/2)$, the transposed branch yields
$125/3072$ instead of the true intersection volume $1/384$; see
`source_line444_transposition_counterexample`). Moreover, because the 8-branch guards use strict
inequalities, agreement with the exact geometric formulas holds off the measure-zero union of the
four hyperplanes $\Delta\xi = 0$, $\Delta\eta = 0$, $\Delta\zeta = 0$, and
$\Delta\xi + \Delta\eta + \Delta\zeta = 0$, and hence `volume`-almost everywhere on $\mathbb{R}^3$.
-/

@[expose] public section

namespace Papers.arxiv_2404_00314

open MeasureTheory Set

section UnitCube3D

/-- Reference three-dimensional unit cube $C_3 = [0, 1]^3 \subset \mathbb{R}^3$. -/
def unitCubeCell : Set (Fin 3 → ℝ) :=
  {ξ | 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 ∧ 0 ≤ ξ 1 ∧ ξ 1 ≤ 1 ∧ 0 ≤ ξ 2 ∧ ξ 2 ≤ 1}

lemma unitCubeCell_def :
    unitCubeCell = {ξ | 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 ∧ 0 ≤ ξ 1 ∧ ξ 1 ≤ 1 ∧ 0 ≤ ξ 2 ∧ ξ 2 ≤ 1} := rfl

lemma unitCubeCell_eq_Icc : unitCubeCell = Icc (0 : Fin 3 → ℝ) 1 := by
  ext ξ
  simp only [unitCubeCell, mem_ofPred_eq, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
    Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true]
  tauto

lemma measurableSet_unitCubeCell : MeasurableSet unitCubeCell := by
  rw [unitCubeCell_eq_Icc]
  exact measurableSet_Icc

lemma volume_unitCubeCell : volume unitCubeCell = 1 := by
  rw [unitCubeCell_eq_Icc, Real.volume_Icc_pi, Fin.prod_univ_three]
  simp

lemma volume_unitCubeCell_ne_top : volume unitCubeCell ≠ ⊤ := by
  rw [volume_unitCubeCell]
  exact ENNReal.one_ne_top

@[simp]
lemma volume_real_unitCubeCell : volume.real unitCubeCell = 1 := by
  simp [measureReal_def, volume_unitCubeCell]

/-- Set-theoretic intersection $C_3 \cap (C_3 - \delta)$ expressed as an axis-aligned box in
$\mathbb{R}^3$. -/
lemma unitCubeCell_inter_translateBack (δ : Fin 3 → ℝ) :
    unitCubeCell ∩ translateBack unitCubeCell δ =
      Icc (fun i ↦ max 0 (-δ i)) (fun i ↦ min 1 (1 - δ i)) := by
  ext ξ
  simp only [unitCubeCell_eq_Icc, mem_inter_iff, mem_translateBack, mem_Icc, Pi.le_def,
    Pi.zero_apply, Pi.one_apply, Pi.add_apply, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨fun i ↦ ⟨h1 i, by linarith [h3 i]⟩, fun i ↦ ⟨h2 i, by linarith [h4 i]⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i ↦ (h1 i).1, fun i ↦ (h2 i).1⟩,
      ⟨fun i ↦ by linarith [(h1 i).2], fun i ↦ by linarith [(h2 i).2]⟩⟩

private lemma min_one_sub_max_zero_neg (d : ℝ) :
    min 1 (1 - d) - max 0 (-d) = 1 - |d| := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos hd, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- Intersection volume formula for the 3D unit cube $C_3$ (Section 3.3.2, line 487):
$V(C_3 \cap (C_3 - \Delta\boldsymbol\xi)) =
  \text{if } \max(|\Delta\xi|, |\Delta\eta|, |\Delta\zeta|) \le 1
  \text{ then } (1 - |\Delta\xi|)(1 - |\Delta\eta|)(1 - |\Delta\zeta|) \text{ else } 0$. -/
theorem volume_real_unitCubeCell_inter_translateBack (δ : Fin 3 → ℝ) :
    volume.real (unitCubeCell ∩ translateBack unitCubeCell δ) =
      if max |δ 0| (max |δ 1| |δ 2|) ≤ 1 then
        (1 - |δ 0|) * (1 - |δ 1|) * (1 - |δ 2|)
      else 0 := by
  rw [unitCubeCell_inter_translateBack, measureReal_def, Real.volume_Icc_pi, Fin.prod_univ_three]
  simp only [min_one_sub_max_zero_neg]
  split_ifs with hδ
  · have h0 : 0 ≤ 1 - |δ 0| := by
      have := le_trans (le_max_left _ _) hδ
      linarith
    have h1 : 0 ≤ 1 - |δ 1| := by
      have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hδ
      linarith
    have h2 : 0 ≤ 1 - |δ 2| := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hδ
      linarith
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, mul_assoc]
  · push Not at hδ
    have h_or : 1 - |δ 0| ≤ 0 ∨ 1 - |δ 1| ≤ 0 ∨ 1 - |δ 2| ≤ 0 := by
      rcases lt_max_iff.mp hδ with h0 | h12
      · exact Or.inl (by linarith)
      · rcases lt_max_iff.mp h12 with h1 | h2
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
    rcases h_or with h0 | h1 | h2
    · simp [ENNReal.ofReal_of_nonpos h0]
    · simp [ENNReal.ofReal_of_nonpos h1]
    · simp [ENNReal.ofReal_of_nonpos h2]

/-- Conditional escape probability for the 3D unit cube $C_3$ (Section 3.3.2, line 497):
$P(\boldsymbol\xi_{k+1} \notin C_3 \mid \boldsymbol\xi_k \in C_3, \Delta\boldsymbol\xi) =
  \text{if } \max(|\Delta\xi|, |\Delta\eta|, |\Delta\zeta|) \le 1
  \text{ then } 1 - (1 - |\Delta\xi|)(1 - |\Delta\eta|)(1 - |\Delta\zeta|) \text{ else } 1$. -/
theorem condEscapeProb_unitCubeCell (δ : Fin 3 → ℝ) :
    condEscapeProb unitCubeCell δ =
      if max |δ 0| (max |δ 1| |δ 2|) ≤ 1 then
        1 - (1 - |δ 0|) * (1 - |δ 1|) * (1 - |δ 2|)
      else 1 := by
  rw [condEscapeProb_eq_one_sub_condTransitionProb measurableSet_unitCubeCell
    (by simp) volume_unitCubeCell_ne_top δ,
    condTransitionProb_def, volume_real_unitCubeCell, div_one,
    volume_real_unitCubeCell_inter_translateBack]
  split_ifs <;> ring

end UnitCube3D

section UnitTetrahedron3D

/-- Reference three-dimensional unit tetrahedron
$T_3 = \{(\xi, \eta, \zeta) \in \mathbb{R}^3 \mid \xi \ge 0, \eta \ge 0, \zeta \ge 0,
  \xi + \eta + \zeta \le 1\}$. -/
def unitTetrahedronCell : Set (Fin 3 → ℝ) :=
  {ξ | 0 ≤ ξ 0 ∧ 0 ≤ ξ 1 ∧ 0 ≤ ξ 2 ∧ ξ 0 + ξ 1 + ξ 2 ≤ 1}

lemma unitTetrahedronCell_def :
    unitTetrahedronCell = {ξ | 0 ≤ ξ 0 ∧ 0 ≤ ξ 1 ∧ 0 ≤ ξ 2 ∧ ξ 0 + ξ 1 + ξ 2 ≤ 1} := rfl

/-- Orthogonal 3D simplex $\{(\xi_0, \xi_1, \xi_2) \mid a \le \xi_0, b \le \xi_1, c \le \xi_2,
\xi_0 + \xi_1 + \xi_2 \le d\}$. -/
def simplex3D (a b c d : ℝ) : Set (Fin 3 → ℝ) :=
  {ξ | a ≤ ξ 0 ∧ b ≤ ξ 1 ∧ c ≤ ξ 2 ∧ ξ 0 + ξ 1 + ξ 2 ≤ d}

lemma unitTetrahedronCell_eq_simplex3D :
    unitTetrahedronCell = simplex3D 0 0 0 1 := rfl

lemma measurableSet_simplex3D (a b c d : ℝ) : MeasurableSet (simplex3D a b c d) := by
  have h0 : MeasurableSet {ξ : Fin 3 → ℝ | a ≤ ξ 0} :=
    measurableSet_le measurable_const (measurable_pi_apply 0)
  have h1 : MeasurableSet {ξ : Fin 3 → ℝ | b ≤ ξ 1} :=
    measurableSet_le measurable_const (measurable_pi_apply 1)
  have h2 : MeasurableSet {ξ : Fin 3 → ℝ | c ≤ ξ 2} :=
    measurableSet_le measurable_const (measurable_pi_apply 2)
  have h3 : MeasurableSet {ξ : Fin 3 → ℝ | ξ 0 + ξ 1 + ξ 2 ≤ d} :=
    measurableSet_le (((measurable_pi_apply 0).add (measurable_pi_apply 1)).add
      (measurable_pi_apply 2)) measurable_const
  have h_eq : simplex3D a b c d =
      {ξ | a ≤ ξ 0} ∩ {ξ | b ≤ ξ 1} ∩ {ξ | c ≤ ξ 2} ∩ {ξ | ξ 0 + ξ 1 + ξ 2 ≤ d} := by
    ext ξ
    simp [simplex3D, and_assoc]
  rw [h_eq]
  exact ((h0.inter h1).inter h2).inter h3

lemma measurableSet_unitTetrahedronCell : MeasurableSet unitTetrahedronCell :=
  measurableSet_simplex3D 0 0 0 1

private lemma volume_simplex2D_std {r : ℝ} (hr : 0 ≤ r) :
    volume {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ r} =
      ENNReal.ofReal (r ^ 2 / 2) := by
  let S₂ : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ r}
  let P₂ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ r}
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have h_mp := volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have h_pre : e ⁻¹' P₂ = S₂ := by
    ext y
    simp [e, P₂, S₂]
  have hS₂_meas : MeasurableSet P₂ := by
    have ha : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have hb : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    have hc : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ r} :=
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    have h_eq : P₂ = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∩
        {p : ℝ × ℝ | p.1 + p.2 ≤ r} := by
      ext p
      simp [P₂, and_assoc]
    rw [h_eq]
    exact (ha.inter hb).inter hc
  change volume S₂ = ENNReal.ofReal (r ^ 2 / 2)
  rw [← h_pre, h_mp.measure_preimage hS₂_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hS₂_meas]
  have h_sec : ∀ u : ℝ,
      volume (Prod.mk u ⁻¹' P₂) = (Icc 0 r).indicator (fun u ↦ ENNReal.ofReal (r - u)) u := by
    intro u
    by_cases hu : u ∈ Icc 0 r
    · rw [indicator_of_mem hu]
      have h_eq : Prod.mk u ⁻¹' P₂ = Icc 0 (r - u) := by
        ext v
        simp only [mem_preimage, P₂, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨_, hv, huv⟩
          exact ⟨hv, by linarith⟩
        · rintro ⟨hv1, hv2⟩
          exact ⟨hu.1, hv1, by linarith⟩
      rw [h_eq, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hu]
      have h_eq : Prod.mk u ⁻¹' P₂ = ∅ := by
        ext v
        simp only [mem_preimage, P₂, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hu0 hv0 huv
        exact hu ⟨hu0, by linarith⟩
      rw [h_eq, measure_empty]
  simp_rw [h_sec]
  rw [lintegral_indicator measurableSet_Icc]
  have h_int_eq : (∫⁻ u in Icc 0 r, ENNReal.ofReal (r - u)) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..r, (r - u)) := by
    rw [intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ sub_nonneg.mpr hu.2)]
  rw [h_int_eq]
  congr 1
  have h_deriv : ∀ u ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun t ↦ -(r - t) ^ 2 / 2) (r - u) u := by
    intro u _
    have hd : HasDerivAt (fun t ↦ r - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub r
    convert (hd.pow 2).neg.div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
    (Continuous.intervalIntegrable (by fun_prop) 0 r)]
  ring

private lemma volume_simplex3D_std {s : ℝ} (hs : 0 ≤ s) :
    volume (simplex3D 0 0 0 s) = ENNReal.ofReal ((1 / 6) * s ^ 3) := by
  let P₃ : Set (ℝ × (Fin 2 → ℝ)) :=
    {p | 0 ≤ p.1 ∧ 0 ≤ p.2 0 ∧ 0 ≤ p.2 1 ∧ p.1 + p.2 0 + p.2 1 ≤ s}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h_mp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h_pre : e ⁻¹' P₃ = simplex3D 0 0 0 s := by
    ext ξ
    simp [e, P₃, simplex3D, Fin.tail]
  have hP₃_meas : MeasurableSet P₃ := by
    have ha : MeasurableSet {p : ℝ × (Fin 2 → ℝ) | 0 ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have hb : MeasurableSet {p : ℝ × (Fin 2 → ℝ) | 0 ≤ p.2 0} :=
      measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd)
    have hc : MeasurableSet {p : ℝ × (Fin 2 → ℝ) | 0 ≤ p.2 1} :=
      measurableSet_le measurable_const ((measurable_pi_apply 1).comp measurable_snd)
    have hd : MeasurableSet {p : ℝ × (Fin 2 → ℝ) | p.1 + p.2 0 + p.2 1 ≤ s} :=
      measurableSet_le (by fun_prop : Measurable fun p : ℝ × (Fin 2 → ℝ) ↦ p.1 + p.2 0 + p.2 1)
        measurable_const
    have h_eq : P₃ =
        {p : ℝ × (Fin 2 → ℝ) | 0 ≤ p.1} ∩ {p | 0 ≤ p.2 0} ∩
          {p | 0 ≤ p.2 1} ∩ {p | p.1 + p.2 0 + p.2 1 ≤ s} := by
      ext p
      simp [P₃, and_assoc]
    rw [h_eq]
    exact ((ha.inter hb).inter hc).inter hd
  rw [← h_pre, h_mp.measure_preimage hP₃_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hP₃_meas]
  have h_sec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' P₃) =
      (Icc 0 s).indicator (fun x ↦ ENNReal.ofReal ((s - x) ^ 2 / 2)) x := by
    intro x
    by_cases hx : x ∈ Icc 0 s
    · rw [indicator_of_mem hx]
      have h_eq : Prod.mk x ⁻¹' P₃ =
          {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ s - x} := by
        ext y
        simp only [mem_preimage, P₃, mem_ofPred_eq]
        constructor
        · rintro ⟨_, hy0, hy1, hsum⟩
          exact ⟨hy0, hy1, by linarith⟩
        · rintro ⟨hy0, hy1, hsum⟩
          exact ⟨hx.1, hy0, hy1, by linarith⟩
      rw [h_eq, volume_simplex2D_std (sub_nonneg.mpr hx.2)]
    · rw [indicator_of_notMem hx]
      have h_eq : Prod.mk x ⁻¹' P₃ = ∅ := by
        ext y
        simp only [mem_preimage, P₃, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx0 hy0 hy1 hsum
        exact hx ⟨hx0, by linarith⟩
      rw [h_eq, measure_empty]
  simp_rw [h_sec]
  rw [lintegral_indicator measurableSet_Icc]
  have h_int_eq : (∫⁻ x in Icc 0 s, ENNReal.ofReal ((s - x) ^ 2 / 2)) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..s, ((s - x) ^ 2 / 2)) := by
    rw [intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Icc fun x _ ↦ by positivity)]
  rw [h_int_eq]
  congr 1
  have h_deriv : ∀ x ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun t ↦ -(s - t) ^ 3 / 6) ((s - x) ^ 2 / 2) x := by
    intro x _
    have hd : HasDerivAt (fun t ↦ s - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub s
    convert (hd.pow 3).neg.div_const 6 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
    (Continuous.intervalIntegrable (by fun_prop) 0 s)]
  ring

/-- Volume of an orthogonal 3D simplex:
$V(\{(\xi_0, \xi_1, \xi_2) \mid a \le \xi_0, b \le \xi_1, c \le \xi_2,
  \xi_0 + \xi_1 + \xi_2 \le d\}) = \frac{1}{6} \max(0, d - a - b - c)^3$. -/
theorem volume_real_simplex3D (a b c d : ℝ) :
    volume.real (simplex3D a b c d) = (1 / 6) * (max 0 (d - a - b - c)) ^ 3 := by
  let v : Fin 3 → ℝ := ![-a, -b, -c]
  have h_shift : simplex3D a b c d = (fun η ↦ η + v) ⁻¹' simplex3D 0 0 0 (d - a - b - c) := by
    ext ξ
    simp only [simplex3D, mem_ofPred_eq, mem_preimage, Pi.add_apply, v]
    have hv0 : (![-a, -b, -c] : Fin 3 → ℝ) 0 = -a := rfl
    have hv1 : (![-a, -b, -c] : Fin 3 → ℝ) 1 = -b := rfl
    have hv2 : (![-a, -b, -c] : Fin 3 → ℝ) 2 = -c := rfl
    rw [hv0, hv1, hv2]
    constructor
    · rintro ⟨h0, h1, h2, hsum⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, hsum⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [measureReal_def, h_shift, measure_preimage_add_right volume v]
  rcases le_total (d - a - b - c) 0 with hs | hs
  · have h_empty : simplex3D 0 0 0 (d - a - b - c) ⊆ {0} := by
      intro ξ hξ
      simp only [simplex3D, mem_ofPred_eq] at hξ
      ext i
      fin_cases i
      · simp; linarith [hξ.1, hξ.2.1, hξ.2.2.1, hξ.2.2.2]
      · simp; linarith [hξ.1, hξ.2.1, hξ.2.2.1, hξ.2.2.2]
      · simp; linarith [hξ.1, hξ.2.1, hξ.2.2.1, hξ.2.2.2]
    have h_vol_zero : volume (simplex3D 0 0 0 (d - a - b - c)) = 0 :=
      measure_mono_null h_empty (measure_singleton 0)
    rw [h_vol_zero, max_eq_left hs]
    simp
  · rw [volume_simplex3D_std hs, max_eq_right hs, ENNReal.toReal_ofReal (by positivity)]

lemma volume_unitTetrahedronCell : volume unitTetrahedronCell = ENNReal.ofReal (1 / 6) := by
  rw [unitTetrahedronCell_eq_simplex3D, volume_simplex3D_std zero_le_one]
  norm_num

lemma volume_unitTetrahedronCell_ne_top : volume unitTetrahedronCell ≠ ⊤ := by
  rw [volume_unitTetrahedronCell]
  exact ENNReal.ofReal_ne_top

/-- Volume of the 3D reference unit tetrahedron $T_3$ (Section 3.3.1, line 455):
$V(T_3) = 1/6$. -/
@[simp]
theorem volume_real_unitTetrahedronCell : volume.real unitTetrahedronCell = 1 / 6 := by
  rw [unitTetrahedronCell_eq_simplex3D, volume_real_simplex3D]
  norm_num

/-- Set-theoretic intersection $T_3 \cap (T_3 - \delta)$ expressed as an orthogonal 3D simplex. -/
lemma unitTetrahedronCell_inter_translateBack (δ : Fin 3 → ℝ) :
    unitTetrahedronCell ∩ translateBack unitTetrahedronCell δ =
      simplex3D (max 0 (-δ 0)) (max 0 (-δ 1)) (max 0 (-δ 2))
        (1 - max 0 (δ 0 + δ 1 + δ 2)) := by
  ext ξ
  simp only [unitTetrahedronCell, simplex3D, mem_inter_iff, mem_translateBack, mem_ofPred_eq,
    Pi.add_apply, max_le_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2, hsum⟩, ⟨h0', h1', h2', hsum'⟩⟩
    refine ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ?_⟩
    rcases le_total 0 (δ 0 + δ 1 + δ 2) with hs | hs
    · rw [max_eq_right hs]; linarith
    · rw [max_eq_left hs]; linarith
  · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, hsum⟩
    refine ⟨⟨h0, h1, h2, ?_⟩, ⟨by linarith, by linarith, by linarith, ?_⟩⟩
    · have : 0 ≤ max 0 (δ 0 + δ 1 + δ 2) := le_max_left _ _
      linarith
    · have : δ 0 + δ 1 + δ 2 ≤ max 0 (δ 0 + δ 1 + δ 2) := le_max_right _ _
      linarith

/-- Unconditional closed-form intersection volume for the 3D unit tetrahedron $T_3$ and any
displacement $\delta \in \mathbb{R}^3$:
$V(T_3 \cap (T_3 - \delta)) =
  \frac{1}{6} \max(0, 1 - \max(0, \delta_0 + \delta_1 + \delta_2)
    - \max(0, -\delta_0) - \max(0, -\delta_1) - \max(0, -\delta_2))^3$. -/
theorem volume_real_unitTetrahedronCell_inter_translateBack (δ : Fin 3 → ℝ) :
    volume.real (unitTetrahedronCell ∩ translateBack unitTetrahedronCell δ) =
      (1 / 6) * (max 0 (1 - max 0 (δ 0 + δ 1 + δ 2) -
        max 0 (-δ 0) - max 0 (-δ 1) - max 0 (-δ 2))) ^ 3 := by
  rw [unitTetrahedronCell_inter_translateBack, volume_real_simplex3D]

/-- Eight-branch piecewise intersection volume formula for the 3D unit tetrahedron $T_3$
(Section 3.3.1, lines 441–450, with branches 3 and 4 aligned with lines 467–468). -/
noncomputable def unitTetrahedronPiecewiseInterVol (δ : Fin 3 → ℝ) : ℝ :=
  let dξ := δ 0
  let dη := δ 1
  let dζ := δ 2
  let s := dξ + dη + dζ
  if 0 ≤ dξ * dη ∧ 0 ≤ dξ * dζ ∧ |s| ≤ 1 then
    (1 / 6) * (1 - |dξ| - |dη| - |dζ|) ^ 3
  else if dξ * dη < 0 ∧ dξ * dζ < 0 ∧ dξ * s < 0 ∧ |dη + dζ| ≤ 1 then
    (1 / 6) * (1 - |dη| - |dζ|) ^ 3
  else if dξ * dη < 0 ∧ dη * dζ < 0 ∧ dη * s < 0 ∧ |dξ + dζ| ≤ 1 then
    (1 / 6) * (1 - |dξ| - |dζ|) ^ 3
  else if dξ * dζ < 0 ∧ dη * dζ < 0 ∧ dζ * s < 0 ∧ |dξ + dη| ≤ 1 then
    (1 / 6) * (1 - |dξ| - |dη|) ^ 3
  else if dη * s < 0 ∧ dζ * s < 0 ∧ |dξ| ≤ 1 then
    (1 / 6) * (1 - |dξ|) ^ 3
  else if dξ * s < 0 ∧ dζ * s < 0 ∧ |dη| ≤ 1 then
    (1 / 6) * (1 - |dη|) ^ 3
  else if dξ * s < 0 ∧ dη * s < 0 ∧ |dζ| ≤ 1 then
    (1 / 6) * (1 - |dζ|) ^ 3
  else
    0

/-- Eight-branch piecewise conditional escape probability formula for the 3D unit tetrahedron $T_3$
(Section 3.3.1, lines 464–473). -/
noncomputable def unitTetrahedronPiecewiseCondEscapeProb (δ : Fin 3 → ℝ) : ℝ :=
  let dξ := δ 0
  let dη := δ 1
  let dζ := δ 2
  let s := dξ + dη + dζ
  if 0 ≤ dξ * dη ∧ 0 ≤ dξ * dζ ∧ |s| ≤ 1 then
    1 - (1 - |dξ| - |dη| - |dζ|) ^ 3
  else if dξ * dη < 0 ∧ dξ * dζ < 0 ∧ dξ * s < 0 ∧ |dη + dζ| ≤ 1 then
    1 - (1 - |dη| - |dζ|) ^ 3
  else if dξ * dη < 0 ∧ dη * dζ < 0 ∧ dη * s < 0 ∧ |dξ + dζ| ≤ 1 then
    1 - (1 - |dξ| - |dζ|) ^ 3
  else if dξ * dζ < 0 ∧ dη * dζ < 0 ∧ dζ * s < 0 ∧ |dξ + dη| ≤ 1 then
    1 - (1 - |dξ| - |dη|) ^ 3
  else if dη * s < 0 ∧ dζ * s < 0 ∧ |dξ| ≤ 1 then
    1 - (1 - |dξ|) ^ 3
  else if dξ * s < 0 ∧ dζ * s < 0 ∧ |dη| ≤ 1 then
    1 - (1 - |dη|) ^ 3
  else if dξ * s < 0 ∧ dη * s < 0 ∧ |dζ| ≤ 1 then
    1 - (1 - |dζ|) ^ 3
  else
    1

lemma unitTetrahedronPiecewiseCondEscapeProb_eq_one_sub (δ : Fin 3 → ℝ) :
    unitTetrahedronPiecewiseCondEscapeProb δ =
      1 - unitTetrahedronPiecewiseInterVol δ / (1 / 6) := by
  simp only [unitTetrahedronPiecewiseCondEscapeProb, unitTetrahedronPiecewiseInterVol]
  split_ifs <;> ring

private lemma ite_eq_of_true {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  simp [hp]

private lemma ite_eq_of_false {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  simp [hp]

private lemma piecewise_interVol_eq_closed_pos {dξ dη dζ : ℝ}
    (hdξ : 0 < dξ) (hdη : dη ≠ 0) (hdζ : dζ ≠ 0) (hs : dξ + dη + dζ ≠ 0) :
    (let s := dξ + dη + dζ
     if 0 ≤ dξ * dη ∧ 0 ≤ dξ * dζ ∧ |s| ≤ 1 then
       (1 / 6) * (1 - |dξ| - |dη| - |dζ|) ^ 3
     else if dξ * dη < 0 ∧ dξ * dζ < 0 ∧ dξ * s < 0 ∧ |dη + dζ| ≤ 1 then
       (1 / 6) * (1 - |dη| - |dζ|) ^ 3
     else if dξ * dη < 0 ∧ dη * dζ < 0 ∧ dη * s < 0 ∧ |dξ + dζ| ≤ 1 then
       (1 / 6) * (1 - |dξ| - |dζ|) ^ 3
     else if dξ * dζ < 0 ∧ dη * dζ < 0 ∧ dζ * s < 0 ∧ |dξ + dη| ≤ 1 then
       (1 / 6) * (1 - |dξ| - |dη|) ^ 3
     else if dη * s < 0 ∧ dζ * s < 0 ∧ |dξ| ≤ 1 then
       (1 / 6) * (1 - |dξ|) ^ 3
     else if dξ * s < 0 ∧ dζ * s < 0 ∧ |dη| ≤ 1 then
       (1 / 6) * (1 - |dη|) ^ 3
     else if dξ * s < 0 ∧ dη * s < 0 ∧ |dζ| ≤ 1 then
       (1 / 6) * (1 - |dζ|) ^ 3
     else 0) =
    (1 / 6) * (max 0 (1 - max 0 (dξ + dη + dζ) -
      max 0 (-dξ) - max 0 (-dη) - max 0 (-dζ))) ^ 3 := by
  dsimp only
  set s := dξ + dη + dζ
  rcases lt_or_gt_of_ne hdη with hη_neg | hη_pos <;>
    rcases lt_or_gt_of_ne hdζ with hζ_neg | hζ_pos
  · -- Case: dξ > 0, dη < 0, dζ < 0
    have h1 : dξ * dη < 0 := mul_neg_of_pos_of_neg hdξ hη_neg
    have h2 : dξ * dζ < 0 := mul_neg_of_pos_of_neg hdξ hζ_neg
    have h3 : 0 < dη * dζ := mul_pos_of_neg_of_neg hη_neg hζ_neg
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · -- Subcase: s < 0 (Branch 2)
      have hξs : dξ * s < 0 := mul_neg_of_pos_of_neg hdξ hs_neg
      have hηs : 0 < dη * s := mul_pos_of_neg_of_neg hη_neg hs_neg
      have hζs : 0 < dζ * s := mul_pos_of_neg_of_neg hζ_neg hs_neg
      have h_rhs : 1 - max 0 s - max 0 (-dξ) - max 0 (-dη) - max 0 (-dζ) =
          1 - |dη| - |dζ| := by
        rw [max_eq_left hs_neg.le, max_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith),
          abs_of_neg hη_neg, abs_of_neg hζ_neg]
        ring
      rw [h_rhs]
      have h_abs : |dη + dζ| = |dη| + |dζ| := by
        rw [abs_of_neg (by linarith), abs_of_neg hη_neg, abs_of_neg hζ_neg]
        ring
      by_cases hle : |dη + dζ| ≤ 1
      · rw [ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_true ⟨h1, h2, hξs, hle⟩,
          max_eq_right (by linarith [h_abs.symm ▸ hle])]
      · push Not at hle
        rw [ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2.2]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          max_eq_left (by linarith [h_abs.symm ▸ hle])]
        ring
    · -- Subcase: s > 0 (Branch 5)
      have hξs : 0 < dξ * s := mul_pos hdξ hs_pos
      have hηs : dη * s < 0 := mul_neg_of_neg_of_pos hη_neg hs_pos
      have hζs : dζ * s < 0 := mul_neg_of_neg_of_pos hζ_neg hs_pos
      have h_rhs : 1 - max 0 s - max 0 (-dξ) - max 0 (-dη) - max 0 (-dζ) =
          1 - |dξ| := by
        rw [max_eq_right hs_pos.le, max_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith),
          abs_of_pos hdξ]
        dsimp only [s]; ring
      rw [h_rhs]
      by_cases hle : |dξ| ≤ 1
      · rw [ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_true ⟨hηs, hζs, hle⟩,
          max_eq_right (by linarith)]
      · push Not at hle
        rw [ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          max_eq_left (by linarith)]
        ring
  · -- Case: dξ > 0, dη < 0, dζ > 0
    have h1 : dξ * dη < 0 := mul_neg_of_pos_of_neg hdξ hη_neg
    have h2 : 0 < dξ * dζ := mul_pos hdξ hζ_pos
    have h3 : dη * dζ < 0 := mul_neg_of_neg_of_pos hη_neg hζ_pos
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · -- Subcase: s < 0 (Branch 6)
      have hξs : dξ * s < 0 := mul_neg_of_pos_of_neg hdξ hs_neg
      have hηs : 0 < dη * s := mul_pos_of_neg_of_neg hη_neg hs_neg
      have hζs : dζ * s < 0 := mul_neg_of_pos_of_neg hζ_pos hs_neg
      have h_rhs : 1 - max 0 s - max 0 (-dξ) - max 0 (-dη) - max 0 (-dζ) =
          1 - |dη| := by
        rw [max_eq_left hs_neg.le, max_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_neg hη_neg]
        ring
      rw [h_rhs]
      by_cases hle : |dη| ≤ 1
      · rw [ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_true ⟨hξs, hζs, hle⟩,
          max_eq_right (by linarith)]
      · push Not at hle
        rw [ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          max_eq_left (by linarith)]
        ring
    · -- Subcase: s > 0 (Branch 3)
      have hξs : 0 < dξ * s := mul_pos hdξ hs_pos
      have hηs : dη * s < 0 := mul_neg_of_neg_of_pos hη_neg hs_pos
      have hζs : 0 < dζ * s := mul_pos hζ_pos hs_pos
      have h_rhs : 1 - max 0 s - max 0 (-dξ) - max 0 (-dη) - max 0 (-dζ) =
          1 - |dξ| - |dζ| := by
        rw [max_eq_right hs_pos.le, max_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_pos hdξ, abs_of_pos hζ_pos]
        dsimp only [s]; ring
      rw [h_rhs]
      have h_abs : |dξ + dζ| = |dξ| + |dζ| := by
        rw [abs_of_pos (by linarith), abs_of_pos hdξ, abs_of_pos hζ_pos]
      by_cases hle : |dξ + dζ| ≤ 1
      · rw [ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_true ⟨h1, h3, hηs, hle⟩,
          max_eq_right (by linarith [h_abs.symm ▸ hle])]
      · push Not at hle
        rw [ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2.2]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          max_eq_left (by linarith [h_abs.symm ▸ hle])]
        ring
  · -- Case: dξ > 0, dη > 0, dζ < 0
    have h1 : 0 < dξ * dη := mul_pos hdξ hη_pos
    have h2 : dξ * dζ < 0 := mul_neg_of_pos_of_neg hdξ hζ_neg
    have h3 : dη * dζ < 0 := mul_neg_of_pos_of_neg hη_pos hζ_neg
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · -- Subcase: s < 0 (Branch 7)
      have hξs : dξ * s < 0 := mul_neg_of_pos_of_neg hdξ hs_neg
      have hηs : dη * s < 0 := mul_neg_of_pos_of_neg hη_pos hs_neg
      have hζs : 0 < dζ * s := mul_pos_of_neg_of_neg hζ_neg hs_neg
      have h_rhs : 1 - max 0 s - max 0 (-dξ) - max 0 (-dη) - max 0 (-dζ) =
          1 - |dζ| := by
        rw [max_eq_left hs_neg.le, max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_right (by linarith),
          abs_of_neg hζ_neg]
        ring
      rw [h_rhs]
      by_cases hle : |dζ| ≤ 1
      · rw [ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_true ⟨hξs, hηs, hle⟩,
          max_eq_right (by linarith)]
      · push Not at hle
        rw [ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2]),
          max_eq_left (by linarith)]
        ring
    · -- Subcase: s > 0 (Branch 4)
      have hξs : 0 < dξ * s := mul_pos hdξ hs_pos
      have hηs : 0 < dη * s := mul_pos hη_pos hs_pos
      have hζs : dζ * s < 0 := mul_neg_of_neg_of_pos hζ_neg hs_pos
      have h_rhs : 1 - max 0 s - max 0 (-dξ) - max 0 (-dη) - max 0 (-dζ) =
          1 - |dξ| - |dη| := by
        rw [max_eq_right hs_pos.le, max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_right (by linarith),
          abs_of_pos hdξ, abs_of_pos hη_pos]
        dsimp only [s]; ring
      rw [h_rhs]
      have h_abs : |dξ + dη| = |dξ| + |dη| := by
        rw [abs_of_pos (by linarith), abs_of_pos hdξ, abs_of_pos hη_pos]
      by_cases hle : |dξ + dη| ≤ 1
      · rw [ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_true ⟨h2, h3, hζs, hle⟩,
          max_eq_right (by linarith [h_abs.symm ▸ hle])]
      · push Not at hle
        rw [ite_eq_of_false (by intro h; linarith [h.2.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.2.2.2]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          ite_eq_of_false (by intro h; linarith [h.1]),
          max_eq_left (by linarith [h_abs.symm ▸ hle])]
        ring
  · -- Case: dξ > 0, dη > 0, dζ > 0 (Branch 1)
    have h1 : 0 ≤ dξ * dη := (mul_pos hdξ hη_pos).le
    have h2 : 0 ≤ dξ * dζ := (mul_pos hdξ hζ_pos).le
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have h_rhs : 1 - max 0 s - max 0 (-dξ) - max 0 (-dη) - max 0 (-dζ) =
        1 - |dξ| - |dη| - |dζ| := by
      rw [max_eq_right hs_pos.le, max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith),
        abs_of_pos hdξ, abs_of_pos hη_pos, abs_of_pos hζ_pos]
      dsimp only [s]; ring
    rw [h_rhs]
    have h_abs : |s| = |dξ| + |dη| + |dζ| := by
      rw [abs_of_pos hs_pos, abs_of_pos hdξ, abs_of_pos hη_pos, abs_of_pos hζ_pos]
    by_cases hle : |s| ≤ 1
    · rw [ite_eq_of_true ⟨h1, h2, hle⟩, max_eq_right (by linarith [h_abs.symm ▸ hle])]
    · push Not at hle
      have hξs : 0 < dξ * s := mul_pos hdξ hs_pos
      have hηs : 0 < dη * s := mul_pos hη_pos hs_pos
      have hζs : 0 < dζ * s := mul_pos hζ_pos hs_pos
      rw [ite_eq_of_false (by intro h; linarith [h.2.2]),
        ite_eq_of_false (by intro h; linarith [h.1]),
        ite_eq_of_false (by intro h; linarith [h.1]),
        ite_eq_of_false (by intro h; linarith [h.1]),
        ite_eq_of_false (by intro h; linarith [h.1]),
        ite_eq_of_false (by intro h; linarith [h.1]),
        ite_eq_of_false (by intro h; linarith [h.1]),
        max_eq_left (by linarith [h_abs.symm ▸ hle])]
      ring

private lemma max_zero_symm_neg (dξ dη dζ : ℝ) :
    1 - max 0 (-dξ + -dη + -dζ) - max 0 (- -dξ) - max 0 (- -dη) - max 0 (- -dζ) =
      1 - max 0 (dξ + dη + dζ) - max 0 (-dξ) - max 0 (-dη) - max 0 (-dζ) := by
  have h1 : -dξ + -dη + -dζ = -(dξ + dη + dζ) := by ring
  rw [h1, neg_neg, neg_neg, neg_neg]
  rcases le_total 0 (dξ + dη + dζ) with hs | hs <;>
    rcases le_total 0 dξ with hξ | hξ <;>
    rcases le_total 0 dη with hη | hη <;>
    rcases le_total 0 dζ with hζ | hζ
  all_goals
    simp only [max_eq_left, max_eq_right, hs, hξ, hη, hζ,
      Left.nonneg_neg_iff.mpr, Left.neg_nonpos_iff.mpr]
    ring

/-- Equivalence between the 8-branch piecewise intersection volume and the exact intersection
volume off the four coordinate/diagonal hyperplanes $\delta_0 = 0$, $\delta_1 = 0$,
$\delta_2 = 0$, $\delta_0 + \delta_1 + \delta_2 = 0$. -/
theorem unitTetrahedronPiecewiseInterVol_eq_of_ne_zero {δ : Fin 3 → ℝ}
    (h0 : δ 0 ≠ 0) (h1 : δ 1 ≠ 0) (h2 : δ 2 ≠ 0) (hs : δ 0 + δ 1 + δ 2 ≠ 0) :
    unitTetrahedronPiecewiseInterVol δ =
      volume.real (unitTetrahedronCell ∩ translateBack unitTetrahedronCell δ) := by
  rw [volume_real_unitTetrahedronCell_inter_translateBack]
  rcases lt_or_gt_of_ne h0 with h0_neg | h0_pos
  · have h_symm : unitTetrahedronPiecewiseInterVol δ =
        unitTetrahedronPiecewiseInterVol (-δ) := by
      simp only [unitTetrahedronPiecewiseInterVol, Pi.neg_apply, neg_mul_neg, abs_neg]
      have h_s : -δ 0 + -δ 1 + -δ 2 = -(δ 0 + δ 1 + δ 2) := by ring
      have h_yz : -δ 1 + -δ 2 = -(δ 1 + δ 2) := by ring
      have h_xz : -δ 0 + -δ 2 = -(δ 0 + δ 2) := by ring
      have h_xy : -δ 0 + -δ 1 = -(δ 0 + δ 1) := by ring
      rw [h_s, h_yz, h_xz, h_xy, abs_neg, abs_neg, abs_neg, abs_neg,
        neg_mul_neg, neg_mul_neg, neg_mul_neg]
    rw [h_symm]
    have h_pos := piecewise_interVol_eq_closed_pos (dξ := -δ 0) (dη := -δ 1) (dζ := -δ 2)
      (neg_pos.mpr h0_neg) (neg_ne_zero.mpr h1) (neg_ne_zero.mpr h2)
      (by intro h; exact hs (by linarith))
    dsimp only [unitTetrahedronPiecewiseInterVol, Pi.neg_apply]
    rw [h_pos, max_zero_symm_neg]
  · exact piecewise_interVol_eq_closed_pos h0_pos h1 h2 hs

/-- Equivalence between the 8-branch piecewise conditional escape probability and
`condEscapeProb unitTetrahedronCell δ` off the four hyperplanes $\delta_0 = 0$, $\delta_1 = 0$,
$\delta_2 = 0$, $\delta_0 + \delta_1 + \delta_2 = 0$ (Section 3.3.1, lines 464–473). -/
theorem unitTetrahedronPiecewiseCondEscapeProb_eq_of_ne_zero {δ : Fin 3 → ℝ}
    (h0 : δ 0 ≠ 0) (h1 : δ 1 ≠ 0) (h2 : δ 2 ≠ 0) (hs : δ 0 + δ 1 + δ 2 ≠ 0) :
    unitTetrahedronPiecewiseCondEscapeProb δ =
      condEscapeProb unitTetrahedronCell δ := by
  rw [unitTetrahedronPiecewiseCondEscapeProb_eq_one_sub,
    unitTetrahedronPiecewiseInterVol_eq_of_ne_zero h0 h1 h2 hs,
    condEscapeProb_eq_one_sub_condTransitionProb measurableSet_unitTetrahedronCell
      (by rw [volume_real_unitTetrahedronCell]; norm_num) volume_unitTetrahedronCell_ne_top δ,
    condTransitionProb_def, volume_real_unitTetrahedronCell]

private lemma ae_coord_ne_zero (i : Fin 3) :
    ∀ᵐ δ : Fin 3 → ℝ, δ i ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, Decidable.not_not]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i
  have h_mp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i
  have h_pre : e ⁻¹' ({(0 : ℝ)} ×ˢ (univ : Set (Fin 2 → ℝ))) = {δ : Fin 3 → ℝ | δ i = 0} := by
    ext δ
    simp [e]
  have h_meas : MeasurableSet ({(0 : ℝ)} ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ
  rw [← h_pre, h_mp.measure_preimage h_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

private lemma ae_sum_ne_zero :
    ∀ᵐ δ : Fin 3 → ℝ, δ 0 + δ 1 + δ 2 ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, Decidable.not_not]
  let P : Set (ℝ × (Fin 2 → ℝ)) := {p | p.1 + p.2 0 + p.2 1 = 0}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h_mp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h_pre : e ⁻¹' P = {δ : Fin 3 → ℝ | δ 0 + δ 1 + δ 2 = 0} := by
    ext δ
    simp [e, P, Fin.tail]
  have hP_meas : MeasurableSet P :=
    measurableSet_eq_fun (by fun_prop : Measurable fun p : ℝ × (Fin 2 → ℝ) ↦ p.1 + p.2 0 + p.2 1)
      measurable_const
  rw [← h_pre, h_mp.measure_preimage hP_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hP_meas]
  have h_sec : ∀ y : Fin 2 → ℝ, volume ((fun x : ℝ ↦ (x, y)) ⁻¹' P) = 0 := by
    intro y
    have h_eq : (fun x : ℝ ↦ (x, y)) ⁻¹' P = {-(y 0 + y 1)} := by
      ext x
      simp only [mem_preimage, P, mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [h_eq, measure_singleton]
  simp [h_sec]

/-- Almost-everywhere equality between the 8-branch piecewise intersection volume and the exact
intersection volume on $\mathbb{R}^3$. -/
theorem unitTetrahedronPiecewiseInterVol_ae_eq :
    unitTetrahedronPiecewiseInterVol =ᵐ[volume]
      fun δ ↦ volume.real (unitTetrahedronCell ∩ translateBack unitTetrahedronCell δ) := by
  filter_upwards [ae_coord_ne_zero 0, ae_coord_ne_zero 1, ae_coord_ne_zero 2, ae_sum_ne_zero]
    with δ h0 h1 h2 hs
  exact unitTetrahedronPiecewiseInterVol_eq_of_ne_zero h0 h1 h2 hs

/-- Almost-everywhere equality between the 8-branch piecewise conditional escape probability and
`condEscapeProb unitTetrahedronCell` on $\mathbb{R}^3$. -/
theorem unitTetrahedronPiecewiseCondEscapeProb_ae_eq :
    unitTetrahedronPiecewiseCondEscapeProb =ᵐ[volume]
      condEscapeProb unitTetrahedronCell := by
  filter_upwards [ae_coord_ne_zero 0, ae_coord_ne_zero 1, ae_coord_ne_zero 2, ae_sum_ne_zero]
    with δ h0 h1 h2 hs
  exact unitTetrahedronPiecewiseCondEscapeProb_eq_of_ne_zero h0 h1 h2 hs

/-- Exact equality of local-coordinate cell escape probability integrals using the 8-branch
piecewise formula for the 3D unit tetrahedron $T_3$. -/
theorem integral_condEscapeProb_unitTetrahedronCell_eq_piecewise
    (f : (Fin 3 → ℝ) → ℝ) :
    ∫ δ : Fin 3 → ℝ, condEscapeProb unitTetrahedronCell δ * f δ =
      ∫ δ : Fin 3 → ℝ, unitTetrahedronPiecewiseCondEscapeProb δ * f δ := by
  refine integral_congr_ae ?_
  filter_upwards [unitTetrahedronPiecewiseCondEscapeProb_ae_eq] with δ hδ
  rw [hδ]

/-- Counterexample witness at $\Delta\boldsymbol\xi = (1/4, -1/8, 1/2)$ showing that the third
branch guard of the 3D tetrahedral intersection volume (`arXiv:2404.00314v1`, Section 3.3.1,
line 444) holds while the printed expression $(1/6)(1 - |\Delta\xi| - |\Delta\eta|)^3 = 125/3072$
differs from the true intersection volume $V(T_3 \cap (T_3 - \Delta\boldsymbol\xi)) = 1/384$
(whereas the corrected expression $(1/6)(1 - |\Delta\xi| - |\Delta\zeta|)^3 = 1/384$ matches
line 467). -/
theorem source_line444_transposition_counterexample :
    let δ : Fin 3 → ℝ := ![1 / 4, -1 / 8, 1 / 2]
    (δ 0 * δ 1 < 0 ∧ δ 1 * δ 2 < 0 ∧ δ 1 * (δ 0 + δ 1 + δ 2) < 0 ∧ |δ 0 + δ 2| ≤ 1) ∧
      volume.real (unitTetrahedronCell ∩ translateBack unitTetrahedronCell δ) = 1 / 384 ∧
      unitTetrahedronPiecewiseInterVol δ = 1 / 384 ∧
      (1 / 6 : ℝ) * (1 - |δ 0| - |δ 1|) ^ 3 = 125 / 3072 ∧
      (125 / 3072 : ℝ) ≠ 1 / 384 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  · rw [volume_real_unitTetrahedronCell_inter_translateBack]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  · rw [unitTetrahedronPiecewiseInterVol_eq_of_ne_zero]
    · rw [volume_real_unitTetrahedronCell_inter_translateBack]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    · simp only [Matrix.cons_val_zero]; norm_num
    · simp only [Matrix.cons_val_one]; norm_num
    · simp only [Matrix.cons_val_two]; norm_num
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end UnitTetrahedron3D

section Affine3DElements

/-- Transformation matrix $A \in \mathbb{R}^{3 \times 3}$ with columns $B - A$, $C - A$, $D - A$
mapping the standard basis of $\mathbb{R}^3$ to the edges of a tetrahedron or parallelepiped
based at $A$ (`\eqref{eq:affine_tetrahedral}`). -/
def cellMatrix3D (A B C D : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => B i - A i
    | 1 => C i - A i
    | 2 => D i - A i

/-- Local-to-global affine transformation $g(\boldsymbol\xi) = A\boldsymbol\xi + \boldsymbol b$
with $A = \mathrm{cellMatrix3D}(A, B, C, D)$ and $\boldsymbol b = A$
(`\eqref{eq:affine_tetrahedral}`). -/
def cellAffine3D (A B C D : Fin 3 → ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  affineTransform (cellMatrix3D A B C D) A

/-- Parallelepipedal cell $\Omega_j = g(C_3)$ spanned from vertex $A$ along edges $B - A$,
$C - A$, $D - A$ (Section 3.3.2, line 480). -/
def parallelepipedCell (A B C D : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  cellAffine3D A B C D '' unitCubeCell

lemma cellAffine3D_apply (A B C D ξ : Fin 3 → ℝ) :
    cellAffine3D A B C D ξ =
      A + ξ 0 • (B - A) + ξ 1 • (C - A) + ξ 2 • (D - A) := by
  ext i
  simp only [cellAffine3D, affineTransform_def, cellMatrix3D, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

@[simp]
lemma cellAffine3D_zero (A B C D : Fin 3 → ℝ) :
    cellAffine3D A B C D 0 = A := by
  simp [cellAffine3D_apply]

@[simp]
lemma cellAffine3D_100 (A B C D : Fin 3 → ℝ) :
    cellAffine3D A B C D ![1, 0, 0] = B := by
  ext i
  simp [cellAffine3D_apply]

@[simp]
lemma cellAffine3D_010 (A B C D : Fin 3 → ℝ) :
    cellAffine3D A B C D ![0, 1, 0] = C := by
  ext i
  simp [cellAffine3D_apply]

@[simp]
lemma cellAffine3D_001 (A B C D : Fin 3 → ℝ) :
    cellAffine3D A B C D ![0, 0, 1] = D := by
  ext i
  simp [cellAffine3D_apply]

@[simp]
lemma cellAffine3D_110 (A B C D : Fin 3 → ℝ) :
    cellAffine3D A B C D ![1, 1, 0] = B + C - A := by
  ext i
  simp [cellAffine3D_apply]
  ring

@[simp]
lemma cellAffine3D_101 (A B C D : Fin 3 → ℝ) :
    cellAffine3D A B C D ![1, 0, 1] = B + D - A := by
  ext i
  simp [cellAffine3D_apply]
  ring

@[simp]
lemma cellAffine3D_011 (A B C D : Fin 3 → ℝ) :
    cellAffine3D A B C D ![0, 1, 1] = C + D - A := by
  ext i
  simp [cellAffine3D_apply]
  ring

@[simp]
lemma cellAffine3D_111 (A B C D : Fin 3 → ℝ) :
    cellAffine3D A B C D ![1, 1, 1] = B + C + D - (2 : ℝ) • A := by
  ext i
  simp [cellAffine3D_apply]
  ring

private def cellAffineMap3D (A B C D : Fin 3 → ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (cellMatrix3D A B C D)).toAffineMap + AffineMap.const ℝ (Fin 3 → ℝ) A

private lemma coe_cellAffineMap3D (A B C D : Fin 3 → ℝ) :
    (cellAffineMap3D A B C D : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = cellAffine3D A B C D := by
  ext ξ
  rfl

private lemma convex_unitTetrahedronCell : Convex ℝ unitTetrahedronCell := by
  intro ξ hξ η hη a b ha hb hab
  simp only [unitTetrahedronCell, mem_ofPred_eq] at hξ hη ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith [hξ.1, hη.1], by nlinarith [hξ.2.1, hη.2.1],
    by nlinarith [hξ.2.2.1, hη.2.2.1], ?_⟩
  have h_lin :
      (a * ξ 0 + b * η 0) + (a * ξ 1 + b * η 1) + (a * ξ 2 + b * η 2) =
        a * (ξ 0 + ξ 1 + ξ 2) + b * (η 0 + η 1 + η 2) := by ring
  rw [h_lin]
  nlinarith [hξ.2.2.2, hη.2.2.2]

private lemma unitTetrahedronCell_eq_convexHull :
    unitTetrahedronCell = convexHull ℝ {0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by
  apply Subset.antisymm
  · intro ξ hξ
    simp only [unitTetrahedronCell, mem_ofPred_eq] at hξ
    let V : Set (Fin 3 → ℝ) := {0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
    have hconv : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
    have hp0 : (0 : Fin 3 → ℝ) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hp1 : (![1, 0, 0] : Fin 3 → ℝ) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hp2 : (![0, 1, 0] : Fin 3 → ℝ) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hp3 : (![0, 0, 1] : Fin 3 → ℝ) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    set w0 := 1 - ξ 0 - ξ 1 - ξ 2
    set w1 := ξ 0
    set w2 := ξ 1
    set w3 := ξ 2
    have hw0 : 0 ≤ w0 := by linarith [hξ.2.2.2]
    have hw1 : 0 ≤ w1 := hξ.1
    have hw2 : 0 ≤ w2 := hξ.2.1
    have hw3 : 0 ≤ w3 := hξ.2.2.1
    have h_comb :
        w0 • (0 : Fin 3 → ℝ) + w1 • ![1, 0, 0] + w2 • ![0, 1, 0] + w3 • ![0, 0, 1] = ξ := by
      ext i
      fin_cases i <;> simp [w0, w1, w2, w3]
    rw [← h_comb]
    by_cases h123 : w1 + w2 + w3 = 0
    · have hw1_0 : w1 = 0 := by linarith
      have hw2_0 : w2 = 0 := by linarith
      have hw3_0 : w3 = 0 := by linarith
      have hw0_1 : w0 = 1 := by linarith
      simpa [hw0_1, hw1_0, hw2_0, hw3_0] using hp0
    · have h123_pos : 0 < w1 + w2 + w3 := lt_of_le_of_ne (by linarith) (Ne.symm h123)
      set s123 := w1 + w2 + w3
      have hu123 : (w1 / s123) • (![1, 0, 0] : Fin 3 → ℝ) +
          (w2 / s123) • ![0, 1, 0] + (w3 / s123) • ![0, 0, 1] ∈ convexHull ℝ V := by
        by_cases h23 : w2 + w3 = 0
        · have hw2_0 : w2 = 0 := by linarith
          have hw3_0 : w3 = 0 := by linarith
          have hw1_eq : w1 / s123 = 1 := by
            have hs1 : s123 = w1 := by linarith
            rw [hs1, div_self (by linarith)]
          simpa [hw1_eq, hw2_0, hw3_0] using hp1
        · have h23_pos : 0 < w2 + w3 := lt_of_le_of_ne (by linarith) (Ne.symm h23)
          set s23 := w2 + w3
          have hu23 : (w2 / s23) • (![0, 1, 0] : Fin 3 → ℝ) +
              (w3 / s23) • ![0, 0, 1] ∈ convexHull ℝ V :=
            hconv hp2 hp3 (div_nonneg hw2 h23_pos.le) (div_nonneg hw3 h23_pos.le)
              (by dsimp only [s23]; field_simp; exact div_self h23)
          have h_step := hconv hp1 hu23 (div_nonneg hw1 h123_pos.le)
            (div_nonneg h23_pos.le h123_pos.le)
            (by field_simp; ring)
          have h_vec1 :
              (w1 / s123) • (![1, 0, 0] : Fin 3 → ℝ) +
                (w2 / s123) • ![0, 1, 0] + (w3 / s123) • ![0, 0, 1] =
              (w1 / s123) • ![1, 0, 0] +
                (s23 / s123) • ((w2 / s23) • ![0, 1, 0] + (w3 / s23) • ![0, 0, 1]) := by
            ext i
            fin_cases i <;> simp <;> field_simp
          rwa [h_vec1]
      have h_all := hconv hp0 hu123 hw0 h123_pos.le (by linarith)
      have h_vec0 :
          w0 • (0 : Fin 3 → ℝ) + w1 • ![1, 0, 0] + w2 • ![0, 1, 0] + w3 • ![0, 0, 1] =
          w0 • (0 : Fin 3 → ℝ) +
            s123 • ((w1 / s123) • ![1, 0, 0] +
              (w2 / s123) • ![0, 1, 0] + (w3 / s123) • ![0, 0, 1]) := by
        ext i
        fin_cases i <;> simp <;> field_simp
      rwa [h_vec0]
  · refine convexHull_min ?_ convex_unitTetrahedronCell
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [unitTetrahedronCell]

/-- The local-to-global 3D affine transformation maps the reference unit tetrahedron $T_3$ onto
the convex hull $\mathrm{conv}\{A, B, C, D\}$ (`\eqref{eq:432}`). -/
theorem cellAffine3D_image_unitTetrahedronCell (A B C D : Fin 3 → ℝ) :
    cellAffine3D A B C D '' unitTetrahedronCell = convexHull ℝ {A, B, C, D} := by
  rw [← coe_cellAffineMap3D, unitTetrahedronCell_eq_convexHull, AffineMap.image_convexHull]
  congr 1
  ext x
  simp only [mem_image, mem_insert_iff, mem_singleton_iff, coe_cellAffineMap3D]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rcases hξ with rfl | rfl | rfl | rfl
    · exact Or.inl (cellAffine3D_zero A B C D)
    · exact Or.inr (Or.inl (cellAffine3D_100 A B C D))
    · exact Or.inr (Or.inr (Or.inl (cellAffine3D_010 A B C D)))
    · exact Or.inr (Or.inr (Or.inr (cellAffine3D_001 A B C D)))
  · rintro (hx | hx | hx | hx)
    · exact ⟨0, Or.inl rfl, hx ▸ cellAffine3D_zero A B C D⟩
    · exact ⟨![1, 0, 0], Or.inr (Or.inl rfl), hx ▸ cellAffine3D_100 A B C D⟩
    · exact ⟨![0, 1, 0], Or.inr (Or.inr (Or.inl rfl)), hx ▸ cellAffine3D_010 A B C D⟩
    · exact ⟨![0, 0, 1], Or.inr (Or.inr (Or.inr rfl)), hx ▸ cellAffine3D_001 A B C D⟩

/-- Conditional escape probability for a non-degenerate 3D tetrahedral cell
$\Omega_j = \mathrm{conv}\{A, B, C, D\}$ reduced to the reference unit tetrahedron $T_3$
(`\eqref{eq:464}`). -/
theorem condEscapeProb_tetrahedronCell {A B C D : Fin 3 → ℝ}
    (hdet : (cellMatrix3D A B C D).det ≠ 0) (δ : Fin 3 → ℝ) :
    condEscapeProb (convexHull ℝ {A, B, C, D}) δ =
      condEscapeProb unitTetrahedronCell ((cellMatrix3D A B C D)⁻¹.mulVec δ) := by
  rw [← cellAffine3D_image_unitTetrahedronCell A B C D]
  exact condEscapeProb_affineTransform hdet A unitTetrahedronCell δ

/-- Local-coordinate integral of the conditional escape probability for a non-degenerate 3D
tetrahedral cell $\Omega_j = \mathrm{conv}\{A, B, C, D\}$ evaluated via the 8-branch piecewise
formula (`\eqref{eq:integral_formulation_local_coordinates}`, `\eqref{eq:464}`). -/
theorem integral_condEscapeProb_tetrahedronCell_eq_piecewise {A B C D : Fin 3 → ℝ}
    (hdet : (cellMatrix3D A B C D).det ≠ 0) (pΔ : (Fin 3 → ℝ) → ℝ) :
    ∫ δ : Fin 3 → ℝ, condEscapeProb (convexHull ℝ {A, B, C, D}) δ * pΔ δ =
      ∫ ξ : Fin 3 → ℝ,
        unitTetrahedronPiecewiseCondEscapeProb ξ *
          pΔ ((cellMatrix3D A B C D).mulVec ξ) * |(cellMatrix3D A B C D).det| := by
  rw [← cellAffine3D_image_unitTetrahedronCell A B C D, cellAffine3D,
    integral_condEscapeProb_affineTransform hdet A unitTetrahedronCell pΔ]
  refine integral_congr_ae ?_
  filter_upwards [unitTetrahedronPiecewiseCondEscapeProb_ae_eq] with ξ hξ
  rw [hξ]

/-- Conditional escape probability for a non-degenerate 3D parallelepipedal cell
$\Omega_j = g(C_3)$ (`\eqref{eq:497}`). -/
theorem condEscapeProb_parallelepipedCell {A B C D : Fin 3 → ℝ}
    (hdet : (cellMatrix3D A B C D).det ≠ 0) (δ : Fin 3 → ℝ) :
    condEscapeProb (parallelepipedCell A B C D) δ =
      let Δξ := (cellMatrix3D A B C D)⁻¹.mulVec δ
      if max |Δξ 0| (max |Δξ 1| |Δξ 2|) ≤ 1 then
        1 - (1 - |Δξ 0|) * (1 - |Δξ 1|) * (1 - |Δξ 2|)
      else 1 := by
  rw [parallelepipedCell, cellAffine3D, condEscapeProb_affineTransform hdet A unitCubeCell δ,
    condEscapeProb_unitCubeCell]

/-- Local-coordinate integral of the conditional escape probability for a non-degenerate 3D
parallelepipedal cell $\Omega_j = g(C_3)$ (`\eqref{eq:integral_formulation_local_coordinates}`,
`\eqref{eq:497}`). -/
theorem integral_condEscapeProb_parallelepipedCell {A B C D : Fin 3 → ℝ}
    (hdet : (cellMatrix3D A B C D).det ≠ 0) (pΔ : (Fin 3 → ℝ) → ℝ) :
    ∫ δ : Fin 3 → ℝ, condEscapeProb (parallelepipedCell A B C D) δ * pΔ δ =
      ∫ ξ : Fin 3 → ℝ,
        (if max |ξ 0| (max |ξ 1| |ξ 2|) ≤ 1 then
          1 - (1 - |ξ 0|) * (1 - |ξ 1|) * (1 - |ξ 2|)
        else 1) * pΔ ((cellMatrix3D A B C D).mulVec ξ) * |(cellMatrix3D A B C D).det| := by
  rw [parallelepipedCell, cellAffine3D,
    integral_condEscapeProb_affineTransform hdet A unitCubeCell pΔ]
  simp only [condEscapeProb_unitCubeCell]

end Affine3DElements

end Papers.arxiv_2404_00314

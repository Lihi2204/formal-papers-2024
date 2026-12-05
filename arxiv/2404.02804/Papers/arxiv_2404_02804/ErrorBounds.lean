module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Jha, "Residual-Based a Posteriori
   Error Estimators for Algebraic Stabilizations", arXiv:2404.02804,
   https://arxiv.org/abs/2404.02804. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02804.WeightedBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Residual-Based Upper Bound with General Young Parameter `C_Y > 1` (Eq. 7)

This module proves Eq. (7) (`\label{eq:est_all_00}`, `afc_apost.tex:30-35`) of
`arXiv:2404.02804`: combining the Galerkin error expansion (`eq:as_norm_calc1`), the
elementwise Gauss–Green residual decomposition (`eq:as_norm_calc_2`), the Scott–Zhang
interpolation estimates (`[BS08, Cor. 4.8.15]`), the facet trace estimates (`[Ver13, Sec. 3.3]`),
Cauchy–Schwarz, and Young's inequality with parameter `C_Y > 1`.

## Main declarations

* `Papers.«arxiv-2404.02804».global_upper_bound_step`: Eq. (7) (`\label{eq:est_all_00}`).

## Source correspondence

* `afc_apost.tex` (`\label{eq:est_all_00}`, lines 29–36):
  `global_upper_bound_step`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_02804

open Bornology FiniteElement MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section InequalityHelpers

private lemma mul_le_young_param {C : ℝ} (hC : 0 < C) (x y : ℝ) :
    x * y ≤ C / 2 * x ^ 2 + 1 / (2 * C) * y ^ 2 := by
  have hsq : 0 ≤ (C * x - y) ^ 2 := sq_nonneg _
  have hid : (C * x - y) ^ 2 = 2 * C * (C / 2 * x ^ 2 + 1 / (2 * C) * y ^ 2 - x * y) := by
    field_simp [hC.ne']
    ring
  have hnonneg : 0 ≤ C / 2 * x ^ 2 + 1 / (2 * C) * y ^ 2 - x * y :=
    nonneg_of_mul_nonneg_right (hid ▸ hsq) (by positivity)
  linarith

private lemma abs_mul_le_young_param {C : ℝ} (hC : 0 < C) (x y : ℝ) :
    |x * y| ≤ C / 2 * x ^ 2 + 1 / (2 * C) * y ^ 2 := by
  rw [abs_mul]
  simpa [sq_abs] using mul_le_young_param hC |x| |y|

/-- Set-integral Cauchy–Schwarz inequality `|∫_S r w| ≤ (∫_S r^2)^{1/2} (∫_S w^2)^{1/2}`. -/
theorem abs_setIntegral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {r w : α → ℝ}
    (hr2 : IntegrableOn (fun x ↦ (r x) ^ 2) S μ)
    (hw2 : IntegrableOn (fun x ↦ (w x) ^ 2) S μ)
    (hrw : IntegrableOn (fun x ↦ r x * w x) S μ) :
    |∫ x in S, r x * w x ∂μ| ≤
      Real.sqrt (∫ x in S, (r x) ^ 2 ∂μ) * Real.sqrt (∫ x in S, (w x) ^ 2 ∂μ) := by
  have hR_nn : 0 ≤ ∫ x in S, (r x) ^ 2 ∂μ :=
    setIntegral_nonneg hS fun x _ ↦ sq_nonneg (r x)
  have hW_nn : 0 ≤ ∫ x in S, (w x) ^ 2 ∂μ :=
    setIntegral_nonneg hS fun x _ ↦ sq_nonneg (w x)
  have habs_int : |∫ x in S, r x * w x ∂μ| ≤ ∫ x in S, |r x * w x| ∂μ :=
    abs_integral_le_integral_abs
  have hquad : ∀ {t : ℝ}, 0 < t →
      ∫ x in S, |r x * w x| ∂μ ≤
        (t / 2) * (∫ x in S, (r x) ^ 2 ∂μ) + (1 / (2 * t)) * (∫ x in S, (w x) ^ 2 ∂μ) := by
    intro t ht
    have hint_rhs : IntegrableOn (fun x ↦ (t / 2) * (r x) ^ 2 + (1 / (2 * t)) * (w x) ^ 2) S μ :=
      (hr2.const_mul _).add (hw2.const_mul _)
    calc ∫ x in S, |r x * w x| ∂μ
        ≤ ∫ x in S, ((t / 2) * (r x) ^ 2 + (1 / (2 * t)) * (w x) ^ 2) ∂μ :=
          setIntegral_mono_on hrw.norm hint_rhs hS fun x _ ↦ abs_mul_le_young_param ht (r x) (w x)
      _ = (t / 2) * (∫ x in S, (r x) ^ 2 ∂μ) + (1 / (2 * t)) * (∫ x in S, (w x) ^ 2 ∂μ) := by
          rw [integral_add (hr2.const_mul _) (hw2.const_mul _),
            integral_const_mul, integral_const_mul]
  let R := Real.sqrt (∫ x in S, (r x) ^ 2 ∂μ)
  let W := Real.sqrt (∫ x in S, (w x) ^ 2 ∂μ)
  by_cases hR0 : R = 0
  · have hRsq0 : ∫ x in S, (r x) ^ 2 ∂μ = 0 := by
      have hsq : R ^ 2 = ∫ x in S, (r x) ^ 2 ∂μ := Real.sq_sqrt hR_nn
      rw [hR0] at hsq
      linarith
    have hle0 : ∫ x in S, |r x * w x| ∂μ ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let t : ℝ := max 1 ((∫ x in S, (w x) ^ 2 ∂μ) / δ)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have ht_ge : (∫ x in S, (w x) ^ 2 ∂μ) / δ ≤ t := le_max_right 1 _
      have h1 := hquad ht_pos
      rw [hRsq0, mul_zero, zero_add] at h1
      have h2 : (1 / (2 * t)) * (∫ x in S, (w x) ^ 2 ∂μ) ≤ δ := by
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        have h3 : ∫ x in S, (w x) ^ 2 ∂μ ≤ δ * t := by
          rw [mul_comm]; exact (div_le_iff₀ hδ).mp ht_ge
        nlinarith [hW_nn]
      linarith
    have h0 : R * W = 0 := by simp [hR0]
    linarith
  · by_cases hW0 : W = 0
    · have hWsq0 : ∫ x in S, (w x) ^ 2 ∂μ = 0 := by
        have hsq : W ^ 2 = ∫ x in S, (w x) ^ 2 ∂μ := Real.sq_sqrt hW_nn
        rw [hW0] at hsq
        linarith
      have hle0 : ∫ x in S, |r x * w x| ∂μ ≤ 0 := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let t : ℝ := min 1 (δ / max 1 (∫ x in S, (r x) ^ 2 ∂μ))
        have hden_pos : 0 < max 1 (∫ x in S, (r x) ^ 2 ∂μ) :=
          lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ hden_pos)
        have ht_le : t ≤ δ / max 1 (∫ x in S, (r x) ^ 2 ∂μ) := min_le_right 1 _
        have h1 := hquad ht_pos
        rw [hWsq0, mul_zero, add_zero] at h1
        have h2 : (t / 2) * (∫ x in S, (r x) ^ 2 ∂μ) ≤ δ := by
          have h3 : t * max 1 (∫ x in S, (r x) ^ 2 ∂μ) ≤ δ := (le_div_iff₀ hden_pos).mp ht_le
          have h4 : ∫ x in S, (r x) ^ 2 ∂μ ≤ max 1 (∫ x in S, (r x) ^ 2 ∂μ) := le_max_right 1 _
          nlinarith [hR_nn]
        linarith
      have h0 : R * W = 0 := by simp [hW0]
      linarith
    · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
      have hW_pos : 0 < W := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hW0)
      have h1 := hquad (div_pos hW_pos hR_pos)
      have hRsq : ∫ x in S, (r x) ^ 2 ∂μ = R ^ 2 := (Real.sq_sqrt hR_nn).symm
      have hWsq : ∫ x in S, (w x) ^ 2 ∂μ = W ^ 2 := (Real.sq_sqrt hW_nn).symm
      rw [hRsq, hWsq] at h1
      have halg : (W / R / 2) * R ^ 2 + (1 / (2 * (W / R))) * W ^ 2 = R * W := by
        field_simp [hR_pos.ne', hW_pos.ne']
        ring
      linarith

/-- Finite-sum Cauchy–Schwarz inequality `∑_{i ∈ s} a_i b_i ≤ (∑ a_i^2)^{1/2} (∑ b_i^2)^{1/2}`. -/
theorem sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have hA_nn : 0 ≤ ∑ i ∈ s, (a i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
  have hB_nn : 0 ≤ ∑ i ∈ s, (b i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i)
  have hquad : ∀ {t : ℝ}, 0 < t →
      ∑ i ∈ s, a i * b i ≤
        (t / 2) * (∑ i ∈ s, (a i) ^ 2) + (1 / (2 * t)) * (∑ i ∈ s, (b i) ^ 2) := by
    intro t ht
    calc ∑ i ∈ s, a i * b i
        ≤ ∑ i ∈ s, ((t / 2) * (a i) ^ 2 + (1 / (2 * t)) * (b i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_young_param ht (a i) (b i)
      _ = (t / 2) * (∑ i ∈ s, (a i) ^ 2) + (1 / (2 * t)) * (∑ i ∈ s, (b i) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  let A := Real.sqrt (∑ i ∈ s, (a i) ^ 2)
  let B := Real.sqrt (∑ i ∈ s, (b i) ^ 2)
  by_cases hA0 : A = 0
  · have hAsq0 : ∑ i ∈ s, (a i) ^ 2 = 0 := by
      have hsq : A ^ 2 = ∑ i ∈ s, (a i) ^ 2 := Real.sq_sqrt hA_nn
      rw [hA0] at hsq
      linarith
    have hle0 : ∑ i ∈ s, a i * b i ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let t : ℝ := max 1 ((∑ i ∈ s, (b i) ^ 2) / δ)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have h1 := hquad ht_pos
      rw [hAsq0, mul_zero, zero_add] at h1
      have h2 : (1 / (2 * t)) * (∑ i ∈ s, (b i) ^ 2) ≤ δ := by
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        have h3 : ∑ i ∈ s, (b i) ^ 2 ≤ δ * t := by
          rw [mul_comm]; exact (div_le_iff₀ hδ).mp (le_max_right 1 _)
        nlinarith [hB_nn]
      linarith
    have h0 : A * B = 0 := by simp [hA0]
    linarith
  · by_cases hB0 : B = 0
    · have hBsq0 : ∑ i ∈ s, (b i) ^ 2 = 0 := by
        have hsq : B ^ 2 = ∑ i ∈ s, (b i) ^ 2 := Real.sq_sqrt hB_nn
        rw [hB0] at hsq
        linarith
      have hle0 : ∑ i ∈ s, a i * b i ≤ 0 := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let t : ℝ := min 1 (δ / max 1 (∑ i ∈ s, (a i) ^ 2))
        have hden_pos : 0 < max 1 (∑ i ∈ s, (a i) ^ 2) :=
          lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ hden_pos)
        have h1 := hquad ht_pos
        rw [hBsq0, mul_zero, add_zero] at h1
        have h2 : (t / 2) * (∑ i ∈ s, (a i) ^ 2) ≤ δ := by
          have h3 : t * max 1 (∑ i ∈ s, (a i) ^ 2) ≤ δ :=
            (le_div_iff₀ hden_pos).mp (min_le_right 1 _)
          have h4 : ∑ i ∈ s, (a i) ^ 2 ≤ max 1 (∑ i ∈ s, (a i) ^ 2) := le_max_right 1 _
          nlinarith [hA_nn]
        linarith
      have h0 : A * B = 0 := by simp [hB0]
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
      have h1 := hquad (div_pos hB_pos hA_pos)
      have hAsq : ∑ i ∈ s, (a i) ^ 2 = A ^ 2 := (Real.sq_sqrt hA_nn).symm
      have hBsq : ∑ i ∈ s, (b i) ^ 2 = B ^ 2 := (Real.sq_sqrt hB_nn).symm
      rw [hAsq, hBsq] at h1
      have halg : (B / A / 2) * A ^ 2 + (1 / (2 * (B / A))) * B ^ 2 = A * B := by
        field_simp [hA_pos.ne', hB_pos.ne']
        ring
      linarith

private lemma diam_simplexFace_pos_of_two_le' {d : ℕ} (hd : 2 ≤ d)
    (T : MeshSimplex[d]) (i : Fin (d + 1)) : 0 < Metric.diam (simplexFace T i) := by
  have hcard : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp hcard
  have hj₁_ne : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
  have hj₂_ne : j₂ ≠ i := (Finset.mem_erase.mp hj₂).1
  have hv_mem : ∀ {j : Fin (d + 1)}, j ≠ i → T.points j ∈ simplexFace T i := by
    intro j hji
    refine ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T (T.points j)).mpr fun k ↦ ?_, ?_⟩
    · rw [barycentricCoord_apply_vertex]
      split_ifs <;> norm_num
    · change barycentricCoord T i (T.points j) = 0
      rw [barycentricCoord_apply_vertex]
      simp [hji.symm]
  have hne_pts : T.points j₁ ≠ T.points j₂ := T.independent.injective.ne hj₁₂
  exact (dist_pos.mpr hne_pts).trans_le
    (Metric.dist_le_diam_of_mem (isCompact_simplexFace T i).isBounded
      (hv_mem hj₁_ne) (hv_mem hj₂_ne))

end InequalityHelpers

section GlobalUpperBoundHelpers

variable {d : ℕ} [NeZero d]

private lemma global_upper_bound_cell_step {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ_m Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {ε σ C_I C_Y : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hCI : 0 < C_I) (hCY : 0 < C_Y)
    {b : Euc[d] → Euc[d]} {c f : Euc[d] → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hf : Continuous f)
    (u_h : ConformingScalarFE hmesh 1) (eW : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {wFun : Euc[d] → ℝ} (hw_cont_cl : ContinuousOn wFun (closure Ω))
    (hcell_sz :
      ∑ T ∈ mesh.attach,
        (∫ y in T.1.closedInterior, (wFun y) ^ 2) /
          min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) ≤
        energyNormSq ε σ eW) :
    (∑ T ∈ mesh.attach, ∫ y in T.1.closedInterior, cellResidual ε b c f u_h T.2 y * wFun y) ≤
      (C_Y / 2) * (∑ T ∈ mesh.attach,
        min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
          ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2) +
      (1 / (2 * C_Y)) * energyNormSq ε σ eW := by
  let αT : {T // T ∈ mesh} → ℝ := fun T ↦
    Real.sqrt (min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
      ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2)
  let βT : {T // T ∈ mesh} → ℝ := fun T ↦
    Real.sqrt ((∫ y in T.1.closedInterior, (wFun y) ^ 2) /
      min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε))
  have hterm_le : ∀ T ∈ mesh.attach,
      (∫ y in T.1.closedInterior, cellResidual ε b c f u_h T.2 y * wFun y) ≤ αT T * βT T := by
    intro T _
    have hrc : ContinuousOn (cellResidual ε b c f u_h T.2) T.1.closedInterior :=
      (((hf.continuousOn.sub (hb.continuousOn.inner continuousOn_const)).sub
        (hc.continuousOn.mul u_h.continuousOn_closure)).mono
        (hmesh.closedInterior_subset_closure T.2)).congr
        (fun y _ ↦ cellResidual_def ε b c f u_h T.2 y)
    have hwc : ContinuousOn wFun T.1.closedInterior :=
      hw_cont_cl.mono (hmesh.closedInterior_subset_closure T.2)
    have hr2_int : IntegrableOn (fun y ↦ (cellResidual ε b c f u_h T.2 y) ^ 2)
        T.1.closedInterior volume :=
      (hrc.pow 2).integrableOn_compact (isCompact_closedInterior T.1)
    have hw2_int : IntegrableOn (fun y ↦ (wFun y) ^ 2) T.1.closedInterior volume :=
      (hwc.pow 2).integrableOn_compact (isCompact_closedInterior T.1)
    have hrw_int : IntegrableOn (fun y ↦ cellResidual ε b c f u_h T.2 y * wFun y)
        T.1.closedInterior volume :=
      (hrc.mul hwc).integrableOn_compact (isCompact_closedInterior T.1)
    have hcs := abs_setIntegral_mul_le_sqrt_mul_sqrt (isClosed_closedInterior T.1).measurableSet
      hr2_int hw2_int hrw_int
    have hdiam : 0 < Metric.diam T.1.closedInterior := diam_closedInterior_pos T.1
    have hw_pos : 0 < min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) := by
      refine lt_min ?_ ?_ <;> positivity
    have hr2_nn : 0 ≤ ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2 :=
      setIntegral_nonneg (isClosed_closedInterior T.1).measurableSet fun _ _ ↦ sq_nonneg _
    have hw2_nn : 0 ≤ ∫ y in T.1.closedInterior, (wFun y) ^ 2 :=
      setIntegral_nonneg (isClosed_closedInterior T.1).measurableSet fun _ _ ↦ sq_nonneg _
    have hprod : αT T * βT T =
        Real.sqrt (∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2) *
          Real.sqrt (∫ y in T.1.closedInterior, (wFun y) ^ 2) := by
      dsimp only [αT, βT]
      rw [← Real.sqrt_mul (mul_nonneg hw_pos.le hr2_nn), ← Real.sqrt_mul hr2_nn]
      congr 1
      field_simp [hw_pos.ne']
    exact (le_abs_self _).trans (hcs.trans_eq hprod.symm)
  have hsum_cs := (Finset.sum_le_sum hterm_le).trans (sum_mul_le_sqrt_mul_sqrt mesh.attach αT βT)
  have hα_sq : ∑ T ∈ mesh.attach, (αT T) ^ 2 =
      ∑ T ∈ mesh.attach,
        min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
          ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2 := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hdiam : 0 < Metric.diam T.1.closedInterior := diam_closedInterior_pos T.1
    have hw_pos : 0 < min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) := by
      refine lt_min ?_ ?_ <;> positivity
    have hr2_nn : 0 ≤ ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2 :=
      setIntegral_nonneg (isClosed_closedInterior T.1).measurableSet fun _ _ ↦ sq_nonneg _
    exact Real.sq_sqrt (mul_nonneg hw_pos.le hr2_nn)
  have hβ_sq : ∑ T ∈ mesh.attach, (βT T) ^ 2 ≤ energyNormSq ε σ eW := by
    have hβ_eq : ∑ T ∈ mesh.attach, (βT T) ^ 2 =
        ∑ T ∈ mesh.attach,
          (∫ y in T.1.closedInterior, (wFun y) ^ 2) /
            min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hdiam : 0 < Metric.diam T.1.closedInterior := diam_closedInterior_pos T.1
      have hw_pos : 0 < min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) := by
        refine lt_min ?_ ?_ <;> positivity
      have hw2_nn : 0 ≤ ∫ y in T.1.closedInterior, (wFun y) ^ 2 :=
        setIntegral_nonneg (isClosed_closedInterior T.1).measurableSet fun _ _ ↦ sq_nonneg _
      exact Real.sq_sqrt (div_nonneg hw2_nn hw_pos.le)
    rw [hβ_eq]
    exact hcell_sz
  have hyoung := mul_le_young_param hCY
    (Real.sqrt (∑ T ∈ mesh.attach, (αT T) ^ 2))
    (Real.sqrt (∑ T ∈ mesh.attach, (βT T) ^ 2))
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hα_sq] at hyoung
  rw [hα_sq] at hsum_cs
  have hβ_mul := mul_le_mul_of_nonneg_left hβ_sq (show 0 ≤ 1 / (2 * C_Y) by positivity)
  refine (hsum_cs.trans hyoung).trans ?_
  exact add_le_add_right hβ_mul _

private lemma global_upper_bound_facet_step (hd : 2 ≤ d)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε σ C_F C_Y : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hCF : 0 < C_F) (hCY : 0 < C_Y)
    {g : Euc[d] → ℝ} (hg : Continuous g)
    (u_h : ConformingScalarFE hmesh 1) (eW : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {wFun : Euc[d] → ℝ} (hw_cont_cl : ContinuousOn wFun (closure Ω))
    (hfacet_sz :
      (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          (∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1]) /
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε))) +
        ∑ p ∈ Γ_N,
          (∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1]) /
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) ≤
        energyNormSq ε σ eW) :
    (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
        ∫ y in simplexFace p.1 p.2, facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1]) +
      ∑ p ∈ Γ_N,
        ∫ y in simplexFace p.1 p.2, facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1] ≤
    (C_Y / 2) * ((1 / 2 : ℝ) *
      (∑ p ∈ interiorMeshFacets Ω mesh,
        min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
          (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
          ∫ y in simplexFace p.1 p.2,
            (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
      ∑ p ∈ Γ_N,
        min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
          (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
          ∫ y in simplexFace p.1 p.2,
            (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
    (1 / (2 * C_Y)) * energyNormSq ε σ eW := by
  have hsq_s : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hsq_e : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  let wtF : MeshSimplex[d] × Fin (d + 1) → ℝ := fun p ↦
    min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
      (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε))
  have hwtF_pos : ∀ p : MeshSimplex[d] × Fin (d + 1), 0 < wtF p := by
    intro p
    have hdiam := diam_simplexFace_pos_of_two_le' hd p.1 p.2
    refine lt_min ?_ ?_ <;> positivity
  have hfacet_cs : ∀ (S : Finset (MeshSimplex[d] × Fin (d + 1))),
      (∀ p ∈ S, p.1 ∈ mesh ∧ ContinuousOn (facetResidual ε g hmesh Γ_D Γ_N u_h p)
        (simplexFace p.1 p.2)) →
      (∑ p ∈ S, ∫ y in simplexFace p.1 p.2,
        facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1]) ≤
      Real.sqrt (∑ p ∈ S, wtF p *
        ∫ y in simplexFace p.1 p.2, (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) *
      Real.sqrt (∑ p ∈ S,
        (∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1]) / wtF p) := by
    intro S hS
    let αP : MeshSimplex[d] × Fin (d + 1) → ℝ := fun p ↦
      Real.sqrt (wtF p *
        ∫ y in simplexFace p.1 p.2, (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1])
    let βP : MeshSimplex[d] × Fin (d + 1) → ℝ := fun p ↦
      Real.sqrt ((∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1]) / wtF p)
    have hterm : ∀ p ∈ S,
        (∫ y in simplexFace p.1 p.2,
          facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1]) ≤ αP p * βP p := by
      intro p hp
      obtain ⟨hTp, hrc⟩ := hS p hp
      have hfin : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace p.1 p.2)) :=
        ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top p.1 p.2]⟩
      have hsub_cl : simplexFace p.1 p.2 ⊆ closure Ω :=
        inter_subset_left.trans (hmesh.closedInterior_subset_closure hTp)
      have hwc : ContinuousOn wFun (simplexFace p.1 p.2) := hw_cont_cl.mono hsub_cl
      obtain ⟨Mr, hMr⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn (hrc.pow 2)
      have hr2 : IntegrableOn (fun y ↦ (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2)
          (simplexFace p.1 p.2) μHE[d - 1] :=
        (memLp_top_of_bound ((hrc.pow 2).aestronglyMeasurable_of_subset_isCompact
            (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) Mr
          ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
            (Filter.Eventually.of_forall hMr))).integrable le_top
      obtain ⟨Mw, hMw⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn (hwc.pow 2)
      have hw2 : IntegrableOn (fun y ↦ (wFun y) ^ 2) (simplexFace p.1 p.2) μHE[d - 1] :=
        (memLp_top_of_bound ((hwc.pow 2).aestronglyMeasurable_of_subset_isCompact
            (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) Mw
          ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
            (Filter.Eventually.of_forall hMw))).integrable le_top
      obtain ⟨Mrw, hMrw⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn
        (hrc.mul hwc)
      have hrw : IntegrableOn (fun y ↦ facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y)
          (simplexFace p.1 p.2) μHE[d - 1] :=
        (memLp_top_of_bound ((hrc.mul hwc).aestronglyMeasurable_of_subset_isCompact
            (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) Mrw
          ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
            (Filter.Eventually.of_forall hMrw))).integrable le_top
      have hcs := abs_setIntegral_mul_le_sqrt_mul_sqrt (measurableSet_simplexFace p.1 p.2)
        hr2 hw2 hrw
      have hr2_nn : 0 ≤ ∫ y in simplexFace p.1 p.2,
          (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1] :=
        setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _
      have hw2_nn : 0 ≤ ∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1] :=
        setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _
      have hprod : αP p * βP p =
          Real.sqrt (∫ y in simplexFace p.1 p.2,
            (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt (∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1]) := by
        dsimp only [αP, βP]
        rw [← Real.sqrt_mul (mul_nonneg (hwtF_pos p).le hr2_nn), ← Real.sqrt_mul hr2_nn]
        congr 1
        field_simp [(hwtF_pos p).ne']
      exact (le_abs_self _).trans (hcs.trans_eq hprod.symm)
    have hα_sq : ∑ p ∈ S, (αP p) ^ 2 =
        ∑ p ∈ S, wtF p *
          ∫ y in simplexFace p.1 p.2,
            (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1] := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hr2_nn : 0 ≤ ∫ y in simplexFace p.1 p.2,
          (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1] :=
        setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _
      exact Real.sq_sqrt (mul_nonneg (hwtF_pos p).le hr2_nn)
    have hβ_sq : ∑ p ∈ S, (βP p) ^ 2 =
        ∑ p ∈ S, (∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1]) / wtF p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hw2_nn : 0 ≤ ∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1] :=
        setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _
      exact Real.sq_sqrt (div_nonneg hw2_nn (hwtF_pos p).le)
    have hsum := (Finset.sum_le_sum hterm).trans (sum_mul_le_sqrt_mul_sqrt S αP βP)
    rwa [hα_sq, hβ_sq] at hsum
  have hcs_int := hfacet_cs (interiorMeshFacets Ω mesh) fun p hp ↦
    ⟨(mem_interiorMeshFacets_iff.mp hp).1, continuousOn_const.congr fun y _ ↦
      facetResidual_of_mem_interior ε g hmesh Γ_D Γ_N u_h hp y⟩
  have hcs_neu := hfacet_cs Γ_N fun p hp ↦ by
    have hTp := (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hp)).1
    have hsub_cl : simplexFace p.1 p.2 ⊆ closure Ω :=
      inter_subset_left.trans (hmesh.closedInterior_subset_closure hTp)
    exact ⟨hTp, ((hg.continuousOn.mono hsub_cl).sub continuousOn_const).congr fun y _ ↦
      facetResidual_of_mem_neumann ε g hmesh hpart u_h hp y⟩
  set R1 := ∑ p ∈ interiorMeshFacets Ω mesh, wtF p *
    ∫ y in simplexFace p.1 p.2, (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]
  set W1 := ∑ p ∈ interiorMeshFacets Ω mesh,
    (∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1]) / wtF p
  set R2 := ∑ p ∈ Γ_N, wtF p *
    ∫ y in simplexFace p.1 p.2, (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]
  set W2 := ∑ p ∈ Γ_N,
    (∫ y in simplexFace p.1 p.2, (wFun y) ^ 2 ∂μHE[d - 1]) / wtF p
  have hR1_nn : 0 ≤ R1 := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hwtF_pos p).le
    (setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _)
  have hW1_nn : 0 ≤ W1 := Finset.sum_nonneg fun p _ ↦ div_nonneg
    (setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _)
    (hwtF_pos p).le
  have hR2_nn : 0 ≤ R2 := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hwtF_pos p).le
    (setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _)
  have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun p _ ↦ div_nonneg
    (setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _)
    (hwtF_pos p).le
  have hy1 := mul_le_young_param hCY (Real.sqrt ((1 / 2 : ℝ) * R1))
    (Real.sqrt ((1 / 2 : ℝ) * W1))
  have hy2 := mul_le_young_param hCY (Real.sqrt R2) (Real.sqrt W2)
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hy1
  rw [Real.sq_sqrt hR2_nn, Real.sq_sqrt hW2_nn] at hy2
  have hsqrt_half : (1 / 2 : ℝ) * (Real.sqrt R1 * Real.sqrt W1) =
      Real.sqrt ((1 / 2 : ℝ) * R1) * Real.sqrt ((1 / 2 : ℝ) * W1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hhalf_sq : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 :=
      Real.mul_self_sqrt (by positivity)
    calc (1 / 2 : ℝ) * (Real.sqrt R1 * Real.sqrt W1)
        = (Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * (Real.sqrt R1 * Real.sqrt W1) := by
          rw [hhalf_sq]
      _ = (Real.sqrt (1 / 2 : ℝ) * Real.sqrt R1) * (Real.sqrt (1 / 2 : ℝ) * Real.sqrt W1) := by
          ring
  have hW_sum : (1 / 2 : ℝ) * W1 + W2 ≤ energyNormSq ε σ eW := hfacet_sz
  have hW_mul := mul_le_mul_of_nonneg_left hW_sum (show 0 ≤ 1 / (2 * C_Y) by positivity)
  have hhalf_cs := mul_le_mul_of_nonneg_left hcs_int (show 0 ≤ (1 / 2 : ℝ) by positivity)
  have h1 : (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
        ∫ y in simplexFace p.1 p.2, facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1]) ≤
      C_Y / 2 * ((1 / 2 : ℝ) * R1) + 1 / (2 * C_Y) * ((1 / 2 : ℝ) * W1) := by
    calc (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ y in simplexFace p.1 p.2, facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1])
        ≤ (1 / 2 : ℝ) * (Real.sqrt R1 * Real.sqrt W1) := hhalf_cs
      _ = Real.sqrt ((1 / 2 : ℝ) * R1) * Real.sqrt ((1 / 2 : ℝ) * W1) := hsqrt_half
      _ ≤ _ := hy1
  have h2 : (∑ p ∈ Γ_N,
        ∫ y in simplexFace p.1 p.2, facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1]) ≤
      C_Y / 2 * R2 + 1 / (2 * C_Y) * W2 := hcs_neu.trans hy2
  have h3 : C_Y / 2 * ((1 / 2 : ℝ) * R1) + 1 / (2 * C_Y) * ((1 / 2 : ℝ) * W1) +
      (C_Y / 2 * R2 + 1 / (2 * C_Y) * W2) =
      (C_Y / 2) * ((1 / 2 : ℝ) * R1 + R2) + 1 / (2 * C_Y) * ((1 / 2 : ℝ) * W1 + W2) := by
    ring
  calc _ ≤ (C_Y / 2 * ((1 / 2 : ℝ) * R1) + 1 / (2 * C_Y) * ((1 / 2 : ℝ) * W1)) +
          (C_Y / 2 * R2 + 1 / (2 * C_Y) * W2) := add_le_add h1 h2
    _ = (C_Y / 2) * ((1 / 2 : ℝ) * R1 + R2) + 1 / (2 * C_Y) * ((1 / 2 : ℝ) * W1 + W2) := h3
    _ ≤ (C_Y / 2) * ((1 / 2 : ℝ) * R1 + R2) + (1 / (2 * C_Y)) * energyNormSq ε σ eW :=
        add_le_add_right hW_mul _

end GlobalUpperBoundHelpers

/-! ### Global Upper Bound with General Young Parameter `C_Y > 1` (Eq. 7) -/

section GlobalUpperBoundStep

variable {d N : ℕ} [NeZero d]

/-- **Global upper bound with general Young parameter `C_Y > 1`** (`eq:est_all_00`,
`afc_apost.tex:30-35`), combining the Galerkin error expansion (`eq:as_norm_calc1`), the
elementwise Gauss–Green residual decomposition (`eq:as_norm_calc_2`), the Scott–Zhang
interpolation estimates (`[BS08, Cor. 4.8.15]`), the facet trace estimates (`[Ver13, Sec. 3.3]`),
Cauchy–Schwarz, and Young's inequality. -/
theorem global_upper_bound_step (hd : 2 ≤ d)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε σ C_I C_F C_Y : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hCI : 0 < C_I) (hCF : 0 < C_F) (hCY : 1 < C_Y)
    {b : Euc[d] → Euc[d]} {c f g : Euc[d] → ℝ}
    (hb : ContDiff ℝ 1 b) (hc : Continuous c) (hf : Continuous f) (hg : Continuous g)
    (hcond : ∀ x ∈ Ω, σ ≤ c x - (1 / 2 : ℝ) * vecDiv b x)
    (houtflow : ∀ p ∈ Γ_N, ∀ x ∈ simplexFace p.1 p.2,
      0 ≤ ⟪b x, simplexOutwardNormal p.1 p.2⟫)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d])
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (uCont : Euc[d] → ℝ)
    (u_h : ConformingScalarFE hmesh 1)
    (I_h : (Euc[d] → ℝ) →ₗ[ℝ] ConformingScalarFE hmesh 1)
    (hIh_proj : I_h (u_h : Euc[d] → ℝ) = u_h)
    (hIh_dir : I_h (uCont - (u_h : Euc[d] → ℝ)) ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D)
    (hu_c1 : ContDiff ℝ 1 uCont)
    (hu_val : (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] uCont)
    (hu_grad : (TauCeti.W1p.gradient u : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] gradient uCont)
    (herr_dir : ∀ p ∈ Γ_D, ∀ y ∈ simplexFace p.1 p.2,
      (uCont - (u_h : Euc[d] → ℝ)) y = 0)
    (hweak_interp :
      cdrBilinearForm ε b c u (u - scalarFEToW1p hmesh (I_h uCont)) =
        domainPairing f Ω (uCont - (I_h uCont : Euc[d] → ℝ)) +
          neumannBoundaryPairing g Γ_N (uCont - (I_h uCont : Euc[d] → ℝ)))
    (hweak_disc : ∀ v_h ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D,
      cdrBilinearForm ε b c u (scalarFEToW1p hmesh v_h) =
        domainPairing f Ω v_h + neumannBoundaryPairing g Γ_N v_h)
    (hdisc : ∀ v_h ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D,
      asStabilizedForm ε b c A limiter x (u_h : Euc[d] → ℝ)
        (scalarFEToW1p hmesh u_h) (scalarFEToW1p hmesh v_h)
        (u_h : Euc[d] → ℝ) (v_h : Euc[d] → ℝ) =
        domainPairing f Ω v_h + neumannBoundaryPairing g Γ_N v_h)
    (hcell_l2 :
      ∑ T ∈ mesh.attach, ∫ y in T.1.closedInterior,
        ((uCont - (u_h : Euc[d] → ℝ)) y - (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ≤
      C_I ^ 2 * ‖TauCeti.W1p.value (u - scalarFEToW1p hmesh u_h)‖ ^ 2)
    (hcell_h1 :
      ∑ T ∈ mesh.attach, (Metric.diam T.1.closedInterior)⁻¹ ^ 2 *
        ∫ y in T.1.closedInterior,
          ((uCont - (u_h : Euc[d] → ℝ)) y - (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ≤
      C_I ^ 2 * ‖TauCeti.W1p.gradient (u - scalarFEToW1p hmesh u_h)‖ ^ 2)
    (hfacet_h1 :
      (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          (Metric.diam (simplexFace p.1 p.2))⁻¹ *
            ∫ y in simplexFace p.1 p.2,
              ((uCont - (u_h : Euc[d] → ℝ)) y -
                (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ∂μHE[d - 1]) +
        ∑ p ∈ Γ_N,
          (Metric.diam (simplexFace p.1 p.2))⁻¹ *
            ∫ y in simplexFace p.1 p.2,
              ((uCont - (u_h : Euc[d] → ℝ)) y -
                (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ∂μHE[d - 1] ≤
      (1 / 2 : ℝ) * (C_F ^ 2 * ‖TauCeti.W1p.gradient (u - scalarFEToW1p hmesh u_h)‖ ^ 2))
    (hfacet_mix :
      (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ y in simplexFace p.1 p.2,
            ((uCont - (u_h : Euc[d] → ℝ)) y - (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2
              ∂μHE[d - 1]) +
        ∑ p ∈ Γ_N,
          ∫ y in simplexFace p.1 p.2,
            ((uCont - (u_h : Euc[d] → ℝ)) y - (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2
              ∂μHE[d - 1] ≤
      (1 / 2 : ℝ) * ((C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
        energyNormSq ε σ (u - scalarFEToW1p hmesh u_h))) :
    energyNormSq ε σ (u - scalarFEToW1p hmesh u_h) +
        (C_Y / (C_Y - 1)) *
          asStabForm A limiter x (u_h : Euc[d] → ℝ)
            (uCont - (u_h : Euc[d] → ℝ)) (uCont - (u_h : Euc[d] → ℝ)) ≤
      (C_Y ^ 2 / (2 * (C_Y - 1))) *
        (∑ T ∈ mesh.attach,
          min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
            ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2) +
      (C_Y ^ 2 / (2 * (C_Y - 1))) *
        ((1 / 2 : ℝ) *
          (∑ p ∈ interiorMeshFacets Ω mesh,
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
          ∑ p ∈ Γ_N,
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
      (C_Y / (C_Y - 1)) *
        asStabForm A limiter x (u_h : Euc[d] → ℝ)
          uCont ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) +
      (C_Y / (C_Y - 1)) *
        asStabForm A limiter x (u_h : Euc[d] → ℝ)
          (uCont - (u_h : Euc[d] → ℝ))
          (uCont - (u_h : Euc[d] → ℝ) - (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ)) := by
  have hCY_pos : 0 < C_Y := by linarith
  have hsub_pos : 0 < C_Y - 1 := by linarith
  let eW := u - scalarFEToW1p hmesh u_h
  let eCont : Euc[d] → ℝ := uCont - (u_h : Euc[d] → ℝ)
  let vh : ConformingScalarFE hmesh 1 := I_h eCont
  let wFun : Euc[d] → ℝ := fun y ↦ eCont y - (vh : Euc[d] → ℝ) y
  have he_cont : ContinuousOn eCont (closure Ω) :=
    hu_c1.continuous.continuousOn.sub u_h.continuousOn_closure
  have hcell_sz := cell_interp_min_weighted_bound hmesh hε hσ hCI wFun hcell_l2 hcell_h1
  have hfacet_sz := facet_trace_min_weighted_bound hd hmesh Γ_N hε hσ hCF wFun hfacet_h1 hfacet_mix
  have hvh_eq : (vh : Euc[d] → ℝ) = (I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ) := by
    dsimp only [vh, eCont]
    rw [map_sub, hIh_proj]
    rfl
  have hw_eq : uCont - (I_h uCont : Euc[d] → ℝ) = wFun := by
    ext y
    dsimp only [wFun, eCont]
    rw [hvh_eq]
    simp only [Pi.sub_apply]
    ring
  have hcoerc := energyNormSq_add_stab_le_asBilinearForm_error (ε := ε) (σ := σ) hmesh hpart
    hb hc hcond houtflow A limiter x u uCont u_h hu_c1 hu_val hu_grad herr_dir
  have hexp := asBilinearForm_error_self_eq (ε := ε)
    hmesh hb.continuous.continuousOn hc.continuousOn
    A limiter x u uCont u_h I_h hIh_proj hIh_dir hweak_interp hweak_disc hdisc
  have hres1 := residual_representation_error_eq (ε := ε) hmesh hpart
    hb.continuous hc hf hg u uCont u_h hu_c1 hu_val hu_grad herr_dir
  have hres2 := residual_representation_eq_fe (ε := ε) hmesh hpart
    hb.continuous hc hf hg u_h hIh_dir
  have hsplit_W : u - scalarFEToW1p hmesh (I_h uCont) = eW - scalarFEToW1p hmesh vh := by
    dsimp only [eW, vh, eCont]
    rw [map_sub, map_sub, hIh_proj]
    abel
  have hres_diff :
      domainPairing f Ω (uCont - (I_h uCont : Euc[d] → ℝ)) +
          neumannBoundaryPairing g Γ_N (uCont - (I_h uCont : Euc[d] → ℝ)) -
          cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h)
            (u - scalarFEToW1p hmesh (I_h uCont)) =
        (∑ T ∈ mesh.attach,
          ∫ y in T.1.closedInterior, cellResidual ε b c f u_h T.2 y * wFun y) +
          (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
            ∫ y in simplexFace p.1 p.2,
              facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1]) +
          (∑ p ∈ Γ_N,
            ∫ y in simplexFace p.1 p.2,
              facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1]) := by
    have hsub_cdr :
        cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h) (u - scalarFEToW1p hmesh (I_h uCont)) =
          cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h) eW -
            cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h) (scalarFEToW1p hmesh vh) := by
      have hadd := cdrBilinearForm_add_right ε hmesh.isBounded hb.continuous.continuousOn
        hc.continuousOn (scalarFEToW1p hmesh u_h)
        (u - scalarFEToW1p hmesh (I_h uCont)) (scalarFEToW1p hmesh vh)
      have hback : (u - scalarFEToW1p hmesh (I_h uCont)) + scalarFEToW1p hmesh vh = eW := by
        rw [hsplit_W]; abel
      rw [hback] at hadd
      linarith
    have hdom_sub :
        domainPairing f Ω (uCont - (I_h uCont : Euc[d] → ℝ)) =
          domainPairing f Ω eCont - domainPairing f Ω (vh : Euc[d] → ℝ) := by
      rw [hw_eq, domainPairing_def, domainPairing_def, domainPairing_def]
      have hif1 : IntegrableOn (fun y ↦ f y * eCont y) Ω volume :=
        ((hf.continuousOn.mul he_cont).integrableOn_compact
          hmesh.isCompact_closure).mono_set subset_closure
      have hif2 : IntegrableOn (fun y ↦ f y * (vh : Euc[d] → ℝ) y) Ω volume :=
        ((hf.continuousOn.mul vh.continuousOn_closure).integrableOn_compact
          hmesh.isCompact_closure).mono_set subset_closure
      rw [← integral_sub hif1 hif2]
      refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun y _ ↦ ?_
      dsimp only [wFun]; ring
    have hneu_sub :
        neumannBoundaryPairing g Γ_N (uCont - (I_h uCont : Euc[d] → ℝ)) =
          neumannBoundaryPairing g Γ_N eCont - neumannBoundaryPairing g Γ_N (vh : Euc[d] → ℝ) := by
      rw [hw_eq, neumannBoundaryPairing_def, neumannBoundaryPairing_def, neumannBoundaryPairing_def,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hfin : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace p.1 p.2)) :=
        ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top p.1 p.2]⟩
      have hsub_cl : simplexFace p.1 p.2 ⊆ closure Ω :=
        inter_subset_left.trans
          (hmesh.closedInterior_subset_closure
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hp)).1)
      have hcont1 : ContinuousOn (fun y ↦ g y * eCont y) (simplexFace p.1 p.2) :=
        (hg.continuousOn.mono hsub_cl).mul (he_cont.mono hsub_cl)
      obtain ⟨M₁, hM₁⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn hcont1
      have hi1 : IntegrableOn (fun y ↦ g y * eCont y) (simplexFace p.1 p.2) μHE[d - 1] :=
        (memLp_top_of_bound (hcont1.aestronglyMeasurable_of_subset_isCompact
            (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) M₁
          ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
            (Filter.Eventually.of_forall hM₁))).integrable le_top
      have hcont2 : ContinuousOn (fun y ↦ g y * (vh : Euc[d] → ℝ) y) (simplexFace p.1 p.2) :=
        (hg.continuousOn.mono hsub_cl).mul (vh.continuousOn_closure.mono hsub_cl)
      obtain ⟨M₂, hM₂⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn hcont2
      have hi2 : IntegrableOn (fun y ↦ g y * (vh : Euc[d] → ℝ) y)
          (simplexFace p.1 p.2) μHE[d - 1] :=
        (memLp_top_of_bound (hcont2.aestronglyMeasurable_of_subset_isCompact
            (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) M₂
          ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
            (Filter.Eventually.of_forall hM₂))).integrable le_top
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) fun y _ ↦ ?_
      dsimp only [wFun]; ring
    have hcell_sub :
        (∑ T ∈ mesh.attach, ∫ y in T.1.closedInterior, cellResidual ε b c f u_h T.2 y * wFun y) =
        (∑ T ∈ mesh.attach, ∫ y in T.1.closedInterior, cellResidual ε b c f u_h T.2 y * eCont y) -
          (∑ T ∈ mesh.attach, ∫ y in T.1.closedInterior,
            cellResidual ε b c f u_h T.2 y * (vh : Euc[d] → ℝ) y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hrc : ContinuousOn (cellResidual ε b c f u_h T.2) T.1.closedInterior :=
        (((hf.continuousOn.sub (hb.continuous.continuousOn.inner continuousOn_const)).sub
          (hc.continuousOn.mul u_h.continuousOn_closure)).mono
          (hmesh.closedInterior_subset_closure T.2)).congr
          (fun y _ ↦ cellResidual_def ε b c f u_h T.2 y)
      have hi1 : IntegrableOn (fun y ↦ cellResidual ε b c f u_h T.2 y * eCont y)
          T.1.closedInterior volume :=
        (hrc.mul (he_cont.mono (hmesh.closedInterior_subset_closure T.2))).integrableOn_compact
          (isCompact_closedInterior T.1)
      have hi2 : IntegrableOn (fun y ↦ cellResidual ε b c f u_h T.2 y * (vh : Euc[d] → ℝ) y)
          T.1.closedInterior volume :=
        (hrc.mul (vh.continuousOn_closure.mono
          (hmesh.closedInterior_subset_closure T.2))).integrableOn_compact
          (isCompact_closedInterior T.1)
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun (isClosed_closedInterior T.1).measurableSet fun y _ ↦ ?_
      dsimp only [wFun]; ring
    have hfacet_int_sub :
        (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ y in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1]) =
        (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ y in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p y * eCont y ∂μHE[d - 1]) -
        (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ y in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p y * (vh : Euc[d] → ℝ) y ∂μHE[d - 1]) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hfin : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace p.1 p.2)) :=
        ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top p.1 p.2]⟩
      have hsub_cl : simplexFace p.1 p.2 ⊆ closure Ω :=
        inter_subset_left.trans
          (hmesh.closedInterior_subset_closure (mem_interiorMeshFacets_iff.mp hp).1)
      have hres_eq : EqOn (facetResidual ε g hmesh Γ_D Γ_N u_h p)
          (fun _ ↦ -ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp hp).1,
              simplexOutwardNormal p.1 p.2⟫ -
            ⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1,
              simplexOutwardNormal p.1 p.2⟫)) (simplexFace p.1 p.2) :=
        fun y _ ↦ facetResidual_of_mem_interior ε g hmesh Γ_D Γ_N u_h hp y
      have hrc : ContinuousOn (facetResidual ε g hmesh Γ_D Γ_N u_h p) (simplexFace p.1 p.2) :=
        continuousOn_const.congr hres_eq
      have hcont1 : ContinuousOn (fun y ↦ facetResidual ε g hmesh Γ_D Γ_N u_h p y * eCont y)
          (simplexFace p.1 p.2) :=
        hrc.mul (he_cont.mono hsub_cl)
      obtain ⟨M₁, hM₁⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn hcont1
      have hi1 : IntegrableOn (fun y ↦ facetResidual ε g hmesh Γ_D Γ_N u_h p y * eCont y)
          (simplexFace p.1 p.2) μHE[d - 1] :=
        (memLp_top_of_bound (hcont1.aestronglyMeasurable_of_subset_isCompact
            (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) M₁
          ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
            (Filter.Eventually.of_forall hM₁))).integrable le_top
      have hcont2 :
          ContinuousOn (fun y ↦ facetResidual ε g hmesh Γ_D Γ_N u_h p y * (vh : Euc[d] → ℝ) y)
            (simplexFace p.1 p.2) :=
        hrc.mul (vh.continuousOn_closure.mono hsub_cl)
      obtain ⟨M₂, hM₂⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn hcont2
      have hi2 : IntegrableOn (fun y ↦
          facetResidual ε g hmesh Γ_D Γ_N u_h p y * (vh : Euc[d] → ℝ) y)
          (simplexFace p.1 p.2) μHE[d - 1] :=
        (memLp_top_of_bound (hcont2.aestronglyMeasurable_of_subset_isCompact
            (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) M₂
          ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
            (Filter.Eventually.of_forall hM₂))).integrable le_top
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) fun y _ ↦ ?_
      dsimp only [wFun]; ring
    have hfacet_neu_sub :
        (∑ p ∈ Γ_N,
          ∫ y in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p y * wFun y ∂μHE[d - 1]) =
        (∑ p ∈ Γ_N,
          ∫ y in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p y * eCont y ∂μHE[d - 1]) -
        (∑ p ∈ Γ_N,
          ∫ y in simplexFace p.1 p.2,
            facetResidual ε g hmesh Γ_D Γ_N u_h p y * (vh : Euc[d] → ℝ) y ∂μHE[d - 1]) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hfin : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace p.1 p.2)) :=
        ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top p.1 p.2]⟩
      have hsub_cl : simplexFace p.1 p.2 ⊆ closure Ω :=
        inter_subset_left.trans
          (hmesh.closedInterior_subset_closure
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hp)).1)
      have hres_eq : EqOn (facetResidual ε g hmesh Γ_D Γ_N u_h p)
          (fun y ↦ g y - ε * ⟪cellP1Grad u_h
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hp)).1,
            simplexOutwardNormal p.1 p.2⟫) (simplexFace p.1 p.2) :=
        fun y _ ↦ facetResidual_of_mem_neumann ε g hmesh hpart u_h hp y
      have hrc : ContinuousOn (facetResidual ε g hmesh Γ_D Γ_N u_h p) (simplexFace p.1 p.2) :=
        ((hg.continuousOn.mono hsub_cl).sub continuousOn_const).congr hres_eq
      have hcont1 : ContinuousOn (fun y ↦ facetResidual ε g hmesh Γ_D Γ_N u_h p y * eCont y)
          (simplexFace p.1 p.2) :=
        hrc.mul (he_cont.mono hsub_cl)
      obtain ⟨M₁, hM₁⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn hcont1
      have hi1 : IntegrableOn (fun y ↦ facetResidual ε g hmesh Γ_D Γ_N u_h p y * eCont y)
          (simplexFace p.1 p.2) μHE[d - 1] :=
        (memLp_top_of_bound (hcont1.aestronglyMeasurable_of_subset_isCompact
            (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) M₁
          ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
            (Filter.Eventually.of_forall hM₁))).integrable le_top
      have hcont2 :
          ContinuousOn (fun y ↦ facetResidual ε g hmesh Γ_D Γ_N u_h p y * (vh : Euc[d] → ℝ) y)
            (simplexFace p.1 p.2) :=
        hrc.mul (vh.continuousOn_closure.mono hsub_cl)
      obtain ⟨M₂, hM₂⟩ := (isCompact_simplexFace p.1 p.2).exists_bound_of_continuousOn hcont2
      have hi2 : IntegrableOn (fun y ↦
          facetResidual ε g hmesh Γ_D Γ_N u_h p y * (vh : Euc[d] → ℝ) y)
          (simplexFace p.1 p.2) μHE[d - 1] :=
        (memLp_top_of_bound (hcont2.aestronglyMeasurable_of_subset_isCompact
            (isCompact_simplexFace p.1 p.2) (measurableSet_simplexFace p.1 p.2) Subset.rfl) M₂
          ((ae_restrict_iff' (measurableSet_simplexFace p.1 p.2)).mpr
            (Filter.Eventually.of_forall hM₂))).integrable le_top
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun (measurableSet_simplexFace p.1 p.2) fun y _ ↦ ?_
      dsimp only [wFun]; ring
    linarith only [hres1, hres2, hsub_cdr, hdom_sub, hneu_sub, hcell_sub, hfacet_int_sub,
      hfacet_neu_sub]
  have hw_cont_cl : ContinuousOn wFun (closure Ω) := he_cont.sub vh.continuousOn_closure
  have hcell_bound := global_upper_bound_cell_step hmesh hε hσ hCI hCY_pos
    hb.continuous hc hf u_h eW hw_cont_cl hcell_sz
  have hfacet_bound := global_upper_bound_facet_step hd hmesh hpart hε hσ hCF hCY_pos
    hg u_h eW hw_cont_cl hfacet_sz
  have hcomb :
      energyNormSq ε σ eW +
          asStabForm A limiter x (u_h : Euc[d] → ℝ) eCont eCont ≤
        (C_Y / 2) *
          (∑ T ∈ mesh.attach,
            min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
              ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2) +
        (C_Y / 2) *
          ((1 / 2 : ℝ) *
            (∑ p ∈ interiorMeshFacets Ω mesh,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
            ∑ p ∈ Γ_N,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
        (1 / C_Y) * energyNormSq ε σ eW +
        asStabForm A limiter x (u_h : Euc[d] → ℝ)
          uCont ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) +
        asStabForm A limiter x (u_h : Euc[d] → ℝ) eCont wFun := by
    have hhalf_cy : (1 / (2 * C_Y)) * energyNormSq ε σ eW +
        (1 / (2 * C_Y)) * energyNormSq ε σ eW = (1 / C_Y) * energyNormSq ε σ eW := by
      field_simp [hCY_pos.ne']
      ring
    have hexp' :
        asStabilizedForm ε b c A limiter x (u_h : Euc[d] → ℝ) eW eW eCont eCont =
          domainPairing f Ω (uCont - (I_h uCont : Euc[d] → ℝ)) +
            neumannBoundaryPairing g Γ_N (uCont - (I_h uCont : Euc[d] → ℝ)) -
            cdrBilinearForm ε b c (scalarFEToW1p hmesh u_h)
              (u - scalarFEToW1p hmesh (I_h uCont)) +
          asStabForm A limiter x (u_h : Euc[d] → ℝ) eCont wFun +
          asStabForm A limiter x (u_h : Euc[d] → ℝ)
            uCont ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) := by
      rw [hIh_proj] at hexp
      exact hexp
    linarith only [hcoerc, hexp', hres_diff, hcell_bound, hfacet_bound, hhalf_cy]
  have hsub_cy :
      ((C_Y - 1) / C_Y) * energyNormSq ε σ eW +
          asStabForm A limiter x (u_h : Euc[d] → ℝ) eCont eCont ≤
        (C_Y / 2) *
          (∑ T ∈ mesh.attach,
            min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
              ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2) +
        (C_Y / 2) *
          ((1 / 2 : ℝ) *
            (∑ p ∈ interiorMeshFacets Ω mesh,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
            ∑ p ∈ Γ_N,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
        asStabForm A limiter x (u_h : Euc[d] → ℝ)
          uCont ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) +
        asStabForm A limiter x (u_h : Euc[d] → ℝ) eCont wFun := by
    have hsplit_lhs : energyNormSq ε σ eW - (1 / C_Y) * energyNormSq ε σ eW =
        ((C_Y - 1) / C_Y) * energyNormSq ε σ eW := by
      field_simp [hCY_pos.ne']
    linarith only [hcomb, hsplit_lhs]
  have hmul := mul_le_mul_of_nonneg_left hsub_cy (div_nonneg hCY_pos.le hsub_pos.le)
  have hcancel1 : (C_Y / (C_Y - 1)) * (((C_Y - 1) / C_Y) * energyNormSq ε σ eW) =
      energyNormSq ε σ eW := by
    field_simp [hCY_pos.ne', hsub_pos.ne']
  have hcancel2 : (C_Y / (C_Y - 1)) * (C_Y / 2) = C_Y ^ 2 / (2 * (C_Y - 1)) := by
    field_simp [hsub_pos.ne']
  calc energyNormSq ε σ eW +
          (C_Y / (C_Y - 1)) * asStabForm A limiter x (u_h : Euc[d] → ℝ) eCont eCont
      = (C_Y / (C_Y - 1)) * (((C_Y - 1) / C_Y) * energyNormSq ε σ eW +
          asStabForm A limiter x (u_h : Euc[d] → ℝ) eCont eCont) := by
          rw [mul_add, hcancel1]
    _ ≤ _ := hmul
    _ = _ := by
          dsimp only [eCont, wFun, vh]
          simp only [mul_add, ← mul_assoc, hcancel2]
          rfl

end GlobalUpperBoundStep

end Papers.arxiv_2404_02804

end

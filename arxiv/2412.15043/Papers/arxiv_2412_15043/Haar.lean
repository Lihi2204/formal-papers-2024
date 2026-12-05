/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import Papers.arxiv_2412_15043.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic Partitions and Haar Expansions on `[0, 1]`

This module formalizes the 0-indexed dyadic partition `Papers.arxiv_2412_15043.dyadicInterval`,
the Fourier–Haar basis `Papers.arxiv_2412_15043.haarZero` and
`Papers.arxiv_2412_15043.haarFun`, the Fourier–Haar coefficients
`Papers.arxiv_2412_15043.haarCoeffZero` and `Papers.arxiv_2412_15043.haarCoeff`, the truncated
Haar expansion `Papers.arxiv_2412_15043.truncHaar`, the cell-average identity
`Papers.arxiv_2412_15043.truncHaar_eq_cell_avg`, and the coefficient and uniform approximation
estimates `Papers.arxiv_2412_15043.prop_P_HE1` and `Papers.arxiv_2412_15043.prop_P_HE2` for
functions in `Papers.arxiv_2412_15043.holderHalfBall`.

## Main declarations

* `Papers.arxiv_2412_15043.dyadicInterval`: 0-indexed dyadic intervals on `[0, 1]`
  (`Δ_{k, j+1}`), with `Papers.arxiv_2412_15043.dyadicInterval_def`,
  `Papers.arxiv_2412_15043.dyadicInterval_zero_zero`,
  `Papers.arxiv_2412_15043.dyadicInterval_subset_Icc`,
  `Papers.arxiv_2412_15043.dyadicInterval_disjoint`,
  `Papers.arxiv_2412_15043.iUnion_dyadicInterval_eq_Icc`,
  `Papers.arxiv_2412_15043.dyadicInterval_eq_union_children`,
  `Papers.arxiv_2412_15043.disjoint_dyadicInterval_children`,
  `Papers.arxiv_2412_15043.measurableSet_dyadicInterval`, and
  `Papers.arxiv_2412_15043.volume_real_dyadicInterval`.
* `Papers.arxiv_2412_15043.haarZero`, `Papers.arxiv_2412_15043.haarFun`: the Haar basis on
  `[0, 1]`.
* `Papers.arxiv_2412_15043.haarCoeffZero`, `Papers.arxiv_2412_15043.haarCoeff`,
  `Papers.arxiv_2412_15043.truncHaar`: Fourier–Haar coefficients and the level-`m` truncated
  expansion.
* `Papers.arxiv_2412_15043.prop_P_HE1`: coefficient decay bounds `|haarCoeffZero f| ≤ L / 2` and
  `|haarCoeff f k j| ≤ 2 ^ (-(3 / 2 : ℝ)) * L * (2 : ℝ)⁻¹ ^ k` for `f ∈ holderHalfBall L`.
* `Papers.arxiv_2412_15043.truncHaar_eq_cell_avg`: cell-average representation of
  `truncHaar f m` on each dyadic cell `dyadicInterval m j`.
* `Papers.arxiv_2412_15043.prop_P_HE2`, `Papers.arxiv_2412_15043.prop_P_HE2_sSup`: pointwise
  and uniform approximation error bounds `|f t - truncHaar f m t| ≤ L * 2 ^ (-(m : ℝ) / 2)` on
  `[0, 1]`.

## Source correspondence

* `main.tex`: Section 3 (`Elementary properties of Haar
  expansions`), equations `\eqref{HE.2x}`, `\eqref{HE.2x-1}`, `\eqref{HE.4}`, `\eqref{HE.5}`,
  Proposition `\label{P HE1}`, and Proposition `\label{P HE2}` (lines 508–594).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory MeasureTheory Set
open scoped BigOperators

/-! ### Dyadic Partitions on `[0, 1]` -/

section DyadicInterval

/-- The `j`-th dyadic interval (0-indexed) at scale `k` on `[0, 1]`:
`[0, 2⁻ᵏ]` when `j = 0`, and `(j * 2⁻ᵏ, (j + 1) * 2⁻ᵏ]` when `j > 0`. -/
noncomputable def dyadicInterval (k j : ℕ) : Set ℝ :=
  if j = 0 then Set.Icc 0 ((2 : ℝ)⁻¹ ^ k)
  else Set.Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ k) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k)

lemma dyadicInterval_def (k j : ℕ) :
    dyadicInterval k j =
      if j = 0 then Set.Icc 0 ((2 : ℝ)⁻¹ ^ k)
      else Set.Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ k) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) := rfl

@[simp]
lemma dyadicInterval_zero_zero : dyadicInterval 0 0 = Set.Icc (0 : ℝ) 1 := by
  simp [dyadicInterval_def]

/-- The leftmost dyadic interval at level `k` is `[0, 2⁻ᵏ]`. -/
lemma dyadicInterval_zero (k : ℕ) : dyadicInterval k 0 = Set.Icc 0 ((2 : ℝ)⁻¹ ^ k) := by
  simp [dyadicInterval_def]

/-- For `j ≠ 0`, `dyadicInterval k j` is the half-open interval `(j * 2⁻ᵏ, (j + 1) * 2⁻ᵏ]`. -/
lemma dyadicInterval_of_ne_zero {k j : ℕ} (hj : j ≠ 0) :
    dyadicInterval k j =
      Set.Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ k) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) := by
  simp [dyadicInterval_def, hj]

/-- Every element of `dyadicInterval k j` lies in the closed interval
`[j * 2⁻ᵏ, (j + 1) * 2⁻ᵏ]`. -/
lemma dyadicInterval_subset_Icc_endpoints (k j : ℕ) :
    dyadicInterval k j ⊆
      Set.Icc ((j : ℝ) * (2 : ℝ)⁻¹ ^ k) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) := by
  intro x hx
  rw [dyadicInterval_def] at hx
  split_ifs at hx with hj
  · subst hj
    simpa using hx
  · exact Set.Ioc_subset_Icc_self hx

/-- Any two points in `dyadicInterval k j` are within distance `2⁻ᵏ`. -/
lemma abs_sub_le_of_mem_dyadicInterval {k j : ℕ} {x y : ℝ}
    (hx : x ∈ dyadicInterval k j) (hy : y ∈ dyadicInterval k j) :
    |x - y| ≤ (2 : ℝ)⁻¹ ^ k := by
  have hx' := dyadicInterval_subset_Icc_endpoints k j hx
  have hy' := dyadicInterval_subset_Icc_endpoints k j hy
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]

/-- For `j < 2 ^ k`, `dyadicInterval k j` is a subset of `[0, 1]`. -/
lemma dyadicInterval_subset_Icc {k j : ℕ} (hj : j < 2 ^ k) :
    dyadicInterval k j ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have hx' := dyadicInterval_subset_Icc_endpoints k j hx
  have h0 : 0 ≤ x := le_trans (by positivity) hx'.1
  have hj1 : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.succ_le_of_lt hj)
  have hmul : ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
    calc ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k
        ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k :=
          mul_le_mul_of_nonneg_right hj1 (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  exact ⟨h0, hx'.2.trans hmul⟩

/-- Distinct dyadic intervals at the same level `k` are disjoint. -/
lemma dyadicInterval_disjoint {k j₁ j₂ : ℕ} (h : j₁ ≠ j₂) :
    Disjoint (dyadicInterval k j₁) (dyadicInterval k j₂) := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this h.symm (lt_of_le_of_ne (not_lt.mp hlt) h.symm)).symm
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hj₂ : j₂ ≠ 0 := Nat.ne_of_gt (Nat.zero_le j₁ |>.trans_lt hlt)
  rw [dyadicInterval_of_ne_zero hj₂] at hx₂
  have hx₁_le := (dyadicInterval_subset_Icc_endpoints k j₁ hx₁).2
  have hj_le : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hle : ((j₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ (j₂ : ℝ) * (2 : ℝ)⁻¹ ^ k :=
    mul_le_mul_of_nonneg_right hj_le (by positivity)
  linarith [hx₁_le, hx₂.1]

private lemma iUnion_dyadicInterval_range_eq (k : ℕ) :
    ∀ m : ℕ, 1 ≤ m →
      ⋃ j ∈ Finset.range m, dyadicInterval k j = Set.Icc 0 ((m : ℝ) * (2 : ℝ)⁻¹ ^ k)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
      simp [dyadicInterval_zero]
  | m + 2, _ => by
      have ih := iUnion_dyadicInterval_range_eq k (m + 1) (by omega)
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm, ih,
        dyadicInterval_of_ne_zero (by omega)]
      push_cast
      have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by positivity
      have h1 : ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ ((m : ℝ) + 1 + 1) * (2 : ℝ)⁻¹ ^ k := by
        gcongr; linarith
      have h2eq : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
      rw [h2eq] at h1 ⊢
      exact Set.Icc_union_Ioc_eq_Icc h0 h1

/-- The `2 ^ k` dyadic intervals at level `k` partition `[0, 1]`. -/
lemma iUnion_dyadicInterval_eq_Icc (k : ℕ) :
    ⋃ j ∈ Finset.range (2 ^ k), dyadicInterval k j = Set.Icc (0 : ℝ) 1 := by
  have hm : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [iUnion_dyadicInterval_range_eq k (2 ^ k) hm]
  congr 1
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]

/-- Each dyadic interval at level `k` is the union of its two children at level `k + 1`. -/
lemma dyadicInterval_eq_union_children (k j : ℕ) :
    dyadicInterval k j = dyadicInterval (k + 1) (2 * j) ∪ dyadicInterval (k + 1) (2 * j + 1) := by
  have hpow : (2 : ℝ)⁻¹ ^ k = 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by
    rw [pow_succ']; ring
  by_cases hj : j = 0
  · subst hj
    simp only [mul_zero, zero_add, dyadicInterval_zero, dyadicInterval_of_ne_zero one_ne_zero]
    rw [hpow]
    have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    have h1 : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by linarith
    simp only [Nat.cast_one, one_mul]
    rw [show ((1 : ℝ) + 1) = 2 by norm_num]
    exact (Set.Icc_union_Ioc_eq_Icc h0 h1).symm
  · have h2j : 2 * j ≠ 0 := by omega
    have h2j1 : 2 * j + 1 ≠ 0 := by omega
    rw [dyadicInterval_of_ne_zero hj, dyadicInterval_of_ne_zero h2j,
      dyadicInterval_of_ne_zero h2j1, hpow]
    push_cast
    have ha : (j : ℝ) * (2 * (2 : ℝ)⁻¹ ^ (k + 1)) = (2 * (j : ℝ)) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      ring
    have hb : ((j : ℝ) + 1) * (2 * (2 : ℝ)⁻¹ ^ (k + 1)) =
        (2 * (j : ℝ) + 1 + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      ring
    rw [ha, hb]
    have hle1 : (2 * (j : ℝ)) * (2 : ℝ)⁻¹ ^ (k + 1) ≤
        (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      gcongr; linarith
    have hle2 : (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) ≤
        (2 * (j : ℝ) + 1 + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      gcongr; linarith
    exact (Set.Ioc_union_Ioc_eq_Ioc hle1 hle2).symm

/-- The two children of `dyadicInterval k j` at level `k + 1` are disjoint. -/
lemma disjoint_dyadicInterval_children (k j : ℕ) :
    Disjoint (dyadicInterval (k + 1) (2 * j)) (dyadicInterval (k + 1) (2 * j + 1)) :=
  dyadicInterval_disjoint (by omega)

/-- Every dyadic interval is Borel measurable. -/
@[measurability]
lemma measurableSet_dyadicInterval (k j : ℕ) : MeasurableSet (dyadicInterval k j) := by
  rw [dyadicInterval_def]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

/-- The Lebesgue measure of `dyadicInterval k j` is `2⁻ᵏ`. -/
lemma volume_dyadicInterval (k j : ℕ) :
    volume (dyadicInterval k j) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
  rw [dyadicInterval_def]
  split_ifs
  · rw [Real.volume_Icc, sub_zero]
  · rw [Real.volume_Ioc]
    congr 1
    ring

/-- The real Lebesgue measure of `dyadicInterval k j` is `2⁻ᵏ`. -/
lemma volume_real_dyadicInterval (k j : ℕ) :
    volume.real (dyadicInterval k j) = (2 : ℝ)⁻¹ ^ k := by
  rw [Measure.real, volume_dyadicInterval, ENNReal.toReal_ofReal (by positivity)]

/-- The set integral of any function over `dyadicInterval k j` agrees with the interval integral
over `[j * 2⁻ᵏ, (j + 1) * 2⁻ᵏ]`. -/
lemma setIntegral_dyadicInterval_eq_intervalIntegral (f : ℝ → ℝ) (k j : ℕ) :
    ∫ s in dyadicInterval k j, f s =
      ∫ s in ((j : ℝ) * (2 : ℝ)⁻¹ ^ k)..(((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k), f s := by
  have hle : (j : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by
    gcongr; linarith
  rw [intervalIntegral.integral_of_le hle, dyadicInterval_def]
  split_ifs with hj
  · subst hj
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    exact integral_Icc_eq_integral_Ioc
  · rfl

end DyadicInterval

/-! ### Haar Basis, Coefficients, and Truncated Expansions -/

section HaarBasis

/-- The constant Haar function `h₀ = 1_[0,1]`. -/
noncomputable def haarZero (u : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u

lemma haarZero_def (u : ℝ) :
    haarZero u = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u := rfl

/-- Evaluation of `haarZero` on `[0, 1]`. -/
lemma haarZero_eq_one_of_mem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : haarZero u = 1 := by
  rw [haarZero_def, Set.indicator_of_mem hu]

/-- Evaluation of `haarZero` outside `[0, 1]`. -/
lemma haarZero_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Set.Icc (0 : ℝ) 1) : haarZero u = 0 := by
  rw [haarZero_def, Set.indicator_of_notMem hu]

/-- `haarZero` is Borel measurable. -/
@[fun_prop]
lemma measurable_haarZero : Measurable haarZero := by
  rw [show haarZero = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) from funext haarZero_def]
  exact measurable_const.indicator measurableSet_Icc

/-- The 0-indexed Haar wavelet `h_{k, j+1} = 2^(k/2) * (1_{Δ_{k+1, 2j}} - 1_{Δ_{k+1, 2j+1}})`. -/
noncomputable def haarFun (k j : ℕ) (u : ℝ) : ℝ :=
  (2 : ℝ) ^ ((k : ℝ) / 2) *
    ((dyadicInterval (k + 1) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) u -
      (dyadicInterval (k + 1) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) u)

lemma haarFun_def (k j : ℕ) (u : ℝ) :
    haarFun k j u =
      (2 : ℝ) ^ ((k : ℝ) / 2) *
        ((dyadicInterval (k + 1) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) u -
          (dyadicInterval (k + 1) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) u) := rfl

/-- On the left child `dyadicInterval (k + 1) (2 * j)`, `haarFun k j` equals `2 ^ (k / 2)`. -/
lemma haarFun_eq_of_mem_left {k j : ℕ} {u : ℝ}
    (hu : u ∈ dyadicInterval (k + 1) (2 * j)) :
    haarFun k j u = (2 : ℝ) ^ ((k : ℝ) / 2) := by
  have hnot : u ∉ dyadicInterval (k + 1) (2 * j + 1) :=
    Set.disjoint_left.mp (disjoint_dyadicInterval_children k j) hu
  rw [haarFun_def, Set.indicator_of_mem hu, Set.indicator_of_notMem hnot, sub_zero, mul_one]

/-- On the right child `dyadicInterval (k + 1) (2 * j + 1)`, `haarFun k j` equals `-2 ^ (k / 2)`. -/
lemma haarFun_eq_of_mem_right {k j : ℕ} {u : ℝ}
    (hu : u ∈ dyadicInterval (k + 1) (2 * j + 1)) :
    haarFun k j u = -(2 : ℝ) ^ ((k : ℝ) / 2) := by
  have hnot : u ∉ dyadicInterval (k + 1) (2 * j) :=
    Set.disjoint_right.mp (disjoint_dyadicInterval_children k j) hu
  rw [haarFun_def, Set.indicator_of_notMem hnot, Set.indicator_of_mem hu]
  ring

/-- Outside `dyadicInterval k j`, `haarFun k j` vanishes. -/
lemma haarFun_eq_zero_of_notMem {k j : ℕ} {u : ℝ} (hu : u ∉ dyadicInterval k j) :
    haarFun k j u = 0 := by
  rw [dyadicInterval_eq_union_children k j, Set.mem_union, not_or] at hu
  rw [haarFun_def, Set.indicator_of_notMem hu.1, Set.indicator_of_notMem hu.2, sub_self, mul_zero]

/-- Each Haar wavelet `haarFun k j` is Borel measurable. -/
@[fun_prop]
lemma measurable_haarFun (k j : ℕ) : Measurable (haarFun k j) := by
  have h1 : Measurable (fun u : ℝ ↦
      (dyadicInterval (k + 1) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) u) :=
    measurable_const.indicator (measurableSet_dyadicInterval (k + 1) (2 * j))
  have h2 : Measurable (fun u : ℝ ↦
      (dyadicInterval (k + 1) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) u) :=
    measurable_const.indicator (measurableSet_dyadicInterval (k + 1) (2 * j + 1))
  rw [show haarFun k j = fun u ↦ (2 : ℝ) ^ ((k : ℝ) / 2) *
      ((dyadicInterval (k + 1) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) u -
        (dyadicInterval (k + 1) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) u)
    from funext (haarFun_def k j)]
  exact (h1.sub h2).const_mul _

/-- Zero-order Fourier–Haar coefficient `c₀(f) = ∫_{0}^{1} f(u) h₀(u) du`. -/
noncomputable def haarCoeffZero (f : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, f u * haarZero u

lemma haarCoeffZero_def (f : ℝ → ℝ) :
    haarCoeffZero f = ∫ u in (0 : ℝ)..1, f u * haarZero u := rfl

/-- The zero-order Fourier–Haar coefficient equals `∫ u in (0 : ℝ)..1, f u`. -/
lemma haarCoeffZero_eq_integral (f : ℝ → ℝ) :
    haarCoeffZero f = ∫ u in (0 : ℝ)..1, f u := by
  rw [haarCoeffZero_def]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hu
  rw [haarZero_eq_one_of_mem hu', mul_one]

/-- Higher-order Fourier–Haar coefficient `c_{k, j+1}(f) = ∫_{0}^{1} f(u) h_{k, j+1}(u) du`. -/
noncomputable def haarCoeff (f : ℝ → ℝ) (k j : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, f u * haarFun k j u

lemma haarCoeff_def (f : ℝ → ℝ) (k j : ℕ) :
    haarCoeff f k j = ∫ u in (0 : ℝ)..1, f u * haarFun k j u := rfl

/-- Difference representation of `haarCoeff f k j` for any `f` interval integrable on `[0, 1]`
and `j < 2 ^ k`. -/
lemma haarCoeff_eq_sub_integral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {k j : ℕ} (hj : j < 2 ^ k) :
    haarCoeff f k j = (2 : ℝ) ^ ((k : ℝ) / 2) *
      ((∫ u in dyadicInterval (k + 1) (2 * j), f u) -
        ∫ u in dyadicInterval (k + 1) (2 * j + 1), f u) := by
  set A : Set ℝ := dyadicInterval (k + 1) (2 * j)
  set B : Set ℝ := dyadicInterval (k + 1) (2 * j + 1)
  have hA_sub : A ⊆ Set.Icc (0 : ℝ) 1 := dyadicInterval_subset_Icc (by omega)
  have hB_sub : B ⊆ Set.Icc (0 : ℝ) 1 := dyadicInterval_subset_Icc (by omega)
  have hf_Icc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf
  have hA_int : IntegrableOn (A.indicator f) (Set.Icc (0 : ℝ) 1) volume :=
    ((integrable_indicator_iff (measurableSet_dyadicInterval (k + 1) (2 * j))).mpr
      (hf_Icc.mono_set hA_sub)).integrableOn
  have hB_int : IntegrableOn (B.indicator f) (Set.Icc (0 : ℝ) 1) volume :=
    ((integrable_indicator_iff (measurableSet_dyadicInterval (k + 1) (2 * j + 1))).mpr
      (hf_Icc.mono_set hB_sub)).integrableOn
  have hfun : (fun u : ℝ ↦ f u * haarFun k j u) =
      fun u ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * (A.indicator f u - B.indicator f u) := by
    ext u
    rw [haarFun_def]
    have h1 : f u * A.indicator (fun _ ↦ (1 : ℝ)) u = A.indicator f u := by
      by_cases hu : u ∈ A <;> simp [hu]
    have h2 : f u * B.indicator (fun _ ↦ (1 : ℝ)) u = B.indicator f u := by
      by_cases hu : u ∈ B <;> simp [hu]
    calc f u * ((2 : ℝ) ^ ((k : ℝ) / 2) *
          (A.indicator (fun _ ↦ (1 : ℝ)) u - B.indicator (fun _ ↦ (1 : ℝ)) u))
        = (2 : ℝ) ^ ((k : ℝ) / 2) *
            (f u * A.indicator (fun _ ↦ (1 : ℝ)) u -
              f u * B.indicator (fun _ ↦ (1 : ℝ)) u) := by ring
      _ = (2 : ℝ) ^ ((k : ℝ) / 2) * (A.indicator f u - B.indicator f u) := by rw [h1, h2]
  rw [haarCoeff_def, hfun, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, integral_const_mul, integral_sub hA_int hB_int,
    setIntegral_indicator (measurableSet_dyadicInterval (k + 1) (2 * j)),
    setIntegral_indicator (measurableSet_dyadicInterval (k + 1) (2 * j + 1)),
    Set.inter_eq_self_of_subset_right hA_sub, Set.inter_eq_self_of_subset_right hB_sub]

/-- Truncated Haar expansion `f_m` of order `m` on `[0, 1]`. -/
noncomputable def truncHaar (f : ℝ → ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  haarCoeffZero f * haarZero u +
    ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ k), haarCoeff f k j * haarFun k j u

lemma truncHaar_def (f : ℝ → ℝ) (m : ℕ) (u : ℝ) :
    truncHaar f m u =
      haarCoeffZero f * haarZero u +
        ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ k), haarCoeff f k j * haarFun k j u := rfl

@[simp]
lemma truncHaar_zero (f : ℝ → ℝ) (u : ℝ) :
    truncHaar f 0 u = haarCoeffZero f * haarZero u := by
  simp [truncHaar_def]

lemma truncHaar_succ (f : ℝ → ℝ) (m : ℕ) (u : ℝ) :
    truncHaar f (m + 1) u =
      truncHaar f m u + ∑ j ∈ Finset.range (2 ^ m), haarCoeff f m j * haarFun m j u := by
  rw [truncHaar_def, truncHaar_def, Finset.sum_range_succ]
  ring

/-- Every truncated Haar expansion `truncHaar f m` is Borel measurable. -/
@[fun_prop]
lemma measurable_truncHaar (f : ℝ → ℝ) (m : ℕ) : Measurable (truncHaar f m) := by
  have heq : truncHaar f m = fun u : ℝ ↦
      haarCoeffZero f * haarZero u +
        ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ k), haarCoeff f k j * haarFun k j u := by
    ext u; exact truncHaar_def f m u
  rw [heq]
  refine (measurable_haarZero.const_mul _).add ?_
  refine Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact (measurable_haarFun k j).const_mul _

end HaarBasis

/-! ### Haar Coefficient Bounds, Cell-Average Identity, and Uniform Approximation -/

section HaarTheorems

private lemma rpow_half_mul_rpow_half (m : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) = (2 : ℝ) ^ m := by
  rw [← Real.rpow_add two_pos, add_halves, Real.rpow_natCast]

/-- Haar coefficient bounds on `holderHalfBall L` (with `0 ≤ L`): `|haarCoeffZero f| ≤ L / 2` and
`|haarCoeff f k j| ≤ 2 ^ (-(3 / 2 : ℝ)) * L * (2 : ℝ)⁻¹ ^ k` for `j < 2 ^ k`. -/
theorem prop_P_HE1 {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ} (hf : f ∈ holderHalfBall L) :
    |haarCoeffZero f| ≤ L / 2 ∧
      ∀ k j, j < 2 ^ k → |haarCoeff f k j| ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) * L * (2 : ℝ)⁻¹ ^ k := by
  have hf_int : IntervalIntegrable f volume 0 1 := holderHalfBall_intervalIntegrable hL hf
  obtain ⟨hf_hold, hf_bd⟩ := mem_holderHalfBall_iff.mp hf
  refine ⟨?_, fun k j hj ↦ ?_⟩
  · rw [haarCoeffZero_eq_integral]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := f) (C := L / 2) fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu
        exact hf_bd u (Set.Ioc_subset_Icc_self hu)
    simpa [Real.norm_eq_abs] using hle
  · rw [haarCoeff_eq_sub_integral hf_int hj]
    set d : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
    set a : ℝ := ((2 * j : ℕ) : ℝ) * d
    set b : ℝ := ((2 * j + 1 : ℕ) : ℝ) * d
    set c : ℝ := ((2 * j + 2 : ℕ) : ℝ) * d
    have hd_nn : 0 ≤ d := by positivity
    have hb_eq : a + d = b := by dsimp only [a, b]; push_cast; ring
    have hc_eq : b + d = c := by dsimp only [b, c]; push_cast; ring
    have h0a : 0 ≤ a := by positivity
    have hab : a ≤ b := by linarith
    have hbc : b ≤ c := by linarith
    have hc1 : c ≤ 1 := by
      have hc_le : ((2 * j + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast (show 2 * j + 2 ≤ 2 ^ (k + 1) by rw [pow_succ']; omega)
      calc c = ((2 * j + 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := rfl
        _ ≤ (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := mul_le_mul_of_nonneg_right hc_le hd_nn
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have hI1 : ∫ u in dyadicInterval (k + 1) (2 * j), f u = ∫ u in a..b, f u := by
      simpa [a, b, d] using setIntegral_dyadicInterval_eq_intervalIntegral f (k + 1) (2 * j)
    have hI2 : ∫ u in dyadicInterval (k + 1) (2 * j + 1), f u = ∫ u in b..c, f u := by
      rw [setIntegral_dyadicInterval_eq_intervalIntegral,
        show (((2 * j + 1 : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) = c by
          dsimp only [c, d]; push_cast; ring]
    have hI2_shift : ∫ u in a..b, f (u + d) = ∫ u in b..c, f u := by
      rw [intervalIntegral.integral_comp_add_right f d, hb_eq, hc_eq]
    have ha_uIcc : a ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨h0a, hab.trans (hbc.trans hc1)⟩
    have hb_uIcc : b ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨h0a.trans hab, hbc.trans hc1⟩
    have hc_uIcc : c ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨h0a.trans (hab.trans hbc), hc1⟩
    have hf_ab : IntervalIntegrable f volume a b :=
      hf_int.mono_set (Set.uIcc_subset_uIcc ha_uIcc hb_uIcc)
    have hf_bc : IntervalIntegrable f volume b c :=
      hf_int.mono_set (Set.uIcc_subset_uIcc hb_uIcc hc_uIcc)
    have hf_shift_ab : IntervalIntegrable (fun u ↦ f (u + d)) volume a b := by
      rw [IntervalIntegrable.comp_add_right_iff, hb_eq, hc_eq]
      exact hf_bc
    have hsub_eq : (∫ u in dyadicInterval (k + 1) (2 * j), f u) -
        ∫ u in dyadicInterval (k + 1) (2 * j + 1), f u =
        ∫ u in a..b, (f u - f (u + d)) := by
      rw [hI1, hI2, ← hI2_shift, intervalIntegral.integral_sub hf_ab hf_shift_ab]
    have hnorm : |∫ u in a..b, (f u - f (u + d))| ≤ L * Real.sqrt d * d := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun u ↦ f u - f (u + d)) (C := L * Real.sqrt d) fun u hu ↦ by
          rw [Set.uIoc_of_le hab] at hu
          have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨h0a.trans hu.1.le, hu.2.trans (hbc.trans hc1)⟩
          have hud_mem : u + d ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by linarith [hu.1, hd_nn], by linarith [hu.2, hb_eq, hc_eq, hc1]⟩
          have hdiff : |u - (u + d)| = d := by
            rw [show u - (u + d) = -d by ring, abs_neg, abs_of_nonneg hd_nn]
          simpa only [Real.norm_eq_abs, hdiff] using hf_hold u hu_mem (u + d) hud_mem
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab),
        show b - a = d by linarith [hb_eq]] at hbd
    rw [hsub_eq, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    have hcoef : (2 : ℝ) ^ ((k : ℝ) / 2) * (L * Real.sqrt d * d) =
        (2 : ℝ) ^ (-(3 / 2 : ℝ)) * L * (2 : ℝ)⁻¹ ^ k := by
      have hd_rpow : d = (2 : ℝ) ^ (-(k : ℝ) - 1) := by
        dsimp only [d]
        rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_neg (by norm_num)]
        push_cast
        ring_nf
      have hsqrt_d : Real.sqrt d = (2 : ℝ) ^ ((-(k : ℝ) - 1) / 2) := by
        rw [Real.sqrt_eq_rpow, hd_rpow, ← Real.rpow_mul (by norm_num)]
        ring_nf
      have h2k : (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg (by norm_num)]
      calc (2 : ℝ) ^ ((k : ℝ) / 2) * (L * Real.sqrt d * d)
          = L * ((2 : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt d * d)) := by ring
        _ = L * ((2 : ℝ) ^ ((k : ℝ) / 2) *
              ((2 : ℝ) ^ ((-(k : ℝ) - 1) / 2) * (2 : ℝ) ^ (-(k : ℝ) - 1))) := by
            rw [hsqrt_d, hd_rpow]
        _ = L * (2 : ℝ) ^ ((k : ℝ) / 2 + ((-(k : ℝ) - 1) / 2 + (-(k : ℝ) - 1))) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        _ = L * (2 : ℝ) ^ (-(3 / 2 : ℝ) + -(k : ℝ)) := by ring_nf
        _ = L * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (-(k : ℝ))) := by
            rw [Real.rpow_add two_pos]
        _ = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * L * (2 : ℝ)⁻¹ ^ k := by rw [h2k]; ring
    exact (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (by norm_num) _)).trans_eq hcoef

/-- Cell-average identity for the truncated Haar expansion: for any `f` interval integrable on
`[0, 1]` and `j < 2 ^ m`, `truncHaar f m` equals `2 ^ m * ∫ s in dyadicInterval m j, f s` on
`dyadicInterval m j`. -/
theorem truncHaar_eq_cell_avg {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∀ m j, j < 2 ^ m → ∀ t ∈ dyadicInterval m j,
      truncHaar f m t = (2 : ℝ) ^ m * ∫ s in dyadicInterval m j, f s := by
  intro m
  induction m with
  | zero =>
    intro j hj t ht
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    rw [dyadicInterval_zero_zero] at ht ⊢
    rw [truncHaar_zero, haarZero_eq_one_of_mem ht, mul_one, haarCoeffZero_eq_integral,
      pow_zero, one_mul, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
  | succ m ih =>
    intro j hj t ht
    set j₀ : ℕ := j / 2
    have hj₀ : j₀ < 2 ^ m := by
      dsimp only [j₀]
      rw [pow_succ'] at hj
      omega
    have ht_parent : t ∈ dyadicInterval m j₀ := by
      rw [dyadicInterval_eq_union_children m j₀]
      rcases Nat.div_add_mod j 2 with hdiv
      have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hj_eq : j = 2 * j₀ := by dsimp only [j₀]; omega
        exact Set.mem_union_left _ (hj_eq ▸ ht)
      · have hj_eq : j = 2 * j₀ + 1 := by dsimp only [j₀]; omega
        exact Set.mem_union_right _ (hj_eq ▸ ht)
    have hIH := ih j₀ hj₀ t ht_parent
    have hsum_single :
        ∑ i ∈ Finset.range (2 ^ m), haarCoeff f m i * haarFun m i t =
          haarCoeff f m j₀ * haarFun m j₀ t := by
      refine Finset.sum_eq_single j₀ (fun i _ hij ↦ ?_) (fun hnot ↦ ?_)
      · have hnot_mem : t ∉ dyadicInterval m i :=
          Set.disjoint_right.mp (dyadicInterval_disjoint hij) ht_parent
        rw [haarFun_eq_zero_of_notMem hnot_mem, mul_zero]
      · exact absurd (Finset.mem_range.mpr hj₀) hnot
    set A : Set ℝ := dyadicInterval (m + 1) (2 * j₀)
    set B : Set ℝ := dyadicInterval (m + 1) (2 * j₀ + 1)
    have hf_Icc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf
    have hA_int : IntegrableOn f A volume :=
      hf_Icc.mono_set (dyadicInterval_subset_Icc (by rw [pow_succ']; omega))
    have hB_int : IntegrableOn f B volume :=
      hf_Icc.mono_set (dyadicInterval_subset_Icc (by rw [pow_succ']; omega))
    have hparent_int : ∫ s in dyadicInterval m j₀, f s = (∫ s in A, f s) + (∫ s in B, f s) := by
      rw [dyadicInterval_eq_union_children m j₀]
      exact setIntegral_union (disjoint_dyadicInterval_children m j₀)
        (measurableSet_dyadicInterval (m + 1) (2 * j₀ + 1)) hA_int hB_int
    have hcoeff : haarCoeff f m j₀ = (2 : ℝ) ^ ((m : ℝ) / 2) *
        ((∫ s in A, f s) - (∫ s in B, f s)) := by
      dsimp only [A, B]
      exact haarCoeff_eq_sub_integral hf hj₀
    rw [truncHaar_succ, hIH, hsum_single, hparent_int, hcoeff]
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hj_eq : j = 2 * j₀ := by dsimp only [j₀]; omega
      have htA : t ∈ A := by dsimp only [A]; rwa [← hj_eq]
      rw [haarFun_eq_of_mem_left htA, hj_eq]
      dsimp only [A, B]
      calc (2 : ℝ) ^ m *
              ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) +
                (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) +
            (2 : ℝ) ^ ((m : ℝ) / 2) *
              ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) -
                (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) *
              (2 : ℝ) ^ ((m : ℝ) / 2)
          = (2 : ℝ) ^ m *
              ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) +
                (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) +
              ((2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) -
                  (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) := by ring
        _ = (2 : ℝ) ^ m *
              ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) +
                (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) +
              (2 : ℝ) ^ m *
                ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) -
                  (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) := by
            rw [rpow_half_mul_rpow_half]
        _ = (2 : ℝ) ^ (m + 1) * ∫ s in dyadicInterval (m + 1) (2 * j₀), f s := by
            rw [pow_succ]; ring
    · have hj_eq : j = 2 * j₀ + 1 := by dsimp only [j₀]; omega
      have htB : t ∈ B := by dsimp only [B]; rwa [← hj_eq]
      rw [haarFun_eq_of_mem_right htB, hj_eq]
      dsimp only [A, B]
      calc (2 : ℝ) ^ m *
              ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) +
                (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) +
            (2 : ℝ) ^ ((m : ℝ) / 2) *
              ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) -
                (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) *
              (-(2 : ℝ) ^ ((m : ℝ) / 2))
          = (2 : ℝ) ^ m *
              ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) +
                (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) -
              ((2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) -
                  (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) := by ring
        _ = (2 : ℝ) ^ m *
              ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) +
                (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) -
              (2 : ℝ) ^ m *
                ((∫ s in dyadicInterval (m + 1) (2 * j₀), f s) -
                  (∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s)) := by
            rw [rpow_half_mul_rpow_half]
        _ = (2 : ℝ) ^ (m + 1) * ∫ s in dyadicInterval (m + 1) (2 * j₀ + 1), f s := by
            rw [pow_succ]; ring

/-- Uniform pointwise error estimate for truncated Haar expansions on `holderHalfBall L`
(with `0 ≤ L`): `|f t - truncHaar f m t| ≤ L * 2 ^ (-(m : ℝ) / 2)` for all `t ∈ [0, 1]`. -/
theorem prop_P_HE2 {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ} (hf : f ∈ holderHalfBall L)
    (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |f t - truncHaar f m t| ≤ L * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
  have ht_union : t ∈ ⋃ j ∈ Finset.range (2 ^ m), dyadicInterval m j := by
    rwa [iUnion_dyadicInterval_eq_Icc m]
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at ht_union
  obtain ⟨j, hj, htj⟩ := ht_union
  have hf_int : IntervalIntegrable f volume 0 1 := holderHalfBall_intervalIntegrable hL hf
  have hcell := truncHaar_eq_cell_avg hf_int m j hj t htj
  have hf_Icc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf_int
  have hf_cell : IntegrableOn f (dyadicInterval m j) volume :=
    hf_Icc.mono_set (dyadicInterval_subset_Icc hj)
  have hvol : volume (dyadicInterval m j) < ⊤ := by
    rw [volume_dyadicInterval]
    exact ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ f t) (dyadicInterval m j) volume :=
    integrableOn_const hvol.ne
  have hvol_real : volume.real (dyadicInterval m j) = (2 : ℝ)⁻¹ ^ m :=
    volume_real_dyadicInterval m j
  have hft_eq : f t = (2 : ℝ) ^ m * ∫ _ in dyadicInterval m j, f t := by
    rw [setIntegral_const, smul_eq_mul, hvol_real, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  have hdiff_eq : f t - truncHaar f m t =
      (2 : ℝ) ^ m * ∫ s in dyadicInterval m j, (f t - f s) := by
    calc f t - truncHaar f m t
        = (2 : ℝ) ^ m * (∫ _ in dyadicInterval m j, f t) -
            (2 : ℝ) ^ m * ∫ s in dyadicInterval m j, f s := by
          rw [← hft_eq, ← hcell]
      _ = (2 : ℝ) ^ m * ((∫ _ in dyadicInterval m j, f t) -
            ∫ s in dyadicInterval m j, f s) := by ring
      _ = (2 : ℝ) ^ m * ∫ s in dyadicInterval m j, (f t - f s) := by
          rw [integral_sub hconst_int hf_cell]
  have hf_hold := (mem_holderHalfBall_iff.mp hf).1
  have hnorm : |∫ s in dyadicInterval m j, (f t - f s)| ≤
      (L * Real.sqrt ((2 : ℝ)⁻¹ ^ m)) * (2 : ℝ)⁻¹ ^ m := by
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := dyadicInterval m j) (f := fun s ↦ f t - f s)
      (C := L * Real.sqrt ((2 : ℝ)⁻¹ ^ m)) hvol fun s hs ↦ by
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := dyadicInterval_subset_Icc hj hs
        have hts : |t - s| ≤ (2 : ℝ)⁻¹ ^ m := abs_sub_le_of_mem_dyadicInterval htj hs
        rw [Real.norm_eq_abs]
        exact (hf_hold t ht s hs_Icc).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hts) hL)
    rwa [Real.norm_eq_abs, hvol_real] at hbd
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hsqrt_eq : Real.sqrt ((2 : ℝ)⁻¹ ^ m) = (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast (2 : ℝ) m,
      ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc (2 : ℝ) ^ m * |∫ s in dyadicInterval m j, (f t - f s)|
      ≤ (2 : ℝ) ^ m * ((L * Real.sqrt ((2 : ℝ)⁻¹ ^ m)) * (2 : ℝ)⁻¹ ^ m) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = L * Real.sqrt ((2 : ℝ)⁻¹ ^ m) * ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) := by ring
    _ = L * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one, hsqrt_eq]

/-- Boundedness of the pointwise Haar approximation errors on `[0, 1]` for `f ∈ holderHalfBall L`
with `0 ≤ L`. -/
lemma bddAbove_image_abs_sub_truncHaar {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : f ∈ holderHalfBall L) (m : ℕ) :
    BddAbove ((fun t : ℝ ↦ |f t - truncHaar f m t|) '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨L * (2 : ℝ) ^ (-(m : ℝ) / 2), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact prop_P_HE2 hL hf m ht

/-- Uniform `sSup` norm estimate for truncated Haar expansions on `[0, 1]` for
`f ∈ holderHalfBall L` with `0 ≤ L`. -/
theorem prop_P_HE2_sSup {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ} (hf : f ∈ holderHalfBall L) (m : ℕ) :
    sSup ((fun t : ℝ ↦ |f t - truncHaar f m t|) '' Set.Icc (0 : ℝ) 1) ≤
      L * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
  refine csSup_le ?_ ?_
  · exact ⟨|f 0 - truncHaar f m 0|, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact prop_P_HE2 hL hf m ht

end HaarTheorems

end Papers.arxiv_2412_15043

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Matteo Nerini, Shanpu Shen,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces in Wideband OFDM
   Communications: Circuit-Based Modeling and Optimization", arXiv:2405.07297 (v1),
   https://arxiv.org/abs/2405.07297v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07297.Defs
public import Papers.arxiv_2405_07297.CircuitModeling
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import PaperLib.Optimization.Waterfilling
public import TauCeti.Analysis.Matrix.Cayley

/-!
# Discrete Admittance Optimization, Benchmarks, and Non-Vacuity Witness

This module formalizes the discrete-value admittance codebook properties, block-coordinate greedy
search convergence, architectural and narrowband benchmark comparisons, and an end-to-end
intended-domain witness for circuit-based wideband BD-RIS-aided SISO-OFDM communications
from Li, Nerini, Shen, and Clerckx (`arXiv:2405.07297v1`), proved under standard Lean axioms.

## Main declarations

- **Discrete Susceptance Codebooks & Existence of Discrete Optima**:
  `mem_discreteCodebook_iff`, `discreteCodebook_subset_Icc`,
  `discreteCodebook_one_eq_pair`, `discreteCodebook_one_subset`,
  `mem_subVectorCodebook_iff`, `subVectorCodebook_nonempty`, `card_subVectorCodebook`,
  `exists_max_groupDiscrete`, `exists_max_forestDiscrete`.
- **Block-Coordinate Greedy Search & Finite-Step Convergence**:
  `greedyUpdate_mem`, `greedyUpdate_other`, `le_greedyUpdate_of_mem`, `self_le_greedyUpdate`,
  `lt_greedyUpdate_of_ne`, `greedySweep_mem`, `self_le_greedySweep`, `lt_greedySweep_of_ne`,
  `greedySweep_eq_self_iff`, `greedySweep_finOne_isMax`, `greedyIter_mem`,
  `monotone_greedyIter_obj`, `exists_greedyIter_converges`.
- **Benchmark Schemes & Architectural Comparisons**:
  `widebandGroup_narrowband_eq_freqIndepChannel`, `widebandForest_narrowband_eq_freqIndepChannel`,
  `freqIndep_mem_widebandGroupFeasible`, `averageRate_freqIndep_le_widebandGroup_opt`,
  `averageRate_freqIndep_le_widebandGroupDiscrete_opt`,
  `widebandForestAdmittance_eq_group_of_zero_intercept`,
  `averageRate_forest_le_group_opt`, `IsConventionalSusceptance`,
  `IsConventionalSusceptance.isForestConnectedSusceptance`,
  `groupContinuousObj_discrete_one_le_of_isMax`,
  `forestContinuousObj_discrete_one_le_of_isMax`.
- **Intended-Domain Joint Non-Vacuity Witness**:
  `exists_wideband_bdris_siso_ofdm_witness`.

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2405.07297v1`):
  - Section III (`\label{eq:Y_wideband_construction}`, eq. (18)): `discreteCodebook`,
    `card_discreteCodebook`, `discreteCodebook_one_subset`.
  - Section IV-D (`\label{eq:sub_prob6}`,
    eqs. (33)–(36)): `subVectorCodebook`, `card_subVectorCodebook`, `exists_max_groupDiscrete`,
    `exists_max_forestDiscrete`, `le_greedyUpdate_of_mem`, `greedySweep_eq_self_iff`,
    `greedySweep_finOne_isMax`, `exists_greedyIter_converges`.
  - Section V (`\label{sc:Performance}`, eqs. (37)–(38)): `freqIndepChannel`,
    `widebandGroup_narrowband_eq_freqIndepChannel`,
    `widebandForest_narrowband_eq_freqIndepChannel`, `averageRate_freqIndep_le_widebandGroup_opt`,
    `averageRate_forest_le_group_opt`, `IsConventionalSusceptance`,
    `groupContinuousObj_discrete_one_le_of_isMax`,
    `forestContinuousObj_discrete_one_le_of_isMax`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2405_07297

/-! ### Discrete Susceptance Codebooks and Existence of Discrete Optima -/

/-- Membership characterization for the uniform `b`-bit discrete susceptance codebook. -/
theorem mem_discreteCodebook_iff (Bmin Bmax : ℝ) (b : ℕ) (y : ℝ) :
    y ∈ discreteCodebook Bmin Bmax b ↔
      ∃ x : ℕ, x < 2 ^ b ∧ Bmin + (Bmax - Bmin) / ((2 ^ b : ℝ) - 1) * (x : ℝ) = y := by
  rw [discreteCodebook_def, Finset.mem_image]
  simp only [Finset.mem_range]

/-- Every level in the uniform `b`-bit discrete susceptance codebook lies in `[Bmin, Bmax]`
whenever `Bmin ≤ Bmax`. -/
theorem discreteCodebook_subset_Icc {Bmin Bmax : ℝ} (hB : Bmin ≤ Bmax) (b : ℕ) :
    ∀ y ∈ discreteCodebook Bmin Bmax b, y ∈ Set.Icc Bmin Bmax := by
  intro y hy
  rcases (mem_discreteCodebook_iff Bmin Bmax b y).mp hy with ⟨x, hx, rfl⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hx0 : x = 0 := by omega
    subst hx0
    simp [hB]
  · have hpow : (2 : ℕ) ≤ 2 ^ b := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hb
    have hden : (0 : ℝ) < (2 ^ b : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast hpow
      linarith
    have hx_le : (x : ℝ) ≤ (2 ^ b : ℝ) - 1 := by
      have hx_nat : x + 1 ≤ 2 ^ b := hx
      have : (x : ℝ) + 1 ≤ (2 ^ b : ℝ) := by exact_mod_cast hx_nat
      linarith
    have hdiff : 0 ≤ Bmax - Bmin := sub_nonneg.mpr hB
    have hstep_nonneg : 0 ≤ (Bmax - Bmin) / ((2 ^ b : ℝ) - 1) := div_nonneg hdiff hden.le
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (Bmax - Bmin) / ((2 ^ b : ℝ) - 1) * (x : ℝ) :=
        mul_nonneg hstep_nonneg (Nat.cast_nonneg x)
      linarith
    · calc
        Bmin + (Bmax - Bmin) / ((2 ^ b : ℝ) - 1) * (x : ℝ)
          ≤ Bmin + (Bmax - Bmin) / ((2 ^ b : ℝ) - 1) * ((2 ^ b : ℝ) - 1) := by
            gcongr
        _ = Bmax := by
            rw [div_mul_cancel₀ _ hden.ne']
            ring

/-- The `1`-bit discrete susceptance codebook equals the two-point endpoint set `{Bmin, Bmax}`. -/
theorem discreteCodebook_one_eq_pair (Bmin Bmax : ℝ) :
    discreteCodebook Bmin Bmax 1 = {Bmin, Bmax} := by
  ext y
  rw [mem_discreteCodebook_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x = 0 ∨ x = 1 := by omega
    rcases hx' with rfl | rfl
    · left; norm_num
    · right; norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩

/-- For every resolution `b ≥ 1`, the `1`-bit endpoint codebook is a subset of the `b`-bit
discrete susceptance codebook. -/
theorem discreteCodebook_one_subset {Bmin Bmax : ℝ} {b : ℕ} (hb : 1 ≤ b) :
    discreteCodebook Bmin Bmax 1 ⊆ discreteCodebook Bmin Bmax b := by
  rw [discreteCodebook_one_eq_pair]
  intro y hy
  rw [mem_discreteCodebook_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact ⟨0, Nat.two_pow_pos b, by simp⟩
  · have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hpow : (2 : ℕ) ≤ 2 ^ b := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hb
    have hden : (2 ^ b : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast hpow
      linarith
    refine ⟨2 ^ b - 1, Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos, ?_⟩
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_mul_cancel₀ _ hden]
    ring

/-- Membership characterization for the Cartesian product sub-vector discrete codebook. -/
@[simp]
theorem mem_subVectorCodebook_iff (Bmin Bmax : ℝ) (b Ubar : ℕ) (v : Fin Ubar → ℝ) :
    v ∈ subVectorCodebook Bmin Bmax b Ubar ↔
      ∀ i : Fin Ubar, v i ∈ discreteCodebook Bmin Bmax b := by
  rw [subVectorCodebook_def, Fintype.mem_piFinset]

/-- The Cartesian product sub-vector discrete codebook is always nonempty. -/
theorem subVectorCodebook_nonempty (Bmin Bmax : ℝ) (b Ubar : ℕ) :
    (subVectorCodebook Bmin Bmax b Ubar).Nonempty := by
  rw [subVectorCodebook_def]
  exact Fintype.piFinset_nonempty.mpr fun _ ↦ discreteCodebook_nonempty Bmin Bmax b

/-- Exact cardinality `2 ^ (b * Ubar)` of the length-`Ubar` `b`-bit sub-vector codebook when
`Bmin < Bmax`. -/
theorem card_subVectorCodebook {Bmin Bmax : ℝ} (hB : Bmin < Bmax) (b Ubar : ℕ) :
    (subVectorCodebook Bmin Bmax b Ubar).card = 2 ^ (b * Ubar) := by
  rw [subVectorCodebook_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_discreteCodebook hB b, ← pow_mul]

/-- Existence of a global discrete maximizer for the group-connected sum channel gain problem
over the finite `b`-bit codebook. -/
theorem exists_max_groupDiscrete {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (Bmin Bmax : ℝ) (b : ℕ) :
    ∃ bcStar : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ,
      (∀ g l, bcStar g l ∈ discreteCodebook Bmin Bmax b) ∧
      ∀ bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ,
        (∀ g l, bc g l ∈ discreteCodebook Bmin Bmax b) →
        groupContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bc ≤
          groupContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bcStar := by
  let S : Finset (Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ) :=
    Fintype.piFinset fun _ : Fin G ↦ subVectorCodebook Bmin Bmax b (Mbar * (Mbar + 1) / 2)
  have hS : S.Nonempty :=
    Fintype.piFinset_nonempty.mpr fun _ ↦
      subVectorCodebook_nonempty Bmin Bmax b (Mbar * (Mbar + 1) / 2)
  obtain ⟨bcStar, hbcStar_mem, hmax⟩ :=
    Finset.exists_max_image S
      (groupContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT) hS
  refine ⟨bcStar, ?_, ?_⟩
  · intro g l
    have hg := (Fintype.mem_piFinset.mp hbcStar_mem) g
    exact (mem_subVectorCodebook_iff Bmin Bmax b _ _).mp hg l
  · intro bc hbc
    apply hmax bc
    exact Fintype.mem_piFinset.mpr fun g ↦
      (mem_subVectorCodebook_iff Bmin Bmax b _ _).mpr fun l ↦ hbc g l

/-- Existence of a global discrete maximizer for the forest-connected sum channel gain problem
over the finite `b`-bit codebook. -/
theorem exists_max_forestDiscrete {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (Bmin Bmax : ℝ) (b : ℕ) :
    ∃ bcStar : Fin G → Fin (2 * Mbar - 1) → ℝ,
      (∀ g l, bcStar g l ∈ discreteCodebook Bmin Bmax b) ∧
      ∀ bc : Fin G → Fin (2 * Mbar - 1) → ℝ,
        (∀ g l, bc g l ∈ discreteCodebook Bmin Bmax b) →
        forestContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bc ≤
          forestContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bcStar := by
  let S : Finset (Fin G → Fin (2 * Mbar - 1) → ℝ) :=
    Fintype.piFinset fun _ : Fin G ↦ subVectorCodebook Bmin Bmax b (2 * Mbar - 1)
  have hS : S.Nonempty :=
    Fintype.piFinset_nonempty.mpr fun _ ↦
      subVectorCodebook_nonempty Bmin Bmax b (2 * Mbar - 1)
  obtain ⟨bcStar, hbcStar_mem, hmax⟩ :=
    Finset.exists_max_image S
      (forestContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT) hS
  refine ⟨bcStar, ?_, ?_⟩
  · intro g l
    have hg := (Fintype.mem_piFinset.mp hbcStar_mem) g
    exact (mem_subVectorCodebook_iff Bmin Bmax b _ _).mp hg l
  · intro bc hbc
    apply hmax bc
    exact Fintype.mem_piFinset.mpr fun g ↦
      (mem_subVectorCodebook_iff Bmin Bmax b _ _).mpr fun l ↦ hbc g l

/-! ### Block-Coordinate Greedy Algorithm Properties and Finite-Step Convergence -/

/-- A single block-coordinate greedy update preserves block-wise codebook feasibility. -/
theorem greedyUpdate_mem {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} (hx : ∀ u', x u' ∈ C) (u u' : Fin U) :
    greedyUpdate F C x u u' ∈ C := by
  rw [greedyUpdate_def]
  by_cases hC : C.Nonempty
  · rw [dite_eq_left hC]
    split_ifs with hstay
    · exact hx u'
    · by_cases hu : u' = u
      · subst hu
        rw [Function.update_self]
        exact (Finset.exists_max_image C (fun v ↦ F (Function.update x u' v)) hC).choose_spec.1
      · rw [Function.update_of_ne hu]
        exact hx u'
  · rw [dite_eq_right hC]
    exact hx u'

/-- A single block-coordinate greedy update at block `u` leaves all other blocks `u' ≠ u`
unchanged. -/
theorem greedyUpdate_other {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x : Fin U → Fin Ubar → ℝ) {u u' : Fin U} (hne : u' ≠ u) :
    greedyUpdate F C x u u' = x u' := by
  rw [greedyUpdate_def]
  by_cases hC : C.Nonempty
  · rw [dite_eq_left hC]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hne]
  · rw [dite_eq_right hC]

/-- Block-coordinate optimality of a single greedy update: no candidate `v ∈ C` at block `u`
yields a strictly larger objective than `greedyUpdate F C x u`. -/
theorem le_greedyUpdate_of_mem {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    (x : Fin U → Fin Ubar → ℝ) (u : Fin U) {v : Fin Ubar → ℝ} (hv : v ∈ C) :
    F (Function.update x u v) ≤ F (greedyUpdate F C x u) := by
  have hC : C.Nonempty := ⟨v, hv⟩
  rw [greedyUpdate_def, dite_eq_left hC]
  dsimp only
  split_ifs with hstay
  · exact ((Finset.exists_max_image C (fun w ↦ F (Function.update x u w)) hC).choose_spec.2 v
      hv).trans hstay.2
  · exact (Finset.exists_max_image C (fun w ↦ F (Function.update x u w)) hC).choose_spec.2 v hv

/-- A single block-coordinate greedy update never decreases the objective at a feasible block. -/
theorem self_le_greedyUpdate {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} {u : Fin U} (hxu : x u ∈ C) :
    F x ≤ F (greedyUpdate F C x u) := by
  have h := le_greedyUpdate_of_mem F x u hxu
  rwa [Function.update_eq_self] at h

/-- Whenever a single block-coordinate greedy update at a feasible block modifies the vector, it
strictly increases the objective. -/
theorem lt_greedyUpdate_of_ne {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} {u : Fin U} (hxu : x u ∈ C)
    (hne : greedyUpdate F C x u ≠ x) :
    F x < F (greedyUpdate F C x u) := by
  have hC : C.Nonempty := ⟨x u, hxu⟩
  rw [greedyUpdate_def, dite_eq_left hC] at hne ⊢
  dsimp only at hne ⊢
  split_ifs at hne ⊢ with hstay
  · exact absurd rfl hne
  · apply lt_of_not_ge
    intro hle
    exact hstay ⟨hxu, hle⟩

private lemma foldl_greedyUpdate_mem {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} (hx : ∀ u, x u ∈ C) (l : List (Fin U)) (u : Fin U) :
    l.foldl (greedyUpdate F C) x u ∈ C := by
  induction l generalizing x with
  | nil => exact hx u
  | cons w t ih => exact ih (greedyUpdate_mem F hx w)

private lemma self_le_foldl_greedyUpdate {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} (hx : ∀ u, x u ∈ C) (l : List (Fin U)) :
    F x ≤ F (l.foldl (greedyUpdate F C) x) := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons w t ih =>
    exact (self_le_greedyUpdate F (hx w)).trans (ih (greedyUpdate_mem F hx w))

private lemma lt_foldl_greedyUpdate_of_ne {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} (hx : ∀ u, x u ∈ C) (l : List (Fin U))
    (hne : l.foldl (greedyUpdate F C) x ≠ x) :
    F x < F (l.foldl (greedyUpdate F C) x) := by
  induction l generalizing x with
  | nil => exact absurd rfl hne
  | cons w t ih =>
    by_cases hstep : greedyUpdate F C x w = x
    · simp only [List.foldl_cons, hstep] at hne ⊢
      exact ih hx hne
    · simp only [List.foldl_cons]
      exact (lt_greedyUpdate_of_ne F (hx w) hstep).trans_le
        (self_le_foldl_greedyUpdate F (greedyUpdate_mem F hx w) t)

private lemma eq_self_of_foldl_greedyUpdate_eq_self {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} (hx : ∀ u, x u ∈ C) (l : List (Fin U))
    (hfold : l.foldl (greedyUpdate F C) x = x) :
    ∀ u ∈ l, greedyUpdate F C x u = x := by
  induction l generalizing x with
  | nil => intro u hu; cases hu
  | cons w t ih =>
    simp only [List.foldl_cons] at hfold
    have hw : greedyUpdate F C x w = x := by
      by_contra hne
      have hlt := lt_greedyUpdate_of_ne F (hx w) hne
      have hle := self_le_foldl_greedyUpdate F (greedyUpdate_mem F hx w) t
      rw [hfold] at hle
      linarith
    rw [hw] at hfold
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hut
    · exact hw
    · exact ih hx hfold u hut

/-- One full sweep of the block-coordinate greedy search preserves codebook feasibility. -/
theorem greedySweep_mem {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} (hx : ∀ u, x u ∈ C) (u : Fin U) :
    greedySweep F C x u ∈ C := by
  rw [greedySweep_def]
  exact foldl_greedyUpdate_mem F hx (List.finRange U) u

/-- One full sweep of the block-coordinate greedy search never decreases the objective. -/
theorem self_le_greedySweep {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} (hx : ∀ u, x u ∈ C) :
    F x ≤ F (greedySweep F C x) := by
  rw [greedySweep_def]
  exact self_le_foldl_greedyUpdate F hx (List.finRange U)

/-- Whenever a full greedy sweep changes a feasible vector, it strictly increases the objective. -/
theorem lt_greedySweep_of_ne {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} (hx : ∀ u, x u ∈ C)
    (hne : greedySweep F C x ≠ x) :
    F x < F (greedySweep F C x) := by
  rw [greedySweep_def] at hne ⊢
  exact lt_foldl_greedyUpdate_of_ne F hx (List.finRange U) hne

/-- Fixed-point characterization of a greedy sweep: `greedySweep F C x = x` holds if and only if
`x` is block-coordinate optimal in every block `u : Fin U`. -/
theorem greedySweep_eq_self_iff {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x : Fin U → Fin Ubar → ℝ} (hx : ∀ u, x u ∈ C) :
    greedySweep F C x = x ↔
      ∀ u : Fin U, ∀ v ∈ C, F (Function.update x u v) ≤ F x := by
  constructor
  · intro hsweep u v hv
    rw [greedySweep_def] at hsweep
    have hgu : greedyUpdate F C x u = x :=
      eq_self_of_foldl_greedyUpdate_eq_self F hx (List.finRange U) hsweep u (List.mem_finRange u)
    have hle := le_greedyUpdate_of_mem F x u hv
    rwa [hgu] at hle
  · intro hopt
    have hstep : ∀ u : Fin U, greedyUpdate F C x u = x := by
      intro u
      have hC : C.Nonempty := ⟨x u, hx u⟩
      rw [greedyUpdate_def, dite_eq_left hC]
      dsimp only
      split_ifs with hstay
      · rfl
      · have hv :=
          (Finset.exists_max_image C (fun w ↦ F (Function.update x u w)) hC).choose_spec.1
        exact absurd ⟨hx u, hopt u _ hv⟩ hstay
    rw [greedySweep_def]
    suffices h : ∀ l : List (Fin U), l.foldl (greedyUpdate F C) x = x from h (List.finRange U)
    intro l
    induction l with
    | nil => rfl
    | cons w t ih => simp only [List.foldl_cons, hstep w, ih]

/-- When `U = 1`, a single greedy sweep reduces to exhaustive search over `C` and attains the
global maximum over `{y : Fin 1 → Fin Ubar → ℝ | y 0 ∈ C}`. -/
theorem greedySweep_finOne_isMax {Ubar : ℕ}
    (F : (Fin 1 → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    (x : Fin 1 → Fin Ubar → ℝ) {y : Fin 1 → Fin Ubar → ℝ} (hy : y 0 ∈ C) :
    F y ≤ F (greedySweep F C x) := by
  have hy_upd : Function.update x 0 (y 0) = y := by
    ext u v
    fin_cases u
    simp
  have hsweep : greedySweep F C x = greedyUpdate F C x 0 := by
    rw [greedySweep_def, List.finRange_succ, List.finRange_zero]
    rfl
  rw [hsweep, ← hy_upd]
  exact le_greedyUpdate_of_mem F x 0 hy

/-- Every iterate of the multi-sweep greedy algorithm remains codebook-feasible. -/
theorem greedyIter_mem {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x0 : Fin U → Fin Ubar → ℝ} (hx0 : ∀ u, x0 u ∈ C) (o : ℕ) (u : Fin U) :
    greedyIter F C x0 o u ∈ C := by
  induction o generalizing u with
  | zero => simp [hx0 u]
  | succ o ih =>
    rw [greedyIter_succ]
    exact greedySweep_mem F ih u

/-- The objective sequence `o ↦ F (greedyIter F C x0 o)` generated by the block-coordinate greedy
algorithm is monotonically nondecreasing. -/
theorem monotone_greedyIter_obj {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x0 : Fin U → Fin Ubar → ℝ} (hx0 : ∀ u, x0 u ∈ C) :
    Monotone fun o ↦ F (greedyIter F C x0 o) := by
  apply monotone_nat_of_le_succ
  intro o
  rw [greedyIter_succ]
  exact self_le_greedySweep F (greedyIter_mem F hx0 o)

private lemma greedyIter_eq_of_greedySweep_eq_self {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x0 : Fin U → Fin Ubar → ℝ) {O : ℕ}
    (hfix : greedySweep F C (greedyIter F C x0 O) = greedyIter F C x0 O) :
    ∀ o ≥ O, greedyIter F C x0 o = greedyIter F C x0 O := by
  intro o ho
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ho
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, greedyIter_succ, ih (Nat.le_add_right O k), hfix]

/-- Finite-step convergence of the block-coordinate greedy algorithm: from any feasible initial
point `x0`, the iterate sequence stabilizes in at most `C.card ^ U` outer sweeps at a
block-coordinate optimal solution. -/
theorem exists_greedyIter_converges {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) {C : Finset (Fin Ubar → ℝ)}
    {x0 : Fin U → Fin Ubar → ℝ} (hx0 : ∀ u, x0 u ∈ C) :
    ∃ O ≤ C.card ^ U,
      (∀ o ≥ O, greedyIter F C x0 o = greedyIter F C x0 O) ∧
      (∀ u : Fin U, ∀ v ∈ C,
        F (Function.update (greedyIter F C x0 O) u v) ≤ F (greedyIter F C x0 O)) := by
  let S : Finset (Fin U → Fin Ubar → ℝ) := Fintype.piFinset fun _ : Fin U ↦ C
  have hScard : S.card = C.card ^ U := by
    simp [S, Fintype.card_piFinset]
  have hex : ∃ O ≤ S.card, greedySweep F C (greedyIter F C x0 O) = greedyIter F C x0 O := by
    by_contra hno
    push Not at hno
    have hstep : ∀ k ≤ S.card,
        F (greedyIter F C x0 k) < F (greedyIter F C x0 (k + 1)) := by
      intro k hk
      rw [greedyIter_succ]
      exact lt_greedySweep_of_ne F (greedyIter_mem F hx0 k) (hno k hk)
    have hlt : ∀ a b, a < b → b ≤ S.card + 1 →
        F (greedyIter F C x0 a) < F (greedyIter F C x0 b) := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hab'
        · exact hstep a (Nat.succ_le_succ_iff.mp hb)
        · exact (ih hab' (Nat.le_of_succ_le hb)).trans
            (hstep b (Nat.succ_le_succ_iff.mp hb))
    let f : Fin (S.card + 1) → (Fin U → Fin Ubar → ℝ) :=
      fun i ↦ greedyIter F C x0 i.1
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hne' : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
      dsimp only [f] at hij
      rcases lt_or_gt_of_ne hne' with h1 | h2
      · have := hlt i.1 j.1 h1 (Nat.le_of_lt j.isLt)
        rw [hij] at this
        exact lt_irrefl _ this
      · have := hlt j.1 i.1 h2 (Nat.le_of_lt i.isLt)
        rw [hij] at this
        exact lt_irrefl _ this
    have hf_sub : Finset.univ.image f ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
      exact Fintype.mem_piFinset.mpr fun u ↦ greedyIter_mem F hx0 i.1 u
    have hle := Finset.card_le_card hf_sub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨O, hO, hfix⟩ := hex
  rw [hScard] at hO
  exact ⟨O, hO, greedyIter_eq_of_greedySweep_eq_self F C x0 hfix,
    (greedySweep_eq_self_iff F (greedyIter_mem F hx0 O)).mp hfix⟩

/-! ### Benchmark Schemes and Architectural Comparisons -/

private lemma widebandGroupAdmittance_narrowband_eq {G Mbar : ℕ}
    (omega1 omega2 : ℝ) (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandGroupAdmittance 0 1 0 0 omega1 Bc =
      widebandGroupAdmittance 0 1 0 0 omega2 Bc := by
  rw [widebandGroupAdmittance_def, widebandGroupAdmittance_def]
  congr 1; funext g; congr 1
  rw [widebandGroupSusceptanceBlock_def, widebandGroupSusceptanceBlock_def]
  congr 1; ext m m'
  simp

private lemma widebandForestAdmittance_narrowband_eq {G Mbar : ℕ}
    (omega1 omega2 : ℝ) (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandForestAdmittance 0 1 0 0 omega1 Bc =
      widebandForestAdmittance 0 1 0 0 omega2 Bc := by
  rw [widebandForestAdmittance_def, widebandForestAdmittance_def]
  congr 1; funext g; congr 1
  rw [widebandForestSusceptanceBlock_def, widebandForestSusceptanceBlock_def]
  congr 1; ext m m'
  simp

/-- Narrowband coincidence for group-connected BD-RIS: when `alpha1 = 0`, `beta1 = 1`,
`alpha2 = 0`, `beta2 = 0`, the wideband subcarrier channel coincides with `freqIndepChannel`. -/
theorem widebandGroup_narrowband_eq_freqIndepChannel {N G Mbar : ℕ}
    (Y0 : ℂ) (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin Mbar × Fin G → ℂ)
    (omega : Fin N → ℝ) (omegac : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) (n : Fin N) :
    admittanceSisoChannel Y0 (yRT n) (yRI n)
      (widebandGroupAdmittance 0 1 0 0 (omega n) Bc) (yIT n) =
    freqIndepChannel Y0 yRT yRI yIT
      (widebandGroupAdmittance 0 1 0 0 omegac Bc) n := by
  rw [freqIndepChannel_apply, widebandGroupAdmittance_narrowband_eq (omega n) omegac Bc]

/-- Narrowband coincidence for forest-connected BD-RIS: when `alpha1 = 0`, `beta1 = 1`,
`alpha2 = 0`, `beta2 = 0`, the wideband subcarrier channel coincides with `freqIndepChannel`. -/
theorem widebandForest_narrowband_eq_freqIndepChannel {N G Mbar : ℕ}
    (Y0 : ℂ) (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin Mbar × Fin G → ℂ)
    (omega : Fin N → ℝ) (omegac : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) (n : Fin N) :
    admittanceSisoChannel Y0 (yRT n) (yRI n)
      (widebandForestAdmittance 0 1 0 0 (omega n) Bc) (yIT n) =
    freqIndepChannel Y0 yRT yRI yIT
      (widebandForestAdmittance 0 1 0 0 omegac Bc) n := by
  rw [freqIndepChannel_apply, widebandForestAdmittance_narrowband_eq (omega n) omegac Bc]

/-- Any frequency-independent group-connected susceptance and power pair `(BcSharp, pSharp)`
satisfies the wideband joint feasibility constraints when evaluated on the true wideband
admittance matrices. -/
theorem freqIndep_mem_widebandGroupFeasible {N G Mbar : ℕ}
    (Bmin Bmax P : ℝ) (BcSharp : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ)
    (pSharp : Fin N → ℝ)
    (hBc : ∀ g, IsGroupConnectedSusceptance Bmin Bmax (BcSharp g))
    (hp_nonneg : ∀ n, 0 ≤ pSharp n) (hp_sum : ∑ n, pSharp n ≤ P) :
    (∀ g, IsGroupConnectedSusceptance Bmin Bmax (BcSharp g)) ∧
      (∀ n, 0 ≤ pSharp n) ∧ ∑ n, pSharp n ≤ P :=
  ⟨hBc, hp_nonneg, hp_sum⟩

/-- Wideband optimal-rate dominance over any frequency-independent group-connected design
`(BcSharp, pSharp)` evaluated on the true wideband channels. -/
theorem averageRate_freqIndep_le_widebandGroup_opt {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 Bmin Bmax P sigmaSq : ℝ)
    (omega : Fin N → ℝ) (Y0 : ℂ) (yRT : Fin N → ℂ)
    (yRI yIT : Fin N → Fin Mbar × Fin G → ℂ)
    (BcSharp BcOpt : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ)
    (pSharp pOpt : Fin N → ℝ)
    (hBcSharp : ∀ g, IsGroupConnectedSusceptance Bmin Bmax (BcSharp g))
    (hpSharp_nonneg : ∀ n, 0 ≤ pSharp n) (hpSharp_sum : ∑ n, pSharp n ≤ P)
    (hOpt : ∀ Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ,
      (∀ g, IsGroupConnectedSusceptance Bmin Bmax (Bc g)) →
      ∀ p : Fin N → ℝ, (∀ n, 0 ≤ p n) → ∑ n, p n ≤ P →
      averageRate sigmaSq p (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
        (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 (omega n) Bc) (yIT n)) ≤
      averageRate sigmaSq pOpt (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
        (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 (omega n) BcOpt) (yIT n))) :
    averageRate sigmaSq pSharp (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
      (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 (omega n) BcSharp) (yIT n)) ≤
    averageRate sigmaSq pOpt (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
      (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 (omega n) BcOpt) (yIT n)) :=
  hOpt BcSharp hBcSharp pSharp hpSharp_nonneg hpSharp_sum

/-- Discrete wideband optimal-rate dominance over any frequency-independent discrete
group-connected design `(BcSharp, pSharp)` evaluated on the true wideband channels. -/
theorem averageRate_freqIndep_le_widebandGroupDiscrete_opt {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 Bmax P sigmaSq : ℝ) (Bmin : ℝ) (b : ℕ)
    (omega : Fin N → ℝ) (Y0 : ℂ) (yRT : Fin N → ℂ)
    (yRI yIT : Fin N → Fin Mbar × Fin G → ℂ)
    (BcSharp BcOpt : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ)
    (pSharp pOpt : Fin N → ℝ)
    (hBcSharp_symm : ∀ g, (BcSharp g).IsSymm)
    (hBcSharp_code : ∀ g m m', BcSharp g m m' ∈ discreteCodebook Bmin Bmax b)
    (hpSharp_nonneg : ∀ n, 0 ≤ pSharp n) (hpSharp_sum : ∑ n, pSharp n ≤ P)
    (hOpt : ∀ Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ,
      (∀ g, (Bc g).IsSymm) →
      (∀ g m m', Bc g m m' ∈ discreteCodebook Bmin Bmax b) →
      ∀ p : Fin N → ℝ, (∀ n, 0 ≤ p n) → ∑ n, p n ≤ P →
      averageRate sigmaSq p (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
        (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 (omega n) Bc) (yIT n)) ≤
      averageRate sigmaSq pOpt (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
        (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 (omega n) BcOpt) (yIT n))) :
    averageRate sigmaSq pSharp (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
      (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 (omega n) BcSharp) (yIT n)) ≤
    averageRate sigmaSq pOpt (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
      (widebandGroupAdmittance alpha1 beta1 alpha2 beta2 (omega n) BcOpt) (yIT n)) :=
  hOpt BcSharp hBcSharp_symm hBcSharp_code pSharp hpSharp_nonneg hpSharp_sum

/-- When the frequency intercept vanishes (`alpha2 = 0`, `beta2 = 0`), any forest-connected
susceptance family yields the exact same wideband admittance matrix under
`widebandForestAdmittance` and `widebandGroupAdmittance`. -/
theorem widebandForestAdmittance_eq_group_of_zero_intercept {G Mbar : ℕ}
    (alpha1 beta1 Bmin Bmax omega : ℝ) (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ)
    (hBc : ∀ g, IsForestConnectedSusceptance Bmin Bmax (Bc g)) :
    widebandForestAdmittance alpha1 beta1 0 0 omega Bc =
      widebandGroupAdmittance alpha1 beta1 0 0 omega Bc := by
  rw [widebandForestAdmittance_def, widebandGroupAdmittance_def]
  congr 1; funext g; congr 1
  rw [widebandForestSusceptanceBlock_def, widebandGroupSusceptanceBlock_def]
  congr 1; congr 1; ext m m'
  simp only [widebandForestComponent_def, widebandGroupComponent_def, Matrix.of_apply,
    linearSusceptance_apply]
  split_ifs with hdist
  · have hzero : Bc g m m' = 0 :=
      ((isForestConnectedSusceptance_iff Bmin Bmax _).mp (hBc g)).2.1 m m' hdist
    rw [hzero]
    ring
  · ring

/-- Architectural dominance of group-connected over forest-connected wideband BD-RIS when
`0 ∈ Set.Icc Bmin Bmax` and the susceptance frequency intercept vanishes (`alpha2 = 0`,
`beta2 = 0`). -/
theorem averageRate_forest_le_group_opt {N G Mbar : ℕ}
    (alpha1 beta1 Bmin Bmax P sigmaSq : ℝ) (h0 : 0 ∈ Set.Icc Bmin Bmax)
    (omega : Fin N → ℝ) (Y0 : ℂ) (yRT : Fin N → ℂ)
    (yRI yIT : Fin N → Fin Mbar × Fin G → ℂ)
    (BcForest BcGroupOpt : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ)
    (pForest pGroupOpt : Fin N → ℝ)
    (hBcForest : ∀ g, IsForestConnectedSusceptance Bmin Bmax (BcForest g))
    (hpForest_nonneg : ∀ n, 0 ≤ pForest n) (hpForest_sum : ∑ n, pForest n ≤ P)
    (hGroupOpt : ∀ Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ,
      (∀ g, IsGroupConnectedSusceptance Bmin Bmax (Bc g)) →
      ∀ p : Fin N → ℝ, (∀ n, 0 ≤ p n) → ∑ n, p n ≤ P →
      averageRate sigmaSq p (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
        (widebandGroupAdmittance alpha1 beta1 0 0 (omega n) Bc) (yIT n)) ≤
      averageRate sigmaSq pGroupOpt (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
        (widebandGroupAdmittance alpha1 beta1 0 0 (omega n) BcGroupOpt) (yIT n))) :
    averageRate sigmaSq pForest (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
      (widebandForestAdmittance alpha1 beta1 0 0 (omega n) BcForest) (yIT n)) ≤
    averageRate sigmaSq pGroupOpt (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
      (widebandGroupAdmittance alpha1 beta1 0 0 (omega n) BcGroupOpt) (yIT n)) := by
  have hchan :
      (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
        (widebandForestAdmittance alpha1 beta1 0 0 (omega n) BcForest) (yIT n)) =
      (fun n ↦ admittanceSisoChannel Y0 (yRT n) (yRI n)
        (widebandGroupAdmittance alpha1 beta1 0 0 (omega n) BcForest) (yIT n)) := by
    funext n
    rw [widebandForestAdmittance_eq_group_of_zero_intercept alpha1 beta1 Bmin Bmax (omega n)
      BcForest hBcForest]
  rw [hchan]
  exact hGroupOpt BcForest (fun g ↦ (hBcForest g).isGroupConnectedSusceptance h0)
    pForest hpForest_nonneg hpForest_sum

/-- Predicate that a group-level susceptance component matrix `Bbar` represents a conventional
diagonal RIS architecture (zero off-diagonal entries, diagonal entries in `[Bmin, Bmax]`). -/
def IsConventionalSusceptance {Mbar : ℕ} (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) : Prop :=
  (∀ m m' : Fin Mbar, m ≠ m' → Bbar m m' = 0) ∧
    ∀ m : Fin Mbar, Bbar m m ∈ Set.Icc Bmin Bmax

theorem isConventionalSusceptance_def {Mbar : ℕ} (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    IsConventionalSusceptance Bmin Bmax Bbar =
      ((∀ m m' : Fin Mbar, m ≠ m' → Bbar m m' = 0) ∧
        ∀ m : Fin Mbar, Bbar m m ∈ Set.Icc Bmin Bmax) := by rfl

@[simp]
theorem isConventionalSusceptance_iff {Mbar : ℕ} (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    IsConventionalSusceptance Bmin Bmax Bbar ↔
      (∀ m m' : Fin Mbar, m ≠ m' → Bbar m m' = 0) ∧
        ∀ m : Fin Mbar, Bbar m m ∈ Set.Icc Bmin Bmax := by rfl

/-- Every conventional diagonal RIS susceptance matrix is a forest-connected susceptance matrix
whenever `0 ∈ Set.Icc Bmin Bmax` (and hence also group-connected). -/
theorem IsConventionalSusceptance.isForestConnectedSusceptance {Mbar : ℕ}
    {Bmin Bmax : ℝ} {Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ}
    (hC : IsConventionalSusceptance Bmin Bmax Bbar) (h0 : 0 ∈ Set.Icc Bmin Bmax) :
    IsForestConnectedSusceptance Bmin Bmax Bbar := by
  rw [isConventionalSusceptance_iff] at hC
  rw [isForestConnectedSusceptance_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext m m'
    by_cases h : m = m'
    · subst h; rfl
    · simp [Matrix.transpose_apply, hC.1 m' m (Ne.symm h), hC.1 m m' h]
  · intro m m' hdist
    apply hC.1 m m'
    intro heq
    subst heq
    simp at hdist
  · intro m m' _
    by_cases h : m = m'
    · subst h; exact hC.2 m
    · rw [hC.1 m m' h]; exact h0

/-- Resolution-bit monotonicity for discrete group-connected optimization: any global discrete
maximizer at resolution `b ≥ 1` achieves sum channel gain at least that of any `1`-bit discrete
feasible configuration. -/
theorem groupContinuousObj_discrete_one_le_of_isMax {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (Bmin Bmax : ℝ) {b : ℕ} (hb : 1 ≤ b)
    (bc1 bcOpt : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ)
    (hbc1 : ∀ g l, bc1 g l ∈ discreteCodebook Bmin Bmax 1)
    (hOpt : ∀ bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ,
      (∀ g l, bc g l ∈ discreteCodebook Bmin Bmax b) →
      groupContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bc ≤
        groupContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bcOpt) :
    groupContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bc1 ≤
      groupContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bcOpt :=
  hOpt bc1 fun g l ↦ discreteCodebook_one_subset hb (hbc1 g l)

/-- Resolution-bit monotonicity for discrete forest-connected optimization: any global discrete
maximizer at resolution `b ≥ 1` achieves sum channel gain at least that of any `1`-bit discrete
feasible configuration. -/
theorem forestContinuousObj_discrete_one_le_of_isMax {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (Bmin Bmax : ℝ) {b : ℕ} (hb : 1 ≤ b)
    (bc1 bcOpt : Fin G → Fin (2 * Mbar - 1) → ℝ)
    (hbc1 : ∀ g l, bc1 g l ∈ discreteCodebook Bmin Bmax 1)
    (hOpt : ∀ bc : Fin G → Fin (2 * Mbar - 1) → ℝ,
      (∀ g l, bc g l ∈ discreteCodebook Bmin Bmax b) →
      forestContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bc ≤
        forestContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bcOpt) :
    forestContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bc1 ≤
      forestContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bcOpt :=
  hOpt bc1 fun g l ↦ discreteCodebook_one_subset hb (hbc1 g l)

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

private lemma smul_inv_mul_smul {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0) {M : Matrix n n ℂ} (hM : IsUnit M.det) (N : Matrix n n ℂ) :
    (c • M)⁻¹ * (c • N) = M⁻¹ * N := by
  have hinv : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv M hM]
  rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma isHermitian_ofReal_map_of_isSymm {n : Type*}
    {B : Matrix n n ℝ} (hB : B.IsSymm) :
    (B.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal]
  exact congr_arg Complex.ofReal (congr_fun (congr_fun hB i) j)

private lemma cayley_neg_eq_inv_mul_real {n : Type*} [Fintype n] [DecidableEq n]
    (Y0 : ℝ) (hY0 : (Y0 : ℂ) ≠ 0) {B : Matrix n n ℝ} (hB_symm : B.IsSymm) :
    scatteringOfAdmittance (Y0 : ℂ) (Complex.I • B.map Complex.ofReal) =
      Matrix.cayley (-((Y0⁻¹ • B).map Complex.ofReal)) := by
  let A : Matrix n n ℂ := (Y0⁻¹ • B).map Complex.ofReal
  have hB : Complex.I • B.map Complex.ofReal = (Y0 : ℂ) • (Complex.I • A) := by
    ext i j
    simp only [A, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv]
    calc
      Complex.I * (B i j : ℂ) = (Complex.I * (B i j : ℂ)) * ((Y0 : ℂ) * (Y0 : ℂ)⁻¹) := by
        rw [mul_inv_cancel₀ hY0, mul_one]
      _ = (Y0 : ℂ) * (Complex.I * ((Y0 : ℂ)⁻¹ * (B i j : ℂ))) := by ring
  have hadd : (Y0 : ℂ) • (1 : Matrix n n ℂ) + Complex.I • B.map Complex.ofReal =
      (Y0 : ℂ) • ((1 : Matrix n n ℂ) + Complex.I • A) := by
    rw [hB, ← smul_add]
  have hsub : (Y0 : ℂ) • (1 : Matrix n n ℂ) - Complex.I • B.map Complex.ofReal =
      (Y0 : ℂ) • ((1 : Matrix n n ℂ) - Complex.I • A) := by
    rw [hB, ← smul_sub]
  have hA_herm : A.IsHermitian :=
    isHermitian_ofReal_map_of_isSymm (hB_symm.smul Y0⁻¹)
  rw [scatteringOfAdmittance_def, hadd, hsub,
    smul_inv_mul_smul hY0 hA_herm.isUnit_det_one_add_I_smul,
    Matrix.cayley_eq_inv_mul (-A), smul_neg, sub_neg_eq_add, sub_eq_add_neg]

/-- Joint non-vacuity witness on a genuine 2-subcarrier (`N = 2`), 2-group (`G = 2`), 4-port
(`Mbar = 2`), 2-bit (`b = 2`) wideband BD-RIS SISO-OFDM system with non-trivial 2-tap multipath,
DFT-diagonalized frequency selectivity (`yRT 0 ≠ yRT 1`), distinct frequency-dependent admittance
matrices (`Y 0 ≠ Y 1`), unitary symmetric scattering matrices at every subcarrier, and a
strictly positive water-filling optimal average rate. -/
theorem exists_wideband_bdris_siso_ofdm_witness :
    ∃ (hRT_taps : Fin 2 → Matrix Unit Unit ℂ)
      (Bc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin 2 → ℝ)
      (Y0 sigmaSq P : ℝ) (pStar : Fin 2 → ℝ),
      hRT_taps 1 ≠ 0 ∧
      0 < Y0 ∧ 0 < sigmaSq ∧ 0 < P ∧ alpha1 ≠ 0 ∧
      (∀ g, IsGroupConnectedSusceptance (-1) 1 (Bc g)) ∧
      (∀ g m m', Bc g m m' ∈ discreteCodebook (-1) 1 2) ∧
      let Y : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        fun n ↦ widebandGroupAdmittance alpha1 beta1 alpha2 beta2 (omega n) Bc
      let Theta : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        fun n ↦ scatteringOfAdmittance (Y0 : ℂ) (Y n)
      let yRT : Fin 2 → ℂ := fun n ↦
        admittanceChannelRT (Y0 : ℂ)
          ((Matrix.dftMatrix 2 *
            extractCirculant (tapBlockCirculant 2 hRT_taps) () () *
            (Matrix.dftMatrix 2)ᴴ) n n) (0 : Unit → ℂ) (0 : Unit → ℂ)
      let h : Fin 2 → ℂ := fun n ↦
        admittanceSisoChannel (Y0 : ℂ) (yRT n) 0 (Y n) 0
      Y 0 ≠ Y 1 ∧
      yRT 0 ≠ yRT 1 ∧
      (∀ n, Theta n ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧ (Theta n).IsSymm) ∧
      (∀ n, 0 ≤ pStar n) ∧ ∑ n, pStar n ≤ P ∧
      0 < averageRate sigmaSq pStar h := by
  let hRT_taps : Fin 2 → Matrix Unit Unit ℂ :=
    ![Matrix.of fun _ _ ↦ (2 : ℂ), Matrix.of fun _ _ ↦ (1 : ℂ)]
  let Bc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![1, 1 / 3; 1 / 3, -1 / 3], !![-1, -1; -1, -1]]
  let omega : Fin 2 → ℝ := ![1, 2]
  let Y0 : ℝ := 1 / 50
  let sigmaSq : ℝ := 1
  let P : ℝ := 26 / 9
  let pStar : Fin 2 → ℝ := ![17 / 9, 1]
  refine ⟨hRT_taps, Bc, 1, 0, 0, 0, omega, Y0, sigmaSq, P, pStar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congr_fun (congr_fun h0 ()) ()
    simp [hRT_taps] at this
  · norm_num [Y0]
  · norm_num [sigmaSq]
  · norm_num [P]
  · norm_num
  · intro g
    rw [isGroupConnectedSusceptance_iff]
    fin_cases g
    · refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Bc]
      · intro i j; fin_cases i <;> fin_cases j <;> simp [Bc] <;> norm_num
    · refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Bc]
      · intro i j; fin_cases i <;> fin_cases j <;> simp [Bc]
  · intro g m m'
    have hmem : ∀ z : ℝ, z = -1 ∨ z = -1 / 3 ∨ z = 1 / 3 ∨ z = 1 →
        z ∈ discreteCodebook (-1) 1 2 := by
      intro z hz
      rw [mem_discreteCodebook_iff]
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨2, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num⟩
    fin_cases g <;> fin_cases m <;> fin_cases m' <;>
      apply hmem <;> simp [Bc]
  · dsimp only
    set Y : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun n ↦ widebandGroupAdmittance 1 0 0 0 (omega n) Bc
    set Theta : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun n ↦ scatteringOfAdmittance (Y0 : ℂ) (Y n)
    set yRT : Fin 2 → ℂ := fun n ↦
      admittanceChannelRT (Y0 : ℂ)
        ((Matrix.dftMatrix 2 *
          extractCirculant (tapBlockCirculant 2 hRT_taps) () () *
          (Matrix.dftMatrix 2)ᴴ) n n) (0 : Unit → ℂ) (0 : Unit → ℂ)
    set h : Fin 2 → ℂ := fun n ↦
      admittanceSisoChannel (Y0 : ℂ) (yRT n) (0 : Fin 2 × Fin 2 → ℂ) (Y n)
        (0 : Fin 2 × Fin 2 → ℂ)
    have hY_ne : Y 0 ≠ Y 1 := by
      intro heq
      have h00 := congr_fun (congr_fun heq (0, 0)) (0, 0)
      simp only [Y, widebandGroupAdmittance_def, widebandGroupSusceptanceBlock_def,
        Matrix.blockDiagonal_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        groupLaplacian_apply, Fin.sum_univ_two, widebandGroupComponent_apply,
        omega, Bc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        smul_eq_mul] at h00
      norm_num at h00
    have hc_eq : extractCirculant (tapBlockCirculant 2 hRT_taps) () () =
        (Matrix.rowCirculant (fun j : Fin 2 ↦ hRT_taps j () ()))ᵀ := by
      ext p q
      simp only [extractCirculant_apply, tapBlockCirculant_apply, Matrix.transpose_apply,
        Matrix.rowCirculant_apply, zeroPadSeq_apply_of_lt _ (p - q).isLt, Fin.eta]
    have hdiag :
        Matrix.dftMatrix 2 * extractCirculant (tapBlockCirculant 2 hRT_taps) () () *
          (Matrix.dftMatrix 2)ᴴ =
        Matrix.diagonal (Matrix.dftCirculantEigenvalue (fun j : Fin 2 ↦ hRT_taps j () ())) := by
      have hconj :=
        congr_arg Matrix.transpose
          (Matrix.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix
            (fun j : Fin 2 ↦ hRT_taps j () ()))
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.conjTranspose_transpose,
        Matrix.transpose_dftMatrix, ← Matrix.mul_assoc, ← hc_eq,
        Matrix.diagonal_transpose] at hconj
      have hdftH : (Matrix.dftMatrix 2)ᴴ = (Matrix.dftMatrix 2).map star := by
        rw [Matrix.conjTranspose, Matrix.transpose_dftMatrix]
      rwa [hdftH]
    have heig0 : Matrix.dftCirculantEigenvalue (fun j : Fin 2 ↦ hRT_taps j () ()) 0 = 3 := by
      rw [Matrix.dftCirculantEigenvalue_apply_zero, Fin.sum_univ_two]
      simp [hRT_taps]; norm_num
    have heig1 : Matrix.dftCirculantEigenvalue (fun j : Fin 2 ↦ hRT_taps j () ()) 1 = 1 := by
      rw [Matrix.dftCirculantEigenvalue_eq_eval_circulantPoly]
      simp only [Matrix.circulantPoly_def, Fin.sum_univ_two, Fin.val_zero, pow_zero,
        Fin.val_one, pow_one, Nat.cast_one, Nat.cast_ofNat, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, hRT_taps,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) / (2 : ℂ)) = -1 := by
        have harg : -2 * Real.pi * Complex.I * (1 : ℂ) / (2 : ℂ) = -(Real.pi * Complex.I) := by
          ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      rw [hexp]
      norm_num
    have hyRT0 : yRT 0 = -3 / 25 := by
      simp only [yRT, hdiag, Matrix.diagonal_apply_eq, admittanceChannelRT_def, Y0]
      rw [heig0]
      norm_num
    have hyRT1 : yRT 1 = -1 / 25 := by
      simp only [yRT, hdiag, Matrix.diagonal_apply_eq, admittanceChannelRT_def, Y0]
      rw [heig1]
      norm_num
    have hyRT_ne : yRT 0 ≠ yRT 1 := by
      rw [hyRT0, hyRT1]
      norm_num
    have hTheta_props :
        ∀ n, Theta n ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧ (Theta n).IsSymm := by
      intro n
      let B_mat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
        Matrix.blockDiagonal fun g ↦ widebandGroupSusceptanceBlock 1 0 0 0 (omega n) (Bc g)
      have hB_symm : B_mat.IsSymm := by
        ext ⟨i1, g1⟩ ⟨i2, g2⟩
        simp only [B_mat, Matrix.transpose_apply, Matrix.blockDiagonal_apply,
          widebandGroupSusceptanceBlock_def, groupLaplacian_apply, widebandGroupComponent_apply]
        by_cases hg : g1 = g2
        · subst hg
          simp only [↓reduceIte]
          by_cases hi : i1 = i2
          · subst hi; rfl
          · have hi' : i2 ≠ i1 := Ne.symm hi
            simp only [hi, hi', ↓reduceIte, neg_inj, add_left_inj, mul_eq_mul_left_iff]
            left
            fin_cases g1 <;> fin_cases i1 <;> fin_cases i2 <;> simp [Bc]
        · have hg' : g2 ≠ g1 := Ne.symm hg
          simp [hg, hg']
      have hY_eq : Y n = Complex.I • B_mat.map Complex.ofReal := by
        dsimp only [Y]
        rw [widebandGroupAdmittance_def]
        ext ⟨i1, g1⟩ ⟨i2, g2⟩
        simp only [B_mat, Matrix.blockDiagonal_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul]
        split_ifs <;> simp
      have hY0_ne : (Y0 : ℂ) ≠ 0 := by norm_num [Y0]
      let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        -((Y0⁻¹ • B_mat).map Complex.ofReal)
      have hA_herm : A.IsHermitian := by
        have hpos := isHermitian_ofReal_map_of_isSymm (hB_symm.smul Y0⁻¹)
        ext p q
        simp only [A, Matrix.conjTranspose_apply, Matrix.neg_apply, star_neg, neg_inj]
        exact congr_fun (congr_fun hpos p) q
      have hTheta_cayley : Theta n = Matrix.cayley A := by
        simp only [Theta, hY_eq]
        exact cayley_neg_eq_inv_mul_real Y0 hY0_ne hB_symm
      refine ⟨?_, ?_⟩
      · rw [hTheta_cayley]
        exact hA_herm.cayley_mem_unitaryGroup
      · have hA_symm : A.IsSymm := by
          ext p q
          simp only [A, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply,
            Matrix.smul_apply, smul_eq_mul, neg_inj, Complex.ofReal_inj, mul_eq_mul_left_iff]
          left
          exact congr_fun (congr_fun hB_symm p) q
        have h1_symm : ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + Complex.I • A).IsSymm := by
          ext p q
          simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
            smul_eq_mul]
          by_cases hpq : p = q
          · subst hpq; simp
          · have hqp : q ≠ p := Ne.symm hpq
            simp only [hpq, hqp, ↓reduceIte, zero_add, mul_eq_mul_left_iff]
            left
            exact congr_fun (congr_fun hA_symm p) q
        have h2_symm : ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - Complex.I • A).IsSymm := by
          ext p q
          simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
            smul_eq_mul]
          by_cases hpq : p = q
          · subst hpq; simp
          · have hqp : q ≠ p := Ne.symm hpq
            simp only [hpq, hqp, ↓reduceIte, zero_sub, neg_inj, mul_eq_mul_left_iff]
            left
            exact congr_fun (congr_fun hA_symm p) q
        rw [hTheta_cayley, Matrix.cayley_def, Matrix.IsSymm, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, h1_symm, h2_symm]
        exact (Matrix.cayley_eq_inv_mul A).symm.trans (Matrix.cayley_def A)
    have hp_nonneg : ∀ n, 0 ≤ pStar n := by
      intro n
      fin_cases n <;> simp [pStar]; norm_num
    have hp_sum : ∑ n, pStar n ≤ P := by
      rw [Fin.sum_univ_two]
      simp [pStar, P]
      norm_num
    have hh0 : h 0 = 3 := by
      simp only [h, admittanceSisoChannel_def, hyRT0, Y0, Matrix.mulVec_zero, dotProduct_zero]
      norm_num
    have hh1 : h 1 = 1 := by
      simp only [h, admittanceSisoChannel_def, hyRT1, Y0, Matrix.mulVec_zero, dotProduct_zero]
      norm_num
    have hrate_pos : 0 < averageRate sigmaSq pStar h := by
      rw [averageRate_def, Fin.sum_univ_two]
      simp only [pStar, sigmaSq, hh0, hh1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.norm_ofNat, norm_one]
      have hlog0 : 0 < Real.logb 2 (1 + 17 / 9 * 3 ^ 2 / 1) :=
        Real.logb_pos (by norm_num) (by norm_num)
      have hlog1 : 0 < Real.logb 2 (1 + 1 * 1 ^ 2 / 1) :=
        Real.logb_pos (by norm_num) (by norm_num)
      positivity
    exact ⟨hY_ne, hyRT_ne, hTheta_props, hp_nonneg, hp_sum, hrate_pos⟩

end Papers.arxiv_2405_07297

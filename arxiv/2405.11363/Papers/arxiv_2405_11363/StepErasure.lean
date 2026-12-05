module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Optimal recovery of
   linear operators from information of random functions", arXiv:2405.11363v1,
   https://arxiv.org/abs/2405.11363v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2405_11363.Defs

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Symmetric Step Functions and Discrete Erasure Observations

Symmetric $2N$-block partition of $[-A, A)$, real-coefficient step functions
`symStepFun` / `symStepLp`, $L_2$-multiplier norm and weighted ellipsoid membership on step
functions, and the discrete erasure random $L_2$ observation `erasureRandomL2Fun` on
`Fin (2 * N + 1)` (`\eqref{ver}`, Section 2, lines 112–156 of
`main.tex`).

## Main declarations

* **Symmetric $2N$-block partition**: `Papers.arxiv_2405_11363.symBlock`,
  `Papers.arxiv_2405_11363.symBlock_def`, `Papers.arxiv_2405_11363.symBlock_even`,
  `Papers.arxiv_2405_11363.symBlock_odd`, `Papers.arxiv_2405_11363.measurableSet_symBlock`,
  `Papers.arxiv_2405_11363.symBlock_subset_Icc`, `Papers.arxiv_2405_11363.volume_symBlock`,
  `Papers.arxiv_2405_11363.volume_symBlock_ne_top`,
  `Papers.arxiv_2405_11363.symBlock_pairwiseDisjoint`,
  `Papers.arxiv_2405_11363.iUnion_symBlock_eq_Ico`,
  `Papers.arxiv_2405_11363.integral_Icc_eq_sum_symBlock`,
  `Papers.arxiv_2405_11363.symBlockMidpoint`, `Papers.arxiv_2405_11363.symBlockMidpoint_def`,
  `Papers.arxiv_2405_11363.symBlockMidpoint_mem_symBlock`,
  `Papers.arxiv_2405_11363.abs_symBlockMidpoint`,
  `Papers.arxiv_2405_11363.abs_symBlockMidpoint_mono`,
  `Papers.arxiv_2405_11363.abs_sub_symBlockMidpoint_lt`, `Papers.arxiv_2405_11363.symBlockNu`,
  `Papers.arxiv_2405_11363.symBlockNu_def`, `Papers.arxiv_2405_11363.symBlockNu_nonneg`,
  `Papers.arxiv_2405_11363.symBlockNu_pos`, `Papers.arxiv_2405_11363.symBlockMuSq`,
  `Papers.arxiv_2405_11363.symBlockMuSq_def`, `Papers.arxiv_2405_11363.symBlockMuSq_nonneg`.
* **Symmetric step functions**: `Papers.arxiv_2405_11363.symStepFun`,
  `Papers.arxiv_2405_11363.symStepFun_def`, `Papers.arxiv_2405_11363.symStepFun_apply_of_mem`,
  `Papers.arxiv_2405_11363.symStepFun_apply_of_notMem`, `Papers.arxiv_2405_11363.symStepFun_add`,
  `Papers.arxiv_2405_11363.symStepFun_neg`, `Papers.arxiv_2405_11363.symStepFun_sub`,
  `Papers.arxiv_2405_11363.memLp_symStepFun`, `Papers.arxiv_2405_11363.symStepLp`,
  `Papers.arxiv_2405_11363.symStepLp_def`, `Papers.arxiv_2405_11363.coeFn_symStepLp`,
  `Papers.arxiv_2405_11363.symStepLp_add`, `Papers.arxiv_2405_11363.symStepLp_neg`,
  `Papers.arxiv_2405_11363.symStepLp_sub`, `Papers.arxiv_2405_11363.norm_sq_symStepFun_eq`,
  `Papers.arxiv_2405_11363.memLp_mul_symStepLp`,
  `Papers.arxiv_2405_11363.norm_sq_mulOp_symStepLp`,
  `Papers.arxiv_2405_11363.mem_weightedL2Ellipsoid_symStepLp_iff`,
  `Papers.arxiv_2405_11363.symStepLp_sign_mem_ellipsoid`.
* **Discrete erasure observation**: `Papers.arxiv_2405_11363.erasureCumProb`,
  `Papers.arxiv_2405_11363.erasureCumProb_zero`, `Papers.arxiv_2405_11363.erasureCumProb_succ`,
  `Papers.arxiv_2405_11363.erasureCumProb_top`,
  `Papers.arxiv_2405_11363.erasureCumProb_mono_step`,
  `Papers.arxiv_2405_11363.erasureCumProb_lt_one`,
  `Papers.arxiv_2405_11363.erasurePMF_sum_eq_one`, `Papers.arxiv_2405_11363.erasurePMF`,
  `Papers.arxiv_2405_11363.erasurePMF_apply`, `Papers.arxiv_2405_11363.sum_erasure_prob_le`,
  `Papers.arxiv_2405_11363.erasureRandomL2Fun`,
  `Papers.arxiv_2405_11363.erasureRandomL2Fun_def`,
  `Papers.arxiv_2405_11363.erasureRandomL2Fun_eval`,
  `Papers.arxiv_2405_11363.erasureRandomL2Fun_toLp`,
  `Papers.arxiv_2405_11363.erasureRandomL2Fun_mean`,
  `Papers.arxiv_2405_11363.erasureRandomL2Fun_var_of_mem`,
  `Papers.arxiv_2405_11363.erasureRandomL2Fun_var_of_notMem`,
  `Papers.arxiv_2405_11363.erasureRandomL2Fun_mem_admissible`.

## Source correspondence

Read against `main.tex` (Section 2, lines 112–156, 206–207,
225–226, 272):

* Symmetric partition & step functions $x_a$ (lines 112–129): `symBlock`, `symStepFun`,
  `symStepLp`, `mem_weightedL2Ellipsoid_symStepLp_iff`, `symStepLp_sign_mem_ellipsoid`.
* Block weights $\mu_j, \nu_j$ (lines 206–207, 225–226) and partition midpoints $t_j$ (line 272):
  `symBlockMuSq`, `symBlockNu`, `symBlockMidpoint`.
* Erasure probabilities $p_j$ & random observation $\eta(x)$ (lines 122–156):
  `erasureCumProb`, `erasurePMF`, `sum_erasure_prob_le`, `erasureRandomL2Fun`,
  `erasureRandomL2Fun_mean`, `erasureRandomL2Fun_var_of_mem`,
  `erasureRandomL2Fun_mem_admissible`.

-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2405_11363

attribute [local instance] RandomL2Fun.instMeas RandomL2Fun.instProb

section Helpers

private theorem continuous_nonneg_of_ae_pos {ν : ℝ → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (t : ℝ) : 0 ≤ ν t := by
  by_contra hlt; push Not at hlt
  exact ((isOpen_lt hν_cont continuous_const).measure_pos volume ⟨t, hlt⟩).ne'
    (measure_mono_null (fun s (hs : ν s < 0) ↦ not_lt.mpr hs.le) (ae_iff.mp hν_pos))

private theorem volume_Ico_ne_top (a b : ℝ) : volume (Set.Ico a b) ≠ ⊤ := by
  rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

private theorem indicator_Ico_const_memLp (a b : ℝ) (c : ℂ) :
    MemLp ((Set.Ico a b).indicator (fun _ : ℝ ↦ c)) 2 volume := by
  have hint := (integrableOn_const (C := c) (hs := volume_Ico_ne_top a b)).integrable_indicator
    measurableSet_Ico
  have h1 := (integrableOn_const (C := ‖c‖ ^ 2)
    (hs := volume_Ico_ne_top a b)).integrable_indicator measurableSet_Ico
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr (h1.congr (.of_forall ?_))
  intro t; by_cases ht : t ∈ Set.Ico a b <;> simp [ht]

end Helpers

section SymStepPartition

/-- The `k`-th interval of the symmetrical `2 * N`-block partition of `[-A, A)`:
even `k = 2 * j` covers `[j * (A / N), (j + 1) * (A / N))` and odd `k = 2 * j + 1` covers
`[-(j + 1) * (A / N), -j * (A / N))`. -/
def symBlock (A : ℝ) (N : ℕ) (k : Fin (2 * N)) : Set ℝ :=
  if k.1 % 2 = 0 then
    Set.Ico (((k.1 / 2 : ℕ) : ℝ) * (A / N)) ((((k.1 / 2 : ℕ) : ℝ) + 1) * (A / N))
  else
    Set.Ico (-((((k.1 / 2 : ℕ) : ℝ) + 1) * (A / N))) (-(((k.1 / 2 : ℕ) : ℝ) * (A / N)))

/-- Definitional unfolding of `symBlock`. -/
theorem symBlock_def (A : ℝ) (N : ℕ) (k : Fin (2 * N)) :
    symBlock A N k = if k.1 % 2 = 0 then
      Set.Ico (((k.1 / 2 : ℕ) : ℝ) * (A / N)) ((((k.1 / 2 : ℕ) : ℝ) + 1) * (A / N))
    else
      Set.Ico (-((((k.1 / 2 : ℕ) : ℝ) + 1) * (A / N))) (-(((k.1 / 2 : ℕ) : ℝ) * (A / N))) := rfl

/-- Evaluation of `symBlock` on even indices `k.1 % 2 = 0`. -/
theorem symBlock_even (A : ℝ) (N : ℕ) {k : Fin (2 * N)} (hk : k.1 % 2 = 0) :
    symBlock A N k = Set.Ico (((k.1 / 2 : ℕ) : ℝ) * (A / N))
      ((((k.1 / 2 : ℕ) : ℝ) + 1) * (A / N)) := by simp [symBlock_def, hk]

/-- Evaluation of `symBlock` on odd indices `k.1 % 2 ≠ 0`. -/
theorem symBlock_odd (A : ℝ) (N : ℕ) {k : Fin (2 * N)} (hk : k.1 % 2 ≠ 0) :
    symBlock A N k = Set.Ico (-((((k.1 / 2 : ℕ) : ℝ) + 1) * (A / N)))
      (-(((k.1 / 2 : ℕ) : ℝ) * (A / N))) := by simp [symBlock_def, hk]

/-- Every `symBlock A N k` is a measurable set. -/
theorem measurableSet_symBlock (A : ℝ) (N : ℕ) (k : Fin (2 * N)) :
    MeasurableSet (symBlock A N k) := by rw [symBlock_def]; split_ifs <;> exact measurableSet_Ico

private theorem symBlock_eq_empty_of_nonpos {A : ℝ} (hA : A ≤ 0) (N : ℕ) (k : Fin (2 * N)) :
    symBlock A N k = ∅ := by
  have hstep : A / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg hA (Nat.cast_nonneg N)
  rw [symBlock_def]; split_ifs <;> exact Set.Ico_eq_empty_of_le (by nlinarith)

/-- Every `symBlock A N k` is contained in `Set.Icc (-A) A`. -/
theorem symBlock_subset_Icc (A : ℝ) (N : ℕ) (k : Fin (2 * N)) :
    symBlock A N k ⊆ Set.Icc (-A) A := by
  by_cases hA : A ≤ 0
  · rw [symBlock_eq_empty_of_nonpos hA]; exact Set.empty_subset _
  · push Not at hA
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
    have hstep : 0 ≤ A / N := div_nonneg hA.le (Nat.cast_nonneg N)
    have hmul_le : (((k.1 / 2 : ℕ) : ℝ) + 1) * (A / N) ≤ A :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_lt_of_lt_mul k.2) hstep).trans_eq
        (mul_div_cancel₀ A (Nat.cast_ne_zero.mpr hN.ne'))
    have hj : 0 ≤ ((k.1 / 2 : ℕ) : ℝ) * (A / N) := mul_nonneg (Nat.cast_nonneg _) hstep
    intro t ht; rw [symBlock_def] at ht; split_ifs at ht
    · exact ⟨by linarith [ht.1], ht.2.le.trans hmul_le⟩
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Lebesgue measure of `symBlock A N k` is `ENNReal.ofReal (A / N)`. -/
theorem volume_symBlock (A : ℝ) (N : ℕ) (k : Fin (2 * N)) :
    volume (symBlock A N k) = ENNReal.ofReal (A / N) := by
  rw [symBlock_def]; split_ifs <;> · rw [Real.volume_Ico]; congr 1; ring

/-- Every `symBlock A N k` has finite Lebesgue measure. -/
theorem volume_symBlock_ne_top (A : ℝ) (N : ℕ) (k : Fin (2 * N)) :
    volume (symBlock A N k) ≠ ⊤ := by rw [volume_symBlock]; exact ENNReal.ofReal_ne_top

/-- The blocks `symBlock A N k` are pairwise disjoint. -/
theorem symBlock_pairwiseDisjoint (A : ℝ) (N : ℕ) :
    Pairwise (fun k₁ k₂ : Fin (2 * N) ↦ Disjoint (symBlock A N k₁) (symBlock A N k₂)) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]; intro t ht₁ ht₂
  by_cases hA : A ≤ 0
  · rw [symBlock_eq_empty_of_nonpos hA] at ht₁; exact ht₁
  · push Not at hA
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k₁
    have hstep : 0 < A / N := div_pos hA (Nat.cast_pos.mpr hN); rw [symBlock_def] at ht₁ ht₂
    have h0₁ : 0 ≤ ((k₁.1 / 2 : ℕ) : ℝ) * (A / N) := mul_nonneg (Nat.cast_nonneg _) hstep.le
    have h0₂ : 0 ≤ ((k₂.1 / 2 : ℕ) : ℝ) * (A / N) := mul_nonneg (Nat.cast_nonneg _) hstep.le
    have hmul : ∀ a b : ℕ, a < b → ((a : ℝ) + 1) * (A / N) ≤ (b : ℝ) * (A / N) :=
      fun a b hab ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hstep.le
    by_cases h₁ : k₁.1 % 2 = 0 <;> by_cases h₂ : k₂.1 % 2 = 0
    · simp only [h₁, h₂, ↓reduceIte] at ht₁ ht₂
      rcases lt_or_gt_of_ne (fun heq : k₁.1 / 2 = k₂.1 / 2 ↦ hne (Fin.ext (by omega))) with h | h
      · linarith [ht₁.2, ht₂.1, hmul _ _ h]
      · linarith [ht₂.2, ht₁.1, hmul _ _ h]
    · simp only [h₁, h₂, ↓reduceIte] at ht₁ ht₂; linarith [ht₁.1, ht₂.2]
    · simp only [h₁, h₂, ↓reduceIte] at ht₁ ht₂; linarith [ht₁.2, ht₂.1]
    · simp only [h₁, h₂, ↓reduceIte] at ht₁ ht₂
      rcases lt_or_gt_of_ne (fun heq : k₁.1 / 2 = k₂.1 / 2 ↦ hne (Fin.ext (by omega))) with h | h
      · linarith [ht₁.1, ht₂.2, hmul _ _ h]
      · linarith [ht₂.1, ht₁.2, hmul _ _ h]

/-- The union of `symBlock A N k` over `k : Fin (2 * N)` equals `Set.Ico (-A) A` for `A > 0`
and `N > 0`. -/
theorem iUnion_symBlock_eq_Ico {A : ℝ} {N : ℕ} (hA : 0 < A) (hN : 0 < N) :
    (⋃ k : Fin (2 * N), symBlock A N k) = Set.Ico (-A) A := by
  have hstep : 0 < A / N := div_pos hA (Nat.cast_pos.mpr hN)
  have hN_mul : (N : ℝ) * (A / N) = A := mul_div_cancel₀ A (Nat.cast_ne_zero.mpr hN.ne')
  ext t; simp only [Set.mem_iUnion, Set.mem_Ico]; constructor
  · rintro ⟨k, hk⟩; refine ⟨(symBlock_subset_Icc A N k hk).1, ?_⟩; rw [symBlock_def] at hk
    have hmul_le : (((k.1 / 2 : ℕ) : ℝ) + 1) * (A / N) ≤ A := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.div_lt_of_lt_mul k.2) hstep.le).trans_eq hN_mul
    split_ifs at hk
    · exact hk.2.trans_le hmul_le
    · linarith [hk.2, mul_nonneg (Nat.cast_nonneg (k.1 / 2)) hstep.le]
  · rintro ⟨ht_ge, ht_lt⟩; rcases le_or_gt 0 t with ht0 | ht0
    · let j : ℕ := Nat.floor (t / (A / N))
      have hj_lt : j < N := Nat.cast_lt.mp ((Nat.floor_le (div_nonneg ht0 hstep.le)).trans_lt
        ((div_lt_iff₀ hstep).mpr (ht_lt.trans_eq hN_mul.symm)))
      refine ⟨⟨2 * j, by omega⟩, ?_⟩
      rw [symBlock_even _ _ (by simp), Set.mem_Ico,
        show (⟨2 * j, by omega⟩ : Fin (2 * N)).1 / 2 = j by simp]
      exact ⟨(le_div_iff₀ hstep).mp (Nat.floor_le (div_nonneg ht0 hstep.le)),
        (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one _)⟩
    · have hnt_pos : 0 < -t / (A / N) := div_pos (neg_pos.mpr ht0) hstep
      have hnt_le : -t / (A / N) ≤ N := by rw [div_le_iff₀ hstep]; linarith
      let m : ℕ := Nat.ceil (-t / (A / N))
      have hm_pos : 0 < m := Nat.ceil_pos.mpr hnt_pos
      have hm_le : m ≤ N := Nat.ceil_le.mpr hnt_le
      let j : ℕ := m - 1; refine ⟨⟨2 * j + 1, by omega⟩, ?_⟩
      rw [symBlock_odd _ _ (by simp), Set.mem_Ico,
        show (⟨2 * j + 1, by omega⟩ : Fin (2 * N)).1 / 2 = j by simp; omega]
      have hj_lt_m : (j : ℝ) < -t / (A / N) := by rw [← Nat.lt_ceil]; omega
      have h_le_m : -t / (A / N) ≤ (j : ℝ) + 1 := by
        have hm_cast : (m : ℝ) = (j : ℝ) + 1 := by exact_mod_cast show m = j + 1 by omega
        rw [← hm_cast]; exact Nat.le_ceil _
      exact ⟨by linarith [(div_le_iff₀ hstep).mp h_le_m],
        by linarith [(lt_div_iff₀ hstep).mp hj_lt_m]⟩

/-- Splitting an integral over `Set.Icc (-A) A` as a finite sum over `symBlock A N k`. -/
theorem integral_Icc_eq_sum_symBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ} {N : ℕ} (hA : 0 < A) (hN : 0 < N) {g : ℝ → E}
    (hg : IntegrableOn g (Set.Icc (-A) A) volume) :
    ∫ t in Set.Icc (-A) A, g t = ∑ k : Fin (2 * N), ∫ t in symBlock A N k, g t := by
  rw [Measure.restrict_congr_set (Ico_ae_eq_Icc (a := -A) (b := A)).symm,
    ← iUnion_symBlock_eq_Ico hA hN,
    ← integral_indicator (MeasurableSet.iUnion (measurableSet_symBlock A N))]
  have hind : (⋃ k : Fin (2 * N), symBlock A N k).indicator g =
      fun t ↦ ∑ k : Fin (2 * N), (symBlock A N k).indicator g t := by
    ext t; by_cases ht : ∃ k, t ∈ symBlock A N k
    · rcases ht with ⟨k₀, hk₀⟩
      rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨k₀, hk₀⟩), Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hk₀]
      · intro k _ hk_ne; exact Set.indicator_of_notMem
          ((Set.disjoint_right.mp (symBlock_pairwiseDisjoint A N hk_ne)) hk₀) _
      · intro hnot; exact (hnot (Finset.mem_univ k₀)).elim
    · push Not at ht; rw [Set.indicator_of_notMem (by simpa using ht)]
      exact (Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (ht k) _).symm
  rw [hind, integral_finsetSum Finset.univ fun k _ ↦
    (hg.mono_set (symBlock_subset_Icc A N k)).integrable_indicator (measurableSet_symBlock A N k)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_indicator (measurableSet_symBlock A N k)

/-- The midpoint of `symBlock A N k`. -/
def symBlockMidpoint (A : ℝ) (N : ℕ) (k : Fin (2 * N)) : ℝ :=
  if k.1 % 2 = 0 then (((k.1 / 2 : ℕ) : ℝ) + 1 / 2) * (A / N)
  else -((((k.1 / 2 : ℕ) : ℝ) + 1 / 2) * (A / N))

/-- Definitional unfolding of `symBlockMidpoint`. -/
theorem symBlockMidpoint_def (A : ℝ) (N : ℕ) (k : Fin (2 * N)) :
    symBlockMidpoint A N k = if k.1 % 2 = 0 then (((k.1 / 2 : ℕ) : ℝ) + 1 / 2) * (A / N)
      else -((((k.1 / 2 : ℕ) : ℝ) + 1 / 2) * (A / N)) := rfl

/-- For `A > 0` and `N > 0`, `symBlockMidpoint A N k` lies in `symBlock A N k`. -/
theorem symBlockMidpoint_mem_symBlock {A : ℝ} {N : ℕ} (hA : 0 < A) (hN : 0 < N)
    (k : Fin (2 * N)) : symBlockMidpoint A N k ∈ symBlock A N k := by
  have hstep : 0 < A / N := div_pos hA (Nat.cast_pos.mpr hN)
  rw [symBlock_def, symBlockMidpoint_def]; split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩

/-- Absolute value of `symBlockMidpoint A N k` for `0 ≤ A`. -/
theorem abs_symBlockMidpoint {A : ℝ} (hA : 0 ≤ A) (N : ℕ) (k : Fin (2 * N)) :
    |symBlockMidpoint A N k| = (((k.1 / 2 : ℕ) : ℝ) + 1 / 2) * (A / N) := by
  have hnn : 0 ≤ (((k.1 / 2 : ℕ) : ℝ) + 1 / 2) * (A / N) :=
    mul_nonneg (by positivity) (div_nonneg hA (Nat.cast_nonneg N))
  rw [symBlockMidpoint_def]; split_ifs
  · exact abs_of_nonneg hnn
  · rw [abs_neg]; exact abs_of_nonneg hnn

/-- `|symBlockMidpoint A N k|` is monotone in `k : Fin (2 * N)` for `0 ≤ A`. -/
theorem abs_symBlockMidpoint_mono {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    Monotone (fun k : Fin (2 * N) ↦ |symBlockMidpoint A N k|) := fun k₁ k₂ hk ↦ by
  dsimp only; rw [abs_symBlockMidpoint hA, abs_symBlockMidpoint hA]
  exact mul_le_mul_of_nonneg_right (by gcongr; exact hk)
    (div_nonneg hA (Nat.cast_nonneg N))

/-- Every point `t ∈ symBlock A N k` is within `A / N` of `symBlockMidpoint A N k` when `0 < A`
and `0 < N`. -/
theorem abs_sub_symBlockMidpoint_lt {A : ℝ} {N : ℕ} (hA : 0 < A) (hN : 0 < N)
    {k : Fin (2 * N)} {t : ℝ} (ht : t ∈ symBlock A N k) :
    |t - symBlockMidpoint A N k| < A / N := by
  have hstep : 0 < A / N := div_pos hA (Nat.cast_pos.mpr hN)
  rw [symBlock_def] at ht; rw [symBlockMidpoint_def]
  split_ifs at ht ⊢ <;> · rw [abs_sub_lt_iff]; constructor <;> nlinarith [ht.1, ht.2]

/-- The integral `ν_k = ∫ t in symBlock A N k, ν t`. -/
def symBlockNu (ν : ℝ → ℝ) (A : ℝ) (N : ℕ) (k : Fin (2 * N)) : ℝ := ∫ t in symBlock A N k, ν t

/-- Definitional unfolding of `symBlockNu`. -/
theorem symBlockNu_def (ν : ℝ → ℝ) (A : ℝ) (N : ℕ) (k : Fin (2 * N)) :
    symBlockNu ν A N k = ∫ t in symBlock A N k, ν t := rfl

/-- Non-negativity of `symBlockNu` for continuous a.e.-positive `ν`. -/
theorem symBlockNu_nonneg {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t)
    (A : ℝ) (N : ℕ) (k : Fin (2 * N)) : 0 ≤ symBlockNu ν A N k :=
  setIntegral_nonneg (measurableSet_symBlock A N k)
    fun t _ ↦ continuous_nonneg_of_ae_pos hν_cont hν_pos t

/-- Strict positivity of `symBlockNu ν A N k` for `A > 0`, `N > 0`, continuous `ν`, and
`∀ᵐ t, 0 < ν t`. -/
theorem symBlockNu_pos {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t)
    {A : ℝ} {N : ℕ} (hA : 0 < A) (hN : 0 < N) (k : Fin (2 * N)) :
    0 < symBlockNu ν A N k := by
  rw [symBlockNu_def, setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun t ↦ continuous_nonneg_of_ae_pos hν_cont hν_pos t)
    (hν_cont.integrableOn_Icc.mono_set (symBlock_subset_Icc A N k))]
  have hsub : symBlock A N k ⊆ (Function.support ν ∩ symBlock A N k) ∪ {t : ℝ | ¬ (0 < ν t)} :=
    fun t ht ↦ if hpos : 0 < ν t then Or.inl ⟨hpos.ne', ht⟩ else Or.inr hpos
  have hvol_pos : 0 < volume (symBlock A N k) := by
    rw [volume_symBlock, ENNReal.ofReal_pos]; exact div_pos hA (Nat.cast_pos.mpr hN)
  by_contra hle
  have hsupp_zero : volume (Function.support ν ∩ symBlock A N k) = 0 := by simpa using hle
  exact hvol_pos.not_ge ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by rw [hsupp_zero, ae_iff.mp hν_pos, add_zero])))

/-- The integral `μ_k = ∫ t in symBlock A N k, ‖μ t‖ ^ 2`. -/
def symBlockMuSq (μ : ℝ → ℂ) (A : ℝ) (N : ℕ) (k : Fin (2 * N)) : ℝ :=
  ∫ t in symBlock A N k, ‖μ t‖ ^ 2

/-- Definitional unfolding of `symBlockMuSq`. -/
theorem symBlockMuSq_def (μ : ℝ → ℂ) (A : ℝ) (N : ℕ) (k : Fin (2 * N)) :
    symBlockMuSq μ A N k = ∫ t in symBlock A N k, ‖μ t‖ ^ 2 := rfl

/-- Non-negativity of `symBlockMuSq`. -/
theorem symBlockMuSq_nonneg (μ : ℝ → ℂ) (A : ℝ) (N : ℕ) (k : Fin (2 * N)) :
    0 ≤ symBlockMuSq μ A N k :=
  setIntegral_nonneg (measurableSet_symBlock A N k) fun _ _ ↦ sq_nonneg _

/-- Real-coefficient symmetric step function `x_a(t) = ∑ k, a_k χ_{symBlock A N k}(t)`. -/
def symStepFun (A : ℝ) (N : ℕ) (a : Fin (2 * N) → ℝ) (t : ℝ) : ℂ :=
  ∑ k : Fin (2 * N), (symBlock A N k).indicator (fun _ ↦ (a k : ℂ)) t

/-- Definitional unfolding of `symStepFun`. -/
theorem symStepFun_def (A : ℝ) (N : ℕ) (a : Fin (2 * N) → ℝ) (t : ℝ) : symStepFun A N a t =
    ∑ k : Fin (2 * N), (symBlock A N k).indicator (fun _ ↦ (a k : ℂ)) t := rfl

/-- Evaluation of `symStepFun` on `t ∈ symBlock A N k`. -/
theorem symStepFun_apply_of_mem {A : ℝ} {N : ℕ} {a : Fin (2 * N) → ℝ} {k : Fin (2 * N)} {t : ℝ}
    (ht : t ∈ symBlock A N k) : symStepFun A N a t = (a k : ℂ) := by
  rw [symStepFun_def, Finset.sum_eq_single k]
  · rw [Set.indicator_of_mem ht]
  · intro k' _ hk'; exact Set.indicator_of_notMem
      ((Set.disjoint_right.mp (symBlock_pairwiseDisjoint A N hk')) ht) _
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- `symStepFun` vanishes outside `⋃ k, symBlock A N k`. -/
theorem symStepFun_apply_of_notMem {A : ℝ} {N : ℕ} (a : Fin (2 * N) → ℝ) {t : ℝ}
    (ht : ∀ k : Fin (2 * N), t ∉ symBlock A N k) : symStepFun A N a t = 0 :=
  Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (ht k) _

/-- Additivity of `symStepFun` in the coefficient vector `a`. -/
theorem symStepFun_add (A : ℝ) (N : ℕ) (a b : Fin (2 * N) → ℝ) (t : ℝ) :
    symStepFun A N (a + b) t = symStepFun A N a t + symStepFun A N b t := by
  by_cases ht : ∃ k, t ∈ symBlock A N k
  · rcases ht with ⟨k, hk⟩; simp [symStepFun_apply_of_mem hk]
  · push Not at ht; simp [symStepFun_apply_of_notMem _ ht]

/-- Negation preservation of `symStepFun` in the coefficient vector `a`. -/
theorem symStepFun_neg (A : ℝ) (N : ℕ) (a : Fin (2 * N) → ℝ) (t : ℝ) :
    symStepFun A N (-a) t = -symStepFun A N a t := by
  by_cases ht : ∃ k, t ∈ symBlock A N k
  · rcases ht with ⟨k, hk⟩; simp [symStepFun_apply_of_mem hk]
  · push Not at ht; simp [symStepFun_apply_of_notMem _ ht]

/-- Subtractivity of `symStepFun` in the coefficient vector `a`. -/
theorem symStepFun_sub (A : ℝ) (N : ℕ) (a b : Fin (2 * N) → ℝ) (t : ℝ) :
    symStepFun A N (a - b) t = symStepFun A N a t - symStepFun A N b t := by
  rw [sub_eq_add_neg, symStepFun_add, symStepFun_neg, sub_eq_add_neg]

private theorem indicator_symBlock_memLp (A : ℝ) (N : ℕ) (k : Fin (2 * N)) (c : ℂ) :
    MemLp ((symBlock A N k).indicator (fun _ : ℝ ↦ c)) 2 volume := by
  rw [symBlock_def]; split_ifs <;> exact indicator_Ico_const_memLp _ _ c

/-- `symStepFun A N a` always belongs to `L²(ℝ; ℂ)`. -/
theorem memLp_symStepFun (A : ℝ) (N : ℕ) (a : Fin (2 * N) → ℝ) :
    MemLp (symStepFun A N a) 2 volume := by
  have hfun : symStepFun A N a =
      ∑ k : Fin (2 * N), (symBlock A N k).indicator (fun _ : ℝ ↦ (a k : ℂ)) := by
    ext t; simp [symStepFun_def]
  rw [hfun]; exact memLp_finsetSum' Finset.univ fun k _ ↦ indicator_symBlock_memLp A N k (a k : ℂ)

/-- The `Lp ℂ 2 volume` element represented by `symStepFun A N a`. -/
def symStepLp (A : ℝ) (N : ℕ) (a : Fin (2 * N) → ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_symStepFun A N a).toLp (symStepFun A N a)

/-- Definitional unfolding of `symStepLp`. -/
theorem symStepLp_def (A : ℝ) (N : ℕ) (a : Fin (2 * N) → ℝ) :
    symStepLp A N a = (memLp_symStepFun A N a).toLp (symStepFun A N a) := rfl

/-- Almost-everywhere evaluation formula for `symStepLp`. -/
@[simp] theorem coeFn_symStepLp (A : ℝ) (N : ℕ) (a : Fin (2 * N) → ℝ) :
    (⇑(symStepLp A N a) : ℝ → ℂ) =ᵐ[volume] symStepFun A N a :=
  (memLp_symStepFun A N a).coeFn_toLp

/-- Additivity of `symStepLp` in the coefficient vector `a`. -/
theorem symStepLp_add (A : ℝ) (N : ℕ) (a b : Fin (2 * N) → ℝ) :
    symStepLp A N (a + b) = symStepLp A N a + symStepLp A N b := by
  apply Lp.ext_iff.mpr; filter_upwards [coeFn_symStepLp A N (a + b),
    Lp.coeFn_add (symStepLp A N a) (symStepLp A N b), coeFn_symStepLp A N a,
    coeFn_symStepLp A N b] with t ht1 ht2 ht3 ht4
  rw [ht1, ht2, Pi.add_apply, ht3, ht4, symStepFun_add]

/-- Negation preservation of `symStepLp` in the coefficient vector `a`. -/
theorem symStepLp_neg (A : ℝ) (N : ℕ) (a : Fin (2 * N) → ℝ) :
    symStepLp A N (-a) = -symStepLp A N a := by
  apply Lp.ext_iff.mpr; filter_upwards [coeFn_symStepLp A N (-a),
    Lp.coeFn_neg (symStepLp A N a), coeFn_symStepLp A N a] with t ht1 ht2 ht3
  rw [ht1, ht2, Pi.neg_apply, ht3, symStepFun_neg]

/-- Subtractivity of `symStepLp` in the coefficient vector `a`. -/
theorem symStepLp_sub (A : ℝ) (N : ℕ) (a b : Fin (2 * N) → ℝ) :
    symStepLp A N (a - b) = symStepLp A N a - symStepLp A N b := by
  rw [sub_eq_add_neg, symStepLp_add, symStepLp_neg, sub_eq_add_neg]

/-- Pointwise squared norm of `symStepFun A N a` as a disjoint sum of block indicators. -/
theorem norm_sq_symStepFun_eq (A : ℝ) (N : ℕ) (a : Fin (2 * N) → ℝ) (t : ℝ) :
    ‖symStepFun A N a t‖ ^ 2 =
      ∑ k : Fin (2 * N), (symBlock A N k).indicator (fun _ ↦ a k ^ 2) t := by
  by_cases ht : ∃ k, t ∈ symBlock A N k
  · rcases ht with ⟨k₀, hk₀⟩
    rw [symStepFun_apply_of_mem hk₀, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Finset.sum_eq_single k₀]
    · rw [Set.indicator_of_mem hk₀]
    · intro k _ hk_ne; exact Set.indicator_of_notMem
        ((Set.disjoint_right.mp (symBlock_pairwiseDisjoint A N hk_ne)) hk₀) _
    · intro hnot; exact (hnot (Finset.mem_univ k₀)).elim
  · push Not at ht; rw [symStepFun_apply_of_notMem _ ht, norm_zero, zero_pow two_ne_zero]
    exact (Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (ht k) _).symm

private theorem integral_mul_symStepFun_sq {g : ℝ → ℝ} (hg : Continuous g) (A : ℝ) (N : ℕ)
    (a : Fin (2 * N) → ℝ) :
    Integrable (fun t : ℝ ↦ g t * ‖symStepFun A N a t‖ ^ 2) volume ∧
      (∫ t : ℝ, g t * ‖symStepFun A N a t‖ ^ 2) =
        ∑ k : Fin (2 * N), (∫ t in symBlock A N k, g t) * a k ^ 2 := by
  have hint_k : ∀ k : Fin (2 * N),
      Integrable ((symBlock A N k).indicator (fun s ↦ g s * a k ^ 2)) volume := fun k ↦
    ((hg.mul continuous_const).integrableOn_Icc.mono_set
      (symBlock_subset_Icc A N k)).integrable_indicator (measurableSet_symBlock A N k)
  have hsum : (fun t : ℝ ↦ g t * ‖symStepFun A N a t‖ ^ 2) = fun t : ℝ ↦
      ∑ k : Fin (2 * N), (symBlock A N k).indicator (fun s ↦ g s * a k ^ 2) t := by
    ext t; rw [norm_sq_symStepFun_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : t ∈ symBlock A N k <;> simp [hk]
  refine ⟨hsum ▸ integrable_finsetSum Finset.univ fun k _ ↦ hint_k k, ?_⟩
  rw [hsum, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_indicator (measurableSet_symBlock A N k), integral_mul_const]

/-- For continuous `μ`, `t ↦ μ t * (symStepLp A N a : ℝ → ℂ) t` lies in `L²(ℝ; ℂ)`. -/
theorem memLp_mul_symStepLp {μ : ℝ → ℂ} (hμ_cont : Continuous μ) (A : ℝ) (N : ℕ)
    (a : Fin (2 * N) → ℝ) : MemLp (fun t ↦ μ t * (symStepLp A N a : ℝ → ℂ) t) 2 volume := by
  have hae : (fun t ↦ μ t * (symStepLp A N a : ℝ → ℂ) t) =ᵐ[volume]
      fun t ↦ μ t * symStepFun A N a t :=
    (coeFn_symStepLp A N a).mono fun t ht ↦ by dsimp only; rw [ht]
  have hmeas : AEStronglyMeasurable (fun t ↦ μ t * symStepFun A N a t) volume :=
    hμ_cont.measurable.aestronglyMeasurable.mul (memLp_symStepFun A N a).aestronglyMeasurable
  have hint : Integrable (fun t ↦ ‖μ t * symStepFun A N a t‖ ^ 2) volume :=
    (integral_mul_symStepFun_sq (by fun_prop : Continuous fun s ↦ ‖μ s‖ ^ 2) A N a).1.congr
      (.of_forall fun t ↦ by dsimp only; rw [norm_mul, mul_pow])
  exact ((memLp_two_iff_integrable_sq_norm hmeas).mpr hint).ae_eq hae.symm

/-- Squared $L_2$ norm of `mulOp μ (symStepLp A N a)` for continuous `μ`. -/
theorem norm_sq_mulOp_symStepLp {μ : ℝ → ℂ} (hμ_cont : Continuous μ) (A : ℝ) (N : ℕ)
    (a : Fin (2 * N) → ℝ) :
    ‖mulOp μ (symStepLp A N a)‖ ^ 2 = ∑ k : Fin (2 * N), symBlockMuSq μ A N k * a k ^ 2 := by
  have hae : (fun t : ℝ ↦ ‖μ t‖ ^ 2 * ‖(symStepLp A N a : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t : ℝ ↦ ‖μ t‖ ^ 2 * ‖symStepFun A N a t‖ ^ 2 :=
    (coeFn_symStepLp A N a).mono fun t ht ↦ by dsimp only; rw [ht]
  rw [norm_sq_mulOp (memLp_mul_symStepLp hμ_cont A N a), integral_congr_ae hae]
  exact (integral_mul_symStepFun_sq (by fun_prop : Continuous fun s ↦ ‖μ s‖ ^ 2) A N a).2

/-- Membership characterization of `symStepLp A N a ∈ weightedL2Ellipsoid ν` for continuous `ν`. -/
theorem mem_weightedL2Ellipsoid_symStepLp_iff {ν : ℝ → ℝ} (hν_cont : Continuous ν) (A : ℝ)
    (N : ℕ) (a : Fin (2 * N) → ℝ) : symStepLp A N a ∈ weightedL2Ellipsoid ν ↔
      ∑ k : Fin (2 * N), symBlockNu ν A N k * a k ^ 2 ≤ 1 := by
  have hae : (fun t : ℝ ↦ ν t * ‖(symStepLp A N a : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t : ℝ ↦ ν t * ‖symStepFun A N a t‖ ^ 2 :=
    (coeFn_symStepLp A N a).mono fun t ht ↦ by dsimp only; rw [ht]
  have h := integral_mul_symStepFun_sq hν_cont A N a
  rw [mem_weightedL2Ellipsoid_iff, memWeightedL2Subspace_iff, integral_congr_ae hae, h.2]
  exact ⟨fun hp ↦ hp.2, fun hle ↦ ⟨h.1.congr hae.symm, hle⟩⟩

/-- Flipping signs of coefficients of `symStepLp A N τ` preserves `weightedL2Ellipsoid ν`
membership. -/
theorem symStepLp_sign_mem_ellipsoid {ν : ℝ → ℝ} {A : ℝ} {N : ℕ} {τ : Fin (2 * N) → ℝ}
    (hτ_mem : symStepLp A N τ ∈ weightedL2Ellipsoid ν) (s : Fin (2 * N) → Bool) :
    symStepLp A N (fun k ↦ if s k then τ k else -τ k) ∈ weightedL2Ellipsoid ν := by
  let a : Fin (2 * N) → ℝ := fun k ↦ if s k then τ k else -τ k
  have hae : (fun t : ℝ ↦ ν t * ‖(symStepLp A N a : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t : ℝ ↦ ν t * ‖(symStepLp A N τ : ℝ → ℂ) t‖ ^ 2 := by
    filter_upwards [coeFn_symStepLp A N a, coeFn_symStepLp A N τ] with t ht1 ht2
    rw [ht1, ht2, norm_sq_symStepFun_eq, norm_sq_symStepFun_eq]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : t ∈ symBlock A N k
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]; dsimp [a]; cases s k <;> simp
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
  rw [mem_weightedL2Ellipsoid_iff, memWeightedL2Subspace_iff] at hτ_mem ⊢
  refine ⟨hτ_mem.1.congr hae.symm, ?_⟩; rw [integral_congr_ae hae]; exact hτ_mem.2

end SymStepPartition

section ErasureRandomL2Fun

/-- Cumulative erasure probability thresholds `q 0 = 0`,
`q (k + 1) = δ^2 / (δ^2 + τ k ^ 2)` for `k < 2 * N`, and `q m = 1` for `m ≥ 2 * N + 1`. -/
def erasureCumProb {N : ℕ} (τ : Fin (2 * N) → ℝ) (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => if h : m < 2 * N then δ ^ 2 / (δ ^ 2 + τ ⟨m, h⟩ ^ 2) else 1

/-- Value of `erasureCumProb` at `0`. -/
@[simp] theorem erasureCumProb_zero {N : ℕ} (τ : Fin (2 * N) → ℝ) (δ : ℝ) :
    erasureCumProb τ δ 0 = 0 := rfl

/-- Value of `erasureCumProb` at `k.1 + 1` for `k : Fin (2 * N)`. -/
@[simp] theorem erasureCumProb_succ {N : ℕ} (τ : Fin (2 * N) → ℝ) (δ : ℝ) (k : Fin (2 * N)) :
    erasureCumProb τ δ (k.1 + 1) = δ ^ 2 / (δ ^ 2 + τ k ^ 2) := by simp [erasureCumProb, k.2]

/-- Value of `erasureCumProb` at `2 * N + 1`. -/
@[simp] theorem erasureCumProb_top {N : ℕ} (τ : Fin (2 * N) → ℝ) (δ : ℝ) :
    erasureCumProb τ δ (2 * N + 1) = 1 := by simp [erasureCumProb]

/-- Step-wise monotonicity of `erasureCumProb` for positive antitone `τ` and `0 < δ`. -/
theorem erasureCumProb_mono_step {N : ℕ} {τ : Fin (2 * N) → ℝ} {δ : ℝ}
    (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ) {m : ℕ} (hm : m ≤ 2 * N) :
    erasureCumProb τ δ m ≤ erasureCumProb τ δ (m + 1) := by
  rcases m with _ | m
  · rw [erasureCumProb_zero]; by_cases h0 : 0 < 2 * N
    · simp only [erasureCumProb, h0, ↓reduceDIte]; positivity
    · simp only [erasureCumProb, h0, ↓reduceDIte]; norm_num
  · have hm_lt : m < 2 * N := by omega
    simp only [erasureCumProb, hm_lt, ↓reduceDIte]; by_cases hm1 : m + 1 < 2 * N
    · simp only [hm1, ↓reduceDIte]
      have hτ_le : τ ⟨m + 1, hm1⟩ ≤ τ ⟨m, hm_lt⟩ := hτ_anti (by simp [Fin.le_def])
      have hsq_le : τ ⟨m + 1, hm1⟩ ^ 2 ≤ τ ⟨m, hm_lt⟩ ^ 2 := by
        nlinarith [hτ_pos ⟨m + 1, hm1⟩, hτ_pos ⟨m, hm_lt⟩]
      exact div_le_div_of_nonneg_left (sq_nonneg δ)
        (add_pos (sq_pos_of_pos hδ) (sq_pos_of_pos (hτ_pos ⟨m + 1, hm1⟩))) (by linarith)
    · simp only [hm1, ↓reduceDIte]
      rw [div_le_one (add_pos (sq_pos_of_pos hδ) (sq_pos_of_pos (hτ_pos ⟨m, hm_lt⟩)))]
      linarith [sq_nonneg (τ ⟨m, hm_lt⟩)]

/-- Strict bound `erasureCumProb τ δ (k.1 + 1) < 1` for positive `τ` and `0 < δ`. -/
theorem erasureCumProb_lt_one {N : ℕ} {τ : Fin (2 * N) → ℝ} {δ : ℝ}
    (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ) (k : Fin (2 * N)) :
    erasureCumProb τ δ (k.1 + 1) < 1 := by
  rw [erasureCumProb_succ, div_lt_one (add_pos (sq_pos_of_pos hδ) (sq_pos_of_pos (hτ_pos k)))]
  linarith [sq_pos_of_pos (hτ_pos k)]

/-- Normalization identity showing the erasure PMF weights sum to `1`. -/
theorem erasurePMF_sum_eq_one {N : ℕ} (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ) :
    ∑ ω : Fin (2 * N + 1),
        ENNReal.ofReal (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ sub_nonneg.mpr
    (erasureCumProb_mono_step hτ_anti hτ_pos hδ (Nat.lt_succ_iff.mp ω.2)),
    Fin.sum_univ_eq_sum_range (fun m ↦ erasureCumProb τ δ (m + 1) - erasureCumProb τ δ m)
      (2 * N + 1), Finset.sum_range_sub (erasureCumProb τ δ),
    erasureCumProb_top, erasureCumProb_zero, sub_zero, ENNReal.ofReal_one]

/-- Probability mass function on `Fin (2 * N + 1)` with weights `q (ω + 1) - q ω`. -/
def erasurePMF {N : ℕ} (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ) : PMF (Fin (2 * N + 1)) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1))
    (erasurePMF_sum_eq_one τ δ hτ_anti hτ_pos hδ)

/-- Evaluation of `erasurePMF` at `ω : Fin (2 * N + 1)`. -/
@[simp] theorem erasurePMF_apply {N : ℕ} (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ) (ω : Fin (2 * N + 1)) :
    erasurePMF τ δ hτ_anti hτ_pos hδ ω =
      ENNReal.ofReal (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) := rfl

private theorem sum_erasure_prob_gt {N : ℕ} (τ : Fin (2 * N) → ℝ) (δ : ℝ) (k : Fin (2 * N)) :
    (∑ ω : Fin (2 * N + 1),
        if k.1 < ω.1 then erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1 else 0) =
      1 - erasureCumProb τ δ (k.1 + 1) := by
  have h1 : (∑ ω : Fin (2 * N + 1), if k.1 < ω.1 then
        erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1 else 0) =
      ∑ m ∈ Finset.Ico (k.1 + 1) (2 * N + 1),
        (erasureCumProb τ δ (m + 1) - erasureCumProb τ δ m) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ if k.1 < m then
      erasureCumProb τ δ (m + 1) - erasureCumProb τ δ m else 0) (2 * N + 1), ← Finset.sum_filter]
    congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_sub (erasureCumProb τ δ),
    Finset.sum_range_sub (erasureCumProb τ δ), erasureCumProb_top, erasureCumProb_zero]; ring

/-- Sum of erasure probability increments up to index `k` equals `erasureCumProb τ δ (k.1 + 1)`. -/
theorem sum_erasure_prob_le {N : ℕ} (τ : Fin (2 * N) → ℝ) (δ : ℝ) (k : Fin (2 * N)) :
    (∑ ω : Fin (2 * N + 1),
        if k.1 < ω.1 then 0 else erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) =
      erasureCumProb τ δ (k.1 + 1) := by
  have h1 : (∑ ω : Fin (2 * N + 1), if k.1 < ω.1 then 0 else
        erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) =
      ∑ m ∈ Finset.range (k.1 + 1), (erasureCumProb τ δ (m + 1) - erasureCumProb τ δ m) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ if k.1 < m then 0 else
      erasureCumProb τ δ (m + 1) - erasureCumProb τ δ m) (2 * N + 1)]
    have hrew : ∀ m, (if k.1 < m then 0 else erasureCumProb τ δ (m + 1) - erasureCumProb τ δ m) =
        if m ≤ k.1 then erasureCumProb τ δ (m + 1) - erasureCumProb τ δ m else 0 :=
      fun m ↦ by by_cases hm : k.1 < m <;> simp [hm, not_lt.mp, not_le.mpr]
    simp_rw [hrew, ← Finset.sum_filter]
    congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h1, Finset.sum_range_sub (erasureCumProb τ δ), erasureCumProb_zero, sub_zero]

/-- The discrete erasure random $L_2$ observation $\eta(x)$ (`\eqref{ver}`, lines 131–156) on
`Ω = Fin (2 * N + 1)` with probabilities `q (ω + 1) - q ω` and truncated scaled prefixes of `x`. -/
def erasureRandomL2Fun (A : ℝ) (N : ℕ) (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (s : Fin (2 * N) → Bool) (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ) :
    RandomL2Fun where
  Ω := Fin (2 * N + 1)
  prob := (erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure
  eval ω := symStepFun A N (fun k ↦
    if k.1 < ω.1 then (if s k then τ k else -τ k) / (1 - erasureCumProb τ δ (k.1 + 1)) else 0)
  jointMeas := by
    have hfun : Function.uncurry (fun (ω : Fin (2 * N + 1)) (t : ℝ) ↦ symStepFun A N (fun k ↦
        if k.1 < ω.1 then (if s k then τ k else -τ k) / (1 - erasureCumProb τ δ (k.1 + 1))
        else 0) t) = fun p : Fin (2 * N + 1) × ℝ ↦ ∑ k : Fin (2 * N),
          if k.1 < p.1.1 then (symBlock A N k).indicator
            (fun _ ↦ (((if s k then τ k else -τ k) /
              (1 - erasureCumProb τ δ (k.1 + 1)) : ℝ) : ℂ)) p.2 else 0 := by
      ext ⟨ω, t⟩; simp only [Function.uncurry_apply_pair, symStepFun_def]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.1 < ω.1 <;> simp [hk]
    rw [hfun]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
      (measurableSet_lt measurable_const ((measurable_of_finite Fin.val).comp measurable_fst))
      ((measurable_const.indicator (measurableSet_symBlock A N k)).comp measurable_snd)
      measurable_const
  memLp_eval _ := memLp_symStepFun A N _

/-- Definitional unfolding of `erasureRandomL2Fun`. -/
theorem erasureRandomL2Fun_def (A : ℝ) (N : ℕ) (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (s : Fin (2 * N) → Bool) (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ) :
    erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ =
      { Ω := Fin (2 * N + 1), prob := (erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure
        eval := fun ω ↦ symStepFun A N (fun k ↦ if k.1 < ω.1 then
          (if s k then τ k else -τ k) / (1 - erasureCumProb τ δ (k.1 + 1)) else 0)
        jointMeas := (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).jointMeas
        memLp_eval := fun _ ↦ memLp_symStepFun A N _ } := rfl

/-- Evaluation formula for `erasureRandomL2Fun`. -/
@[simp] theorem erasureRandomL2Fun_eval (A : ℝ) (N : ℕ) (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (s : Fin (2 * N) → Bool) (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ)
    (ω : Fin (2 * N + 1)) (t : ℝ) :
    (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t = symStepFun A N (fun k ↦
      if k.1 < ω.1 then (if s k then τ k else -τ k) / (1 - erasureCumProb τ δ (k.1 + 1))
      else 0) t := rfl

/-- `toLp` identification for `erasureRandomL2Fun`. -/
@[simp] theorem erasureRandomL2Fun_toLp (A : ℝ) (N : ℕ) (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (s : Fin (2 * N) → Bool) (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ)
    (ω : Fin (2 * N + 1)) :
    (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).toLp ω = symStepLp A N (fun k ↦
      if k.1 < ω.1 then (if s k then τ k else -τ k) / (1 - erasureCumProb τ δ (k.1 + 1))
      else 0) := rfl

/-- Pointwise expectation of `erasureRandomL2Fun` equals the target symmetric step function. -/
theorem erasureRandomL2Fun_mean (A : ℝ) (N : ℕ) (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (s : Fin (2 * N) → Bool) (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ)
    (t : ℝ) :
    (∫ ω, (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t
        ∂(erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).prob) =
      symStepFun A N (fun k ↦ if s k then τ k else -τ k) t := by
  change ∫ ω : Fin (2 * N + 1), (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t
    ∂(erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure = _
  rw [PMF.integral_eq_sum]
  have htoReal : ∀ ω : Fin (2 * N + 1), (erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal =
      erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1 := fun ω ↦ by
    rw [erasurePMF_apply, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (erasureCumProb_mono_step hτ_anti hτ_pos hδ (Nat.lt_succ_iff.mp ω.2)))]
  simp_rw [htoReal, erasureRandomL2Fun_eval, Complex.real_smul]
  by_cases ht : ∃ k : Fin (2 * N), t ∈ symBlock A N k
  · rcases ht with ⟨k, hk⟩; rw [symStepFun_apply_of_mem hk]
    have hterm : ∀ ω : Fin (2 * N + 1),
        ((erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1 : ℝ) : ℂ) *
          symStepFun A N (fun k' ↦ if k'.1 < ω.1 then
            (if s k' then τ k' else -τ k') / (1 - erasureCumProb τ δ (k'.1 + 1)) else 0) t =
          ((if k.1 < ω.1 then erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1 else 0 : ℝ) :
            ℂ) * (((if s k then τ k else -τ k) /
              (1 - erasureCumProb τ δ (k.1 + 1)) : ℝ) : ℂ) := fun ω ↦ by
      rw [symStepFun_apply_of_mem hk]; by_cases hlt : k.1 < ω.1 <;> simp [hlt]
    simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_erasure_prob_gt,
      ← Complex.ofReal_mul]
    rw [mul_div_cancel₀ _ (sub_pos.mpr (erasureCumProb_lt_one hτ_pos hδ k)).ne']
  · push Not at ht; rw [symStepFun_apply_of_notMem _ ht]
    exact Finset.sum_eq_zero fun ω _ ↦ by rw [symStepFun_apply_of_notMem _ ht, mul_zero]

/-- On each `symBlock A N k`, the pointwise variance of `erasureRandomL2Fun` equals `δ ^ 2`. -/
theorem erasureRandomL2Fun_var_of_mem (A : ℝ) (N : ℕ) (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (s : Fin (2 * N) → Bool) (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ)
    {k : Fin (2 * N)} {t : ℝ} (ht : t ∈ symBlock A N k) :
    (∫⁻ ω, ‖(erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t -
        symStepFun A N (fun k' ↦ if s k' then τ k' else -τ k') t‖ₑ ^ 2
        ∂(erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).prob) = ENNReal.ofReal (δ ^ 2) := by
  change ∫⁻ ω : Fin (2 * N + 1), ‖(erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t -
      symStepFun A N (fun k' ↦ if s k' then τ k' else -τ k') t‖ₑ ^ 2
      ∂(erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure = ENNReal.ofReal (δ ^ 2)
  rw [lintegral_fintype]
  have hmeas : ∀ ω : Fin (2 * N + 1), (erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure {ω} =
      ENNReal.ofReal (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) := fun ω ↦ by
    rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton _), erasurePMF_apply]
  simp_rw [hmeas, erasureRandomL2Fun_eval, symStepFun_apply_of_mem ht, ← ofReal_norm]
  let a_k : ℝ := if s k then τ k else -τ k
  have hnonneg : ∀ ω : Fin (2 * N + 1),
      0 ≤ erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1 := fun ω ↦
    sub_nonneg.mpr (erasureCumProb_mono_step hτ_anti hτ_pos hδ (Nat.lt_succ_iff.mp ω.2))
  have hsum_eq : (∑ ω : Fin (2 * N + 1), ENNReal.ofReal ‖((if k.1 < ω.1 then
      a_k / (1 - erasureCumProb τ δ (k.1 + 1)) else 0 : ℝ) : ℂ) - (a_k : ℂ)‖ ^ 2 *
      ENNReal.ofReal (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1)) =
      ENNReal.ofReal (∑ ω : Fin (2 * N + 1), (if k.1 < ω.1 then
        (a_k / (1 - erasureCumProb τ δ (k.1 + 1)) - a_k) ^ 2 else a_k ^ 2) *
        (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ by
      by_cases hlt : k.1 < ω.1 <;> simp [hlt, mul_nonneg (sq_nonneg _) (hnonneg ω)]]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    by_cases hlt : k.1 < ω.1 <;> simp [hlt]
  change (∑ ω : Fin (2 * N + 1), ENNReal.ofReal ‖((if k.1 < ω.1 then
      a_k / (1 - erasureCumProb τ δ (k.1 + 1)) else 0 : ℝ) : ℂ) - (a_k : ℂ)‖ ^ 2 *
      ENNReal.ofReal (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1)) = _
  rw [hsum_eq]; congr 1
  have hsplit : (∑ ω : Fin (2 * N + 1), (if k.1 < ω.1 then
        (a_k / (1 - erasureCumProb τ δ (k.1 + 1)) - a_k) ^ 2 else a_k ^ 2) *
        (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1)) =
      (a_k / (1 - erasureCumProb τ δ (k.1 + 1)) - a_k) ^ 2 * (∑ ω : Fin (2 * N + 1),
        if k.1 < ω.1 then erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1 else 0) +
      a_k ^ 2 * (∑ ω : Fin (2 * N + 1),
        if k.1 < ω.1 then 0 else erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hlt : k.1 < ω.1 <;> simp [hlt]
  rw [hsplit, sum_erasure_prob_gt, sum_erasure_prob_le]
  have ha_sq : a_k ^ 2 = τ k ^ 2 := by dsimp [a_k]; cases s k <;> simp
  have hne1 : 1 - erasureCumProb τ δ (k.1 + 1) ≠ 0 :=
    (sub_pos.mpr (erasureCumProb_lt_one hτ_pos hδ k)).ne'
  have hne2 : δ ^ 2 + τ k ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos hδ) (sq_pos_of_pos (hτ_pos k))).ne'
  calc
    (a_k / (1 - erasureCumProb τ δ (k.1 + 1)) - a_k) ^ 2 * (1 - erasureCumProb τ δ (k.1 + 1)) +
        a_k ^ 2 * erasureCumProb τ δ (k.1 + 1)
      = a_k ^ 2 * ((1 / (1 - erasureCumProb τ δ (k.1 + 1)) - 1) ^ 2 *
          (1 - erasureCumProb τ δ (k.1 + 1)) + erasureCumProb τ δ (k.1 + 1)) := by field_simp [hne1]
    _ = τ k ^ 2 * (erasureCumProb τ δ (k.1 + 1) / (1 - erasureCumProb τ δ (k.1 + 1))) := by
        rw [ha_sq]; field_simp [hne1]; ring
    _ = δ ^ 2 := by rw [erasureCumProb_succ]; field_simp [hne2, (hτ_pos k).ne']; ring

/-- Outside `⋃ k, symBlock A N k`, `erasureRandomL2Fun` has variance `0`. -/
theorem erasureRandomL2Fun_var_of_notMem (A : ℝ) (N : ℕ) (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (s : Fin (2 * N) → Bool) (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ)
    {t : ℝ} (ht : ∀ k : Fin (2 * N), t ∉ symBlock A N k) :
    (∫⁻ ω, ‖(erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t -
        symStepFun A N (fun k' ↦ if s k' then τ k' else -τ k') t‖ₑ ^ 2
        ∂(erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).prob) = 0 := by
  change ∫⁻ ω : Fin (2 * N + 1), ‖(erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t -
      symStepFun A N (fun k' ↦ if s k' then τ k' else -τ k') t‖ₑ ^ 2
      ∂(erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure = 0
  simp [erasureRandomL2Fun_eval, symStepFun_apply_of_notMem _ ht]

/-- `erasureRandomL2Fun` belongs to `admissibleRandomL2Funs (symStepLp A N a) δ` where
`a k = if s k then τ k else -τ k`. -/
theorem erasureRandomL2Fun_mem_admissible (A : ℝ) (N : ℕ) (τ : Fin (2 * N) → ℝ) (δ : ℝ)
    (s : Fin (2 * N) → Bool) (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ) :
    erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ ∈
      admissibleRandomL2Funs (symStepLp A N (fun k ↦ if s k then τ k else -τ k)) δ := by
  let a : Fin (2 * N) → ℝ := fun k ↦ if s k then τ k else -τ k
  refine ⟨?_, ?_, fun p ↦ ?_, ?_⟩
  · filter_upwards [coeFn_symStepLp A N a] with t ht
    refine ⟨?_, ht ▸ erasureRandomL2Fun_mean A N τ δ s hτ_anti hτ_pos hδ t⟩
    change Integrable (fun ω : Fin (2 * N + 1) ↦
      (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t)
      (erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure
    exact Integrable.of_finite
  · filter_upwards [coeFn_symStepLp A N a] with t ht; rw [ht]
    by_cases hmem : ∃ k : Fin (2 * N), t ∈ symBlock A N k
    · rcases hmem with ⟨k, hk⟩
      exact (erasureRandomL2Fun_var_of_mem A N τ δ s hτ_anti hτ_pos hδ hk).le
    · push Not at hmem
      rw [erasureRandomL2Fun_var_of_notMem A N τ δ s hτ_anti hτ_pos hδ hmem]; exact bot_le
  · refine ⟨?_, ?_⟩
    · change Integrable (fun ω : Fin (2 * N + 1) ↦ ∫ t : ℝ, (p : ℝ → ℂ) t *
          (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t ∂volume)
        (erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure
      exact Integrable.of_finite
    change ∫ ω : Fin (2 * N + 1), ∫ t : ℝ, (p : ℝ → ℂ) t *
        (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t ∂volume
        ∂(erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure =
      ∫ t : ℝ, (p : ℝ → ℂ) t * (symStepLp A N a : ℝ → ℂ) t ∂volume
    rw [PMF.integral_eq_sum]
    have hint_ω : ∀ ω : Fin (2 * N + 1),
        Integrable (fun t : ℝ ↦ (erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal •
          ((p : ℝ → ℂ) t * (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t))
          volume := fun ω ↦ by
      exact (((Lp.memLp p).integrable_mul
        ((erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).memLp_eval ω)).smul
        (erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal).congr
        (.of_forall fun _ ↦ by simp only [Pi.smul_apply, Pi.mul_apply])
    have hsmul : ∀ ω : Fin (2 * N + 1), (erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal •
          (∫ t : ℝ, (p : ℝ → ℂ) t *
            (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t ∂volume) =
        ∫ t : ℝ, (erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal •
          ((p : ℝ → ℂ) t * (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t) ∂volume :=
      fun ω ↦ (integral_smul _ _).symm
    simp_rw [hsmul]; rw [← integral_finsetSum Finset.univ fun ω _ ↦ hint_ω ω]
    refine integral_congr_ae ?_; filter_upwards [coeFn_symStepLp A N a] with t ht; rw [ht]
    let g : Fin (2 * N + 1) → ℂ := fun ω ↦ symStepFun A N (fun k ↦
      if k.1 < ω.1 then a k / (1 - erasureCumProb τ δ (k.1 + 1)) else 0) t
    have hmean : ∑ ω : Fin (2 * N + 1), (erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal • g ω =
        symStepFun A N a t := by
      have h := erasureRandomL2Fun_mean A N τ δ s hτ_anti hτ_pos hδ t
      change ∫ ω : Fin (2 * N + 1), g ω ∂(erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure = _ at h
      rwa [PMF.integral_eq_sum] at h
    calc
      ∑ ω : Fin (2 * N + 1), (erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal •
          ((p : ℝ → ℂ) t * (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).eval ω t)
        = ∑ ω : Fin (2 * N + 1),
            ((p : ℝ → ℂ) t * ((erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal • g ω)) :=
          Finset.sum_congr rfl fun ω _ ↦ by
            change (erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal • ((p : ℝ → ℂ) t * g ω) = _
            rw [Complex.real_smul, Complex.real_smul]; ring
      _ = (p : ℝ → ℂ) t * ∑ ω : Fin (2 * N + 1),
            (erasurePMF τ δ hτ_anti hτ_pos hδ ω).toReal • g ω := by rw [← Finset.mul_sum]
      _ = (p : ℝ → ℂ) t * symStepFun A N a t := by rw [hmean]
  · exact lintegral_lintegral_swap
      ((erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).jointMeas.eNorm.pow_const 2).aemeasurable

end ErasureRandomL2Fun

end Papers.arxiv_2405_11363

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo A. Fernandez-Alcober, Matteo
   Pintonello, "Conciseness on normal subgroups and new concise words from outer commutator
   words", arXiv:2404.00023, https://arxiv.org/abs/2404.00023. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00023.Defs

import PaperLib.GroupTheory.Commutator.ThreeSubgroups

/-!
# Inductive Combination Step for Linear Series of Outer Commutator Words

This module constructs the inductive step (`h ≥ 2`, `w = [α, β]`) for Theorem 1.1
of `arXiv:2404.00023`.

## Main declarations

* `Papers.arxiv_2404_00023.combineRecipe` — group-independent combination recipe of length
  `rα.len + rβ.len + 1` for `.comm tl tr` when `tl ≠ .leaf ∨ tr ≠ .leaf`.
* `Papers.arxiv_2404_00023.combineWitness` — realization of `combineRecipe` on any group `G`
  and normal subgroup tuple `N`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2404_00023

open Group

private theorem monotone_of_step_le {α : Type*} [Preorder α] {n : ℕ}
    {f : Fin (n + 1) → α} (hstep : ∀ k : Fin n, f k.castSucc ≤ f k.succ) : Monotone f := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hij' : i ≤ j := hij
  have h : ∀ (d : ℕ) (hd : i + d < n + 1), f ⟨i, hi⟩ ≤ f ⟨i + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have hd' : i + d < n := by omega
      exact (ih (by omega)).trans (hstep ⟨i + d, hd'⟩)
  have heq : (⟨j, hj⟩ : Fin (n + 1)) = ⟨i + (j - i), by omega⟩ :=
    Fin.ext (show j = i + (j - i) by omega)
  rw [heq]
  exact h (j - i) (by omega)

private theorem evalSubgroup_of_step_eq {t : OuterCommutatorTree} {G : Type*} [Group G]
    {N : Fin t.arity → Subgroup G} {s₁ s₂ : LinearStepRecipe t} (hs : s₁ = s₂) :
    s₁.word.evalSubgroup (fun i ↦ (s₁.primaryTerms i).evalSubgroup N)
      (fun j ↦ (s₁.auxTerms j).evalSubgroup N) =
    s₂.word.evalSubgroup (fun i ↦ (s₂.primaryTerms i).evalSubgroup N)
      (fun j ↦ (s₂.auxTerms j).evalSubgroup N) := by
  subst hs
  rfl

private theorem linearAtSlot_of_step_eq {t : OuterCommutatorTree} {G : Type*} [Group G]
    {N : Fin t.arity → Subgroup G} {s₁ s₂ : LinearStepRecipe t} (hs : s₁ = s₂)
    {K : Subgroup G} [K.Normal]
    (h : IsLinearAtSlotMod s₂.word s₂.linSlot
      (fun i ↦ (s₂.primaryTerms i).evalSubgroup N)
      (fun j ↦ (s₂.auxTerms j).evalSubgroup N) K) :
    IsLinearAtSlotMod s₁.word s₁.linSlot
      (fun i ↦ (s₁.primaryTerms i).evalSubgroup N)
      (fun j ↦ (s₁.auxTerms j).evalSubgroup N) K := by
  subst hs
  exact h

private theorem mem_range_of_term_eq {r : ℕ} {t₁ t₂ : OuterCommutatorTerm r} (ht : t₁ = t₂)
    {a : Fin r} (ha : a ∈ Set.range t₂.vars) : a ∈ Set.range t₁.vars := by
  subst ht
  exact ha

private theorem height_pos_of_ne_leaf {t : OuterCommutatorTree} (ht : t ≠ .leaf) :
    0 < t.height := by
  by_contra h0
  have hzero : t.height = 0 := by omega
  exact ht (height_eq_zero_iff.mp hzero)

private theorem height_pos_max_of_ne_leaf {tl tr : OuterCommutatorTree}
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf) : 0 < max tl.height tr.height := by
  rcases hne with hl | hr
  · exact lt_of_lt_of_le (height_pos_of_ne_leaf hl) (le_max_left _ _)
  · exact lt_of_lt_of_le (height_pos_of_ne_leaf hr) (le_max_right _ _)

private theorem len_le_three_mul_pow {t : OuterCommutatorTree} (r : LinearSeriesRecipe t)
    {m : ℕ} (hm : 1 ≤ m) (ht : t.height ≤ m) :
    r.len ≤ 3 * 2 ^ (m - 1) - 1 := by
  have hbound := r.len_bound
  by_cases h0 : t.height = 0
  · simp only [h0, ↓reduceIte] at hbound
    have hpow : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  · simp only [h0, ↓reduceIte] at hbound
    have hpow2 : 2 ^ t.height = 2 * 2 ^ (t.height - 1) := by
      conv_lhs => rw [show t.height = (t.height - 1) + 1 from by omega, pow_succ']
    have hmono : 2 ^ (t.height - 1) ≤ 2 ^ (m - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem degree_le_of_step {t : OuterCommutatorTree} (r : LinearSeriesRecipe t)
    (k : Fin r.len) : (r.steps k).word.degree ≤ t.height - 1 := by
  have hd := (r.steps k).degree_le
  by_cases h0 : t.height = 0
  · simp only [h0, ↓reduceIte] at hd
    omega
  · simp only [h0, ↓reduceIte] at hd
    exact hd

/-! ### 1. Step Recipes for Bottom, Middle, and Top Segments -/

private def stepZero (tl tr : OuterCommutatorTree)
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf) : LinearStepRecipe (.comm tl tr) where
  word := .comm (.base tl) (.wrapLeft .leaf (.base tr))
  primaryTerms := projTerm (OuterCommutatorTree.comm tl tr).arity
  auxTerms := fun _ ↦ treeTerm (.comm tl tr)
  linSlot := .inr ⟨0, zero_lt_auxCount_bottom tl tr⟩
  degree_le := by
    have hpos := height_pos_max_of_ne_leaf hne
    have hht := OuterCommutatorTree.height_comm tl tr
    have hne0 : (OuterCommutatorTree.comm tl tr).height ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, ExtendedWord.degree_comm, ExtendedWord.degree_base,
      ExtendedWord.degree_wrapLeft, zero_add]
    omega
  primary_mem_range := fun a ↦ ⟨0, rfl⟩
  primary_height_le := fun _ ↦ by
    simp only [projTerm_tree, OuterCommutatorTree.height_leaf, zero_le]
  aux_height_le := fun _ ↦ by simp only [treeTerm_tree, le_rfl]

private def midPrimaryTerms (tl tr : OuterCommutatorTree) (sj : LinearStepRecipe tr) :
    Fin (OuterCommutatorTree.comm tl tr).arity →
      OuterCommutatorTerm (OuterCommutatorTree.comm tl tr).arity :=
  fun a ↦
    if h : a.1 < tl.arity then projTerm (OuterCommutatorTree.comm tl tr).arity a
    else liftRightTerm tl tr (sj.primaryTerms ⟨a.1 - tl.arity, by
      have ha : a.1 < tl.arity + tr.arity := by
        rw [← OuterCommutatorTree.arity_comm]
        exact a.2
      omega⟩)

private def midAuxTerms (tl tr : OuterCommutatorTree) (sj : LinearStepRecipe tr) :
    Fin (ExtendedWord.comm (.base tl) (.wrapLeft tl sj.word)).auxCount →
      OuterCommutatorTerm (OuterCommutatorTree.comm tl tr).arity :=
  fun m ↦
    if h : m.1 < tl.arity then
      projTerm (OuterCommutatorTree.comm tl tr).arity (Fin.castAdd tr.arity ⟨m.1, h⟩)
    else
      liftRightTerm tl tr (sj.auxTerms ⟨m.1 - tl.arity, by
        have hm : m.1 < 0 + (tl.arity + sj.word.auxCount) := by
          rw [← ExtendedWord.auxCount_base tl, ← ExtendedWord.auxCount_wrapLeft tl sj.word,
            ← ExtendedWord.auxCount_comm]
          exact m.2
        omega⟩)

private def stepMid (tl tr : OuterCommutatorTree) (rβ : LinearSeriesRecipe tr)
    (j : Fin rβ.len) (hne : tl ≠ .leaf ∨ tr ≠ .leaf) :
    LinearStepRecipe (.comm tl tr) :=
  let sj := rβ.steps j
  { word := .comm (.base tl) (.wrapLeft tl sj.word)
    primaryTerms := midPrimaryTerms tl tr sj
    auxTerms := midAuxTerms tl tr sj
    linSlot := commBaseLeftSlot tl (.wrapLeft tl sj.word) (wrapLeftSlot tl sj.word sj.linSlot)
    degree_le := by
      have hpos := height_pos_max_of_ne_leaf hne
      have hht := OuterCommutatorTree.height_comm tl tr
      have hne0 : (OuterCommutatorTree.comm tl tr).height ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, ExtendedWord.degree_comm, ExtendedWord.degree_base,
        ExtendedWord.degree_wrapLeft, zero_add]
      have hd := sj.degree_le
      by_cases hr0 : tr.height = 0
      · simp only [hr0, ↓reduceIte] at hd
        change sj.word.degree = 0 at hd
        omega
      · simp only [hr0, ↓reduceIte] at hd
        change sj.word.degree ≤ tr.height - 1 at hd
        omega
    primary_mem_range := fun a ↦ by
      by_cases h : a.1 < tl.arity
      · have hterm : midPrimaryTerms tl tr sj a =
            projTerm (OuterCommutatorTree.comm tl tr).arity a := by
          simp only [midPrimaryTerms, h, ↓reduceDIte]
        exact mem_range_of_term_eq hterm ⟨0, rfl⟩
      · have ha : a.1 < tl.arity + tr.arity := by
          rw [← OuterCommutatorTree.arity_comm]
          exact a.2
        let a' : Fin tr.arity := ⟨a.1 - tl.arity, by omega⟩
        have hterm : midPrimaryTerms tl tr sj a =
            liftRightTerm tl tr (sj.primaryTerms a') := by
          simp only [midPrimaryTerms, h, ↓reduceDIte]
          rfl
        obtain ⟨q, hq⟩ := sj.primary_mem_range a'
        refine mem_range_of_term_eq hterm ⟨q, ?_⟩
        rw [liftRightTerm_vars, hq]
        exact Fin.ext (show tl.arity + (a.1 - tl.arity) = a.1 by omega)
    primary_height_le := fun a ↦ by
      by_cases h : a.1 < tl.arity
      · simp only [midPrimaryTerms, h, ↓reduceDIte, projTerm_tree, OuterCommutatorTree.height_leaf,
          zero_le]
      · simp only [midPrimaryTerms, h, ↓reduceDIte, liftRightTerm_tree]
        have ha : a.1 < tl.arity + tr.arity := by
          rw [← OuterCommutatorTree.arity_comm]
          exact a.2
        have hle := sj.primary_height_le ⟨a.1 - tl.arity, by omega⟩
        rw [OuterCommutatorTree.height_comm]
        omega
    aux_height_le := fun m ↦ by
      by_cases h : m.1 < tl.arity
      · have hterm : midAuxTerms tl tr sj m =
            projTerm (OuterCommutatorTree.comm tl tr).arity (Fin.castAdd tr.arity ⟨m.1, h⟩) := by
          simp only [midAuxTerms, h, ↓reduceDIte]
        have htree : (projTerm (OuterCommutatorTree.comm tl tr).arity
            (Fin.castAdd tr.arity ⟨m.1, h⟩)).tree = .leaf :=
          projTerm_tree _ _
        rw [hterm, htree, OuterCommutatorTree.height_leaf]
        exact zero_le
      · simp only [midAuxTerms, h, ↓reduceDIte, liftRightTerm_tree]
        have hm : m.1 < 0 + (tl.arity + sj.word.auxCount) := by
          rw [← ExtendedWord.auxCount_base tl, ← ExtendedWord.auxCount_wrapLeft tl sj.word,
            ← ExtendedWord.auxCount_comm]
          exact m.2
        have hle := sj.aux_height_le ⟨m.1 - tl.arity, by omega⟩
        rw [OuterCommutatorTree.height_comm]
        omega }

private def topPrimaryTerms (tl tr : OuterCommutatorTree) (si : LinearStepRecipe tl) :
    Fin (OuterCommutatorTree.comm tl tr).arity →
      OuterCommutatorTerm (OuterCommutatorTree.comm tl tr).arity :=
  fun a ↦
    if h : a.1 < tl.arity then liftLeftTerm tl tr (si.primaryTerms ⟨a.1, h⟩)
    else projTerm (OuterCommutatorTree.comm tl tr).arity a

private def topAuxTerms (tl tr : OuterCommutatorTree) (si : LinearStepRecipe tl) :
    Fin (ExtendedWord.comm si.word (.base tr)).auxCount →
      OuterCommutatorTerm (OuterCommutatorTree.comm tl tr).arity :=
  fun m ↦
    liftLeftTerm tl tr (si.auxTerms ⟨m.1, by
      have hm : m.1 < si.word.auxCount + 0 := by
        rw [← ExtendedWord.auxCount_base tr, ← ExtendedWord.auxCount_comm]
        exact m.2
      omega⟩)

private def stepTop (tl tr : OuterCommutatorTree) (rα : LinearSeriesRecipe tl)
    (i : Fin rα.len) (hne : tl ≠ .leaf ∨ tr ≠ .leaf) :
    LinearStepRecipe (.comm tl tr) :=
  let si := rα.steps i
  { word := .comm si.word (.base tr)
    primaryTerms := topPrimaryTerms tl tr si
    auxTerms := topAuxTerms tl tr si
    linSlot := commBaseRightSlot tr si.word si.linSlot
    degree_le := by
      have hpos := height_pos_max_of_ne_leaf hne
      have hht := OuterCommutatorTree.height_comm tl tr
      have hne0 : (OuterCommutatorTree.comm tl tr).height ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, ExtendedWord.degree_comm, ExtendedWord.degree_base, add_zero]
      have hd : si.word.degree ≤ tl.height - 1 := degree_le_of_step rα i
      omega
    primary_mem_range := fun a ↦ by
      by_cases h : a.1 < tl.arity
      · have hterm : topPrimaryTerms tl tr si a =
            liftLeftTerm tl tr (si.primaryTerms ⟨a.1, h⟩) := by
          simp only [topPrimaryTerms, h, ↓reduceDIte]
        obtain ⟨q, hq⟩ := si.primary_mem_range ⟨a.1, h⟩
        refine mem_range_of_term_eq hterm ⟨q, ?_⟩
        rw [liftLeftTerm_vars, hq]
        exact Fin.ext rfl
      · have hterm : topPrimaryTerms tl tr si a =
            projTerm (OuterCommutatorTree.comm tl tr).arity a := by
          simp only [topPrimaryTerms, h, ↓reduceDIte]
        exact mem_range_of_term_eq hterm ⟨0, rfl⟩
    primary_height_le := fun a ↦ by
      by_cases h : a.1 < tl.arity
      · simp only [topPrimaryTerms, h, ↓reduceDIte, liftLeftTerm_tree]
        have hle := si.primary_height_le ⟨a.1, h⟩
        rw [OuterCommutatorTree.height_comm]
        omega
      · simp only [topPrimaryTerms, h, ↓reduceDIte, projTerm_tree, OuterCommutatorTree.height_leaf,
          zero_le]
    aux_height_le := fun m ↦ by
      dsimp only [topAuxTerms]
      simp only [liftLeftTerm_tree]
      have hm : m.1 < si.word.auxCount + 0 := by
        rw [← ExtendedWord.auxCount_base tr, ← ExtendedWord.auxCount_comm]
        exact m.2
      have hle := si.aux_height_le ⟨m.1, by omega⟩
      rw [OuterCommutatorTree.height_comm]
      omega }

/-! ### 2. Combined Recipe and Witness for Height `≥ 2` -/

/-- Inductive combination recipe for `.comm tl tr` when `tl ≠ .leaf ∨ tr ≠ .leaf`
(Theorem 1.1 of `arXiv:2404.00023`). -/
def combineRecipe (tl tr : OuterCommutatorTree)
    (rα : LinearSeriesRecipe tl) (rβ : LinearSeriesRecipe tr)
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf) : LinearSeriesRecipe (.comm tl tr) where
  len := rα.len + rβ.len + 1
  len_pos := by omega
  len_bound := by
    have hpos := height_pos_max_of_ne_leaf hne
    have hht := OuterCommutatorTree.height_comm tl tr
    have hne0 : (OuterCommutatorTree.comm tl tr).height ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    have hm : 1 ≤ max tl.height tr.height := hpos
    have ha := len_le_three_mul_pow rα hm (le_max_left _ _)
    have hb := len_le_three_mul_pow rβ hm (le_max_right _ _)
    have hpow_pos : 1 ≤ 2 ^ (max tl.height tr.height - 1) := Nat.one_le_pow _ _ (by decide)
    have hpow2 : 2 ^ (1 + max tl.height tr.height) = 2 * 2 ^ max tl.height tr.height := by
      rw [pow_add, pow_one]
    have hpowm : 2 ^ max tl.height tr.height = 2 * 2 ^ (max tl.height tr.height - 1) := by
      conv_lhs =>
        rw [show max tl.height tr.height = (max tl.height tr.height - 1) + 1 from by omega,
          pow_succ']
    rw [hht, show 1 + max tl.height tr.height - 1 = max tl.height tr.height from by omega,
      hpow2, hpowm]
    omega
  steps := fun k ↦
    if hk0 : k.1 = 0 then stepZero tl tr hne
    else if hk1 : k.1 ≤ rβ.len then
      stepMid tl tr rβ ⟨k.1 - 1, by omega⟩ hne
    else
      stepTop tl tr rα ⟨k.1 - (rβ.len + 1), by have hk := k.2; omega⟩ hne

private theorem combineRecipe_len (tl tr : OuterCommutatorTree)
    (rα : LinearSeriesRecipe tl) (rβ : LinearSeriesRecipe tr)
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf) :
    (combineRecipe tl tr rα rβ hne).len = rα.len + rβ.len + 1 :=
  rfl

private theorem combineRecipe_step_zero (tl tr : OuterCommutatorTree)
    (rα : LinearSeriesRecipe tl) (rβ : LinearSeriesRecipe tr)
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf) (k : Fin (combineRecipe tl tr rα rβ hne).len)
    (hk0 : k.1 = 0) :
    (combineRecipe tl tr rα rβ hne).steps k = stepZero tl tr hne := by
  dsimp only [combineRecipe]
  simp only [hk0, ↓reduceDIte]

private theorem combineRecipe_step_mid (tl tr : OuterCommutatorTree)
    (rα : LinearSeriesRecipe tl) (rβ : LinearSeriesRecipe tr)
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf) (k : Fin (combineRecipe tl tr rα rβ hne).len)
    (hk0 : k.1 ≠ 0) (hk1 : k.1 ≤ rβ.len) :
    (combineRecipe tl tr rα rβ hne).steps k =
      stepMid tl tr rβ ⟨k.1 - 1, by omega⟩ hne := by
  dsimp only [combineRecipe]
  simp only [hk0, ↓reduceDIte, hk1]

private theorem combineRecipe_step_top (tl tr : OuterCommutatorTree)
    (rα : LinearSeriesRecipe tl) (rβ : LinearSeriesRecipe tr)
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf) (k : Fin (combineRecipe tl tr rα rβ hne).len)
    (hk0 : k.1 ≠ 0) (hk1 : ¬ k.1 ≤ rβ.len) :
    (combineRecipe tl tr rα rβ hne).steps k =
      stepTop tl tr rα ⟨k.1 - (rβ.len + 1), by
        have hk : k.1 < rα.len + rβ.len + 1 := k.2
        omega⟩ hne := by
  dsimp only [combineRecipe]
  simp only [hk0, ↓reduceDIte, hk1]

private theorem midPrimaryTerms_castAdd {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (sj : LinearStepRecipe tr) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (j : Fin tl.arity) :
    (midPrimaryTerms tl tr sj (Fin.castAdd tr.arity j)).evalSubgroup N =
      N (Fin.castAdd tr.arity j) := by
  dsimp only [midPrimaryTerms]
  simp only [Fin.val_castAdd, j.2, ↓reduceDIte]
  rfl

private theorem midPrimaryTerms_natAdd {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (sj : LinearStepRecipe tr) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (k : Fin tr.arity) :
    (midPrimaryTerms tl tr sj (Fin.natAdd tl.arity k)).evalSubgroup N =
      (sj.primaryTerms k).evalSubgroup (fun k' ↦ N (Fin.natAdd tl.arity k')) := by
  dsimp only [midPrimaryTerms]
  have hnot : ¬ (Fin.natAdd tl.arity k).1 < tl.arity := by simp
  simp only [hnot, ↓reduceDIte, liftRightTerm_evalSubgroup]
  have hk : (⟨(Fin.natAdd tl.arity k).1 - tl.arity, by
      have hval : (Fin.natAdd tl.arity k).1 = tl.arity + k.1 := Fin.val_natAdd tl.arity k
      have hk2 : k.1 < tr.arity := k.2
      omega⟩ : Fin tr.arity) = k := Fin.ext (by simp)
  rw [hk]

private theorem midAuxTerms_lt (tl tr : OuterCommutatorTree) (sj : LinearStepRecipe tr)
    (m : Fin (ExtendedWord.comm (.base tl) (.wrapLeft tl sj.word)).auxCount)
    (h : m.1 < tl.arity) :
    midAuxTerms tl tr sj m =
      projTerm (OuterCommutatorTree.comm tl tr).arity (Fin.castAdd tr.arity ⟨m.1, h⟩) := by
  simp only [midAuxTerms, h, ↓reduceDIte]

private theorem midAuxTerms_ge (tl tr : OuterCommutatorTree) (sj : LinearStepRecipe tr)
    (m : Fin (ExtendedWord.comm (.base tl) (.wrapLeft tl sj.word)).auxCount)
    (h : ¬ m.1 < tl.arity) (hm : m.1 - tl.arity < sj.word.auxCount) :
    midAuxTerms tl tr sj m =
      liftRightTerm tl tr (sj.auxTerms ⟨m.1 - tl.arity, hm⟩) := by
  simp only [midAuxTerms, h, ↓reduceDIte]

private theorem midAuxTerms_natAdd_castAdd {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (sj : LinearStepRecipe tr) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (i : Fin tl.arity) :
    (midAuxTerms tl tr sj (Fin.natAdd (ExtendedWord.base tl).auxCount
      (Fin.castAdd sj.word.auxCount i))).evalSubgroup N =
      N (Fin.castAdd tr.arity i) := by
  have hbase : (ExtendedWord.base tl).auxCount = 0 := ExtendedWord.auxCount_base tl
  have hlt : (Fin.natAdd (ExtendedWord.base tl).auxCount
      (Fin.castAdd sj.word.auxCount i)).1 < tl.arity := by
    rw [Fin.val_natAdd, Fin.val_castAdd, hbase]
    omega
  refine (congrArg (fun t ↦ OuterCommutatorTerm.evalSubgroup t N)
    (midAuxTerms_lt tl tr sj _ hlt)).trans ?_
  have hi : (⟨(Fin.natAdd (ExtendedWord.base tl).auxCount
      (Fin.castAdd sj.word.auxCount i)).1, hlt⟩ : Fin tl.arity) = i :=
    Fin.ext (by rw [Fin.val_natAdd, Fin.val_castAdd, hbase, zero_add])
  rw [hi]
  rfl

private theorem midAuxTerms_natAdd_natAdd {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (sj : LinearStepRecipe tr) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (k : Fin sj.word.auxCount) :
    (midAuxTerms tl tr sj (Fin.natAdd (ExtendedWord.base tl).auxCount
      (Fin.natAdd tl.arity k))).evalSubgroup N =
      (sj.auxTerms k).evalSubgroup (fun k' ↦ N (Fin.natAdd tl.arity k')) := by
  have hbase : (ExtendedWord.base tl).auxCount = 0 := ExtendedWord.auxCount_base tl
  have hnot : ¬ (Fin.natAdd (ExtendedWord.base tl).auxCount
      (Fin.natAdd tl.arity k)).1 < tl.arity := by
    rw [Fin.val_natAdd, Fin.val_natAdd, hbase]
    omega
  have hsub : (Fin.natAdd (ExtendedWord.base tl).auxCount
      (Fin.natAdd tl.arity k)).1 - tl.arity < sj.word.auxCount := by
    have hval1 := Fin.val_natAdd (ExtendedWord.base tl).auxCount (Fin.natAdd tl.arity k)
    have hval2 := Fin.val_natAdd tl.arity k
    have hk2 : k.1 < sj.word.auxCount := k.2
    omega
  refine (congrArg (fun t ↦ OuterCommutatorTerm.evalSubgroup t N)
    (midAuxTerms_ge tl tr sj _ hnot hsub)).trans ?_
  rw [liftRightTerm_evalSubgroup]
  have hk : (⟨(Fin.natAdd (ExtendedWord.base tl).auxCount
      (Fin.natAdd tl.arity k)).1 - tl.arity, hsub⟩ : Fin sj.word.auxCount) = k :=
    Fin.ext (by
      have hval1 := Fin.val_natAdd (ExtendedWord.base tl).auxCount (Fin.natAdd tl.arity k)
      have hval2 := Fin.val_natAdd tl.arity k
      change (Fin.natAdd (ExtendedWord.base tl).auxCount (Fin.natAdd tl.arity k)).1 - tl.arity =
        k.1
      omega)
  rw [hk]

private theorem topPrimaryTerms_castAdd {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (si : LinearStepRecipe tl) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (j : Fin tl.arity) :
    (topPrimaryTerms tl tr si (Fin.castAdd tr.arity j)).evalSubgroup N =
      (si.primaryTerms j).evalSubgroup (fun j' ↦ N (Fin.castAdd tr.arity j')) := by
  dsimp only [topPrimaryTerms]
  simp only [Fin.val_castAdd, j.2, ↓reduceDIte, liftLeftTerm_evalSubgroup]

private theorem topPrimaryTerms_natAdd {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (si : LinearStepRecipe tl) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (k : Fin tr.arity) :
    (topPrimaryTerms tl tr si (Fin.natAdd tl.arity k)).evalSubgroup N =
      N (Fin.natAdd tl.arity k) := by
  dsimp only [topPrimaryTerms]
  have hnot : ¬ (Fin.natAdd tl.arity k).1 < tl.arity := by simp
  simp only [hnot, ↓reduceDIte]
  rfl

private theorem topAuxTerms_castAdd {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (si : LinearStepRecipe tl) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (j : Fin si.word.auxCount) :
    (topAuxTerms tl tr si (Fin.castAdd (ExtendedWord.base tr).auxCount j)).evalSubgroup N =
      (si.auxTerms j).evalSubgroup (fun j' ↦ N (Fin.castAdd tr.arity j')) := by
  dsimp only [topAuxTerms]
  simp only [liftLeftTerm_evalSubgroup]
  have hj : (⟨(Fin.castAdd (ExtendedWord.base tr).auxCount j).1, by
      have hval := Fin.val_castAdd (ExtendedWord.base tr).auxCount j
      have hj2 : j.1 < si.word.auxCount := j.2
      omega⟩ : Fin si.word.auxCount) = j := Fin.ext rfl
  rw [hj]

private theorem midStep_evalSubgroup {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (sj : LinearStepRecipe tr) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G) :
    let Nl := fun j ↦ N (Fin.castAdd tr.arity j)
    let Nr := fun k ↦ N (Fin.natAdd tl.arity k)
    let MXβ := fun k ↦ (sj.primaryTerms k).evalSubgroup Nr
    let MYβ := fun q ↦ (sj.auxTerms q).evalSubgroup Nr
    (ExtendedWord.comm (.base tl) (.wrapLeft tl sj.word)).evalSubgroup
        (fun i ↦ (midPrimaryTerms tl tr sj i).evalSubgroup N)
        (fun m ↦ (midAuxTerms tl tr sj m).evalSubgroup N) =
      ⁅tl.evalSubgroup Nl, ⁅tl.evalSubgroup Nl, sj.word.evalSubgroup MXβ MYβ⁆⁆ := by
  intro Nl Nr MXβ MYβ
  rw [ExtendedWord.evalSubgroup_comm, ExtendedWord.evalSubgroup_base,
    ExtendedWord.evalSubgroup_wrapLeft]
  refine congrArg₂ (fun X Y : Subgroup G ↦ ⁅X, Y⁆) ?_ ?_
  · congr 1
    funext j
    exact midPrimaryTerms_castAdd tl tr sj N j
  · refine congrArg₂ (fun X Y : Subgroup G ↦ ⁅X, Y⁆) ?_ ?_
    · congr 1
      funext i
      exact midAuxTerms_natAdd_castAdd tl tr sj N i
    · congr 1
      · funext k
        exact midPrimaryTerms_natAdd tl tr sj N k
      · funext q
        exact midAuxTerms_natAdd_natAdd tl tr sj N q

private theorem topStep_evalSubgroup {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    (si : LinearStepRecipe tl) (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G) :
    let Nl := fun j ↦ N (Fin.castAdd tr.arity j)
    let Nr := fun k ↦ N (Fin.natAdd tl.arity k)
    let MXα := fun j ↦ (si.primaryTerms j).evalSubgroup Nl
    let MYα := fun q ↦ (si.auxTerms q).evalSubgroup Nl
    (ExtendedWord.comm si.word (.base tr)).evalSubgroup
        (fun i ↦ (topPrimaryTerms tl tr si i).evalSubgroup N)
        (fun m ↦ (topAuxTerms tl tr si m).evalSubgroup N) =
      ⁅si.word.evalSubgroup MXα MYα, tr.evalSubgroup Nr⁆ := by
  intro Nl Nr MXα MYα
  rw [ExtendedWord.evalSubgroup_comm, ExtendedWord.evalSubgroup_base]
  refine congrArg₂ (fun X Y : Subgroup G ↦ ⁅X, Y⁆) ?_ ?_
  · have hX : (fun j ↦ (topPrimaryTerms tl tr si (Fin.castAdd tr.arity j)).evalSubgroup N) =
        MXα :=
      funext fun j ↦ topPrimaryTerms_castAdd tl tr si N j
    have hY : (fun q ↦ (topAuxTerms tl tr si
        (Fin.castAdd (ExtendedWord.base tr).auxCount q)).evalSubgroup N) = MYα :=
      funext fun q ↦ topAuxTerms_castAdd tl tr si N q
    rw [hX, hY]
  · congr 1
    funext k
    exact topPrimaryTerms_natAdd tl tr si N k

private theorem evalSubgroup_left_normal {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal) :
    (tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q)).Normal :=
  OuterCommutatorTree.evalSubgroup_normal tl _ fun _ ↦ hN _

private theorem evalSubgroup_right_normal {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal) :
    (tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)).Normal :=
  OuterCommutatorTree.evalSubgroup_normal tr _ fun _ ↦ hN _

private theorem evalSubgroup_comm_normal {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal) :
    ((OuterCommutatorTree.comm tl tr).evalSubgroup N).Normal :=
  OuterCommutatorTree.evalSubgroup_normal _ N hN

private def midSeriesU {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rβ : LinearSeriesRecipe tr}
    (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k))) :
    Fin (rβ.len + 1) → Subgroup G :=
  fun j ↦
    ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q), Wβ.series j⁆ ⊔
      ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
        tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆

private theorem midSeriesU_normal {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rβ : LinearSeriesRecipe tr}
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k)))
    (j : Fin (rβ.len + 1)) : (midSeriesU tl tr N Wβ j).Normal := by
  have _ := evalSubgroup_left_normal tl tr hN
  have _ := evalSubgroup_right_normal tl tr hN
  have _ := evalSubgroup_comm_normal tl tr hN
  have _ : (Wβ.series j).Normal := Wβ.normal j
  dsimp only [midSeriesU]
  infer_instance

private theorem midSeriesU_zero {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rβ : LinearSeriesRecipe tr}
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k))) :
    midSeriesU tl tr N Wβ 0 =
      ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
        tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆ := by
  have _ := evalSubgroup_left_normal tl tr hN
  have _ := evalSubgroup_right_normal tl tr hN
  have _ := evalSubgroup_comm_normal tl tr hN
  dsimp only [midSeriesU]
  rw [Wβ.bot_eq]
  have hW_eq : (OuterCommutatorTree.comm tl tr).evalSubgroup N =
      ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
        tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆ :=
    OuterCommutatorTree.evalSubgroup_comm tl tr N
  have hBBA :
      ⁅⁅tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q),
          tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆,
        tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q)⁆ ≤
      ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
        tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆ := by
    refine Subgroup.commutator_commutator_le_of_rotate ?_ ?_
    · rw [Subgroup.commutator_comm
          (tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q))
          (tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q)),
        ← hW_eq]
    · rw [← hW_eq]
  have hABB :
      ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
        ⁅tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q),
          tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆⁆ ≤
      ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
        tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆ := by
    rw [Subgroup.commutator_comm]
    exact hBBA
  exact sup_of_le_right hABB

private theorem midSeriesU_top {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rβ : LinearSeriesRecipe tr}
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k))) :
    midSeriesU tl tr N Wβ ⟨rβ.len, Nat.lt_succ_self _⟩ =
      (OuterCommutatorTree.comm tl tr).evalSubgroup N := by
  have _ := evalSubgroup_right_normal tl tr hN
  have _ := evalSubgroup_comm_normal tl tr hN
  dsimp only [midSeriesU]
  rw [Wβ.top_eq, ← OuterCommutatorTree.evalSubgroup_comm tl tr N]
  exact sup_of_le_left (Subgroup.commutator_le_left _ _)

private theorem midSeriesU_step {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rβ : LinearSeriesRecipe tr}
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k)))
    (j : Fin rβ.len) :
    let Nr := fun k ↦ N (Fin.natAdd tl.arity k)
    let sj := rβ.steps j
    let MXβ := fun k ↦ (sj.primaryTerms k).evalSubgroup Nr
    let MYβ := fun q ↦ (sj.auxTerms q).evalSubgroup Nr
    ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q), sj.word.evalSubgroup MXβ MYβ⁆ ⊔
        midSeriesU tl tr N Wβ j.castSucc =
      midSeriesU tl tr N Wβ j.succ := by
  intro Nr sj MXβ MYβ
  have hNr : ∀ k, (Nr k).Normal := fun k ↦ hN _
  have _ := evalSubgroup_left_normal tl tr hN
  have hMXβ : ∀ k, (MXβ k).Normal := fun k ↦
    OuterCommutatorTerm.evalSubgroup_normal (sj.primaryTerms k) Nr hNr
  have hMYβ : ∀ q, (MYβ q).Normal := fun q ↦
    OuterCommutatorTerm.evalSubgroup_normal (sj.auxTerms q) Nr hNr
  have _ : (sj.word.evalSubgroup MXβ MYβ).Normal :=
    ExtendedWord.evalSubgroup_normal sj.word MXβ MYβ hMXβ hMYβ
  have _ : (Wβ.series j.castSucc).Normal := Wβ.normal j.castSucc
  dsimp only [midSeriesU]
  rw [← Wβ.section_eq j, Subgroup.commutator_sup_left _ _ (Wβ.series j.castSucc), sup_assoc]

private def combineSeries {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rα : LinearSeriesRecipe tl} {rβ : LinearSeriesRecipe tr}
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf)
    (N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G)
    (Wα : LinearSeriesWitness tl rα (fun j ↦ N (Fin.castAdd tr.arity j)))
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k))) :
    Fin ((combineRecipe tl tr rα rβ hne).len + 1) → Subgroup G :=
  fun k ↦
    let A := tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q)
    let B := tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)
    let W := (OuterCommutatorTree.comm tl tr).evalSubgroup N
    if k.1 = 0 then ⁅W, W⁆
    else if hk1 : k.1 ≤ rβ.len + 1 then
      ⁅A, midSeriesU tl tr N Wβ ⟨k.1 - 1, by omega⟩⁆ ⊔ ⁅W, W⁆
    else
      ⁅Wα.series ⟨k.1 - (rβ.len + 1), by
        have hk : k.1 < rα.len + rβ.len + 2 := k.2
        omega⟩, B⁆ ⊔ ⁅A, W⁆

private theorem combineSeries_normal {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rα : LinearSeriesRecipe tl} {rβ : LinearSeriesRecipe tr}
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf)
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wα : LinearSeriesWitness tl rα (fun j ↦ N (Fin.castAdd tr.arity j)))
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k)))
    (k : Fin ((combineRecipe tl tr rα rβ hne).len + 1)) :
    (combineSeries tl tr hne N Wα Wβ k).Normal := by
  have _ := evalSubgroup_left_normal tl tr hN
  have _ := evalSubgroup_right_normal tl tr hN
  have _ := evalSubgroup_comm_normal tl tr hN
  by_cases hk0 : k.1 = 0
  · simp only [combineSeries, hk0, ↓reduceIte]; infer_instance
  · by_cases hk1 : k.1 ≤ rβ.len + 1
    · simp only [combineSeries, hk0, ↓reduceIte, hk1, ↓reduceDIte]
      have _ := midSeriesU_normal tl tr hN Wβ ⟨k.1 - 1, by omega⟩
      infer_instance
    · simp only [combineSeries, hk0, ↓reduceIte, hk1, ↓reduceDIte]
      have hk : k.1 < rα.len + rβ.len + 2 := k.2
      have _ := Wα.normal ⟨k.1 - (rβ.len + 1), by omega⟩
      infer_instance

private theorem combineSeries_top_mid {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rα : LinearSeriesRecipe tl} {rβ : LinearSeriesRecipe tr}
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf)
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wα : LinearSeriesWitness tl rα (fun j ↦ N (Fin.castAdd tr.arity j)))
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k)))
    (k : Fin ((combineRecipe tl tr rα rβ hne).len + 1)) (hk : k.1 = rβ.len + 1) :
    combineSeries tl tr hne N Wα Wβ k =
      ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
        (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
  have _ := evalSubgroup_left_normal tl tr hN
  have _ := evalSubgroup_right_normal tl tr hN
  have hk0 : k.1 ≠ 0 := by omega
  have hk1 : k.1 ≤ rβ.len + 1 := by omega
  simp only [combineSeries, hk0, ↓reduceIte, hk1, ↓reduceDIte]
  have hidx : (⟨k.1 - 1, by omega⟩ : Fin (rβ.len + 1)) = ⟨rβ.len, Nat.lt_succ_self _⟩ :=
    Fin.ext (show k.1 - 1 = rβ.len by omega)
  rw [hidx, midSeriesU_top tl tr hN Wβ]
  have hW_leA : (OuterCommutatorTree.comm tl tr).evalSubgroup N ≤
      tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q) := by
    rw [OuterCommutatorTree.evalSubgroup_comm]
    exact Subgroup.commutator_le_left _ _
  exact sup_of_le_left (Subgroup.commutator_mono hW_leA le_rfl)

private theorem combineSeries_bot_top {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rα : LinearSeriesRecipe tl}
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wα : LinearSeriesWitness tl rα (fun j ↦ N (Fin.castAdd tr.arity j))) :
    ⁅Wα.series 0, tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆ ⊔
        ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
          (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ =
      ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
        (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
  have _ := evalSubgroup_left_normal tl tr hN
  have _ := evalSubgroup_right_normal tl tr hN
  have _ := evalSubgroup_comm_normal tl tr hN
  have hW_eq := OuterCommutatorTree.evalSubgroup_comm tl tr N
  rw [Wα.bot_eq]
  have hAAB :
      ⁅⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
          tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q)⁆,
        tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆ ≤
      ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
        (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
    refine Subgroup.commutator_commutator_le_of_rotate ?_ ?_
    · rw [← hW_eq, Subgroup.commutator_comm]
    · rw [Subgroup.commutator_comm
          (tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q))
          (tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q)),
        ← hW_eq, Subgroup.commutator_comm]
  exact sup_of_le_right hAAB

private theorem combineWitness_section_eq {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rα : LinearSeriesRecipe tl} {rβ : LinearSeriesRecipe tr}
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf)
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wα : LinearSeriesWitness tl rα (fun j ↦ N (Fin.castAdd tr.arity j)))
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k)))
    (k : Fin (combineRecipe tl tr rα rβ hne).len) :
    let s := (combineRecipe tl tr rα rβ hne).steps k
    let MX := fun i ↦ (s.primaryTerms i).evalSubgroup N
    let MY := fun j ↦ (s.auxTerms j).evalSubgroup N
    s.word.evalSubgroup MX MY ⊔ combineSeries tl tr hne N Wα Wβ k.castSucc =
      combineSeries tl tr hne N Wα Wβ k.succ := by
  intro s MX MY
  have hNl : ∀ q, (N (Fin.castAdd tr.arity q)).Normal := fun q ↦ hN _
  have hNr : ∀ q, (N (Fin.natAdd tl.arity q)).Normal := fun q ↦ hN _
  have _ : (tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q)).Normal :=
    OuterCommutatorTree.evalSubgroup_normal tl _ hNl
  have _ : (tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)).Normal :=
    OuterCommutatorTree.evalSubgroup_normal tr _ hNr
  by_cases hk0 : k.1 = 0
  · have hs := combineRecipe_step_zero tl tr rα rβ hne k hk0
    rw [evalSubgroup_of_step_eq (N := N) hs]
    have hk_cs0 : k.castSucc.1 = 0 := hk0
    have hk_s0 : k.succ.1 ≠ 0 := by simp [hk0]
    have hk_s1 : k.succ.1 ≤ rβ.len + 1 := by
      have hp := rβ.len_pos
      change k.1 + 1 ≤ rβ.len + 1
      omega
    have hVcs : combineSeries tl tr hne N Wα Wβ k.castSucc =
        ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
          (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
      simp only [combineSeries, hk_cs0, ↓reduceIte]
    have hVs : combineSeries tl tr hne N Wα Wβ k.succ =
        ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
          ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
            tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆⁆ ⊔
        ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
          (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
      simp only [combineSeries, hk_s0, ↓reduceIte, hk_s1, ↓reduceDIte]
      have hidx : (⟨k.succ.1 - 1, by omega⟩ : Fin (rβ.len + 1)) = 0 :=
        Fin.ext (by change (k.1 + 1) - 1 = 0; omega)
      rw [hidx, midSeriesU_zero tl tr hN Wβ]
    rw [hVcs, hVs]
    dsimp only [stepZero]
    rw [ExtendedWord.evalSubgroup_comm, ExtendedWord.evalSubgroup_base,
      ExtendedWord.evalSubgroup_wrapLeft, ExtendedWord.evalSubgroup_base]
    refine congrArg₂ (· ⊔ ·) (congrArg₂ (fun X Y : Subgroup G ↦ ⁅X, Y⁆) ?_ ?_) rfl
    · rfl
    · refine congrArg₂ (fun X Y : Subgroup G ↦ ⁅X, Y⁆) ?_ rfl
      rw [OuterCommutatorTree.evalSubgroup_leaf, treeTerm_evalSubgroup]
  · by_cases hk1 : k.1 ≤ rβ.len
    · let j : Fin rβ.len := ⟨k.1 - 1, by omega⟩
      have hs := combineRecipe_step_mid tl tr rα rβ hne k hk0 hk1
      rw [evalSubgroup_of_step_eq (N := N) hs]
      dsimp only [stepMid]
      rw [midStep_evalSubgroup tl tr (rβ.steps j) N]
      have hk_cs0 : k.castSucc.1 ≠ 0 := hk0
      have hk_cs1 : k.castSucc.1 ≤ rβ.len + 1 := by change k.1 ≤ rβ.len + 1; omega
      have hk_s0 : k.succ.1 ≠ 0 := by simp
      have hk_s1 : k.succ.1 ≤ rβ.len + 1 := by change k.1 + 1 ≤ rβ.len + 1; omega
      have hVcs : combineSeries tl tr hne N Wα Wβ k.castSucc =
          ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
            midSeriesU tl tr N Wβ j.castSucc⁆ ⊔
          ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
            (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
        simp only [combineSeries, hk_cs0, ↓reduceIte, hk_cs1, ↓reduceDIte]
        rfl
      have hVs : combineSeries tl tr hne N Wα Wβ k.succ =
          ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
            midSeriesU tl tr N Wβ j.succ⁆ ⊔
          ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
            (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
        simp only [combineSeries, hk_s0, ↓reduceIte, hk_s1, ↓reduceDIte]
        have hidx : (⟨k.succ.1 - 1, by omega⟩ : Fin (rβ.len + 1)) = j.succ :=
          Fin.ext (by change (k.1 + 1) - 1 = (k.1 - 1) + 1; omega)
        rw [hidx]
      rw [hVcs, hVs, ← midSeriesU_step tl tr hN Wβ j]
      let sj := rβ.steps j
      have hMXβ : ∀ q, ((sj.primaryTerms q).evalSubgroup _).Normal := fun q ↦
        OuterCommutatorTerm.evalSubgroup_normal (sj.primaryTerms q) _ hNr
      have hMYβ : ∀ q, ((sj.auxTerms q).evalSubgroup _).Normal := fun q ↦
        OuterCommutatorTerm.evalSubgroup_normal (sj.auxTerms q) _ hNr
      have _ := ExtendedWord.evalSubgroup_normal sj.word _ _ hMXβ hMYβ
      have _ := midSeriesU_normal tl tr hN Wβ j.castSucc
      rw [Subgroup.commutator_sup_left _ _ (midSeriesU tl tr N Wβ j.castSucc), sup_assoc]
    · have hk_lt : k.1 < rα.len + rβ.len + 1 := by
        rw [← combineRecipe_len tl tr rα rβ hne]; exact k.2
      let i : Fin rα.len := ⟨k.1 - (rβ.len + 1), by omega⟩
      have hs := combineRecipe_step_top tl tr rα rβ hne k hk0 hk1
      rw [evalSubgroup_of_step_eq (N := N) hs]
      dsimp only [stepTop]
      rw [topStep_evalSubgroup tl tr (rα.steps i) N]
      have hk_s0 : k.succ.1 ≠ 0 := by simp
      have hk_s1 : ¬ k.succ.1 ≤ rβ.len + 1 := by change ¬ (k.1 + 1 ≤ rβ.len + 1); omega
      have hVs : combineSeries tl tr hne N Wα Wβ k.succ =
          ⁅Wα.series i.succ, tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆ ⊔
          ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
            (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
        simp only [combineSeries, hk_s0, ↓reduceIte, hk_s1, ↓reduceDIte]
        have hidx : (⟨k.succ.1 - (rβ.len + 1), by
            have hks : k.1 + 1 < rα.len + rβ.len + 2 := by omega
            change (k.1 + 1) - (rβ.len + 1) < rα.len + 1
            omega⟩ : Fin (rα.len + 1)) = i.succ :=
          Fin.ext (by change (k.1 + 1) - (rβ.len + 1) = (k.1 - (rβ.len + 1)) + 1; omega)
        rw [hidx]
      have hVcs : combineSeries tl tr hne N Wα Wβ k.castSucc =
          ⁅Wα.series i.castSucc, tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)⁆ ⊔
          ⁅tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q),
            (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
        by_cases hkeq : k.1 = rβ.len + 1
        · rw [combineSeries_top_mid tl tr hne hN Wα Wβ k.castSucc hkeq]
          have hi0 : i.castSucc = 0 := Fin.ext (by change k.1 - (rβ.len + 1) = 0; omega)
          rw [hi0, combineSeries_bot_top tl tr hN Wα]
        · have hk_cs0 : k.castSucc.1 ≠ 0 := hk0
          have hk_cs1 : ¬ k.castSucc.1 ≤ rβ.len + 1 := by
            change ¬ (k.1 ≤ rβ.len + 1); omega
          simp only [combineSeries, hk_cs0, ↓reduceIte, hk_cs1, ↓reduceDIte]
          rfl
      rw [hVcs, hVs, ← Wα.section_eq i]
      let si := rα.steps i
      have hMXα : ∀ q, ((si.primaryTerms q).evalSubgroup _).Normal := fun q ↦
        OuterCommutatorTerm.evalSubgroup_normal (si.primaryTerms q) _ hNl
      have hMYα : ∀ q, ((si.auxTerms q).evalSubgroup _).Normal := fun q ↦
        OuterCommutatorTerm.evalSubgroup_normal (si.auxTerms q) _ hNl
      have _ := ExtendedWord.evalSubgroup_normal si.word _ _ hMXα hMYα
      have _ := Wα.normal i.castSucc
      rw [Subgroup.commutator_sup_right _ (Wα.series i.castSucc), sup_assoc]

private theorem combineWitness_linear_mid {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rα : LinearSeriesRecipe tl} {rβ : LinearSeriesRecipe tr}
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf)
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wα : LinearSeriesWitness tl rα (fun j ↦ N (Fin.castAdd tr.arity j)))
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k)))
    (k : Fin (combineRecipe tl tr rα rβ hne).len)
    (hk0 : k.1 ≠ 0) (hk1 : k.1 ≤ rβ.len) :
    have _ : (combineSeries tl tr hne N Wα Wβ k.castSucc).Normal :=
      combineSeries_normal tl tr hne hN Wα Wβ k.castSucc
    let s := stepMid tl tr rβ ⟨k.1 - 1, by omega⟩ hne
    IsLinearAtSlotMod s.word s.linSlot
      (fun i ↦ (s.primaryTerms i).evalSubgroup N)
      (fun m ↦ (s.auxTerms m).evalSubgroup N)
      (combineSeries tl tr hne N Wα Wβ k.castSucc) := by
  intro _ s
  let j : Fin rβ.len := ⟨k.1 - 1, by omega⟩
  let sj := rβ.steps j
  let Nl := fun q ↦ N (Fin.castAdd tr.arity q)
  let Nr := fun q ↦ N (Fin.natAdd tl.arity q)
  let A := tl.evalSubgroup Nl
  let B := tr.evalSubgroup Nr
  let W := (OuterCommutatorTree.comm tl tr).evalSubgroup N
  have hNl : ∀ q, (Nl q).Normal := fun q ↦ hN _
  have hNr : ∀ q, (Nr q).Normal := fun q ↦ hN _
  have hA : A.Normal := OuterCommutatorTree.evalSubgroup_normal tl Nl hNl
  have hB : B.Normal := OuterCommutatorTree.evalSubgroup_normal tr Nr hNr
  have hW_eq : W = ⁅A, B⁆ := OuterCommutatorTree.evalSubgroup_comm tl tr N
  have hW : W.Normal := OuterCommutatorTree.evalSubgroup_normal _ N hN
  have hW_leB : W ≤ B := by rw [hW_eq]; exact Subgroup.commutator_le_right A B
  let MXβ := fun q ↦ (sj.primaryTerms q).evalSubgroup Nr
  let MYβ := fun q ↦ (sj.auxTerms q).evalSubgroup Nr
  let NYwrap := fun q ↦
    (midAuxTerms tl tr sj (Fin.natAdd (ExtendedWord.base tl).auxCount q)).evalSubgroup N
  have hMXβ : ∀ q, (MXβ q).Normal := fun q ↦
    OuterCommutatorTerm.evalSubgroup_normal (sj.primaryTerms q) Nr hNr
  have hMYβ : ∀ q, (MYβ q).Normal := fun q ↦
    OuterCommutatorTerm.evalSubgroup_normal (sj.auxTerms q) Nr hNr
  have _ : (Wβ.series j.castSucc).Normal := Wβ.normal j.castSucc
  have _ : (midSeriesU tl tr N Wβ j.castSucc).Normal :=
    midSeriesU_normal tl tr hN Wβ j.castSucc
  have hvB : sj.word.evalSubgroup MXβ MYβ ≤ B := by
    refine (Wβ.evalSubgroup_step_le_series j).trans ?_
    calc
      Wβ.series j.succ ≤ Wβ.series ⟨rβ.len, Nat.lt_succ_self _⟩ :=
        Wβ.monotone (Fin.le_last j.succ)
      _ = B := Wβ.top_eq
  have hwrap : IsLinearAtSlotMod (.wrapLeft tl sj.word)
      (wrapLeftSlot tl sj.word sj.linSlot) MXβ NYwrap (midSeriesU tl tr N Wβ j.castSucc) := by
    refine IsLinearAtSlotMod.wrapLeft tl sj.word Nl NYwrap (B₀ := Wβ.series j.castSucc)
      (N_B := B) hMXβ hMYβ ?_ ?_ (Wβ.linear_at_slot j) hvB le_sup_left ?_ ?_
    · intro i; exact midAuxTerms_natAdd_castAdd tl tr sj N i
    · intro q; exact midAuxTerms_natAdd_natAdd tl tr sj N q
    · have hBWB : ⁅B, ⁅A, B⁆⁆ ≤ ⁅W, B⁆ := by
        rw [Subgroup.commutator_comm B ⁅A, B⁆, ← hW_eq]
      exact le_trans hBWB le_sup_right
    · have hWW_WB : ⁅W, W⁆ ≤ ⁅W, B⁆ := Subgroup.commutator_mono (le_rfl : W ≤ W) hW_leB
      have hWW : ⁅⁅A, B⁆, ⁅A, B⁆⁆ ≤ ⁅W, B⁆ := by
        rw [← hW_eq]
        exact hWW_WB
      exact le_trans hWW le_sup_right
  have hwrap_leW : (ExtendedWord.wrapLeft tl sj.word).evalSubgroup MXβ NYwrap ≤ W := by
    rw [ExtendedWord.evalSubgroup_wrapLeft, hW_eq]
    have h1 : tl.evalSubgroup (fun i ↦ NYwrap (Fin.castAdd sj.word.auxCount i)) = A := by
      congr 1; funext i; exact midAuxTerms_natAdd_castAdd tl tr sj N i
    have h2 : sj.word.evalSubgroup MXβ (fun q ↦ NYwrap (Fin.natAdd tl.arity q)) =
        sj.word.evalSubgroup MXβ MYβ := by
      congr 1; funext q; exact midAuxTerms_natAdd_natAdd tl tr sj N q
    rw [h1, h2]
    exact Subgroup.commutator_mono le_rfl hvB
  have hNYwrap_norm : ∀ q, (NYwrap q).Normal := fun q ↦
    OuterCommutatorTerm.evalSubgroup_normal _ N hN
  have hk_cs0 : k.castSucc.1 ≠ 0 := hk0
  have hk_cs1 : k.castSucc.1 ≤ rβ.len + 1 := by change k.1 ≤ rβ.len + 1; omega
  have hVcs : combineSeries tl tr hne N Wα Wβ k.castSucc =
      ⁅A, midSeriesU tl tr N Wβ j.castSucc⁆ ⊔ ⁅W, W⁆ := by
    simp only [combineSeries, hk_cs0, ↓reduceIte, hk_cs1, ↓reduceDIte]
    rfl
  have _ : (⁅A, midSeriesU tl tr N Wβ j.castSucc⁆ ⊔ ⁅W, W⁆ : Subgroup G).Normal :=
    inferInstance
  refine IsLinearAtSlotMod.congr (K := ⁅A, midSeriesU tl tr N Wβ j.castSucc⁆ ⊔ ⁅W, W⁆)
    ?_ (fun _ ↦ rfl) (fun _ ↦ rfl) hVcs.symm
  refine IsLinearAtSlotMod.comm_base_left tl (.wrapLeft tl sj.word) Nl _ _
    (B₀ := midSeriesU tl tr N Wβ j.castSucc) (N_B := W) hMXβ hNYwrap_norm ?_ ?_
    (fun _ ↦ rfl) hwrap hwrap_leW le_sup_left ?_ ?_
  · intro i; exact midPrimaryTerms_castAdd tl tr sj N i
  · intro q; exact midPrimaryTerms_natAdd tl tr sj N q
  · have hWAW : ⁅W, ⁅A, W⁆⁆ ≤ ⁅W, W⁆ :=
      Subgroup.commutator_mono (le_rfl : W ≤ W) (Subgroup.commutator_le_right A W)
    exact le_trans hWAW le_sup_right
  · have hAW : ⁅A, W⁆ ≤ W := Subgroup.commutator_le_right A W
    have hAWAW : ⁅⁅A, W⁆, ⁅A, W⁆⁆ ≤ ⁅W, W⁆ := Subgroup.commutator_mono hAW hAW
    exact le_trans hAWAW le_sup_right

private theorem combineWitness_linear_top {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rα : LinearSeriesRecipe tl} {rβ : LinearSeriesRecipe tr}
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf)
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wα : LinearSeriesWitness tl rα (fun j ↦ N (Fin.castAdd tr.arity j)))
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k)))
    (k : Fin (combineRecipe tl tr rα rβ hne).len)
    (hk0 : k.1 ≠ 0) (hk1 : ¬ k.1 ≤ rβ.len) :
    have _ : (combineSeries tl tr hne N Wα Wβ k.castSucc).Normal :=
      combineSeries_normal tl tr hne hN Wα Wβ k.castSucc
    have hk_lt : k.1 < rα.len + rβ.len + 1 := by
      rw [← combineRecipe_len tl tr rα rβ hne]; exact k.2
    let s := stepTop tl tr rα ⟨k.1 - (rβ.len + 1), by omega⟩ hne
    IsLinearAtSlotMod s.word s.linSlot
      (fun q ↦ (s.primaryTerms q).evalSubgroup N)
      (fun m ↦ (s.auxTerms m).evalSubgroup N)
      (combineSeries tl tr hne N Wα Wβ k.castSucc) := by
  intro _ hk_lt s
  let i : Fin rα.len := ⟨k.1 - (rβ.len + 1), by omega⟩
  let si := rα.steps i
  let Nl := fun q ↦ N (Fin.castAdd tr.arity q)
  let Nr := fun q ↦ N (Fin.natAdd tl.arity q)
  let A := tl.evalSubgroup Nl
  let B := tr.evalSubgroup Nr
  let W := (OuterCommutatorTree.comm tl tr).evalSubgroup N
  have hNl : ∀ q, (Nl q).Normal := fun q ↦ hN _
  have hNr : ∀ q, (Nr q).Normal := fun q ↦ hN _
  have hA : A.Normal := OuterCommutatorTree.evalSubgroup_normal tl Nl hNl
  have hB : B.Normal := OuterCommutatorTree.evalSubgroup_normal tr Nr hNr
  have hW_eq : W = ⁅A, B⁆ := OuterCommutatorTree.evalSubgroup_comm tl tr N
  have hW : W.Normal := OuterCommutatorTree.evalSubgroup_normal _ N hN
  have hW_leA : W ≤ A := by rw [hW_eq]; exact Subgroup.commutator_le_left A B
  let MXα := fun q ↦ (si.primaryTerms q).evalSubgroup Nl
  let MYα := fun q ↦ (si.auxTerms q).evalSubgroup Nl
  have hMXα : ∀ q, (MXα q).Normal := fun q ↦
    OuterCommutatorTerm.evalSubgroup_normal (si.primaryTerms q) Nl hNl
  have hMYα : ∀ q, (MYα q).Normal := fun q ↦
    OuterCommutatorTerm.evalSubgroup_normal (si.auxTerms q) Nl hNl
  have _ : (Wα.series i.castSucc).Normal := Wα.normal i.castSucc
  have hvA : si.word.evalSubgroup MXα MYα ≤ A := by
    refine (Wα.evalSubgroup_step_le_series i).trans ?_
    calc
      Wα.series i.succ ≤ Wα.series ⟨rα.len, Nat.lt_succ_self _⟩ :=
        Wα.monotone (Fin.le_last i.succ)
      _ = A := Wα.top_eq
  have hVcs : combineSeries tl tr hne N Wα Wβ k.castSucc =
      ⁅Wα.series i.castSucc, B⁆ ⊔ ⁅A, W⁆ := by
    by_cases hkeq : k.1 = rβ.len + 1
    · rw [combineSeries_top_mid tl tr hne hN Wα Wβ k.castSucc hkeq]
      have hi0 : i.castSucc = 0 := Fin.ext (by change k.1 - (rβ.len + 1) = 0; omega)
      rw [hi0, combineSeries_bot_top tl tr hN Wα]
    · have hk_cs0 : k.castSucc.1 ≠ 0 := hk0
      have hk_cs1 : ¬ k.castSucc.1 ≤ rβ.len + 1 := by change ¬ (k.1 ≤ rβ.len + 1); omega
      simp only [combineSeries, hk_cs0, ↓reduceIte, hk_cs1, ↓reduceDIte]
      rfl
  have _ : (⁅Wα.series i.castSucc, B⁆ ⊔ ⁅A, W⁆ : Subgroup G).Normal := inferInstance
  refine IsLinearAtSlotMod.congr (K := ⁅Wα.series i.castSucc, B⁆ ⊔ ⁅A, W⁆)
    ?_ (fun _ ↦ rfl) (fun _ ↦ rfl) hVcs.symm
  refine IsLinearAtSlotMod.comm_base_right tr Nr _ _ (A₀ := Wα.series i.castSucc)
    (N_A := A) hMXα hMYα ?_ ?_ ?_ (Wα.linear_at_slot i) hvA le_sup_left ?_ ?_
  · intro q; exact topPrimaryTerms_castAdd tl tr si N q
  · intro q; exact topPrimaryTerms_natAdd tl tr si N q
  · intro q; exact topAuxTerms_castAdd tl tr si N q
  · have hAAB : ⁅A, ⁅A, B⁆⁆ ≤ ⁅A, W⁆ := by rw [← hW_eq]
    exact le_trans hAAB le_sup_right
  · have hWW_AW : ⁅W, W⁆ ≤ ⁅A, W⁆ := Subgroup.commutator_mono hW_leA (le_rfl : W ≤ W)
    have hABAB : ⁅⁅A, B⁆, ⁅A, B⁆⁆ ≤ ⁅A, W⁆ := by
      rw [← hW_eq]
      exact hWW_AW
    exact le_trans hABAB le_sup_right

/-- Inductive combination witness realizing `combineRecipe` on any group `G` and normal
subgroup tuple `N` (Theorem 1.1 of `arXiv:2404.00023`). -/
def combineWitness {G : Type*} [Group G] (tl tr : OuterCommutatorTree)
    {rα : LinearSeriesRecipe tl} {rβ : LinearSeriesRecipe tr}
    (hne : tl ≠ .leaf ∨ tr ≠ .leaf)
    {N : Fin (OuterCommutatorTree.comm tl tr).arity → Subgroup G}
    (hN : ∀ i, (N i).Normal)
    (Wα : LinearSeriesWitness tl rα (fun j ↦ N (Fin.castAdd tr.arity j)))
    (Wβ : LinearSeriesWitness tr rβ (fun k ↦ N (Fin.natAdd tl.arity k))) :
    LinearSeriesWitness (.comm tl tr) (combineRecipe tl tr rα rβ hne) N :=
  let V := combineSeries tl tr hne N Wα Wβ
  have hV_norm := combineSeries_normal tl tr hne hN Wα Wβ
  have hsec := combineWitness_section_eq tl tr hne hN Wα Wβ
  { series := V
    normal := hV_norm
    monotone := monotone_of_step_le fun k ↦ by dsimp only [V]; rw [← hsec k]; exact le_sup_right
    bot_eq := by simp [V, combineSeries]
    top_eq := by
      have _ : (tl.evalSubgroup fun q ↦ N (Fin.castAdd tr.arity q)).Normal :=
        OuterCommutatorTree.evalSubgroup_normal tl _ fun q ↦ hN _
      have _ : (tr.evalSubgroup fun q ↦ N (Fin.natAdd tl.arity q)).Normal :=
        OuterCommutatorTree.evalSubgroup_normal tr _ fun q ↦ hN _
      have _ : ((OuterCommutatorTree.comm tl tr).evalSubgroup N).Normal :=
        OuterCommutatorTree.evalSubgroup_normal _ N hN
      have hp := rα.len_pos
      have hk0 : ((⟨(combineRecipe tl tr rα rβ hne).len, Nat.lt_succ_self _⟩ :
          Fin ((combineRecipe tl tr rα rβ hne).len + 1))).1 ≠ 0 := by
        dsimp only [combineRecipe]; omega
      have hk1 : ¬ ((⟨(combineRecipe tl tr rα rβ hne).len, Nat.lt_succ_self _⟩ :
          Fin ((combineRecipe tl tr rα rβ hne).len + 1))).1 ≤ rβ.len + 1 := by
        dsimp only [combineRecipe]; omega
      simp only [V, combineSeries, hk0, ↓reduceIte, hk1, ↓reduceDIte]
      have hidx : (⟨(combineRecipe tl tr rα rβ hne).len - (rβ.len + 1), by
          dsimp only [combineRecipe]; omega⟩ : Fin (rα.len + 1)) =
          ⟨rα.len, Nat.lt_succ_self _⟩ := by
        refine Fin.ext ?_
        dsimp only [combineRecipe]
        omega
      rw [hidx, Wα.top_eq, ← OuterCommutatorTree.evalSubgroup_comm tl tr N]
      exact sup_of_le_left (Subgroup.commutator_le_right _ _)
    section_eq := hsec
    linear_at_slot := fun k ↦ by
      have _ : (V k.castSucc).Normal := hV_norm k.castSucc
      by_cases hk0 : k.1 = 0
      · have hs := combineRecipe_step_zero tl tr rα rβ hne k hk0
        refine linearAtSlot_of_step_eq hs ?_
        have hk_cs0 : k.castSucc.1 = 0 := hk0
        have hker : V k.castSucc =
            ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
              (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ := by
          simp only [V, combineSeries, hk_cs0, ↓reduceIte]
        have _ : ((OuterCommutatorTree.comm tl tr).evalSubgroup N).Normal :=
          OuterCommutatorTree.evalSubgroup_normal _ N hN
        have _ : (⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
            (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆ : Subgroup G).Normal :=
          inferInstance
        dsimp only [stepZero]
        refine IsLinearAtSlotMod.congr
          (K := ⁅(OuterCommutatorTree.comm tl tr).evalSubgroup N,
            (OuterCommutatorTree.comm tl tr).evalSubgroup N⁆)
          (isLinearAtSlotMod_bottom tl tr N hN) ?_ ?_ hker.symm
        · intro i; exact (projTerm_evalSubgroup i N).symm
        · intro _; exact (treeTerm_evalSubgroup (.comm tl tr) N).symm
      · by_cases hk1 : k.1 ≤ rβ.len
        · have hs := combineRecipe_step_mid tl tr rα rβ hne k hk0 hk1
          refine linearAtSlot_of_step_eq hs ?_
          exact combineWitness_linear_mid tl tr hne hN Wα Wβ k hk0 hk1
        · have hs := combineRecipe_step_top tl tr rα rβ hne k hk0 hk1
          refine linearAtSlot_of_step_eq hs ?_
          exact combineWitness_linear_top tl tr hne hN Wα Wβ k hk0 hk1 }

end Papers.arxiv_2404_00023

end

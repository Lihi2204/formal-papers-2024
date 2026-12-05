module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2405_14316.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Bit-Packing Constructions and Genuine Metric Space Realization

Exact algebraic and combinatorial core of Section 3 of Caragiannis and Homrighausen,
*"Estimating the Expected Social Welfare and Cost of Random Serial Dictatorship"*
(`arXiv:2405.14316`, `main.tex:225-265`):

* `Papers.arxiv_2405_14316.ProfileTable`, `RsdQuery`, `ValueTable`, `MetricCostTable`:
  discrete table representations of abstract preference profiles, value instances, and metric
  cost instances.
* `Papers.arxiv_2405_14316.rsdLotteryEntry`, `scaledExpectedSW`, `scaledExpectedSC`:
  exact integer counting functions (`L_{i, g} = n! · P_{i, g}`, `n! · E[SW]`, `n! · E[SC]`),
  proved 1:1 equal to `n! · rsdSW` and `n! · rsdSC` on genuine `ValueInstance` and
  `MetricCostInstance` objects (`scaledExpectedSW_cast_eq`, `scaledExpectedSC_cast_eq`).
* `Papers.arxiv_2405_14316.bipartiteMetricSpace`: genuine `MetricSpace (Fin n ⊕ Fin n)`
  instance realizing any bipartite cost matrix whose entries lie strictly in `(M, 2 M)`
  (`main.tex:233`).
* `Papers.arxiv_2405_14316.section3ValueTable` and `section3MetricCostTable`:
  exact power-of-two bit-packing constructions (`main.tex:232-233`) with bit-block extraction
  theorems (`section3ValueTable_extract`, `section3MetricCostTable_extract`).
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.GameTheory.RandomAssignment Finset

/-! ### Discrete Table Representations -/

/-- A preference profile on `n = P.length` agents/items: `P[i][j]` is agent `i`'s `j`-th most
preferred item. -/
abbrev ProfileTable := List (List ℕ)

/-- A query `(P, i, g)` asking for the unnormalized RSD lottery count
`#{σ : Equiv.Perm (Fin n) | serialDictatorship P σ i = g}`. -/
abbrev RsdQuery := ProfileTable × ℕ × ℕ

/-- An `n × n` nonnegative integer valuation table `V[i][g] = v_i(g)`. -/
abbrev ValueTable := List (List ℕ)

/-- An `n × n` nonnegative integer metric-cost table `C[i][g] = c_i(g)`. -/
abbrev MetricCostTable := List (List ℕ)

/-- Check whether `row` is a permutation of `0, 1, …, n - 1`. -/
@[expose] def isPermRow (n : ℕ) (row : List ℕ) : Bool :=
  row.length == n && (List.range n).all fun g ↦ row.contains g

/-- Check whether every row of `P` is a permutation of `0, …, P.length - 1`. -/
@[expose] def isValidProfileTable (P : ProfileTable) : Bool :=
  P.all fun row ↦ isPermRow P.length row

lemma isValidProfileTable_eq_true_iff (P : ProfileTable) :
    isValidProfileTable P = true ↔ ∀ row ∈ P, isPermRow P.length row = true := by
  simp [isValidProfileTable, List.all_eq_true]

lemma isPermRow_eq_true_iff (n : ℕ) (row : List ℕ) :
    isPermRow n row = true ↔ row.length = n ∧ ∀ g < n, g ∈ row := by
  simp [isPermRow, List.all_eq_true]

lemma isPermRow_nodup_and_lt {n : ℕ} {row : List ℕ} (h : isPermRow n row = true) :
    row.Nodup ∧ ∀ x ∈ row, x < n := by
  obtain ⟨hlen, hmem⟩ := (isPermRow_eq_true_iff n row).mp h
  have hsub : (List.range n).toFinset ⊆ row.toFinset := by
    intro g hg
    rw [List.mem_toFinset, List.mem_range] at hg
    rw [List.mem_toFinset]
    exact hmem g hg
  have hcard_ge : n ≤ row.toFinset.card := by
    have hr : (List.range n).toFinset.card = n := by
      rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    exact hr ▸ Finset.card_le_card hsub
  have hcard_le : row.toFinset.card ≤ row.length := List.toFinset_card_le row
  have hcard_eq : row.toFinset.card = row.length := by omega
  have hnodup : row.Nodup := by
    rw [← List.dedup_eq_self]
    exact List.Sublist.eq_of_length (List.dedup_sublist row) (by
      rw [← List.card_toFinset]
      exact hcard_eq)
  have hfeq : (List.range n).toFinset = row.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      omega)
  refine ⟨hnodup, fun x hx ↦ ?_⟩
  have : x ∈ (List.range n).toFinset := hfeq ▸ List.mem_toFinset.mpr hx
  simpa using this

lemma isPermRow_perm_range {n : ℕ} {row : List ℕ} (h : isPermRow n row = true) :
    row.Perm (List.range n) := by
  obtain ⟨hnodup, hlt⟩ := isPermRow_nodup_and_lt h
  obtain ⟨_, hmem⟩ := (isPermRow_eq_true_iff n row).mp h
  exact (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr fun x ↦
    ⟨fun hx ↦ List.mem_range.mpr (hlt x hx), fun hx ↦ hmem x (List.mem_range.mp hx)⟩

lemma isPermRow_of_perm_range {n : ℕ} {row : List ℕ} (h : row.Perm (List.range n)) :
    isPermRow n row = true := by
  rw [isPermRow_eq_true_iff]
  exact ⟨h.length_eq.trans (List.length_range), fun g hg ↦ h.mem_iff.mpr (List.mem_range.mpr hg)⟩

/-- Convert a valid permutation row of length `n` into `Equiv.Perm (Fin n)`. -/
def rowEquiv (n : ℕ) (row : List ℕ) (h : isPermRow n row = true) : Equiv.Perm (Fin n) where
  toFun k :=
    have hlen : row.length = n := ((isPermRow_eq_true_iff n row).mp h).1
    have hk : k.val < row.length := by omega
    ⟨row[k.val]'hk, (isPermRow_nodup_and_lt h).2 _ (List.getElem_mem hk)⟩
  invFun g :=
    have hlen : row.length = n := ((isPermRow_eq_true_iff n row).mp h).1
    have hmem : g.val ∈ row := ((isPermRow_eq_true_iff n row).mp h).2 g.val g.isLt
    ⟨row.idxOf g.val, by have := List.idxOf_lt_length_of_mem hmem; omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    have hlen : row.length = n := ((isPermRow_eq_true_iff n row).mp h).1
    have hk : k.val < row.length := by omega
    have hnd : row.Nodup := (isPermRow_nodup_and_lt h).1
    have hlt : row.idxOf (row[k.val]'hk) < row.length :=
      List.idxOf_lt_length_of_mem (List.getElem_mem hk)
    exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)
  right_inv g := by
    apply Fin.ext
    dsimp only
    have hmem : g.val ∈ row := ((isPermRow_eq_true_iff n row).mp h).2 g.val g.isLt
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)

lemma rowEquiv_apply_val {n : ℕ} {row : List ℕ} (h : isPermRow n row = true) (k : Fin n) :
    (rowEquiv n row h k).val =
      row[k.val]'(by rw [((isPermRow_eq_true_iff n row).mp h).1]; exact k.isLt) := by
  rfl

lemma rowEquiv_symm_apply_val {n : ℕ} {row : List ℕ} (h : isPermRow n row = true) (g : Fin n) :
    ((rowEquiv n row h).symm g).val = row.idxOf g.val := by
  rfl

/-- Strict preference profile represented by a `ProfileTable` (defaulting to `Equiv.refl` when
malformed). -/
def profileOfTable (P : ProfileTable) : Profile P.length :=
  if h : isValidProfileTable P = true then
    fun i ↦ rowEquiv P.length P[i.val]
      ((List.all_eq_true.mp h) P[i.val] (List.getElem_mem i.isLt))
  else
    fun _ ↦ Equiv.refl (Fin P.length)

lemma profileOfTable_apply_val {P : ProfileTable} (h : isValidProfileTable P = true)
    (i k : Fin P.length) :
    (profileOfTable P i k).val =
      P[i.val][k.val]'(by
        rw [((isPermRow_eq_true_iff P.length P[i.val]).mp
          ((List.all_eq_true.mp h) P[i.val] (List.getElem_mem i.isLt))).1]
        exact k.isLt) := by
  simp only [profileOfTable, h, ↓reduceDIte, rowEquiv_apply_val]

lemma profileOfTable_symm_apply_val {P : ProfileTable} (h : isValidProfileTable P = true)
    (i g : Fin P.length) :
    ((profileOfTable P i).symm g).val = P[i.val].idxOf g.val := by
  simp only [profileOfTable, h, ↓reduceDIte, rowEquiv_symm_apply_val]

/-- The unnormalized RSD lottery entry `L_{i, g} = #{σ | SD(P, σ)(i) = g}` (returning `0` on
invalid profiles or out-of-range indices). -/
noncomputable def rsdLotteryEntry (q : RsdQuery) : ℕ :=
  if h : isValidProfileTable q.1 = true ∧ q.2.1 < q.1.length ∧ q.2.2 < q.1.length then
    (Finset.univ.filter fun σ : Equiv.Perm (Fin q.1.length) ↦
      serialDictatorship (profileOfTable q.1) σ ⟨q.2.1, h.2.1⟩ = ⟨q.2.2, h.2.2⟩).card
  else 0

lemma rsdLotteryEntry_le_factorial (q : RsdQuery) :
    rsdLotteryEntry q ≤ Nat.factorial q.1.length := by
  unfold rsdLotteryEntry
  split_ifs with h
  · calc (Finset.univ.filter fun σ : Equiv.Perm (Fin q.1.length) ↦
            serialDictatorship (profileOfTable q.1) σ ⟨q.2.1, h.2.1⟩ = ⟨q.2.2, h.2.2⟩).card
        ≤ (Finset.univ : Finset (Equiv.Perm (Fin q.1.length))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.factorial q.1.length := by simp [Fintype.card_perm]
  · exact Nat.zero_le _

lemma rsdLotteryEntry_eq_zero_of_not_valid (q : RsdQuery)
    (h : ¬(isValidProfileTable q.1 = true ∧ q.2.1 < q.1.length ∧ q.2.2 < q.1.length)) :
    rsdLotteryEntry q = 0 := by
  unfold rsdLotteryEntry
  simp [h]

lemma rsdLotteryEntry_eq_sum_indicator {P : ProfileTable} (hP : isValidProfileTable P = true)
    (i g : Fin P.length) :
    rsdLotteryEntry (P, i.val, g.val) =
      ∑ σ : Equiv.Perm (Fin P.length),
        if serialDictatorship (profileOfTable P) σ i = g then 1 else 0 := by
  have hcond : isValidProfileTable P = true ∧ i.val < P.length ∧ g.val < P.length :=
    ⟨hP, i.isLt, g.isLt⟩
  unfold rsdLotteryEntry
  split_ifs with h
  · simp [Finset.sum_boole]
  · exact absurd hcond h

/-! ### Value Tables, Metric Cost Tables, and Genuine `MetricSpace` Realization -/

/-- Canonical `ValueInstance` induced by an integer valuation matrix `V`, ordering each agent's
items by decreasing valuation via `Tuple.sort`. -/
noncomputable def valueInstanceOfTable (V : ValueTable) : ValueInstance V.length where
  val i g := (V[i.val].getD g.val 0 : ℝ)
  val_nonneg _ _ := Nat.cast_nonneg _
  pref i := Tuple.sort fun g : Fin V.length ↦ -(V[i.val].getD g.val 0 : ℝ)
  consistent i k₁ k₂ hk := by
    have h := Tuple.monotone_sort
      (fun g : Fin V.length ↦ -(V[i.val].getD g.val 0 : ℝ)) hk
    exact neg_le_neg_iff.mp h

/-- Scaled expected social welfare `n! · E[SW(SD(I, π))]` as an exact natural number. -/
noncomputable def scaledExpectedSW (V : ValueTable) : ℕ :=
  ∑ σ : Equiv.Perm (Fin V.length),
    ∑ i : Fin V.length,
      V[i.val].getD (serialDictatorship (valueInstanceOfTable V).pref σ i).val 0

lemma scaledExpectedSW_le_of_entry_le (V : ValueTable) {M : ℕ}
    (hM : ∀ i g : Fin V.length, V[i.val].getD g.val 0 ≤ M) :
    scaledExpectedSW V ≤ Nat.factorial V.length * V.length * M := by
  unfold scaledExpectedSW
  calc ∑ σ : Equiv.Perm (Fin V.length), ∑ i : Fin V.length,
          V[i.val].getD (serialDictatorship (valueInstanceOfTable V).pref σ i).val 0
      ≤ ∑ _σ : Equiv.Perm (Fin V.length), ∑ _i : Fin V.length, M :=
        Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun i _ ↦ hM i _
    _ = Nat.factorial V.length * V.length * M := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Exact 1:1 bridge between `scaledExpectedSW` and `rsdSW` from `Defs.lean`. -/
theorem scaledExpectedSW_cast_eq (V : ValueTable) :
    (scaledExpectedSW V : ℝ) = (Nat.factorial V.length : ℝ) * rsdSW (valueInstanceOfTable V) := by
  rw [rsdSW_eq_avg]
  simp only [socialWelfare_eq_sum]
  unfold scaledExpectedSW valueInstanceOfTable
  have hfac : (Nat.factorial V.length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_inv_cancel_left₀ hfac]
  push_cast
  rfl

/-- Canonical cost-ordered preference profile induced by an integer cost table `C`. -/
noncomputable def costPrefOfTable (C : MetricCostTable) : Profile C.length :=
  fun i ↦ Tuple.sort fun g : Fin C.length ↦ (C[i.val].getD g.val 0 : ℝ)

/-- Scaled expected social cost `n! · E[SC(SD(I, π))]` as an exact natural number. -/
noncomputable def scaledExpectedSC (C : MetricCostTable) : ℕ :=
  ∑ σ : Equiv.Perm (Fin C.length),
    ∑ i : Fin C.length,
      C[i.val].getD (serialDictatorship (costPrefOfTable C) σ i).val 0

lemma scaledExpectedSC_le_of_entry_le (C : MetricCostTable) {M : ℕ}
    (hM : ∀ i g : Fin C.length, C[i.val].getD g.val 0 ≤ M) :
    scaledExpectedSC C ≤ Nat.factorial C.length * C.length * M := by
  unfold scaledExpectedSC
  calc ∑ σ : Equiv.Perm (Fin C.length), ∑ i : Fin C.length,
          C[i.val].getD (serialDictatorship (costPrefOfTable C) σ i).val 0
      ≤ ∑ _σ : Equiv.Perm (Fin C.length), ∑ _i : Fin C.length, M :=
        Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun i _ ↦ hM i _
    _ = Nat.factorial C.length * C.length * M := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Genuine `MetricSpace (Fin n ⊕ Fin n)` realizing any bipartite cost table `C` whose entries
all lie strictly in `(M, 2 * M)` (`main.tex:233`). Agents are `Sum.inl i`, items are `Sum.inr g`,
intra-side distances are `M`, and cross-side distances are `C[i][g]`. -/
@[instance_reducible] noncomputable def bipartiteMetricSpace (C : MetricCostTable) (M : ℕ)
    (hM : 0 < M) (hbounds : ∀ i g : Fin C.length,
      M < C[i.val].getD g.val 0 ∧ C[i.val].getD g.val 0 < 2 * M) :
    MetricSpace (Fin C.length ⊕ Fin C.length) where
  dist x y := match x, y with
    | Sum.inl i, Sum.inl i' => if i = i' then 0 else (M : ℝ)
    | Sum.inr g, Sum.inr g' => if g = g' then 0 else (M : ℝ)
    | Sum.inl i, Sum.inr g => (C[i.val].getD g.val 0 : ℝ)
    | Sum.inr g, Sum.inl i => (C[i.val].getD g.val 0 : ℝ)
  dist_self x := by cases x <;> simp
  dist_comm x y := by
    cases x <;> cases y <;> simp only [eq_comm]
  dist_triangle x y z := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hlo : ∀ i g : Fin C.length, (M : ℝ) < (C[i.val].getD g.val 0 : ℝ) := fun i g ↦ by
      exact_mod_cast (hbounds i g).1
    have hhi : ∀ i g : Fin C.length, (C[i.val].getD g.val 0 : ℝ) < 2 * (M : ℝ) := fun i g ↦ by
      exact_mod_cast (hbounds i g).2
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        cases z with
        | inl k =>
          dsimp only
          split_ifs <;> first | linarith | (subst_vars; contradiction)
        | inr g =>
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, ↓reduceIte]; linarith [hlo j g, hhi i g]
      | inr g =>
        cases z with
        | inl k =>
          by_cases hik : i = k
          · subst hik; simp
          · simp only [hik, ↓reduceIte]; linarith [hlo i g, hlo k g]
        | inr g' =>
          by_cases hgg' : g = g'
          · subst hgg'; simp
          · simp only [hgg', ↓reduceIte]; linarith [hlo i g, hhi i g']
    | inr g =>
      cases y with
      | inl j =>
        cases z with
        | inl k =>
          by_cases hjk : j = k
          · subst hjk; simp
          · simp only [hjk, ↓reduceIte]; linarith [hlo j g, hhi k g]
        | inr g' =>
          by_cases hgg' : g = g'
          · subst hgg'; simp
          · simp only [hgg', ↓reduceIte]; linarith [hlo j g, hlo j g']
      | inr g' =>
        cases z with
        | inl k =>
          by_cases hgg' : g = g'
          · subst hgg'; simp
          · simp only [hgg', ↓reduceIte]; linarith [hlo k g', hhi k g]
        | inr g'' =>
          dsimp only
          split_ifs <;> first | linarith | (subst_vars; contradiction)
  eq_of_dist_eq_zero {x y} hxy := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        by_contra hne
        have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
        simp only [hij, ↓reduceIte] at hxy
        linarith
      | inr g =>
        have hlo : (M : ℝ) < (C[i.val].getD g.val 0 : ℝ) := by exact_mod_cast (hbounds i g).1
        dsimp only at hxy
        linarith
    | inr g =>
      cases y with
      | inl i =>
        have hlo : (M : ℝ) < (C[i.val].getD g.val 0 : ℝ) := by exact_mod_cast (hbounds i g).1
        dsimp only at hxy
        linarith
      | inr g' =>
        by_contra hne
        have hgg' : g ≠ g' := fun h ↦ hne (congrArg Sum.inr h)
        simp only [hgg', ↓reduceIte] at hxy
        linarith

/-- Genuine `MetricCostInstance` realized on `bipartiteMetricSpace C M hM hbounds`. -/
noncomputable def metricCostInstanceOfTable (C : MetricCostTable) (M : ℕ) (hM : 0 < M)
    (hbounds : ∀ i g : Fin C.length,
      M < C[i.val].getD g.val 0 ∧ C[i.val].getD g.val 0 < 2 * M) :
    @MetricCostInstance C.length (Fin C.length ⊕ Fin C.length)
      (bipartiteMetricSpace C M hM hbounds) :=
  let _ := bipartiteMetricSpace C M hM hbounds
  { agentPos := Sum.inl
    itemPos := Sum.inr
    pref := costPrefOfTable C
    consistent := fun i ↦ Tuple.monotone_sort (fun g : Fin C.length ↦ (C[i.val].getD g.val 0 : ℝ)) }

/-- Exact 1:1 bridge between `scaledExpectedSC` and `rsdSC` on the genuine `MetricCostInstance`. -/
theorem scaledExpectedSC_cast_eq (C : MetricCostTable) (M : ℕ) (hM : 0 < M)
    (hbounds : ∀ i g : Fin C.length,
      M < C[i.val].getD g.val 0 ∧ C[i.val].getD g.val 0 < 2 * M) :
    let _ := bipartiteMetricSpace C M hM hbounds
    (scaledExpectedSC C : ℝ) =
      (Nat.factorial C.length : ℝ) * rsdSC (metricCostInstanceOfTable C M hM hbounds) := by
  let _ := bipartiteMetricSpace C M hM hbounds
  rw [rsdSC_eq_avg]
  simp only [socialCost_eq_sum, MetricCostInstance.cost_eq_dist]
  unfold scaledExpectedSC metricCostInstanceOfTable
  have hfac : (Nat.factorial C.length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_inv_cancel_left₀ hfac]
  push_cast
  rfl

/-! ### Positional Base-`2^B` Extraction and `Tuple.sort` Uniqueness -/

/-- Bit-block width `B(n) = ⌈log₂(n! + 1)⌉ = (n!).size` (`main.tex:232-233`). -/
@[expose] def bitBlockWidth (n : ℕ) : ℕ :=
  (Nat.factorial n).size

lemma bitBlockWidth_eq_clog (n : ℕ) :
    bitBlockWidth n = Nat.clog 2 (Nat.factorial n + 1) := by
  unfold bitBlockWidth
  refine le_antisymm ?_ ?_
  · rw [Nat.size_le]
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.factorial n + 1)
    omega
  · rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
    have h := Nat.lt_size_self (Nat.factorial n)
    omega

lemma bitBlockWidth_pos (n : ℕ) : 0 < bitBlockWidth n :=
  Nat.size_pos.mpr (Nat.factorial_pos n)

lemma factorial_lt_two_pow_bitBlockWidth (n : ℕ) :
    Nat.factorial n < 2 ^ bitBlockWidth n :=
  Nat.lt_size_self (Nat.factorial n)

/-- Strictly monotone maps on `Fin n` uniquely determine `Tuple.sort`. -/
private lemma tuple_sort_eq_of_strictMono {n : ℕ} {f : Fin n → ℝ} (q : Equiv.Perm (Fin n))
    (hstrict : StrictMono (fun k : Fin n ↦ f (q k))) :
    Tuple.sort f = q := by
  have hmono : Monotone (fun k : Fin n ↦ f (Tuple.sort f k)) := Tuple.monotone_sort f
  have hperm : ∀ k : Fin n, Tuple.sort f k = q k := by
    suffices h : ∀ k : Fin n, q.symm (Tuple.sort f k) = k by
      intro k
      calc Tuple.sort f k = q (q.symm (Tuple.sort f k)) := (q.apply_symm_apply _).symm
        _ = q k := by rw [h k]
    have hmono' : Monotone (fun k : Fin n ↦ q.symm (Tuple.sort f k)) := by
      intro a b hab
      by_contra hlt
      have hgt : q.symm (Tuple.sort f b) < q.symm (Tuple.sort f a) := lt_of_not_ge hlt
      have hf := hstrict hgt
      simp only [Equiv.apply_symm_apply] at hf
      exact hf.not_ge (hmono hab)
    have hbij : Function.Bijective (fun k : Fin n ↦ q.symm (Tuple.sort f k)) :=
      q.symm.bijective.comp (Tuple.sort f).bijective
    exact fun k ↦
      (StrictMono.id_le (hmono'.strictMono_of_injective hbij.1) k).antisymm' (by
        -- Any strictly monotone bijection on `Fin n` is the identity!
        by_contra hne
        have hlt : k < q.symm (Tuple.sort f k) := lt_of_not_ge hne
        -- Sum of values of a bijection equals sum of `id`, impossible if strictly larger at `k`
        have hsum_eq : ∑ j : Fin n, (q.symm (Tuple.sort f j)).val = ∑ j : Fin n, j.val :=
          Equiv.sum_comp (Tuple.sort f |>.trans q.symm) (fun j : Fin n ↦ j.val)
        have hsum_lt : ∑ j : Fin n, j.val < ∑ j : Fin n, (q.symm (Tuple.sort f j)).val :=
          Finset.sum_lt_sum
            (fun j _ ↦ StrictMono.id_le (hmono'.strictMono_of_injective hbij.1) j)
            ⟨k, Finset.mem_univ k, hlt⟩
        omega)
  exact Equiv.ext hperm

/-- Exact base-`base` digit extraction from a positional expansion `∑ t < m, d t * base^t`. -/
lemma digit_extract_sum_pow {m base : ℕ} (hbase : 1 < base) (d : ℕ → ℕ)
    (hd : ∀ t < m, d t < base) (idx : ℕ) (hidx : idx < m) :
    ((∑ t ∈ Finset.range m, d t * base ^ t) / base ^ idx) % base = d idx := by
  have hbase_pos : 0 < base := by omega
  have hpow_pos : 0 < base ^ idx := pow_pos hbase_pos idx
  have hsplit : ∑ t ∈ Finset.range m, d t * base ^ t =
      (∑ t ∈ Finset.range idx, d t * base ^ t) +
        d idx * base ^ idx +
        (∑ t ∈ Finset.range (m - idx - 1), d (idx + 1 + t) * base ^ (idx + 1 + t)) := by
    have hm1 : idx + 1 ≤ m := by omega
    have h1 : ∑ t ∈ Finset.range m, d t * base ^ t =
        (∑ t ∈ Finset.range (idx + 1), d t * base ^ t) +
          ∑ t ∈ Finset.range (m - (idx + 1)), d (idx + 1 + t) * base ^ (idx + 1 + t) := by
      have heq : m = (idx + 1) + (m - (idx + 1)) := by omega
      conv_lhs => rw [heq, Finset.sum_range_add]
    rw [h1, Finset.sum_range_succ, show m - (idx + 1) = m - idx - 1 by omega]
  have hlow_lt : ∑ t ∈ Finset.range idx, d t * base ^ t < base ^ idx := by
    have h : ∀ r : ℕ, r ≤ m → ∑ t ∈ Finset.range r, d t * base ^ t < base ^ r := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hdr : d r ≤ base - 1 := Nat.le_sub_one_of_lt (hd r (by omega))
        have h1 : d r * base ^ r ≤ (base - 1) * base ^ r := Nat.mul_le_mul_right _ hdr
        have h2 : (base - 1) * base ^ r + base ^ r = base ^ r * base := by
          cases base with
          | zero => omega
          | succ b => simp; ring
        have h3 := ih (by omega)
        omega
    exact h idx (by omega)
  have hhi_eq : ∑ t ∈ Finset.range (m - idx - 1), d (idx + 1 + t) * base ^ (idx + 1 + t) =
      (∑ t ∈ Finset.range (m - idx - 1), d (idx + 1 + t) * base ^ t) * base * base ^ idx := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [pow_add, pow_add, pow_one]
    ring
  set low := ∑ t ∈ Finset.range idx, d t * base ^ t
  set high := ∑ t ∈ Finset.range (m - idx - 1), d (idx + 1 + t) * base ^ t
  rw [hsplit, hhi_eq]
  have hrearr : low + d idx * base ^ idx + high * base * base ^ idx =
      low + (d idx + high * base) * base ^ idx := by ring
  rw [hrearr, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlow_lt, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd idx hidx)]

/-! ### Exact Section 3 Value & Metric Cost Reductions (`main.tex:230-258`) -/

/-- Exact Section 3 bit-packing value table construction (`main.tex:232`):
`v_i(r_i(j)) = 2 ^ ((i * n + (n - 1 - j)) * B(n))`, where `B(n) = ⌈log₂(n! + 1)⌉`.
Returns `[]` on invalid profiles. -/
@[expose] def section3ValueTable (P : ProfileTable) : ValueTable :=
  if isValidProfileTable P then
    let n := P.length
    let B := bitBlockWidth n
    (List.range n).map fun i ↦
      let row := P.getD i []
      (List.range n).map fun g ↦
        2 ^ ((i * n + (n - 1 - row.idxOf g)) * B)
  else []

/-- Exact Section 3 bit-packing metric cost table construction (`main.tex:233`):
`c_i(r_i(j)) = 2 ^ (n² * B(n)) + 2 ^ ((i * n + j) * B(n))`. Returns `[]` on invalid profiles. -/
@[expose] def section3MetricCostTable (P : ProfileTable) : MetricCostTable :=
  if isValidProfileTable P then
    let n := P.length
    let B := bitBlockWidth n
    let M := 2 ^ (n * n * B)
    (List.range n).map fun i ↦
      let row := P.getD i []
      (List.range n).map fun g ↦
        M + 2 ^ ((i * n + row.idxOf g) * B)
  else []

lemma section3ValueTable_length {P : ProfileTable} (hP : isValidProfileTable P = true) :
    (section3ValueTable P).length = P.length := by
  simp [section3ValueTable, hP]

lemma section3MetricCostTable_length {P : ProfileTable} (hP : isValidProfileTable P = true) :
    (section3MetricCostTable P).length = P.length := by
  simp [section3MetricCostTable, hP]

lemma section3ValueTable_getD {P : ProfileTable} (hP : isValidProfileTable P = true)
    (i g : Fin P.length) :
    ((section3ValueTable P)[i.val]'(by rw [section3ValueTable_length hP]; exact i.isLt)).getD
        g.val 0 =
      2 ^ ((i.val * P.length + (P.length - 1 - ((profileOfTable P i).symm g).val)) *
        bitBlockWidth P.length) := by
  simp only [section3ValueTable, hP, ↓reduceIte, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range g.isLt, Option.map_some,
    Option.getD_some, List.getElem?_eq_getElem i.isLt, profileOfTable_symm_apply_val hP]

lemma section3MetricCostTable_getD {P : ProfileTable} (hP : isValidProfileTable P = true)
    (i g : Fin P.length) :
    ((section3MetricCostTable P)[i.val]'(by
        rw [section3MetricCostTable_length hP]; exact i.isLt)).getD g.val 0 =
      2 ^ (P.length * P.length * bitBlockWidth P.length) +
        2 ^ ((i.val * P.length + ((profileOfTable P i).symm g).val) *
          bitBlockWidth P.length) := by
  simp only [section3MetricCostTable, hP, ↓reduceIte, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range g.isLt, Option.map_some,
    Option.getD_some, List.getElem?_eq_getElem i.isLt, profileOfTable_symm_apply_val hP]

/-- Every entry of `section3MetricCostTable P` lies strictly in `(M, 2 * M)` for
`M = 2 ^ (n² * B(n))`, so `section3MetricCostTable P` defines a genuine metric space on
`Fin n ⊕ Fin n` (`main.tex:233`). -/
theorem section3MetricCostTable_isBipartiteMetric {P : ProfileTable}
    (hP : isValidProfileTable P = true) :
    ∀ i g : Fin (section3MetricCostTable P).length,
      2 ^ (P.length * P.length * bitBlockWidth P.length) <
        (section3MetricCostTable P)[i.val].getD g.val 0 ∧
      (section3MetricCostTable P)[i.val].getD g.val 0 <
        2 * 2 ^ (P.length * P.length * bitBlockWidth P.length) := by
  intro i g
  have hlen := section3MetricCostTable_length hP
  let i' : Fin P.length := ⟨i.val, hlen ▸ i.isLt⟩
  let g' : Fin P.length := ⟨g.val, hlen ▸ g.isLt⟩
  have hget := section3MetricCostTable_getD hP i' g'
  change 2 ^ (P.length * P.length * bitBlockWidth P.length) <
      (section3MetricCostTable P)[i'.val].getD g'.val 0 ∧
    (section3MetricCostTable P)[i'.val].getD g'.val 0 <
      2 * 2 ^ (P.length * P.length * bitBlockWidth P.length)
  rw [hget]
  let n := P.length
  let B := bitBlockWidth n
  have hB : 0 < B := bitBlockWidth_pos n
  have hidx_lt : i'.val * n + ((profileOfTable P i').symm g').val < n * n := by
    have h1 : i'.val + 1 ≤ n := i'.isLt
    have h2 : ((profileOfTable P i').symm g').val < n := ((profileOfTable P i').symm g').isLt
    nlinarith
  have hexp_lt : (i'.val * n + ((profileOfTable P i').symm g').val) * B < n * n * B :=
    Nat.mul_lt_mul_of_pos_right hidx_lt hB
  have hpow_pos : 0 < 2 ^ ((i'.val * n + ((profileOfTable P i').symm g').val) * B) :=
    Nat.two_pow_pos _
  have hpow_lt : 2 ^ ((i'.val * n + ((profileOfTable P i').symm g').val) * B) < 2 ^ (n * n * B) :=
    Nat.pow_lt_pow_right (by norm_num) hexp_lt
  dsimp only [n, B] at hpow_pos hpow_lt
  omega

private lemma serialDictatorship_cast_eq {m n : ℕ} (h : m = n) (P₁ : Profile m) (P₂ : Profile n)
    (hP : ∀ (i : Fin n), P₁ ⟨i.val, h.symm ▸ i.isLt⟩ =
      (Equiv.cast (congrArg Fin h)).trans ((P₂ i).trans (Equiv.cast (congrArg Fin h.symm))))
    (σ : Equiv.Perm (Fin m)) (a : Fin n) :
    (serialDictatorship P₁ σ ⟨a.val, h.symm ▸ a.isLt⟩).val =
      (serialDictatorship P₂
        ((Equiv.cast (congrArg Fin h.symm)).trans (σ.trans (Equiv.cast (congrArg Fin h))))
        a).val := by
  subst h
  have heq : P₁ = P₂ := by
    funext i; ext k; simpa using congrArg (fun e ↦ (e k).val) (hP i)
  subst heq
  rfl

private lemma fin_cast_val {a b : ℕ} (h : a = b) (x : Fin a) :
    (Equiv.cast (congrArg Fin h) x).val = x.val := by
  subst h; rfl

/-- The preference profile induced by `section3ValueTable P` coincides with `profileOfTable P`. -/
lemma section3ValueTable_pref_eq {P : ProfileTable} (hP : isValidProfileTable P = true)
    (i : Fin P.length) :
    (valueInstanceOfTable (section3ValueTable P)).pref
        ⟨i.val, (section3ValueTable_length hP).symm ▸ i.isLt⟩ =
      (Equiv.cast (congrArg Fin (section3ValueTable_length hP))).trans
        ((profileOfTable P i).trans
          (Equiv.cast (congrArg Fin (section3ValueTable_length hP).symm))) := by
  -- Prove directly when cast via `section3ValueTable_length hP`
  have hlen : (section3ValueTable P).length = P.length := section3ValueTable_length hP
  let q : Equiv.Perm (Fin (section3ValueTable P).length) :=
    (Equiv.cast (congrArg Fin hlen)).trans ((profileOfTable P i).trans
      (Equiv.cast (congrArg Fin hlen.symm)))
  let f : Fin (section3ValueTable P).length → ℝ := fun g ↦
    -((section3ValueTable P)[i.val]'(hlen.symm ▸ i.isLt) |>.getD g.val 0 : ℝ)
  have hstrict : StrictMono (fun k : Fin (section3ValueTable P).length ↦ f (q k)) := by
    intro a b hab
    have ha_lt : a.val < P.length := hlen ▸ a.isLt
    have hb_lt : b.val < P.length := hlen ▸ b.isLt
    have hget_a := section3ValueTable_getD hP i ⟨(q a).val, hlen ▸ (q a).isLt⟩
    have hget_b := section3ValueTable_getD hP i ⟨(q b).val, hlen ▸ (q b).isLt⟩
    have hqa : ((profileOfTable P i).symm ⟨(q a).val, hlen ▸ (q a).isLt⟩).val = a.val := by
      have h1 : (⟨(q a).val, hlen ▸ (q a).isLt⟩ : Fin P.length) =
          profileOfTable P i ⟨a.val, ha_lt⟩ := by
        apply Fin.ext
        dsimp only [q, Equiv.trans_apply]
        rw [fin_cast_val hlen.symm]
        exact congrArg (fun x ↦ (profileOfTable P i x).val) (Fin.ext (fin_cast_val hlen a))
      rw [h1, Equiv.symm_apply_apply]
    have hqb : ((profileOfTable P i).symm ⟨(q b).val, hlen ▸ (q b).isLt⟩).val = b.val := by
      have h1 : (⟨(q b).val, hlen ▸ (q b).isLt⟩ : Fin P.length) =
          profileOfTable P i ⟨b.val, hb_lt⟩ := by
        apply Fin.ext
        dsimp only [q, Equiv.trans_apply]
        rw [fin_cast_val hlen.symm]
        exact congrArg (fun x ↦ (profileOfTable P i x).val) (Fin.ext (fin_cast_val hlen b))
      rw [h1, Equiv.symm_apply_apply]
    change -(((section3ValueTable P)[i.val]'(hlen.symm ▸ i.isLt)).getD (q a).val 0 : ℝ) <
      -(((section3ValueTable P)[i.val]'(hlen.symm ▸ i.isLt)).getD (q b).val 0 : ℝ)
    rw [hget_a, hget_b, hqa, hqb, neg_lt_neg_iff]
    have hB : 0 < bitBlockWidth P.length := bitBlockWidth_pos P.length
    have hlt_nat : (i.val * P.length + (P.length - 1 - b.val)) * bitBlockWidth P.length <
        (i.val * P.length + (P.length - 1 - a.val)) * bitBlockWidth P.length := by
      refine Nat.mul_lt_mul_of_pos_right ?_ hB
      have hab' : a.val < b.val := hab
      omega
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt_nat
  have hsort := tuple_sort_eq_of_strictMono (f := f) q hstrict
  ext k
  simpa [valueInstanceOfTable, q, f] using congrArg (fun e ↦ (e k).val) hsort

/-- Exact bit-block recovery for Section 3 in the value setting (`main.tex:239-247`):
for every valid profile `P` and every agent `i` and item `g`, shifting `scaledExpectedSW` right by
`(i * n + (n - 1 - rank_i(g))) * B(n)` bits and reducing modulo `2 ^ B(n)` recovers
`rsdLotteryEntry (P, i, g)`. -/
theorem section3ValueTable_extract {P : ProfileTable} (hP : isValidProfileTable P = true)
    (i g : Fin P.length) :
    (scaledExpectedSW (section3ValueTable P) /
        2 ^ ((i.val * P.length + (P.length - 1 - P[i.val].idxOf g.val)) *
          bitBlockWidth P.length)) %
      2 ^ bitBlockWidth P.length =
      rsdLotteryEntry (P, i.val, g.val) := by
  let n := P.length
  let B := bitBlockWidth n
  let V := section3ValueTable P
  have hlen : V.length = n := section3ValueTable_length hP
  -- Cast `Fin V.length ≃ Fin n`
  have hsd_cast : ∀ (σ : Equiv.Perm (Fin V.length)) (a : Fin n),
      (serialDictatorship (valueInstanceOfTable V).pref σ ⟨a.val, hlen.symm ▸ a.isLt⟩).val =
        (serialDictatorship (profileOfTable P)
          ((Equiv.cast (congrArg Fin hlen.symm)).trans (σ.trans (Equiv.cast (congrArg Fin hlen))))
          a).val :=
    serialDictatorship_cast_eq hlen (valueInstanceOfTable V).pref (profileOfTable P)
      (fun a ↦ section3ValueTable_pref_eq hP a)
  -- Rewrite `scaledExpectedSW V` as positional sum over `t < n * n`
  have hsum_eq : scaledExpectedSW V =
      ∑ t ∈ Finset.range (n * n),
        (let a := t / n
         let r := n - 1 - t % n
         if h : a < n ∧ r < n then
           rsdLotteryEntry (P, a, (profileOfTable P ⟨a, h.1⟩ ⟨r, h.2⟩).val)
         else 0) * (2 ^ B) ^ t := by
    have hreidx : scaledExpectedSW V =
        ∑ σ : Equiv.Perm (Fin n), ∑ a : Fin n,
          2 ^ ((a.val * n + (n - 1 -
            ((profileOfTable P a).symm (serialDictatorship (profileOfTable P) σ a)).val)) * B) := by
      unfold scaledExpectedSW
      let ePerm : Equiv.Perm (Fin V.length) ≃ Equiv.Perm (Fin n) :=
        Equiv.permCongr (Equiv.cast (congrArg Fin hlen))
      rw [← Equiv.sum_comp ePerm.symm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Equiv.sum_comp (Equiv.cast (congrArg Fin hlen.symm))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsd := hsd_cast (ePerm.symm σ) a
      have he_eq : (Equiv.cast (congrArg Fin hlen.symm)).trans
          ((ePerm.symm σ).trans (Equiv.cast (congrArg Fin hlen))) = σ := by
        ext x; simp [ePerm]
      rw [he_eq] at hsd
      have hcast_a : Equiv.cast (congrArg Fin hlen.symm) a = ⟨a.val, hlen.symm ▸ a.isLt⟩ :=
        Fin.ext (fin_cast_val hlen.symm a)
      rw [hcast_a]
      have hget := section3ValueTable_getD hP a (serialDictatorship (profileOfTable P) σ a)
      rw [← hsd] at hget
      exact hget
    rw [hreidx, Finset.sum_comm]
    have hpair : ∑ a : Fin n, ∑ σ : Equiv.Perm (Fin n),
          2 ^ ((a.val * n + (n - 1 -
            ((profileOfTable P a).symm (serialDictatorship (profileOfTable P) σ a)).val)) * B) =
        ∑ a : Fin n, ∑ r : Fin n,
          rsdLotteryEntry (P, a.val, (profileOfTable P a r).val) *
            (2 ^ B) ^ (a.val * n + (n - 1 - r.val)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hstep : ∑ σ : Equiv.Perm (Fin n),
            2 ^ ((a.val * n + (n - 1 -
              ((profileOfTable P a).symm (serialDictatorship (profileOfTable P) σ a)).val)) * B) =
          ∑ σ : Equiv.Perm (Fin n), ∑ r : Fin n,
            (if serialDictatorship (profileOfTable P) σ a = profileOfTable P a r then 1 else 0) *
              2 ^ ((a.val * n + (n - 1 - r.val)) * B) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_eq_single
          ((profileOfTable P a).symm (serialDictatorship (profileOfTable P) σ a))]
        · simp
        · intro r _ hr
          have hne : serialDictatorship (profileOfTable P) σ a ≠ profileOfTable P a r := fun h ↦
            hr (by rw [h, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_mul, ← rsdLotteryEntry_eq_sum_indicator hP a (profileOfTable P a r),
        ← pow_mul, mul_comm B]
    rw [hpair]
    -- Bijection `Fin n × Fin n ≃ Finset.range (n * n)` via `(a, r) ↦ a * n + (n - 1 - r)`
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun (p : Fin n × Fin n) _ ↦ p.1.val * n + (n - 1 - p.2.val))
      (fun p _ ↦ Finset.mem_range.mpr (by
        have h1 : p.1.val + 1 ≤ n := p.1.isLt
        have h2 : n - 1 - p.2.val < n := by omega
        nlinarith))
      (fun p₁ _ p₂ _ heq ↦ by
        have h1 : n - 1 - p₁.2.val < n := by omega
        have h2 : n - 1 - p₂.2.val < n := by omega
        have hdiv : p₁.1.val = p₂.1.val := by
          have := congrArg (· / n) heq
          have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p₁.1.isLt
          rw [mul_comm p₁.1.val n, mul_comm p₂.1.val n, Nat.mul_add_div hn0, Nat.div_eq_of_lt h1,
            Nat.mul_add_div hn0, Nat.div_eq_of_lt h2] at this
          simpa using this
        have hmod : n - 1 - p₁.2.val = n - 1 - p₂.2.val := by
          have := congrArg (· % n) heq
          rw [mul_comm p₁.1.val n, mul_comm p₂.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt h1,
            Nat.mul_add_mod, Nat.mod_eq_of_lt h2] at this
          exact this
        exact Prod.ext (Fin.ext hdiv) (Fin.ext (by omega)))
      (fun t ht ↦ by
        have ht_lt : t < n * n := Finset.mem_range.mp ht
        have hn0 : 0 < n := by
          by_contra h0
          have hn_zero : n = 0 := by omega
          rw [hn_zero] at ht_lt
          simp at ht_lt
        have ha : t / n < n := Nat.div_lt_of_lt_mul ht_lt
        have hr : n - 1 - t % n < n := by omega
        refine ⟨(⟨t / n, ha⟩, ⟨n - 1 - t % n, hr⟩), Finset.mem_univ _, ?_⟩
        have hmod_lt : t % n < n := Nat.mod_lt t hn0
        have hdiv_mod := Nat.div_add_mod t n
        have : n - 1 - (n - 1 - t % n) = t % n := by omega
        rw [this, mul_comm]
        exact hdiv_mod)
      (fun p _ ↦ by
        have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
        have hlt : n - 1 - p.2.val < n := by omega
        have hdiv : (p.1.val * n + (n - 1 - p.2.val)) / n = p.1.val := by
          rw [mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hlt, add_zero]
        have hmod : (p.1.val * n + (n - 1 - p.2.val)) % n = n - 1 - p.2.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hsub : n - 1 - (n - 1 - p.2.val) = p.2.val := by omega
        simp only [hdiv, hmod, hsub, p.1.isLt, p.2.isLt, and_self, ↓reduceDIte, Fin.eta])
  set idx := i.val * n + (n - 1 - P[i.val].idxOf g.val)
  have hrank : P[i.val].idxOf g.val = ((profileOfTable P i).symm g).val :=
    (profileOfTable_symm_apply_val hP i g).symm
  have hidx_lt : idx < n * n := by
    have h1 : i.val + 1 ≤ n := i.isLt
    have h2 : n - 1 - P[i.val].idxOf g.val < n := by omega
    dsimp only [idx]
    nlinarith
  have hbase : 1 < 2 ^ B := by
    have hB : 0 < B := bitBlockWidth_pos n
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  change (scaledExpectedSW V / 2 ^ (idx * B)) % 2 ^ B = rsdLotteryEntry (P, i.val, g.val)
  rw [hsum_eq, show 2 ^ (idx * B) = (2 ^ B) ^ idx by rw [← pow_mul, mul_comm]]
  rw [digit_extract_sum_pow hbase _ (fun t _ ↦ by
    dsimp only
    split_ifs with h
    · exact (rsdLotteryEntry_le_factorial _).trans_lt (factorial_lt_two_pow_bitBlockWidth n)
    · exact Nat.two_pow_pos B) idx hidx_lt]
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hr_lt : ((profileOfTable P i).symm g).val < n := ((profileOfTable P i).symm g).isLt
  have hrem_lt : n - 1 - P[i.val].idxOf g.val < n := by omega
  have hdiv : idx / n = i.val := by
    dsimp only [idx]
    rw [mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hrem_lt, add_zero]
  have hmod : idx % n = n - 1 - P[i.val].idxOf g.val := by
    dsimp only [idx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hsub : n - 1 - (n - 1 - P[i.val].idxOf g.val) = ((profileOfTable P i).symm g).val := by
    omega
  have hi_lt : i.val < n := i.isLt
  simp only [hdiv, hmod, hsub, hi_lt, hr_lt, and_self, ↓reduceDIte, Fin.eta,
    Equiv.apply_symm_apply]

/-- The preference profile induced by `section3MetricCostTable P` coincides with
`profileOfTable P`. -/
lemma section3MetricCostTable_pref_eq {P : ProfileTable} (hP : isValidProfileTable P = true)
    (i : Fin P.length) :
    costPrefOfTable (section3MetricCostTable P)
        ⟨i.val, (section3MetricCostTable_length hP).symm ▸ i.isLt⟩ =
      (Equiv.cast (congrArg Fin (section3MetricCostTable_length hP))).trans
        ((profileOfTable P i).trans
          (Equiv.cast (congrArg Fin (section3MetricCostTable_length hP).symm))) := by
  have hlen : (section3MetricCostTable P).length = P.length := section3MetricCostTable_length hP
  let q : Equiv.Perm (Fin (section3MetricCostTable P).length) :=
    (Equiv.cast (congrArg Fin hlen)).trans ((profileOfTable P i).trans
      (Equiv.cast (congrArg Fin hlen.symm)))
  let f : Fin (section3MetricCostTable P).length → ℝ := fun g ↦
    (((section3MetricCostTable P)[i.val]'(hlen.symm ▸ i.isLt)).getD g.val 0 : ℝ)
  have hstrict : StrictMono (fun k : Fin (section3MetricCostTable P).length ↦ f (q k)) := by
    intro a b hab
    have ha_lt : a.val < P.length := hlen ▸ a.isLt
    have hb_lt : b.val < P.length := hlen ▸ b.isLt
    have hget_a := section3MetricCostTable_getD hP i ⟨(q a).val, hlen ▸ (q a).isLt⟩
    have hget_b := section3MetricCostTable_getD hP i ⟨(q b).val, hlen ▸ (q b).isLt⟩
    have hqa : ((profileOfTable P i).symm ⟨(q a).val, hlen ▸ (q a).isLt⟩).val = a.val := by
      have h1 : (⟨(q a).val, hlen ▸ (q a).isLt⟩ : Fin P.length) =
          profileOfTable P i ⟨a.val, ha_lt⟩ := by
        apply Fin.ext
        dsimp only [q, Equiv.trans_apply]
        rw [fin_cast_val hlen.symm]
        exact congrArg (fun x ↦ (profileOfTable P i x).val) (Fin.ext (fin_cast_val hlen a))
      rw [h1, Equiv.symm_apply_apply]
    have hqb : ((profileOfTable P i).symm ⟨(q b).val, hlen ▸ (q b).isLt⟩).val = b.val := by
      have h1 : (⟨(q b).val, hlen ▸ (q b).isLt⟩ : Fin P.length) =
          profileOfTable P i ⟨b.val, hb_lt⟩ := by
        apply Fin.ext
        dsimp only [q, Equiv.trans_apply]
        rw [fin_cast_val hlen.symm]
        exact congrArg (fun x ↦ (profileOfTable P i x).val) (Fin.ext (fin_cast_val hlen b))
      rw [h1, Equiv.symm_apply_apply]
    change (((section3MetricCostTable P)[i.val]'(hlen.symm ▸ i.isLt)).getD (q a).val 0 : ℝ) <
      (((section3MetricCostTable P)[i.val]'(hlen.symm ▸ i.isLt)).getD (q b).val 0 : ℝ)
    rw [hget_a, hget_b, hqa, hqb]
    have hB : 0 < bitBlockWidth P.length := bitBlockWidth_pos P.length
    have hlt_nat : (i.val * P.length + a.val) * bitBlockWidth P.length <
        (i.val * P.length + b.val) * bitBlockWidth P.length :=
      Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hab _) hB
    have hpow : 2 ^ ((i.val * P.length + a.val) * bitBlockWidth P.length) <
        2 ^ ((i.val * P.length + b.val) * bitBlockWidth P.length) :=
      Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt_nat
    exact_mod_cast Nat.add_lt_add_left hpow _
  have hsort := tuple_sort_eq_of_strictMono (f := f) q hstrict
  ext k
  simpa [costPrefOfTable, q, f] using congrArg (fun e ↦ (e k).val) hsort

/-- Exact bit-block recovery for Section 3 in the metric cost setting (`main.tex:249-258`):
`scaledExpectedSC (section3MetricCostTable P)` equals `(n * n!) * 2^(n² B) + ∑ L_{i, j} 2^((in+j)B)`
(note: the high-bit block holds `n * n!`, which is a multiple of `2^(n² B)` and leaves every lower
block untouched), so shifting right by `(i * n + rank_i(g)) * B(n)` bits and reducing modulo
`2 ^ B(n)` recovers `rsdLotteryEntry (P, i, g)`. -/
theorem section3MetricCostTable_extract {P : ProfileTable} (hP : isValidProfileTable P = true)
    (i g : Fin P.length) :
    (scaledExpectedSC (section3MetricCostTable P) /
        2 ^ ((i.val * P.length + P[i.val].idxOf g.val) * bitBlockWidth P.length)) %
      2 ^ bitBlockWidth P.length =
      rsdLotteryEntry (P, i.val, g.val) := by
  let n := P.length
  let B := bitBlockWidth n
  let C := section3MetricCostTable P
  have hlen : C.length = n := section3MetricCostTable_length hP
  have hsd_cast : ∀ (σ : Equiv.Perm (Fin C.length)) (a : Fin n),
      (serialDictatorship (costPrefOfTable C) σ ⟨a.val, hlen.symm ▸ a.isLt⟩).val =
        (serialDictatorship (profileOfTable P)
          ((Equiv.cast (congrArg Fin hlen.symm)).trans (σ.trans (Equiv.cast (congrArg Fin hlen))))
          a).val :=
    serialDictatorship_cast_eq hlen (costPrefOfTable C) (profileOfTable P)
      (fun a ↦ section3MetricCostTable_pref_eq hP a)
  have hsum_eq : scaledExpectedSC C =
      (n * Nat.factorial n) * (2 ^ B) ^ (n * n) +
        ∑ t ∈ Finset.range (n * n),
          (let a := t / n
           let r := t % n
           if h : a < n ∧ r < n then
             rsdLotteryEntry (P, a, (profileOfTable P ⟨a, h.1⟩ ⟨r, h.2⟩).val)
           else 0) * (2 ^ B) ^ t := by
    have hreidx : scaledExpectedSC C =
        ∑ σ : Equiv.Perm (Fin n), ∑ a : Fin n,
          (2 ^ (n * n * B) +
            2 ^ ((a.val * n +
              ((profileOfTable P a).symm
                (serialDictatorship (profileOfTable P) σ a)).val) * B)) := by
      unfold scaledExpectedSC
      let ePerm : Equiv.Perm (Fin C.length) ≃ Equiv.Perm (Fin n) :=
        Equiv.permCongr (Equiv.cast (congrArg Fin hlen))
      rw [← Equiv.sum_comp ePerm.symm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Equiv.sum_comp (Equiv.cast (congrArg Fin hlen.symm))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsd := hsd_cast (ePerm.symm σ) a
      have he_eq : (Equiv.cast (congrArg Fin hlen.symm)).trans
          ((ePerm.symm σ).trans (Equiv.cast (congrArg Fin hlen))) = σ := by
        ext x; simp [ePerm]
      rw [he_eq] at hsd
      have hcast_a : Equiv.cast (congrArg Fin hlen.symm) a = ⟨a.val, hlen.symm ▸ a.isLt⟩ :=
        Fin.ext (fin_cast_val hlen.symm a)
      rw [hcast_a]
      have hget := section3MetricCostTable_getD hP a (serialDictatorship (profileOfTable P) σ a)
      rw [← hsd] at hget
      exact hget
    rw [hreidx]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_perm,
        smul_eq_mul, ← pow_mul]
      rw [mul_comm B]
      ring
    · rw [Finset.sum_comm]
      have hpair : ∑ a : Fin n, ∑ σ : Equiv.Perm (Fin n),
            2 ^ ((a.val * n +
              ((profileOfTable P a).symm (serialDictatorship (profileOfTable P) σ a)).val) * B) =
          ∑ a : Fin n, ∑ r : Fin n,
            rsdLotteryEntry (P, a.val, (profileOfTable P a r).val) *
              (2 ^ B) ^ (a.val * n + r.val) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hstep : ∑ σ : Equiv.Perm (Fin n),
              2 ^ ((a.val * n +
                ((profileOfTable P a).symm (serialDictatorship (profileOfTable P) σ a)).val) * B) =
            ∑ σ : Equiv.Perm (Fin n), ∑ r : Fin n,
              (if serialDictatorship (profileOfTable P) σ a = profileOfTable P a r then 1 else 0) *
                2 ^ ((a.val * n + r.val) * B) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_eq_single
          ((profileOfTable P a).symm (serialDictatorship (profileOfTable P) σ a))]
          · simp
          · intro r _ hr
            have hne : serialDictatorship (profileOfTable P) σ a ≠ profileOfTable P a r := fun h ↦
              hr (by rw [h, Equiv.symm_apply_apply])
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_mul, ← rsdLotteryEntry_eq_sum_indicator hP a (profileOfTable P a r),
          ← pow_mul, mul_comm B]
      rw [hpair, ← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun (p : Fin n × Fin n) _ ↦ p.1.val * n + p.2.val)
        (fun p _ ↦ Finset.mem_range.mpr (by
          have h1 : p.1.val + 1 ≤ n := p.1.isLt
          have h2 : p.2.val < n := p.2.isLt
          nlinarith))
        (fun p₁ _ p₂ _ heq ↦ by
          have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p₁.1.isLt
          have hdiv : p₁.1.val = p₂.1.val := by
            have := congrArg (· / n) heq
            rw [mul_comm p₁.1.val n, mul_comm p₂.1.val n, Nat.mul_add_div hn0,
              Nat.div_eq_of_lt p₁.2.isLt, Nat.mul_add_div hn0, Nat.div_eq_of_lt p₂.2.isLt] at this
            simpa using this
          have hmod : p₁.2.val = p₂.2.val := by
            have := congrArg (· % n) heq
            rw [mul_comm p₁.1.val n, mul_comm p₂.1.val n, Nat.mul_add_mod,
              Nat.mod_eq_of_lt p₁.2.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.isLt] at this
            exact this
          exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
        (fun t ht ↦ by
          have ht_lt : t < n * n := Finset.mem_range.mp ht
          have hn0 : 0 < n := by
            by_contra h0
            have hn_zero : n = 0 := by omega
            rw [hn_zero] at ht_lt
            simp at ht_lt
          refine ⟨(⟨t / n, Nat.div_lt_of_lt_mul ht_lt⟩, ⟨t % n, Nat.mod_lt t hn0⟩),
            Finset.mem_univ _, ?_⟩
          rw [mul_comm]
          exact Nat.div_add_mod t n)
        (fun p _ ↦ by
          have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
          have hdiv : (p.1.val * n + p.2.val) / n = p.1.val := by
            rw [mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt p.2.isLt, add_zero]
          have hmod : (p.1.val * n + p.2.val) % n = p.2.val := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
          simp only [hdiv, hmod, p.1.isLt, p.2.isLt, and_self, ↓reduceDIte, Fin.eta])
  set idx := i.val * n + P[i.val].idxOf g.val
  have hrank : P[i.val].idxOf g.val = ((profileOfTable P i).symm g).val :=
    (profileOfTable_symm_apply_val hP i g).symm
  have hr_lt : ((profileOfTable P i).symm g).val < n := ((profileOfTable P i).symm g).isLt
  have hidx_lt : idx < n * n := by
    have h1 : i.val + 1 ≤ n := i.isLt
    have h2 : P[i.val].idxOf g.val < n := hrank ▸ hr_lt
    dsimp only [idx]
    nlinarith
  have hbase : 1 < 2 ^ B := by
    have hB : 0 < B := bitBlockWidth_pos n
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  change (scaledExpectedSC C / 2 ^ (idx * B)) % 2 ^ B = rsdLotteryEntry (P, i.val, g.val)
  rw [hsum_eq, show 2 ^ (idx * B) = (2 ^ B) ^ idx by rw [← pow_mul, mul_comm]]
  -- Separate the high term `(n * n!) * (2^B)^(n^2)` which is divisible by `(2^B)^(idx + 1)`
  have hhigh_eq : (n * Nat.factorial n) * (2 ^ B) ^ (n * n) =
      (2 ^ B) ^ idx * ((n * Nat.factorial n) * (2 ^ B) ^ (n * n - idx - 1) * 2 ^ B) := by
    have hexp : n * n = (n * n - idx - 1) + 1 + idx := by omega
    conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
    ring
  rw [hhigh_eq, Nat.mul_add_div (pow_pos (Nat.two_pow_pos B) idx),
    show ((n * Nat.factorial n) * (2 ^ B) ^ (n * n - idx - 1) * 2 ^ B +
      (∑ t ∈ Finset.range (n * n), _) / (2 ^ B) ^ idx) % 2 ^ B =
      ((∑ t ∈ Finset.range (n * n), _) / (2 ^ B) ^ idx) % 2 ^ B by
      rw [add_comm, Nat.add_mul_mod_self_right]]
  rw [digit_extract_sum_pow hbase _ (fun t _ ↦ by
    dsimp only
    split_ifs with h
    · exact (rsdLotteryEntry_le_factorial _).trans_lt (factorial_lt_two_pow_bitBlockWidth n)
    · exact Nat.two_pow_pos B) idx hidx_lt]
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hrem_lt : P[i.val].idxOf g.val < n := hrank ▸ hr_lt
  have hdiv : idx / n = i.val := by
    dsimp only [idx]
    rw [mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hrem_lt, add_zero]
  have hmod : idx % n = P[i.val].idxOf g.val := by
    dsimp only [idx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hi_lt : i.val < n := i.isLt
  simp only [hdiv, hmod, hrank, hi_lt, hr_lt, and_self, ↓reduceDIte, Fin.eta,
    Equiv.apply_symm_apply]

end Papers.arxiv_2405_14316

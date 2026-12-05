module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, "Connections between Bressan's
   Mixing Conjecture, the Branched Optimal Transport and Combinatorial Optimization",
   arXiv:2403.02433, https://arxiv.org/abs/2403.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2403_02433.Bressan1D
public import Papers.arxiv_2403_02433.Combinatorics

import Mathlib.Data.Fin.VecNotation

/-!
# Branched Optimal Transport and Series Representation of Book-Shifting

Formalization of Section 4 (`BOT.tex`) and the graph/tree cost results of Section 5
(`Combinatorics.tex`) of Bohan Zhou (`arXiv:2403.02433v1`): alternating-series book shifting, the
bijection with admissible non-crossing parent trees (`lem: P3`), the tree cost rearrangement
identity (`\eqref{eq: re-arrange_P}`), the worked five-stack example (`eg: eg1`), and the
branched optimal transport formulation (`prob: BOT_formulation`) with Bressan's lower bound.

## Main declarations

* `AlternatingSeries`, `AlternatingSeries.totalLength`, `AlternatingSeries.mergeAt`,
  `AlternatingSeries.mergeAtCost`, `SeriesSortingPlan`, `SeriesSortingPlan.cost`,
  `remark_reverse_operation_cheaper`: discrete alternating stack plans and Section 4.1 remark.
* `SeriesSortingPlan.toParent`, `seriesSortingPlan_toParent_admissible`,
  `admissibleParentToSeriesPlan`, `admissibleParent_iff_exists_seriesSortingPlan`,
  `exampleN4_no_seriesSortingPlan`: equivalence with admissible parent trees (`lem: P3`).
* `heavisideIndicator`, `treeFlowEdgeCost`, `rearrangedTreeCost`, `treeFlowEdgeCost_eq_rearranged`,
  `rootedTreeMinCost`, `rootedTreeMinCost_le`: tree cost rearrangement and rooted-tree problem.
* `exampleEg1Series`, `exampleEg1Plan`, `exampleEg1_series_cost_eq`, `exampleEg1Parent`,
  `exampleEg1Parent_admissible`, `exampleEg1_tree_cost_eq`: worked example (`eg: eg1`).
* `CollinearOrderedMetric`, `TransportGraph`, `TransportGraph.cost`, `IsAncestor`,
  `parentTransportGraph`, `parentTransportGraph_cost_eq`, `inducedSeriesDensity`,
  `seriesSortingPlan_to_sortingPlan`, `parentTransportGraph_cost_lower_bound`: Kirchhoff flow
  networks and Bressan's `C(κ) |log ε|` lower bound (`prob: BOT_formulation`).

## Source correspondence

* `BOT.tex` (Section 4.1, Remark, `eg: eg1`, `prob: BOT_formulation`, `\eqref{eq: Kirchoff}`,
  `\eqref{eq: book_branch}`).
* `Combinatorics.tex` (`lem: P3`, `\eqref{eq: re-arrange_P}`, `prop: bressan1d_rooted_tree`).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2403_02433

/-! ### 1. Alternating Series Representation of Book-Shifting (`BOT.tex` §4.1) -/

/-- A discrete alternating sequence of `k` positive white book stacks `a_0, ..., a_{k-1}`
interleaved with `k` positive black book stacks `b_0, ..., b_{k-1}`. -/
structure AlternatingSeries (k : ℕ) where
  /-- Masses (or lengths) of the `k` white stacks. -/
  a : Fin k → ℝ
  /-- Masses (or lengths) of the `k` black stacks. -/
  b : Fin k → ℝ
  /-- Positivity of each white stack. -/
  ha : ∀ i : Fin k, 0 < a i
  /-- Positivity of each black stack. -/
  hb : ∀ i : Fin k, 0 < b i

/-- Total mass (or length) `∑_{i=0}^{k-1} (a_i + b_i)` of an alternating series. -/
@[expose] def AlternatingSeries.totalLength {k : ℕ} (S : AlternatingSeries k) : ℝ :=
  ∑ i : Fin k, (S.a i + S.b i)

theorem AlternatingSeries.totalLength_def {k : ℕ} (S : AlternatingSeries k) :
    S.totalLength = ∑ i : Fin k, (S.a i + S.b i) := rfl

/-- Total length of an alternating series is nonnegative. -/
theorem AlternatingSeries.totalLength_nonneg {k : ℕ} (S : AlternatingSeries k) :
    0 ≤ S.totalLength :=
  Finset.sum_nonneg fun i _ ↦ by linarith [S.ha i, S.hb i]

/-- Elementary transposition at index `j : Fin (k + 1)` on `S : AlternatingSeries (k + 1)`,
permuting white stack `a_j` past black stack `-b_j` and coalescing adjacent like-colored stacks. -/
@[expose] def AlternatingSeries.mergeAt {k : ℕ} (S : AlternatingSeries (k + 1)) (j : Fin (k + 1)) :
    AlternatingSeries k where
  a i := if i.val < j.val then S.a ⟨i.val, by omega⟩
    else if i.val = j.val then S.a j + S.a ⟨i.val + 1, by omega⟩
    else S.a ⟨i.val + 1, by omega⟩
  b i := if i.val + 1 < j.val then S.b ⟨i.val, by omega⟩
    else if i.val + 1 = j.val then S.b ⟨i.val, by omega⟩ + S.b j
    else S.b ⟨i.val + 1, by omega⟩
  ha i := by split_ifs <;> linarith [S.ha ⟨i.val, by omega⟩, S.ha j, S.ha ⟨i.val + 1, by omega⟩]
  hb i := by split_ifs <;> linarith [S.hb ⟨i.val, by omega⟩, S.hb j, S.hb ⟨i.val + 1, by omega⟩]

/-- Elementary transposition cost `a_j + b_j` of merging at index `j`. -/
@[expose] def AlternatingSeries.mergeAtCost {k : ℕ} (S : AlternatingSeries (k + 1))
    (j : Fin (k + 1)) : ℝ :=
  S.a j + S.b j

@[simp]
theorem AlternatingSeries.mergeAtCost_apply {k : ℕ} (S : AlternatingSeries (k + 1))
    (j : Fin (k + 1)) : S.mergeAtCost j = S.a j + S.b j := rfl

/-- A discrete sorting plan for `S : AlternatingSeries k`, consisting of `k` sequential
white-over-black elementary transpositions reducing `S` to the empty series. -/
inductive SeriesSortingPlan : {k : ℕ} → AlternatingSeries k → Type where
  | nil (S : AlternatingSeries 0) : SeriesSortingPlan S
  | cons {k : ℕ} {S : AlternatingSeries (k + 1)} (j : Fin (k + 1))
      (rest : SeriesSortingPlan (S.mergeAt j)) : SeriesSortingPlan S

/-- Total cumulative cost of a discrete `SeriesSortingPlan`. -/
@[expose] def SeriesSortingPlan.cost : {k : ℕ} → {S : AlternatingSeries k} →
    SeriesSortingPlan S → ℝ
  | 0, _, .nil _ => 0
  | _ + 1, S, .cons j rest => S.mergeAtCost j + rest.cost

@[simp]
theorem SeriesSortingPlan.cost_nil (S : AlternatingSeries 0) :
    (SeriesSortingPlan.nil S).cost = 0 := rfl

@[simp]
theorem SeriesSortingPlan.cost_cons {k : ℕ} {S : AlternatingSeries (k + 1)} (j : Fin (k + 1))
    (rest : SeriesSortingPlan (S.mergeAt j)) :
    (SeriesSortingPlan.cons j rest).cost = S.mergeAtCost j + rest.cost := rfl

/-- The two-stack alternating series `(5, -1, 1, -5)` from the Section 4.1 remark. -/
@[expose] def remarkSeries : AlternatingSeries 2 where
  a := ![5, 1]
  b := ![1, 5]
  ha i := by fin_cases i <;> norm_num
  hb i := by fin_cases i <;> norm_num

/-- Reverse black-white swap on `(5, -1, 1, -5)` (swapping `-1` and `1` at cost `2`, followed by
sorting `(6, -6)` at cost `12`) has total cost `14`, strictly cheaper than every forward
`SeriesSortingPlan` on `remarkSeries` (which all have cost `17`). -/
theorem remark_reverse_operation_cheaper :
    let revSeries : AlternatingSeries 1 :=
      { a := ![6], b := ![6], ha := fun _ ↦ by norm_num, hb := fun _ ↦ by norm_num }
    let revTailPlan : SeriesSortingPlan revSeries :=
      SeriesSortingPlan.cons 0 (SeriesSortingPlan.nil _)
    (∀ plan : SeriesSortingPlan remarkSeries, plan.cost = 17) ∧
      elementaryCost 1 1 + revTailPlan.cost = 14 ∧
      elementaryCost 1 1 + revTailPlan.cost < 17 := by
  intro revSeries revTailPlan
  refine ⟨fun plan ↦ ?_, ?_, ?_⟩
  · cases plan with
    | cons j rest => cases rest with
      | cons j' rest' => cases rest' with
        | nil _ =>
          fin_cases j <;> fin_cases j' <;>
            (simp only [SeriesSortingPlan.cost_cons, SeriesSortingPlan.cost_nil,
              AlternatingSeries.mergeAtCost_apply];
             simp [AlternatingSeries.mergeAt, remarkSeries]; norm_num)
  · simp [revTailPlan, revSeries, elementaryCost_apply]; norm_num
  · simp [revTailPlan, revSeries, elementaryCost_apply]; norm_num

/-! ### 2. Parent Tree Correspondence (`lem: P3`, `Combinatorics.tex`) -/

private def mergeVertex {k : ℕ} (j : Fin (k + 1)) (v : Fin (k + 2)) : Fin (k + 1) :=
  if hv : v.val ≤ j.val then ⟨v.val, by omega⟩ else ⟨v.val - 1, by omega⟩
private def unmergeVertex {k : ℕ} (j : Fin (k + 1)) (u : Fin (k + 1)) : Fin (k + 2) :=
  if hu : u.val < j.val then ⟨u.val, by omega⟩ else ⟨u.val + 1, by omega⟩
private lemma mergeVertex_unmergeVertex {k : ℕ} (j : Fin (k + 1)) (u : Fin (k + 1)) :
    mergeVertex j (unmergeVertex j u) = u := by
  ext; simp only [mergeVertex, unmergeVertex]; split_ifs with h1 h2 h3
  · rfl
  · exact absurd (show u.val ≤ j.val by omega) h2
  · exact absurd h3 (show ¬ u.val + 1 ≤ j.val by omega)
  · exact Nat.add_sub_cancel u.val 1
private lemma unmergeVertex_mergeVertex_of_ne {k : ℕ} (j : Fin (k + 1)) {v : Fin (k + 2)}
    (hv : v.val ≠ j.val) : unmergeVertex j (mergeVertex j v) = v := by
  ext; simp only [mergeVertex, unmergeVertex]; split_ifs with h1 h2 h3
  · rfl
  · exact absurd (show v.val < j.val by omega) h2
  · exact absurd h3 (show ¬ v.val - 1 < j.val by omega)
  · exact Nat.sub_add_cancel (show 1 ≤ v.val by omega)
private lemma unmergeVertex_lt_iff {k : ℕ} (j : Fin (k + 1)) (u₁ u₂ : Fin (k + 1)) :
    unmergeVertex j u₁ < unmergeVertex j u₂ ↔ u₁ < u₂ := by
  simp only [Fin.lt_def, unmergeVertex]; split_ifs <;> simp <;> omega
private lemma mergeVertex_monotone {k : ℕ} (j : Fin (k + 1)) {v₁ v₂ : Fin (k + 2)} (h : v₁ ≤ v₂) :
    mergeVertex j v₁ ≤ mergeVertex j v₂ := by
  simp only [Fin.le_def, mergeVertex] at h ⊢; split_ifs <;> simp <;> omega

/-- Parent function `Fin (k + 1) → Fin (k + 1)` induced by a discrete sorting plan on
`S : AlternatingSeries k`, with root at `k`. -/
def SeriesSortingPlan.toParent : {k : ℕ} → {S : AlternatingSeries k} →
    SeriesSortingPlan S → Fin (k + 1) → Fin (k + 1)
  | 0, _, .nil _ => fun _ ↦ 0
  | _ + 1, _, .cons j rest => fun v ↦
      if v.val = j.val then ⟨j.val + 1, by omega⟩
      else unmergeVertex j (rest.toParent (mergeVertex j v))

/-- Every discrete `SeriesSortingPlan` induces an admissible (non-crossing) parent function. -/
theorem seriesSortingPlan_toParent_admissible {k : ℕ} {S : AlternatingSeries k}
    (plan : SeriesSortingPlan S) : IsAdmissibleParent plan.toParent := by
  induction plan with
  | nil _ =>
    rw [isAdmissibleParent_iff, isParentFunction_iff]
    exact ⟨⟨fun _ hi ↦ by omega, fun _ _ ↦ by ext; omega⟩, fun _ _ _ _ ↦ by omega⟩
  | @cons k S j rest ih =>
    rw [isAdmissibleParent_iff, isParentFunction_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v hv; simp only [SeriesSortingPlan.toParent]; split_ifs with hvj
      · simp only [Fin.lt_def]; omega
      · have hlt := ih.toIsParentFunction.lt_of_lt (i := mergeVertex j v)
          (by dsimp only [mergeVertex]; split_ifs <;> simp <;> omega)
        rwa [← unmergeVertex_lt_iff j, unmergeVertex_mergeVertex_of_ne j hvj] at hlt
    · intro v hv; have hvj : v.val ≠ j.val := by omega
      simp only [SeriesSortingPlan.toParent, hvj, ↓reduceIte]
      rw [ih.toIsParentFunction.root_eq
        (by dsimp only [mergeVertex]; split_ifs <;> simp <;> omega)]
      exact unmergeVertex_mergeVertex_of_ne j hvj
    · intro v₁ v₂ hv₁₂ hv₂_lt
      have hv1 := v₁.isLt; have hv2 := v₂.isLt; have hj := j.isLt
      simp only [SeriesSortingPlan.toParent] at hv₂_lt ⊢
      split_ifs at hv₂_lt ⊢ with h1 h2
      · simp only [Fin.lt_def] at hv₁₂ hv₂_lt; omega
      · simp only [Fin.lt_def, Fin.le_def, unmergeVertex] at hv₂_lt ⊢
        split_ifs at hv₂_lt ⊢ <;> omega
      · simp only [Fin.lt_def, Fin.le_def, unmergeVertex] at hv₂_lt ⊢
        split_ifs at hv₂_lt ⊢ <;> simp <;> omega
      · have hu₁₂ : mergeVertex j v₁ < mergeVertex j v₂ := by
          simp only [Fin.lt_def, mergeVertex] at hv₁₂ ⊢; split_ifs <;> simp <;> omega
        have hu₂_lt : mergeVertex j v₂ < rest.toParent (mergeVertex j v₁) := by
          rw [← unmergeVertex_lt_iff j, unmergeVertex_mergeVertex_of_ne j h1]; exact hv₂_lt
        have hle := ih.le_of_lt_of_lt hu₁₂ hu₂_lt
        simp only [Fin.le_def, unmergeVertex] at hle ⊢; split_ifs at hle ⊢ <;> simp <;> omega
private def contractParent {k : ℕ} (P : Fin (k + 2) → Fin (k + 2)) (j : Fin (k + 1))
    (u : Fin (k + 1)) : Fin (k + 1) :=
  mergeVertex j (P (unmergeVertex j u))
private lemma exists_minimal_adjacent_parent {k : ℕ} {P : Fin (k + 2) → Fin (k + 2)}
    (hP : IsAdmissibleParent P) :
    ∃ j : Fin (k + 1), (P ⟨j.val, by omega⟩).val = j.val + 1 ∧
      ∀ v : Fin (k + 2), P v ≠ ⟨j.val, by omega⟩ := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < k + 1, (P ⟨m, by omega⟩).val = m + 1 :=
    ⟨k, Nat.lt_succ_self k, by
      have h1 : (⟨k, by omega⟩ : Fin (k + 2)) < P ⟨k, by omega⟩ :=
        hP.toIsParentFunction.lt_of_lt (by simp)
      have h2 := (P ⟨k, by omega⟩).isLt; simp only [Fin.lt_def] at h1; omega⟩
  rcases Nat.find_spec hex with ⟨hm_lt, hm_eq⟩
  let m := Nat.find hex
  refine ⟨⟨m, hm_lt⟩, hm_eq, fun v hv ↦ ?_⟩
  have hv_lt : v.val + 1 < k + 2 := by
    by_contra hnot
    have hroot := hP.toIsParentFunction.root_eq (i := v) (by have := v.isLt; omega)
    rw [hv] at hroot; have := congrArg Fin.val hroot; simp at this; omega
  have hv_lt_m : v.val < m := by
    have hlt := hP.toIsParentFunction.lt_of_lt (i := v) hv_lt
    rw [hv] at hlt; exact Fin.lt_def.mp hlt
  let S := Finset.univ.filter (fun w : Fin (k + 2) ↦ w.val < m ∧ (P w).val ≤ m)
  have hSne : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt_m, by rw [hv]⟩⟩
  let w := S.max' hSne
  rcases Finset.mem_filter.mp (Finset.max'_mem S hSne) with ⟨_, hw_lt_m, hPw_le_m⟩
  have hw_lt : w.val + 1 < k + 2 := by omega
  have hw_gt : w.val < (P w).val := hP.toIsParentFunction.lt_of_lt (i := w) hw_lt
  have hnot_succ : (P w).val ≠ w.val + 1 := fun heq ↦ Nat.find_min hex hw_lt_m ⟨by omega, heq⟩
  have hw'_le : (P ⟨w.val + 1, hw_lt⟩).val ≤ m := by
    have hle := hP.le_of_lt_of_lt (i := w) (j := ⟨w.val + 1, hw_lt⟩)
      (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
    exact le_trans hle hPw_le_m
  by_cases hd1 : w.val + 1 < m
  · have hmax := Finset.le_max' S ⟨w.val + 1, hw_lt⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hw'_le⟩)
    simp only [Fin.le_def] at hmax; omega
  · have hw'_gt : w.val + 1 < (P ⟨w.val + 1, hw_lt⟩).val :=
      hP.toIsParentFunction.lt_of_lt (i := ⟨w.val + 1, hw_lt⟩) (by simp; omega)
    omega
private lemma contractParent_isAdmissible {k : ℕ} {P : Fin (k + 2) → Fin (k + 2)}
    (hP : IsAdmissibleParent P) {j : Fin (k + 1)}
    (hj_eq : (P ⟨j.val, by omega⟩).val = j.val + 1) :
    IsAdmissibleParent (contractParent P j) := by
  rw [isAdmissibleParent_iff, isParentFunction_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu
    have hPv_gt : (unmergeVertex j u).val < (P (unmergeVertex j u)).val :=
      hP.toIsParentFunction.lt_of_lt (i := unmergeVertex j u)
        (by dsimp only [unmergeVertex]; split_ifs <;> dsimp only <;> omega)
    simp only [contractParent, Fin.lt_def, mergeVertex, unmergeVertex] at hPv_gt ⊢
    split_ifs at hPv_gt ⊢ <;> dsimp only at hPv_gt ⊢ <;> omega
  · intro u hu
    have hroot : P (unmergeVertex j u) = unmergeVertex j u :=
      hP.toIsParentFunction.root_eq
        (by dsimp only [unmergeVertex]; split_ifs <;> dsimp only <;> omega)
    simp only [contractParent, hroot]; exact mergeVertex_unmergeVertex j u
  · intro u₁ u₂ hu₁₂ hu₂_lt
    have hv₂_lt : unmergeVertex j u₂ < P (unmergeVertex j u₁) := by
      by_contra hnot; push Not at hnot
      have hle := mergeVertex_monotone j hnot
      rw [mergeVertex_unmergeVertex j u₂] at hle; exact not_lt_of_ge hle hu₂_lt
    exact mergeVertex_monotone j
      (hP.le_of_lt_of_lt ((unmergeVertex_lt_iff j u₁ u₂).mpr hu₁₂) hv₂_lt)

/-- Construct a discrete `SeriesSortingPlan S` realizing any admissible parent function `P` on
`Fin (k + 1)` (`lem: P3`, `Combinatorics.tex`). -/
noncomputable def admissibleParentToSeriesPlan : {k : ℕ} → (P : Fin (k + 1) → Fin (k + 1)) →
    IsAdmissibleParent P → (S : AlternatingSeries k) → SeriesSortingPlan S
  | 0, _, _, S => SeriesSortingPlan.nil S
  | _ + 1, P, hP, S =>
      let j := Classical.choose (exists_minimal_adjacent_parent hP)
      have hj := Classical.choose_spec (exists_minimal_adjacent_parent hP)
      SeriesSortingPlan.cons j
        (admissibleParentToSeriesPlan (contractParent P j) (contractParent_isAdmissible hP hj.1)
          (S.mergeAt j))

/-- The parent function induced by `admissibleParentToSeriesPlan P hP S` equals `P`. -/
theorem admissibleParentToSeriesPlan_toParent : {k : ℕ} → (P : Fin (k + 1) → Fin (k + 1)) →
    (hP : IsAdmissibleParent P) → (S : AlternatingSeries k) →
    (admissibleParentToSeriesPlan P hP S).toParent = P
  | 0, P, hP, _ => by funext i; fin_cases i; exact (hP.toIsParentFunction.root_eq rfl).symm
  | n + 1, P, hP, S => by
    funext v; simp only [admissibleParentToSeriesPlan, SeriesSortingPlan.toParent]
    rw [admissibleParentToSeriesPlan_toParent (k := n)]
    set j := Classical.choose (exists_minimal_adjacent_parent hP)
    have hj := Classical.choose_spec (exists_minimal_adjacent_parent hP)
    split_ifs with hvj
    · ext; rw [show v = ⟨j.val, by omega⟩ from Fin.ext hvj, hj.1]
    · simp only [contractParent, unmergeVertex_mergeVertex_of_ne j hvj]
      exact unmergeVertex_mergeVertex_of_ne j fun hPv ↦ hj.2 v (Fin.ext hPv)

/-- A parent function `P : Fin (k + 1) → Fin (k + 1)` is admissible if and only if it is induced
by a discrete `SeriesSortingPlan` (`lem: P3`). -/
theorem admissibleParent_iff_exists_seriesSortingPlan {k : ℕ} (P : Fin (k + 1) → Fin (k + 1))
    (S : AlternatingSeries k) :
    IsAdmissibleParent P ↔ ∃ plan : SeriesSortingPlan S, plan.toParent = P :=
  ⟨fun hP ↦ ⟨admissibleParentToSeriesPlan P hP S, admissibleParentToSeriesPlan_toParent P hP S⟩,
    fun ⟨plan, hplan⟩ ↦ hplan ▸ seriesSortingPlan_toParent_admissible plan⟩

/-- The four-vertex crossing parent function `exampleN4Parent` is not realized by any discrete
`SeriesSortingPlan`. -/
theorem exampleN4_no_seriesSortingPlan (S : AlternatingSeries 3) :
    ¬ ∃ plan : SeriesSortingPlan S, plan.toParent = exampleN4Parent := by
  rw [← admissibleParent_iff_exists_seriesSortingPlan]; exact exampleN4_not_admissible

/-! ### 3. Tree Cost Rearrangement (`\eqref{eq: re-arrange_P}`) & Rooted Tree Problem -/

/-- Heaviside step indicator `H(x) = 1` for `x > 0` and `0` for `x ≤ 0`. -/
@[expose] def heavisideIndicator (x : ℤ) : ℝ := if 0 < x then 1 else 0

@[simp]
theorem heavisideIndicator_apply (x : ℤ) :
    heavisideIndicator x = if 0 < x then 1 else 0 := rfl

/-- Edge-by-edge rooted tree transport cost
`∑_{i=0}^{N-2} (a_i * dep(i) + ∑_{k ∈ [i, P(i))} b_k)`. -/
def treeFlowEdgeCost {N : ℕ} (P : Fin N → Fin N) (hP : IsParentFunction P)
    (a b : Fin (N - 1) → ℝ) : ℝ :=
  ∑ i : Fin (N - 1), (a i * (generationDepth P hP ⟨i.val, by omega⟩ : ℝ) +
    ∑ k ∈ Finset.Ico i.val (P ⟨i.val, by omega⟩).val,
      if hk : k < N - 1 then b ⟨k, hk⟩ else 0)

/-- Rearranged rooted tree transport cost (`\eqref{eq: re-arrange_P}`):
`∑_{i=0}^{N-2} (a_i * dep(i) + b_i * ∑_{j ≤ i} H(P(j) - i))`. -/
def rearrangedTreeCost {N : ℕ} (P : Fin N → Fin N) (hP : IsParentFunction P)
    (a b : Fin (N - 1) → ℝ) : ℝ :=
  ∑ i : Fin (N - 1), (a i * (generationDepth P hP ⟨i.val, by omega⟩ : ℝ) +
    b i * ∑ j ∈ Finset.univ.filter (fun j : Fin (N - 1) ↦ j ≤ i),
      heavisideIndicator ((P ⟨j.val, by omega⟩).val - i.val))
private lemma sum_Ico_fin {M : ℕ} {u v : ℕ} (hv : v ≤ M) (f : Fin M → ℝ) :
    (∑ k ∈ Finset.Ico u v, if hk : k < M then f ⟨k, hk⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ u ≤ i.val ∧ i.val < v), f i := by
  refine Finset.sum_bij (fun k hk ↦ ⟨k, by have := (Finset.mem_Ico.mp hk).2; omega⟩)
    (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i hi ↦ ⟨i.val, Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
    (fun k hk ↦ dite_eq_left (by have := (Finset.mem_Ico.mp hk).2; omega))

/-- Exact algebraic rearrangement identity (`\eqref{eq: re-arrange_P}`, `Combinatorics.tex`). -/
theorem treeFlowEdgeCost_eq_rearranged {N : ℕ} (P : Fin N → Fin N) (hP : IsParentFunction P)
    (a b : Fin (N - 1) → ℝ) :
    treeFlowEdgeCost P hP a b = rearrangedTreeCost P hP a b := by
  simp only [treeFlowEdgeCost, rearrangedTreeCost, Finset.sum_add_distrib]; congr 1
  have hinner : ∀ j : Fin (N - 1),
      (∑ k ∈ Finset.Ico j.val (P ⟨j.val, by omega⟩).val,
        if hk : k < N - 1 then b ⟨k, hk⟩ else 0) =
      ∑ i : Fin (N - 1),
        if j ≤ i then b i * heavisideIndicator ((P ⟨j.val, by omega⟩).val - i.val) else 0 := by
    intro j; rw [sum_Ico_fin (by have := (P ⟨j.val, by omega⟩).isLt; omega), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [heavisideIndicator_apply, Fin.le_def]; split_ifs <;> simp_all; omega
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum, ← Finset.sum_filter]
private lemma generationDepth_unmergeVertex_eq {k : ℕ} {P : Fin (k + 2) → Fin (k + 2)}
    (hP : IsParentFunction P) {P' : Fin (k + 1) → Fin (k + 1)} (hP' : IsParentFunction P')
    (j : Fin (k + 1)) (hcomm : ∀ u : Fin (k + 1), P (unmergeVertex j u) = unmergeVertex j (P' u)) :
    ∀ (d : ℕ) (u : Fin (k + 1)),
      generationDepth P hP (unmergeVertex j u) = d → generationDepth P' hP' u = d
  | 0, u, hd => by
    rw [generationDepth_eq_zero_iff] at hd ⊢
    dsimp only [unmergeVertex] at hd; split_ifs at hd <;> dsimp only at hd <;> omega
  | d + 1, u, hd => by
    have hu_lt : u.val + 1 < k + 1 := by
      by_contra hnot
      rw [generationDepth_root hP (i := unmergeVertex j u)
        (by dsimp only [unmergeVertex]; split_ifs <;> dsimp only <;> omega)] at hd; omega
    rw [generationDepth_succ hP (by dsimp only [unmergeVertex]; split_ifs <;> dsimp only <;> omega),
      hcomm u] at hd
    rw [generationDepth_succ hP' hu_lt,
      generationDepth_unmergeVertex_eq hP hP' j hcomm d (P' u) (by omega)]
private lemma mergeAt_a_eq {k : ℕ} (S : AlternatingSeries (k + 1)) (j : Fin (k + 1)) (i : Fin k) :
    (S.mergeAt j).a i = S.a (j.succAbove i) + (if i.val = j.val then S.a j else 0) := by
  simp only [AlternatingSeries.mergeAt, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs
  · omega
  · rw [add_zero]; exact congrArg S.a (Fin.ext rfl)
  · rw [add_comm (S.a i.succ)]; exact congrArg (S.a j + S.a ·) (Fin.ext (by simp))
  · rw [add_zero]; exact congrArg S.a (Fin.ext (by simp))
private lemma sum_Ico_mergeAt_b_singleton {k : ℕ} (S : AlternatingSeries (k + 1))
    (j : Fin (k + 1)) {w : ℕ} (hw : w < k) :
    (S.mergeAt j).b ⟨w, hw⟩ =
      ∑ r ∈ Finset.Ico (if w < j.val then w else w + 1)
          (if w + 1 < j.val then w + 1 else w + 2),
        if hr : r < k + 1 then S.b ⟨r, hr⟩ else 0 := by
  simp only [AlternatingSeries.mergeAt]
  by_cases hlt : w + 1 < j.val
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : w < j.val) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left (by omega)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    by_cases heq : w + 1 = j.val
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : w < j.val) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        Finset.sum_Ico_succ_top (by omega), Nat.Ico_succ_singleton,
        Finset.sum_singleton, dite_eq_left (by omega), dite_eq_left (by omega)]
      congr 1; exact congrArg S.b (Fin.ext (by dsimp; omega))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ w < j.val)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left (by omega)]
private lemma sum_Ico_mergeAt_b {k : ℕ} (S : AlternatingSeries (k + 1)) (j : Fin (k + 1)) :
    ∀ (d w₁ w₂ : ℕ), w₂ - w₁ = d → w₁ < w₂ → w₂ ≤ k →
      (∑ m ∈ Finset.Ico w₁ w₂, if hm : m < k then (S.mergeAt j).b ⟨m, hm⟩ else 0) =
        ∑ r ∈ Finset.Ico (if w₁ < j.val then w₁ else w₁ + 1)
            (if w₂ < j.val then w₂ else w₂ + 1),
          if hr : r < k + 1 then S.b ⟨r, hr⟩ else 0
  | 0, _, _, _, _, _ => by omega
  | 1, w₁, w₂, hd, hw12, hw2 => by
    have hw2_eq : w₂ = w₁ + 1 := by omega
    subst hw2_eq; rw [Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left (by omega)]
    exact sum_Ico_mergeAt_b_singleton S j (by omega)
  | d + 2, w₁, w₂, hd, hw12, hw2 => by
    have hw1_lt : w₁ < w₂ - 1 := by omega
    rw [← Finset.sum_Ico_consecutive _ (show w₁ ≤ w₂ - 1 by omega) (show w₂ - 1 ≤ w₂ by omega),
      sum_Ico_mergeAt_b S j (d + 1) w₁ (w₂ - 1) (by omega) hw1_lt (by omega),
      sum_Ico_mergeAt_b S j 1 (w₂ - 1) w₂ (by omega) (by omega) hw2,
      Finset.sum_Ico_consecutive _ (by split_ifs <;> omega) (by split_ifs <;> omega)]
private lemma seriesSortingPlan_cost_eq_treeFlowEdgeCost {k : ℕ} {S : AlternatingSeries k}
    (plan : SeriesSortingPlan S) :
    plan.cost = treeFlowEdgeCost plan.toParent
      (seriesSortingPlan_toParent_admissible plan).toIsParentFunction S.a S.b := by
  induction plan with
  | nil _ => simp [SeriesSortingPlan.cost, treeFlowEdgeCost]
  | @cons k S j rest ih =>
    have hP :=
      (seriesSortingPlan_toParent_admissible (SeriesSortingPlan.cons j rest)).toIsParentFunction
    have hP' := (seriesSortingPlan_toParent_admissible rest).toIsParentFunction
    have hcomm : ∀ u : Fin (k + 1), (SeriesSortingPlan.cons j rest).toParent (unmergeVertex j u) =
        unmergeVertex j (rest.toParent u) := fun u ↦ by
      have hne : (unmergeVertex j u).val ≠ j.val := by
        dsimp only [unmergeVertex]; split_ifs <;> simp <;> omega
      simp only [SeriesSortingPlan.toParent, hne, ↓reduceIte, mergeVertex_unmergeVertex]
    have hdep : ∀ u : Fin (k + 1),
        generationDepth (SeriesSortingPlan.cons j rest).toParent hP (unmergeVertex j u) =
          generationDepth rest.toParent hP' u :=
      fun u ↦ (generationDepth_unmergeVertex_eq hP hP' j hcomm _ u rfl).symm
    have hunm_sa : ∀ u : Fin k,
        unmergeVertex j ⟨u.val, by omega⟩ = ⟨(j.succAbove u).val, by omega⟩ := fun u ↦ by
      have hu := u.isLt; have hj := j.isLt
      ext
      simp only [unmergeVertex, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp
    rw [SeriesSortingPlan.cost_cons, ih]
    simp only [treeFlowEdgeCost, Nat.add_sub_cancel, Finset.sum_add_distrib,
      AlternatingSeries.mergeAtCost_apply]
    have ha_eq : S.a j +
        ∑ u : Fin k, (S.mergeAt j).a u * (generationDepth rest.toParent hP' ⟨u.val, by omega⟩ : ℝ) =
        ∑ v : Fin (k + 1), S.a v *
          (generationDepth (SeriesSortingPlan.cons j rest).toParent hP ⟨v.val, by omega⟩ : ℝ) := by
      rw [Fin.sum_univ_succAbove _ j]
      have hj_dep : generationDepth (SeriesSortingPlan.cons j rest).toParent hP ⟨j.val, by omega⟩ =
          (if j.val < k then generationDepth rest.toParent hP' ⟨j.val, by omega⟩ else 0) + 1 := by
        rw [generationDepth_succ hP (by have := j.isLt; simp; omega),
          show (SeriesSortingPlan.cons j rest).toParent ⟨j.val, by omega⟩ = ⟨j.val + 1, by omega⟩ by
            simp [SeriesSortingPlan.toParent]]
        split_ifs with hjk
        · rw [show (⟨j.val + 1, by omega⟩ : Fin (k + 2)) = unmergeVertex j ⟨j.val, by omega⟩ by
            ext; simp [unmergeVertex], hdep]
        · rw [generationDepth_root hP (i := ⟨j.val + 1, by omega⟩) (by have := j.isLt; simp; omega)]
      simp_rw [mergeAt_a_eq, add_mul, Finset.sum_add_distrib]
      have hsucc_sum : (∑ u : Fin k, S.a (j.succAbove u) *
            (generationDepth rest.toParent hP' ⟨u.val, by omega⟩ : ℝ)) =
          ∑ u : Fin k, S.a (j.succAbove u) *
            (generationDepth (SeriesSortingPlan.cons j rest).toParent
              hP ⟨(j.succAbove u).val, by omega⟩ : ℝ) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [← hunm_sa u, hdep]
      have hextra : (∑ u : Fin k, (if u.val = j.val then S.a j else 0) *
            (generationDepth rest.toParent hP' ⟨u.val, by omega⟩ : ℝ)) =
          if j.val < k then S.a j * (generationDepth rest.toParent hP' ⟨j.val, by omega⟩ : ℝ)
          else 0 := by
        split_ifs with hjk
        · rw [Finset.sum_eq_single ⟨j.val, hjk⟩]
          · simp
          · intro u _ hne; simp [Fin.ext_iff] at hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact Finset.sum_eq_zero fun u _ ↦ by simp [show u.val ≠ j.val by omega]
      rw [hj_dep, hsucc_sum, hextra]; push_cast; split_ifs <;> ring
    have hb_eq : S.b j + ∑ u : Fin k, ∑ m ∈ Finset.Ico u.val (rest.toParent ⟨u.val, by omega⟩).val,
          (if hm : m < k then (S.mergeAt j).b ⟨m, hm⟩ else 0) =
        ∑ v : Fin (k + 1), ∑ r ∈ Finset.Ico v.val
            ((SeriesSortingPlan.cons j rest).toParent ⟨v.val, by omega⟩).val,
          (if hr : r < k + 1 then S.b ⟨r, hr⟩ else 0) := by
      rw [Fin.sum_univ_succAbove _ j]
      have hj_b : (∑ r ∈ Finset.Ico j.val
            ((SeriesSortingPlan.cons j rest).toParent ⟨j.val, by omega⟩).val,
          if hr : r < k + 1 then S.b ⟨r, hr⟩ else 0) = S.b j := by
        rw [show (SeriesSortingPlan.cons j rest).toParent ⟨j.val, by omega⟩ =
            ⟨j.val + 1, by omega⟩ by simp [SeriesSortingPlan.toParent],
          Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left (show j.val < k + 1 by omega)]
      rw [hj_b]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [(hunm_sa u).symm, hcomm ⟨u.val, by omega⟩]
      have hlt_P := hP'.lt_of_lt (i := ⟨u.val, by omega⟩) (by simp)
      have hle_P := Nat.le_of_lt_succ (rest.toParent ⟨u.val, by omega⟩).isLt
      rw [sum_Ico_mergeAt_b S j _ _ _ rfl hlt_P hle_P]
      simp only [unmergeVertex, Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc,
        Fin.val_succ]; split_ifs <;> rfl
    have hcomb := congrArg₂ (· + ·) ha_eq hb_eq
    rw [add_add_add_comm] at hcomb
    exact hcomb
private lemma admissibleParentSet_nonempty {N : ℕ} (hN : 0 < N) :
    (admissibleParentSet N).Nonempty := by
  refine ⟨fun _ ↦ ⟨N - 1, by omega⟩, mem_admissibleParentSet.mpr ?_⟩
  simp only [isAdmissibleParent_iff, isParentFunction_iff, Fin.lt_def]
  refine ⟨⟨fun i hi ↦ by omega, fun i hi ↦ Fin.ext (by simp; omega)⟩, fun _ _ _ _ ↦ le_rfl⟩

/-- Minimum of `rearrangedTreeCost` over all admissible (non-crossing) parent functions on
`Fin N` (`prop: bressan1d_rooted_tree`, `Combinatorics.tex`). -/
noncomputable def rootedTreeMinCost {N : ℕ} (hN : 0 < N) (a b : Fin (N - 1) → ℝ) : ℝ :=
  ((admissibleParentSet N).image
    (fun P ↦ if hP : IsParentFunction P then rearrangedTreeCost P hP a b else 0)).min'
    ((admissibleParentSet_nonempty hN).image _)

/-- Every admissible parent function achieves cost at least `rootedTreeMinCost`. -/
theorem rootedTreeMinCost_le {N : ℕ} (hN : 0 < N) (a b : Fin (N - 1) → ℝ)
    {P : Fin N → Fin N} (hP : P ∈ admissibleParentSet N) :
    rootedTreeMinCost hN a b ≤
      rearrangedTreeCost P (mem_admissibleParentSet.mp hP).toIsParentFunction a b := by
  dsimp only [rootedTreeMinCost]
  have hmem := Finset.mem_image_of_mem
    (fun Q ↦ if hQ : IsParentFunction Q then rearrangedTreeCost Q hQ a b else 0) hP
  simpa only [(mem_admissibleParentSet.mp hP).toIsParentFunction, ↓reduceDIte] using
    Finset.min'_le _ _ hmem

/-! ### 4. Worked Five-Stack Example (`eg: eg1`, `BOT.tex`) -/

/-- The five-stack alternating series `{12, -5, 7, -10, 5, -17, 4, -5, 14, -5}` from `eg: eg1`. -/
@[expose] def exampleEg1Series : AlternatingSeries 5 where
  a := ![12, 7, 5, 4, 14]
  b := ![5, 10, 17, 5, 5]
  ha i := by fin_cases i <;> norm_num
  hb i := by fin_cases i <;> norm_num

/-- The five-step series sorting plan of `eg: eg1` (`j = 2, 3, 0, 0, 0` in zero-based indexing). -/
def exampleEg1Plan : SeriesSortingPlan exampleEg1Series :=
  SeriesSortingPlan.cons 2 (SeriesSortingPlan.cons 3 (SeriesSortingPlan.cons 0
    (SeriesSortingPlan.cons 0 (SeriesSortingPlan.cons 0 (SeriesSortingPlan.nil _)))))

/-- The series sorting plan in `eg: eg1` has total cost `22 + 19 + 17 + 46 + 38 = 142`. -/
theorem exampleEg1_series_cost_eq : exampleEg1Plan.cost = 142 := by
  dsimp only [exampleEg1Plan]
  simp only [SeriesSortingPlan.cost_cons, SeriesSortingPlan.cost_nil,
    AlternatingSeries.mergeAtCost_apply]
  simp [AlternatingSeries.mergeAt, exampleEg1Series]; norm_num

/-- Parent function `![1, 3, 3, 5, 5, 5]` on `Fin 6` corresponding to `eg: eg1`. -/
def exampleEg1Parent : Fin 6 → Fin 6 := ![1, 3, 3, 5, 5, 5]

/-- `exampleEg1Parent` is a non-crossing admissible parent function. -/
theorem exampleEg1Parent_admissible : IsAdmissibleParent exampleEg1Parent := by decide

/-- Both the induced parent tree of `exampleEg1Plan` and its rearranged tree cost equal
`exampleEg1Parent` and `142`, respectively. -/
theorem exampleEg1_tree_cost_eq :
    exampleEg1Plan.toParent = exampleEg1Parent ∧
      rearrangedTreeCost exampleEg1Parent exampleEg1Parent_admissible.toIsParentFunction
        exampleEg1Series.a exampleEg1Series.b = 142 := by
  have hplan : exampleEg1Plan.toParent = exampleEg1Parent := by ext i; fin_cases i <;> decide
  refine ⟨hplan, ?_⟩
  have hcost := seriesSortingPlan_cost_eq_treeFlowEdgeCost exampleEg1Plan
  rw [treeFlowEdgeCost_eq_rearranged] at hcost
  simp_rw [← hplan]; rw [← hcost, exampleEg1_series_cost_eq]

/-! ### 5. Branched Optimal Transport Formulation (`prob: BOT_formulation`, `BOT.tex`) -/

/-- A pseudo-metric partial order satisfying the collinear additivity identity
`dist x z = dist x y + dist y z` whenever `x ≤ y ≤ z` (`BOT.tex`, `prob: BOT_formulation`). -/
class CollinearOrderedMetric (X : Type*) extends PseudoMetricSpace X, PartialOrder X where
  /-- Additivity of distance along ordered triples `x ≤ y ≤ z`. -/
  dist_add_of_le : ∀ {x y z : X}, x ≤ y → y ≤ z → dist x z = dist x y + dist y z

instance : CollinearOrderedMetric ℝ where
  dist_add_of_le {x y z} hxy hyz := by
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm x z, abs_sub_comm x y,
      abs_sub_comm y z, abs_of_nonneg (sub_nonneg.mpr (hxy.trans hyz)),
      abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hyz)]; ring

/-- A directed transport graph routing source masses `a_0, ..., a_{k-1}` at `x_0, ..., x_{k-1}`
to the sink `x_k` subject to order-compatibility, positive edge weights, and Kirchhoff's flow
conservation law (`\eqref{eq: Kirchoff}`, `BOT.tex`). -/
structure TransportGraph {X : Type*} [PseudoMetricSpace X] [PartialOrder X] (k : ℕ)
    (x : Fin (k + 1) → X) (a : Fin k → ℝ) where
  /-- Directed edge set on the vertex indices `{0, ..., k}`. -/
  edges : Finset (Fin (k + 1) × Fin (k + 1))
  /-- Edges point strictly forward in index order. -/
  edge_lt : ∀ e ∈ edges, e.1 < e.2
  /-- Edges respect the partial order on `X`. -/
  edge_le : ∀ e ∈ edges, x e.1 ≤ x e.2
  /-- Flow weight assigned to each directed edge. -/
  weight : Fin (k + 1) × Fin (k + 1) → ℝ
  /-- Strict positivity of edge weights (`ω : E(G) → (0, +∞)`). -/
  weight_pos : ∀ e ∈ edges, 0 < weight e
  /-- Kirchhoff's flow conservation at every vertex (`\eqref{eq: Kirchoff}`). -/
  kirchhoff : ∀ v : Fin (k + 1),
    (∑ e ∈ edges.filter (fun e ↦ e.1 = v), weight e) =
      (∑ e ∈ edges.filter (fun e ↦ e.2 = v), weight e) +
        if hv : v.val < k then a ⟨v.val, hv⟩ else -(∑ i : Fin k, a i)

/-- Total branched transport cost `∑_{e ∈ E(G)} (ω(e) + d(e))` (`\eqref{eq: book_branch}`). -/
def TransportGraph.cost {X : Type*} [PseudoMetricSpace X] [PartialOrder X] {k : ℕ}
    {x : Fin (k + 1) → X} {a : Fin k → ℝ} (G : TransportGraph k x a) : ℝ :=
  ∑ e ∈ G.edges, (G.weight e + dist (x e.1) (x e.2))

/-- `IsAncestor P i j` holds when `i` lies on the upward parent-iteration path from `j` under `P`
(including `i = j`). -/
def IsAncestor {N : ℕ} (P : Fin N → Fin N) (i j : Fin N) : Prop := ∃ m : ℕ, P^[m] j = i

private lemma parent_iterate_le_self {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    (j : Fin N) (m : ℕ) : j ≤ P^[m] j := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact le_trans ih (hP.le _)
private lemma parent_iterate_strictMono {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    (j : Fin N) {m₁ m₂ : ℕ} (hm : m₁ < m₂) (hbound : (P^[m₁] j).val + 1 < N) :
    P^[m₁] j < P^[m₂] j := by
  induction m₂ with
  | zero => omega
  | succ m₂ ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact lt_of_lt_of_le (ih hlt) (hP.le _)
    · exact hP.lt_of_lt hbound
private lemma parent_iterate_root {N : ℕ} {P : Fin N → Fin N} (hP : IsParentFunction P)
    (j : Fin N) (m : ℕ) (hm : N - 1 - j.val ≤ m) : (P^[m] j).val = N - 1 := by
  induction m generalizing j with
  | zero => simp only [Function.iterate_zero_apply]; have := j.isLt; omega
  | succ m ih =>
    by_cases hj : j.val + 1 < N
    · rw [Function.iterate_succ_apply]; have hlt : j < P j := hP.lt_of_lt hj
      exact ih (P j) (by have := (P j).isLt; omega)
    · rw [Function.iterate_succ_apply, hP.root_eq (by omega)]; exact ih j (by omega)
private lemma isAncestor_parent_step_iff {k : ℕ} {P : Fin (k + 1) → Fin (k + 1)}
    (hP : IsParentFunction P) (v : Fin (k + 1)) (j : Fin k) :
    (∃ c : Fin k, P ⟨c.val, by omega⟩ = v ∧ IsAncestor P ⟨c.val, by omega⟩ ⟨j.val, by omega⟩) ↔
      IsAncestor P v ⟨j.val, by omega⟩ ∧ (⟨j.val, by omega⟩ : Fin (k + 1)) ≠ v := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hPc, m, hm⟩
    refine ⟨⟨m + 1, by rw [Function.iterate_succ_apply', hm, hPc]⟩, ?_⟩
    have hle := parent_iterate_le_self hP ⟨j.val, by omega⟩ m; rw [hm] at hle
    have := c.isLt; have := j.isLt
    have hlt := hP.lt_of_lt (i := ⟨c.val, by omega⟩) (by dsimp only; omega); rw [hPc] at hlt
    exact ne_of_lt (lt_of_le_of_lt hle hlt)
  · rintro ⟨hex, hne⟩
    have hex' : ∃ m : ℕ, P^[m] ⟨j.val, by omega⟩ = v := hex
    set n := Nat.find hex'
    have hm : P^[n] ⟨j.val, by omega⟩ = v := Nat.find_spec hex'
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (n := n)
      (fun hm0 ↦ by rw [hm0, Function.iterate_zero_apply] at hm; exact hne hm)
    rw [hm'] at hm
    have hu_eq : P (P^[m'] ⟨j.val, by omega⟩) = v := by
      simpa [Function.iterate_succ_apply'] using hm
    have hu_lt : (P^[m'] ⟨j.val, by omega⟩).val < k := by
      by_contra hnot
      have hu_root : (P^[m'] ⟨j.val, by omega⟩).val = k := by
        have := (P^[m'] ⟨j.val, by omega⟩).isLt; omega
      rw [hP.root_eq (by omega)] at hu_eq
      exact Nat.find_min (m := m') hex' (by change m' < n; omega) hu_eq
    exact ⟨⟨(P^[m'] ⟨j.val, by omega⟩).val, hu_lt⟩, hu_eq, ⟨m', rfl⟩⟩
private lemma isAncestor_unique_child {k : ℕ} {P : Fin (k + 1) → Fin (k + 1)}
    (hP : IsParentFunction P) (v : Fin (k + 1)) (j c₁ c₂ : Fin k)
    (hc₁ : P ⟨c₁.val, by omega⟩ = v ∧ IsAncestor P ⟨c₁.val, by omega⟩ ⟨j.val, by omega⟩)
    (hc₂ : P ⟨c₂.val, by omega⟩ = v ∧ IsAncestor P ⟨c₂.val, by omega⟩ ⟨j.val, by omega⟩) :
    c₁ = c₂ := by
  rcases hc₁ with ⟨hPc₁, m₁, hm₁⟩; rcases hc₂ with ⟨hPc₂, m₂, hm₂⟩
  suffices hval : c₁.val = c₂.val from Fin.ext hval
  by_contra hne; have := c₁.isLt; have := c₂.isLt
  have hm_ne : m₁ ≠ m₂ := fun h ↦ by rw [h, hm₂] at hm₁; exact hne (congrArg Fin.val hm₁).symm
  have hnot_root : v.val < k := by
    by_contra hroot; have hv_eq : v.val = k := by have := v.isLt; omega
    rcases lt_or_gt_of_ne hm_ne with hm12 | hm21
    · have hiter : P^[m₂] ⟨j.val, by omega⟩ = ⟨k, by omega⟩ := by
        rw [show m₂ = (m₂ - (m₁ + 1)) + (m₁ + 1) by omega, Function.iterate_add_apply,
          Function.iterate_succ_apply', hm₁, hPc₁]; ext; exact parent_iterate_root hP v _ (by omega)
      rw [hm₂] at hiter; have := congrArg Fin.val hiter; dsimp only at this; omega
    · have hiter : P^[m₁] ⟨j.val, by omega⟩ = ⟨k, by omega⟩ := by
        rw [show m₁ = (m₁ - (m₂ + 1)) + (m₂ + 1) by omega, Function.iterate_add_apply,
          Function.iterate_succ_apply', hm₂, hPc₂]; ext; exact parent_iterate_root hP v _ (by omega)
      rw [hm₁] at hiter; have := congrArg Fin.val hiter; dsimp only at this; omega
  have hcontra : ∀ {a b : ℕ} {ca cb : Fin k}, a < b → P^[a] ⟨j.val, by omega⟩ = ⟨ca.val, by omega⟩ →
      P ⟨ca.val, by omega⟩ = v → P^[b] ⟨j.val, by omega⟩ = ⟨cb.val, by omega⟩ →
      P ⟨cb.val, by omega⟩ = v → False := by
    intro a b ca cb hab hma hPca hmb hPcb
    have hle : P^[a + 1] ⟨j.val, by omega⟩ ≤ P^[b] ⟨j.val, by omega⟩ := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hlt
      · exact le_rfl
      · exact (parent_iterate_strictMono hP ⟨j.val, by omega⟩ hlt
          (by rw [Function.iterate_succ_apply', hma, hPca]; omega)).le
    rw [Function.iterate_succ_apply', hma, hPca, hmb] at hle
    have hlt := hP.lt_of_lt (i := ⟨cb.val, by omega⟩) (by have := cb.isLt; dsimp only; omega)
    rw [hPcb] at hlt; exact lt_irrefl v (lt_of_le_of_lt hle hlt)
  rcases lt_or_gt_of_ne hm_ne with hm12 | hm21
  · exact hcontra hm12 hm₁ hPc₁ hm₂ hPc₂
  · exact hcontra hm21 hm₂ hPc₂ hm₁ hPc₁

/-- The tree transport graph `TransportGraph k x a` induced by a parent function `P` on
`Fin (k + 1)` with edge weights equal to subtree masses `ω(e_i) = ∑_{j ∈ subtree(i)} a_j`. -/
noncomputable def parentTransportGraph {X : Type*} [PseudoMetricSpace X] [PartialOrder X]
    {k : ℕ} (P : Fin (k + 1) → Fin (k + 1)) (hP : IsParentFunction P)
    {x : Fin (k + 1) → X} (hx : Monotone x) {a : Fin k → ℝ} (ha : ∀ i : Fin k, 0 < a i) :
    TransportGraph k x a := by
  classical
  let E := Finset.univ.image
    (fun i : Fin k ↦ ((⟨i.val, by omega⟩ : Fin (k + 1)), P ⟨i.val, by omega⟩))
  refine
    { edges := E
      edge_lt := by
        rintro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        have := i.isLt; exact hP.lt_of_lt (by dsimp only; omega)
      edge_le := by
        rintro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hx (hP.le _)
      weight := fun e ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦
        IsAncestor P e.1 ⟨j.val, by omega⟩), a j
      weight_pos := by
        rintro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        exact Finset.sum_pos (fun j _ ↦ ha j)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨0, rfl⟩⟩⟩
      kirchhoff := ?_ }
  intro v
  have hin : (∑ e ∈ E.filter (fun e ↦ e.2 = v),
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ IsAncestor P e.1 ⟨j.val, by omega⟩), a j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦
        IsAncestor P v ⟨j.val, by omega⟩ ∧ (⟨j.val, by omega⟩ : Fin (k + 1)) ≠ v), a j := by
    have himg : E.filter (fun e ↦ e.2 = v) =
        (Finset.univ.filter (fun c : Fin k ↦ P ⟨c.val, by omega⟩ = v)).image
          (fun c : Fin k ↦ ((⟨c.val, by omega⟩ : Fin (k + 1)), P ⟨c.val, by omega⟩)) := by
      ext e; simp only [E, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨⟨c, rfl⟩, h2⟩; exact ⟨c, h2, rfl⟩,
        by rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Prod.fst h))]
    simp_rw [Finset.sum_filter]
    have hpull : ∀ c : Fin k,
        (if P ⟨c.val, by omega⟩ = v then
          ∑ j : Fin k, if IsAncestor P ⟨c.val, by omega⟩ ⟨j.val, by omega⟩ then a j else 0
        else 0) =
        ∑ j : Fin k, if P ⟨c.val, by omega⟩ = v ∧ IsAncestor P ⟨c.val, by omega⟩ ⟨j.val, by omega⟩
          then a j else 0 := fun c ↦ by split_ifs with h1 <;> simp_all
    simp_rw [hpull]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hcond : IsAncestor P v ⟨j.val, by omega⟩ ∧ (⟨j.val, by omega⟩ : Fin (k + 1)) ≠ v
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      rcases (isAncestor_parent_step_iff hP v j).mpr hcond with ⟨c₀, hc₀⟩
      rw [Finset.sum_eq_single c₀]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hc₀ h
      · intro c _ hcne
        by_cases hc : P ⟨c.val, by omega⟩ = v ∧ IsAncestor P ⟨c.val, by omega⟩ ⟨j.val, by omega⟩
        · exact absurd (isAncestor_unique_child hP v j c c₀ hc hc₀) hcne
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h hc
      · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun hc ↦
        absurd ((isAncestor_parent_step_iff hP v j).mp ⟨c, hc.1, hc.2⟩) hcond
  rw [hin]
  by_cases hv : v.val < k
  · rw [dite_eq_left hv]
    have hout : E.filter (fun e ↦ e.1 = v) = {(v, P v)} := by
      ext e; simp only [E, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨by rintro ⟨⟨i, rfl⟩, h1⟩; simp only at h1; rw [h1],
        by rintro rfl; exact ⟨⟨⟨v.val, hv⟩, rfl⟩, rfl⟩⟩
    rw [hout, Finset.sum_singleton]
    let jv : Fin k := ⟨v.val, hv⟩
    have hjv_mem : jv ∈ Finset.univ.filter (fun j : Fin k ↦ IsAncestor P v ⟨j.val, by omega⟩) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ jv, ⟨0, rfl⟩⟩
    rw [← Finset.add_sum_erase _ _ hjv_mem, add_comm]; congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, jv]
    exact ⟨fun ⟨hne, hanc⟩ ↦ ⟨hanc, fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))⟩,
      fun ⟨hanc, hne⟩ ↦ ⟨fun h ↦ hne (by rw [h]), hanc⟩⟩
  · rw [dite_eq_right hv]; have hv_eq : v.val = k := by have := v.isLt; omega
    have hout_empty : E.filter (fun e ↦ e.1 = v) = ∅ := by
      ext e; simp only [E, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨i, rfl⟩ h1; have : i.val = v.val := congrArg Fin.val h1; omega
    rw [hout_empty, Finset.sum_empty]
    have hfilter_univ : Finset.univ.filter (fun j : Fin k ↦ IsAncestor P v ⟨j.val, by omega⟩ ∧
        (⟨j.val, by omega⟩ : Fin (k + 1)) ≠ v) = Finset.univ := by
      ext j; have := j.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨⟨k, ?_⟩, fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩
      ext; rw [parent_iterate_root hP ⟨j.val, by omega⟩ k (by dsimp only; omega)]; omega
    rw [hfilter_univ]; ring
private lemma ancestor_fin_card_eq_generationDepth {k : ℕ} {P : Fin (k + 1) → Fin (k + 1)}
    (hP : IsParentFunction P) :
    ∀ (d : ℕ) (j : Fin k), k - j.val ≤ d →
      (by classical exact
        (Finset.univ.filter
          (fun i : Fin k ↦ IsAncestor P ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)).card) =
        generationDepth P hP ⟨j.val, by omega⟩
  | 0, j, hd => by have := j.isLt; omega
  | d + 1, j, hd => by
    classical
    have hj_lt := j.isLt; let j' : Fin (k + 1) := ⟨j.val, by omega⟩
    rw [generationDepth_succ hP (by dsimp only [j']; omega)]
    by_cases hPj_root : (P j').val = k
    · rw [generationDepth_root hP (i := P j') (by omega)]
      have hset : Finset.univ.filter (fun i : Fin k ↦ IsAncestor P ⟨i.val, by omega⟩ j') = {j} := by
        ext i; have := i.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨?_, fun h ↦ ⟨0, by rw [h]; rfl⟩⟩
        rintro ⟨m, hm⟩; cases m with
        | zero => exact Fin.ext (congrArg Fin.val hm).symm
        | succ m =>
          have hiter : P^[m + 1] j' = ⟨k, by omega⟩ := by
            rw [Function.iterate_succ_apply, show P j' = ⟨k, by omega⟩ from Fin.ext hPj_root]
            ext; exact parent_iterate_root hP ⟨k, by omega⟩ m (by dsimp only; omega)
          rw [hiter] at hm; have : k = i.val := congrArg Fin.val hm; omega
      have hcard_eq : (Finset.univ.filter
          (fun i : Fin k ↦ IsAncestor P ⟨i.val, by omega⟩ j')).card = 1 := by
        rw [hset, Finset.card_singleton]
      convert hcard_eq
    · have hPj_lt : (P j').val < k := by have := (P j').isLt; omega
      let pj : Fin k := ⟨(P j').val, hPj_lt⟩
      have hpj_eq : (⟨pj.val, by omega⟩ : Fin (k + 1)) = P j' := Fin.ext rfl
      have hset : Finset.univ.filter (fun i : Fin k ↦ IsAncestor P ⟨i.val, by omega⟩ j') =
          insert j (Finset.univ.filter (fun i : Fin k ↦
            IsAncestor P ⟨i.val, by omega⟩ ⟨pj.val, by omega⟩)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨?_, ?_⟩
        · rintro ⟨m, hm⟩; cases m with
          | zero => exact Or.inl (Fin.ext (congrArg Fin.val hm).symm)
          | succ m => rw [Function.iterate_succ_apply, ← hpj_eq] at hm; exact Or.inr ⟨m, hm⟩
        · rintro (rfl | ⟨m, hm⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨m + 1, by rw [Function.iterate_succ_apply, ← hpj_eq]; exact hm⟩
      have hj_not_mem : j ∉ Finset.univ.filter (fun i : Fin k ↦
          IsAncestor P ⟨i.val, by omega⟩ ⟨pj.val, by omega⟩) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨m, hm⟩
        have hle := parent_iterate_le_self hP ⟨pj.val, by omega⟩ m; rw [hm] at hle
        have hlt := hP.lt_of_lt (i := j') (by dsimp only [j']; omega); rw [← hpj_eq] at hlt
        exact not_lt_of_ge hle hlt
      have hlt_v : j.val < pj.val := hP.lt_of_lt (i := j') (by dsimp only [j']; omega)
      have ih := ancestor_fin_card_eq_generationDepth hP d pj (by omega); rw [hpj_eq] at ih
      have hcard_eq : (Finset.univ.filter
          (fun i : Fin k ↦ IsAncestor P ⟨i.val, by omega⟩ j')).card =
          generationDepth P hP (P j') + 1 := by
        rw [hset, Finset.card_insert_of_notMem hj_not_mem]; convert congrArg (· + 1) ih
      convert hcard_eq
private lemma collinear_dist_eq_sum_Ico {X : Type*} [CollinearOrderedMetric X]
    {k : ℕ} {x : Fin (k + 1) → X} (hx : Monotone x) :
    ∀ (d : ℕ) (u v : Fin (k + 1)), v.val - u.val = d → u ≤ v →
      dist (x u) (x v) = ∑ m ∈ Finset.Ico u.val v.val,
        if hm : m < k then dist (x ⟨m, by omega⟩) (x ⟨m + 1, by omega⟩) else 0
  | 0, u, v, hd, huv => by
    have huv_eq : u = v := Fin.ext (by have : u.val ≤ v.val := huv; omega); subst huv_eq; simp
  | d + 1, u, v, hd, huv => by
    have hu_lt_v : u.val < v.val := by have : u.val ≤ v.val := huv; omega
    let w : Fin (k + 1) := ⟨v.val - 1, by omega⟩
    have huw : u ≤ w := show u.val ≤ w.val by dsimp only [w]; omega
    have hwv : w ≤ v := show w.val ≤ v.val by dsimp only [w]; omega
    have hv_eq : v.val = w.val + 1 := by dsimp only [w]; omega
    have hw_lt : w.val < k := by have := v.isLt; dsimp only [w]; omega
    rw [CollinearOrderedMetric.dist_add_of_le (hx huw) (hx hwv),
      collinear_dist_eq_sum_Ico hx d u w (by dsimp only [w]; omega) huw,
      hv_eq, Finset.sum_Ico_succ_top (by dsimp only [w]; omega), dite_eq_left hw_lt]
    congr 1; exact congrArg₂ dist rfl (congrArg x (Fin.ext (by dsimp only [w]; omega)))

/-- The cost of `parentTransportGraph` in any `CollinearOrderedMetric` equals `rearrangedTreeCost`
(`\eqref{eq: re-arrange_P}`, `BOT.tex` & `Combinatorics.tex`). -/
theorem parentTransportGraph_cost_eq {X : Type*} [CollinearOrderedMetric X]
    {k : ℕ} (P : Fin (k + 1) → Fin (k + 1)) (hP : IsParentFunction P)
    {x : Fin (k + 1) → X} (hx : Monotone x) {a : Fin k → ℝ} (ha : ∀ i : Fin k, 0 < a i) :
    (parentTransportGraph P hP hx ha).cost =
      rearrangedTreeCost P hP a
        (fun i ↦ dist (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩)) := by
  classical
  rw [← treeFlowEdgeCost_eq_rearranged]
  simp only [TransportGraph.cost, parentTransportGraph, treeFlowEdgeCost, Nat.add_sub_cancel]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Prod.fst h))]
  simp_rw [Finset.sum_add_distrib]; congr 1
  · simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcard := ancestor_fin_card_eq_generationDepth hP k j (by omega)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1
    exact Nat.cast_inj.mpr (by convert hcard)
  · exact Finset.sum_congr rfl fun i _ ↦ collinear_dist_eq_sum_Ico hx _ _ _ rfl (hP.le _)

/-- Cumulative left endpoint `∑_{i < j} (a_i + b_i)` of white stack `j` in `S`. -/
def AlternatingSeries.whiteStart {k : ℕ} (S : AlternatingSeries k) (j : Fin k) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < j), (S.a i + S.b i)

/-- Cumulative right endpoint `whiteStart S j + a_j` of white stack `j` in `S`. -/
def AlternatingSeries.whiteEnd {k : ℕ} (S : AlternatingSeries k) (j : Fin k) : ℝ :=
  S.whiteStart j + S.a j

/-- Piecewise indicator density `\eqref{eq: book_branch}` induced on `[0, 1]` by an alternating
series `S` (`BOT.tex:92-100`). -/
noncomputable def inducedSeriesDensity {k : ℕ} (S : AlternatingSeries k) (x : ℝ) : ℝ :=
  if ∃ j : Fin k, S.whiteStart j ≤ x ∧ x ≤ S.whiteEnd j then 1 else 0
private lemma whiteStart_nonneg {k : ℕ} (S : AlternatingSeries k) (j : Fin k) :
    0 ≤ S.whiteStart j :=
  Finset.sum_nonneg fun i _ ↦ by linarith [S.ha i, S.hb i]
private lemma whiteEnd_add_b_le_whiteStart {k : ℕ} (S : AlternatingSeries k)
    {j₁ j₂ : Fin k} (h : j₁ < j₂) : S.whiteEnd j₁ + S.b j₁ ≤ S.whiteStart j₂ := by
  simp only [AlternatingSeries.whiteEnd, AlternatingSeries.whiteStart]
  have hsub : insert j₁ (Finset.univ.filter (fun i : Fin k ↦ i < j₁)) ⊆
      Finset.univ.filter (fun i : Fin k ↦ i < j₂) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with rfl | hij1
    · exact h
    · exact lt_trans hij1 h
  calc (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < j₁), (S.a i + S.b i)) + S.a j₁ + S.b j₁
      = ∑ i ∈ insert j₁ (Finset.univ.filter (fun i : Fin k ↦ i < j₁)), (S.a i + S.b i) := by
          rw [Finset.sum_insert (by simp)]; ring
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < j₂), (S.a i + S.b i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by linarith [S.ha i, S.hb i]
private lemma whiteEnd_add_b_le_totalLength {k : ℕ} (S : AlternatingSeries k) (j : Fin k) :
    S.whiteEnd j + S.b j ≤ S.totalLength := by
  simp only [AlternatingSeries.whiteEnd, AlternatingSeries.whiteStart,
    AlternatingSeries.totalLength]
  calc (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < j), (S.a i + S.b i)) + S.a j + S.b j
      = ∑ i ∈ insert j (Finset.univ.filter (fun i : Fin k ↦ i < j)), (S.a i + S.b i) := by
          rw [Finset.sum_insert (by simp)]; ring
    _ ≤ ∑ i : Fin k, (S.a i + S.b i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
            linarith [S.ha i, S.hb i]

/-- Total white mass on `[0, 1]` of `inducedSeriesDensity S` when `S.totalLength = 1`. -/
theorem AlternatingSeries.densityMass_inducedSeriesDensity {k : ℕ} (S : AlternatingSeries k)
    (htot : S.totalLength = 1) :
    densityMass (inducedSeriesDensity S) = ∑ i : Fin k, S.a i := by
  classical
  rw [densityMass_def, intervalIntegral.integral_of_le zero_le_one]
  let U : Set ℝ := ⋃ j : Fin k, Set.Ioo (S.whiteStart j) (S.whiteEnd j)
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
  have hU_sub : U ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx; rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    have := whiteEnd_add_b_le_totalLength S j
    exact ⟨lt_of_le_of_lt (whiteStart_nonneg S j) hj.1, by linarith [hj.2, S.hb j]⟩
  have hae : inducedSeriesDensity S =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      Set.indicator U (fun _ ↦ (1 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    let B : Set ℝ := ↑(Finset.univ.image S.whiteStart ∪ Finset.univ.image S.whiteEnd : Finset ℝ)
    have hsub : {x | inducedSeriesDensity S x ≠ Set.indicator U (fun _ ↦ (1 : ℝ)) x} ∩
        Set.Ioc (0 : ℝ) 1 ⊆ B := by
      intro x hx; by_contra hnot
      simp only [B, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range, not_or, not_exists] at hnot
      apply hx.1
      simp only [inducedSeriesDensity, Set.indicator_apply, U, Set.mem_iUnion, Set.mem_Ioo]
      by_cases h1 : ∃ j : Fin k, S.whiteStart j ≤ x ∧ x ≤ S.whiteEnd j
      · rcases h1 with ⟨j, hj1, hj2⟩
        have h1' : ∃ j : Fin k, S.whiteStart j ≤ x ∧ x ≤ S.whiteEnd j := ⟨j, hj1, hj2⟩
        have h3 : ∃ j : Fin k, S.whiteStart j < x ∧ x < S.whiteEnd j :=
          ⟨j, lt_of_le_of_ne hj1 (hnot.1 j), lt_of_le_of_ne hj2 (fun h ↦ hnot.2 j h.symm)⟩
        simp only [h1', h3, ↓reduceIte]
      · have h3 : ¬ ∃ j : Fin k, S.whiteStart j < x ∧ x < S.whiteEnd j :=
          fun ⟨j, hj1, hj2⟩ ↦ h1 ⟨j, hj1.le, hj2.le⟩
        simp only [h1, h3, ↓reduceIte]
    exact measure_mono_null hsub ((Finset.finite_toSet _).measure_zero volume)
  rw [integral_congr_ae hae, integral_indicator hU_meas, integral_const,
    Measure.restrict_restrict hU_meas, Set.inter_eq_left.mpr hU_sub]
  simp only [smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
  have hdisj : Pairwise fun i j : Fin k ↦ Disjoint (Set.Ioo (S.whiteStart i) (S.whiteEnd i))
      (Set.Ioo (S.whiteStart j) (S.whiteEnd j)) := by
    intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        have := whiteEnd_add_b_le_whiteStart S hlt; linarith [h1.2, h2.1, S.hb i]
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        have := whiteEnd_add_b_le_whiteStart S hgt; linarith [h1.1, h2.2, S.hb j]
  rw [measure_iUnion hdisj (fun _ ↦ measurableSet_Ioo), tsum_fintype,
    ENNReal.toReal_sum (fun j _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.volume_Ioo,
    ENNReal.toReal_ofReal (by simp [AlternatingSeries.whiteEnd]; linarith [S.ha j])]
  simp [AlternatingSeries.whiteEnd]

/-- `inducedSeriesDensity S` is a measurable `{0, 1}`-valued binary density. -/
theorem inducedSeriesDensity_isBinaryDensity {k : ℕ} (S : AlternatingSeries k) :
    IsBinaryDensity (inducedSeriesDensity S) := by
  refine ⟨?_, fun x _ ↦ by simp only [inducedSeriesDensity]; split_ifs <;> simp⟩
  have heq : inducedSeriesDensity S =
      Set.indicator (⋃ j : Fin k, Set.Icc (S.whiteStart j) (S.whiteEnd j))
        (fun _ ↦ (1 : ℝ)) := by
    ext x; simp only [inducedSeriesDensity, Set.indicator, Set.mem_iUnion, Set.mem_Icc]
  rw [heq]; exact measurable_const.indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)
private noncomputable def shiftedSeriesDensity {k : ℕ} (B_left : ℝ) (S : AlternatingSeries k)
    (A_right : ℝ) (x : ℝ) : ℝ :=
  if (∃ j : Fin k, B_left + S.whiteStart j ≤ x ∧ x ≤ B_left + S.whiteEnd j) ∨
      (1 - A_right < x ∧ x ≤ 1) then 1 else 0
private lemma shiftedSeriesDensity_zero_zero {k : ℕ} (S : AlternatingSeries k) :
    shiftedSeriesDensity 0 S 0 = inducedSeriesDensity S := by
  ext x; simp only [shiftedSeriesDensity, inducedSeriesDensity, zero_add, sub_zero]
  by_cases h1 : ∃ j : Fin k, S.whiteStart j ≤ x ∧ x ≤ S.whiteEnd j
  · simp [h1]
  · simp only [h1, false_or, ↓reduceIte, ite_eq_right_iff]; intro h2; linarith [h2.1, h2.2]
private lemma shiftedSeriesDensity_isBinaryDensity {k : ℕ} (B_left : ℝ)
    (S : AlternatingSeries k) (A_right : ℝ) :
    IsBinaryDensity (shiftedSeriesDensity B_left S A_right) := by
  refine ⟨?_, fun x _ ↦ by simp only [shiftedSeriesDensity]; split_ifs <;> simp⟩
  have heq : shiftedSeriesDensity B_left S A_right =
      Set.indicator ((⋃ j : Fin k, Set.Icc (B_left + S.whiteStart j) (B_left + S.whiteEnd j)) ∪
        Set.Ioc (1 - A_right) 1) (fun _ ↦ (1 : ℝ)) := by
    ext x; simp only [shiftedSeriesDensity, Set.indicator, Set.mem_union, Set.mem_iUnion,
      Set.mem_Icc, Set.mem_Ioc]
  rw [heq]; exact measurable_const.indicator
    ((MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).union measurableSet_Ioc)
private lemma whiteStart_succ_eq {k : ℕ} (S : AlternatingSeries k) {m : ℕ} (hm : m + 1 < k) :
    S.whiteStart ⟨m + 1, hm⟩ =
      S.whiteStart ⟨m, by omega⟩ + S.a ⟨m, by omega⟩ + S.b ⟨m, by omega⟩ := by
  simp only [AlternatingSeries.whiteStart]
  have hpart : Finset.univ.filter (fun r : Fin k ↦ r < ⟨m + 1, hm⟩) =
      insert ⟨m, by omega⟩ (Finset.univ.filter (fun r : Fin k ↦ r < ⟨m, by omega⟩)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff]; omega
  rw [hpart, Finset.sum_insert (by simp)]; ring
private lemma whiteEnd_add_b_eq_totalLength_of_last {k : ℕ} (S : AlternatingSeries (k + 1))
    {j : Fin (k + 1)} (hj : j.val = k) :
    S.whiteEnd j + S.b j = S.totalLength := by
  simp only [AlternatingSeries.whiteEnd, AlternatingSeries.whiteStart,
    AlternatingSeries.totalLength]
  have hpart : Finset.univ = insert j (Finset.univ.filter (fun r : Fin (k + 1) ↦ r < j)) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff]
    exact ⟨fun _ ↦ by
      rcases lt_trichotomy (r : ℕ) (j : ℕ) with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl heq
      · have hr : (r : ℕ) < k + 1 := r.isLt; have hj' : (j : ℕ) = k := hj; omega, fun _ ↦ trivial⟩
  conv_rhs => rw [hpart, Finset.sum_insert (by simp)]
  ring
private lemma mergeAt_b_eq {k : ℕ} (S : AlternatingSeries (k + 2)) (j : Fin (k + 2))
    (hj : 0 < j.val) (i : Fin (k + 1)) :
    (S.mergeAt j).b i =
      S.b ((⟨j.val - 1, by omega⟩ : Fin (k + 2)).succAbove i) +
        (if i.val = j.val - 1 then S.b ⟨j.val - 1, by omega⟩ else 0) := by
  simp only [AlternatingSeries.mergeAt, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  by_cases h1 : i.val + 1 < j.val
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i.val < j.val - 1) h),
      ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
    exact congrArg S.b (Fin.ext rfl)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : i.val + 1 = j.val
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ by omega)]
      have hsucc : S.b i.succ = S.b j := congrArg S.b (Fin.ext (by simp; omega))
      have hcur : S.b ⟨i.val, by omega⟩ = S.b ⟨j.val - 1, by omega⟩ :=
        congrArg S.b (Fin.ext (by dsimp; omega))
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]; rfl
private lemma mergeAt_a_sum_eq {k : ℕ} (S : AlternatingSeries (k + 1)) (j : Fin (k + 1)) :
    (∑ i : Fin k, (S.mergeAt j).a i) + (if j.val = k then S.a j else 0) =
      ∑ r : Fin (k + 1), S.a r := by
  simp_rw [mergeAt_a_eq, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin k, S.a (j.succAbove i)) + S.a j = ∑ r : Fin (k + 1), S.a r := by
    rw [Fin.sum_univ_succAbove S.a j]; ring
  have h2 : (∑ i : Fin k, if i.val = j.val then S.a j else 0) =
      if j.val < k then S.a j else 0 := by
    split_ifs with hjk
    · rw [Finset.sum_eq_single ⟨j.val, hjk⟩]
      · simp
      · intro u _ hne; simp [Fin.ext_iff] at hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun u _ ↦ by simp [show u.val ≠ j.val by omega]
  rw [h2]; have := j.isLt
  by_cases hjk : j.val < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    linarith
  · have hjeq : j.val = k := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), ite_eq_left_iff.mpr (fun h ↦ absurd hjeq h)]
    linarith
private lemma mergeAt_totalLength_add {k : ℕ} (S : AlternatingSeries (k + 1))
    (j : Fin (k + 1)) :
    (if j.val = 0 then S.b j else 0) + (S.mergeAt j).totalLength +
      (if j.val = k then S.a j else 0) = S.totalLength := by
  have ha_sum := mergeAt_a_sum_eq S j
  have hb_sum : (if j.val = 0 then S.b j else 0) + (∑ i : Fin k, (S.mergeAt j).b i) =
      ∑ r : Fin (k + 1), S.b r := by
    by_cases hj0 : j = 0
    · subst hj0
      have hb0 : ∀ i : Fin k, (S.mergeAt 0).b i = S.b i.succ := fun i ↦ by
        simp only [AlternatingSeries.mergeAt, Fin.val_zero, Nat.not_lt_zero,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; rfl
      simp_rw [hb0]; simp only [Fin.val_zero, ↓reduceIte]; rw [Fin.sum_univ_succ]
    · rcases j with ⟨jv, hjv⟩
      have hjv_pos : 0 < jv := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
      have hj_ne : jv ≠ 0 := by omega
      simp only [hj_ne, ↓reduceIte, zero_add]
      cases k with
      | zero => omega
      | succ k =>
        let j' : Fin (k + 2) := ⟨jv - 1, by omega⟩
        simp_rw [mergeAt_b_eq S ⟨jv, hjv⟩ hjv_pos, Finset.sum_add_distrib]
        have h1 : (∑ i : Fin (k + 1), S.b (j'.succAbove i)) + S.b j' =
            ∑ r : Fin (k + 2), S.b r := by rw [Fin.sum_univ_succAbove S.b j']; ring
        have h2 : (∑ i : Fin (k + 1), if i.val = jv - 1 then S.b j' else 0) = S.b j' := by
          rw [Finset.sum_eq_single ⟨jv - 1, by omega⟩]
          · simp
          · intro u _ hne; simp [Fin.ext_iff] at hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h2]; exact h1
  simp only [AlternatingSeries.totalLength, Finset.sum_add_distrib]; linarith
private lemma mergeAt_whiteStart_lt {k : ℕ} (S : AlternatingSeries (k + 1)) (j : Fin (k + 1))
    {i : Fin k} (hij : i.val < j.val) :
    (S.mergeAt j).whiteStart i = S.whiteStart ⟨i.val, by omega⟩ := by
  simp only [AlternatingSeries.whiteStart]
  refine Finset.sum_bij (fun (u : Fin k) _ ↦ ⟨u.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hu ⊢; exact hu
  · intro u₁ _ u₂ _ h; ext; exact Fin.mk.inj_iff.mp h
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
    refine ⟨⟨r.val, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact hr
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hu
    simp only [AlternatingSeries.mergeAt]; split_ifs <;> first | omega | rfl
private lemma mergeAt_whiteEnd_lt {k : ℕ} (S : AlternatingSeries (k + 1)) (j : Fin (k + 1))
    {i : Fin k} (hij : i.val < j.val) :
    (S.mergeAt j).whiteEnd i = S.whiteEnd ⟨i.val, by omega⟩ := by
  dsimp only [AlternatingSeries.whiteEnd]; rw [mergeAt_whiteStart_lt S j hij]
  congr 1; simp only [AlternatingSeries.mergeAt]; split_ifs; rfl
private lemma mergeAt_whiteStart_ge_aux {k : ℕ} (S : AlternatingSeries (k + 1)) (j : Fin (k + 1)) :
    ∀ (d m : ℕ) (hm : m < k), m - j.val = d → j.val ≤ m →
      (S.mergeAt j).whiteStart ⟨m, hm⟩ + (if j.val = 0 then S.b j else 0) =
        S.whiteStart ⟨m + 1, by omega⟩ - (if j.val = m then S.a j else 0)
  | 0, m, hm, hd, hjm => by
    have hmj : m = j.val := by omega
    subst hmj; have hj_lt_k : j.val < k := hm; simp only [↓reduceIte]
    have hws_j1 : S.whiteStart ⟨j.val + 1, by omega⟩ = S.whiteStart j + S.a j + S.b j := by
      convert whiteStart_succ_eq S (m := j.val) (by omega) using 2
    by_cases hj0 : j = 0
    · subst hj0; simp only [Fin.val_zero, ↓reduceIte] at hws_j1 ⊢
      have h1 : (S.mergeAt 0).whiteStart ⟨0, hm⟩ = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by simp only [Finset.mem_filter, Fin.lt_def] at hu; omega
      have hws0 : S.whiteStart 0 = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          simp only [Finset.mem_filter, Fin.lt_def, Fin.val_zero] at hr; omega
      rw [h1, hws_j1, hws0]; ring
    · have hj_ne : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp only [hj_ne, ↓reduceIte, add_zero]
      have hws_eq : (S.mergeAt j).whiteStart ⟨j.val, hm⟩ = S.whiteStart j + S.b j := by
        simp only [AlternatingSeries.whiteStart]
        let j' : Fin k := ⟨j.val - 1, by omega⟩
        have hpart1 : Finset.univ.filter (fun u : Fin k ↦ u < ⟨j.val, hm⟩) =
            insert j' (Finset.univ.filter (fun u : Fin k ↦ u < j')) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.ext_iff]; dsimp [j']; omega
        have hpart2 : Finset.univ.filter (fun r : Fin (k + 1) ↦ r < j) =
            insert ⟨j.val - 1, by omega⟩
              (Finset.univ.filter (fun r : Fin (k + 1) ↦ r < ⟨j.val - 1, by omega⟩)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.ext_iff]; omega
        rw [hpart1, hpart2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hrest := mergeAt_whiteStart_lt S j (i := j') (show j'.val < j.val by dsimp [j']; omega)
        simp only [AlternatingSeries.whiteStart] at hrest
        have hterm : (S.mergeAt j).a j' + (S.mergeAt j).b j' =
            S.a ⟨j.val - 1, by omega⟩ + S.b ⟨j.val - 1, by omega⟩ + S.b j := by
          simp only [AlternatingSeries.mergeAt, j']; split_ifs <;> first | omega | ring
        linarith
      linarith
  | d + 1, m, hm, hd, hjm => by
    rcases m with _ | m; · omega
    have ih := mergeAt_whiteStart_ge_aux S j d m (by omega) (by omega) (by omega)
    rw [whiteStart_succ_eq (S.mergeAt j) hm, whiteStart_succ_eq S (by omega)]
    have hne : j.val ≠ m + 1 := by omega
    simp only [hne, ↓reduceIte, sub_zero]
    have hb_m : (S.mergeAt j).b ⟨m, by omega⟩ = S.b ⟨m + 1, by omega⟩ := by
      simp only [AlternatingSeries.mergeAt]; split_ifs <;> first | omega | rfl
    by_cases hmj : m = j.val
    · subst hmj
      have ha_m : (S.mergeAt j).a ⟨j.val, by omega⟩ = S.a j + S.a ⟨j.val + 1, by omega⟩ := by
        simp only [AlternatingSeries.mergeAt]; split_ifs <;> first | omega | rfl
      simp only [↓reduceIte] at ih; linarith
    · have hjm' : j.val ≠ m := Ne.symm hmj
      have ha_m : (S.mergeAt j).a ⟨m, by omega⟩ = S.a ⟨m + 1, by omega⟩ := by
        simp only [AlternatingSeries.mergeAt]; split_ifs <;> first | omega | rfl
      simp only [hjm', ↓reduceIte, sub_zero] at ih; linarith
private lemma mergeAt_whiteStart_ge {k : ℕ} (S : AlternatingSeries (k + 1)) (j : Fin (k + 1))
    {i : Fin k} (hij : j.val ≤ i.val) :
    (S.mergeAt j).whiteStart i + (if j.val = 0 then S.b j else 0) =
      if j.val = i.val then S.whiteStart j + S.b j else S.whiteStart ⟨i.val + 1, by omega⟩ := by
  have h := mergeAt_whiteStart_ge_aux S j (i.val - j.val) i.val i.isLt rfl hij
  simp only [Fin.eta] at h
  by_cases hji : j.val = i.val
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hji h')] at h ⊢
    have hws : S.whiteStart ⟨i.val + 1, by omega⟩ = S.whiteStart j + S.a j + S.b j := by
      convert whiteStart_succ_eq S (m := j.val) (by omega) using 2; ext; dsimp only; omega
    linarith
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hji)] at h ⊢; linarith
private lemma mergeAt_whiteEnd_ge {k : ℕ} (S : AlternatingSeries (k + 1)) (j : Fin (k + 1))
    {i : Fin k} (hij : j.val ≤ i.val) :
    (S.mergeAt j).whiteEnd i + (if j.val = 0 then S.b j else 0) =
      S.whiteEnd ⟨i.val + 1, by omega⟩ := by
  have hws := mergeAt_whiteStart_ge S j hij; dsimp only [AlternatingSeries.whiteEnd] at hws ⊢
  by_cases hji : j.val = i.val
  · have ha_i : (S.mergeAt j).a i = S.a j + S.a ⟨i.val + 1, by omega⟩ := by
      simp only [AlternatingSeries.mergeAt]; split_ifs <;> first | omega | rfl
    have hws_j1 : S.whiteStart ⟨i.val + 1, by omega⟩ = S.whiteStart j + S.a j + S.b j := by
      convert whiteStart_succ_eq S (m := j.val) (by omega) using 2; ext; dsimp only; omega
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hji h')] at hws; linarith
  · have ha_i : (S.mergeAt j).a i = S.a ⟨i.val + 1, by omega⟩ := by
      simp only [AlternatingSeries.mergeAt]; split_ifs <;> first | omega | rfl
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hji)] at hws; linarith
private lemma mergeAt_isElementaryStep {k : ℕ} (B_left : ℝ) (S : AlternatingSeries (k + 1))
    (A_right : ℝ) (hB : 0 ≤ B_left) (hA : 0 ≤ A_right)
    (hsum : B_left + S.totalLength + A_right = 1) (j : Fin (k + 1)) :
    IsElementaryStep (shiftedSeriesDensity B_left S A_right)
      (shiftedSeriesDensity (B_left + if j.val = 0 then S.b j else 0) (S.mergeAt j)
        (A_right + if j.val = k then S.a j else 0))
      (B_left + S.whiteStart j) (S.a j) (S.b j) := by
  let B' := B_left + if j.val = 0 then S.b j else 0
  let A' := A_right + if j.val = k then S.a j else 0
  let y := B_left + S.whiteStart j
  have htot_j := whiteEnd_add_b_le_totalLength S j
  dsimp only [AlternatingSeries.whiteEnd] at htot_j
  have hyab_le : y + S.a j + S.b j ≤ 1 := by dsimp only [y]; linarith
  have hB_pos : ∀ {i : Fin k}, i.val < j.val → B' = B_left := fun hij ↦ by
    simp [B', show j.val ≠ 0 by omega]
  have hB_shift : ∀ i : Fin k, B' + (S.mergeAt j).whiteStart i =
      B_left + ((S.mergeAt j).whiteStart i + (if j.val = 0 then S.b j else 0)) := fun _ ↦ by
    dsimp only [B']; ring
  have hB_end_ge : ∀ {i : Fin k}, j.val ≤ i.val →
      B' + (S.mergeAt j).whiteEnd i = B_left + S.whiteEnd ⟨i.val + 1, by omega⟩ := fun hij ↦ by
    have := mergeAt_whiteEnd_ge S j hij; dsimp only [B']; linarith
  refine ⟨add_nonneg hB (whiteStart_nonneg S j), S.ha j, S.hb j, hyab_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; dsimp only [shiftedSeriesDensity]; rw [ite_eq_left_iff.mpr]
    intro hnot; exfalso; apply hnot; refine Or.inl ⟨j, hx.1.le, ?_⟩
    dsimp only [AlternatingSeries.whiteEnd]; linarith [hx.2]
  · intro x hx; dsimp only [shiftedSeriesDensity]; rw [ite_eq_right_iff.mpr]
    rintro (⟨i, hi1, hi2⟩ | ⟨hgt, _⟩)
    · dsimp only [AlternatingSeries.whiteEnd] at hi2
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hstep := whiteEnd_add_b_le_whiteStart S hij
        dsimp only [AlternatingSeries.whiteEnd] at hstep
        linarith [hx.1, hi2, hstep, S.ha j, S.hb i]
      · linarith [hx.1]
      · have hstep := whiteEnd_add_b_le_whiteStart S hij
        dsimp only [AlternatingSeries.whiteEnd] at hstep; linarith [hx.2, hi1, hstep, S.hb j]
    · linarith [hx.2]
  · intro x hx; dsimp only [shiftedSeriesDensity]; rw [ite_eq_right_iff.mpr]
    rintro (⟨i, hi1, hi2⟩ | ⟨hgt, _⟩)
    · by_cases hij : i.val < j.val
      · have hstep := whiteEnd_add_b_le_whiteStart S (j₁ := ⟨i.val, by omega⟩) (j₂ := j)
          (by simp [Fin.lt_def, hij])
        have hend := mergeAt_whiteEnd_lt S j hij
        dsimp only [AlternatingSeries.whiteEnd] at hstep hend hi2
        linarith [hx.1, hi2, hend, hB_pos hij, S.hb ⟨i.val, by omega⟩]
      · have hst := hB_shift i; rw [mergeAt_whiteStart_ge S j (by omega)] at hst
        by_cases hji : j.val = i.val
        · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hji h')] at hst
          dsimp only [B'] at hi1 hst; linarith [hx.2, hi1]
        · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hji)] at hst
          have hstep := whiteEnd_add_b_le_whiteStart S (j₁ := j)
            (j₂ := ⟨i.val + 1, by omega⟩) (by simp [Fin.lt_def]; omega)
          dsimp only [AlternatingSeries.whiteEnd] at hstep; dsimp only [B'] at hi1 hst
          rw [hst] at hi1; linarith [hx.2, hi1, hstep, S.ha j]
    · by_cases hjk : j.val = k
      · have hws_k := whiteEnd_add_b_eq_totalLength_of_last S hjk
        dsimp only [AlternatingSeries.whiteEnd] at hws_k
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hjk h')] at hgt; linarith [hx.2]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hjk)] at hgt; linarith [hx.2, S.ha j]
  · intro x hx; dsimp only [shiftedSeriesDensity]; rw [ite_eq_left_iff.mpr]
    intro hnot; exfalso; apply hnot
    by_cases hjk : j.val < k
    · refine Or.inl ⟨⟨j.val, hjk⟩, ?_, ?_⟩
      · have hst := hB_shift ⟨j.val, hjk⟩
        rw [mergeAt_whiteStart_ge S j le_rfl, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')] at hst
        dsimp only [B'] at hst; linarith [hx.1]
      · have hstep := whiteEnd_add_b_le_whiteStart S (j₁ := j)
          (j₂ := ⟨j.val + 1, by omega⟩) (by simp [Fin.lt_def])
        have hend := hB_end_ge (i := ⟨j.val, hjk⟩) le_rfl
        dsimp only [AlternatingSeries.whiteEnd] at hstep hend ⊢; dsimp only [B'] at hend
        linarith [hx.2, hstep, hend, S.ha ⟨j.val + 1, by omega⟩]
    · have hj_eq : j.val = k := by have := j.isLt; omega
      refine Or.inr ⟨?_, le_trans hx.2.le hyab_le⟩
      have hws_k := whiteEnd_add_b_eq_totalLength_of_last S hj_eq
      dsimp only [AlternatingSeries.whiteEnd] at hws_k
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hj_eq h')]; linarith [hx.1]
  · intro x hx; dsimp only [shiftedSeriesDensity]
    have hiff : ((∃ i : Fin k, B' + (S.mergeAt j).whiteStart i ≤ x ∧
          x ≤ B' + (S.mergeAt j).whiteEnd i) ∨ (1 - A' < x ∧ x ≤ 1)) ↔
        ((∃ i : Fin (k + 1), B_left + S.whiteStart i ≤ x ∧
          x ≤ B_left + S.whiteEnd i) ∨ (1 - A_right < x ∧ x ≤ 1)) := by
      rcases hx with hlt_y | hgt_yab
      · refine ⟨?_, ?_⟩
        · rintro (⟨i, hi1, hi2⟩ | ⟨hgt, _⟩)
          · by_cases hij : i.val < j.val
            · rw [hB_pos hij] at hi1 hi2; rw [mergeAt_whiteStart_lt S j hij] at hi1
              rw [mergeAt_whiteEnd_lt S j hij] at hi2; exact Or.inl ⟨⟨i.val, by omega⟩, hi1, hi2⟩
            · have hst := hB_shift i; rw [mergeAt_whiteStart_ge S j (by omega)] at hst
              by_cases hji : j.val = i.val
              · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hji h')] at hst
                linarith [S.ha j, S.hb j, hlt_y]
              · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hji)] at hst
                have hstep := whiteEnd_add_b_le_whiteStart S (j₁ := j)
                  (j₂ := ⟨i.val + 1, by omega⟩) (by simp [Fin.lt_def]; omega)
                dsimp only [AlternatingSeries.whiteEnd] at hstep; linarith [S.ha j, S.hb j, hlt_y]
          · dsimp only [A'] at hgt; split_ifs at hgt <;> linarith [S.ha j, S.hb j, hlt_y]
        · rintro (⟨r, hr1, hr2⟩ | ⟨hgt, _⟩)
          · have hrj : r.val < j.val := by
              by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
              · have : r = j := Fin.ext heq.symm; subst r; linarith
              · have hstep := whiteEnd_add_b_le_whiteStart S (j₁ := j) (j₂ := r)
                  (by simp [Fin.lt_def, hgt])
                dsimp only [AlternatingSeries.whiteEnd] at hstep; linarith [S.ha j, S.hb j, hlt_y]
            have hrj' : (⟨r.val, by omega⟩ : Fin k).val < j.val := hrj
            exact Or.inl ⟨⟨r.val, by omega⟩,
              by rw [hB_pos hrj', mergeAt_whiteStart_lt S j hrj']; exact hr1,
              by rw [hB_pos hrj', mergeAt_whiteEnd_lt S j hrj']; exact hr2⟩
          · linarith [S.ha j, S.hb j, hlt_y]
      · refine ⟨?_, ?_⟩
        · rintro (⟨i, hi1, hi2⟩ | ⟨hgt, hle1⟩)
          · by_cases hij : i.val < j.val
            · rw [hB_pos hij, mergeAt_whiteEnd_lt S j hij] at hi2
              have hstep := whiteEnd_add_b_le_whiteStart S (j₁ := ⟨i.val, by omega⟩) (j₂ := j)
                (by simp [Fin.lt_def, hij])
              dsimp only [AlternatingSeries.whiteEnd] at hstep hi2
              linarith [S.ha j, S.hb j, S.hb ⟨i.val, by omega⟩, hi2, hgt_yab, hstep]
            · refine Or.inl ⟨⟨i.val + 1, by omega⟩, ?_, hB_end_ge (i := i) (by omega) ▸ hi2⟩
              have hst := hB_shift i; rw [mergeAt_whiteStart_ge S j (by omega)] at hst
              by_cases hji : j.val = i.val
              · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hji h')] at hst
                have hws_j1 := whiteStart_succ_eq S (m := j.val) (by omega)
                have hj_eq : (⟨j.val, by omega⟩ : Fin (k + 1)) = j := Fin.ext rfl
                have hi_eq : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = ⟨j.val + 1, by omega⟩ :=
                  Fin.ext (congrArg (· + 1) hji.symm)
                rw [hj_eq] at hws_j1; rw [hi_eq]; linarith
              · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hji)] at hst; linarith
          · by_cases hjk : j.val = k
            · by_cases hgtR : 1 - A_right < x
              · exact Or.inr ⟨hgtR, hle1⟩
              · push Not at hgtR; have hws_k := whiteEnd_add_b_eq_totalLength_of_last S hjk
                dsimp only [AlternatingSeries.whiteEnd] at hws_k; linarith
            · dsimp only [A'] at hgt; rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hjk)] at hgt
              exact Or.inr ⟨by linarith, hle1⟩
        · rintro (⟨r, hr1, hr2⟩ | ⟨hgt, hle1⟩)
          · by_cases hrj : r.val ≤ j.val
            · rcases lt_or_eq_of_le hrj with hlt | heq
              · have hstep := whiteEnd_add_b_le_whiteStart S hlt
                dsimp only [AlternatingSeries.whiteEnd] at hstep hr2
                linarith [S.ha j, S.hb j, S.hb r, hr2, hgt_yab, hstep]
              · have : r = j := Fin.ext heq; subst r
                dsimp only [AlternatingSeries.whiteEnd] at hr2; linarith [S.hb j, hr2, hgt_yab]
            · let i : Fin k := ⟨r.val - 1, by omega⟩
              have hi_eq : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = r := Fin.ext (by simp [i]; omega)
              refine Or.inl ⟨i, ?_, by rw [hB_end_ge (by simp [i]; omega), hi_eq]; exact hr2⟩
              have hst := hB_shift i; rw [mergeAt_whiteStart_ge S j (by simp [i]; omega)] at hst
              by_cases hji : j.val = i.val
              · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hji h')] at hst; linarith [S.ha j]
              · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hji), hi_eq] at hst; linarith
          · refine Or.inr ⟨?_, hle1⟩; dsimp only [A']; split_ifs <;> linarith [S.ha j]
    dsimp only [B', A'] at hiff
    by_cases h : (∃ i : Fin k, (B_left + if j.val = 0 then S.b j else 0) +
          (S.mergeAt j).whiteStart i ≤ x ∧
        x ≤ (B_left + if j.val = 0 then S.b j else 0) + (S.mergeAt j).whiteEnd i) ∨
        (1 - (A_right + if j.val = k then S.a j else 0) < x ∧ x ≤ 1)
    · have h' := hiff.mp h; simp only [h, h', ↓reduceIte]
    · have h' : ¬((∃ i : Fin (k + 1), B_left + S.whiteStart i ≤ x ∧
          x ≤ B_left + S.whiteEnd i) ∨ (1 - A_right < x ∧ x ≤ 1)) := fun h0 ↦ h (hiff.mpr h0)
      simp only [h, h', ↓reduceIte]
private def emptyAlternatingSeries : AlternatingSeries 0 where
  a i := Fin.elim0 i; b i := Fin.elim0 i; ha i := Fin.elim0 i; hb i := Fin.elim0 i
private noncomputable def seriesSortingPlanToSteps :
    {k : ℕ} → {S : AlternatingSeries k} → (B_left A_right : ℝ) →
    0 ≤ B_left → 0 ≤ A_right → B_left + S.totalLength + A_right = 1 →
    (plan : SeriesSortingPlan S) →
    { steps : List SortingStep //
      ValidSteps (shiftedSeriesDensity B_left S A_right) steps ∧
      (∃ A_fin : ℝ, A_fin = A_right + ∑ i : Fin k, S.a i ∧
        terminalOfSteps (shiftedSeriesDensity B_left S A_right) steps =
          shiftedSeriesDensity (1 - A_fin) emptyAlternatingSeries A_fin) ∧
      (steps.map SortingStep.cost).sum = plan.cost }
  | 0, S, B_left, A_right, _, _, hsum, .nil _ =>
    ⟨[], shiftedSeriesDensity_isBinaryDensity B_left S A_right,
      ⟨A_right, by simp, by
        have htot0 : S.totalLength = 0 := by simp [AlternatingSeries.totalLength]
        have hB_eq : B_left = 1 - A_right := by linarith
        have hS_eq : S = emptyAlternatingSeries := by cases S; congr <;> ext i <;> exact Fin.elim0 i
        subst hB_eq hS_eq; rfl⟩, rfl⟩
  | k + 1, S, B_left, A_right, hB, hA, hsum, .cons j rest =>
    let B' := B_left + if j.val = 0 then S.b j else 0
    let A' := A_right + if j.val = k then S.a j else 0
    have hB' : 0 ≤ B' := by simp only [B']; split_ifs <;> linarith [S.hb j]
    have hA' : 0 ≤ A' := by simp only [A']; split_ifs <;> linarith [S.ha j]
    have hsum' : B' + (S.mergeAt j).totalLength + A' = 1 := by
      have := mergeAt_totalLength_add S j; simp only [B', A']; linarith
    let step0 : SortingStep :=
      { ρ₀ := shiftedSeriesDensity B_left S A_right, ρ₁ := shiftedSeriesDensity B' (S.mergeAt j) A',
        y := B_left + S.whiteStart j, a := S.a j, b := S.b j,
        step := mergeAt_isElementaryStep B_left S A_right hB hA hsum j }
    let sub := seriesSortingPlanToSteps B' A' hB' hA' hsum' rest
    ⟨step0 :: sub.1, ⟨shiftedSeriesDensity_isBinaryDensity B_left S A_right, rfl, sub.2.1⟩,
      by rcases sub.2.2.1 with ⟨A_fin, hAfin_eq, hterm⟩
         refine ⟨A_fin, ?_, hterm⟩; have ha_sum := mergeAt_a_sum_eq S j
         simp only [A'] at hAfin_eq; linarith,
      by simp only [List.map_cons, List.sum_cons, SeriesSortingPlan.cost_cons,
           AlternatingSeries.mergeAtCost_apply]
         change elementaryCost (S.a j) (S.b j) + _ = _
         rw [elementaryCost_apply]; linarith [sub.2.2.2]⟩
private lemma validSteps_of_eq {ρ₁ ρ₂ : ℝ → ℝ} (h : ρ₁ = ρ₂) {steps : List SortingStep}
    (hv : ValidSteps ρ₁ steps) : ValidSteps ρ₂ steps := h ▸ hv
private lemma terminalOfSteps_of_eq {ρ₁ ρ₂ : ℝ → ℝ} (h : ρ₁ = ρ₂) (steps : List SortingStep) :
    terminalOfSteps ρ₁ steps = terminalOfSteps ρ₂ steps := h ▸ rfl
/-- Convert any discrete `SeriesSortingPlan S` on a unit-length alternating series
(`S.totalLength = 1`) into a continuous `SortingPlan (inducedSeriesDensity S)` of equal cost. -/
noncomputable def seriesSortingPlan_to_sortingPlan {k : ℕ} {S : AlternatingSeries k}
    (htot : S.totalLength = 1) (plan : SeriesSortingPlan S) :
    SortingPlan (inducedSeriesDensity S) :=
  { steps := (seriesSortingPlanToSteps 0 0 le_rfl le_rfl (by linarith) plan).1
    valid := validSteps_of_eq (shiftedSeriesDensity_zero_zero S)
      (seriesSortingPlanToSteps 0 0 le_rfl le_rfl (by linarith) plan).2.1
    terminal_ae := by
      rcases (seriesSortingPlanToSteps 0 0 le_rfl le_rfl (by linarith) plan).2.2.1 with
        ⟨A_fin, hAfin, hterm⟩
      rw [← terminalOfSteps_of_eq (shiftedSeriesDensity_zero_zero S), hterm,
        S.densityMass_inducedSeriesDensity htot]
      simp only [zero_add] at hAfin
      rw [← hAfin, Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 : ℝ))
      by_contra hnot; simp only [Set.mem_singleton_iff] at hnot; apply hx.1
      simp only [shiftedSeriesDensity, emptyAlternatingSeries, Fin.exists_fin_zero, false_or,
        terminalDensity_apply]
      have hx1 : x < 1 := lt_of_le_of_ne hx.2.2 hnot; split_ifs <;> grind }
private lemma seriesSortingPlan_to_sortingPlan_totalCost {k : ℕ} {S : AlternatingSeries k}
    (htot : S.totalLength = 1) (plan : SeriesSortingPlan S) :
    (seriesSortingPlan_to_sortingPlan htot plan).totalCost = plan.cost :=
  (seriesSortingPlanToSteps 0 0 le_rfl le_rfl (by linarith) plan).2.2.2

/-- Branched optimal transport lower bound (`prob: BOT_formulation`, `BOT.tex:83-121`): if the
induced series density of `S` (with unit total length `S.totalLength = 1`) is `κ`-mixed at scale
`ε ≤ κ / 4` and `x : Fin (k + 1) → X` is monotone with consecutive distances
`dist (x i) (x (i + 1)) = S.b i` in a `CollinearOrderedMetric X`, then for any admissible
parent tree `P`, the tree transport graph `parentTransportGraph P hP.toIsParentFunction hx S.ha`
has cost at least `bressanLowerConstant κ * |Real.log ε|`. -/
theorem parentTransportGraph_cost_lower_bound {X : Type*} [CollinearOrderedMetric X]
    {k : ℕ} {S : AlternatingSeries k} (htot : S.totalLength = 1)
    {x : Fin (k + 1) → X} (hx : Monotone x)
    (hdist : ∀ i : Fin k, dist (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) = S.b i)
    {κ ε : ℝ} (hmix : IsKappaMixed (inducedSeriesDensity S) κ ε) (hε : ε ≤ κ / 4)
    {P : Fin (k + 1) → Fin (k + 1)} (hP : IsAdmissibleParent P) :
    bressanLowerConstant κ * |Real.log ε| ≤
      (parentTransportGraph P hP.toIsParentFunction hx S.ha).cost := by
  generalize hplan_def : admissibleParentToSeriesPlan P hP S = plan
  have hplan_P : plan.toParent = P := by
    rw [← hplan_def]; exact admissibleParentToSeriesPlan_toParent P hP S
  have hcost1 : (parentTransportGraph P hP.toIsParentFunction hx S.ha).cost =
      rearrangedTreeCost P hP.toIsParentFunction S.a S.b := by
    rw [parentTransportGraph_cost_eq]; congr 1; ext i; exact hdist i
  have hcost2 : rearrangedTreeCost P hP.toIsParentFunction S.a S.b = plan.cost := by
    rw [← treeFlowEdgeCost_eq_rearranged]; subst hplan_P
    exact (seriesSortingPlan_cost_eq_treeFlowEdgeCost plan).symm
  rw [hcost1, hcost2, ← seriesSortingPlan_to_sortingPlan_totalCost htot plan]
  exact bressan_one_dim_lower_bound (inducedSeriesDensity_isBinaryDensity S) hmix hε
    (seriesSortingPlan_to_sortingPlan htot plan)

end Papers.arxiv_2403_02433

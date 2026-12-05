module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Artificial intelligence and
   machine learning generated conjectures with TxGraffiti", arXiv:2407.02731 (v1),
   https://arxiv.org/abs/2407.02731v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Papers.arxiv_2407_02731.Defs

/-!
# The TxGraffiti Conjecturing Pipeline: LP Bounds, Theo, and Dalmatian-Static

This module proves the mathematical and algorithmic properties of the *TxGraffiti* automated
conjecturing pipeline from Section 3 of Randy Davila, *Artificial
intelligence and machine learning generated conjectures with TxGraffiti* (`arXiv:2407.02731v1`).

## Main declarations

- **Feature slicing (`\label{subsec:feature}`, Figure 1 `\label{fig:1}`)**:
  - `Papers.arxiv_2407_02731.hypothesisSlice_subset`,
    `Papers.arxiv_2407_02731.hypothesisSlice_true`,
    `Papers.arxiv_2407_02731.hypothesisSlice_mono`,
    `Papers.arxiv_2407_02731.FeatureTable.hypothesisSlice_mono`,
    `Papers.arxiv_2407_02731.FeatureTable.hypothesisSliceAnd_subset_left`,
    `Papers.arxiv_2407_02731.FeatureTable.hypothesisSliceAnd_subset_right`.
- **Inequality generation, LP convexity, and touch-number maximization
  (`\label{subsec:inequality}`, Figures 2 & 3 `\label{fig:main1}`)**:
  - `Papers.arxiv_2407_02731.touchSet_subset_hypothesisSlice`,
    `Papers.arxiv_2407_02731.touchNumber_le_card_hypothesisSlice`,
    `Papers.arxiv_2407_02731.isSharpBoundingOn_iff_exists_eq`,
    `Papers.arxiv_2407_02731.convex_lpUpperFeasibleSet`,
    `Papers.arxiv_2407_02731.convex_lpLowerFeasibleSet`,
    `Papers.arxiv_2407_02731.lpUpperFeasibleSet_anti_hypothesis`,
    `Papers.arxiv_2407_02731.lpLowerFeasibleSet_anti_hypothesis`,
    `Papers.arxiv_2407_02731.exists_sharp_mem_lpUpperFeasibleSet`,
    `Papers.arxiv_2407_02731.exists_sharp_mem_lpLowerFeasibleSet`,
    `Papers.arxiv_2407_02731.exists_max_touchNumber_lpUpperFeasibleSet`,
    `Papers.arxiv_2407_02731.exists_max_touchNumber_lpLowerFeasibleSet`.
- **Sorting, Theo, Dalmatian-Static, and composed pipeline**:
  - `Papers.arxiv_2407_02731.pairwise_touchCount_ge_sortByTouchNumber`,
    `Papers.arxiv_2407_02731.perm_sortByTouchNumber`,
    `Papers.arxiv_2407_02731.mem_sortByTouchNumber`,
    `Papers.arxiv_2407_02731.mem_theoFilter_iff`,
    `Papers.arxiv_2407_02731.theoFilter_sublist`,
    `Papers.arxiv_2407_02731.holdsOn_of_ineqRelation_eq_of_hypothesisObjects_subset`,
    `Papers.arxiv_2407_02731.exists_mem_theoFilter_of_mem`,
    `Papers.arxiv_2407_02731.dalmatianStaticFilter_sublist`,
    `Papers.arxiv_2407_02731.not_touchObjects_subset_of_mem_dalmatianStaticAux`,
    `Papers.arxiv_2407_02731.union_touchObjects_dalmatianStaticFilter_eq`,
    `Papers.arxiv_2407_02731.dalmatianStaticFilter_pair_of_touchObjects_subset`,
    `Papers.arxiv_2407_02731.dalmatianStaticFilter_pair_of_not_touchObjects_subset`,
    `Papers.arxiv_2407_02731.mem_txGraffitiFilter`,
    `Papers.arxiv_2407_02731.pairwise_touchCount_ge_txGraffitiFilter`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02731v1`), Section 3.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2407_02731

/-! ### 1. Feature Generation and Hypothesis Slicing -/

section FeatureGeneration

variable {α ι κ : Type*}

/-- Every hypothesis slice is a subset of the database `db`. -/
theorem hypothesisSlice_subset (db : Finset α) (h : α → Bool) :
    hypothesisSlice db h ⊆ db := by
  rw [hypothesisSlice_def]
  exact Finset.filter_subset _ db

/-- The trivial hypothesis `fun _ ↦ true` selects the entire database `db` (Figure 2
`\label{fig:main1}`). -/
@[simp]
theorem hypothesisSlice_true (db : Finset α) :
    hypothesisSlice db (fun _ ↦ true) = db := by
  rw [hypothesisSlice_def]
  exact Finset.filter_true_of_mem fun _ _ ↦ rfl

/-- If hypothesis `h₁` implies `h₂` on `db`, then
`hypothesisSlice db h₁ ⊆ hypothesisSlice db h₂`. -/
theorem hypothesisSlice_mono {db : Finset α} {h₁ h₂ : α → Bool}
    (himp : ∀ x ∈ db, h₁ x = true → h₂ x = true) :
    hypothesisSlice db h₁ ⊆ hypothesisSlice db h₂ := by
  intro x hx
  rw [mem_hypothesisSlice] at hx ⊢
  exact ⟨hx.1, himp x hx.1 hx.2⟩

/-- Feature-table monotonicity: if Boolean column `k₁` implies `k₂` on `T.objects`, then
`T.hypothesisSlice k₁ ⊆ T.hypothesisSlice k₂`. -/
theorem FeatureTable.hypothesisSlice_mono {T : FeatureTable α ι κ} {k₁ k₂ : κ}
    (himp : ∀ x ∈ T.objects, T.boolProp k₁ x = true → T.boolProp k₂ x = true) :
    T.hypothesisSlice k₁ ⊆ T.hypothesisSlice k₂ := by
  rw [FeatureTable.hypothesisSlice_def, FeatureTable.hypothesisSlice_def]
  exact Papers.arxiv_2407_02731.hypothesisSlice_mono himp

/-- Conjunction slicing refines the left Boolean property. -/
theorem FeatureTable.hypothesisSliceAnd_subset_left (T : FeatureTable α ι κ) (k₁ k₂ : κ) :
    T.hypothesisSliceAnd k₁ k₂ ⊆ T.hypothesisSlice k₁ := by
  intro x hx
  rw [FeatureTable.mem_hypothesisSliceAnd] at hx
  exact FeatureTable.mem_hypothesisSlice.mpr ⟨hx.1, hx.2.1⟩

/-- Conjunction slicing refines the right Boolean property. -/
theorem FeatureTable.hypothesisSliceAnd_subset_right (T : FeatureTable α ι κ) (k₁ k₂ : κ) :
    T.hypothesisSliceAnd k₁ k₂ ⊆ T.hypothesisSlice k₂ := by
  intro x hx
  rw [FeatureTable.mem_hypothesisSliceAnd] at hx
  exact FeatureTable.mem_hypothesisSlice.mpr ⟨hx.1, hx.2.2⟩

end FeatureGeneration

/-! ### 2. Inequality Generation, Touch Numbers, and LP Feasibility -/

section InequalityGeneration

variable {α : Type*}

/-- Every touch set is contained in `hypothesisSlice db h`. -/
theorem touchSet_subset_hypothesisSlice (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ)
    (f : ℝ → ℝ) :
    touchSet db h P_i P_j f ⊆ hypothesisSlice db h := by
  intro x hx
  exact (mem_touchSet.mp hx).1

/-- The touch number never exceeds the size of the hypothesis slice. -/
theorem touchNumber_le_card_hypothesisSlice (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ)
    (f : ℝ → ℝ) :
    touchNumber db h P_i P_j f ≤ (hypothesisSlice db h).card := by
  rw [touchNumber_def]
  exact Finset.card_le_card (touchSet_subset_hypothesisSlice db h P_i P_j f)

/-- **Step 4 Criterion**: a valid bounding function `f` is sharp on
`(db, h)` if and only if it is not the case that $P_i(\mathcal{O}) \ne f(P_j(\mathcal{O}))$ for all
$\mathcal{O} \in \mathrm{hypothesisSlice}\ \mathrm{db}\ h$ (i.e. equality holds on at least one
database object satisfying `h`). -/
theorem isSharpBoundingOn_iff_exists_eq (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ)
    (dir : IneqDir) (f : ℝ → ℝ) :
    IsSharpBoundingOn db h P_i P_j dir f ↔
      IsBoundingOn db h P_i P_j dir f ∧
        ∃ x ∈ hypothesisSlice db h, P_i x = f (P_j x) := by
  rw [isSharpBoundingOn_iff, touchNumber_def, Finset.card_pos, Finset.Nonempty]
  simp only [mem_touchSet]

/-- The linear programming upper-bound feasible set `lpUpperFeasibleSet db h P_i P_j` is convex in
$\mathbb{R}^2$. -/
theorem convex_lpUpperFeasibleSet (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) :
    Convex ℝ (lpUpperFeasibleSet db h P_i P_j) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_lpUpperFeasibleSet] at hp₁ hp₂ ⊢
  intro x hx
  have h1 : P_i x ≤ p₁.1 * P_j x + p₁.2 := hp₁ x hx
  have h2 : P_i x ≤ p₂.1 * P_j x + p₂.2 := hp₂ x hx
  have hcomb : a * P_i x + b * P_i x = P_i x := by
    calc a * P_i x + b * P_i x = (a + b) * P_i x := by ring
      _ = 1 * P_i x := by rw [hab]
      _ = P_i x := one_mul _
  have hmul1 : a * P_i x ≤ a * (p₁.1 * P_j x + p₁.2) := mul_le_mul_of_nonneg_left h1 ha
  have hmul2 : b * P_i x ≤ b * (p₂.1 * P_j x + p₂.2) := mul_le_mul_of_nonneg_left h2 hb
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  linarith

/-- The linear programming lower-bound feasible set `lpLowerFeasibleSet db h P_i P_j` is convex in
$\mathbb{R}^2$. -/
theorem convex_lpLowerFeasibleSet (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) :
    Convex ℝ (lpLowerFeasibleSet db h P_i P_j) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_lpLowerFeasibleSet] at hp₁ hp₂ ⊢
  intro x hx
  have h1 : p₁.1 * P_j x + p₁.2 ≤ P_i x := hp₁ x hx
  have h2 : p₂.1 * P_j x + p₂.2 ≤ P_i x := hp₂ x hx
  have hcomb : a * P_i x + b * P_i x = P_i x := by
    calc a * P_i x + b * P_i x = (a + b) * P_i x := by ring
      _ = 1 * P_i x := by rw [hab]
      _ = P_i x := one_mul _
  have hmul1 : a * (p₁.1 * P_j x + p₁.2) ≤ a * P_i x := mul_le_mul_of_nonneg_left h1 ha
  have hmul2 : b * (p₂.1 * P_j x + p₂.2) ≤ b * P_i x := mul_le_mul_of_nonneg_left h2 hb
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  linarith

/-- **Hypothesis refinement enlarges the LP upper-bound feasible region (Figure 3
`\label{fig:main2}`, line 371)**: if Boolean property `h₁` implies `h₂` on `db`, then every affine
upper bound valid on `h₂` is also valid on `h₁`. -/
theorem lpUpperFeasibleSet_anti_hypothesis {db : Finset α} {h₁ h₂ : α → Bool}
    (P_i P_j : α → ℝ) (himp : ∀ x ∈ db, h₁ x = true → h₂ x = true) :
    lpUpperFeasibleSet db h₂ P_i P_j ⊆ lpUpperFeasibleSet db h₁ P_i P_j := by
  intro p hp
  rw [mem_lpUpperFeasibleSet] at hp ⊢
  intro x hx
  exact hp x (hypothesisSlice_mono himp hx)

/-- **Hypothesis refinement enlarges the LP lower-bound feasible region**: if Boolean property `h₁`
implies `h₂` on `db`, then every affine lower bound valid on `h₂` is also valid on `h₁`. -/
theorem lpLowerFeasibleSet_anti_hypothesis {db : Finset α} {h₁ h₂ : α → Bool}
    (P_i P_j : α → ℝ) (himp : ∀ x ∈ db, h₁ x = true → h₂ x = true) :
    lpLowerFeasibleSet db h₂ P_i P_j ⊆ lpLowerFeasibleSet db h₁ P_i P_j := by
  intro p hp
  rw [mem_lpLowerFeasibleSet] at hp ⊢
  intro x hx
  exact hp x (hypothesisSlice_mono himp hx)

/-- **Sharpness attainability for affine upper bounds (Section 3.2 Steps 3–4)**: for any nonempty
hypothesis slice and any slope `m : ℝ`, there exists an intercept `b : ℝ` such that
`(m, b) ∈ lpUpperFeasibleSet db h P_i P_j` is a sharp upper bounding function. -/
theorem exists_sharp_mem_lpUpperFeasibleSet {db : Finset α} {h : α → Bool}
    (hne : (hypothesisSlice db h).Nonempty) (P_i P_j : α → ℝ) (m : ℝ) :
    ∃ b : ℝ, (m, b) ∈ lpUpperFeasibleSet db h P_i P_j ∧
      IsSharpBoundingOn db h P_i P_j .upper (affineFun m b) := by
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image (hypothesisSlice db h)
    (fun x ↦ P_i x - m * P_j x) hne
  refine ⟨P_i x₀ - m * P_j x₀, ?_, ?_⟩
  · rw [mem_lpUpperFeasibleSet]
    intro x hx
    have hle := hmax x hx
    linarith
  · rw [isSharpBoundingOn_iff_exists_eq]
    refine ⟨?_, x₀, hx₀, ?_⟩
    · rw [isBoundingOn_upper_iff]
      intro x hx
      have hle := hmax x hx
      simp only [affineFun_apply]
      linarith
    · simp only [affineFun_apply]
      ring

/-- **Sharpness attainability for affine lower bounds (Section 3.2 Steps 3–4)**: for any nonempty
hypothesis slice and any slope `m : ℝ`, there exists an intercept `b : ℝ` such that
`(m, b) ∈ lpLowerFeasibleSet db h P_i P_j` is a sharp lower bounding function. -/
theorem exists_sharp_mem_lpLowerFeasibleSet {db : Finset α} {h : α → Bool}
    (hne : (hypothesisSlice db h).Nonempty) (P_i P_j : α → ℝ) (m : ℝ) :
    ∃ b : ℝ, (m, b) ∈ lpLowerFeasibleSet db h P_i P_j ∧
      IsSharpBoundingOn db h P_i P_j .lower (affineFun m b) := by
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image (hypothesisSlice db h)
    (fun x ↦ P_i x - m * P_j x) hne
  refine ⟨P_i x₀ - m * P_j x₀, ?_, ?_⟩
  · rw [mem_lpLowerFeasibleSet]
    intro x hx
    have hle := hmin x hx
    linarith
  · rw [isSharpBoundingOn_iff_exists_eq]
    refine ⟨?_, x₀, hx₀, ?_⟩
    · rw [isBoundingOn_lower_iff]
      intro x hx
      have hle := hmin x hx
      simp only [affineFun_apply]
      linarith
    · simp only [affineFun_apply]
      ring

/-- **Existence of a touch-number-maximizing affine upper bound (Section 3.2 Step 3, line 282 &
line 331)**: on any nonempty hypothesis slice, there exists a feasible affine upper bound `(m, b)`
that is sharp and attains the maximum possible touch number among all feasible affine upper
bounds. -/
theorem exists_max_touchNumber_lpUpperFeasibleSet {db : Finset α} {h : α → Bool}
    (hne : (hypothesisSlice db h).Nonempty) (P_i P_j : α → ℝ) :
    ∃ p ∈ lpUpperFeasibleSet db h P_i P_j,
      IsSharpBoundingOn db h P_i P_j .upper (affineFun p.1 p.2) ∧
      ∀ q ∈ lpUpperFeasibleSet db h P_i P_j,
        touchNumber db h P_i P_j (affineFun q.1 q.2) ≤
          touchNumber db h P_i P_j (affineFun p.1 p.2) := by
  let S : Set ℕ := {k : ℕ | ∃ p ∈ lpUpperFeasibleSet db h P_i P_j,
    touchNumber db h P_i P_j (affineFun p.1 p.2) = k}
  obtain ⟨b₀, hb₀_mem, hb₀_sharp⟩ := exists_sharp_mem_lpUpperFeasibleSet hne P_i P_j 0
  have hSne : S.Nonempty := ⟨touchNumber db h P_i P_j (affineFun 0 b₀), (0, b₀), hb₀_mem, rfl⟩
  have hSbdd : BddAbove S := ⟨(hypothesisSlice db h).card, by
    rintro k ⟨p, _, rfl⟩
    exact touchNumber_le_card_hypothesisSlice db h P_i P_j _⟩
  have hmem_sSup : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
  obtain ⟨p, hp_mem, hp_card⟩ := hmem_sSup
  have hmax : ∀ q ∈ lpUpperFeasibleSet db h P_i P_j,
      touchNumber db h P_i P_j (affineFun q.1 q.2) ≤
        touchNumber db h P_i P_j (affineFun p.1 p.2) := by
    intro q hq
    rw [hp_card]
    exact le_csSup hSbdd ⟨q, hq, rfl⟩
  have hpos : 0 < touchNumber db h P_i P_j (affineFun p.1 p.2) :=
    lt_of_lt_of_le ((isSharpBoundingOn_iff ..).mp hb₀_sharp).2 (hmax (0, b₀) hb₀_mem)
  refine ⟨p, hp_mem, (isSharpBoundingOn_iff ..).mpr ⟨?_, hpos⟩, hmax⟩
  rw [isBoundingOn_upper_iff]
  intro x hx
  rw [affineFun_apply]
  exact mem_lpUpperFeasibleSet.mp hp_mem x hx

/-- **Existence of a touch-number-maximizing affine lower bound (Section 3.2 Step 3)**: on any
nonempty hypothesis slice, there exists a feasible affine lower bound `(m, b)` that is sharp and
attains the maximum possible touch number among all feasible affine lower bounds. -/
theorem exists_max_touchNumber_lpLowerFeasibleSet {db : Finset α} {h : α → Bool}
    (hne : (hypothesisSlice db h).Nonempty) (P_i P_j : α → ℝ) :
    ∃ p ∈ lpLowerFeasibleSet db h P_i P_j,
      IsSharpBoundingOn db h P_i P_j .lower (affineFun p.1 p.2) ∧
      ∀ q ∈ lpLowerFeasibleSet db h P_i P_j,
        touchNumber db h P_i P_j (affineFun q.1 q.2) ≤
          touchNumber db h P_i P_j (affineFun p.1 p.2) := by
  let S : Set ℕ := {k : ℕ | ∃ p ∈ lpLowerFeasibleSet db h P_i P_j,
    touchNumber db h P_i P_j (affineFun p.1 p.2) = k}
  obtain ⟨b₀, hb₀_mem, hb₀_sharp⟩ := exists_sharp_mem_lpLowerFeasibleSet hne P_i P_j 0
  have hSne : S.Nonempty := ⟨touchNumber db h P_i P_j (affineFun 0 b₀), (0, b₀), hb₀_mem, rfl⟩
  have hSbdd : BddAbove S := ⟨(hypothesisSlice db h).card, by
    rintro k ⟨p, _, rfl⟩
    exact touchNumber_le_card_hypothesisSlice db h P_i P_j _⟩
  have hmem_sSup : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
  obtain ⟨p, hp_mem, hp_card⟩ := hmem_sSup
  have hmax : ∀ q ∈ lpLowerFeasibleSet db h P_i P_j,
      touchNumber db h P_i P_j (affineFun q.1 q.2) ≤
        touchNumber db h P_i P_j (affineFun p.1 p.2) := by
    intro q hq
    rw [hp_card]
    exact le_csSup hSbdd ⟨q, hq, rfl⟩
  have hpos : 0 < touchNumber db h P_i P_j (affineFun p.1 p.2) :=
    lt_of_lt_of_le ((isSharpBoundingOn_iff ..).mp hb₀_sharp).2 (hmax (0, b₀) hb₀_mem)
  refine ⟨p, hp_mem, (isSharpBoundingOn_iff ..).mpr ⟨?_, hpos⟩, hmax⟩
  rw [isBoundingOn_lower_iff]
  intro x hx
  rw [affineFun_apply]
  exact mem_lpLowerFeasibleSet.mp hp_mem x hx

end InequalityGeneration

/-! ### 3. Sorting, Theo Filtering, and Dalmatian-Static Filtering -/

section SortingAndFiltering

variable {α ι : Type*}

/-- `sortByTouchNumber` produces a list sorted in nonincreasing order of touch number. -/
theorem pairwise_touchCount_ge_sortByTouchNumber (db : Finset α) (P : ι → α → ℝ)
    (cs : List (AffineConjecture α ι)) :
    (sortByTouchNumber db P cs).Pairwise fun c₁ c₂ ↦ c₂.touchCount db P ≤ c₁.touchCount db P := by
  rw [sortByTouchNumber_def]
  have hsorted := List.pairwise_mergeSort
    (le := fun c₁ c₂ : AffineConjecture α ι ↦ decide (c₂.touchCount db P ≤ c₁.touchCount db P))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _)
    cs
  exact hsorted.imp fun h ↦ of_decide_eq_true h

/-- `sortByTouchNumber` is a permutation of the input conjecture list. -/
theorem perm_sortByTouchNumber (db : Finset α) (P : ι → α → ℝ)
    (cs : List (AffineConjecture α ι)) :
    (sortByTouchNumber db P cs).Perm cs := by
  rw [sortByTouchNumber_def]
  exact List.mergeSort_perm cs _

/-- Membership is preserved by `sortByTouchNumber`. -/
@[simp, grind =]
theorem mem_sortByTouchNumber {db : Finset α} {P : ι → α → ℝ}
    {cs : List (AffineConjecture α ι)} {c : AffineConjecture α ι} :
    c ∈ sortByTouchNumber db P cs ↔ c ∈ cs :=
  (perm_sortByTouchNumber db P cs).mem_iff

/-- A conjecture `c` survives `theoFilter db cs` if and only if `c ∈ cs` and no conjecture in `cs`
with the same inequality relation has a strictly larger hypothesis set on `db`. -/
@[simp, grind =]
theorem mem_theoFilter_iff {db : Finset α}
    {cs : List (AffineConjecture α ι)} {c : AffineConjecture α ι} :
    c ∈ theoFilter db cs ↔ c ∈ cs ∧ ¬ IsTheoSubsumed db cs c := by
  rw [theoFilter_def]
  simp

/-- `theoFilter db cs` is a sublist of `cs`. -/
theorem theoFilter_sublist (db : Finset α)
    (cs : List (AffineConjecture α ι)) :
    List.Sublist (theoFilter db cs) cs := by
  rw [theoFilter_def]
  exact List.filter_sublist

/-- **Logical Soundness of the Theo Heuristic (`\label{subsec:filter}`, line 395)**: if two
conjectures `c` and `c'` share the same inequality relation (`c'.ineqRelation = c.ineqRelation`)
and every database object satisfying `c`'s hypothesis also satisfies `c'`'s hypothesis
(`c.hypothesisObjects db ⊆ c'.hypothesisObjects db`), then validity of the more general conjecture
`c'` on `db` implies validity of `c` on `db`. -/
theorem holdsOn_of_ineqRelation_eq_of_hypothesisObjects_subset {db : Finset α} {P : ι → α → ℝ}
    {c c' : AffineConjecture α ι} (hineq : c'.ineqRelation = c.ineqRelation)
    (hsub : c.hypothesisObjects db ⊆ c'.hypothesisObjects db) (hvalid : c'.HoldsOn db P) :
    c.HoldsOn db P := by
  rcases c with ⟨h, tgt, pred, dir, m, b⟩
  rcases c' with ⟨h', tgt', pred', dir', m', b'⟩
  simp only [AffineConjecture.ineqRelation_def, Prod.mk.injEq] at hineq
  rcases hineq with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [AffineConjecture.hypothesisObjects_def, AffineConjecture.hypothesisObjects_def] at hsub
  rw [AffineConjecture.holdsOn_iff] at hvalid ⊢
  cases dir'
  · rw [isBoundingOn_upper_iff] at hvalid ⊢
    intro x hx
    exact hvalid x (hsub hx)
  · rw [isBoundingOn_lower_iff] at hvalid ⊢
    intro x hx
    exact hvalid x (hsub hx)

/-- **Completeness of the Theo Heuristic (`\label{subsec:filter}`, lines 379–395)**: for every
conjecture `c ∈ cs`, there exists a retained conjecture `c' ∈ theoFilter db cs` with the same
inequality relation and at least as general a hypothesis set (`c.hypothesisObjects db ⊆
c'.hypothesisObjects db`), so Theo discards no logical coverage on `db`. -/
theorem exists_mem_theoFilter_of_mem {db : Finset α} {cs : List (AffineConjecture α ι)}
    {c : AffineConjecture α ι} (hc : c ∈ cs) :
    ∃ c' ∈ theoFilter db cs,
      c'.ineqRelation = c.ineqRelation ∧ c.hypothesisObjects db ⊆ c'.hypothesisObjects db := by
  classical
  let cand : Finset (AffineConjecture α ι) :=
    cs.toFinset.filter fun d ↦
      d.ineqRelation = c.ineqRelation ∧ c.hypothesisObjects db ⊆ d.hypothesisObjects db
  have hne : cand.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, rfl, subset_rfl⟩⟩
  obtain ⟨c', hc'mem, hmax⟩ :=
    Finset.exists_max_image cand (fun d ↦ (d.hypothesisObjects db).card) hne
  obtain ⟨hc'cs, hineq, hsub⟩ := Finset.mem_filter.mp hc'mem
  have hc'list : c' ∈ cs := List.mem_toFinset.mp hc'cs
  refine ⟨c', mem_theoFilter_iff.mpr ⟨hc'list, ?_⟩, hineq, hsub⟩
  intro hsub_c'
  obtain ⟨d, hdcs, hdineq, hssub⟩ := (isTheoSubsumed_iff db cs c').mp hsub_c'
  have hd_cand : d ∈ cand := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr hdcs, hdineq.trans hineq, hsub.trans hssub.subset⟩
  have hle : (d.hypothesisObjects db).card ≤ (c'.hypothesisObjects db).card := hmax d hd_cand
  have hlt : (c'.hypothesisObjects db).card < (d.hypothesisObjects db).card :=
    Finset.card_lt_card hssub
  omega

private lemma dalmatianStaticAux_sublist (db : Finset α) (P : ι → α → ℝ)
    (seen : Finset α) (cs : List (AffineConjecture α ι)) :
    List.Sublist (dalmatianStaticAux db P seen cs) cs := by
  classical
  induction cs generalizing seen with
  | nil => rw [dalmatianStaticAux_nil]
  | cons c rest ih =>
    rw [dalmatianStaticAux_cons]
    split_ifs
    · exact List.Sublist.cons _ (ih seen)
    · exact List.Sublist.cons_cons _ (ih (seen ∪ c.touchObjects db P))

/-- `dalmatianStaticFilter db P cs` is a sublist of `cs`. -/
theorem dalmatianStaticFilter_sublist (db : Finset α) (P : ι → α → ℝ)
    (cs : List (AffineConjecture α ι)) :
    List.Sublist (dalmatianStaticFilter db P cs) cs := by
  cases cs with
  | nil => rw [dalmatianStaticFilter_nil]
  | cons c₁ rest =>
    rw [dalmatianStaticFilter_cons]
    exact List.Sublist.cons_cons c₁ (dalmatianStaticAux_sublist db P _ rest)

/-- Every conjecture retained by `dalmatianStaticAux db P seen cs` contributes at least one new
equality-attaining object not already in `seen`. -/
theorem not_touchObjects_subset_of_mem_dalmatianStaticAux {db : Finset α}
    {P : ι → α → ℝ} {seen : Finset α} {cs : List (AffineConjecture α ι)}
    {c : AffineConjecture α ι} (hc : c ∈ dalmatianStaticAux db P seen cs) :
    ¬ (c.touchObjects db P ⊆ seen) := by
  classical
  induction cs generalizing seen with
  | nil => rw [dalmatianStaticAux_nil] at hc; cases hc
  | cons head rest ih =>
    rw [dalmatianStaticAux_cons] at hc
    split_ifs at hc with hsub
    · exact ih hc
    · rcases List.mem_cons.mp hc with rfl | hmem
      · exact hsub
      · intro hsub'
        exact ih hmem (hsub'.trans Finset.subset_union_left)

private lemma seen_union_unionTouchObjects_dalmatianStaticAux [DecidableEq α] (db : Finset α)
    (P : ι → α → ℝ) (seen : Finset α) (cs : List (AffineConjecture α ι)) :
    seen ∪ unionTouchObjects db P (dalmatianStaticAux db P seen cs) =
      seen ∪ unionTouchObjects db P cs := by
  induction cs generalizing seen with
  | nil => simp
  | cons c rest ih =>
    rw [dalmatianStaticAux_cons]
    split_ifs with hsub
    · rw [ih seen, unionTouchObjects_cons, ← Finset.union_assoc,
        Finset.union_eq_left.mpr hsub]
    · rw [unionTouchObjects_cons, ← Finset.union_assoc, ih (seen ∪ c.touchObjects db P),
        unionTouchObjects_cons, Finset.union_assoc]

/-- **Information-Preservation Theorem for Dalmatian-Static**:
filtering a list of conjectures with `dalmatianStaticFilter` preserves the exact union of all
equality-attaining objects across the list (no equality witness in the database is lost). -/
theorem union_touchObjects_dalmatianStaticFilter_eq (db : Finset α)
    (P : ι → α → ℝ) (cs : List (AffineConjecture α ι)) :
    unionTouchObjects db P (dalmatianStaticFilter db P cs) = unionTouchObjects db P cs := by
  classical
  cases cs with
  | nil => rw [dalmatianStaticFilter_nil]
  | cons c₁ rest =>
    rw [dalmatianStaticFilter_cons, unionTouchObjects_cons, unionTouchObjects_cons]
    exact seen_union_unionTouchObjects_dalmatianStaticAux db P (c₁.touchObjects db P) rest

/-- On a 2-conjecture list `[c₁, c₂]`, if every object attaining equality in `c₂` already attains
equality in `c₁` ($\mathcal{G}_2 \subseteq \mathcal{G}_1$), `dalmatianStaticFilter` drops `c₂`. -/
theorem dalmatianStaticFilter_pair_of_touchObjects_subset {db : Finset α}
    {P : ι → α → ℝ} {c₁ c₂ : AffineConjecture α ι}
    (hsub : c₂.touchObjects db P ⊆ c₁.touchObjects db P) :
    dalmatianStaticFilter db P [c₁, c₂] = [c₁] := by
  classical
  simp [hsub]

/-- On a 2-conjecture list `[c₁, c₂]`, if `c₂` attains equality on at least one object not
attaining equality in `c₁` ($\mathcal{G}_2 \not\subseteq \mathcal{G}_1$), `dalmatianStaticFilter`
retains both `[c₁, c₂]`. -/
theorem dalmatianStaticFilter_pair_of_not_touchObjects_subset {db : Finset α}
    {P : ι → α → ℝ} {c₁ c₂ : AffineConjecture α ι}
    (hnot : ¬ (c₂.touchObjects db P ⊆ c₁.touchObjects db P)) :
    dalmatianStaticFilter db P [c₁, c₂] = [c₁, c₂] := by
  classical
  simp [hnot]

/-- Every conjecture output by `txGraffitiFilter db P cs` comes from `cs` and is not subsumed by
any more general conjecture in `cs` with the same inequality relation. -/
theorem mem_txGraffitiFilter {db : Finset α} {P : ι → α → ℝ}
    {cs : List (AffineConjecture α ι)} {c : AffineConjecture α ι}
    (hc : c ∈ txGraffitiFilter db P cs) :
    c ∈ cs ∧ ¬ IsTheoSubsumed db cs c := by
  rw [txGraffitiFilter_def] at hc
  have hmem := (dalmatianStaticFilter_sublist db P _).mem hc
  obtain ⟨hsort, hnot⟩ := mem_theoFilter_iff.mp hmem
  refine ⟨mem_sortByTouchNumber.mp hsort, fun hsub ↦ ?_⟩
  obtain ⟨c', hc', hineq, hssub⟩ := (isTheoSubsumed_iff db cs c).mp hsub
  exact hnot ((isTheoSubsumed_iff ..).mpr ⟨c', mem_sortByTouchNumber.mpr hc', hineq, hssub⟩)

/-- The full TxGraffiti pipeline `txGraffitiFilter` preserves nonincreasing touch-number order
(Section 3.3, line 409). -/
theorem pairwise_touchCount_ge_txGraffitiFilter (db : Finset α) (P : ι → α → ℝ)
    (cs : List (AffineConjecture α ι)) :
    (txGraffitiFilter db P cs).Pairwise fun c₁ c₂ ↦
      c₂.touchCount db P ≤ c₁.touchCount db P := by
  rw [txGraffitiFilter_def]
  have hsub : List.Sublist
      (dalmatianStaticFilter db P (theoFilter db (sortByTouchNumber db P cs)))
      (sortByTouchNumber db P cs) :=
    (dalmatianStaticFilter_sublist db P _).trans (theoFilter_sublist db _)
  exact (pairwise_touchCount_ge_sortByTouchNumber db P cs).sublist hsub

end SortingAndFiltering

end Papers.arxiv_2407_02731

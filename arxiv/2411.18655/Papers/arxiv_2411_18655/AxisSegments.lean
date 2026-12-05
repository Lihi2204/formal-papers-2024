module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Agarwal, Sayan Bandyapadhyay,
   "Extraction Theorems With Small Extraction Numbers", arXiv:2411.18655,
   https://arxiv.org/abs/2411.18655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_18655.Intervals

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extraction Theorem for Axis-Parallel Segments in 2D

This module formalizes Section 3.2 (`\label{2Dseg}`, `main.tex:243-270`) of Arjun Agarwal and
Sayan Bandyapadhyay, *Extraction Theorems With Small Extraction Numbers* (`arXiv:2411.18655`).

## Main definitions

* `Papers.arxiv_2411_18655.AxisSegment`: non-degenerate horizontal or vertical closed segment in
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2411_18655.kBoxSegments` and `kBoxPoints`: the $k$-diagonal arrangement of
  $k$ $k$-boxes ($4k^2$ axis-parallel segments) demonstrating tightness of the extraction number `4`
  (`main.tex:267-269`, reproducing the Coaduro et al. construction).

## Main results

* `Papers.arxiv_2411_18655.axisSegments_proper_four_coloring`: Lemma 2 (`\label{lem:2Dseg}`,
  `main.tex:245-247`) — every finite set of axis-parallel segments admits a proper 4-coloring.
* `Papers.arxiv_2411_18655.kBox_indep_card_le`: elementary combinatorial bound
  $|I| \le k^2 + 3k = m/4 + (3/2)\sqrt{m}$ on any independent set in the $k$-box arrangement.
* `Papers.arxiv_2411_18655.extraction_theorem_axisSegments`: Theorem (`main.tex:253-255`) —
  axis-parallel segments admit an extraction number of `4`, and no $\alpha < 4$ suffices.
-/

public section

namespace Papers.arxiv_2411_18655

open scoped BigOperators

/-- Helper constructor for points in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- First coordinate of `pt2 x y`. -/
@[simp]
lemma pt2_zero (x y : ℝ) : pt2 x y 0 = x := by
  simp [pt2]

/-- Second coordinate of `pt2 x y`. -/
@[simp]
lemma pt2_one (x y : ℝ) : pt2 x y 1 = y := by
  simp [pt2]

/-- A closed non-degenerate axis-parallel segment in the plane $\mathbb{R}^2$. -/
inductive AxisSegment where
  /-- Horizontal segment `[a, b] × {y}` with `a < b`. -/
  | horizontal (y a b : ℝ) (hab : a < b) : AxisSegment
  /-- Vertical segment `{x} × [a, b]` with `a < b`. -/
  | vertical (x a b : ℝ) (hab : a < b) : AxisSegment

/-- Underlying subset of `EuclideanSpace ℝ (Fin 2)` for an axis-parallel segment. -/
def AxisSegment.toSet : AxisSegment → Set (EuclideanSpace ℝ (Fin 2))
  | .horizontal y a b _ => { p | p 1 = y ∧ a ≤ p 0 ∧ p 0 ≤ b }
  | .vertical x a b _ => { p | p 0 = x ∧ a ≤ p 1 ∧ p 1 ≤ b }

/-- Membership in a horizontal segment. -/
@[simp]
lemma AxisSegment.mem_horizontal_iff {y a b : ℝ} {hab : a < b} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (AxisSegment.horizontal y a b hab).toSet ↔ p 1 = y ∧ a ≤ p 0 ∧ p 0 ≤ b :=
  Iff.rfl

/-- Membership in a vertical segment. -/
@[simp]
lemma AxisSegment.mem_vertical_iff {x a b : ℝ} {hab : a < b} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (AxisSegment.vertical x a b hab).toSet ↔ p 0 = x ∧ a ≤ p 1 ∧ p 1 ≤ b :=
  Iff.rfl

/-- **Lemma 2 (`\label{lem:2Dseg}`, `main.tex:245-247`)**: every finite set `𝒟` of axis-parallel
segments admits a proper 4-coloring of its induced geometric hypergraph $H(\mathcal{D})$. -/
theorem axisSegments_proper_four_coloring (𝒟 : Finset AxisSegment) :
    ∃ φ : AxisSegment → Fin 4,
      (inducedHypergraph 𝒟 AxisSegment.toSet).IsProperColoring φ := by
  classical
  let horizFiber : ℝ → Finset ClosedInterval := fun y ↦
    𝒟.biUnion fun s ↦
      match s with
      | .horizontal y' a b hab => if y' = y then {⟨a, b, hab⟩} else ∅
      | .vertical _ _ _ _ => ∅
  let vertFiber : ℝ → Finset ClosedInterval := fun x ↦
    𝒟.biUnion fun s ↦
      match s with
      | .horizontal _ _ _ _ => ∅
      | .vertical x' a b hab => if x' = x then {⟨a, b, hab⟩} else ∅
  have hmem_horiz : ∀ {y a b : ℝ} {hab : a < b},
      ⟨a, b, hab⟩ ∈ horizFiber y ↔ AxisSegment.horizontal y a b hab ∈ 𝒟 := by
    intro y a b hab
    simp only [horizFiber, Finset.mem_biUnion]
    constructor
    · rintro ⟨s, hs, hmem⟩
      cases s with
      | horizontal y' a' b' hab' =>
        by_cases hy : y' = y
        · simp only [hy, ↓reduceIte, Finset.mem_singleton] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          subst hy
          exact hs
        · simp only [hy, ↓reduceIte, Finset.notMem_empty] at hmem
      | vertical _ _ _ _ => simp at hmem
    · intro hs
      exact ⟨AxisSegment.horizontal y a b hab, hs, by simp⟩
  have hmem_vert : ∀ {x a b : ℝ} {hab : a < b},
      ⟨a, b, hab⟩ ∈ vertFiber x ↔ AxisSegment.vertical x a b hab ∈ 𝒟 := by
    intro x a b hab
    simp only [vertFiber, Finset.mem_biUnion]
    constructor
    · rintro ⟨s, hs, hmem⟩
      cases s with
      | horizontal _ _ _ _ => simp at hmem
      | vertical x' a' b' hab' =>
        by_cases hx : x' = x
        · simp only [hx, ↓reduceIte, Finset.mem_singleton] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          subst hx
          exact hs
        · simp only [hx, ↓reduceIte, Finset.notMem_empty] at hmem
    · intro hs
      exact ⟨AxisSegment.vertical x a b hab, hs, by simp⟩
  let φH : ℝ → ClosedInterval → Fin 2 :=
    fun y ↦ (intervals_proper_two_coloring (horizFiber y)).choose
  have hφH : ∀ y,
      (inducedHypergraph (horizFiber y) ClosedInterval.toSet).IsProperColoring (φH y) :=
    fun y ↦ (intervals_proper_two_coloring (horizFiber y)).choose_spec
  let φV : ℝ → ClosedInterval → Fin 2 :=
    fun x ↦ (intervals_proper_two_coloring (vertFiber x)).choose
  have hφV : ∀ x,
      (inducedHypergraph (vertFiber x) ClosedInterval.toSet).IsProperColoring (φV x) :=
    fun x ↦ (intervals_proper_two_coloring (vertFiber x)).choose_spec
  let φ : AxisSegment → Fin 4 := fun s ↦
    match s with
    | .horizontal y a b hab => ⟨(φH y ⟨a, b, hab⟩).val, by omega⟩
    | .vertical x a b hab => ⟨(φV x ⟨a, b, hab⟩).val + 2, by omega⟩
  refine ⟨φ, (isProperColoring_inducedHypergraph_iff 𝒟 AxisSegment.toSet φ).mpr ?_⟩
  intro p s₁ hs₁ s₂ hs₂ hne hp₁ hp₂
  cases s₁ with
  | horizontal y₁ a₁ b₁ hab₁ =>
    cases s₂ with
    | horizontal y₂ a₂ b₂ hab₂ =>
      rcases hp₁ with ⟨hy₁, ha₁, hb₁⟩
      rcases hp₂ with ⟨hy₂, ha₂, hb₂⟩
      have hy_eq : y₁ = y₂ := hy₁.symm.trans hy₂
      subst hy_eq
      have hne_I : (⟨a₁, b₁, hab₁⟩ : ClosedInterval) ≠ ⟨a₂, b₂, hab₂⟩ := by
        intro heq
        apply hne
        have ha : a₁ = a₂ := congrArg ClosedInterval.a heq
        have hb : b₁ = b₂ := congrArg ClosedInterval.b heq
        subst ha; subst hb; rfl
      have hprop := (isProperColoring_inducedHypergraph_iff (horizFiber y₁)
        ClosedInterval.toSet (φH y₁)).mp (hφH y₁) (p 0)
        ⟨a₁, b₁, hab₁⟩ (hmem_horiz.mpr hs₁)
        ⟨a₂, b₂, hab₂⟩ (hmem_horiz.mpr hs₂) hne_I
        (ClosedInterval.mem_toSet_iff.mpr ⟨ha₁, hb₁⟩)
        (ClosedInterval.mem_toSet_iff.mpr ⟨ha₂, hb₂⟩)
      rcases hprop with ⟨I, hI, J, hJ, hpI, hpJ, hcol_ne⟩
      have hpI' := ClosedInterval.mem_toSet_iff.mp hpI
      have hpJ' := ClosedInterval.mem_toSet_iff.mp hpJ
      refine ⟨AxisSegment.horizontal y₁ I.a I.b I.hab, hmem_horiz.mp hI,
        AxisSegment.horizontal y₁ J.a J.b J.hab, hmem_horiz.mp hJ,
        ⟨hy₁, hpI'.1, hpI'.2⟩, ⟨hy₁, hpJ'.1, hpJ'.2⟩, ?_⟩
      intro heq
      apply hcol_ne
      cases I; cases J
      exact Fin.ext (by simpa [φ] using congrArg Fin.val heq)
    | vertical x₂ a₂ b₂ hab₂ =>
      refine ⟨AxisSegment.horizontal y₁ a₁ b₁ hab₁, hs₁,
        AxisSegment.vertical x₂ a₂ b₂ hab₂, hs₂, hp₁, hp₂, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [φ] at hval
      omega
  | vertical x₁ a₁ b₁ hab₁ =>
    cases s₂ with
    | horizontal y₂ a₂ b₂ hab₂ =>
      refine ⟨AxisSegment.vertical x₁ a₁ b₁ hab₁, hs₁,
        AxisSegment.horizontal y₂ a₂ b₂ hab₂, hs₂, hp₁, hp₂, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [φ] at hval
      omega
    | vertical x₂ a₂ b₂ hab₂ =>
      rcases hp₁ with ⟨hx₁, ha₁, hb₁⟩
      rcases hp₂ with ⟨hx₂, ha₂, hb₂⟩
      have hx_eq : x₁ = x₂ := hx₁.symm.trans hx₂
      subst hx_eq
      have hne_I : (⟨a₁, b₁, hab₁⟩ : ClosedInterval) ≠ ⟨a₂, b₂, hab₂⟩ := by
        intro heq
        apply hne
        have ha : a₁ = a₂ := congrArg ClosedInterval.a heq
        have hb : b₁ = b₂ := congrArg ClosedInterval.b heq
        subst ha; subst hb; rfl
      have hprop := (isProperColoring_inducedHypergraph_iff (vertFiber x₁)
        ClosedInterval.toSet (φV x₁)).mp (hφV x₁) (p 1)
        ⟨a₁, b₁, hab₁⟩ (hmem_vert.mpr hs₁)
        ⟨a₂, b₂, hab₂⟩ (hmem_vert.mpr hs₂) hne_I
        (ClosedInterval.mem_toSet_iff.mpr ⟨ha₁, hb₁⟩)
        (ClosedInterval.mem_toSet_iff.mpr ⟨ha₂, hb₂⟩)
      rcases hprop with ⟨I, hI, J, hJ, hpI, hpJ, hcol_ne⟩
      have hpI' := ClosedInterval.mem_toSet_iff.mp hpI
      have hpJ' := ClosedInterval.mem_toSet_iff.mp hpJ
      refine ⟨AxisSegment.vertical x₁ I.a I.b I.hab, hmem_vert.mp hI,
        AxisSegment.vertical x₁ J.a J.b J.hab, hmem_vert.mp hJ,
        ⟨hx₁, hpI'.1, hpI'.2⟩, ⟨hx₁, hpJ'.1, hpJ'.2⟩, ?_⟩
      intro heq
      apply hcol_ne
      cases I; cases J
      have hval := congrArg Fin.val heq
      dsimp only [φ] at hval
      exact Fin.ext (by omega)

/-- Upper bound for axis-parallel segments (`main.tex:253, 257`): axis-parallel segments admit an
extraction number of `4`. -/
theorem hasExtractionNumber_axisSegments : HasExtractionNumber AxisSegment.toSet 4 := by
  simpa using hasExtractionNumber_of_proper_coloring (κ := 4) (by decide)
    axisSegments_proper_four_coloring

/-! ### Reusable combinatorial bound for the diagonal `k`-box lower bound -/

/-- Elementary combinatorial core of the Coaduro et al. diagonal $k$-box bound (`main.tex:267-269`
and `main.tex:326`): if four subsets `A_L, A_R, A_D, A_U` of `Fin k × Fin k` satisfy the
six non-intersection constraints of the $4k^2$-element $k$-box arrangement, then their total
cardinality is at most $k^2 + 3k$. -/
theorem kBox_indep_card_le {k : ℕ} (A_L A_R A_D A_U : Finset (Fin k × Fin k))
    (hLR : Disjoint A_L A_R)
    (hDU : Disjoint A_D A_U)
    (hLD : ∀ i r s, (i, r) ∈ A_L → (i, s) ∈ A_D → r < s)
    (hRU : ∀ i r s, (i, r) ∈ A_R → (i, s) ∈ A_U → s ≤ r)
    (hLU : ∀ i r j s, (i, r) ∈ A_L → (j, s) ∈ A_U → i ≤ j)
    (hRD : ∀ i r j s, (i, r) ∈ A_R → (j, s) ∈ A_D → j ≤ i) :
    A_L.card + A_R.card + A_D.card + A_U.card ≤ k * k + 3 * k := by
  classical
  let slice (A : Finset (Fin k × Fin k)) (i : Fin k) : Finset (Fin k) :=
    Finset.univ.filter (fun r ↦ (i, r) ∈ A)
  have hsum_slice : ∀ A : Finset (Fin k × Fin k), ∑ i : Fin k, (slice A i).card = A.card := by
    intro A
    have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin k)))
      (t := fun i ↦ (slice A i).image (fun r ↦ (i, r)))
      (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hpi hpj ↦ by
        rcases Finset.mem_image.mp hpi with ⟨r, _, rfl⟩
        rcases Finset.mem_image.mp hpj with ⟨s, _, heq⟩
        exact hij (congrArg Prod.fst heq).symm)
    have hunion : Finset.univ.biUnion (fun i ↦ (slice A i).image (fun r ↦ (i, r))) = A := by
      ext ⟨i, r⟩
      simp [slice]
    rw [hunion] at hcard
    rw [hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Finset.card_image_of_injective _ (fun r s h ↦ congrArg Prod.snd h)).symm
  let t1 : ℕ :=
    if h : (Finset.univ.filter (fun i : Fin k ↦ (slice A_L i).Nonempty)).Nonempty then
      ((Finset.univ.filter (fun i : Fin k ↦ (slice A_L i).Nonempty)).image Fin.val).max'
        (h.image _)
    else 0
  let t2 : ℕ :=
    if h : (Finset.univ.filter (fun i : Fin k ↦ (slice A_D i).Nonempty)).Nonempty then
      ((Finset.univ.filter (fun i : Fin k ↦ (slice A_D i).Nonempty)).image Fin.val).max'
        (h.image _)
    else 0
  have hL_zero_of_gt : ∀ i : Fin k, t1 < i.val → (slice A_L i).card = 0 := by
    intro i hi
    by_contra hne
    have hne' : (slice A_L i).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hf : (Finset.univ.filter (fun j : Fin k ↦ (slice A_L j).Nonempty)).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩⟩
    have hle : i.val ≤ t1 := by
      dsimp only [t1]
      simp only [hf, ↓reduceDIte]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem Fin.val
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩))
    omega
  have hU_zero_of_lt : ∀ i : Fin k, i.val < t1 → (slice A_U i).card = 0 := by
    intro i hi
    by_contra hne
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨s, hs⟩
    have hsU : (i, s) ∈ A_U := (Finset.mem_filter.mp hs).2
    by_cases hf : (Finset.univ.filter (fun j : Fin k ↦ (slice A_L j).Nonempty)).Nonempty
    · have ht1_mem : t1 ∈
          (Finset.univ.filter (fun j : Fin k ↦ (slice A_L j).Nonempty)).image Fin.val := by
        dsimp only [t1]
        simp only [hf, ↓reduceDIte]
        exact Finset.max'_mem _ _
      rcases Finset.mem_image.mp ht1_mem with ⟨j, hj, hj_val⟩
      rcases (Finset.mem_filter.mp hj).2 with ⟨r, hr⟩
      have hrL : (j, r) ∈ A_L := (Finset.mem_filter.mp hr).2
      have hjle : j ≤ i := hLU j r i s hrL hsU
      have : j.val ≤ i.val := hjle
      omega
    · dsimp only [t1] at hi
      simp only [hf, ↓reduceDIte] at hi
      omega
  have hD_zero_of_gt : ∀ i : Fin k, t2 < i.val → (slice A_D i).card = 0 := by
    intro i hi
    by_contra hne
    have hne' : (slice A_D i).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hf : (Finset.univ.filter (fun j : Fin k ↦ (slice A_D j).Nonempty)).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩⟩
    have hle : i.val ≤ t2 := by
      dsimp only [t2]
      simp only [hf, ↓reduceDIte]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem Fin.val
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩))
    omega
  have hR_zero_of_lt : ∀ i : Fin k, i.val < t2 → (slice A_R i).card = 0 := by
    intro i hi
    by_contra hne
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨r, hr⟩
    have hrR : (i, r) ∈ A_R := (Finset.mem_filter.mp hr).2
    by_cases hf : (Finset.univ.filter (fun j : Fin k ↦ (slice A_D j).Nonempty)).Nonempty
    · have ht2_mem : t2 ∈
          (Finset.univ.filter (fun j : Fin k ↦ (slice A_D j).Nonempty)).image Fin.val := by
        dsimp only [t2]
        simp only [hf, ↓reduceDIte]
        exact Finset.max'_mem _ _
      rcases Finset.mem_image.mp ht2_mem with ⟨j, hj, hj_val⟩
      rcases (Finset.mem_filter.mp hj).2 with ⟨s, hs⟩
      have hsD : (j, s) ∈ A_D := (Finset.mem_filter.mp hs).2
      have hjle : j ≤ i := hRD i r j s hrR hsD
      have : j.val ≤ i.val := hjle
      omega
    · dsimp only [t2] at hi
      simp only [hf, ↓reduceDIte] at hi
      omega
  have hLR_slice : ∀ i : Fin k, (slice A_L i).card + (slice A_R i).card ≤ k := by
    intro i
    have hdisj : Disjoint (slice A_L i) (slice A_R i) :=
      Finset.disjoint_left.mpr fun r hrL hrR ↦
        Finset.disjoint_left.mp hLR (Finset.mem_filter.mp hrL).2 (Finset.mem_filter.mp hrR).2
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (slice A_L i ∪ slice A_R i)
  have hDU_slice : ∀ i : Fin k, (slice A_D i).card + (slice A_U i).card ≤ k := by
    intro i
    have hdisj : Disjoint (slice A_D i) (slice A_U i) :=
      Finset.disjoint_left.mpr fun r hrD hrU ↦
        Finset.disjoint_left.mp hDU (Finset.mem_filter.mp hrD).2 (Finset.mem_filter.mp hrU).2
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (slice A_D i ∪ slice A_U i)
  have hLD_slice : ∀ i : Fin k, (slice A_L i).card + (slice A_D i).card ≤ k := by
    intro i
    have hdisj : Disjoint (slice A_L i) (slice A_D i) :=
      Finset.disjoint_left.mpr fun r hrL hrD ↦
        lt_irrefl r (hLD i r r (Finset.mem_filter.mp hrL).2 (Finset.mem_filter.mp hrD).2)
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (slice A_L i ∪ slice A_D i)
  have hRU_slice : ∀ i : Fin k, (slice A_R i).card + (slice A_U i).card ≤ k + 1 := by
    intro i
    have hinter_le : (slice A_R i ∩ slice A_U i).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun r hr s hs ↦ ?_
      have hrR := (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2
      have hrU := (Finset.mem_filter.mp (Finset.mem_inter.mp hr).2).2
      have hsR := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).1).2
      have hsU := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
      exact le_antisymm (hRU i s r hsR hrU) (hRU i r s hrR hsU)
    have hunion_le : (slice A_R i ∪ slice A_U i).card ≤ k := by
      simpa using Finset.card_le_univ (slice A_R i ∪ slice A_U i)
    have hcu := Finset.card_union_add_card_inter (slice A_R i) (slice A_U i)
    omega
  have hrow_bound : ∀ i : Fin k,
      (slice A_L i).card + (slice A_R i).card + (slice A_D i).card + (slice A_U i).card ≤
        (k + 1) + (if i.val = t1 then k else 0) + (if i.val = t2 then k else 0) := by
    intro i
    have hLRi := hLR_slice i
    have hDUi := hDU_slice i
    by_cases h1 : i.val = t1
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : i.val = t2
      · simp only [h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]
        rcases lt_or_gt_of_ne h1 with hlt1 | hgt1 <;>
        rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
        · have hU := hU_zero_of_lt i hlt1
          have hR := hR_zero_of_lt i hlt2
          have hLD' := hLD_slice i
          omega
        · have hU := hU_zero_of_lt i hlt1
          have hD := hD_zero_of_gt i hgt2
          omega
        · have hL := hL_zero_of_gt i hgt1
          have hR := hR_zero_of_lt i hlt2
          omega
        · have hL := hL_zero_of_gt i hgt1
          have hD := hD_zero_of_gt i hgt2
          have hRU' := hRU_slice i
          omega
  have hsum_t : ∀ t : ℕ, ∑ i : Fin k, (if i.val = t then k else 0) ≤ k := by
    intro t
    by_cases ht : t < k
    · have hsingle : ∑ i : Fin k, (if i.val = t then k else 0) = k := by
        rw [Finset.sum_eq_single ⟨t, ht⟩]
        · simp
        · intro j _ hj
          have : j.val ≠ t := fun h ↦ hj (Fin.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      omega
    · have hzero : ∑ i : Fin k, (if i.val = t then k else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have : j.val ≠ t := by omega
        simp [this]
      omega
  have htotal :
      ∑ i : Fin k, ((slice A_L i).card + (slice A_R i).card +
        (slice A_D i).card + (slice A_U i).card) ≤
      ∑ i : Fin k, ((k + 1) + (if i.val = t1 then k else 0) + (if i.val = t2 then k else 0)) :=
    Finset.sum_le_sum fun i _ ↦ hrow_bound i
  have hlhs :
      ∑ i : Fin k, ((slice A_L i).card + (slice A_R i).card +
        (slice A_D i).card + (slice A_U i).card) =
      A_L.card + A_R.card + A_D.card + A_U.card := by
    simp only [Finset.sum_add_distrib, hsum_slice]
  have hrhs :
      ∑ i : Fin k, ((k + 1) + (if i.val = t1 then k else 0) + (if i.val = t2 then k else 0)) ≤
      k * (k + 1) + k + k := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have ht1 := hsum_t t1
    have ht2 := hsum_t t2
    linarith
  rw [hlhs] at htotal
  nlinarith

/-! ### Explicit `k`-box segment configuration and tightness of `4` -/

/-- Grid `x`-coordinate of cross `(i, r)` in the $k$-diagonal arrangement of $k$-boxes. -/
def kBoxX (k : ℕ) (i r : Fin k) : ℝ :=
  ((i.val * k + r.val : ℕ) : ℝ)

/-- Grid `y`-coordinate of cross `(i, r)` in the $k$-diagonal arrangement of $k$-boxes. -/
def kBoxY (k : ℕ) (i r : Fin k) : ℝ :=
  ((i.val * k + (k - 1 - r.val) : ℕ) : ℝ)

/-- Explicit formula for `kBoxX`. -/
lemma kBoxX_eq (k : ℕ) (i r : Fin k) : kBoxX k i r = ((i.val * k + r.val : ℕ) : ℝ) := by rfl

/-- Explicit formula for `kBoxY`. -/
lemma kBoxY_eq (k : ℕ) (i r : Fin k) :
    kBoxY k i r = ((i.val * k + (k - 1 - r.val) : ℕ) : ℝ) := by rfl

private lemma kBoxX_lt_sq {k : ℕ} (i r : Fin k) : kBoxX k i r < ((k * k : ℕ) : ℝ) := by
  dsimp only [kBoxX]
  exact_mod_cast (show i.val * k + r.val < k * k by
    have hi : i.val + 1 ≤ k := i.isLt
    have hr : r.val < k := r.isLt
    nlinarith)

private lemma kBoxY_lt_sq {k : ℕ} (i r : Fin k) : kBoxY k i r < ((k * k : ℕ) : ℝ) := by
  dsimp only [kBoxY]
  exact_mod_cast (show i.val * k + (k - 1 - r.val) < k * k by
    have hi : i.val + 1 ≤ k := i.isLt
    have hr : k - 1 - r.val < k := by omega
    nlinarith)

private lemma kBoxX_add_third_lt_sq {k : ℕ} (i r : Fin k) :
    kBoxX k i r + 1 / 3 < ((k * k : ℕ) : ℝ) := by
  have h : i.val * k + r.val + 1 ≤ k * k := by
    have hi : i.val + 1 ≤ k := i.isLt
    have hr : r.val < k := r.isLt
    nlinarith
  have hr : ((i.val * k + r.val : ℕ) : ℝ) + 1 ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h
  dsimp only [kBoxX]
  linarith

private lemma kBoxY_add_third_lt_sq {k : ℕ} (i r : Fin k) :
    kBoxY k i r + 1 / 3 < ((k * k : ℕ) : ℝ) := by
  have h : i.val * k + (k - 1 - r.val) + 1 ≤ k * k := by
    have hi : i.val + 1 ≤ k := i.isLt
    have hr : k - 1 - r.val < k := by omega
    nlinarith
  have hr : ((i.val * k + (k - 1 - r.val) : ℕ) : ℝ) + 1 ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h
  dsimp only [kBoxY]
  linarith

/-- Nonnegativity of `kBoxX`. -/
lemma kBoxX_nonneg {k : ℕ} (i r : Fin k) : 0 ≤ kBoxX k i r :=
  Nat.cast_nonneg _

/-- Nonnegativity of `kBoxY`. -/
lemma kBoxY_nonneg {k : ℕ} (i r : Fin k) : 0 ≤ kBoxY k i r :=
  Nat.cast_nonneg _

/-- Injectivity of `kBoxX` on `Fin k × Fin k`. -/
lemma kBoxX_injective (k : ℕ) : Function.Injective (fun p : Fin k × Fin k ↦ kBoxX k p.1 p.2) := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
  dsimp only [kBoxX] at h
  have hnat : i₁.val * k + r₁.val = i₂.val * k + r₂.val := by exact_mod_cast h
  have hi : i₁.val = i₂.val := by
    have h1 := r₁.isLt; have h2 := r₂.isLt
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hr : r₁.val = r₂.val := by nlinarith
  exact Prod.ext (Fin.ext hi) (Fin.ext hr)

/-- Injectivity of `kBoxY` on `Fin k × Fin k`. -/
lemma kBoxY_injective (k : ℕ) : Function.Injective (fun p : Fin k × Fin k ↦ kBoxY k p.1 p.2) := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
  dsimp only [kBoxY] at h
  have hnat : i₁.val * k + (k - 1 - r₁.val) = i₂.val * k + (k - 1 - r₂.val) := by exact_mod_cast h
  have h1 : k - 1 - r₁.val < k := by omega
  have h2 : k - 1 - r₂.val < k := by omega
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hr : r₁.val = r₂.val := by
    rw [hi] at hnat
    have hr1 := r₁.isLt; have hr2 := r₂.isLt
    omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hr)

/-- The $4k^2$ axis-parallel segments indexed by `(dir, (i, r)) : Fin 4 × (Fin k × Fin k)`
(`0` = left, `1` = right, `2` = down, `3` = up). -/
noncomputable def kBoxSeg (k : ℕ) : Fin 4 × (Fin k × Fin k) → AxisSegment
  | (0, (i, r)) => AxisSegment.horizontal (kBoxY k i r) (-1) (kBoxX k i r + 1 / 3)
      (by linarith [kBoxX_nonneg i r])
  | (1, (i, r)) => AxisSegment.horizontal (kBoxY k i r) (kBoxX k i r + 1 / 3) ((k * k : ℕ) : ℝ)
      (kBoxX_add_third_lt_sq i r)
  | (2, (i, r)) => AxisSegment.vertical (kBoxX k i r) (-1) (kBoxY k i r + 1 / 3)
      (by linarith [kBoxY_nonneg i r])
  | (3, (i, r)) => AxisSegment.vertical (kBoxX k i r) (kBoxY k i r + 1 / 3) ((k * k : ℕ) : ℝ)
      (kBoxY_add_third_lt_sq i r)

private def AxisSegment.isHorizontal : AxisSegment → Bool
  | .horizontal _ _ _ _ => true
  | .vertical _ _ _ _ => false

/-- Injectivity of `kBoxSeg k`. -/
lemma kBoxSeg_injective (k : ℕ) : Function.Injective (kBoxSeg k) := by
  rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ heq
  fin_cases d₁ <;> fin_cases d₂ <;> simp only [kBoxSeg] at heq
  · injection heq with hy
    exact Prod.ext rfl (kBoxY_injective k hy)
  · injection heq with _ ha
    linarith [kBoxX_nonneg p₂.1 p₂.2]
  · exact absurd (congrArg AxisSegment.isHorizontal heq) (by simp [AxisSegment.isHorizontal])
  · exact absurd (congrArg AxisSegment.isHorizontal heq) (by simp [AxisSegment.isHorizontal])
  · injection heq with _ ha
    linarith [kBoxX_nonneg p₁.1 p₁.2]
  · injection heq with hy
    exact Prod.ext rfl (kBoxY_injective k hy)
  · exact absurd (congrArg AxisSegment.isHorizontal heq) (by simp [AxisSegment.isHorizontal])
  · exact absurd (congrArg AxisSegment.isHorizontal heq) (by simp [AxisSegment.isHorizontal])
  · exact absurd (congrArg AxisSegment.isHorizontal heq) (by simp [AxisSegment.isHorizontal])
  · exact absurd (congrArg AxisSegment.isHorizontal heq) (by simp [AxisSegment.isHorizontal])
  · injection heq with hx
    exact Prod.ext rfl (kBoxX_injective k hx)
  · injection heq with _ ha
    linarith [kBoxY_nonneg p₂.1 p₂.2]
  · exact absurd (congrArg AxisSegment.isHorizontal heq) (by simp [AxisSegment.isHorizontal])
  · exact absurd (congrArg AxisSegment.isHorizontal heq) (by simp [AxisSegment.isHorizontal])
  · injection heq with _ ha
    linarith [kBoxY_nonneg p₁.1 p₁.2]
  · injection heq with hx
    exact Prod.ext rfl (kBoxX_injective k hx)

/-- The finite family of $4k^2$ axis-parallel segments in the $k$-box configuration. -/
noncomputable def kBoxSegments (k : ℕ) : Finset AxisSegment := by
  classical
  exact Finset.univ.image (kBoxSeg k)

/-- The finite set of intersection points of the $k$-box configuration. -/
noncomputable def kBoxPoints (k : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact
    (Finset.univ.image fun p : Fin k × Fin k ↦ pt2 (kBoxX k p.1 p.2 + 1 / 3) (kBoxY k p.1 p.2)) ∪
    (Finset.univ.image fun p : Fin k × Fin k ↦ pt2 (kBoxX k p.1 p.2) (kBoxY k p.1 p.2 + 1 / 3)) ∪
    (Finset.univ.image fun q : (Fin k × Fin k) × (Fin k × Fin k) ↦
      pt2 (kBoxX k q.2.1 q.2.2) (kBoxY k q.1.1 q.1.2))

/-- Membership characterization for `kBoxSegments k`. -/
lemma mem_kBoxSegments_iff {k : ℕ} {s : AxisSegment} :
    s ∈ kBoxSegments k ↔ ∃ idx : Fin 4 × (Fin k × Fin k), kBoxSeg k idx = s := by
  classical
  simp [kBoxSegments]

/-- Horizontal split points belong to `kBoxPoints k`. -/
lemma mem_kBoxPoints_hsplit {k : ℕ} (i r : Fin k) :
    pt2 (kBoxX k i r + 1 / 3) (kBoxY k i r) ∈ kBoxPoints k := by
  classical
  simp only [kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl ⟨(i, r), rfl⟩)

/-- Vertical split points belong to `kBoxPoints k`. -/
lemma mem_kBoxPoints_vsplit {k : ℕ} (i r : Fin k) :
    pt2 (kBoxX k i r) (kBoxY k i r + 1 / 3) ∈ kBoxPoints k := by
  classical
  simp only [kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨(i, r), rfl⟩)

/-- Grid crossing points belong to `kBoxPoints k`. -/
lemma mem_kBoxPoints_grid {k : ℕ} (i r j s : Fin k) :
    pt2 (kBoxX k j s) (kBoxY k i r) ∈ kBoxPoints k := by
  classical
  simp only [kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨((i, r), (j, s)), rfl⟩

/-- Every segment in `kBoxSeg k` is non-degenerate and satisfies explicit coordinate bounds. -/
lemma kBoxSeg_mem_toSet_imp {k : ℕ} {idx : Fin 4 × (Fin k × Fin k)}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ (kBoxSeg k idx).toSet) :
    match idx with
    | (0, (i, r)) => p 1 = kBoxY k i r ∧ p 0 ≤ kBoxX k i r + 1 / 3
    | (1, (i, r)) => p 1 = kBoxY k i r ∧ kBoxX k i r + 1 / 3 ≤ p 0
    | (2, (i, r)) => p 0 = kBoxX k i r ∧ p 1 ≤ kBoxY k i r + 1 / 3
    | (3, (i, r)) => p 0 = kBoxX k i r ∧ kBoxY k i r + 1 / 3 ≤ p 1 := by
  rcases idx with ⟨d, ⟨i, r⟩⟩
  fin_cases d
  · exact ⟨hp.1, hp.2.2⟩
  · exact ⟨hp.1, hp.2.1⟩
  · exact ⟨hp.1, hp.2.2⟩
  · exact ⟨hp.1, hp.2.1⟩

/-- Cardinality of `kBoxSegments k` is $4k^2$. -/
lemma card_kBoxSegments (k : ℕ) : (kBoxSegments k).card = 4 * (k * k) := by
  classical
  dsimp only [kBoxSegments]
  rw [Finset.card_image_of_injective _ (kBoxSeg_injective k)]
  simp [Fintype.card_prod]

/-- Every point of `kBoxPoints k` is covered by at least two distinct segments of
`kBoxSegments k`. -/
theorem kBoxSegments_coveredAtLeastTwice (k : ℕ) :
    CoveredAtLeastTwice (kBoxSegments k) AxisSegment.toSet (kBoxPoints k : Set _) := by
  classical
  rw [coveredAtLeastTwice_iff]
  intro p hp
  simp only [Finset.mem_coe, kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and] at hp
  rcases hp with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨⟨⟨i, r⟩, ⟨j, s⟩⟩, rfl⟩
  · refine ⟨kBoxSeg k (0, (i, r)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      kBoxSeg k (1, (i, r)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (kBoxSeg_injective k).ne (by simp), ?_, ?_⟩
    · simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, pt2_zero, pt2_one, true_and]
      exact ⟨by linarith [kBoxX_nonneg i r], le_rfl⟩
    · simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, pt2_zero, pt2_one, true_and]
      exact ⟨le_rfl, le_of_lt (kBoxX_add_third_lt_sq i r)⟩
  · refine ⟨kBoxSeg k (2, (i, r)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      kBoxSeg k (3, (i, r)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (kBoxSeg_injective k).ne (by simp), ?_, ?_⟩
    · simp only [kBoxSeg, AxisSegment.mem_vertical_iff, pt2_zero, pt2_one, true_and]
      exact ⟨by linarith [kBoxY_nonneg i r], le_rfl⟩
    · simp only [kBoxSeg, AxisSegment.mem_vertical_iff, pt2_zero, pt2_one, true_and]
      exact ⟨le_rfl, le_of_lt (kBoxY_add_third_lt_sq i r)⟩
  · by_cases hx : kBoxX k j s ≤ kBoxX k i r <;> by_cases hy : kBoxY k i r ≤ kBoxY k j s
    · refine ⟨kBoxSeg k (0, (i, r)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        kBoxSeg k (2, (j, s)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (kBoxSeg_injective k).ne (by simp), ?_, ?_⟩
      · simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, pt2_zero, pt2_one, true_and]
        exact ⟨by linarith [kBoxX_nonneg j s], by linarith⟩
      · simp only [kBoxSeg, AxisSegment.mem_vertical_iff, pt2_zero, pt2_one, true_and]
        exact ⟨by linarith [kBoxY_nonneg i r], by linarith⟩
    · have hy_gt : kBoxY k j s + 1 / 3 ≤ kBoxY k i r := by
        have hlt : j.val * k + (k - 1 - s.val) < i.val * k + (k - 1 - r.val) := by
          dsimp only [kBoxY] at hy; exact_mod_cast lt_of_not_ge hy
        have hnat : j.val * k + (k - 1 - s.val) + 1 ≤ i.val * k + (k - 1 - r.val) := hlt
        have hreal : ((j.val * k + (k - 1 - s.val) : ℕ) : ℝ) + 1 ≤
            ((i.val * k + (k - 1 - r.val) : ℕ) : ℝ) := by exact_mod_cast hnat
        dsimp only [kBoxY]; linarith
      refine ⟨kBoxSeg k (0, (i, r)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        kBoxSeg k (3, (j, s)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (kBoxSeg_injective k).ne (by simp), ?_, ?_⟩
      · simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, pt2_zero, pt2_one, true_and]
        exact ⟨by linarith [kBoxX_nonneg j s], by linarith⟩
      · simp only [kBoxSeg, AxisSegment.mem_vertical_iff, pt2_zero, pt2_one, true_and]
        exact ⟨hy_gt, le_of_lt (kBoxY_lt_sq i r)⟩
    · have hx_gt : kBoxX k i r + 1 / 3 ≤ kBoxX k j s := by
        have hlt : i.val * k + r.val < j.val * k + s.val := by
          dsimp only [kBoxX] at hx; exact_mod_cast lt_of_not_ge hx
        have hnat : i.val * k + r.val + 1 ≤ j.val * k + s.val := hlt
        have hreal : ((i.val * k + r.val : ℕ) : ℝ) + 1 ≤
            ((j.val * k + s.val : ℕ) : ℝ) := by exact_mod_cast hnat
        dsimp only [kBoxX]; linarith
      refine ⟨kBoxSeg k (1, (i, r)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        kBoxSeg k (2, (j, s)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (kBoxSeg_injective k).ne (by simp), ?_, ?_⟩
      · simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, pt2_zero, pt2_one, true_and]
        exact ⟨hx_gt, le_of_lt (kBoxX_lt_sq j s)⟩
      · simp only [kBoxSeg, AxisSegment.mem_vertical_iff, pt2_zero, pt2_one, true_and]
        exact ⟨by linarith [kBoxY_nonneg i r], by linarith⟩
    · have hx_gt : kBoxX k i r + 1 / 3 ≤ kBoxX k j s := by
        have hlt : i.val * k + r.val < j.val * k + s.val := by
          dsimp only [kBoxX] at hx; exact_mod_cast lt_of_not_ge hx
        have hnat : i.val * k + r.val + 1 ≤ j.val * k + s.val := hlt
        have hreal : ((i.val * k + r.val : ℕ) : ℝ) + 1 ≤
            ((j.val * k + s.val : ℕ) : ℝ) := by exact_mod_cast hnat
        dsimp only [kBoxX]; linarith
      have hy_gt : kBoxY k j s + 1 / 3 ≤ kBoxY k i r := by
        have hlt : j.val * k + (k - 1 - s.val) < i.val * k + (k - 1 - r.val) := by
          dsimp only [kBoxY] at hy; exact_mod_cast lt_of_not_ge hy
        have hnat : j.val * k + (k - 1 - s.val) + 1 ≤ i.val * k + (k - 1 - r.val) := hlt
        have hreal : ((j.val * k + (k - 1 - s.val) : ℕ) : ℝ) + 1 ≤
            ((i.val * k + (k - 1 - r.val) : ℕ) : ℝ) := by exact_mod_cast hnat
        dsimp only [kBoxY]; linarith
      refine ⟨kBoxSeg k (1, (i, r)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        kBoxSeg k (3, (j, s)), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (kBoxSeg_injective k).ne (by simp), ?_, ?_⟩
      · simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, pt2_zero, pt2_one, true_and]
        exact ⟨hx_gt, le_of_lt (kBoxX_lt_sq j s)⟩
      · simp only [kBoxSeg, AxisSegment.mem_vertical_iff, pt2_zero, pt2_one, true_and]
        exact ⟨hy_gt, le_of_lt (kBoxY_lt_sq i r)⟩

/-- Helper: integer coordinates never equal an integer plus `1/3`. -/
lemma natCast_ne_natCast_add_third (m n : ℕ) : (m : ℝ) ≠ (n : ℝ) + 1 / 3 := by
  intro h
  have h3 : (3 * m : ℕ) = 3 * n + 1 := by
    have hr : ((3 * m : ℕ) : ℝ) = ((3 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  omega

/-- Extraction lower bound on `kBoxSegments k` (`main.tex:267-269`): for any cover
`sol ⊆ kBoxSegments k` of `kBoxPoints k`, at most $k^2 + 3k$ segments can be extracted. -/
theorem kBoxSegments_extract_card_le (k : ℕ) {sol : Finset AxisSegment}
    (hsub : sol ⊆ kBoxSegments k)
    (hcov : Covers sol AxisSegment.toSet (kBoxPoints k : Set _)) :
    (kBoxSegments k).card - sol.card ≤ k * k + 3 * k := by
  classical
  let E := kBoxSegments k \ sol
  have hE_card : E.card = (kBoxSegments k).card - sol.card := by
    rw [Finset.card_sdiff_of_subset hsub]
  rw [← hE_card]
  let A (d : Fin 4) : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ kBoxSeg k (d, p) ∈ E)
  have hE_eq : E.card = (A 0).card + (A 1).card + (A 2).card + (A 3).card := by
    have hpre : E = (Finset.univ.filter (fun idx : Fin 4 × (Fin k × Fin k) ↦
        kBoxSeg k idx ∈ E)).image (kBoxSeg k) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hs
        have hmem : s ∈ kBoxSegments k := (Finset.mem_sdiff.mp hs).1
        rcases Finset.mem_image.mp hmem with ⟨idx, -, rfl⟩
        exact ⟨idx, hs, rfl⟩
      · rintro ⟨idx, hidx, rfl⟩
        exact hidx
    rw [hpre, Finset.card_image_of_injective _ (kBoxSeg_injective k)]
    have hsplit : (Finset.univ.filter (fun idx : Fin 4 × (Fin k × Fin k) ↦
        kBoxSeg k idx ∈ E)).card =
        ∑ d : Fin 4, (A d).card := by
      have hbi := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4)))
        (t := fun d ↦ (A d).image (fun p ↦ (d, p)))
        (fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hne (congrArg Prod.fst heq).symm)
      have hunion : Finset.univ.biUnion (fun d ↦ (A d).image (fun p ↦ (d, p))) =
          Finset.univ.filter (fun idx : Fin 4 × (Fin k × Fin k) ↦ kBoxSeg k idx ∈ E) := by
        ext ⟨d, p⟩
        simp [A]
      rw [hunion] at hbi
      rw [hbi]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      exact Finset.card_image_of_injective (A d)
        (fun p₁ p₂ h ↦ by simpa using congrArg Prod.snd h)
    rw [hsplit, Fin.sum_univ_four]
  rw [hE_eq]
  have hcov' := covers_iff.mp hcov
  have hnot_both : ∀ (q : EuclideanSpace ℝ (Fin 2)), q ∈ kBoxPoints k →
      ∀ (idx₁ idx₂ : Fin 4 × (Fin k × Fin k)),
        (∀ idx, q ∈ (kBoxSeg k idx).toSet → idx = idx₁ ∨ idx = idx₂) →
        kBoxSeg k idx₁ ∈ E → kBoxSeg k idx₂ ∈ E → False := by
    intro q hq idx₁ idx₂ hunique h1 h2
    rcases hcov' q (Finset.mem_coe.mpr hq) with ⟨s, hs_sol, hqs⟩
    rcases Finset.mem_image.mp (hsub hs_sol) with ⟨idx, -, rfl⟩
    rcases hunique idx hqs with rfl | rfl
    · exact (Finset.mem_sdiff.mp h1).2 hs_sol
    · exact (Finset.mem_sdiff.mp h2).2 hs_sol
  -- Now verify the 6 non-intersection conditions on A 0, A 1, A 2, A 3.
  refine kBox_indep_card_le (A 0) (A 1) (A 2) (A 3) ?_ ?_ ?_ ?_ ?_ ?_
  · -- Disjoint (A 0) (A 1) via horizontal split point (kBoxX i r + 1/3, kBoxY i r)
    refine Finset.disjoint_left.mpr fun ⟨i, r⟩ hL hR ↦ ?_
    have hq_mem : pt2 (kBoxX k i r + 1 / 3) (kBoxY k i r) ∈ kBoxPoints k := by
      simp only [kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨(i, r), rfl⟩)
    refine hnot_both _ hq_mem (0, (i, r)) (1, (i, r)) ?_
      (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;>
      simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, AxisSegment.mem_vertical_iff,
        pt2_zero, pt2_one] at hmem
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      exact Or.inl (Prod.ext rfl hp)
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      exact Or.inr (Prod.ext rfl hp)
    · exact (natCast_ne_natCast_add_third _ _ hmem.1.symm).elim
    · exact (natCast_ne_natCast_add_third _ _ hmem.1.symm).elim
  · -- Disjoint (A 2) (A 3) via vertical split point (kBoxX i r, kBoxY i r + 1/3)
    refine Finset.disjoint_left.mpr fun ⟨i, r⟩ hD hU ↦ ?_
    have hq_mem : pt2 (kBoxX k i r) (kBoxY k i r + 1 / 3) ∈ kBoxPoints k := by
      simp only [kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨(i, r), rfl⟩)
    refine hnot_both _ hq_mem (2, (i, r)) (3, (i, r)) ?_
      (Finset.mem_filter.mp hD).2 (Finset.mem_filter.mp hU).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;>
      simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, AxisSegment.mem_vertical_iff,
        pt2_zero, pt2_one] at hmem
    · exact (natCast_ne_natCast_add_third _ _ hmem.1.symm).elim
    · exact (natCast_ne_natCast_add_third _ _ hmem.1.symm).elim
    · have hp : (i', r') = (i, r) := kBoxX_injective k hmem.1.symm
      exact Or.inl (Prod.ext rfl hp)
    · have hp : (i', r') = (i, r) := kBoxX_injective k hmem.1.symm
      exact Or.inr (Prod.ext rfl hp)
  · -- hLD: (i, r) ∈ A 0 → (i, s) ∈ A 2 → r < s
    intro i r s hL hD
    by_contra hge
    have hslr : s.val ≤ r.val := Nat.le_of_not_lt hge
    have hq_mem : pt2 (kBoxX k i s) (kBoxY k i r) ∈ kBoxPoints k := by
      simp only [kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨((i, r), (i, s)), rfl⟩
    refine hnot_both _ hq_mem (0, (i, r)) (2, (i, s)) ?_
      (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hD).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;>
      simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, AxisSegment.mem_vertical_iff,
        pt2_zero, pt2_one] at hmem
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      exact Or.inl (Prod.ext rfl hp)
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have hle : kBoxX k i s ≤ kBoxX k i r := by
        dsimp only [kBoxX]; exact_mod_cast Nat.add_le_add_left hslr (i.val * k)
      linarith [hmem.2.1]
    · have hp : (i', r') = (i, s) := kBoxX_injective k hmem.1.symm
      exact Or.inr (Prod.ext rfl hp)
    · have hp : (i', r') = (i, s) := kBoxX_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have hle : kBoxY k i r ≤ kBoxY k i s := by
        dsimp only [kBoxY]
        exact_mod_cast Nat.add_le_add_left (Nat.sub_le_sub_left hslr (k - 1)) (i.val * k)
      linarith [hmem.2.1]
  · -- hRU: (i, r) ∈ A 1 → (i, s) ∈ A 3 → s ≤ r
    intro i r s hR hU
    by_contra hgt
    have hrls : r.val < s.val := Nat.lt_of_not_le hgt
    have hq_mem : pt2 (kBoxX k i s) (kBoxY k i r) ∈ kBoxPoints k := by
      simp only [kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨((i, r), (i, s)), rfl⟩
    refine hnot_both _ hq_mem (1, (i, r)) (3, (i, s)) ?_
      (Finset.mem_filter.mp hR).2 (Finset.mem_filter.mp hU).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;>
      simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, AxisSegment.mem_vertical_iff,
        pt2_zero, pt2_one] at hmem
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have h1 : ((i.val * k + r.val : ℕ) : ℝ) + 1 ≤ ((i.val * k + s.val : ℕ) : ℝ) := by
        exact_mod_cast (show i.val * k + r.val + 1 ≤ i.val * k + s.val by omega)
      dsimp only [kBoxX] at hmem
      linarith [hmem.2.2]
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      exact Or.inl (Prod.ext rfl hp)
    · have hp : (i', r') = (i, s) := kBoxX_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have h1 : ((i.val * k + (k - 1 - s.val) : ℕ) : ℝ) + 1 ≤
          ((i.val * k + (k - 1 - r.val) : ℕ) : ℝ) := by
        exact_mod_cast (show i.val * k + (k - 1 - s.val) + 1 ≤ i.val * k + (k - 1 - r.val) by
          have hs := s.isLt; omega)
      dsimp only [kBoxY] at hmem
      linarith [hmem.2.2]
    · have hp : (i', r') = (i, s) := kBoxX_injective k hmem.1.symm
      exact Or.inr (Prod.ext rfl hp)
  · -- hLU: (i, r) ∈ A 0 → (j, s) ∈ A 3 → i ≤ j
    intro i r j s hL hU
    by_contra hgt
    have hjlt : j.val < i.val := Nat.lt_of_not_le hgt
    have hq_mem : pt2 (kBoxX k j s) (kBoxY k i r) ∈ kBoxPoints k := by
      simp only [kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨((i, r), (j, s)), rfl⟩
    refine hnot_both _ hq_mem (0, (i, r)) (3, (j, s)) ?_
      (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hU).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;>
      simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, AxisSegment.mem_vertical_iff,
        pt2_zero, pt2_one] at hmem
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      exact Or.inl (Prod.ext rfl hp)
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have hle : kBoxX k j s ≤ kBoxX k i r := by
        dsimp only [kBoxX]
        exact_mod_cast (show j.val * k + s.val ≤ i.val * k + r.val by
          have hs := s.isLt; nlinarith)
      linarith [hmem.2.1]
    · have hp : (i', r') = (j, s) := kBoxX_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have h1 : ((j.val * k + (k - 1 - s.val) : ℕ) : ℝ) + 1 ≤
          ((i.val * k + (k - 1 - r.val) : ℕ) : ℝ) := by
        exact_mod_cast (show j.val * k + (k - 1 - s.val) + 1 ≤ i.val * k + (k - 1 - r.val) by
          have hr : k - 1 - r.val < k := by omega
          have hs : k - 1 - s.val < k := by omega
          nlinarith)
      dsimp only [kBoxY] at hmem
      linarith [hmem.2.2]
    · have hp : (i', r') = (j, s) := kBoxX_injective k hmem.1.symm
      exact Or.inr (Prod.ext rfl hp)
  · -- hRD: (i, r) ∈ A 1 → (j, s) ∈ A 2 → j ≤ i
    intro i r j s hR hD
    by_contra hgt
    have hilt : i.val < j.val := Nat.lt_of_not_le hgt
    have hq_mem : pt2 (kBoxX k j s) (kBoxY k i r) ∈ kBoxPoints k := by
      simp only [kBoxPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨((i, r), (j, s)), rfl⟩
    refine hnot_both _ hq_mem (1, (i, r)) (2, (j, s)) ?_
      (Finset.mem_filter.mp hR).2 (Finset.mem_filter.mp hD).2
    rintro ⟨d, ⟨i', r'⟩⟩ hmem
    fin_cases d <;>
      simp only [kBoxSeg, AxisSegment.mem_horizontal_iff, AxisSegment.mem_vertical_iff,
        pt2_zero, pt2_one] at hmem
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have h1 : ((i.val * k + r.val : ℕ) : ℝ) + 1 ≤ ((j.val * k + s.val : ℕ) : ℝ) := by
        exact_mod_cast (show i.val * k + r.val + 1 ≤ j.val * k + s.val by
          have hr := r.isLt; nlinarith)
      dsimp only [kBoxX] at hmem
      linarith [hmem.2.2]
    · have hp : (i', r') = (i, r) := kBoxY_injective k hmem.1.symm
      exact Or.inl (Prod.ext rfl hp)
    · have hp : (i', r') = (j, s) := kBoxX_injective k hmem.1.symm
      exact Or.inr (Prod.ext rfl hp)
    · have hp : (i', r') = (j, s) := kBoxX_injective k hmem.1.symm
      rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hmem
      have hle : kBoxY k i r ≤ kBoxY k j s := by
        dsimp only [kBoxY]
        exact_mod_cast (show i.val * k + (k - 1 - r.val) ≤ j.val * k + (k - 1 - s.val) by
          have hr : k - 1 - r.val < k := by omega
          have hs : k - 1 - s.val < k := by omega
          nlinarith)
      linarith [hmem.2.1]

/-- No `α < 4` is an extraction number for axis-parallel segments (`main.tex:258-270`). -/
theorem not_hasExtractionNumber_axisSegments_of_lt_four {α : ℝ} (hα : α < 4) :
    ¬ HasExtractionNumber AxisSegment.toSet α := by
  intro h
  have hα_pos : 0 < α := h.pos
  have hden : 0 < 4 - α := sub_pos.mpr hα
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * α / (4 - α))
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
  have hk_mul : 3 * α < (k : ℝ) * (4 - α) := (div_lt_iff₀ hden).mp hk
  rcases h.extract (𝒪 := kBoxSegments k) (w := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (kBoxSegments_coveredAtLeastTwice k) with ⟨sol, hsub, hcov, hextr⟩
  have hcard_le := kBoxSegments_extract_card_le k hsub hcov
  have hcard_sol : sol.card ≤ (kBoxSegments k).card := Finset.card_le_card hsub
  have hsub_real :
      ((kBoxSegments k).card : ℝ) - (sol.card : ℝ) ≤ (k : ℝ) * (k : ℝ) + 3 * (k : ℝ) := by
    have hnat : ((kBoxSegments k).card - sol.card : ℕ) ≤ k * k + 3 * k := hcard_le
    have hcast : (((kBoxSegments k).card - sol.card : ℕ) : ℝ) ≤ ((k * k + 3 * k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hcard_sol] at hcast
    push_cast at hcast
    exact hcast
  rw [weightSum_ones, weightSum_ones, card_kBoxSegments] at hextr
  rw [card_kBoxSegments] at hsub_real
  push_cast at hextr hsub_real
  have hcomb : 4 * ((k : ℝ) * (k : ℝ)) / α ≤ (k : ℝ) * (k : ℝ) + 3 * (k : ℝ) :=
    le_trans hextr hsub_real
  have hmul : 4 * ((k : ℝ) * (k : ℝ)) ≤ α * ((k : ℝ) * (k : ℝ) + 3 * (k : ℝ)) :=
    (div_le_iff₀' hα_pos).mp hcomb
  nlinarith

/-- **Theorem (Section 3.2, `main.tex:253-255`)**: axis-parallel segments admit an extraction
number of `4`, no `α < 4` is an extraction number, and the minimum extraction number of
axis-parallel segments is `4`. -/
theorem extraction_theorem_axisSegments :
    HasExtractionNumber AxisSegment.toSet 4 ∧
      (∀ α < 4, ¬ HasExtractionNumber AxisSegment.toSet α) ∧
      sInf { α : ℝ | HasExtractionNumber AxisSegment.toSet α } = 4 :=
  ⟨hasExtractionNumber_axisSegments,
    fun _ hα ↦ not_hasExtractionNumber_axisSegments_of_lt_four hα,
    sInf_hasExtractionNumber_eq hasExtractionNumber_axisSegments
      (fun _ hα ↦ not_hasExtractionNumber_axisSegments_of_lt_four hα)⟩

end Papers.arxiv_2411_18655

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Shifted
public import PaperLib.Combinatorics.Matroid.ShiftedDuality
public import Papers.arxiv_2408_07810.BlockDecomposition

import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.Matroid.ComponentwiseOrder
import Papers.arxiv_2408_07810.IsoAndBlockCounting
import Papers.arxiv_2408_07810.ShiftedWords

/-!
# Explicit Four-Stage Threshold Matroid Algorithm and `O(m^2 k^2 + n log n)` Step Bound

Formalizes the constructive four-stage decision algorithm `thresholdMatroidAlgo` and its
`O(m^2 k^2 + n log n)` step-count bound and correctness equivalence for Section 6.3 of Ethan
Partida, *Shifted and threshold matroids*
(`arXiv:2408.07810v2`, `submission.tex`, lines 871–886), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_07810.bases_isShifted_iff`
- `Papers.arxiv_2408_07810.stage1SwapCheck`, `Papers.arxiv_2408_07810.stage1ShiftedTest`,
  `Papers.arxiv_2408_07810.stage1ShiftedTest_eq_true_iff`,
  `Papers.arxiv_2408_07810.stage1ShiftedTest_steps_le`
- `Papers.arxiv_2408_07810.buildNbhdsWithCount`, `Papers.arxiv_2408_07810.vicinalLeFromNbhds`,
  `Papers.arxiv_2408_07810.vicinalLeFromNbhds_eq_true_iff`
- `Papers.arxiv_2408_07810.mergeWithCount`, `Papers.arxiv_2408_07810.mergeSortWithCount`,
  `Papers.arxiv_2408_07810.mergeSortWithCount_perm`,
  `Papers.arxiv_2408_07810.mergeSortWithCount_pairwise`,
  `Papers.arxiv_2408_07810.mergeSortWithCount_count_le`
- `Papers.arxiv_2408_07810.permOfFinRangePerm`, `Papers.arxiv_2408_07810.stage2VicinalOrder`,
  `Papers.arxiv_2408_07810.stage2VicinalOrder_mono`
- `Papers.arxiv_2408_07810.extractDefiningBasisWithCount`,
  `Papers.arxiv_2408_07810.exists_definingBasis_of_perm`,
  `Papers.arxiv_2408_07810.extractDefiningBasisWithCount_spec`
- `Papers.arxiv_2408_07810.block1Card`, `Papers.arxiv_2408_07810.gap1Card`,
  `Papers.arxiv_2408_07810.isThresholdBlockSpec`,
  `Papers.arxiv_2408_07810.isThresholdBlockSpecWithCount`,
  `Papers.arxiv_2408_07810.isThresholdBlockSpecWithCount_spec`,
  `Papers.arxiv_2408_07810.isThresholdBlockSpec_eq_true_iff`
- `Papers.arxiv_2408_07810.thresholdMatroidAlgo`,
  `Papers.arxiv_2408_07810.thresholdMatroidAlgo_steps_le`,
  `Papers.arxiv_2408_07810.thresholdMatroidAlgo_eq_true_iff`
-/

public section

namespace Papers.arxiv_2408_07810

open Matroid

/-! ### Section 1: Stage 1 (Shiftedness Test) and Stage 2 (Neighborhoods & Merge Sort) -/

private theorem foldl_bool_nat {α : Type*} (L : List α) (f : α → Bool × ℕ)
    (b₀ : Bool) (c₀ : ℕ) :
    (L.foldl (fun (acc : Bool × ℕ) a ↦ (acc.1 && (f a).1, acc.2 + (f a).2)) (b₀, c₀)).1 =
      (b₀ && L.all fun a ↦ (f a).1) ∧
    (L.foldl (fun (acc : Bool × ℕ) a ↦ (acc.1 && (f a).1, acc.2 + (f a).2)) (b₀, c₀)).2 =
      c₀ + (L.map fun a ↦ (f a).2).sum := by
  induction L generalizing b₀ c₀ with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.all_cons, List.map_cons, List.sum_cons]
    obtain ⟨h1, h2⟩ := ih (b₀ && (f a).1) (c₀ + (f a).2)
    exact ⟨h1.trans (by rw [Bool.and_assoc]), h2.trans (by omega)⟩

/-- Mutual basis-exchange characterization of `M.IsShifted` in terms of a finite basis list
`bases` on `Fin n`. -/
theorem bases_isShifted_iff {n : ℕ} {bases : List (Finset (Fin n))} {M : Matroid (Fin n)}
    (hME : M.E = Set.univ)
    (hbases : ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B ∈ bases) :
    M.IsShifted ↔
      ∀ B₁ ∈ bases, ∀ B₂ ∈ bases, ∀ b₁ ∈ B₁ \ B₂, ∀ b₂ ∈ B₂ \ B₁,
        insert b₂ (B₁.erase b₁) ∈ bases ∨ insert b₁ (B₂.erase b₂) ∈ bases := by
  have _ : M.Finite := ⟨hME ▸ Set.finite_univ⟩
  rw [isShifted_iff_forall_isBase_swap]
  have hcoe (B : Finset (Fin n)) (a b : Fin n) :
      ((insert b (B.erase a) : Finset (Fin n)) : Set (Fin n)) =
        insert b ((B : Set (Fin n)) \ {a}) := by
    simp [Finset.coe_insert, Finset.coe_erase]
  refine ⟨fun h B₁ hB₁ B₂ hB₂ b₁ hb₁ b₂ hb₂ ↦ ?_, fun h S₁ S₂ hS₁ hS₂ b₁ hb₁ b₂ hb₂ ↦ ?_⟩
  · rcases @h B₁ B₂ ((hbases _).mpr hB₁) ((hbases _).mpr hB₂) b₁ (Finset.mem_sdiff.mp hb₁)
      b₂ (Finset.mem_sdiff.mp hb₂) with r | r
    · exact Or.inl ((hbases _).mp (by rwa [hcoe]))
    · exact Or.inr ((hbases _).mp (by rwa [hcoe]))
  · let B₁ := (Set.toFinite S₁).toFinset; let B₂ := (Set.toFinite S₂).toFinset
    have h1 : (B₁ : Set (Fin n)) = S₁ := (Set.toFinite S₁).coe_toFinset
    have h2 : (B₂ : Set (Fin n)) = S₂ := (Set.toFinite S₂).coe_toFinset
    rcases h B₁ ((hbases _).mp (h1 ▸ hS₁)) B₂ ((hbases _).mp (h2 ▸ hS₂))
      b₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp (h1.symm ▸ hb₁.1),
        fun m ↦ hb₁.2 (h2 ▸ Finset.mem_coe.mpr m)⟩)
      b₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp (h2.symm ▸ hb₂.1),
        fun m ↦ hb₂.2 (h1 ▸ Finset.mem_coe.mpr m)⟩) with r | r
    · exact Or.inl (by rw [← h1, ← hcoe]; exact (hbases _).mpr r)
    · exact Or.inr (by rw [← h2, ← hcoe]; exact (hbases _).mpr r)

/-- Pairwise basis-exchange check for a fixed pair `(B₁, B₂)` returning `(passed, steps)`. -/
def stage1SwapCheck {n : ℕ} (bases : List (Finset (Fin n))) (B₁ B₂ : Finset (Fin n)) :
    Bool × ℕ :=
  ((B₁ \ B₂).sort (· ≤ ·)).foldl (fun acc₁ b₁ ↦
    let r := ((B₂ \ B₁).sort (· ≤ ·)).foldl (fun acc₂ b₂ ↦
      (acc₂.1 && decide (insert b₂ (B₁.erase b₁) ∈ bases ∨ insert b₁ (B₂.erase b₂) ∈ bases),
        acc₂.2 + 1)) (true, 0)
    (acc₁.1 && r.1, acc₁.2 + r.2)) (true, 0)

/-- Stage 1: mutual basis-exchange shiftedness test over `bases` returning `(isShifted, steps)`. -/
def stage1ShiftedTest {n : ℕ} (bases : List (Finset (Fin n))) : Bool × ℕ :=
  bases.foldl (fun acc₁ B₁ ↦
    let r := bases.foldl (fun acc₂ B₂ ↦
      (acc₂.1 && (stage1SwapCheck bases B₁ B₂).1, acc₂.2 + (stage1SwapCheck bases B₁ B₂).2))
      (true, 0)
    (acc₁.1 && r.1, acc₁.2 + r.2)) (true, 0)

private lemma stage1SwapCheck_spec {n : ℕ} (bases : List (Finset (Fin n)))
    (B₁ B₂ : Finset (Fin n)) :
    ((stage1SwapCheck bases B₁ B₂).1 = true ↔
      ∀ b₁ ∈ B₁ \ B₂, ∀ b₂ ∈ B₂ \ B₁,
        insert b₂ (B₁.erase b₁) ∈ bases ∨ insert b₁ (B₂.erase b₂) ∈ bases) ∧
      (stage1SwapCheck bases B₁ B₂).2 = (B₁ \ B₂).card * (B₂ \ B₁).card := by
  let f₂ (b₁ b₂ : Fin n) : Bool × ℕ :=
    (decide (insert b₂ (B₁.erase b₁) ∈ bases ∨ insert b₁ (B₂.erase b₂) ∈ bases), 1)
  have hi := fun b₁ ↦ foldl_bool_nat ((B₂ \ B₁).sort (· ≤ ·)) (f₂ b₁) true 0
  obtain ⟨ho1, ho2⟩ := foldl_bool_nat ((B₁ \ B₂).sort (· ≤ ·))
    (fun b₁ ↦ ((B₂ \ B₁).sort (· ≤ ·)).foldl
      (fun acc₂ b₂ ↦ (acc₂.1 && (f₂ b₁ b₂).1, acc₂.2 + (f₂ b₁ b₂).2)) (true, 0)) true 0
  dsimp only [stage1SwapCheck]; refine ⟨?_, ?_⟩
  · rw [ho1, Bool.true_and, List.all_eq_true]
    simp only [Finset.mem_sort, fun b₁ ↦ (hi b₁).1, Bool.true_and, List.all_eq_true, f₂,
      decide_eq_true_eq]
  · rw [ho2, Nat.zero_add]
    have hsum : (((B₁ \ B₂).sort (· ≤ ·)).map fun b₁ ↦ (((B₂ \ B₁).sort (· ≤ ·)).foldl
        (fun acc₂ b₂ ↦ (acc₂.1 && (f₂ b₁ b₂).1, acc₂.2 + (f₂ b₁ b₂).2)) (true, 0)).2) =
        ((B₁ \ B₂).sort (· ≤ ·)).map fun _ ↦ (B₂ \ B₁).card :=
      List.map_congr_left fun b₁ _ ↦ by
        rw [(hi b₁).2, Nat.zero_add]; simp [f₂, Finset.length_sort]
    rw [hsum]; simp [Finset.length_sort]

/-- Correctness of Stage 1: `(stage1ShiftedTest bases).1 = true ↔ M.IsShifted`. -/
theorem stage1ShiftedTest_eq_true_iff {n : ℕ} (bases : List (Finset (Fin n)))
    (M : Matroid (Fin n)) (hME : M.E = Set.univ)
    (hbases : ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B ∈ bases) :
    (stage1ShiftedTest bases).1 = true ↔ M.IsShifted := by
  obtain ⟨ho, _⟩ := foldl_bool_nat bases (fun B₁ ↦ bases.foldl (fun acc₂ B₂ ↦
    (acc₂.1 && (stage1SwapCheck bases B₁ B₂).1, acc₂.2 + (stage1SwapCheck bases B₁ B₂).2))
    (true, 0)) true 0
  rw [bases_isShifted_iff hME hbases]; dsimp only [stage1ShiftedTest]
  rw [ho, Bool.true_and, List.all_eq_true]
  simp only [fun B₁ ↦ (foldl_bool_nat bases (stage1SwapCheck bases B₁) true 0).1,
    Bool.true_and, List.all_eq_true, fun B₁ B₂ ↦ (stage1SwapCheck_spec bases B₁ B₂).1]

/-- Step bound for Stage 1: at most `bases.length^2 * k^2` exchange-pair checks. -/
theorem stage1ShiftedTest_steps_le {n k : ℕ} (bases : List (Finset (Fin n)))
    (hcard : ∀ B ∈ bases, B.card = k) :
    (stage1ShiftedTest bases).2 ≤ bases.length * bases.length * k * k := by
  let f₁ (B₁ : Finset (Fin n)) := bases.foldl (fun acc₂ B₂ ↦
    (acc₂.1 && (stage1SwapCheck bases B₁ B₂).1, acc₂.2 + (stage1SwapCheck bases B₁ B₂).2))
    (true, 0)
  obtain ⟨_, ho⟩ := foldl_bool_nat bases f₁ true 0
  dsimp only [stage1ShiftedTest]; rw [show (bases.foldl _ (true, 0)).2 = _ from ho, Nat.zero_add]
  calc (bases.map fun B₁ ↦ (f₁ B₁).2).sum
      ≤ (bases.map fun _ ↦ bases.length * (k * k)).sum := List.sum_le_sum fun B₁ hB₁ ↦ by
        obtain ⟨_, h2⟩ := foldl_bool_nat bases (stage1SwapCheck bases B₁) true 0
        rw [show (f₁ B₁).2 = _ from h2, Nat.zero_add]
        calc (bases.map fun B₂ ↦ (stage1SwapCheck bases B₁ B₂).2).sum
            ≤ (bases.map fun _ ↦ k * k).sum := List.sum_le_sum fun B₂ hB₂ ↦ by
              rw [(stage1SwapCheck_spec bases B₁ B₂).2]
              exact Nat.mul_le_mul
                ((Finset.card_le_card Finset.sdiff_subset).trans_eq (hcard B₁ hB₁))
                ((Finset.card_le_card Finset.sdiff_subset).trans_eq (hcard B₂ hB₂))
          _ = bases.length * (k * k) := by simp
    _ = bases.length * bases.length * k * k := by simp [mul_assoc]

private def nbhdStep {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    (st : (Fin n → Finset (Finset (Fin n))) × (Fin n → Finset (Finset (Fin n))) × ℕ) :=
  (fun x ↦ if x = i then insert (B.erase i) (st.1 x) else st.1 x,
   fun y ↦ if y ∈ B then insert (B.erase i) (st.2.1 y) else st.2.1 y, st.2.2 + 1)

/-- Stage 2a: compute open and closed vicinal neighborhoods over `(B, i)` in `O(m k)` steps. -/
def buildNbhdsWithCount {n : ℕ} (bases : List (Finset (Fin n))) :
    (Fin n → Finset (Finset (Fin n))) × (Fin n → Finset (Finset (Fin n))) × ℕ :=
  bases.foldl (fun st B ↦ (B.sort (· ≤ ·)).foldl (fun st' i ↦ nbhdStep B i st') st)
    (fun _ ↦ ∅, fun _ ↦ ∅, 0)

/-- Computable vicinal preorder test from precomputed open/closed neighborhood tables. -/
def vicinalLeFromNbhds {n : ℕ}
    (openN closedN : Fin n → Finset (Finset (Fin n))) (i j : Fin n) : Bool :=
  decide (openN j ⊆ closedN i)

private lemma buildNbhds_fold_spec {n : ℕ} (L : List (Finset (Fin n)))
    (st₀ : (Fin n → Finset (Finset (Fin n))) × (Fin n → Finset (Finset (Fin n))) × ℕ) :
    let res := L.foldl (fun st B ↦ (B.sort (· ≤ ·)).foldl (fun st' i ↦ nbhdStep B i st') st) st₀
    (∀ x S, S ∈ res.1 x ↔ S ∈ st₀.1 x ∨ ∃ B ∈ L, x ∈ B ∧ S = B.erase x) ∧
      (∀ y S, S ∈ res.2.1 y ↔ S ∈ st₀.2.1 y ∨ ∃ B ∈ L, ∃ i ∈ B, y ∈ B ∧ S = B.erase i) ∧
      res.2.2 = st₀.2.2 + (L.map Finset.card).sum := by
  induction L generalizing st₀ with
  | nil => simp
  | cons B L ih =>
    have hinner : ∀ (xs : List (Fin n)) st₁,
        let r := xs.foldl (fun st' i ↦ nbhdStep B i st') st₁
        (∀ x S, S ∈ r.1 x ↔ S ∈ st₁.1 x ∨ (x ∈ xs ∧ S = B.erase x)) ∧
          (∀ y S, S ∈ r.2.1 y ↔ S ∈ st₁.2.1 y ∨ (y ∈ B ∧ ∃ i ∈ xs, S = B.erase i)) ∧
          r.2.2 = st₁.2.2 + xs.length := fun xs ↦ by
      induction xs with
      | nil => intro st₁; simp
      | cons a xs ihx =>
        intro st₁; obtain ⟨h1, h2, h3⟩ := ihx (nbhdStep B a st₁)
        refine ⟨fun x S ↦ ?_, fun y S ↦ ?_, ?_⟩
        · rw [List.foldl_cons, h1]; dsimp [nbhdStep]; split_ifs with hx <;> aesop
        · rw [List.foldl_cons, h2]; dsimp [nbhdStep]; split_ifs with hy <;> aesop
        · rw [List.foldl_cons, h3]; dsimp [nbhdStep]; omega
    obtain ⟨o1, o2, o3⟩ := ih ((B.sort (· ≤ ·)).foldl (fun st' i ↦ nbhdStep B i st') st₀)
    obtain ⟨i1, i2, i3⟩ := hinner (B.sort (· ≤ ·)) st₀
    refine ⟨fun x S ↦ ?_, fun y S ↦ ?_,
      (by simp only [List.foldl_cons, List.map_cons, List.sum_cons, o3, i3, Finset.length_sort]
          omega)⟩
    · rw [List.foldl_cons, o1, i1]; simp only [Finset.mem_sort, List.mem_cons]; aesop
    · rw [List.foldl_cons, o2, i2]; simp only [Finset.mem_sort, List.mem_cons]; aesop

/-- Equivalence between `vicinalLeFromNbhds` and `M.VicinalLe`, plus exact `O(m k)` count. -/
theorem vicinalLeFromNbhds_eq_true_iff {n : ℕ} (bases : List (Finset (Fin n)))
    (M : Matroid (Fin n)) (hME : M.E = Set.univ)
    (hbases : ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B ∈ bases) (i j : Fin n) :
    let res := buildNbhdsWithCount bases
    (vicinalLeFromNbhds res.1 res.2.1 i j = true ↔ M.VicinalLe i j) ∧
      res.2.2 = (bases.map Finset.card).sum := by
  obtain ⟨ho, hc, hs⟩ := buildNbhds_fold_spec bases (fun _ ↦ ∅, fun _ ↦ ∅, 0)
  refine ⟨?_, by simpa [buildNbhdsWithCount] using hs⟩
  rw [vicinalLeFromNbhds, decide_eq_true_eq, Matroid.vicinalLe_iff, hME]
  simp only [Set.mem_univ, true_and, Finset.subset_iff]
  constructor
  · intro hsub S hS; obtain ⟨B, hB, hjB, rfl⟩ := Matroid.mem_openNbhd_iff.mp hS
    let Bf := (Set.toFinite B).toFinset
    have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
    have hmem : Bf.erase j ∈ (buildNbhdsWithCount bases).1 j := (ho j _).mpr
      (Or.inr ⟨Bf, (hbases Bf).mp (hBf ▸ hB), Finset.mem_coe.mp (hBf.symm ▸ hjB), rfl⟩)
    obtain h0 | ⟨B', hB', r, hrB', hiB', heq⟩ := (hc i _).mp (hsub hmem)
    · simp at h0
    · refine Matroid.mem_closedNbhd_iff.mpr
        ⟨(B' : Set (Fin n)), r, (hbases B').mpr hB', hiB', hrB', ?_⟩
      rw [← hBf, ← Finset.coe_erase, heq, Finset.coe_erase]
  · intro hsub S hS; obtain h0 | ⟨B, hB, hjB, rfl⟩ := (ho j S).mp hS
    · simp at h0
    · have hmem : ((B.erase j : Finset (Fin n)) : Set (Fin n)) ∈ M.openNbhd j :=
        Matroid.mem_openNbhd_iff.mpr
          ⟨(B : Set (Fin n)), (hbases B).mpr hB, hjB, by simp [Finset.coe_erase]⟩
      obtain ⟨B', r, hB', hiB', hrB', heq⟩ := Matroid.mem_closedNbhd_iff.mp (hsub hmem)
      let Bf' := (Set.toFinite B').toFinset
      have hBf' : (Bf' : Set (Fin n)) = B' := (Set.toFinite B').coe_toFinset
      refine (hc i _).mpr (Or.inr ⟨Bf', (hbases Bf').mp (hBf' ▸ hB'), r,
        Finset.mem_coe.mp (hBf'.symm ▸ hrB'), Finset.mem_coe.mp (hBf'.symm ▸ hiB'), ?_⟩)
      exact Finset.coe_injective (by rw [heq, ← hBf', Finset.coe_erase])

/-- Merge two lists under `le` while counting comparisons. -/
def mergeWithCount {α : Type*} (le : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if le x y then let r := mergeWithCount le xs (y :: ys); (x :: r.1, r.2 + 1)
    else let r := mergeWithCount le (x :: xs) ys; (y :: r.1, r.2 + 1)

private lemma mergeWithCount_perm {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (mergeWithCount le xs ys).1.Perm (xs ++ ys) := by
  match xs, ys with
  | [], _ | _ :: _, [] => simp [mergeWithCount]
  | x :: xs, y :: ys =>
    rw [mergeWithCount]; split_ifs
    · exact (mergeWithCount_perm le xs (y :: ys)).cons x
    · exact ((mergeWithCount_perm le (x :: xs) ys).cons y).trans List.perm_middle.symm

private lemma mergeWithCount_count_le {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (mergeWithCount le xs ys).2 ≤ xs.length + ys.length := by
  match xs, ys with
  | [], _ | _ :: _, [] => simp [mergeWithCount]
  | x :: xs, y :: ys =>
    rw [mergeWithCount]; split_ifs
    · have := mergeWithCount_count_le le xs (y :: ys); simp at *; omega
    · have := mergeWithCount_count_le le (x :: xs) ys; simp at *; omega

private lemma mergeWithCount_pairwise {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htot : ∀ a b, le a b = true ∨ le b a = true) {xs ys : List α}
    (hxs : xs.Pairwise (fun a b ↦ le a b = true))
    (hys : ys.Pairwise (fun a b ↦ le a b = true)) :
    (mergeWithCount le xs ys).1.Pairwise (fun a b ↦ le a b = true) := by
  match xs, ys with
  | [], _ => simpa [mergeWithCount] using hys
  | _ :: _, [] => simpa [mergeWithCount] using hxs
  | x :: xs, y :: ys =>
    rw [mergeWithCount]; split_ifs with hxy
    · obtain ⟨hxa, hxs'⟩ := List.pairwise_cons.mp hxs
      obtain ⟨hyb, _⟩ := List.pairwise_cons.mp hys
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, mergeWithCount_pairwise le htrans htot hxs' hys⟩
      rcases List.mem_append.mp ((mergeWithCount_perm le xs (y :: ys)).mem_iff.mp hz)
        with hzx | hzy
      · exact hxa z hzx
      · rcases List.mem_cons.mp hzy with rfl | hzy'; exacts [hxy, htrans x y z hxy (hyb z hzy')]
    · obtain ⟨hxa, _⟩ := List.pairwise_cons.mp hxs
      obtain ⟨hyb, hys'⟩ := List.pairwise_cons.mp hys
      have hyx : le y x = true := (htot x y).resolve_left (by simp [hxy])
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, mergeWithCount_pairwise le htrans htot hxs hys'⟩
      rcases List.mem_append.mp ((mergeWithCount_perm le (x :: xs) ys).mem_iff.mp hz)
        with hzx | hzy
      · rcases List.mem_cons.mp hzx with rfl | hzx'; exacts [hyx, htrans y x z hyx (hxa z hzx')]
      · exact hyb z hzy

/-- Computable length-halving merge sort returning `(sorted, cmpCount)`. -/
def mergeSortWithCount {α : Type*} (le : α → α → Bool) (l : List α) : List α × ℕ :=
  if l.length ≤ 1 then (l, 0)
  else
    let l₁ := l.take (l.length / 2); let l₂ := l.drop (l.length / 2)
    let r₁ := mergeSortWithCount le l₁; let r₂ := mergeSortWithCount le l₂
    let rm := mergeWithCount le r₁.1 r₂.1
    (rm.1, r₁.2 + r₂.2 + rm.2)
termination_by l.length
decreasing_by
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

/-- The sorted list returned by `mergeSortWithCount` is a permutation of its input. -/
theorem mergeSortWithCount_perm {α : Type*} (le : α → α → Bool) (l : List α) :
    (mergeSortWithCount le l).1.Perm l := by
  fun_induction mergeSortWithCount le l with
  | case1 l _ => exact List.Perm.refl l
  | case2 l _ l₁ l₂ r₁ r₂ rm ih₁ ih₂ =>
    exact (mergeWithCount_perm le r₁.1 r₂.1).trans
      ((ih₁.append ih₂).trans (by rw [List.take_append_drop]))

/-- Under any total transitive Boolean preorder, `mergeSortWithCount` outputs a `Pairwise` sorted
list. -/
theorem mergeSortWithCount_pairwise {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htot : ∀ a b, le a b = true ∨ le b a = true) (l : List α) :
    (mergeSortWithCount le l).1.Pairwise (fun a b ↦ le a b = true) := by
  fun_induction mergeSortWithCount le l with
  | case1 l h => rcases l with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp at h ⊢
  | case2 l _ l₁ l₂ r₁ r₂ rm ih₁ ih₂ => exact mergeWithCount_pairwise le htrans htot ih₁ ih₂

/-- Exact `O(n log n)` comparison bound `cmpCount ≤ n * (Nat.clog 2 n + 1)`. -/
theorem mergeSortWithCount_count_le {α : Type*} (le : α → α → Bool) (l : List α) :
    (mergeSortWithCount le l).2 ≤ l.length * (Nat.clog 2 l.length + 1) := by
  suffices hstrong : (mergeSortWithCount le l).2 ≤ l.length * Nat.clog 2 l.length from
    hstrong.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  fun_induction mergeSortWithCount le l with
  | case1 l _ => simp
  | case2 l h l₁ l₂ r₁ r₂ rm ih₁ ih₂ =>
    have hn : 1 < l.length := by omega
    have hclog := Nat.clog_of_one_lt (by decide : 1 < 2) hn
    have hpos : 0 < Nat.clog 2 l.length := Nat.clog_pos (by decide) hn
    have hl₁ : l₁.length = l.length / 2 := by simp [l₁]; omega
    have hl₂ : l₂.length = (l.length + 1) / 2 := by simp [l₂]; omega
    have hc₁ : Nat.clog 2 l₁.length ≤ Nat.clog 2 l.length - 1 := by
      have hd : l.length / 2 ≤ (l.length + 2 - 1) / 2 := by omega
      rw [hl₁]; exact (Nat.clog_mono_right 2 hd).trans (by rw [hclog]; omega)
    have hc₂ : Nat.clog 2 l₂.length = Nat.clog 2 l.length - 1 := by
      rw [hl₂, show (l.length + 1) / 2 = (l.length + 2 - 1) / 2 by omega, hclog]; omega
    have hm1 : r₁.2 ≤ l₁.length * (Nat.clog 2 l.length - 1) :=
      ih₁.trans (Nat.mul_le_mul_left _ hc₁)
    have hm2 : r₂.2 ≤ l₂.length * (Nat.clog 2 l.length - 1) :=
      ih₂.trans (Nat.mul_le_mul_left _ hc₂.le)
    have hm3 : rm.2 ≤ l.length := (mergeWithCount_count_le le r₁.1 r₂.1).trans (by
      rw [(mergeSortWithCount_perm le l₁).length_eq,
        (mergeSortWithCount_perm le l₂).length_eq, hl₁, hl₂]; omega)
    calc r₁.2 + r₂.2 + rm.2
        ≤ l₁.length * (Nat.clog 2 l.length - 1) + l₂.length * (Nat.clog 2 l.length - 1) +
            l.length := by omega
      _ = (l₁.length + l₂.length) * (Nat.clog 2 l.length - 1) + l.length := by rw [← Nat.add_mul]
      _ = l.length * (Nat.clog 2 l.length - 1) + l.length := by
        rw [show l₁.length + l₂.length = l.length by omega]
      _ = l.length * Nat.clog 2 l.length := by
        obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hc, Nat.succ_sub_one, Nat.mul_succ]

/-- Construct a computable `Equiv.Perm (Fin n)` from any permutation `L` of `List.finRange n`. -/
def permOfFinRangePerm {n : ℕ} (L : List (Fin n)) (hperm : L.Perm (List.finRange n)) :
    Equiv.Perm (Fin n) where
  toFun x := ⟨L.idxOf x, by
    calc L.idxOf x < L.length :=
          List.idxOf_lt_length_iff.mpr (hperm.mem_iff.mpr (List.mem_finRange x))
      _ = (List.finRange n).length := hperm.length_eq
      _ = n := List.length_finRange⟩
  invFun i := L[i.val]'(by rw [hperm.length_eq, List.length_finRange]; exact i.isLt)
  left_inv x := List.getElem_idxOf _
  right_inv i := Fin.ext (List.Nodup.idxOf_getElem
    (hperm.nodup_iff.mpr (List.nodup_finRange n)) i.val
    (by rw [hperm.length_eq, List.length_finRange]; exact i.isLt))

/-- Stage 2 combined sort: compute neighborhoods, sort `Fin n`, and return `(φ, steps)`. -/
def stage2VicinalOrder {n : ℕ} (bases : List (Finset (Fin n))) : Equiv.Perm (Fin n) × ℕ :=
  let nb := buildNbhdsWithCount bases
  let sr := mergeSortWithCount (vicinalLeFromNbhds nb.1 nb.2.1) (List.finRange n)
  (permOfFinRangePerm sr.1 (mergeSortWithCount_perm _ _), nb.2.2 + sr.2)

/-- Correctness of Stage 2: when `M` is shifted, `stage2VicinalOrder` produces a
`VicinalLe`-monotone permutation `φ : Equiv.Perm (Fin n)`. -/
theorem stage2VicinalOrder_mono {n : ℕ} (bases : List (Finset (Fin n))) (M : Matroid (Fin n))
    (hME : M.E = Set.univ)
    (hbases : ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B ∈ bases) (hsh : M.IsShifted) :
    ∀ i j : Fin n, i ≤ j →
      M.VicinalLe ((stage2VicinalOrder bases).1.symm i) ((stage2VicinalOrder bases).1.symm j) := by
  have _ : M.Finite := ⟨hME ▸ Set.finite_univ⟩
  have htot_m : M.IsVicinalTotal := (isVicinalTotal_iff_isShifted M).mpr hsh
  let nb := buildNbhdsWithCount bases; let le := vicinalLeFromNbhds nb.1 nb.2.1
  have hle_iff (a b : Fin n) : le a b = true ↔ M.VicinalLe a b :=
    (vicinalLeFromNbhds_eq_true_iff bases M hME hbases a b).1
  have hpw := mergeSortWithCount_pairwise le
    (fun a b c hab hbc ↦ (hle_iff a c).mpr (((hle_iff a b).mp hab).trans ((hle_iff b c).mp hbc)))
    (fun a b ↦ ((isVicinalTotal_iff M).mp htot_m (hME ▸ Set.mem_univ a)
      (hME ▸ Set.mem_univ b)).imp (hle_iff a b).mpr (hle_iff b a).mpr) (List.finRange n)
  intro i j hij; rcases eq_or_lt_of_le hij with rfl | hlt
  · exact VicinalLe.refl (hME ▸ Set.mem_univ _)
  · have hlen := (mergeSortWithCount_perm le (List.finRange n)).length_eq
    exact (hle_iff _ _).mp (List.pairwise_iff_getElem.mp hpw i.val j.val
      (by rw [hlen, List.length_finRange]; exact i.isLt)
      (by rw [hlen, List.length_finRange]; exact j.isLt) hlt)

/-! ### Section 2: Stage 3 (Defining Basis), Stage 4 (Block Check), and 4-Stage Algorithm -/

private def zipMaxWordWithCount {n : ℕ} : List (Fin n) → List (Fin n) → List (Fin n) × ℕ
  | [], _ | _, [] => ([], 0)
  | a :: as, b :: bs => let r := zipMaxWordWithCount as bs; (max a b :: r.1, r.2 + 1)

private lemma zipMaxWordWithCount_spec {n k : ℕ} (u v : List (Fin n)) (hu : u.length = k)
    (hv : v.length = k) :
    let r := zipMaxWordWithCount u v
    ∃ (hl : r.1.length = k), r.2 = k ∧ ∀ (i : ℕ) (hi : i < k),
      r.1[i]'(hl ▸ hi) = max (u[i]'(hu ▸ hi)) (v[i]'(hv ▸ hi)) := by
  induction u generalizing v k with
  | nil =>
    obtain rfl : k = 0 := hu.symm; obtain rfl : v = [] := List.length_eq_zero_iff.mp hv
    exact ⟨rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | cons a u ih =>
    cases k with
    | zero => simp at hu
    | succ k => cases v with
      | nil => simp at hv
      | cons b v =>
        obtain ⟨hl, hc, hg⟩ := ih v (by simpa using hu) (by simpa using hv)
        refine ⟨by simp [zipMaxWordWithCount, hl], by simp [zipMaxWordWithCount, hc], fun i hi ↦ ?_⟩
        cases i with | zero => simp [zipMaxWordWithCount] | succ j => exact hg j (by omega)

private lemma zipMaxWord_sort_eq_galeSup {n : ℕ} {A B : Finset (Fin n)} (h : A.card = B.card) :
    let r := zipMaxWordWithCount (A.sort (· ≤ ·)) (B.sort (· ≤ ·))
    r.1 = (A.galeSup B).sort (· ≤ ·) ∧ r.2 = A.card := by
  have hu : (A.sort (· ≤ ·)).length = A.card := Finset.length_sort _
  have hv : (B.sort (· ≤ ·)).length = A.card := (Finset.length_sort _).trans h.symm
  obtain ⟨hl, hc, hg⟩ := zipMaxWordWithCount_spec (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) hu hv
  have hG := Finset.card_galeSup_of_card_eq h
  refine ⟨List.ext_getElem (by rw [hl, Finset.length_sort, hG]) fun i hi₁ hi₂ ↦ ?_, hc⟩
  have hik : i < A.card := hl ▸ hi₁
  have hget : ∀ (S : Finset (Fin n)) (hs : S.card = A.card),
      (S.sort (· ≤ ·))[i]'(by simp [hs, hik]) = S.orderEmbOfFin hs ⟨i, hik⟩ :=
    fun S hs ↦ Finset.getElem_sort_val_eq_orderEmbOfFin S hs ⟨i, hik⟩
  rw [hg i hik, hget A rfl, hget B h.symm, hget (A.galeSup B) hG,
    Finset.orderEmbOfFin_galeSup h ⟨i, hik⟩]

/-- Stage 3: extract the componentwise-maximum mapped basis `T` in `O(m k)` steps. -/
def extractDefiningBasisWithCount {n : ℕ} (bases : List (Finset (Fin n)))
    (φ : Equiv.Perm (Fin n)) : Finset (Fin n) × ℕ :=
  match bases with
  | [] => (∅, 0)
  | B₀ :: rest =>
    let res := rest.foldl (fun acc B ↦
      let r := zipMaxWordWithCount acc.1 ((B.image φ).sort (· ≤ ·))
      (r.1, acc.2 + r.2)) ((B₀.image φ).sort (· ≤ ·), 0)
    (res.1.toFinset, res.2)

private lemma foldl_zipMaxWord_spec {n k : ℕ} (φ : Equiv.Perm (Fin n))
    (L : List (Finset (Fin n))) (hL : ∀ B ∈ L, B.card = k) (S₀ : Finset (Fin n))
    (hS₀ : S₀.card = k) (c₀ : ℕ) :
    let r := L.foldl (fun acc B ↦
      let z := zipMaxWordWithCount acc.1 ((B.image φ).sort (· ≤ ·))
      (z.1, acc.2 + z.2)) (S₀.sort (· ≤ ·), c₀)
    ∃ S : Finset (Fin n), S.card = k ∧ r.1 = S.sort (· ≤ ·) ∧ r.2 = c₀ + L.length * k ∧
      S₀.GaleLe S ∧ (∀ B ∈ L, (B.image φ).GaleLe S) ∧
      ∀ T₀, S₀.GaleLe T₀ → (∀ B ∈ L, (B.image φ).GaleLe T₀) → S.GaleLe T₀ := by
  induction L generalizing S₀ c₀ with
  | nil =>
    exact ⟨S₀, hS₀, rfl, by simp, Finset.GaleLe.refl _, fun _ h ↦ by simp at h, fun _ h _ ↦ h⟩
  | cons B L ih =>
    have hBc : (B.image φ).card = k := by
      rw [Finset.card_image_of_injective _ φ.injective, hL B List.mem_cons_self]
    have hEq := hS₀.trans hBc.symm
    obtain ⟨hs, hc⟩ := zipMaxWord_sort_eq_galeSup hEq
    obtain ⟨S, hSc, hr1, hr2, hGS, hLS, hT⟩ := ih (fun C hC ↦ hL C (List.mem_cons_of_mem B hC))
      (S₀.galeSup (B.image φ)) ((Finset.card_galeSup_of_card_eq hEq).trans hS₀)
      (c₀ + (zipMaxWordWithCount (S₀.sort (· ≤ ·)) ((B.image φ).sort (· ≤ ·))).2)
    refine ⟨S, hSc, by simpa [hs] using hr1, ?_, (Finset.galeLe_galeSup_left hEq).trans hGS,
      fun C hC ↦ ?_, fun T₀ hST hLT ↦ hT T₀ (Finset.galeSup_galeLe hST
        (hLT B List.mem_cons_self)) fun C hC ↦ hLT C (List.mem_cons_of_mem B hC)⟩
    · rw [List.foldl_cons]; dsimp only; rw [hs, hr2, hc, hS₀, List.length_cons]
      ring
    · rcases List.mem_cons.mp hC with rfl | hCL
      · exact (Finset.galeLe_galeSup_right hEq).trans hGS
      · exact hLS C hCL

/-- Existence of a defining basis `T` and isomorphism `e : M.Iso (Matroid.lowerSchubertMatroid T)`
from any `VicinalLe`-monotone permutation `φ : Equiv.Perm (Fin n)`. -/
theorem exists_definingBasis_of_perm {n : ℕ} {M : Matroid (Fin n)} (hME : M.E = Set.univ)
    (φ : Equiv.Perm (Fin n)) (hφ : ∀ i j : Fin n, i ≤ j → M.VicinalLe (φ.symm i) (φ.symm j)) :
    ∃ (T : Finset (Fin n)) (_e : M.Iso (Matroid.lowerSchubertMatroid T)),
      ∀ B : Finset (Fin n), (B.image φ).GaleLe T ↔ M.IsBase (B : Set (Fin n)) := by
  let φE : M.E ≃ Fin n :=
    { toFun := fun x ↦ φ x.1, invFun := fun i ↦ ⟨φ.symm i, hME ▸ Set.mem_univ _⟩,
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1),
      right_inv := fun i ↦ φ.apply_symm_apply i }
  obtain ⟨T₀, ⟨e, he⟩, _⟩ := existsUnique_definingBasis_of_vicinalMono φE
    fun x y hxy ↦ by simpa [φE] using hφ (φ x.1) (φ y.1) hxy
  refine ⟨T₀, e, fun B ↦ ?_⟩
  have himg : e.image (B : Set (Fin n)) = ((B.image φ : Finset (Fin n)) : Set (Fin n)) := by
    ext y; rw [e.image_def]; constructor
    · rintro ⟨_, ⟨x, hxB, rfl⟩, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.1, Finset.mem_coe.mp hxB,
        by simpa [φE] using (he x).symm⟩)
    · intro hy; obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨e.toEquiv ⟨x, hME ▸ Set.mem_univ _⟩, ⟨⟨x, hME ▸ Set.mem_univ _⟩, hxB, rfl⟩,
        by simpa [φE] using he ⟨x, hME ▸ Set.mem_univ _⟩⟩
  rw [← Matroid.lowerSchubertMatroid_isBase_coe_iff T₀ (B.image φ), ← himg,
    e.isBase_image_iff (hME ▸ Set.subset_univ _)]

/-- Correctness and `O(m k)` step bound of Stage 3. -/
theorem extractDefiningBasisWithCount_spec {n k : ℕ} {bases : List (Finset (Fin n))}
    (hne : bases ≠ []) (hcard : ∀ B ∈ bases, B.card = k) (M : Matroid (Fin n))
    (hME : M.E = Set.univ)
    (hbases : ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B ∈ bases)
    {φ : Equiv.Perm (Fin n)} (hφ : ∀ i j : Fin n, i ≤ j → M.VicinalLe (φ.symm i) (φ.symm j)) :
    let res := extractDefiningBasisWithCount bases φ
    M.IsIso (Matroid.lowerSchubertMatroid res.1) ∧ res.2 ≤ bases.length * k := by
  rcases bases with _ | ⟨B₀, rest⟩; · exact (hne rfl).elim
  obtain ⟨T₀, e, hiso_iff⟩ := exists_definingBasis_of_perm hME φ hφ
  have hT₀_base : T₀.image φ.symm ∈ B₀ :: rest := (hbases _).mp ((hiso_iff _).mp (by
    convert Finset.GaleLe.refl T₀ using 1; ext x; simp))
  obtain ⟨S, _, hr1, hr2, h0S, hrestS, hST₀⟩ := foldl_zipMaxWord_spec φ rest
    (fun B hB ↦ hcard B (List.mem_cons_of_mem B₀ hB)) (B₀.image φ)
    (by rw [Finset.card_image_of_injective _ φ.injective, hcard B₀ List.mem_cons_self]) 0
  have htoF : (S.sort (· ≤ ·)).toFinset = S := by ext x; simp
  have hS_eq : S = T₀ := Finset.GaleLe.antisymm
    (hST₀ T₀ ((hiso_iff _).mpr ((hbases _).mpr List.mem_cons_self))
      fun B hB ↦ (hiso_iff _).mpr ((hbases _).mpr (List.mem_cons_of_mem B₀ hB)))
    (by
      have hm : ((T₀.image φ.symm).image φ).GaleLe S := by
        rcases List.mem_cons.mp hT₀_base with h | h; exacts [h ▸ h0S, hrestS _ h]
      simpa [Finset.image_image] using hm)
  refine ⟨?_, ?_⟩
  · dsimp only [extractDefiningBasisWithCount]; rw [hr1, htoF, hS_eq]; exact ⟨e⟩
  · dsimp only [extractDefiningBasisWithCount]; rw [hr2, Nat.zero_add, List.length_cons]
    exact Nat.mul_le_mul_right k (Nat.le_succ _)

/-- Cardinality of the second block of `T` (`0` if `T` has fewer than `2` blocks). -/
def block1Card {n : ℕ} (T : Finset (Fin n)) : ℕ := ((blocks T).getD 1 ∅).card

/-- Unfolded definition of `block1Card`. -/
theorem block1Card_def {n : ℕ} (T : Finset (Fin n)) :
    block1Card T = ((blocks T).getD 1 ∅).card := by rfl

/-- Evaluation of `block1Card`. -/
@[simp] theorem block1Card_apply {n : ℕ} (T : Finset (Fin n)) :
    block1Card T = ((blocks T).getD 1 ∅).card := by rfl

/-- Cardinality of the second gap of `T` (`0` if `T` has fewer than `2` gaps). -/
def gap1Card {n : ℕ} (T : Finset (Fin n)) : ℕ := ((gaps T).getD 1 ∅).card

/-- Unfolded definition of `gap1Card`. -/
theorem gap1Card_def {n : ℕ} (T : Finset (Fin n)) :
    gap1Card T = ((gaps T).getD 1 ∅).card := by rfl

/-- Evaluation of `gap1Card`. -/
@[simp] theorem gap1Card_apply {n : ℕ} (T : Finset (Fin n)) :
    gap1Card T = ((gaps T).getD 1 ∅).card := by rfl

/-- Stage 4 specification: checks whether `T' = FlaggedWeyl.reducedColoopShift T` satisfies the
main threshold block/gap condition. -/
def isThresholdBlockSpec {n : ℕ} (T : Finset (Fin n)) : Bool :=
  let T' := FlaggedWeyl.reducedColoopShift T
  decide ((blocks T').length ≤ 2) ||
    (decide ((blocks T').length = 3) && (decide (block1Card T' = 1) || decide (gap1Card T' = 1)))

/-- Unfolded definition of `isThresholdBlockSpec`. -/
theorem isThresholdBlockSpec_def {n : ℕ} (T : Finset (Fin n)) :
    isThresholdBlockSpec T =
      (let T' := FlaggedWeyl.reducedColoopShift T
       decide ((blocks T').length ≤ 2) ||
         (decide ((blocks T').length = 3) &&
           (decide (block1Card T' = 1) || decide (gap1Card T' = 1)))) := by rfl

/-- Run-start indicator at index `y` for a Boolean indicator `f : ℕ → Bool`. -/
def isRunStartMem (f : ℕ → Bool) (y : ℕ) : Bool := f y && (decide (y = 0) || !(f (y - 1)))

/-- Unfolded definition of `isRunStartMem`. -/
theorem isRunStartMem_def (f : ℕ → Bool) :
    isRunStartMem f = fun y ↦ f y && (decide (y = 0) || !(f (y - 1))) := by rfl

/-- Evaluation of `isRunStartMem`. -/
@[simp] theorem isRunStartMem_apply (f : ℕ → Bool) (y : ℕ) :
    isRunStartMem f y = (f y && (decide (y = 0) || !(f (y - 1)))) := by rfl

/-- Number of maximal true runs of `f` on `0, ..., m - 1`. -/
def runCountMem (f : ℕ → Bool) (m : ℕ) : ℕ := ((List.range m).filter (isRunStartMem f)).length

/-- Unfolded definition of `runCountMem`. -/
theorem runCountMem_def (f : ℕ → Bool) (m : ℕ) :
    runCountMem f m = ((List.range m).filter (isRunStartMem f)).length := by rfl

/-- Number of elements in the second maximal true run of `f` on `0, ..., m - 1`. -/
def secondRunCardMem (f : ℕ → Bool) (m : ℕ) : ℕ :=
  ((List.range m).filter fun y ↦ f y && decide (runCountMem f (y + 1) = 2)).length

/-- Unfolded definition of `secondRunCardMem`. -/
theorem secondRunCardMem_def (f : ℕ → Bool) (m : ℕ) :
    secondRunCardMem f m =
      ((List.range m).filter fun y ↦ f y && decide (runCountMem f (y + 1) = 2)).length := by rfl

/-- Boolean check that the second maximal true run of `f` on `0, ..., m - 1` has size `1`. -/
def secondRunCardOneMem (f : ℕ → Bool) (m : ℕ) : Bool := decide (secondRunCardMem f m = 1)

/-- Unfolded definition of `secondRunCardOneMem`. -/
theorem secondRunCardOneMem_def (f : ℕ → Bool) (m : ℕ) :
    secondRunCardOneMem f m = decide (secondRunCardMem f m = 1) := by rfl

/-- Evaluation of `secondRunCardOneMem`. -/
@[simp] theorem secondRunCardOneMem_apply (f : ℕ → Bool) (m : ℕ) :
    secondRunCardOneMem f m = decide (secondRunCardMem f m = 1) := by rfl

private lemma length_filter_range_lt_eq_card_fin {m r : ℕ} (hr : r ≤ m) (q : ℕ → Bool)
    (p : Fin m → Bool) (hpq : ∀ i (hi : i < m), q i = p ⟨i, hi⟩) :
    ((List.range r).filter q).length =
      (Finset.univ.filter fun i : Fin m ↦ i.val < r ∧ p i = true).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hm : r < m := by omega
    rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
    have hset : (Finset.univ.filter fun i : Fin m ↦ i.val < r + 1 ∧ p i = true) =
        (if p ⟨r, hm⟩ then insert ⟨r, hm⟩ else id)
          (Finset.univ.filter fun i : Fin m ↦ i.val < r ∧ p i = true) := by
      split_ifs with hp <;> ext i <;> simp only [Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, id_eq, Fin.ext_iff]
      · exact ⟨fun ⟨h1, h2⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp h1).elim
          (fun h ↦ Or.inr ⟨h, h2⟩) Or.inl,
          by rintro (rfl | ⟨h1, h2⟩); exacts [⟨Nat.lt_succ_self _, hp⟩, ⟨by omega, h2⟩]⟩
      · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp h1).elim id
          fun heq ↦ absurd ((Fin.ext heq : i = ⟨r, hm⟩) ▸ h2) hp, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    rw [hset]; by_cases hq : q r = true
    · have hp : p ⟨r, hm⟩ = true := (hpq r hm).symm.trans hq
      simp [hq, hp, Finset.card_insert_of_notMem]
    · have hp : p ⟨r, hm⟩ = false := Bool.eq_false_iff.mpr fun h ↦ hq ((hpq r hm).trans h)
      simp [hq, hp]

private lemma length_filter_range_eq_card_fin {m : ℕ} (q : ℕ → Bool) (p : Fin m → Bool)
    (hpq : ∀ i (hi : i < m), q i = p ⟨i, hi⟩) :
    ((List.range m).filter q).length = (Finset.univ.filter fun i : Fin m ↦ p i = true).card := by
  simpa [Fin.isLt] using length_filter_range_lt_eq_card_fin le_rfl q p hpq

private lemma isRunStartMem_eq_blockStart {m : ℕ} (S : Finset (Fin m)) (f : ℕ → Bool)
    (hf : ∀ i (hi : i < m), f i = decide (⟨i, hi⟩ ∈ S)) {i : ℕ} (hi : i < m) :
    isRunStartMem f i = decide (⟨i, hi⟩ ∈ S ∧ ∀ p : Fin m, p.val + 1 = i → p ∉ S) := by
  rw [isRunStartMem, hf i hi]
  by_cases h0 : i = 0
  · subst h0; simp
  · have hlt : i - 1 < m := by omega
    simp only [h0, decide_false, Bool.false_or, hf (i - 1) hlt]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    let q : Fin m := ⟨i - 1, hlt⟩
    have hq : q.val = i - 1 := rfl
    exact and_congr_right fun _ ↦
      ⟨fun h p hp ↦ (Fin.ext (by omega : p.val = q.val) : p = q) ▸ h,
        fun h ↦ h q (by omega)⟩

/-- `runCountMem f m` equals the number of maximal contiguous blocks of `S`. -/
theorem runCountMem_eq_length_blocks {m : ℕ} (S : Finset (Fin m)) (f : ℕ → Bool)
    (hf : ∀ i (hi : i < m), f i = decide (⟨i, hi⟩ ∈ S)) :
    runCountMem f m = (blocks S).length := by
  rw [runCountMem, blocks_def, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange m).filter _), length_filter_range_eq_card_fin _
    (fun a : Fin m ↦ decide (a ∈ S ∧ ∀ p : Fin m, p.val + 1 = a.val → p ∉ S))
    fun i hi ↦ isRunStartMem_eq_blockStart S f hf hi]
  congr 1; ext a; simp

private lemma runCountMem_succ_of_mem_blocks {m : ℕ} {S : Finset (Fin m)} (f : ℕ → Bool)
    (hf : ∀ i (hi : i < m), f i = decide (⟨i, hi⟩ ∈ S)) {j : ℕ} (hj : j < (blocks S).length)
    {y : Fin m} (hy : y ∈ (blocks S)[j]'hj) : runCountMem f (y.val + 1) = j + 1 := by
  rw [runCountMem, length_filter_range_lt_eq_card_fin y.isLt _
    (fun a : Fin m ↦ decide (a ∈ S ∧ ∀ p : Fin m, p.val + 1 = a.val → p ∉ S))
    fun i hi ↦ isRunStartMem_eq_blockStart S f hf hi,
    ← Fintype.card_fin (j + 1), ← Finset.card_univ (α := Fin (j + 1))]
  symm; refine Finset.card_bij (fun (r : Fin (j + 1)) _ ↦ ((blocks S)[r.val]'(by omega)).min'
      (getElem_blocks_nonempty r.val (by omega))) (fun r _ ↦ ?_) (fun r₁ _ r₂ _ heq ↦ ?_)
    fun a ha ↦ ?_
  · have hr : r.val < (blocks S).length := by omega
    have hne := getElem_blocks_nonempty r.val hr
    have hmin_le : (((blocks S)[r.val]'hr).min' hne).val < y.val + 1 := by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp r.isLt) with h | h
      · have hyr : y ∈ (blocks S)[r.val]'hr := by simpa [h] using hy
        have := Fin.le_def.mp (Finset.min'_le _ y hyr); omega
      · have := val_add_one_lt_of_lt_blocks h hj (Finset.min'_mem _ hne) hy; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin_le, decide_eq_true ⟨getElem_blocks_subset
      _ hr (Finset.min'_mem _ hne), fun p hp hpS ↦ ?_⟩⟩
    have hmin_pos : 1 ≤ (((blocks S)[r.val]'hr).min' hne).val := by omega
    have hp_eq : p = ⟨(((blocks S)[r.val]'hr).min' hne).val - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact pred_min'_getElem_blocks_notMem hr hmin_pos (hp_eq ▸ hpS)
  · by_contra hne; wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
    · exact this r₂ (Finset.mem_univ r₂) r₁ (Finset.mem_univ r₁) heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
    have h1 := val_add_one_lt_of_lt_blocks hlt (by omega : r₂.val < (blocks S).length)
      (Finset.min'_mem _ (getElem_blocks_nonempty r₁.val (by omega)))
      (Finset.min'_mem _ (getElem_blocks_nonempty r₂.val (by omega)))
    rw [heq] at h1; omega
  · obtain ⟨_, hay, hap⟩ := Finset.mem_filter.mp ha; rw [decide_eq_true_eq] at hap
    obtain ⟨r, hr, haBr⟩ := mem_blocks_index_of_mem hap.1
    have hrj : r < j + 1 := by
      by_contra hge; have := val_add_one_lt_of_lt_blocks (by omega : j < r) hr hy haBr; omega
    refine ⟨⟨r, hrj⟩, Finset.mem_univ _, le_antisymm (Finset.min'_le _ _ haBr) ?_⟩
    rw [Finset.le_min'_iff]; intro z hz; by_contra hlt; push Not at hlt
    have hza : z.val < a.val := Fin.lt_def.mp hlt
    have ha_pos : 1 ≤ a.val := by omega
    have hcont := (isContiguousFinset_def _).mp (getElem_blocks_isContiguousFinset r hr)
    exact hap.2 ⟨a.val - 1, by omega⟩ (by dsimp; omega) (getElem_blocks_subset r hr
      (hcont.2 hz haBr (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (Nat.sub_le _ 1))))

/-- `secondRunCardMem f m` equals `block1Card S`. -/
theorem secondRunCardMem_eq_block1Card {m : ℕ} (S : Finset (Fin m)) (f : ℕ → Bool)
    (hf : ∀ i (hi : i < m), f i = decide (⟨i, hi⟩ ∈ S)) :
    secondRunCardMem f m = block1Card S := by
  rw [secondRunCardMem, length_filter_range_eq_card_fin _
    (fun y : Fin m ↦ f y.val && decide (runCountMem f (y.val + 1) = 2)) fun _ _ ↦ rfl]
  by_cases hlen : 1 < (blocks S).length
  · rw [block1Card, show (blocks S).getD 1 ∅ = (blocks S)[1]'hlen by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]]
    congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq, hf y.val y.isLt]
    refine ⟨fun ⟨hyS, hc⟩ ↦ ?_, fun hyB ↦
      ⟨getElem_blocks_subset 1 hlen hyB, runCountMem_succ_of_mem_blocks f hf hlen hyB⟩⟩
    obtain ⟨j, hj, hyB⟩ := mem_blocks_index_of_mem hyS
    have hrc := runCountMem_succ_of_mem_blocks f hf hj hyB
    rw [hrc] at hc
    obtain rfl : j = 1 := by omega
    exact hyB
  · rw [block1Card, show (blocks S).getD 1 ∅ = ∅ by simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : (blocks S).length ≤ 1)], Finset.card_empty,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _; simp only [Bool.and_eq_true, decide_eq_true_eq, hf y.val y.isLt]
    rintro ⟨hyS, hc⟩; obtain ⟨j, hj, hyB⟩ := mem_blocks_index_of_mem hyS
    have hrc := runCountMem_succ_of_mem_blocks f hf hj hyB
    rw [hrc] at hc
    omega

private def countPrefixLoop {n : ℕ} (T : Finset (Fin n)) : ℕ × ℕ :=
  let r := (List.range n).foldl (fun (st : Bool × ℕ × ℕ) i ↦
    if h : st.1 && decide (i < n) then
      if decide (⟨i, of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩ ∈ T) then
        (true, st.2.1 + 1, st.2.2 + 1)
      else (false, st.2.1, st.2.2 + 1)
    else (false, st.2.1, st.2.2 + 1)) (true, 0, 0)
  (r.2.1, r.2.2)

private lemma countPrefixLoop_spec {n : ℕ} (T : Finset (Fin n)) :
    countPrefixLoop T = ((FlaggedWeyl.initialPrefixFinset T).card, n) := by
  let p := (FlaggedWeyl.initialPrefixFinset T).card
  have hp_le : p ≤ n := FlaggedWeyl.card_initialPrefixFinset_le T
  let step (st : Bool × ℕ × ℕ) (i : ℕ) :=
    if h : st.1 && decide (i < n) then
      if decide (⟨i, of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩ ∈ T) then
        (true, st.2.1 + 1, st.2.2 + 1)
      else (false, st.2.1, st.2.2 + 1)
    else (false, st.2.1, st.2.2 + 1)
  have hinv : ∀ r ≤ n, (List.range r).foldl step (true, 0, 0) =
      (decide (r ≤ p), min r p, r) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only [step]
      have hr_lt : r < n := by omega
      rcases lt_trichotomy r p with hlt | rfl | hgt
      · have hrT : (⟨r, hr_lt⟩ : Fin n) ∈ T := FlaggedWeyl.initialPrefixFinset_subset T
          ((FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt T ⟨r, hr_lt⟩).mpr hlt)
        have hc : (decide (r ≤ p) && decide (r < n)) = true := by simp [hlt.le, hr_lt]
        rw [dite_eq_left_of_eq_true (eq_true hc)]
        simp [hrT, Nat.succ_le_of_lt hlt, min_eq_left hlt.le]
      · have hnot : (⟨p, hr_lt⟩ : Fin n) ∉ T := fun hm ↦ by
          have := (FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt T ⟨p, hr_lt⟩).mp
            (FlaggedWeyl.mem_initialPrefixFinset_iff.mpr fun j hj ↦
              (eq_or_lt_of_le hj).elim (· ▸ hm) fun hjl ↦
                FlaggedWeyl.initialPrefixFinset_subset T
                  ((FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt T j).mpr (Fin.lt_def.mp hjl)))
          dsimp [p] at this; omega
        have hc : (decide (p ≤ p) && decide (p < n)) = true := by simp [hr_lt]
        rw [dite_eq_left_of_eq_true (eq_true hc)]
        simp [hnot, show ¬ (p + 1 ≤ p) by omega]
      · have hc : ¬ (decide (r ≤ p) && decide (r < n)) = true := by simp; omega
        rw [dite_eq_right_of_eq_false (eq_false hc)]
        simp [show ¬ (r + 1 ≤ p) by omega, min_eq_right hgt.le,
          min_eq_right (by omega : p ≤ r + 1)]
  dsimp only [countPrefixLoop]
  change ((List.range n).foldl step (true, 0, 0)).2 = (p, n)
  rw [hinv n le_rfl, min_eq_right hp_le]

private def scanBlockLoop (f : ℕ → Bool) (m : ℕ) : ℕ × ℕ × ℕ :=
  let r := (List.range m).foldl (fun (st : Bool × ℕ × ℕ × ℕ) (y : ℕ) ↦
    if f y then
      let cnt' := if st.1 then st.2.1 else st.2.1 + 1
      (true, cnt', (if cnt' == 2 then st.2.2.1 + 1 else st.2.2.1), st.2.2.2 + 1)
    else (false, st.2.1, st.2.2.1, st.2.2.2 + 1)) (false, 0, 0, 0)
  (r.2.1, r.2.2.1, r.2.2.2)

private lemma scanBlockLoop_spec (f : ℕ → Bool) (m : ℕ) :
    scanBlockLoop f m = (runCountMem f m, secondRunCardMem f m, m) := by
  let step (st : Bool × ℕ × ℕ × ℕ) (y : ℕ) :=
    if f y then
      let cnt' := if st.1 then st.2.1 else st.2.1 + 1
      (true, cnt', (if cnt' == 2 then st.2.2.1 + 1 else st.2.2.1), st.2.2.2 + 1)
    else (false, st.2.1, st.2.2.1, st.2.2.2 + 1)
  have hinv : ∀ r, (List.range r).foldl step (false, 0, 0, 0) =
      ((match r with | 0 => false | k + 1 => f k), runCountMem f r, secondRunCardMem f r, r) := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have hr : runCountMem f (r + 1) =
          runCountMem f r + if isRunStartMem f r then 1 else 0 := by
        simp only [runCountMem, List.range_succ, List.filter_append, List.length_append,
          List.filter_cons, List.filter_nil]
        split_ifs <;> simp
      have hs : secondRunCardMem f (r + 1) =
          secondRunCardMem f r + if f r && decide (runCountMem f (r + 1) = 2) then 1 else 0 := by
        simp only [secondRunCardMem, List.range_succ, List.filter_append, List.length_append,
          List.filter_cons, List.filter_nil]
        split_ifs <;> simp
      dsimp only [step]; cases hfr : f r
      · simp [isRunStartMem, hfr] at hr hs; simp [hr, hs]
      · cases r with
        | zero =>
          have hrc0 : runCountMem f 0 = 0 := by simp [runCountMem]
          simp [isRunStartMem, hfr, hrc0] at hr hs
          simp [hr, hs, hrc0]
        | succ k =>
          cases hfk : f k
          · have hr' : runCountMem f (k + 1 + 1) = runCountMem f (k + 1) + 1 := by
              simpa [isRunStartMem, hfr, hfk] using hr
            rw [hr'] at hs
            simp only [hfr, hfk, Bool.false_eq_true, ↓reduceIte, hs, Bool.true_and,
              decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq, true_and]
            exact ⟨hr'.symm, by split_ifs <;> simp⟩
          · have hr' : runCountMem f (k + 1 + 1) = runCountMem f (k + 1) := by
              simpa [isRunStartMem, hfr, hfk] using hr
            rw [hr'] at hs
            simp only [hfr, hfk, ↓reduceIte, hs, Bool.true_and, decide_eq_true_eq, beq_iff_eq,
              Prod.mk.injEq, true_and]
            exact ⟨hr'.symm, by split_ifs <;> simp⟩
  have h := congrArg (fun x ↦ (x.2.1, x.2.2.1, x.2.2.2)) (hinv m)
  exact h

/-- Stage 4 step-counted procedure checking the coloop-shifted block/gap condition of `T` in
`≤ 3 * n` steps. -/
def isThresholdBlockSpecWithCount {n : ℕ} (T : Finset (Fin n)) : Bool × ℕ :=
  let pref := countPrefixLoop T
  let c := pref.1; let m := n - c
  let inT' (y : ℕ) : Bool := if h : y < m then decide (⟨y + c, by omega⟩ ∈ T) else false
  let bStats := scanBlockLoop inT' m
  let gStats := scanBlockLoop (fun y ↦ !(inT' y)) m
  let ok := decide (bStats.1 ≤ 2) ||
    (decide (bStats.1 = 3) && (decide (bStats.2.1 = 1) || decide (gStats.2.1 = 1)))
  (ok, pref.2 + bStats.2.2 + gStats.2.2)

/-- Equivalence and `≤ 3 * n` step bound for `isThresholdBlockSpecWithCount`. -/
theorem isThresholdBlockSpecWithCount_spec {n : ℕ} (T : Finset (Fin n)) :
    (isThresholdBlockSpecWithCount T).1 = isThresholdBlockSpec T ∧
      (isThresholdBlockSpecWithCount T).2 ≤ 3 * n := by
  dsimp only [isThresholdBlockSpecWithCount, isThresholdBlockSpec]
  have hpf := countPrefixLoop_spec T
  have hpf1 : (countPrefixLoop T).1 = (FlaggedWeyl.initialPrefixFinset T).card :=
    congrArg Prod.fst hpf
  have hpf2 : (countPrefixLoop T).2 = n := congrArg Prod.snd hpf
  set c := (countPrefixLoop T).1
  let inT' (y : ℕ) : Bool := if h : y < n - c then decide (⟨y + c, by omega⟩ ∈ T) else false
  have hmc : n - c = n - (FlaggedWeyl.initialPrefixFinset T).card := by rw [hpf1]
  have hmem : ∀ i (hi : i < n - (FlaggedWeyl.initialPrefixFinset T).card),
      inT' i = decide (⟨i, hi⟩ ∈ FlaggedWeyl.reducedColoopShift T) := fun i hi ↦ by
    have hic : i < n - c := hmc ▸ hi
    simp only [inT', dite_eq_left_of_eq_true (eq_true hic), FlaggedWeyl.mem_reducedColoopShift_iff,
      FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset, Finset.mem_sdiff,
      FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt]
    have hle : ¬ i + (FlaggedWeyl.initialPrefixFinset T).card <
        (FlaggedWeyl.initialPrefixFinset T).card := by omega
    have hadd : (⟨i + c, by omega⟩ : Fin n) =
        ⟨i + (FlaggedWeyl.initialPrefixFinset T).card, by omega⟩ := Fin.ext (by simp [hpf1])
    rw [hadd]
    simp only [hle, not_false_eq_true, and_true]
  have hmemC : ∀ i (hi : i < n - (FlaggedWeyl.initialPrefixFinset T).card),
      (!inT' i) = decide (⟨i, hi⟩ ∈ Finset.univ \ FlaggedWeyl.reducedColoopShift T) :=
    fun i hi ↦ by
      rw [hmem i hi]
      by_cases hm : (⟨i, hi⟩ : Fin (n - (FlaggedWeyl.initialPrefixFinset T).card)) ∈
        FlaggedWeyl.reducedColoopShift T <;> simp [hm]
  have hT_eq : (blocks (FlaggedWeyl.reducedColoopShift T)).length = runCountMem inT' (n - c) ∧
      block1Card (FlaggedWeyl.reducedColoopShift T) = secondRunCardMem inT' (n - c) ∧
      gap1Card (FlaggedWeyl.reducedColoopShift T) =
        secondRunCardMem (fun y ↦ !(inT' y)) (n - c) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmc, ← runCountMem_eq_length_blocks (FlaggedWeyl.reducedColoopShift T) inT' hmem]
    · rw [hmc, ← secondRunCardMem_eq_block1Card (FlaggedWeyl.reducedColoopShift T) inT' hmem]
    · rw [hmc, gap1Card_def, gaps_eq_blocks_sdiff, ← block1Card_def,
        ← secondRunCardMem_eq_block1Card _ (fun y ↦ !(inT' y)) hmemC]
  rw [scanBlockLoop_spec, scanBlockLoop_spec, hpf2, ← hT_eq.1, ← hT_eq.2.1, ← hT_eq.2.2]
  dsimp only
  exact ⟨rfl, by omega⟩

/-- Exact characterization of `isThresholdBlockSpec T = true`. -/
theorem isThresholdBlockSpec_eq_true_iff {n : ℕ} (T : Finset (Fin n)) :
    isThresholdBlockSpec T = true ↔
      let T' := FlaggedWeyl.reducedColoopShift T
      (blocks T').length ≤ 2 ∨
        ((blocks T').length = 3 ∧ (block1Card T' = 1 ∨ gap1Card T' = 1)) := by
  simp [isThresholdBlockSpec]

/-- Explicit 4-stage threshold-matroid decision algorithm returning `(isThreshold, steps)`. -/
def thresholdMatroidAlgo {n : ℕ} (bases : List (Finset (Fin n))) : Bool × ℕ :=
  let r1 := stage1ShiftedTest bases
  if !r1.1 then (false, r1.2)
  else
    let r2 := stage2VicinalOrder bases; let r3 := extractDefiningBasisWithCount bases r2.1
    let r4 := isThresholdBlockSpecWithCount r3.1
    (r4.1, r1.2 + r2.2 + r3.2 + r4.2)

/-- Combined `O(m^2 k^2 + n log n)` step bound for `thresholdMatroidAlgo`. -/
theorem thresholdMatroidAlgo_steps_le {n k : ℕ} (hk : 0 < k) (bases : List (Finset (Fin n)))
    (hcard : ∀ B ∈ bases, B.card = k) :
    (thresholdMatroidAlgo bases).2 ≤
      16 * (bases.length * bases.length * k * k + n * (Nat.clog 2 n + 1) + 1) := by
  dsimp only [thresholdMatroidAlgo]; have hs1 := stage1ShiftedTest_steps_le bases hcard
  split_ifs with h1; · omega
  · have hnb_le : (buildNbhdsWithCount bases).2.2 ≤ bases.length * bases.length * k * k := by
      rw [buildNbhdsWithCount, (buildNbhds_fold_spec bases (fun _ ↦ ∅, fun _ ↦ ∅, 0)).2.2,
        Nat.zero_add]
      have hm_le : (bases.map Finset.card).sum ≤ bases.length * k :=
        (List.sum_le_sum fun B hB ↦ (hcard B hB).le).trans (by simp)
      rcases Nat.eq_zero_or_pos bases.length with hm0 | hmpos
      · simp [hm0] at hm_le ⊢; omega
      · calc (bases.map Finset.card).sum ≤ bases.length * k := hm_le
          _ ≤ (bases.length * bases.length) * (k * k) :=
            Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hmpos) (Nat.le_mul_of_pos_right _ hk)
          _ = bases.length * bases.length * k * k := by ring
    have hsort : (mergeSortWithCount (vicinalLeFromNbhds
        (buildNbhdsWithCount bases).1 (buildNbhdsWithCount bases).2.1) (List.finRange n)).2 ≤
        n * (Nat.clog 2 n + 1) := by
      simpa using mergeSortWithCount_count_le
        (vicinalLeFromNbhds (buildNbhdsWithCount bases).1 (buildNbhdsWithCount bases).2.1)
        (List.finRange n)
    have hr2 : (stage2VicinalOrder bases).2 ≤
        bases.length * bases.length * k * k + n * (Nat.clog 2 n + 1) :=
      Nat.add_le_add hnb_le hsort
    have hr3_le : (extractDefiningBasisWithCount bases (stage2VicinalOrder bases).1).2 ≤
        bases.length * bases.length * k * k := by
      rcases bases with _ | ⟨B₀, rest⟩; · simp [extractDefiningBasisWithCount]
      · obtain ⟨_, _, _, hr2', _⟩ := foldl_zipMaxWord_spec
          (stage2VicinalOrder (B₀ :: rest)).1 rest
          (fun B hB ↦ hcard B (List.mem_cons_of_mem B₀ hB)) (B₀.image _)
          (by rw [Finset.card_image_of_injective _ (stage2VicinalOrder (B₀ :: rest)).1.injective,
            hcard B₀ List.mem_cons_self]) 0
        dsimp only [extractDefiningBasisWithCount]; rw [hr2', Nat.zero_add]
        calc rest.length * k ≤ (B₀ :: rest).length * k := Nat.mul_le_mul_right k (by simp)
          _ ≤ ((B₀ :: rest).length * (B₀ :: rest).length) * (k * k) :=
            Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by simp)) (Nat.le_mul_of_pos_right _ hk)
          _ = (B₀ :: rest).length * (B₀ :: rest).length * k * k := by ring
    have hr4 := (isThresholdBlockSpecWithCount_spec
      (extractDefiningBasisWithCount bases (stage2VicinalOrder bases).1).1).2
    have hn_le : n ≤ n * (Nat.clog 2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega

/-- Exact correctness equivalence for `thresholdMatroidAlgo`. -/
theorem thresholdMatroidAlgo_eq_true_iff {n k : ℕ} (bases : List (Finset (Fin n)))
    (M : Matroid (Fin n)) (hME : M.E = Set.univ)
    (hbases : ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B ∈ bases)
    (hcard : ∀ B ∈ bases, B.card = k) :
    (thresholdMatroidAlgo bases).1 = true ↔
      M.IsShifted ∧ ∃ T : Finset (Fin n), M.IsIso (Matroid.lowerSchubertMatroid T) ∧
        let T' := FlaggedWeyl.reducedColoopShift T
        (blocks T').length ≤ 2 ∨
          ((blocks T').length = 3 ∧ (block1Card T' = 1 ∨ gap1Card T' = 1)) := by
  have hne : bases ≠ [] := by
    obtain ⟨B, hB⟩ := M.exists_isBase; let Bf := (Set.toFinite B).toFinset
    intro hemp; have := (hbases Bf).mp ((Set.toFinite B).coe_toFinset ▸ hB); simp [hemp] at this
  dsimp only [thresholdMatroidAlgo]
  by_cases hs1 : (stage1ShiftedTest bases).1 = true
  · have hsh := (stage1ShiftedTest_eq_true_iff bases M hME hbases).mp hs1
    obtain ⟨hiso, _⟩ := extractDefiningBasisWithCount_spec hne hcard M hME hbases
      (stage2VicinalOrder_mono bases M hME hbases hsh)
    simp only [hs1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let T := (extractDefiningBasisWithCount bases (stage2VicinalOrder bases).1).1
    have hs4 := (isThresholdBlockSpecWithCount_spec T).1
    change (isThresholdBlockSpecWithCount T).1 = true ↔ _
    simp only [hs4]
    rw [isThresholdBlockSpec_eq_true_iff]
    exact ⟨fun hT ↦ ⟨hsh, T, hiso, hT⟩, fun ⟨_, T₀, hiso₀, hT₀⟩ ↦
      ((lowerSchubertMatroid_isIso_iff_eq T T₀).mp (hiso.symm.trans hiso₀)) ▸ hT₀⟩
  · have hns : ¬ M.IsShifted := fun h ↦
      hs1 ((stage1ShiftedTest_eq_true_iff bases M hME hbases).mpr h)
    simp [Bool.eq_false_iff.mpr hs1, hns]

end Papers.arxiv_2408_07810

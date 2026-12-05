module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Twist
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enumeration of endhered patterns of size 2

This module formalizes the exact combinatorial enumeration results of Section 2.3 of Biane,
Hampikian, Kirgizov, and Nurligareev (`arXiv:2404.18802`): the three-term recurrence for
`a_{n,k} = patternDist pattern21 n k` (and `pattern12`), the binomial-column identity
`a_{n,k} = C(n - 1, k) * a_{n - k, 0}`, the second-order recurrences for `a_{n,0}` and
`a_{n,1}`, the inclusion-exclusion formula for `a_{n+1,0}`, and Table 1.

## Main declarations

* `Papers.arxiv_2404_18802.insertArc`, `Papers.arxiv_2404_18802.insertArcEquiv`:
  inserting a new arc `(0, q + 1)` into a size-`n` matching and the resulting bijection.
* `Papers.arxiv_2404_18802.patternDist_pattern21_succ_zero`,
  `Papers.arxiv_2404_18802.patternDist_pattern21_succ_succ`,
  `Papers.arxiv_2404_18802.patternDist_pattern21_recurrence_int`,
  `Papers.arxiv_2404_18802.patternDist_pattern12_succ_zero`,
  `Papers.arxiv_2404_18802.patternDist_pattern12_succ_succ`:
  Theorem 2.8.
* `Papers.arxiv_2404_18802.patternDist_pattern21_eq_choose_mul`:
  Lemma 2.9.
* `Papers.arxiv_2404_18802.patternDist_pattern21_zeroth_row_rec`:
  Corollary 2.10.
* `Papers.arxiv_2404_18802.patternDist_pattern21_first_row_rec`:
  Corollary 2.12.
* `Papers.arxiv_2404_18802.patternDist_pattern21_zeroth_row_sum`:
  Lemma 2.13.
* `Papers.arxiv_2404_18802.shiftedDist21`: shifted array `b_{n,k} = a_{n+1,k}`.
* `Papers.arxiv_2404_18802.table1_values`: exact verification of Table 1 (`n ≤ 6`).

## Source correspondence

* Theorem 2.8
* Table 1
* Lemma 2.9
* Corollary 2.10
* Corollary 2.12
* Lemma 2.13

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section ArcInsertion

/-- Maps an old vertex `y : Fin (2 * n)` into `Fin (2 * (n + 1))` after inserting a new arc
with left endpoint `0` and right endpoint `q + 1`: vertices `< q` shift by `+ 1`, and vertices
`≥ q` shift by `+ 2`. -/
def shiftVertex {n : ℕ} (q : Fin (2 * n + 1)) (y : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  if y.1 < q.1 then ⟨y.1 + 1, by omega⟩ else ⟨y.1 + 2, by omega⟩

/-- `shiftVertex q` is strictly monotone. -/
theorem shiftVertex_strictMono {n : ℕ} (q : Fin (2 * n + 1)) :
    StrictMono (shiftVertex q) := by
  intro a b hab
  rw [Fin.lt_def] at hab ⊢
  simp only [shiftVertex]
  split_ifs <;> dsimp <;> omega

/-- `shiftVertex q` is injective. -/
theorem shiftVertex_injective {n : ℕ} (q : Fin (2 * n + 1)) :
    Function.Injective (shiftVertex q) :=
  (shiftVertex_strictMono q).injective

/-- `shiftVertex q y` is never `0` and never `q + 1`. -/
theorem shiftVertex_ne {n : ℕ} (q : Fin (2 * n + 1)) (y : Fin (2 * n)) :
    shiftVertex q y ≠ ⟨0, by omega⟩ ∧ shiftVertex q y ≠ ⟨q.1 + 1, by omega⟩ := by
  simp only [shiftVertex]
  split_ifs <;> constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

/-- Equivalence between `Fin (2 * n)` and the complement of `{0, q + 1}` in `Fin (2 * (n + 1))`. -/
def shiftComplEquiv {n : ℕ} (q : Fin (2 * n + 1)) :
    Fin (2 * n) ≃ {x : Fin (2 * (n + 1)) // x ≠ ⟨0, by omega⟩ ∧ x ≠ ⟨q.1 + 1, by omega⟩} where
  toFun y := ⟨shiftVertex q y, shiftVertex_ne q y⟩
  invFun x :=
    if h : x.1.1 < q.1 + 1 then ⟨x.1.1 - 1, by
      have h0 : x.1.1 ≠ 0 := fun hz ↦ x.2.1 (Fin.ext hz)
      omega⟩
    else ⟨x.1.1 - 2, by
      have hq : x.1.1 ≠ q.1 + 1 := fun hq ↦ x.2.2 (Fin.ext hq)
      omega⟩
  left_inv y := by
    apply Fin.ext
    dsimp [shiftVertex]
    by_cases h : y.1 < q.1
    · simp only [h, ↓reduceIte]
      have h1 : y.1 + 1 < q.1 + 1 := by omega
      simp [h1]
    · simp only [h, ↓reduceIte]
      have h1 : ¬ (y.1 + 2 < q.1 + 1) := by omega
      simp [h1]
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    dsimp [shiftVertex]
    have h0 : x.1.1 ≠ 0 := fun hz ↦ x.2.1 (Fin.ext hz)
    have hq : x.1.1 ≠ q.1 + 1 := fun hq ↦ x.2.2 (Fin.ext hq)
    by_cases h : x.1.1 < q.1 + 1
    · simp only [h, ↓reduceDIte]
      have h1 : x.1.1 - 1 < q.1 := by omega
      simp only [h1, ↓reduceIte]
      omega
    · simp only [h, ↓reduceDIte]
      have h1 : ¬ (x.1.1 - 2 < q.1) := by omega
      simp only [h1, ↓reduceIte]
      omega

private theorem zero_ne_succ_fin {n : ℕ} (q : Fin (2 * n + 1)) :
    (⟨0, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨q.1 + 1, by omega⟩ := by
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

/-- Inserts a new arc `(0, q + 1)` into a matching `μ` of size `n` to produce a matching of size
`n + 1`. -/
def insertArc {n : ℕ} (q : Fin (2 * n + 1)) (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    TauCeti.PerfectMatching (Fin (2 * (n + 1))) :=
  TauCeti.PerfectMatching.extend (zero_ne_succ_fin q)
    (TauCeti.PerfectMatching.congr (shiftComplEquiv q) μ)

/-- `insertArc q μ` maps `0` to `q + 1`. -/
theorem insertArc_val_zero {n : ℕ} (q : Fin (2 * n + 1))
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (insertArc q μ).val ⟨0, by omega⟩ = ⟨q.1 + 1, by omega⟩ :=
  TauCeti.PerfectMatching.extend_apply_left (zero_ne_succ_fin q) _

/-- `insertArc q μ` maps `q + 1` to `0`. -/
@[simp]
theorem insertArc_val_right {n : ℕ} (q : Fin (2 * n + 1))
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (insertArc q μ).val ⟨q.1 + 1, by omega⟩ = ⟨0, by omega⟩ :=
  TauCeti.PerfectMatching.extend_apply_right (zero_ne_succ_fin q) _

/-- `insertArc q μ` acts on shifted vertices via `μ`. -/
@[simp]
theorem insertArc_val_shift {n : ℕ} (q : Fin (2 * n + 1))
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) (y : Fin (2 * n)) :
    (insertArc q μ).val (shiftVertex q y) = shiftVertex q (μ.val y) := by
  have h := TauCeti.PerfectMatching.extend_apply_of_mem (zero_ne_succ_fin q)
    (TauCeti.PerfectMatching.congr (shiftComplEquiv q) μ) (shiftVertex_ne q y)
  change (TauCeti.PerfectMatching.extend (zero_ne_succ_fin q)
    (TauCeti.PerfectMatching.congr (shiftComplEquiv q) μ)).val (shiftVertex q y) = _
  rw [h]
  have h1 : (⟨shiftVertex q y, shiftVertex_ne q y⟩ :
      {x : Fin (2 * (n + 1)) // x ≠ ⟨0, by omega⟩ ∧ x ≠ ⟨q.1 + 1, by omega⟩}) =
      shiftComplEquiv q y := rfl
  rw [h1, TauCeti.PerfectMatching.congr_val_apply_apply]
  rfl

/-- Bijection between `(q, μ)` and size-`(n + 1)` matchings via `insertArc`. -/
def insertArcEquiv (n : ℕ) :
    (Fin (2 * n + 1) × TauCeti.PerfectMatching (Fin (2 * n))) ≃
      TauCeti.PerfectMatching (Fin (2 * (n + 1))) where
  toFun p := insertArc p.1 p.2
  invFun ν :=
    let h0 : 0 < (ν.val ⟨0, by omega⟩).1 := by
      have hne := ν.apply_ne ⟨0, by omega⟩
      have hv : (ν.val ⟨0, by omega⟩).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      omega
    let q : Fin (2 * n + 1) := ⟨(ν.val ⟨0, by omega⟩).1 - 1, by omega⟩
    have hq : ν.val ⟨0, by omega⟩ = ⟨q.1 + 1, by omega⟩ :=
      Fin.ext (by change (ν.val ⟨0, by omega⟩).1 = (ν.val ⟨0, by omega⟩).1 - 1 + 1; omega)
    (q, TauCeti.PerfectMatching.congr (shiftComplEquiv q).symm (ν.restrict hq))
  left_inv p := by
    rcases p with ⟨q, μ⟩
    have h0val : ((insertArc q μ).val ⟨0, by omega⟩).1 = q.1 + 1 :=
      congrArg Fin.val (insertArc_val_zero q μ)
    have hq : (⟨((insertArc q μ).val ⟨0, by omega⟩).1 - 1, by omega⟩ : Fin (2 * n + 1)) = q :=
      Fin.ext (by change ((insertArc q μ).val ⟨0, by omega⟩).1 - 1 = q.1; omega)
    refine Prod.ext hq ?_
    apply Subtype.ext
    apply Equiv.ext
    intro y
    have h1 : ∀ (q' : Fin (2 * n + 1))
        (hq' : (insertArc q μ).val ⟨0, by omega⟩ = ⟨q'.1 + 1, by omega⟩),
        q' = q → (TauCeti.PerfectMatching.congr (shiftComplEquiv q').symm
          ((insertArc q μ).restrict hq')).val y = μ.val y := by
      intro q' hq' hqq
      subst hqq
      apply (shiftComplEquiv q').injective
      rw [TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      apply Subtype.ext
      have hr := TauCeti.PerfectMatching.restrict_apply_coe (insertArc q' μ) hq'
        (shiftComplEquiv q' y)
      exact hr.trans (insertArc_val_shift q' μ y)
    exact h1 _ _ hq
  right_inv ν := by
    let h0 : 0 < (ν.val ⟨0, by omega⟩).1 := by
      have hne := ν.apply_ne ⟨0, by omega⟩
      have hv : (ν.val ⟨0, by omega⟩).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      omega
    let q : Fin (2 * n + 1) := ⟨(ν.val ⟨0, by omega⟩).1 - 1, by omega⟩
    have hq : ν.val ⟨0, by omega⟩ = ⟨q.1 + 1, by omega⟩ :=
      Fin.ext (by change (ν.val ⟨0, by omega⟩).1 = (ν.val ⟨0, by omega⟩).1 - 1 + 1; omega)
    change insertArc q (TauCeti.PerfectMatching.congr (shiftComplEquiv q).symm
      (ν.restrict hq)) = ν
    rw [insertArc, TauCeti.PerfectMatching.congr_trans, Equiv.symm_trans_self,
      TauCeti.PerfectMatching.congr_refl, TauCeti.PerfectMatching.extend_restrict]

@[simp]
theorem insertArcEquiv_apply {n : ℕ} (q : Fin (2 * n + 1))
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    insertArcEquiv n (q, μ) = insertArc q μ := by rfl

/-- The unique creating insertion position for a nonempty matching `μ` (`n ≥ 1`): placing the new
arc's right end immediately after `μ(0)`. -/
def creatingPos {n : ℕ} (hn : 1 ≤ n) (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    Fin (2 * n + 1) :=
  ⟨(μ.val ⟨0, by omega⟩).1 + 1, by omega⟩

/-- The set of destroying insertion positions for `μ`: placing the new arc's right end either
between `i` and `i + 1` (i.e. at `q = i + 1`) or between `μ(i + 1)` and `μ(i)` (i.e. at
`q = μ(i)`), for some `pattern21` occurrence starting at `i`. -/
def destroyingPosSet {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    Finset (Fin (2 * n + 1)) :=
  ((Finset.univ.filter (isPattern21Start μ)).image
      fun i : Fin (2 * n) ↦ (⟨i.1 + 1, by omega⟩ : Fin (2 * n + 1))) ∪
  ((Finset.univ.filter (isPattern21Start μ)).image
      fun i : Fin (2 * n) ↦ (⟨(μ.val i).1, by omega⟩ : Fin (2 * n + 1)))

/-- For `n ≥ 1`, `creatingPos hn μ` is never in `destroyingPosSet μ`. -/
theorem creatingPos_notMem_destroyingPosSet {n : ℕ} (hn : 1 ≤ n)
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    creatingPos hn μ ∉ destroyingPosSet μ := by
  simp only [destroyingPosSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, not_or, not_exists, not_and]
  constructor
  · intro i hi heq
    have hv := congrArg Fin.val heq
    dsimp [creatingPos] at hv
    have hi0 : i = μ.val ⟨0, by omega⟩ := Fin.ext (by omega)
    have his : isStart μ i := by
      rcases (isPattern21Start_def μ i).mp hi with ⟨hi1, hlt, hμ⟩
      rw [isStart_iff, Fin.lt_def]; omega
    have hie : isEnd μ i := by
      rw [hi0, isEnd_apply_iff_isStart, isStart_iff, Fin.lt_def]
      have hne := μ.apply_ne ⟨0, by omega⟩
      have h0 : (μ.val ⟨0, by omega⟩).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      dsimp; omega
    exact (isStart_iff_not_isEnd μ i).mp his hie
  · intro i hi heq
    have hv := congrArg Fin.val heq
    dsimp [creatingPos] at hv
    rcases (isPattern21Start_def μ i).mp hi with ⟨hi1, hlt, hμ⟩
    have hμ0 : μ.val ⟨0, by omega⟩ = μ.val ⟨i.1 + 1, hi1⟩ := Fin.ext (by omega)
    have h0 := μ.val.injective hμ0
    have := congrArg Fin.val h0
    dsimp at this
    omega

/-- There are exactly `2 * occurrenceCount μ pattern21` destroying positions for `μ`. -/
theorem card_destroyingPosSet {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (destroyingPosSet μ).card = 2 * occurrenceCount μ pattern21 := by
  rw [destroyingPosSet, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, occurrenceCount_pattern21_eq_card_start]
  · omega
  · intro a b hab
    have := congrArg Fin.val hab
    dsimp at this
    exact μ.val.injective (Fin.ext this)
  · intro a b hab
    have := congrArg Fin.val hab
    dsimp at this
    exact Fin.ext (by omega)
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨b, hb, hba⟩
    have hv := congrArg Fin.val hba
    dsimp at hv
    have ha' := (isPattern21Start_def μ a).mp (Finset.mem_filter.mp ha).2
    have hb' := (isPattern21Start_def μ b).mp (Finset.mem_filter.mp hb).2
    rcases ha' with ⟨ha1, halta, _⟩
    rcases hb' with ⟨hb1, hltb, hμb⟩
    have hstart : isStart μ ⟨a.1 + 1, ha1⟩ := by
      rw [isStart_iff, Fin.lt_def]; exact halta
    have hend : isEnd μ (μ.val b) := by
      rw [isEnd_apply_iff_isStart, isStart_iff, Fin.lt_def]; omega
    have heq : (⟨a.1 + 1, ha1⟩ : Fin (2 * n)) = μ.val b := Fin.ext hv.symm
    rw [heq] at hstart
    exact (isStart_iff_not_isEnd μ (μ.val b)).mp hstart hend

private theorem isPattern21Start_insertArc_shift_iff {n : ℕ} (q : Fin (2 * n + 1))
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    isPattern21Start (insertArc q μ) (shiftVertex q i) ↔
      isPattern21Start μ i ∧ q.1 ≠ i.1 + 1 ∧ q.1 ≠ (μ.val i).1 := by
  constructor
  · intro h
    rcases (isPattern21Start_def _ _).mp h with ⟨hs1, hlt, heq⟩
    have hneq_i : q.1 ≠ i.1 + 1 := by
      intro hqi
      have hsi : (shiftVertex q i).1 = i.1 + 1 := by
        simp only [shiftVertex]
        have : i.1 < q.1 := by omega
        simp [this]
      have hnext : (⟨(shiftVertex q i).1 + 1, hs1⟩ : Fin (2 * (n + 1))) = ⟨q.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hnext, insertArc_val_right] at hlt
      dsimp at hlt
      omega
    have hi1 : i.1 + 1 < 2 * n := by
      by_contra hge
      have hilast : i.1 = 2 * n - 1 := by omega
      by_cases hltq : i.1 < q.1
      · have hqval : q.1 = 2 * n := by omega
        have hsi : (shiftVertex q i).1 = 2 * n := by
          simp only [shiftVertex, hltq, ↓reduceIte]
          omega
        have hnext : (⟨(shiftVertex q i).1 + 1, hs1⟩ : Fin (2 * (n + 1))) = ⟨q.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hnext, insertArc_val_right] at hlt
        dsimp at hlt
        omega
      · have hsi : (shiftVertex q i).1 = 2 * n + 1 := by
          simp only [shiftVertex, hltq, ↓reduceIte]
          omega
        omega
    have hshift_next : (⟨(shiftVertex q i).1 + 1, hs1⟩ : Fin (2 * (n + 1))) =
        shiftVertex q ⟨i.1 + 1, hi1⟩ := by
      apply Fin.ext
      simp only [shiftVertex]
      by_cases h1 : i.1 < q.1
      · have h2 : i.1 + 1 < q.1 := by omega
        simp [h1, h2]
      · have h2 : ¬ (i.1 + 1 < q.1) := by omega
        simp [h1, h2]
    have hlt' : (shiftVertex q i).1 + 1 < (shiftVertex q (μ.val ⟨i.1 + 1, hi1⟩)).1 := by
      rwa [hshift_next, insertArc_val_shift] at hlt
    have heq' : (shiftVertex q (μ.val i)).1 = (shiftVertex q (μ.val ⟨i.1 + 1, hi1⟩)).1 + 1 := by
      have hA := congrArg Fin.val (insertArc_val_shift q μ i)
      have hB := congrArg Fin.val (insertArc_val_shift q μ ⟨i.1 + 1, hi1⟩)
      rw [hshift_next] at heq
      omega
    have hlt_orig : i.1 + 1 < (μ.val ⟨i.1 + 1, hi1⟩).1 := by
      have hlt_sv :
          (shiftVertex q ⟨i.1 + 1, hi1⟩).1 < (shiftVertex q (μ.val ⟨i.1 + 1, hi1⟩)).1 := by
        have hv : (shiftVertex q ⟨i.1 + 1, hi1⟩).1 = (shiftVertex q i).1 + 1 :=
          (congrArg Fin.val hshift_next).symm
        omega
      exact Fin.lt_def.mp ((shiftVertex_strictMono q).lt_iff_lt.mp (Fin.lt_def.mpr hlt_sv))
    have hμ_diff : (μ.val i).1 = (μ.val ⟨i.1 + 1, hi1⟩).1 + 1 ∧ q.1 ≠ (μ.val i).1 := by
      simp only [shiftVertex] at heq'
      split_ifs at heq' with h1 h2 h2 <;> dsimp at heq' <;> omega
    exact ⟨(isPattern21Start_def μ i).mpr ⟨hi1, hlt_orig, hμ_diff.1⟩, hneq_i, hμ_diff.2⟩
  · rintro ⟨hi, hqi, hqμ⟩
    rcases (isPattern21Start_def μ i).mp hi with ⟨hi1, hlt, heq⟩
    have hshift_succ : (shiftVertex q ⟨i.1 + 1, hi1⟩).1 = (shiftVertex q i).1 + 1 := by
      simp only [shiftVertex]
      by_cases h1 : i.1 < q.1
      · have h2 : i.1 + 1 < q.1 := by omega
        simp [h1, h2]
      · have h2 : ¬ (i.1 + 1 < q.1) := by omega
        simp [h1, h2]
    have hs1 : (shiftVertex q i).1 + 1 < 2 * (n + 1) := by
      rw [← hshift_succ]; exact (shiftVertex q ⟨i.1 + 1, hi1⟩).2
    rw [isPattern21Start_def]
    refine ⟨hs1, ?_, ?_⟩
    · have hfin : (⟨(shiftVertex q i).1 + 1, hs1⟩ : Fin (2 * (n + 1))) =
          shiftVertex q ⟨i.1 + 1, hi1⟩ := Fin.ext hshift_succ.symm
      rw [hfin, insertArc_val_shift]
      have hlt_fin : (⟨i.1 + 1, hi1⟩ : Fin (2 * n)) < μ.val ⟨i.1 + 1, hi1⟩ := Fin.lt_def.mpr hlt
      have hlt_sv := Fin.lt_def.mp (shiftVertex_strictMono q hlt_fin)
      omega
    · have hfin : (⟨(shiftVertex q i).1 + 1, hs1⟩ : Fin (2 * (n + 1))) =
          shiftVertex q ⟨i.1 + 1, hi1⟩ := Fin.ext hshift_succ.symm
      rw [hfin, insertArc_val_shift, insertArc_val_shift]
      simp only [shiftVertex]
      by_cases h1 : (μ.val i).1 < q.1
      · have h2 : (μ.val ⟨i.1 + 1, hi1⟩).1 < q.1 := by omega
        simp only [h1, h2, ↓reduceIte]
        omega
      · have h2 : ¬ ((μ.val ⟨i.1 + 1, hi1⟩).1 < q.1) := by omega
        simp only [h1, h2, ↓reduceIte]
        omega

private theorem isPattern21Start_insertArc_zero_iff {n : ℕ} (hn : 1 ≤ n) (q : Fin (2 * n + 1))
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    isPattern21Start (insertArc q μ) ⟨0, by omega⟩ ↔ q = creatingPos hn μ := by
  rw [isPattern21Start_def]
  constructor
  · rintro ⟨h1, hlt, heq⟩
    have h0v : ((insertArc q μ).val ⟨0, by omega⟩).1 = q.1 + 1 :=
      congrArg Fin.val (insertArc_val_zero q μ)
    have hq_pos : 0 < q.1 := by
      by_contra hq0
      have hqz : q.1 = 0 := by omega
      have hfin : (⟨1, h1⟩ : Fin (2 * (n + 1))) = ⟨q.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hrv : ((insertArc q μ).val ⟨1, h1⟩).1 = 0 := by
        rw [hfin, insertArc_val_right]
      omega
    have hshift0 : (⟨(⟨0, by omega⟩ : Fin (2 * (n + 1))).1 + 1, h1⟩ : Fin (2 * (n + 1))) =
        shiftVertex q ⟨0, by omega⟩ := by
      apply Fin.ext
      have h0q : (⟨0, by omega⟩ : Fin (2 * n)).1 < q.1 := hq_pos
      change 1 = (shiftVertex q ⟨0, by omega⟩).1
      simp only [shiftVertex, h0q, ↓reduceIte]
    have h1v : ((insertArc q μ).val ⟨(⟨0, by omega⟩ : Fin (2 * (n + 1))).1 + 1, h1⟩).1 =
        (shiftVertex q (μ.val ⟨0, by omega⟩)).1 := by
      rw [hshift0, insertArc_val_shift]
    have heq' : q.1 + 1 = (shiftVertex q (μ.val ⟨0, by omega⟩)).1 + 1 := by omega
    simp only [shiftVertex] at heq'
    split_ifs at heq' with hltμ
    · dsimp at heq'
      exact Fin.ext (by dsimp [creatingPos]; omega)
    · dsimp at heq'
      omega
  · rintro rfl
    have hq_pos : 0 < (creatingPos hn μ).1 := by dsimp [creatingPos]; omega
    have hμ0_lt : (μ.val ⟨0, by omega⟩).1 < (creatingPos hn μ).1 := by dsimp [creatingPos]; omega
    have h1 : (⟨0, by omega⟩ : Fin (2 * (n + 1))).1 + 1 < 2 * (n + 1) := by dsimp; omega
    have hshift0 : (⟨(⟨0, by omega⟩ : Fin (2 * (n + 1))).1 + 1, h1⟩ : Fin (2 * (n + 1))) =
        shiftVertex (creatingPos hn μ) ⟨0, by omega⟩ := by
      apply Fin.ext
      have h0q : (⟨0, by omega⟩ : Fin (2 * n)).1 < (creatingPos hn μ).1 := hq_pos
      change 1 = (shiftVertex (creatingPos hn μ) ⟨0, by omega⟩).1
      simp only [shiftVertex, h0q, ↓reduceIte]
    have h1v : ((insertArc (creatingPos hn μ) μ).val
        ⟨(⟨0, by omega⟩ : Fin (2 * (n + 1))).1 + 1, h1⟩).1 = (μ.val ⟨0, by omega⟩).1 + 1 := by
      rw [hshift0, insertArc_val_shift]
      simp [shiftVertex, hμ0_lt]
    have h0v : ((insertArc (creatingPos hn μ) μ).val ⟨0, by omega⟩).1 =
        (creatingPos hn μ).1 + 1 :=
      congrArg Fin.val (insertArc_val_zero (creatingPos hn μ) μ)
    refine ⟨h1, ?_, ?_⟩
    · have hne := μ.apply_ne ⟨0, by omega⟩
      have h0 : (μ.val ⟨0, by omega⟩).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      rw [h1v]
      dsimp
      omega
    · have hcval : (creatingPos hn μ).1 = (μ.val ⟨0, by omega⟩).1 + 1 := rfl
      rw [h0v, h1v, hcval]

private theorem not_isPattern21Start_insertArc_right {n : ℕ} (q : Fin (2 * n + 1))
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    ¬ isPattern21Start (insertArc q μ) ⟨q.1 + 1, by omega⟩ := by
  intro h
  rcases (isPattern21Start_def _ _).mp h with ⟨_, _, heq⟩
  have hrv : ((insertArc q μ).val ⟨q.1 + 1, by omega⟩).1 = 0 :=
    congrArg Fin.val (insertArc_val_right q μ)
  omega

/-- Exact change in `occurrenceCount · pattern21` under `insertArc q μ` for `n ≥ 1`:
1. `q = creatingPos hn μ` increases the count by `1`;
2. `q ∈ destroyingPosSet μ` decreases the count by `1`;
3. otherwise the count is unchanged. -/
theorem occurrenceCount_insertArc_pattern21 {n : ℕ} (hn : 1 ≤ n) (q : Fin (2 * n + 1))
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (q = creatingPos hn μ →
      occurrenceCount (insertArc q μ) pattern21 = occurrenceCount μ pattern21 + 1) ∧
    (q ∈ destroyingPosSet μ →
      occurrenceCount (insertArc q μ) pattern21 + 1 = occurrenceCount μ pattern21) ∧
    (q ≠ creatingPos hn μ → q ∉ destroyingPosSet μ →
      occurrenceCount (insertArc q μ) pattern21 = occurrenceCount μ pattern21) := by
  have hkept : (Finset.univ.filter (fun x : Fin (2 * (n + 1)) ↦
      isPattern21Start (insertArc q μ) x ∧ x ≠ ⟨0, by omega⟩)).card =
      (Finset.univ.filter (fun i : Fin (2 * n) ↦
        isPattern21Start μ i ∧ q.1 ≠ i.1 + 1 ∧ q.1 ≠ (μ.val i).1)).card := by
    refine Finset.card_bij (fun x hx ↦ (shiftComplEquiv q).symm ⟨x, ?_⟩) ?_ ?_ ?_
    · have hx' := (Finset.mem_filter.mp hx).2
      refine ⟨hx'.2, fun hq ↦ ?_⟩
      rw [hq] at hx'
      exact not_isPattern21Start_insertArc_right q μ hx'.1
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      let y := (shiftComplEquiv q).symm ⟨x, ⟨hx.2, fun hq ↦
        not_isPattern21Start_insertArc_right q μ (hq ▸ hx.1)⟩⟩
      have hsy : shiftVertex q y = x :=
        congrArg Subtype.val ((shiftComplEquiv q).apply_symm_apply _)
      exact (isPattern21Start_insertArc_shift_iff q μ y).mp (hsy ▸ hx.1)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (shiftComplEquiv q).symm.injective heq
      exact congrArg Subtype.val h1
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨shiftVertex q i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(isPattern21Start_insertArc_shift_iff q μ i).mpr hi, (shiftVertex_ne q i).1⟩
      · exact (shiftComplEquiv q).symm_apply_apply i
  have hsplit : occurrenceCount (insertArc q μ) pattern21 =
      (if q = creatingPos hn μ then 1 else 0) +
      (Finset.univ.filter (fun i : Fin (2 * n) ↦
        isPattern21Start μ i ∧ q.1 ≠ i.1 + 1 ∧ q.1 ≠ (μ.val i).1)).card := by
    rw [occurrenceCount_pattern21_eq_card_start, ← hkept]
    have h0_iff := isPattern21Start_insertArc_zero_iff hn q μ
    by_cases hq : q = creatingPos hn μ
    · have h0mem : (⟨0, by omega⟩ : Fin (2 * (n + 1))) ∈
          Finset.univ.filter (isPattern21Start (insertArc q μ)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h0_iff.mpr hq
      have herase : (Finset.univ.filter fun x : Fin (2 * (n + 1)) ↦
          isPattern21Start (insertArc q μ) x ∧ x ≠ ⟨0, by omega⟩) =
          (Finset.univ.filter (isPattern21Start (insertArc q μ))).erase ⟨0, by omega⟩ := by
        ext x; simp [and_comm]
      have hite : (if q = creatingPos hn μ then 1 else 0) = 1 := by simp [hq]
      rw [hite, herase, Finset.card_erase_of_mem h0mem]
      have hpos : 0 < (Finset.univ.filter (isPattern21Start (insertArc q μ))).card :=
        Finset.card_pos.mpr ⟨_, h0mem⟩
      omega
    · have hite : (if q = creatingPos hn μ then 1 else 0) = 0 := by simp [hq]
      rw [hite, zero_add]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]
      intro hx hx0
      rw [hx0] at hx
      exact hq (h0_iff.mp hx)
  have hnot_dest : q ∉ destroyingPosSet μ →
      (Finset.univ.filter (fun i : Fin (2 * n) ↦
        isPattern21Start μ i ∧ q.1 ≠ i.1 + 1 ∧ q.1 ≠ (μ.val i).1)).card =
      occurrenceCount μ pattern21 := by
    intro hnd
    rw [occurrenceCount_pattern21_eq_card_start]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, ?_, ?_⟩⟩
    · intro hqi
      apply hnd
      rw [destroyingPosSet, Finset.mem_union]
      refine Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
        Fin.ext hqi.symm⟩)
    · intro hqμ
      apply hnd
      rw [destroyingPosSet, Finset.mem_union]
      refine Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
        Fin.ext hqμ.symm⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    have hnd : q ∉ destroyingPosSet μ := hq ▸ creatingPos_notMem_destroyingPosSet hn μ
    have hite : (if q = creatingPos hn μ then 1 else 0) = 1 := by simp [hq]
    rw [hsplit, hite, hnot_dest hnd]
    omega
  · intro hd
    have hnq : q ≠ creatingPos hn μ := fun hq ↦ creatingPos_notMem_destroyingPosSet hn μ (hq ▸ hd)
    have hite : (if q = creatingPos hn μ then 1 else 0) = 0 := by simp [hnq]
    rw [hsplit, hite, zero_add, occurrenceCount_pattern21_eq_card_start]
    have huniq :
        ∃! i : Fin (2 * n), isPattern21Start μ i ∧ (q.1 = i.1 + 1 ∨ q.1 = (μ.val i).1) := by
      have hd' := hd
      rw [destroyingPosSet, Finset.mem_union] at hd'
      rcases hd' with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨i, hi, hqi⟩
        have hi' : isPattern21Start μ i := (Finset.mem_filter.mp hi).2
        have hqval : q.1 = i.1 + 1 := (congrArg Fin.val hqi).symm
        refine ⟨i, ⟨hi', Or.inl hqval⟩, ?_⟩
        rintro j ⟨hj, hqj | hqμ⟩
        · exact Fin.ext (by omega)
        · exfalso
          rcases (isPattern21Start_def μ i).mp hi' with ⟨hi1, hlti, _⟩
          rcases (isPattern21Start_def μ j).mp hj with ⟨hj1, hltj, hμj⟩
          have hstart : isStart μ ⟨i.1 + 1, hi1⟩ := by rw [isStart_iff, Fin.lt_def]; exact hlti
          have hend : isEnd μ (μ.val j) := by
            rw [isEnd_apply_iff_isStart, isStart_iff, Fin.lt_def]; omega
          have hv : (⟨i.1 + 1, hi1⟩ : Fin (2 * n)) = μ.val j := Fin.ext (by dsimp; omega)
          rw [hv] at hstart
          exact (isStart_iff_not_isEnd μ _).mp hstart hend
      · rcases Finset.mem_image.mp hR with ⟨i, hi, hqi⟩
        have hi' : isPattern21Start μ i := (Finset.mem_filter.mp hi).2
        have hqval : q.1 = (μ.val i).1 := (congrArg Fin.val hqi).symm
        refine ⟨i, ⟨hi', Or.inr hqval⟩, ?_⟩
        rintro j ⟨hj, hqj | hqμ⟩
        · exfalso
          rcases (isPattern21Start_def μ j).mp hj with ⟨hj1, hltj, _⟩
          rcases (isPattern21Start_def μ i).mp hi' with ⟨hi1, hlti, hμi⟩
          have hstart : isStart μ ⟨j.1 + 1, hj1⟩ := by rw [isStart_iff, Fin.lt_def]; exact hltj
          have hend : isEnd μ (μ.val i) := by
            rw [isEnd_apply_iff_isStart, isStart_iff, Fin.lt_def]; omega
          have hv : (⟨j.1 + 1, hj1⟩ : Fin (2 * n)) = μ.val i := Fin.ext (by dsimp; omega)
          rw [hv] at hstart
          exact (isStart_iff_not_isEnd μ _).mp hstart hend
        · exact μ.val.injective (Fin.ext (by omega))
    rcases huniq with ⟨i₀, hi₀, hi₀_uniq⟩
    have herase : (Finset.univ.filter fun i : Fin (2 * n) ↦
        isPattern21Start μ i ∧ q.1 ≠ i.1 + 1 ∧ q.1 ≠ (μ.val i).1) =
        (Finset.univ.filter (isPattern21Start μ)).erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hi, h1, h2⟩
        refine ⟨fun heq ↦ ?_, hi⟩
        subst heq
        rcases hi₀.2 with h | h
        · exact h1 h
        · exact h2 h
      · rintro ⟨hne, hi⟩
        refine ⟨hi, fun h1 ↦ hne (hi₀_uniq i ⟨hi, Or.inl h1⟩),
          fun h2 ↦ hne (hi₀_uniq i ⟨hi, Or.inr h2⟩)⟩
    have hi₀_mem : i₀ ∈ Finset.univ.filter (isPattern21Start μ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.1⟩
    rw [herase, Finset.card_erase_of_mem hi₀_mem]
    have hpos : 0 < (Finset.univ.filter (isPattern21Start μ)).card :=
      Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
    omega
  · intro hnq hnd
    have hite : (if q = creatingPos hn μ then 1 else 0) = 0 := by simp [hnq]
    rw [hsplit, hite, zero_add, hnot_dest hnd]

end ArcInsertion

section RecurrenceAndIdentities

private theorem card_biUnion_image_snd {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset β) (f : β → Finset α) (c : ℕ) (hc : ∀ b ∈ A, (f b).card = c) :
    (A.biUnion fun b ↦ (f b).image fun a ↦ (a, b)).card = c * A.card := by
  rw [Finset.card_biUnion]
  · have hconst : ∀ b ∈ A, ((f b).image fun a ↦ (a, b)).card = c := by
      intro b hb
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hc b hb]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).2.symm

/-- Recurrence for `pattern21`-avoiding matchings: for `n ≥ 1`,
`a_{n+1, 0} = 2 * n * a_{n, 0} + 2 * a_{n, 1}`, where `a_{m, k} = patternDist pattern21 m k`. -/
theorem patternDist_pattern21_succ_zero {n : ℕ} (hn : 1 ≤ n) :
    patternDist pattern21 (n + 1) 0 =
      2 * n * patternDist pattern21 n 0 + 2 * patternDist pattern21 n 1 := by
  let S := Finset.univ.filter fun p : Fin (2 * n + 1) × TauCeti.PerfectMatching (Fin (2 * n)) ↦
    occurrenceCount (insertArc p.1 p.2) pattern21 = 0
  have hS_card : patternDist pattern21 (n + 1) 0 = S.card := by
    rw [patternDist_def]
    refine Finset.card_bij (fun ν _ ↦ (insertArcEquiv n).symm ν) ?_ ?_ ?_
    · intro ν hν
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
      have hinv := (insertArcEquiv n).apply_symm_apply ν
      rwa [← insertArcEquiv_apply, hinv]
    · intro ν₁ _ ν₂ _ heq
      exact (insertArcEquiv n).symm.injective heq
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨insertArcEquiv n p,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
        (insertArcEquiv n).symm_apply_apply p⟩
  let S0 := S.filter fun p ↦ occurrenceCount p.2 pattern21 = 0
  let S1 := S.filter fun p ↦ occurrenceCount p.2 pattern21 = 1
  have hS_eq : S = S0 ∪ S1 := by
    ext ⟨q, μ⟩
    simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h0
      have hcases := occurrenceCount_insertArc_pattern21 hn q μ
      by_cases hcr : q = creatingPos hn μ
      · have := hcases.1 hcr; omega
      · by_cases hde : q ∈ destroyingPosSet μ
        · have := hcases.2.1 hde; exact Or.inr ⟨h0, by omega⟩
        · have := hcases.2.2 hcr hde; exact Or.inl ⟨h0, by omega⟩
    · rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> exact h0
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro p _ h0 h1; omega
  have hS0_card : S0.card = 2 * n * patternDist pattern21 n 0 := by
    rw [patternDist_def]
    have hbij : S0 = (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
        occurrenceCount μ pattern21 = 0).biUnion fun μ ↦
        (Finset.univ.filter fun q : Fin (2 * n + 1) ↦
          q ≠ creatingPos hn μ ∧ q ∉ destroyingPosSet μ).image fun q ↦ (q, μ) := by
      ext ⟨q, μ⟩
      simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h0, hμ0⟩
        have hcases := occurrenceCount_insertArc_pattern21 hn q μ
        have hnc : q ≠ creatingPos hn μ := fun h ↦ by have := hcases.1 h; omega
        have hnd : q ∉ destroyingPosSet μ := fun h ↦ by have := hcases.2.1 h; omega
        exact ⟨μ, hμ0, q, ⟨hnc, hnd⟩, rfl, rfl⟩
      · rintro ⟨μ', hμ0, q', ⟨hnc, hnd⟩, rfl, rfl⟩
        exact ⟨(occurrenceCount_insertArc_pattern21 hn q' μ').2.2 hnc hnd |>.trans hμ0, hμ0⟩
    rw [hbij]
    refine card_biUnion_image_snd _ _ (2 * n) fun μ hμ ↦ ?_
    have hμ0 : occurrenceCount μ pattern21 = 0 := (Finset.mem_filter.mp hμ).2
    have hdest_empty : destroyingPosSet μ = ∅ := by
      rw [← Finset.card_eq_zero, card_destroyingPosSet, hμ0]
    have heq : (Finset.univ.filter fun q : Fin (2 * n + 1) ↦
        q ≠ creatingPos hn μ ∧ q ∉ destroyingPosSet μ) =
        Finset.univ.erase (creatingPos hn μ) := by
      ext q; simp [hdest_empty]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hS1_card : S1.card = 2 * patternDist pattern21 n 1 := by
    rw [patternDist_def]
    have hbij : S1 = (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
        occurrenceCount μ pattern21 = 1).biUnion fun μ ↦
        (destroyingPosSet μ).image fun q ↦ (q, μ) := by
      ext ⟨q, μ⟩
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h0, hμ1⟩
        have hcases := occurrenceCount_insertArc_pattern21 hn q μ
        have hd : q ∈ destroyingPosSet μ := by
          by_contra hnd
          by_cases hcr : q = creatingPos hn μ
          · have := hcases.1 hcr; omega
          · have := hcases.2.2 hcr hnd; omega
        exact ⟨μ, hμ1, q, hd, rfl, rfl⟩
      · rintro ⟨μ', hμ1, q', hd, rfl, rfl⟩
        have h := (occurrenceCount_insertArc_pattern21 hn q' μ').2.1 hd
        exact ⟨by omega, hμ1⟩
    rw [hbij]
    refine card_biUnion_image_snd _ _ 2 fun μ hμ ↦ ?_
    have hμ1 : occurrenceCount μ pattern21 = 1 := (Finset.mem_filter.mp hμ).2
    rw [card_destroyingPosSet, hμ1]
  rw [hS_card, hS_eq, Finset.card_union_of_disjoint hdisj, hS0_card, hS1_card]

/-- Recurrence for `pattern21` occurrences (`k + 1` case): for `n ≥ 1` and `k : ℕ`,
`a_{n+1, k+1} = a_{n, k} + 2 * (n - (k + 1)) * a_{n, k+1} + 2 * (k + 2) * a_{n, k+2}`, where
`a_{m, j} = patternDist pattern21 m j`. -/
theorem patternDist_pattern21_succ_succ {n k : ℕ} (hn : 1 ≤ n) :
    patternDist pattern21 (n + 1) (k + 1) =
      patternDist pattern21 n k +
      2 * (n - (k + 1)) * patternDist pattern21 n (k + 1) +
      2 * (k + 2) * patternDist pattern21 n (k + 2) := by
  let S := Finset.univ.filter fun p : Fin (2 * n + 1) × TauCeti.PerfectMatching (Fin (2 * n)) ↦
    occurrenceCount (insertArc p.1 p.2) pattern21 = k + 1
  have hS_card : patternDist pattern21 (n + 1) (k + 1) = S.card := by
    rw [patternDist_def]
    refine Finset.card_bij (fun ν _ ↦ (insertArcEquiv n).symm ν) ?_ ?_ ?_
    · intro ν hν
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
      have hinv := (insertArcEquiv n).apply_symm_apply ν
      rwa [← insertArcEquiv_apply, hinv]
    · intro ν₁ _ ν₂ _ heq
      exact (insertArcEquiv n).symm.injective heq
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨insertArcEquiv n p,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
        (insertArcEquiv n).symm_apply_apply p⟩
  let Sc := S.filter fun p ↦ occurrenceCount p.2 pattern21 = k
  let Su := S.filter fun p ↦ occurrenceCount p.2 pattern21 = k + 1
  let Sd := S.filter fun p ↦ occurrenceCount p.2 pattern21 = k + 2
  have hS_eq : S = Sc ∪ Su ∪ Sd := by
    ext ⟨q, μ⟩
    simp only [S, Sc, Su, Sd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk1
      have hcases := occurrenceCount_insertArc_pattern21 hn q μ
      by_cases hcr : q = creatingPos hn μ
      · have := hcases.1 hcr; exact Or.inl (Or.inl ⟨hk1, by omega⟩)
      · by_cases hde : q ∈ destroyingPosSet μ
        · have := hcases.2.1 hde; exact Or.inr ⟨hk1, by omega⟩
        · have := hcases.2.2 hcr hde; exact Or.inl (Or.inr ⟨hk1, by omega⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint Sc Su := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hdisj2 : Disjoint (Sc ∪ Su) Sd := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Sc, Su, Sd, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp1 with h1 | h1 <;> omega
  have hSc_card : Sc.card = patternDist pattern21 n k := by
    rw [patternDist_def]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Sc, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Sc, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hc₁ : p₁.1 = creatingPos hn p₁.2 := by
        have hcases := occurrenceCount_insertArc_pattern21 hn p₁.1 p₁.2
        by_contra hnc
        by_cases hd : p₁.1 ∈ destroyingPosSet p₁.2
        · have := hcases.2.1 hd; omega
        · have := hcases.2.2 hnc hd; omega
      have hc₂ : p₂.1 = creatingPos hn p₂.2 := by
        have hcases := occurrenceCount_insertArc_pattern21 hn p₂.1 p₂.2
        by_contra hnc
        by_cases hd : p₂.1 ∈ destroyingPosSet p₂.2
        · have := hcases.2.1 hd; omega
        · have := hcases.2.2 hnc hd; omega
      exact Prod.ext (by rw [hc₁, hc₂, heq]) heq
    · intro μ hμ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ
      refine ⟨(creatingPos hn μ, μ), ?_, rfl⟩
      simp only [Sc, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(occurrenceCount_insertArc_pattern21 hn (creatingPos hn μ) μ).1 rfl |>.trans
        (by omega), hμ⟩
  have hSu_card : Su.card = 2 * (n - (k + 1)) * patternDist pattern21 n (k + 1) := by
    rw [patternDist_def]
    have hbij : Su = (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
        occurrenceCount μ pattern21 = k + 1).biUnion fun μ ↦
        (Finset.univ.filter fun q : Fin (2 * n + 1) ↦
          q ≠ creatingPos hn μ ∧ q ∉ destroyingPosSet μ).image fun q ↦ (q, μ) := by
      ext ⟨q, μ⟩
      simp only [Su, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hk1, hμ⟩
        have hcases := occurrenceCount_insertArc_pattern21 hn q μ
        have hnc : q ≠ creatingPos hn μ := fun h ↦ by have := hcases.1 h; omega
        have hnd : q ∉ destroyingPosSet μ := fun h ↦ by have := hcases.2.1 h; omega
        exact ⟨μ, hμ, q, ⟨hnc, hnd⟩, rfl, rfl⟩
      · rintro ⟨μ', hμ, q', ⟨hnc, hnd⟩, rfl, rfl⟩
        exact ⟨(occurrenceCount_insertArc_pattern21 hn q' μ').2.2 hnc hnd |>.trans hμ, hμ⟩
    rw [hbij]
    refine card_biUnion_image_snd _ _ (2 * (n - (k + 1))) fun μ hμ ↦ ?_
    have hμk : occurrenceCount μ pattern21 = k + 1 := (Finset.mem_filter.mp hμ).2
    have hlt : k + 1 < n := hμk ▸ occurrenceCount_pattern21_lt hn μ
    have hforb : (Finset.univ.filter fun q : Fin (2 * n + 1) ↦
        q ≠ creatingPos hn μ ∧ q ∉ destroyingPosSet μ) =
        Finset.univ \ (insert (creatingPos hn μ) (destroyingPosSet μ)) := by
      ext q; simp [not_or]
    rw [hforb, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_insert_of_notMem (creatingPos_notMem_destroyingPosSet hn μ),
      card_destroyingPosSet, hμk, Finset.card_univ, Fintype.card_fin]
    omega
  have hSd_card : Sd.card = 2 * (k + 2) * patternDist pattern21 n (k + 2) := by
    rw [patternDist_def]
    have hbij : Sd = (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
        occurrenceCount μ pattern21 = k + 2).biUnion fun μ ↦
        (destroyingPosSet μ).image fun q ↦ (q, μ) := by
      ext ⟨q, μ⟩
      simp only [Sd, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hk1, hμ⟩
        have hcases := occurrenceCount_insertArc_pattern21 hn q μ
        have hd : q ∈ destroyingPosSet μ := by
          by_contra hnd
          by_cases hcr : q = creatingPos hn μ
          · have := hcases.1 hcr; omega
          · have := hcases.2.2 hcr hnd; omega
        exact ⟨μ, hμ, q, hd, rfl, rfl⟩
      · rintro ⟨μ', hμ, q', hd, rfl, rfl⟩
        have h := (occurrenceCount_insertArc_pattern21 hn q' μ').2.1 hd
        exact ⟨by omega, hμ⟩
    rw [hbij]
    refine card_biUnion_image_snd _ _ (2 * (k + 2)) fun μ hμ ↦ ?_
    have hμk : occurrenceCount μ pattern21 = k + 2 := (Finset.mem_filter.mp hμ).2
    rw [card_destroyingPosSet, hμk]
  rw [hS_card, hS_eq, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hSc_card, hSu_card, hSd_card]

/-- Integer-indexed extension of `patternDist pattern21`, returning `0` for `k < 0`. -/
def patternDist21Int (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (patternDist pattern21 n k.toNat : ℤ) else 0

@[simp]
theorem patternDist21Int_ofNat (n k : ℕ) :
    patternDist21Int n (k : ℤ) = (patternDist pattern21 n k : ℤ) := by
  simp [patternDist21Int]

@[simp]
theorem patternDist21Int_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) :
    patternDist21Int n k = 0 := by
  simp [patternDist21Int, not_le.mpr hk]

/-- Unified integer-`k` recurrence for `patternDist21Int`: for all `n ≥ 1` and `k : ℤ`,
`a_{n+1, k} = a_{n, k-1} + 2 * (n - k) * a_{n, k} + 2 * (k + 1) * a_{n, k+1}`. -/
theorem patternDist_pattern21_recurrence_int {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    patternDist21Int (n + 1) k =
      patternDist21Int n (k - 1) +
      2 * ((n : ℤ) - k) * patternDist21Int n k +
      2 * (k + 1) * patternDist21Int n (k + 1) := by
  by_cases hk0 : 0 ≤ k
  · lift k to ℕ using hk0
    cases k with
    | zero =>
      have h0 : ((0 : ℕ) : ℤ) = 0 := rfl
      have h1 : (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) := rfl
      have hneg : (0 : ℤ) - 1 < 0 := by omega
      rw [patternDist21Int_ofNat, patternDist21Int_ofNat, h0, h1,
        patternDist21Int_of_neg n hneg, patternDist21Int_ofNat]
      have hrec : (patternDist pattern21 (n + 1) 0 : ℤ) =
          2 * (n : ℤ) * (patternDist pattern21 n 0 : ℤ) +
          2 * (patternDist pattern21 n 1 : ℤ) := by
        exact_mod_cast patternDist_pattern21_succ_zero hn
      push_cast
      linarith
    | succ j =>
      have hk1 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
      have hk2 : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by omega
      rw [patternDist21Int_ofNat, hk1, patternDist21Int_ofNat, patternDist21Int_ofNat, hk2,
        patternDist21Int_ofNat]
      have hrec := patternDist_pattern21_succ_succ (k := j) hn
      by_cases hle : j + 1 ≤ n
      · have hsub : ((n - (j + 1) : ℕ) : ℤ) = (n : ℤ) - ((j + 1 : ℕ) : ℤ) := by omega
        have hcast : (patternDist pattern21 (n + 1) (j + 1) : ℤ) =
            (patternDist pattern21 n j : ℤ) +
            2 * ((n - (j + 1) : ℕ) : ℤ) * (patternDist pattern21 n (j + 1) : ℤ) +
            2 * ((j + 2 : ℕ) : ℤ) * (patternDist pattern21 n (j + 2) : ℤ) := by
          exact_mod_cast hrec
        rw [hsub] at hcast
        push_cast at hcast ⊢
        linarith
      · have hz1 : patternDist pattern21 n (j + 1) = 0 :=
          patternDist_pattern21_eq_zero_of_le hn (by omega)
        have hz2 : patternDist pattern21 n (j + 2) = 0 :=
          patternDist_pattern21_eq_zero_of_le hn (by omega)
        rw [hz1, hz2] at hrec ⊢
        simp only [Nat.mul_zero, Nat.add_zero] at hrec
        simp [hrec]
  · have hneg : k < 0 := by omega
    have hneg1 : k - 1 < 0 := by omega
    rw [patternDist21Int_of_neg (n + 1) hneg, patternDist21Int_of_neg n hneg1,
      patternDist21Int_of_neg n hneg]
    by_cases hk1 : k = -1
    · subst hk1; simp
    · have hneg2 : k + 1 < 0 := by omega
      rw [patternDist21Int_of_neg n hneg2]
      simp

/-- Recurrence for `pattern12`-avoiding matchings: for `n ≥ 1`,
`a_{n+1, 0} = 2 * n * a_{n, 0} + 2 * a_{n, 1}`, where `a_{m, k} = patternDist pattern12 m k`. -/
theorem patternDist_pattern12_succ_zero {n : ℕ} (hn : 1 ≤ n) :
    patternDist pattern12 (n + 1) 0 =
      2 * n * patternDist pattern12 n 0 + 2 * patternDist pattern12 n 1 := by
  simp only [← patternDist_pattern21_eq_pattern12]
  exact patternDist_pattern21_succ_zero hn

/-- Recurrence for `pattern12` occurrences (`k + 1` case): for `n ≥ 1` and `k : ℕ`,
`a_{n+1, k+1} = a_{n, k} + 2 * (n - (k + 1)) * a_{n, k+1} + 2 * (k + 2) * a_{n, k+2}`, where
`a_{m, j} = patternDist pattern12 m j`. -/
theorem patternDist_pattern12_succ_succ {n k : ℕ} (hn : 1 ≤ n) :
    patternDist pattern12 (n + 1) (k + 1) =
      patternDist pattern12 n k +
      2 * (n - (k + 1)) * patternDist pattern12 n (k + 1) +
      2 * (k + 2) * patternDist pattern12 n (k + 2) := by
  simp only [← patternDist_pattern21_eq_pattern12]
  exact patternDist_pattern21_succ_succ hn

/-- Explicit reduction of `patternDist pattern21 n k` to the avoidance row: for all `k < n`,
`patternDist pattern21 n k = Nat.choose (n - 1) k * patternDist pattern21 (n - k) 0`. -/
theorem patternDist_pattern21_eq_choose_mul :
    ∀ {n k : ℕ}, k < n →
      patternDist pattern21 n k = Nat.choose (n - 1) k * patternDist pattern21 (n - k) 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hkn
    cases k with
    | zero => simp
    | succ j =>
      cases n with
      | zero => omega
      | succ m =>
        have hm1 : 1 ≤ m := by omega
        rw [patternDist_pattern21_succ_succ (k := j) hm1]
        have h1 : patternDist pattern21 m j =
            Nat.choose (m - 1) j * patternDist pattern21 (m - j) 0 :=
          ih m (by omega) (by omega)
        have hrec0 : ∀ r : ℕ, 1 ≤ r → r < m →
            patternDist pattern21 (r + 1) 0 =
              2 * r * patternDist pattern21 r 0 +
                2 * (r - 1) * patternDist pattern21 (r - 1) 0 := by
          intro r hr1 hrm
          rw [patternDist_pattern21_succ_zero hr1]
          cases r with
          | zero => omega
          | succ r' =>
            cases r' with
            | zero =>
              simp [patternDist_pattern21_one_of_ne_zero]
            | succ r'' =>
              have hr2 := ih (r'' + 2) (by omega) (k := 1) (by omega)
              rw [hr2]
              have hch : Nat.choose (r'' + 2 - 1) 1 = r'' + 1 := by simp
              rw [hch]
              have hsub1 : r'' + 2 - 1 = r'' + 1 := by omega
              rw [hsub1]
              ring
        by_cases hjm : j + 1 = m
        · subst hjm
          have hz1 : patternDist pattern21 (j + 1) (j + 1) = 0 :=
            patternDist_pattern21_eq_zero_of_le hm1 (by omega)
          have hz2 : patternDist pattern21 (j + 1) (j + 2) = 0 :=
            patternDist_pattern21_eq_zero_of_le hm1 (by omega)
          rw [h1, hz1, hz2]
          have hsub : j + 1 - j = 1 := by omega
          have hsub2 : j + 2 - (j + 1) = 1 := by omega
          simp [hsub, hsub2, Nat.choose_self]
        · have hj1lt : j + 1 < m := by omega
          have h2 : patternDist pattern21 m (j + 1) =
              Nat.choose (m - 1) (j + 1) * patternDist pattern21 (m - (j + 1)) 0 :=
            ih m (by omega) hj1lt
          have h3 : 2 * (j + 2) * patternDist pattern21 m (j + 2) =
              2 * (m - (j + 1) - 1) * Nat.choose (m - 1) (j + 1) *
                patternDist pattern21 (m - (j + 1) - 1) 0 := by
            by_cases hj2lt : j + 2 < m
            · rw [ih m (by omega) hj2lt]
              have hch : Nat.choose (m - 1) (j + 2) * (j + 2) =
                  Nat.choose (m - 1) (j + 1) * (m - (j + 1) - 1) := by
                have h := Nat.choose_succ_right_eq (m - 1) (j + 1)
                have hsub' : m - 1 - (j + 1) = m - (j + 1) - 1 := by omega
                rw [hsub'] at h
                linarith
              have hsub : m - (j + 2) = m - (j + 1) - 1 := by omega
              rw [hsub]
              calc 2 * (j + 2) * (Nat.choose (m - 1) (j + 2) *
                    patternDist pattern21 (m - (j + 1) - 1) 0)
                  = 2 * (Nat.choose (m - 1) (j + 2) * (j + 2)) *
                      patternDist pattern21 (m - (j + 1) - 1) 0 := by ring
                _ = 2 * (Nat.choose (m - 1) (j + 1) * (m - (j + 1) - 1)) *
                      patternDist pattern21 (m - (j + 1) - 1) 0 := by rw [hch]
                _ = 2 * (m - (j + 1) - 1) * Nat.choose (m - 1) (j + 1) *
                      patternDist pattern21 (m - (j + 1) - 1) 0 := by ring
            · have hz : patternDist pattern21 m (j + 2) = 0 :=
                patternDist_pattern21_eq_zero_of_le hm1 (by omega)
              have hzero : m - (j + 1) - 1 = 0 := by omega
              rw [hz, hzero]
              simp
          have hr_ge : 1 ≤ m - (j + 1) := by omega
          have hr_lt : m - (j + 1) < m := by omega
          have hstep := hrec0 (m - (j + 1)) hr_ge hr_lt
          have hr_succ : m - (j + 1) + 1 = m - j := by omega
          rw [hr_succ] at hstep
          rw [h1, h2, h3]
          have hpascal : Nat.choose m (j + 1) =
              Nat.choose (m - 1) j + Nat.choose (m - 1) (j + 1) := by
            cases m with
            | zero => omega
            | succ m' => exact Nat.choose_succ_succ m' j
          have hsub_eq : m + 1 - (j + 1) = m - j := by omega
          have hsub_m : m + 1 - 1 = m := by omega
          rw [hsub_eq, hsub_m, hpascal]
          calc Nat.choose (m - 1) j * patternDist pattern21 (m - j) 0 +
                2 * (m - (j + 1)) *
                  (Nat.choose (m - 1) (j + 1) * patternDist pattern21 (m - (j + 1)) 0) +
                2 * (m - (j + 1) - 1) * Nat.choose (m - 1) (j + 1) *
                  patternDist pattern21 (m - (j + 1) - 1) 0
              = Nat.choose (m - 1) j * patternDist pattern21 (m - j) 0 +
                Nat.choose (m - 1) (j + 1) *
                  (2 * (m - (j + 1)) * patternDist pattern21 (m - (j + 1)) 0 +
                   2 * (m - (j + 1) - 1) * patternDist pattern21 (m - (j + 1) - 1) 0) := by ring
            _ = Nat.choose (m - 1) j * patternDist pattern21 (m - j) 0 +
                Nat.choose (m - 1) (j + 1) * patternDist pattern21 (m - j) 0 := by rw [← hstep]
            _ = (Nat.choose (m - 1) j + Nat.choose (m - 1) (j + 1)) *
                  patternDist pattern21 (m - j) 0 := by ring

/-- Second-order recurrence for `pattern21`-avoiding matchings: for `n ≥ 2`,
`a_{n+1, 0} = 2 * n * a_{n, 0} + 2 * (n - 1) * a_{n-1, 0}` where
`a_{m, 0} = patternDist pattern21 m 0`. -/
theorem patternDist_pattern21_zeroth_row_rec {n : ℕ} (hn : 2 ≤ n) :
    patternDist pattern21 (n + 1) 0 =
      2 * n * patternDist pattern21 n 0 + 2 * (n - 1) * patternDist pattern21 (n - 1) 0 := by
  rw [patternDist_pattern21_succ_zero (by omega),
    patternDist_pattern21_eq_choose_mul (k := 1) (by omega), Nat.choose_one_right]
  ring

/-- Second-order recurrence for matchings with one occurrence of `pattern21`: for `n ≥ 2`,
`a_{n+1, 1} = 2 * n * (a_{n, 1} + a_{n-1, 1})` where `a_{m, 1} = patternDist pattern21 m 1`. -/
theorem patternDist_pattern21_first_row_rec {n : ℕ} (hn : 2 ≤ n) :
    patternDist pattern21 (n + 1) 1 =
      2 * n * (patternDist pattern21 n 1 + patternDist pattern21 (n - 1) 1) := by
  have h1 : patternDist pattern21 (n + 1) 1 = n * patternDist pattern21 n 0 := by
    have h := patternDist_pattern21_eq_choose_mul (n := n + 1) (k := 1) (by omega)
    simpa using h
  have h2 : patternDist pattern21 n 1 = (n - 1) * patternDist pattern21 (n - 1) 0 := by
    have h := patternDist_pattern21_eq_choose_mul (n := n) (k := 1) (by omega)
    simpa using h
  have hrec : patternDist pattern21 n 0 =
      2 * (n - 1) * patternDist pattern21 (n - 1) 0 + 2 * patternDist pattern21 (n - 1) 1 := by
    have h := patternDist_pattern21_succ_zero (n := n - 1) (by omega)
    have hsub : n - 1 + 1 = n := by omega
    rwa [hsub] at h
  rw [h1, hrec, h2]
  ring

/-- Alternating double-factorial sum for `pattern21`-avoiding matchings: for all `n : ℕ`,
`patternDist pattern21 (n + 1) 0 = ∑_{k=0}^n (-1)^(n - k) * C(n, k) * (2k + 1)‼`. -/
theorem patternDist_pattern21_zeroth_row_sum (n : ℕ) :
    (patternDist pattern21 (n + 1) 0 : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (Nat.choose n k : ℤ) * ((2 * k + 1)‼ : ℤ) := by
  let s : ℕ → ℤ := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - k) * (Nat.choose m k : ℤ) * ((2 * k + 1)‼ : ℤ)
  change (patternDist pattern21 (n + 1) 0 : ℤ) = s n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [s, patternDist_pattern21_one_zero]
    | 1 =>
      rw [patternDist_pattern21_two_zero]
      simp [s, Finset.sum_range_succ]
    | m + 2 =>
      have hrec : (patternDist pattern21 (m + 3) 0 : ℤ) =
          2 * ((m + 2 : ℕ) : ℤ) * (patternDist pattern21 (m + 2) 0 : ℤ) +
          2 * ((m + 1 : ℕ) : ℤ) * (patternDist pattern21 (m + 1) 0 : ℤ) := by
        exact_mod_cast patternDist_pattern21_zeroth_row_rec (n := m + 2) (by omega)
      rw [hrec, ih (m + 1) (by omega), ih m (by omega)]
      have hs_split : s (m + 2) =
          ∑ k ∈ Finset.range (m + 2),
            (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * ((2 * k + 3)‼ : ℤ) -
          ∑ k ∈ Finset.range (m + 2),
            (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * ((2 * k + 1)‼ : ℤ) := by
        dsimp only [s]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hzero : (-1 : ℤ) ^ (m + 2 - 0) * (Nat.choose (m + 2) 0 : ℤ) * ((2 * 0 + 1)‼ : ℤ) =
            (-1 : ℤ) ^ (m + 2) := by simp
        have htop : (-1 : ℤ) ^ (m + 2 - (m + 2)) * (Nat.choose (m + 2) (m + 2) : ℤ) *
            ((2 * (m + 2) + 1)‼ : ℤ) = ((2 * m + 5)‼ : ℤ) := by
          have h1 : m + 2 - (m + 2) = 0 := Nat.sub_self _
          have h2 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
          rw [h1, h2, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul]
        rw [hzero, htop]
        have hsum_mid : ∑ k ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (m + 2 - (k + 1)) * (Nat.choose (m + 2) (k + 1) : ℤ) *
              ((2 * (k + 1) + 1)‼ : ℤ) =
            ∑ k ∈ Finset.range (m + 1),
              (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * ((2 * k + 3)‼ : ℤ) +
            ∑ k ∈ Finset.range (m + 1),
              (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) (k + 1) : ℤ) *
                ((2 * (k + 1) + 1)‼ : ℤ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsub : m + 2 - (k + 1) = m + 1 - k := by omega
          have h2k : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
          rw [hsub, Nat.choose_succ_succ, Nat.cast_add, h2k]
          ring
        rw [hsum_mid]
        have hshift1 : ∑ k ∈ Finset.range (m + 2),
            (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * ((2 * k + 3)‼ : ℤ) =
            (∑ k ∈ Finset.range (m + 1),
              (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * ((2 * k + 3)‼ : ℤ)) +
            ((2 * m + 5)‼ : ℤ) := by
          rw [Finset.sum_range_succ]
          have h1 : m + 1 - (m + 1) = 0 := Nat.sub_self _
          have h2 : 2 * (m + 1) + 3 = 2 * m + 5 := by omega
          rw [h1, h2, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul]
        have hshift2 : ∑ k ∈ Finset.range (m + 2),
            (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * ((2 * k + 1)‼ : ℤ) =
            (-1 : ℤ) ^ (m + 1) +
            ∑ k ∈ Finset.range (m + 1),
              (-1 : ℤ) ^ (m - k) * (Nat.choose (m + 1) (k + 1) : ℤ) *
                ((2 * (k + 1) + 1)‼ : ℤ) := by
          rw [Finset.sum_range_succ', add_comm]
          have h0 : (-1 : ℤ) ^ (m + 1 - 0) * (Nat.choose (m + 1) 0 : ℤ) * ((2 * 0 + 1)‼ : ℤ) =
              (-1 : ℤ) ^ (m + 1) := by simp
          rw [h0]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsub : m + 1 - (k + 1) = m - k := by omega
          rw [hsub]
        have hneg_sum : ∑ k ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) (k + 1) : ℤ) *
              ((2 * (k + 1) + 1)‼ : ℤ) =
            - ∑ k ∈ Finset.range (m + 1),
              (-1 : ℤ) ^ (m - k) * (Nat.choose (m + 1) (k + 1) : ℤ) *
                ((2 * (k + 1) + 1)‼ : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
          have hsub : m + 1 - k = (m - k) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        have hpow : (-1 : ℤ) ^ (m + 2) = - (-1 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring
        rw [hshift1, hshift2, hneg_sum, hpow]
        ring
      have hdiff : s (m + 2) - 2 * ((m + 2 : ℕ) : ℤ) * s (m + 1) =
          2 * ((m + 1 : ℕ) : ℤ) * s m := by
        rw [hs_split]
        dsimp only [s]
        have hcomb :
            (∑ k ∈ Finset.range (m + 2),
              (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * ((2 * k + 3)‼ : ℤ)) -
            (∑ k ∈ Finset.range (m + 2),
              (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * ((2 * k + 1)‼ : ℤ)) -
            2 * ((m + 2 : ℕ) : ℤ) *
              ∑ k ∈ Finset.range (m + 2),
                (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * ((2 * k + 1)‼ : ℤ) =
            ∑ k ∈ Finset.range (m + 2),
              (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) *
                (((2 * k + 3)‼ : ℤ) - (2 * ((m + 2 : ℕ) : ℤ) + 1) * ((2 * k + 1)‼ : ℤ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hcomb, Finset.sum_range_succ]
        have htop0 : (-1 : ℤ) ^ (m + 1 - (m + 1)) * (Nat.choose (m + 1) (m + 1) : ℤ) *
            (((2 * (m + 1) + 3)‼ : ℤ) - (2 * ((m + 2 : ℕ) : ℤ) + 1) * ((2 * (m + 1) + 1)‼ : ℤ)) =
            0 := by
          have hdf : (2 * (m + 1) + 3)‼ = (2 * m + 5) * (2 * (m + 1) + 1)‼ := by
            have h1 : 2 * (m + 1) + 3 = (2 * (m + 1) + 1) + 2 := by omega
            have h2 : 2 * (m + 1) + 1 + 2 = 2 * m + 5 := by omega
            rw [h1, Nat.doubleFactorial_add_two, h2]
          rw [hdf]
          push_cast
          ring
        rw [htop0, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
        have hdf : (2 * k + 3)‼ = (2 * k + 3) * (2 * k + 1)‼ := by
          change (2 * k + 1 + 2)‼ = _
          rw [Nat.doubleFactorial_add_two]
        have hch : (m + 1 - k) * Nat.choose (m + 1) k = (m + 1) * Nat.choose m k := by
          have h := Nat.choose_mul_succ_eq m k
          linarith
        have hchZ : (((m + 1 : ℕ) : ℤ) - (k : ℤ)) * (Nat.choose (m + 1) k : ℤ) =
            ((m + 1 : ℕ) : ℤ) * (Nat.choose m k : ℤ) := by
          have hcast : ((m + 1 - k : ℕ) : ℤ) * (Nat.choose (m + 1) k : ℤ) =
              ((m + 1 : ℕ) : ℤ) * (Nat.choose m k : ℤ) := by exact_mod_cast hch
          have hsub : ((m + 1 - k : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - (k : ℤ) := by omega
          rwa [hsub] at hcast
        have hpow : (-1 : ℤ) ^ (m + 1 - k) = - (-1 : ℤ) ^ (m - k) := by
          have hsub : m + 1 - k = (m - k) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [hdf, hpow]
        push_cast
        have hterm : ((2 * (k : ℤ) + 3) * ((2 * k + 1)‼ : ℤ) -
            (2 * ((m : ℤ) + 2) + 1) * ((2 * k + 1)‼ : ℤ)) =
            - 2 * (((m : ℤ) + 1) - (k : ℤ)) * ((2 * k + 1)‼ : ℤ) := by ring
        rw [hterm]
        have hchZ' : (((m : ℤ) + 1) - (k : ℤ)) * (Nat.choose (m + 1) k : ℤ) =
            ((m : ℤ) + 1) * (Nat.choose m k : ℤ) := by push_cast at hchZ; exact hchZ
        calc -(-1 : ℤ) ^ (m - k) * (Nat.choose (m + 1) k : ℤ) *
              (-2 * ((m : ℤ) + 1 - (k : ℤ)) * ((2 * k + 1)‼ : ℤ))
            = 2 * (-1 : ℤ) ^ (m - k) *
                ((((m : ℤ) + 1) - (k : ℤ)) * (Nat.choose (m + 1) k : ℤ)) *
                ((2 * k + 1)‼ : ℤ) := by ring
          _ = 2 * (-1 : ℤ) ^ (m - k) * (((m : ℤ) + 1) * (Nat.choose m k : ℤ)) *
                ((2 * k + 1)‼ : ℤ) := by rw [hchZ']
          _ = 2 * ((m : ℤ) + 1) *
                ((-1 : ℤ) ^ (m - k) * (Nat.choose m k : ℤ) * ((2 * k + 1)‼ : ℤ)) := by ring
      linarith

/-- Shifted array `b_{n, k} = patternDist pattern21 (n + 1) k`. -/
def shiftedDist21 (n k : ℕ) : ℕ :=
  patternDist pattern21 (n + 1) k

/-- Defining equation for `shiftedDist21`. -/
theorem shiftedDist21_def (n k : ℕ) :
    shiftedDist21 n k = patternDist pattern21 (n + 1) k := by rfl

end RecurrenceAndIdentities

section Table1

/-- Removing the first arc `(0, q + 1)` of a size-`(n + 1)` matching `ν` avoiding `pattern21`
(with `n ≥ 1`) leaves a size-`n` matching `μ` with at most one occurrence of `pattern21`. -/
theorem occurrenceCount_insertArcEquiv_symm_le_one_of_zero {n : ℕ} (hn : 1 ≤ n)
    {ν : TauCeti.PerfectMatching (Fin (2 * (n + 1)))} (hν : occurrenceCount ν pattern21 = 0) :
    occurrenceCount ((insertArcEquiv n).symm ν).2 pattern21 ≤ 1 := by
  let p := (insertArcEquiv n).symm ν
  have hinv : insertArc p.1 p.2 = ν := by
    change insertArcEquiv n ((insertArcEquiv n).symm ν) = ν
    exact (insertArcEquiv n).apply_symm_apply ν
  have hcount : occurrenceCount (insertArc p.1 p.2) pattern21 = 0 := by rw [hinv, hν]
  have hcases := occurrenceCount_insertArc_pattern21 hn p.1 p.2
  by_cases hcr : p.1 = creatingPos hn p.2
  · have h1 := hcases.1 hcr; rw [hcount] at h1; omega
  · by_cases hde : p.1 ∈ destroyingPosSet p.2
    · have h2 := hcases.2.1 hde; rw [hcount] at h2; exact h2.symm.le
    · have h3 := hcases.2.2 hcr hde; rw [hcount] at h3; exact h3 ▸ Nat.zero_le 1

/-- Exact values of `patternDist pattern21 n k` for `1 ≤ n ≤ 6` (`k = 0, 1`) and
`3 ≤ n ≤ 6` (`k = 2`). -/
theorem table1_values :
    (patternDist pattern21 1 0 = 1 ∧ patternDist pattern21 2 0 = 2 ∧
     patternDist pattern21 3 0 = 10 ∧ patternDist pattern21 4 0 = 68 ∧
     patternDist pattern21 5 0 = 604 ∧ patternDist pattern21 6 0 = 6584) ∧
    (patternDist pattern21 1 1 = 0 ∧ patternDist pattern21 2 1 = 1 ∧
     patternDist pattern21 3 1 = 4 ∧ patternDist pattern21 4 1 = 30 ∧
     patternDist pattern21 5 1 = 272 ∧ patternDist pattern21 6 1 = 3020) ∧
    (patternDist pattern21 3 2 = 1 ∧ patternDist pattern21 4 2 = 6 ∧
     patternDist pattern21 5 2 = 60 ∧ patternDist pattern21 6 2 = 680) := by
  have h10 := patternDist_pattern21_one_zero
  have h20 := patternDist_pattern21_two_zero
  have h30 : patternDist pattern21 3 0 = 10 := by
    have h := patternDist_pattern21_zeroth_row_rec (n := 2) (by omega)
    have hsub : 2 - 1 = 1 := rfl
    rw [hsub, h10, h20] at h; exact h
  have h40 : patternDist pattern21 4 0 = 68 := by
    have h := patternDist_pattern21_zeroth_row_rec (n := 3) (by omega)
    have hsub : 3 - 1 = 2 := rfl
    rw [hsub, h20, h30] at h; exact h
  have h50 : patternDist pattern21 5 0 = 604 := by
    have h := patternDist_pattern21_zeroth_row_rec (n := 4) (by omega)
    have hsub : 4 - 1 = 3 := rfl
    rw [hsub, h30, h40] at h; exact h
  have h60 : patternDist pattern21 6 0 = 6584 := by
    have h := patternDist_pattern21_zeroth_row_rec (n := 5) (by omega)
    have hsub : 5 - 1 = 4 := rfl
    rw [hsub, h40, h50] at h; exact h
  have h11 : patternDist pattern21 1 1 = 0 := patternDist_pattern21_one_of_ne_zero (by omega)
  have h21 := patternDist_pattern21_two_one
  have h31 : patternDist pattern21 3 1 = 4 := by
    rw [patternDist_pattern21_eq_choose_mul (by omega)]; rw [h20]; decide
  have h41 : patternDist pattern21 4 1 = 30 := by
    rw [patternDist_pattern21_eq_choose_mul (by omega)]; rw [h30]; decide
  have h51 : patternDist pattern21 5 1 = 272 := by
    rw [patternDist_pattern21_eq_choose_mul (by omega)]; rw [h40]; decide
  have h61 : patternDist pattern21 6 1 = 3020 := by
    rw [patternDist_pattern21_eq_choose_mul (by omega)]; rw [h50]; decide
  have h32 : patternDist pattern21 3 2 = 1 := by
    rw [patternDist_pattern21_eq_choose_mul (by omega)]; rw [h10]; decide
  have h42 : patternDist pattern21 4 2 = 6 := by
    rw [patternDist_pattern21_eq_choose_mul (by omega)]; rw [h20]; decide
  have h52 : patternDist pattern21 5 2 = 60 := by
    rw [patternDist_pattern21_eq_choose_mul (by omega)]; rw [h30]; decide
  have h62 : patternDist pattern21 6 2 = 680 := by
    rw [patternDist_pattern21_eq_choose_mul (by omega)]; rw [h40]; decide
  exact ⟨⟨h10, h20, h30, h40, h50, h60⟩, ⟨h11, h21, h31, h41, h51, h61⟩, ⟨h32, h42, h52, h62⟩⟩

/-- Exact values of `patternDist pattern21 n k` for `n ∈ {7, 8, 9}` (`0 ≤ k ≤ 2`) and
`k + 1 ≤ n ≤ 9` (`3 ≤ k ≤ 8`). -/
theorem table1_extended_values :
    (patternDist pattern21 7 0 = 85048 ∧ patternDist pattern21 8 0 = 1269680 ∧
     patternDist pattern21 9 0 = 21505552) ∧
    (patternDist pattern21 7 1 = 39504 ∧ patternDist pattern21 8 1 = 595336 ∧
     patternDist pattern21 9 1 = 10157440) ∧
    (patternDist pattern21 7 2 = 9060 ∧ patternDist pattern21 8 2 = 138264 ∧
     patternDist pattern21 9 2 = 2381344) ∧
    (patternDist pattern21 4 3 = 1 ∧ patternDist pattern21 5 3 = 8 ∧
     patternDist pattern21 6 3 = 100 ∧ patternDist pattern21 7 3 = 1360 ∧
     patternDist pattern21 8 3 = 21140 ∧ patternDist pattern21 9 3 = 368704) ∧
    (patternDist pattern21 5 4 = 1 ∧ patternDist pattern21 6 4 = 10 ∧
     patternDist pattern21 7 4 = 150 ∧ patternDist pattern21 8 4 = 2380 ∧
     patternDist pattern21 9 4 = 42280) ∧
    (patternDist pattern21 6 5 = 1 ∧ patternDist pattern21 7 5 = 12 ∧
     patternDist pattern21 8 5 = 210 ∧ patternDist pattern21 9 5 = 3808) ∧
    (patternDist pattern21 7 6 = 1 ∧ patternDist pattern21 8 6 = 14 ∧
     patternDist pattern21 9 6 = 280) ∧
    (patternDist pattern21 8 7 = 1 ∧ patternDist pattern21 9 7 = 16 ∧
     patternDist pattern21 9 8 = 1) := by
  have h := table1_values
  have h10 := h.1.1; have h20 := h.1.2.1; have h30 := h.1.2.2.1
  have h40 := h.1.2.2.2.1; have h50 := h.1.2.2.2.2.1; have h60 := h.1.2.2.2.2.2
  have h70 : patternDist pattern21 7 0 = 85048 := by
    have hr := patternDist_pattern21_zeroth_row_rec (n := 6) (by omega)
    have hs : 6 - 1 = 5 := rfl
    rw [hs, h50, h60] at hr; exact hr
  have h80 : patternDist pattern21 8 0 = 1269680 := by
    have hr := patternDist_pattern21_zeroth_row_rec (n := 7) (by omega)
    have hs : 7 - 1 = 6 := rfl
    rw [hs, h60, h70] at hr; exact hr
  have h90 : patternDist pattern21 9 0 = 21505552 := by
    have hr := patternDist_pattern21_zeroth_row_rec (n := 8) (by omega)
    have hs : 8 - 1 = 7 := rfl
    rw [hs, h70, h80] at hr; exact hr
  refine ⟨⟨h70, h80, h90⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (rw [patternDist_pattern21_eq_choose_mul (by omega)];
     simp only [h10, h20, h30, h40, h50, h60, h70, h80]; decide)

end Table1

end Papers.arxiv_2404_18802

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15599.Defs

import Mathlib.Data.List.TakeDrop

/-!
# The `Lazy` Online Attractor Algorithm

Formalizes the greedy `Lazy` online algorithm for the online `k`-attractor, string attractor, and
sharp `k`-attractor problems from Section 3 of Philip Whittington, *"Online String Attractors"*
(`arXiv:2407.15599`, `main.tex:232-258`).

## Main definitions

* `Papers.arxiv_2407_15599.lazyKState`, `Papers.arxiv_2407_15599.lazyKAttractor`,
  `Papers.arxiv_2407_15599.lazyKAlg`: `Lazy` for the online `k`-attractor problem.
* `Papers.arxiv_2407_15599.lazyStringState`, `Papers.arxiv_2407_15599.lazyStringAttractor`,
  `Papers.arxiv_2407_15599.lazyStringAlg`: `Lazy` for the online string attractor problem.
* `Papers.arxiv_2407_15599.lazySharpKState`, `Papers.arxiv_2407_15599.lazySharpKAttractor`,
  `Papers.arxiv_2407_15599.lazySharpKAlg`: `Lazy` for the online sharp `k`-attractor problem.

## Main results

* `Papers.arxiv_2407_15599.isValidKAttractor_lazyKAlg`,
  `Papers.arxiv_2407_15599.isValidStringAttractor_lazyStringAlg`,
  `Papers.arxiv_2407_15599.isValidSharpKAttractor_lazySharpKAlg`: validity of `Lazy` for all
  three variants.
* `Papers.arxiv_2407_15599.lazyKState_mem_novel`,
  `Papers.arxiv_2407_15599.lazySharpKState_mem_novel`: characterization of the novel substring
  triggering each `Lazy` marking.
-/

public section

namespace Papers.arxiv_2407_15599

section LazyAlgorithm

variable {α : Type*} [DecidableEq α]

/-- State `(marks, lastMark)` of the `Lazy` algorithm for the online `k`-attractor problem after
processing the first `m` positions of `T` (`main.tex:232-238`). -/
@[expose] def lazyKState (k : ℕ) (T : List α) : ℕ → Finset ℕ × Option ℕ
  | 0 => (∅, none)
  | m + 1 =>
    let st := lazyKState k T m
    if k = 0 then st
    else if m < T.length then
      let start := match st.2 with
        | none => m + 1 - k
        | some j => max (j + 1) (m + 1 - k)
      let w := subword T start (m + 1 - start)
      if w <:+: T.take m then st
      else (insert m st.1, some m)
    else st

/-- The `k`-attractor produced by `Lazy` on input string `T`. -/
@[expose] def lazyKAttractor (k : ℕ) (T : List α) : Finset ℕ :=
  (lazyKState k T T.length).1

/-- State `(marks, lastMark)` of `Lazy` for the online string attractor problem (unbounded scope,
`main.tex:234-238`) after processing the first `m` positions of `T`. -/
@[expose] def lazyStringState (T : List α) : ℕ → Finset ℕ × Option ℕ
  | 0 => (∅, none)
  | m + 1 =>
    let st := lazyStringState T m
    if m < T.length then
      let start := match st.2 with
        | none => 0
        | some j => j + 1
      let w := subword T start (m + 1 - start)
      if w <:+: T.take m then st
      else (insert m st.1, some m)
    else st

/-- The string attractor produced by `Lazy` on input string `T`. -/
@[expose] def lazyStringAttractor (T : List α) : Finset ℕ :=
  (lazyStringState T T.length).1

/-- State `(marks, lastMark)` of `Lazy` for the online sharp `k`-attractor problem after processing
the first `m` positions of `T`. -/
@[expose] def lazySharpKState (k : ℕ) (T : List α) : ℕ → Finset ℕ × Option ℕ
  | 0 => (∅, none)
  | m + 1 =>
    let st := lazySharpKState k T m
    if k = 0 then st
    else if m < T.length then
      if k ≤ m + 1 then
        let start := m + 1 - k
        let covered := match st.2 with
          | none => false
          | some j => decide (start ≤ j)
        if covered then st
        else
          let w := subword T start k
          if w <:+: T.take m then st
          else (insert m st.1, some m)
      else st
    else st

/-- The sharp `k`-attractor produced by `Lazy` on input string `T`. -/
@[expose] def lazySharpKAttractor (k : ℕ) (T : List α) : Finset ℕ :=
  (lazySharpKState k T T.length).1

theorem lazyKState_zero_k (T : List α) : ∀ m, lazyKState 0 T m = (∅, none)
  | 0 => rfl
  | m + 1 => by simp [lazyKState, lazyKState_zero_k T m]

theorem lazySharpKState_zero_k (T : List α) : ∀ m, lazySharpKState 0 T m = (∅, none)
  | 0 => rfl
  | m + 1 => by simp [lazySharpKState, lazySharpKState_zero_k T m]

theorem lazyKAttractor_zero (T : List α) : lazyKAttractor 0 T = ∅ := by
  simp [lazyKAttractor, lazyKState_zero_k]

theorem lazySharpKAttractor_zero (T : List α) : lazySharpKAttractor 0 T = ∅ := by
  simp [lazySharpKAttractor, lazySharpKState_zero_k]

theorem lazyKAttractor_eq_state (k : ℕ) (T : List α) :
    lazyKAttractor k T = (lazyKState k T T.length).1 :=
  rfl

theorem lazyStringAttractor_eq_state (T : List α) :
    lazyStringAttractor T = (lazyStringState T T.length).1 :=
  rfl

theorem lazySharpKAttractor_eq_state (k : ℕ) (T : List α) :
    lazySharpKAttractor k T = (lazySharpKState k T T.length).1 :=
  rfl

theorem lazyKState_succ (k : ℕ) (T : List α) (m : ℕ) :
    lazyKState k T (m + 1) =
      let st := lazyKState k T m
      if k = 0 then st
      else if m < T.length then
        let start := match st.2 with
          | none => m + 1 - k
          | some j => max (j + 1) (m + 1 - k)
        let w := subword T start (m + 1 - start)
        if w <:+: T.take m then st
        else (insert m st.1, some m)
      else st :=
  rfl

theorem lazyStringState_succ (T : List α) (m : ℕ) :
    lazyStringState T (m + 1) =
      let st := lazyStringState T m
      if m < T.length then
        let start := match st.2 with
          | none => 0
          | some j => j + 1
        let w := subword T start (m + 1 - start)
        if w <:+: T.take m then st
        else (insert m st.1, some m)
      else st :=
  rfl

theorem lazyKState_one_of_pos {k : ℕ} (hk : 1 ≤ k) {T : List α} (hT : 1 ≤ T.length) :
    lazyKState k T 1 = ({0}, some 0) := by
  have hk0 : k ≠ 0 := by omega
  have h1k : 1 - k = 0 := by omega
  have hT0 : 0 < T.length := by omega
  simp [lazyKState, hk0, hT0, h1k, subword_one hT0]

/-- Structural invariant of `lazyKState k T m`: every mark is `< min m T.length`, and `st.2` is
`some j` iff `st.1` is nonempty, in which case `j` is the maximum element of `st.1`. -/
theorem lazyKState_inv (k : ℕ) (T : List α) (m : ℕ) :
    (∀ p ∈ (lazyKState k T m).1, p < m ∧ p < T.length) ∧
      match (lazyKState k T m).2 with
      | none => (lazyKState k T m).1 = ∅
      | some j => j ∈ (lazyKState k T m).1 ∧ ∀ p ∈ (lazyKState k T m).1, p ≤ j := by
  induction m with
  | zero => simp [lazyKState]
  | succ m ih =>
    rcases ih with ⟨hmem, hlast⟩
    simp only [lazyKState]
    split_ifs with hk hm hinf
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩
    · refine ⟨fun p hp ↦ ?_, Finset.mem_insert_self m _, fun p hp ↦ ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨Nat.lt_succ_self p, hm⟩
        · exact ⟨(hmem p hp').1.trans (Nat.lt_succ_self m), (hmem p hp').2⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact le_rfl
        · exact (hmem p hp').1.le
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩

/-- Structural invariant of `lazyStringState T m`. -/
theorem lazyStringState_inv (T : List α) (m : ℕ) :
    (∀ p ∈ (lazyStringState T m).1, p < m ∧ p < T.length) ∧
      match (lazyStringState T m).2 with
      | none => (lazyStringState T m).1 = ∅
      | some j => j ∈ (lazyStringState T m).1 ∧ ∀ p ∈ (lazyStringState T m).1, p ≤ j := by
  induction m with
  | zero => simp [lazyStringState]
  | succ m ih =>
    rcases ih with ⟨hmem, hlast⟩
    simp only [lazyStringState]
    split_ifs with hm hinf
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩
    · refine ⟨fun p hp ↦ ?_, Finset.mem_insert_self m _, fun p hp ↦ ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨Nat.lt_succ_self p, hm⟩
        · exact ⟨(hmem p hp').1.trans (Nat.lt_succ_self m), (hmem p hp').2⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact le_rfl
        · exact (hmem p hp').1.le
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩

/-- Structural invariant of `lazySharpKState k T m`. -/
theorem lazySharpKState_inv (k : ℕ) (T : List α) (m : ℕ) :
    (∀ p ∈ (lazySharpKState k T m).1, p < m ∧ p < T.length) ∧
      match (lazySharpKState k T m).2 with
      | none => (lazySharpKState k T m).1 = ∅
      | some j => j ∈ (lazySharpKState k T m).1 ∧ ∀ p ∈ (lazySharpKState k T m).1, p ≤ j := by
  induction m with
  | zero => simp [lazySharpKState]
  | succ m ih =>
    rcases ih with ⟨hmem, hlast⟩
    simp only [lazySharpKState]
    split_ifs with hk hm hkm hcov hinf
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩
    · refine ⟨fun p hp ↦ ?_, Finset.mem_insert_self m _, fun p hp ↦ ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨Nat.lt_succ_self p, hm⟩
        · exact ⟨(hmem p hp').1.trans (Nat.lt_succ_self m), (hmem p hp').2⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact le_rfl
        · exact (hmem p hp').1.le
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩
    · exact ⟨fun p hp ↦ ⟨(hmem p hp).1.trans (Nat.lt_succ_self m), (hmem p hp).2⟩, hlast⟩

theorem lazyKState_take (k : ℕ) (T : List α) {m r : ℕ} (hmr : m ≤ r) :
    lazyKState k (T.take r) m = lazyKState k T m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (by omega)
    have hinv := lazyKState_inv k T m
    simp only [lazyKState, ih', List.length_take]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hlt_iff : m < min r T.length ↔ m < T.length := by omega
      simp only [hlt_iff]
      by_cases hmT : m < T.length
      · simp only [hmT, ↓reduceIte]
        have hstart_le : (match (lazyKState k T m).2 with
            | none => m + 1 - k
            | some j => max (j + 1) (m + 1 - k)) ≤ m := by
          cases h2 : (lazyKState k T m).2 with
          | none => simp only; omega
          | some j =>
            rw [h2] at hinv
            have hj : j < m := (hinv.1 j hinv.2.1).1
            simp only [max_le_iff]; omega
        rw [subword_take (by omega), List.take_take, Nat.min_eq_left (by omega)]
      · simp [hmT]

theorem lazyStringState_take (T : List α) {m r : ℕ} (hmr : m ≤ r) :
    lazyStringState (T.take r) m = lazyStringState T m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (by omega)
    have hinv := lazyStringState_inv T m
    simp only [lazyStringState, ih', List.length_take]
    have hlt_iff : m < min r T.length ↔ m < T.length := by omega
    simp only [hlt_iff]
    by_cases hmT : m < T.length
    · simp only [hmT, ↓reduceIte]
      have hstart_le : (match (lazyStringState T m).2 with
          | none => 0
          | some j => j + 1) ≤ m := by
        cases h2 : (lazyStringState T m).2 with
        | none => simp only; omega
        | some j =>
          rw [h2] at hinv
          have hj : j < m := (hinv.1 j hinv.2.1).1
          simp only; omega
      rw [subword_take (by omega), List.take_take, Nat.min_eq_left (by omega)]
    · simp [hmT]

theorem lazySharpKState_take (k : ℕ) (T : List α) {m r : ℕ} (hmr : m ≤ r) :
    lazySharpKState k (T.take r) m = lazySharpKState k T m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (by omega)
    simp only [lazySharpKState, ih', List.length_take]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hlt_iff : m < min r T.length ↔ m < T.length := by omega
      simp only [hlt_iff]
      by_cases hmT : m < T.length
      · simp only [hmT, ↓reduceIte]
        by_cases hkm : k ≤ m + 1
        · simp only [hkm, ↓reduceIte]
          rw [subword_take (by omega), List.take_take, Nat.min_eq_left (by omega)]
        · simp [hkm]
      · simp [hmT]

/-- When `m ≤ k` and `k ≥ 1`, `lazyKState k T m` coincides with `lazyStringState T m`. -/
theorem lazyKState_eq_lazyStringState {k : ℕ} (hk : 1 ≤ k) (T : List α) {m : ℕ} (hmk : m ≤ k) :
    lazyKState k T m = lazyStringState T m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (by omega)
    have hk0 : k ≠ 0 := by omega
    have hsub0 : m + 1 - k = 0 := by omega
    simp only [lazyKState, lazyStringState, hk0, ↓reduceIte, ih', hsub0]
    cases h2 : (lazyStringState T m).2 with
    | none => simp
    | some j => simp

theorem lazyKAttractor_eq_lazyStringAttractor {T : List α} (hT : 1 ≤ T.length) :
    lazyKAttractor T.length T = lazyStringAttractor T := by
  unfold lazyKAttractor lazyStringAttractor
  exact congrArg Prod.fst (lazyKState_eq_lazyStringState hT T le_rfl)

theorem lazyKAttractor_length_eq_lazyStringAttractor (T : List α) :
    lazyKAttractor T.length T = lazyStringAttractor T := by
  rcases eq_or_ne T [] with rfl | hT
  · simp [lazyKAttractor, lazyStringAttractor, lazyKState, lazyStringState]
  · exact lazyKAttractor_eq_lazyStringAttractor (List.length_pos_iff.mpr hT)

theorem lazyKState_mono_marks (k : ℕ) (T : List α) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (lazyKState k T m₁).1 ⊆ (lazyKState k T m₂).1 := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step n _ ih =>
    intro p hp
    have hp' := ih hp
    simp only [lazyKState]
    split_ifs
    · exact hp'
    · exact hp'
    · exact Finset.mem_insert_of_mem hp'
    · exact hp'

theorem lazyKState_filter_lt (k : ℕ) (T : List α) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ((lazyKState k T m₂).1).filter (· < m₁) = (lazyKState k T m₁).1 := by
  induction h with
  | refl =>
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hp ↦ ((lazyKState_inv k T m₁).1 p hp).1
  | @step n hle ih =>
    have hstep : ((lazyKState k T (n + 1)).1).filter (· < m₁) =
        ((lazyKState k T n).1).filter (· < m₁) := by
      ext p
      simp only [lazyKState, Finset.mem_filter]
      split_ifs
      · rfl
      · rfl
      · simp only [Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hpm⟩
          · exact absurd hpm (not_lt.mpr hle)
          · exact ⟨hp, hpm⟩
        · rintro ⟨hp, hpm⟩
          exact ⟨Or.inr hp, hpm⟩
      · rfl
    rw [hstep, ih]

theorem lazyStringState_filter_lt (T : List α) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ((lazyStringState T m₂).1).filter (· < m₁) = (lazyStringState T m₁).1 := by
  induction h with
  | refl =>
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hp ↦ ((lazyStringState_inv T m₁).1 p hp).1
  | @step n hle ih =>
    have hstep : ((lazyStringState T (n + 1)).1).filter (· < m₁) =
        ((lazyStringState T n).1).filter (· < m₁) := by
      ext p
      simp only [lazyStringState, Finset.mem_filter]
      split_ifs
      · rfl
      · simp only [Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hpm⟩
          · exact absurd hpm (not_lt.mpr hle)
          · exact ⟨hp, hpm⟩
        · rintro ⟨hp, hpm⟩
          exact ⟨Or.inr hp, hpm⟩
      · rfl
    rw [hstep, ih]

theorem lazySharpKState_filter_lt (k : ℕ) (T : List α) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ((lazySharpKState k T m₂).1).filter (· < m₁) = (lazySharpKState k T m₁).1 := by
  induction h with
  | refl =>
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hp ↦ ((lazySharpKState_inv k T m₁).1 p hp).1
  | @step n hle ih =>
    have hstep : ((lazySharpKState k T (n + 1)).1).filter (· < m₁) =
        ((lazySharpKState k T n).1).filter (· < m₁) := by
      ext p
      simp only [lazySharpKState, Finset.mem_filter]
      split_ifs
      · rfl
      · rfl
      · rfl
      · simp only [Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hpm⟩
          · exact absurd hpm (not_lt.mpr hle)
          · exact ⟨hp, hpm⟩
        · rintro ⟨hp, hpm⟩
          exact ⟨Or.inr hp, hpm⟩
      · rfl
      · rfl
    rw [hstep, ih]

/-- Every mark `m` inserted by `lazyKState k T` is caused by a novel substring of length `≤ k`
ending at `m` and starting strictly after all earlier marks. -/
theorem lazyKState_mem_novel {k : ℕ} {T : List α} {m n : ℕ} (hmn : m < n)
    (hm : m ∈ (lazyKState k T n).1) :
    1 ≤ k ∧ m < T.length ∧
      let start := match (lazyKState k T m).2 with
        | none => m + 1 - k
        | some j => max (j + 1) (m + 1 - k)
      start ≤ m ∧ m + 1 - start ≤ k ∧
        (∀ p ∈ (lazyKState k T m).1, p < start) ∧
        ¬ (subword T start (m + 1 - start) <:+: T.take m) := by
  have hm_succ : m ∈ (lazyKState k T (m + 1)).1 := by
    have hf := lazyKState_filter_lt k T (m₁ := m + 1) (m₂ := n) hmn
    rw [← hf]
    exact Finset.mem_filter.mpr ⟨hm, Nat.lt_succ_self m⟩
  have hm_not : m ∉ (lazyKState k T m).1 := fun h ↦
    Nat.lt_irrefl m ((lazyKState_inv k T m).1 m h).1
  simp only [lazyKState] at hm_succ
  split_ifs at hm_succ with hk hmT hinf
  · exact absurd hm_succ hm_not
  · exact absurd hm_succ hm_not
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hinv := lazyKState_inv k T m
    refine ⟨hk1, hmT, ?_, ?_, ?_, hinf⟩
    · cases h2 : (lazyKState k T m).2 with
      | none => simp only; omega
      | some j =>
        rw [h2] at hinv
        have hj : j < m := (hinv.1 j hinv.2.1).1
        simp only [max_le_iff]; omega
    · cases h2 : (lazyKState k T m).2 with
      | none => simp only; omega
      | some j => simp only; omega
    · intro p hp
      cases h2 : (lazyKState k T m).2 with
      | none =>
        rw [h2] at hinv
        rw [hinv.2] at hp
        exact absurd hp (Finset.notMem_empty p)
      | some j =>
        rw [h2] at hinv
        have hpj : p ≤ j := hinv.2.2 p hp
        simp only; omega
  · exact absurd hm_succ hm_not

/-- Every mark `m` inserted by `lazyStringState T` is caused by a novel substring starting
immediately after the previous mark (or at `0`) and ending at `m`. -/
theorem lazyStringState_mem_novel {T : List α} {m n : ℕ} (hmn : m < n)
    (hm : m ∈ (lazyStringState T n).1) :
    m < T.length ∧
      let start := match (lazyStringState T m).2 with
        | none => 0
        | some j => j + 1
      start ≤ m ∧
        (∀ p ∈ (lazyStringState T m).1, p < start) ∧
        ¬ (subword T start (m + 1 - start) <:+: T.take m) := by
  have hm_succ : m ∈ (lazyStringState T (m + 1)).1 := by
    have hf := lazyStringState_filter_lt T (m₁ := m + 1) (m₂ := n) hmn
    rw [← hf]
    exact Finset.mem_filter.mpr ⟨hm, Nat.lt_succ_self m⟩
  have hm_not : m ∉ (lazyStringState T m).1 := fun h ↦
    Nat.lt_irrefl m ((lazyStringState_inv T m).1 m h).1
  simp only [lazyStringState] at hm_succ
  split_ifs at hm_succ with hmT hinf
  · exact absurd hm_succ hm_not
  · have hinv := lazyStringState_inv T m
    refine ⟨hmT, ?_, ?_, hinf⟩
    · cases h2 : (lazyStringState T m).2 with
      | none => simp only; omega
      | some j =>
        rw [h2] at hinv
        have hj : j < m := (hinv.1 j hinv.2.1).1
        simp only; omega
    · intro p hp
      cases h2 : (lazyStringState T m).2 with
      | none =>
        rw [h2] at hinv
        rw [hinv.2] at hp
        exact absurd hp (Finset.notMem_empty p)
      | some j =>
        rw [h2] at hinv
        have hpj : p ≤ j := hinv.2.2 p hp
        simp only; omega
  · exact absurd hm_succ hm_not

/-- Every mark `m` inserted by `lazySharpKState k T` is caused by a novel substring of length `k`
ending at `m` and starting strictly after all earlier marks. -/
theorem lazySharpKState_mem_novel {k : ℕ} {T : List α} {m n : ℕ} (hmn : m < n)
    (hm : m ∈ (lazySharpKState k T n).1) :
    1 ≤ k ∧ m < T.length ∧ k ≤ m + 1 ∧
      (∀ p ∈ (lazySharpKState k T m).1, p < m + 1 - k) ∧
      ¬ (subword T (m + 1 - k) k <:+: T.take m) := by
  have hm_succ : m ∈ (lazySharpKState k T (m + 1)).1 := by
    have hf := lazySharpKState_filter_lt k T (m₁ := m + 1) (m₂ := n) hmn
    rw [← hf]
    exact Finset.mem_filter.mpr ⟨hm, Nat.lt_succ_self m⟩
  have hm_not : m ∉ (lazySharpKState k T m).1 := fun h ↦
    Nat.lt_irrefl m ((lazySharpKState_inv k T m).1 m h).1
  simp only [lazySharpKState] at hm_succ
  split_ifs at hm_succ with hk hmT hkm hcov hinf
  · exact absurd hm_succ hm_not
  · exact absurd hm_succ hm_not
  · exact absurd hm_succ hm_not
  · have hinv := lazySharpKState_inv k T m
    refine ⟨Nat.pos_of_ne_zero hk, hmT, hkm, ?_, hinf⟩
    intro p hp
    cases h2 : (lazySharpKState k T m).2 with
    | none =>
      rw [h2] at hinv
      rw [hinv.2] at hp
      exact absurd hp (Finset.notMem_empty p)
    | some j =>
      rw [h2] at hinv hcov
      have hpj : p ≤ j := hinv.2.2 p hp
      simp only [decide_eq_true_eq, not_le] at hcov
      omega
  · exact absurd hm_succ hm_not
  · exact absurd hm_succ hm_not

/-- Validity of `lazyKState k T m` as a `k`-attractor of `T.take m`. -/
theorem isKAttractor_lazyKState (k : ℕ) (T : List α) {m : ℕ} (hm : m ≤ T.length) :
    IsKAttractor k (T.take m) (lazyKState k T m).1 := by
  induction m with
  | zero => simpa [lazyKState] using isKAttractor_nil k
  | succ m ih =>
    have ih' := ih (by omega)
    have hinv := lazyKState_inv k T (m + 1)
    have hinv_m := lazyKState_inv k T m
    rw [isKAttractor_iff]
    refine ⟨fun p hp ↦ by rw [List.length_take]; exact lt_min (hinv.1 p hp).1 (hinv.1 p hp).2, ?_⟩
    intro w hw1 hwk hinf
    obtain ⟨i, hi_occ, hi_le⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
    by_cases hlt : i + w.length ≤ m
    · have hinf_m : w <:+: T.take m := (hi_occ.take hlt).isInfix
      obtain ⟨i', hi', p, hp, hle, hltp⟩ := (isKAttractor_iff.mp ih').2 w hw1 hwk hinf_m
      have hp' : p ∈ (lazyKState k T (m + 1)).1 :=
        lazyKState_mono_marks k T (Nat.le_succ m) hp
      obtain ⟨hi'_T, hi'_m⟩ := hi'.of_take
      exact ⟨i', hi'_T.take (by omega), p, hp', hle, hltp⟩
    · have hend : i + w.length = m + 1 := by omega
      have hk0 : k ≠ 0 := by omega
      have hmT : m < T.length := by omega
      let st := lazyKState k T m
      let start := match st.2 with
        | none => m + 1 - k
        | some j => max (j + 1) (m + 1 - k)
      by_cases hi_start : i < start
      · have hik : m + 1 - k ≤ i := by omega
        cases h2 : st.2 with
        | none =>
          have : start = m + 1 - k := by simp [start, h2]
          omega
        | some j =>
          have hst_j : start = max (j + 1) (m + 1 - k) := by simp [start, h2]
          have hij : i ≤ j := by omega
          rw [h2] at hinv_m
          have hj_mem : j ∈ (lazyKState k T (m + 1)).1 :=
            lazyKState_mono_marks k T (Nat.le_succ m) hinv_m.2.1
          have hj_lt : j < m := (hinv_m.1 j hinv_m.2.1).1
          exact ⟨i, hi_occ.take hi_le, j, hj_mem, hij, by omega⟩
      · have hstart_le : start ≤ i := by omega
        have hw_suf : w <:+ subword T start (m + 1 - start) := by
          refine ⟨subword T start (i - start), ?_⟩
          have hsub : subword T start (m + 1 - start) =
              subword T start (i - start) ++ subword T i w.length := by
            have h1 : m + 1 - start = (i - start) + w.length := by omega
            rw [h1, subword_add, show start + (i - start) = i by omega]
          rw [hsub, (isOccurrence_iff.mp hi_occ).2]
        by_cases hcand : subword T start (m + 1 - start) <:+: T.take m
        · have hinf_m : w <:+: T.take m := hw_suf.isInfix.trans hcand
          obtain ⟨i', hi', p, hp, hle, hltp⟩ := (isKAttractor_iff.mp ih').2 w hw1 hwk hinf_m
          have hp' : p ∈ (lazyKState k T (m + 1)).1 :=
            lazyKState_mono_marks k T (Nat.le_succ m) hp
          obtain ⟨hi'_T, hi'_m⟩ := hi'.of_take
          exact ⟨i', hi'_T.take (by omega), p, hp', hle, hltp⟩
        · have hm_mem : m ∈ (lazyKState k T (m + 1)).1 := by
            simp only [lazyKState, hk0, ↓reduceIte, hmT]
            change m ∈ (if subword T start (m + 1 - start) <:+: T.take m then st
              else (insert m st.1, some m)).1
            simp only [hcand, ↓reduceIte]
            exact Finset.mem_insert_self m _
          exact ⟨i, hi_occ.take hi_le, m, hm_mem, by omega, by omega⟩

/-- Validity of `lazySharpKState k T m` as a sharp `k`-attractor of `T.take m`. -/
theorem isSharpKAttractor_lazySharpKState (k : ℕ) (T : List α) {m : ℕ} (hm : m ≤ T.length) :
    IsSharpKAttractor k (T.take m) (lazySharpKState k T m).1 := by
  induction m with
  | zero => simpa [lazySharpKState] using isSharpKAttractor_nil k
  | succ m ih =>
    have ih' := ih (by omega)
    have hinv := lazySharpKState_inv k T (m + 1)
    have hinv_m := lazySharpKState_inv k T m
    have hmono : (lazySharpKState k T m).1 ⊆ (lazySharpKState k T (m + 1)).1 := by
      intro p hp
      simp only [lazySharpKState]
      split_ifs
      · exact hp
      · exact hp
      · exact hp
      · exact Finset.mem_insert_of_mem hp
      · exact hp
      · exact hp
    rw [isSharpKAttractor_iff]
    refine ⟨fun p hp ↦ by rw [List.length_take]; exact lt_min (hinv.1 p hp).1 (hinv.1 p hp).2, ?_⟩
    intro w hw1 hwk hinf
    obtain ⟨i, hi_occ, hi_le⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
    by_cases hlt : i + w.length ≤ m
    · have hinf_m : w <:+: T.take m := (hi_occ.take hlt).isInfix
      obtain ⟨i', hi', p, hp, hle, hltp⟩ := (isSharpKAttractor_iff.mp ih').2 w hw1 hwk hinf_m
      obtain ⟨hi'_T, hi'_m⟩ := hi'.of_take
      exact ⟨i', hi'_T.take (by omega), p, hmono hp, hle, hltp⟩
    · have hend : i + k = m + 1 := by omega
      have hi_eq : i = m + 1 - k := by omega
      have hk0 : k ≠ 0 := by omega
      have hmT : m < T.length := by omega
      have hkm : k ≤ m + 1 := by omega
      have hw_eq : w = subword T (m + 1 - k) k := by
        rw [← hi_eq, ← hwk, (isOccurrence_iff.mp hi_occ).2]
      by_cases hinf_m : w <:+: T.take m
      · obtain ⟨i', hi', p, hp, hle, hltp⟩ := (isSharpKAttractor_iff.mp ih').2 w hw1 hwk hinf_m
        obtain ⟨hi'_T, hi'_m⟩ := hi'.of_take
        exact ⟨i', hi'_T.take (by omega), p, hmono hp, hle, hltp⟩
      · cases h2 : (lazySharpKState k T m).2 with
        | none =>
          have hm_mem : m ∈ (lazySharpKState k T (m + 1)).1 := by
            simp only [lazySharpKState, hk0, ↓reduceIte, hmT, hkm, h2, Bool.false_eq_true,
              ← hw_eq, hinf_m]
            exact Finset.mem_insert_self m _
          exact ⟨i, hi_occ.take hi_le, m, hm_mem, by omega, by omega⟩
        | some j =>
          rw [h2] at hinv_m
          by_cases hcov : m + 1 - k ≤ j
          · have hj_lt : j < m := (hinv_m.1 j hinv_m.2.1).1
            exact ⟨i, hi_occ.take hi_le, j, hmono hinv_m.2.1, by omega, by omega⟩
          · have hm_mem : m ∈ (lazySharpKState k T (m + 1)).1 := by
              simp only [lazySharpKState, hk0, ↓reduceIte, hmT, hkm, h2, decide_eq_true_eq,
                hcov, ← hw_eq, hinf_m]
              exact Finset.mem_insert_self m _
            exact ⟨i, hi_occ.take hi_le, m, hm_mem, by omega, by omega⟩

/-- `lazyKAttractor k T` is a valid `k`-attractor of `T`. -/
theorem isKAttractor_lazyKAttractor (k : ℕ) (T : List α) :
    IsKAttractor k T (lazyKAttractor k T) := by
  simpa [lazyKAttractor, List.take_length] using isKAttractor_lazyKState k T le_rfl

/-- `lazyStringAttractor T` is a valid string attractor of `T`. -/
theorem isStringAttractor_lazyStringAttractor (T : List α) :
    IsStringAttractor T (lazyStringAttractor T) := by
  rw [isStringAttractor_iff_isKAttractor, ← lazyKAttractor_length_eq_lazyStringAttractor]
  exact isKAttractor_lazyKAttractor T.length T

/-- `lazySharpKAttractor k T` is a valid sharp `k`-attractor of `T`. -/
theorem isSharpKAttractor_lazySharpKAttractor (k : ℕ) (T : List α) :
    IsSharpKAttractor k T (lazySharpKAttractor k T) := by
  simpa [lazySharpKAttractor, List.take_length] using isSharpKAttractor_lazySharpKState k T le_rfl

/-- The `Lazy` online algorithm for the `k`-attractor problem (`main.tex:232-238`). -/
def lazyKAlg (k : ℕ) : OnlineAttractorAlg α where
  decideMark p c := decide (p.length ∈ (lazyKState k (p ++ [c]) (p.length + 1)).1)

/-- The `Lazy` online algorithm for the string attractor problem (`main.tex:234-238`). -/
def lazyStringAlg : OnlineAttractorAlg α where
  decideMark p c := decide (p.length ∈ (lazyStringState (p ++ [c]) (p.length + 1)).1)

/-- The `Lazy` online algorithm for the sharp `k`-attractor problem (`main.tex:253`). -/
def lazySharpKAlg (k : ℕ) : OnlineAttractorAlg α where
  decideMark p c := decide (p.length ∈ (lazySharpKState k (p ++ [c]) (p.length + 1)).1)

theorem lazyKAlg_run (k : ℕ) (T : List α) : (lazyKAlg k).run T = lazyKAttractor k T := by
  ext i
  rw [OnlineAttractorAlg.mem_run_iff, lazyKAttractor]
  constructor
  · rintro ⟨hi, hdec⟩
    simp only [lazyKAlg, decide_eq_true_eq, ← List.take_succ_eq_append_getElem hi,
      List.length_take, Nat.min_eq_left hi.le] at hdec
    rw [lazyKState_take k T le_rfl] at hdec
    exact lazyKState_mono_marks k T hi hdec
  · intro hi_mem
    have hi : i < T.length := ((lazyKState_inv k T T.length).1 i hi_mem).2
    refine ⟨hi, ?_⟩
    simp only [lazyKAlg, decide_eq_true_eq, ← List.take_succ_eq_append_getElem hi,
      List.length_take, Nat.min_eq_left hi.le, lazyKState_take k T le_rfl]
    rw [← lazyKState_filter_lt k T hi]
    exact Finset.mem_filter.mpr ⟨hi_mem, Nat.lt_succ_self i⟩

theorem lazyStringAlg_run (T : List α) : lazyStringAlg.run T = lazyStringAttractor T := by
  ext i
  rw [OnlineAttractorAlg.mem_run_iff, lazyStringAttractor]
  constructor
  · rintro ⟨hi, hdec⟩
    simp only [lazyStringAlg, decide_eq_true_eq, ← List.take_succ_eq_append_getElem hi,
      List.length_take, Nat.min_eq_left hi.le] at hdec
    rw [lazyStringState_take T le_rfl] at hdec
    rw [← lazyStringState_filter_lt T hi] at hdec
    exact (Finset.mem_filter.mp hdec).1
  · intro hi_mem
    have hi : i < T.length := ((lazyStringState_inv T T.length).1 i hi_mem).2
    refine ⟨hi, ?_⟩
    simp only [lazyStringAlg, decide_eq_true_eq, ← List.take_succ_eq_append_getElem hi,
      List.length_take, Nat.min_eq_left hi.le, lazyStringState_take T le_rfl]
    rw [← lazyStringState_filter_lt T hi]
    exact Finset.mem_filter.mpr ⟨hi_mem, Nat.lt_succ_self i⟩

theorem lazySharpKAlg_run (k : ℕ) (T : List α) :
    (lazySharpKAlg k).run T = lazySharpKAttractor k T := by
  ext i
  rw [OnlineAttractorAlg.mem_run_iff, lazySharpKAttractor]
  constructor
  · rintro ⟨hi, hdec⟩
    simp only [lazySharpKAlg, decide_eq_true_eq, ← List.take_succ_eq_append_getElem hi,
      List.length_take, Nat.min_eq_left hi.le] at hdec
    rw [lazySharpKState_take k T le_rfl] at hdec
    rw [← lazySharpKState_filter_lt k T hi] at hdec
    exact (Finset.mem_filter.mp hdec).1
  · intro hi_mem
    have hi : i < T.length := ((lazySharpKState_inv k T T.length).1 i hi_mem).2
    refine ⟨hi, ?_⟩
    simp only [lazySharpKAlg, decide_eq_true_eq, ← List.take_succ_eq_append_getElem hi,
      List.length_take, Nat.min_eq_left hi.le, lazySharpKState_take k T le_rfl]
    rw [← lazySharpKState_filter_lt k T hi]
    exact Finset.mem_filter.mpr ⟨hi_mem, Nat.lt_succ_self i⟩

/-- `lazyKAlg k` is a valid online `k`-attractor algorithm. -/
theorem isValidKAttractor_lazyKAlg (k : ℕ) : (lazyKAlg (α := α) k).IsValidKAttractor k :=
  OnlineAttractorAlg.isValidKAttractor_iff.mpr fun T ↦
    lazyKAlg_run k T ▸ isKAttractor_lazyKAttractor k T

/-- `lazyStringAlg` is a valid online string attractor algorithm. -/
theorem isValidStringAttractor_lazyStringAlg :
    (lazyStringAlg (α := α)).IsValidStringAttractor :=
  OnlineAttractorAlg.isValidStringAttractor_iff.mpr fun T ↦
    lazyStringAlg_run T ▸ isStringAttractor_lazyStringAttractor T

/-- `lazySharpKAlg k` is a valid online sharp `k`-attractor algorithm. -/
theorem isValidSharpKAttractor_lazySharpKAlg (k : ℕ) :
    (lazySharpKAlg (α := α) k).IsValidSharpKAttractor k :=
  OnlineAttractorAlg.isValidSharpKAttractor_iff.mpr fun T ↦
    lazySharpKAlg_run k T ▸ isSharpKAttractor_lazySharpKAttractor k T

theorem lazyKAttractor_take (k : ℕ) (T : List α) (m : ℕ) :
    lazyKAttractor k (T.take m) = (lazyKAttractor k T).filter (· < m) := by
  rw [← lazyKAlg_run, ← lazyKAlg_run, OnlineAttractorAlg.run_take]

theorem lazyStringAttractor_take (T : List α) (m : ℕ) :
    lazyStringAttractor (T.take m) = (lazyStringAttractor T).filter (· < m) := by
  rw [← lazyStringAlg_run, ← lazyStringAlg_run, OnlineAttractorAlg.run_take]

theorem lazySharpKAttractor_take (k : ℕ) (T : List α) (m : ℕ) :
    lazySharpKAttractor k (T.take m) = (lazySharpKAttractor k T).filter (· < m) := by
  rw [← lazySharpKAlg_run, ← lazySharpKAlg_run, OnlineAttractorAlg.run_take]

theorem card_lazyKAttractor_append_ge (k : ℕ) (T₁ T₂ : List α) :
    (lazyKAttractor k T₁).card ≤ (lazyKAttractor k (T₁ ++ T₂)).card := by
  rw [← lazyKAlg_run, ← lazyKAlg_run]
  exact (lazyKAlg k).card_run_append_ge T₁ T₂

theorem card_lazySharpKAttractor_append_ge (k : ℕ) (T₁ T₂ : List α) :
    (lazySharpKAttractor k T₁).card ≤ (lazySharpKAttractor k (T₁ ++ T₂)).card := by
  rw [← lazySharpKAlg_run, ← lazySharpKAlg_run]
  exact (lazySharpKAlg k).card_run_append_ge T₁ T₂

/-- Mapping a string along an injective alphabet map preserves `lazyKState`. -/
theorem lazyKState_map {β : Type*} [DecidableEq β] (k : ℕ) {f : α → β}
    (hf : Function.Injective f) (T : List α) (m : ℕ) :
    lazyKState k (T.map f) m = lazyKState k T m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lazyKState, ih, List.length_map]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      by_cases hm : m < T.length
      · simp only [hm, ↓reduceIte, subword_map, ← List.map_take, map_isInfix_map_iff hf]
      · simp [hm]

/-- Mapping a string along an injective alphabet map preserves `lazyKAttractor`. -/
theorem lazyKAttractor_map {β : Type*} [DecidableEq β] (k : ℕ) {f : α → β}
    (hf : Function.Injective f) (T : List α) :
    lazyKAttractor k (T.map f) = lazyKAttractor k T := by
  simp only [lazyKAttractor, List.length_map, lazyKState_map k hf]

/-- Mapping a string along an injective alphabet map preserves `lazySharpKState`. -/
theorem lazySharpKState_map {β : Type*} [DecidableEq β] (k : ℕ) {f : α → β}
    (hf : Function.Injective f) (T : List α) (m : ℕ) :
    lazySharpKState k (T.map f) m = lazySharpKState k T m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lazySharpKState, ih, List.length_map]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      by_cases hm : m < T.length
      · simp only [hm, ↓reduceIte]
        by_cases hkm : k ≤ m + 1
        · simp only [hkm, ↓reduceIte, subword_map, ← List.map_take, map_isInfix_map_iff hf]
        · simp [hkm]
      · simp [hm]

/-- Mapping a string along an injective alphabet map preserves `lazySharpKAttractor`. -/
theorem lazySharpKAttractor_map {β : Type*} [DecidableEq β] (k : ℕ) {f : α → β}
    (hf : Function.Injective f) (T : List α) :
    lazySharpKAttractor k (T.map f) = lazySharpKAttractor k T := by
  simp only [lazySharpKAttractor, List.length_map, lazySharpKState_map k hf]

end LazyAlgorithm

end Papers.arxiv_2407_15599

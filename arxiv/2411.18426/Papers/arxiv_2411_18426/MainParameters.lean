module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun
   Zhang, "Non-uniform Cross-intersecting Families", arXiv:2411.18426,
   https://arxiv.org/abs/2411.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18426.GeneratingFamilies

import Mathlib.Tactic.FinCases

/-!
# Main-Theorem Parameters, Upper-Bound Expressions, and Non-Vacuity Benchmarks

This module defines the extremal bound parameters and bound expressions for Jia, Xiang, Xiao, and
Zhang, *"Non-uniform Cross-intersecting Families"* (`arXiv:2411.18426`):

1. `twoLargestMax`: computes `(k₁, k₂)` with `k₁ ≥ k₂` as the largest and second-largest
   maximum element sizes across `R : Fin m → Finset ℕ`.
2. `otherMaxMin` (`\tilde{k}^γ`) and `paperKMin` (`k_{min}^γ`): comparison lemmas showing
   `paperKMin ≤ otherMaxMin` and equality when every `R j` is a singleton.
3. `starSumBound`, `mConfigSum`, `mainBound`, `paperMainBound`: the star sum, the
   `ℳ₁`/`ℳ₂` sum, the repaired main bound using `otherMaxMin`, and the source's un-repaired
   `paperMainBound` using `paperKMin`.
4. Concrete non-vacuity benchmarks on `Fin 6` and `Fin 8`.

## Source correspondence

From `main.tex` (Section 1, Theorem `\ref{maintheorem}`):
- `twoLargestMax`: `k_1, k_2`.
- `paperKMin`: `k_{min}^{\gamma} = \min \{x \in R_j : j \in [m] \setminus \{\gamma\}\}`.
- `otherMaxMin`: `\tilde{k}^\gamma = \min \{\max R_j : j \in [m] \setminus \{\gamma\}\}`
  (repaired threshold).
- `starSumBound`, `mConfigSum`, `mainBound`, `paperMainBound`: upper-bound expressions.

## Formalization Notes

In `main.tex` (lines 217, 221, 226–227, 430, 436, 440, 471, 476–477), the source defines
`k_{min}^\gamma` as `paperKMin`, whereas its proof requires `otherMaxMin`. Both functions are
provided here; counterexamples comparing `paperMainBound` against `mainBound` live in
`ErrataCounterexamples.lean`.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Largest and second-largest maximum sizes -/

section MainParameters

/-- Single step updating a `(largest, secondLargest)` pair with a new value `x`. -/
@[expose] def twoLargestStep (p : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  if p.1 ≤ x then (x, p.1) else if p.2 ≤ x then (p.1, x) else p

/-- Prefix fold computing the largest and second-largest values of `f` on `0, ..., k - 1`. -/
@[expose] def twoLargestAux (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => twoLargestStep (twoLargestAux f k) (f k)

private lemma twoLargestAux_snd_le_fst (f : ℕ → ℕ) (k : ℕ) :
    (twoLargestAux f k).2 ≤ (twoLargestAux f k).1 := by
  induction k with
  | zero => simp [twoLargestAux]
  | succ k _ => rw [twoLargestAux, twoLargestStep]; split_ifs <;> omega

private lemma twoLargestAux_spec (f : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (twoLargestAux f k).2 ≤ (twoLargestAux f k).1 ∧
      ∃ i₁ < k, f i₁ = (twoLargestAux f k).1 ∧
        (∀ j < k, j ≠ i₁ → f j ≤ (twoLargestAux f k).2) ∧
        (2 ≤ k → ∃ i₂ < k, i₂ ≠ i₁ ∧ f i₂ = (twoLargestAux f k).2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [twoLargestAux, twoLargestStep, Nat.zero_le, ite_true]
      exact ⟨trivial, 0, Nat.zero_lt_one, rfl, fun j hj _ ↦ by omega, fun h2 ↦ by omega⟩
    · obtain ⟨hle, i₁, hi₁, hmax, hbound, hsecond⟩ := ih hkpos
      rw [twoLargestAux, twoLargestStep]; set p := twoLargestAux f k
      by_cases h1 : p.1 ≤ f k
      · rw [ite_eq_left h1]
        refine ⟨h1, k, Nat.lt_succ_self k, rfl, fun j hj _ ↦ ?_,
          fun _ ↦ ⟨i₁, Nat.lt_succ_of_lt hi₁, hi₁.ne, hmax⟩⟩
        rcases eq_or_ne j i₁ with rfl | hji₁
        · exact hmax.le
        · exact (hbound j (by omega) hji₁).trans hle
      · rw [ite_eq_right h1]
        by_cases h2 : p.2 ≤ f k
        · rw [ite_eq_left h2]
          refine ⟨by omega, i₁, Nat.lt_succ_of_lt hi₁, hmax, fun j hj hji₁ ↦ ?_,
            fun _ ↦ ⟨k, Nat.lt_succ_self k, hi₁.ne', rfl⟩⟩
          rcases eq_or_ne j k with rfl | hjk
          · exact le_rfl
          · exact (hbound j (by omega) hji₁).trans h2
        · rw [ite_eq_right h2]
          refine ⟨hle, i₁, Nat.lt_succ_of_lt hi₁, hmax, fun j hj hji₁ ↦ ?_, fun _ ↦ ?_⟩
          · rcases eq_or_ne j k with rfl | hjk
            · omega
            · exact hbound j (by omega) hji₁
          · have hk2 : 2 ≤ k := by
              by_contra hklt; have hk1 : k = 1 := by omega
              have hp2 : p.2 = 0 := by simp [p, hk1, twoLargestAux, twoLargestStep]
              omega
            obtain ⟨i₂, hi₂, hi₂ne, hi₂eq⟩ := hsecond hk2
            exact ⟨i₂, Nat.lt_succ_of_lt hi₂, hi₂ne, hi₂eq⟩

/-- Returns `(k₁, k₂)` with `k₁ ≥ k₂` as the largest and second-largest values of
`i ↦ (R i).sup id` over `i : Fin m`. -/
@[expose] def twoLargestMax (m : ℕ) (R : Fin m → Finset ℕ) : ℕ × ℕ :=
  twoLargestAux (fun k ↦ if hk : k < m then (R ⟨k, hk⟩).sup id else 0) m

/-- Definitional unfolding of `twoLargestMax`. -/
theorem twoLargestMax_def (m : ℕ) (R : Fin m → Finset ℕ) : twoLargestMax m R =
    twoLargestAux (fun k ↦ if hk : k < m then (R ⟨k, hk⟩).sup id else 0) m := rfl

/-- In `twoLargestMax m R = (k₁, k₂)`, we always have `k₂ ≤ k₁`. -/
theorem twoLargestMax_snd_le_fst (m : ℕ) (R : Fin m → Finset ℕ) :
    (twoLargestMax m R).2 ≤ (twoLargestMax m R).1 := twoLargestAux_snd_le_fst _ m

/-- Specification of `twoLargestMax m R`: when `2 ≤ m` and every `R i` is non-empty, there exist
distinct indices `i₁ ≠ i₂` whose maxima achieve `(twoLargestMax m R).1` and `(twoLargestMax m R).2`
and bound all remaining maxima by `(twoLargestMax m R).2`. -/
theorem twoLargestMax_spec {m : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hR : ∀ i : Fin m, (R i).Nonempty) :
    ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
      (R i₁).max' (hR i₁) = (twoLargestMax m R).1 ∧
      (R i₂).max' (hR i₂) = (twoLargestMax m R).2 ∧
      ∀ j : Fin m, j ≠ i₁ → j ≠ i₂ → (R j).max' (hR j) ≤ (twoLargestMax m R).2 := by
  let f : ℕ → ℕ := fun k ↦ if hk : k < m then (R ⟨k, hk⟩).sup id else 0
  obtain ⟨_, i₁, hi₁, hmax, hbound, hsecond⟩ := twoLargestAux_spec f m (by omega)
  obtain ⟨i₂, hi₂, hi₂ne, hi₂eq⟩ := hsecond hm
  refine ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, fun h ↦ hi₂ne (Fin.ext_iff.mp h).symm, ?_, ?_, ?_⟩
  · have hf₁ : f i₁ = (R ⟨i₁, hi₁⟩).max' (hR ⟨i₁, hi₁⟩) := by
      simp [f, hi₁, sup_id_eq_max' (hR ⟨i₁, hi₁⟩)]
    exact hf₁.symm.trans hmax
  · have hf₂ : f i₂ = (R ⟨i₂, hi₂⟩).max' (hR ⟨i₂, hi₂⟩) := by
      simp [f, hi₂, sup_id_eq_max' (hR ⟨i₂, hi₂⟩)]
    exact hf₂.symm.trans hi₂eq
  · intro j hj₁ _
    have hfj : f j.val = (R j).max' (hR j) := by simp [f, j.isLt, sup_id_eq_max' (hR j)]
    exact hfj ▸ hbound j.val j.isLt (fun h ↦ hj₁ (Fin.ext h))

/-- For any distinct `i ≠ j` in `Fin m` (`2 ≤ m`), the sum of maxima `(R i).max' + (R j).max'`
is bounded above by `(twoLargestMax m R).1 + (twoLargestMax m R).2`. -/
theorem max'_add_max'_le_twoLargestMax {m : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hR : ∀ i : Fin m, (R i).Nonempty) {i j : Fin m} (hij : i ≠ j) :
    (R i).max' (hR i) + (R j).max' (hR j) ≤ (twoLargestMax m R).1 + (twoLargestMax m R).2 := by
  obtain ⟨i₁, i₂, h₁₂, hi₁, hi₂, hbound⟩ := twoLargestMax_spec hm hR
  have hle := twoLargestMax_snd_le_fst m R
  have h1 : ∀ k : Fin m, (R k).max' (hR k) ≤ (twoLargestMax m R).1 := fun k ↦ by
    by_cases hk1 : k = i₁
    · rw [hk1, hi₁]
    · by_cases hk2 : k = i₂
      · rw [hk2, hi₂]; exact hle
      · exact (hbound k hk1 hk2).trans hle
  have h2 : ∀ k : Fin m, k ≠ i₁ → (R k).max' (hR k) ≤ (twoLargestMax m R).2 := fun k hk1 ↦ by
    by_cases hk2 : k = i₂
    · rw [hk2, hi₂]
    · exact hbound k hk1 hk2
  rcases eq_or_ne i i₁ with rfl | hii₁
  · exact Nat.add_le_add (h1 i) (h2 j hij.symm)
  · rcases eq_or_ne j i₁ with rfl | hji₁
    · rw [add_comm ((R i).max' _)]
      exact Nat.add_le_add (h1 j) (h2 i hii₁)
    · exact Nat.add_le_add ((h2 i hii₁).trans hle) (h2 j hji₁)

/-- When `0 < m`, `(twoLargestMax m R).1` equals `univ.sup fun i ↦ (R i).sup id`. -/
theorem twoLargestMax_fst_eq_sup {m : ℕ} (hm : 0 < m) (R : Fin m → Finset ℕ) :
    (twoLargestMax m R).1 = univ.sup fun i ↦ (R i).sup id := by
  rw [twoLargestMax_def]
  let f : ℕ → ℕ := fun k ↦ if hk : k < m then (R ⟨k, hk⟩).sup id else 0
  obtain ⟨hle, i₁, hi₁, hmax, hbound, _⟩ := twoLargestAux_spec f m hm
  have hf₁ : f i₁ = (R ⟨i₁, hi₁⟩).sup id := dite_eq_left hi₁
  refine le_antisymm ?_ (Finset.sup_le fun j _ ↦ ?_)
  · rw [← hmax, hf₁]
    exact le_sup (f := fun i : Fin m ↦ (R i).sup id) (mem_univ (⟨i₁, hi₁⟩ : Fin m))
  · rcases eq_or_ne j.val i₁ with hji | hji
    · have hj_eq : j = ⟨i₁, hi₁⟩ := Fin.ext hji; rw [hj_eq, ← hf₁, hmax]
    · have hfj : f j.val = (R j).sup id := dite_eq_left j.isLt
      exact hfj ▸ (hbound j.val j.isLt hji).trans hle

/-! ### 2. Threshold parameters `otherMaxMin` and `paperKMin` -/

/-- The minimum of `max(R_j)` over all indices `j ≠ γ` (`\tilde{k}^γ`). -/
@[expose] def otherMaxMin (m : ℕ) (R : Fin m → Finset ℕ) (γ : Fin m) : ℕ :=
  let s := (univ : Finset (Fin m)).erase γ
  if h : s.Nonempty then (s.image fun j ↦ (R j).sup id).min' (h.image _) else 0

/-- Definitional unfolding of `otherMaxMin`. -/
theorem otherMaxMin_def (m : ℕ) (R : Fin m → Finset ℕ) (γ : Fin m) : otherMaxMin m R γ =
    let s := (univ : Finset (Fin m)).erase γ
    if h : s.Nonempty then (s.image fun j ↦ (R j).sup id).min' (h.image _) else 0 := rfl

/-- Upper bound `otherMaxMin m R γ ≤ (R j).max' (hR j)` for every `j ≠ γ`. -/
theorem otherMaxMin_le {m : ℕ} {R : Fin m → Finset ℕ} (hR : ∀ j : Fin m, (R j).Nonempty)
    {γ j : Fin m} (hj : j ≠ γ) : otherMaxMin m R γ ≤ (R j).max' (hR j) := by
  have hs : ((univ : Finset (Fin m)).erase γ).Nonempty := ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩
  rw [otherMaxMin_def, dite_eq_left hs, ← sup_id_eq_max' (hR j)]
  exact min'_le _ _ (mem_image_of_mem _ (mem_erase.mpr ⟨hj, mem_univ j⟩))

/-- Existence of an index `j ≠ γ` achieving `otherMaxMin m R γ` when `2 ≤ m`. -/
theorem exists_eq_otherMaxMin {m : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hR : ∀ j : Fin m, (R j).Nonempty) (γ : Fin m) :
    ∃ j : Fin m, j ≠ γ ∧ (R j).max' (hR j) = otherMaxMin m R γ := by
  have hcard : 1 ≤ #((univ : Finset (Fin m)).erase γ) := by
    rw [card_erase_of_mem (mem_univ γ), card_univ, Fintype.card_fin]; omega
  have hs : ((univ : Finset (Fin m)).erase γ).Nonempty := card_pos.mp hcard
  rcases mem_image.mp (min'_mem _ (hs.image fun j ↦ (R j).sup id)) with ⟨j, hj, hj_eq⟩
  refine ⟨j, (mem_erase.mp hj).1, ?_⟩
  rw [otherMaxMin_def, dite_eq_left hs, ← sup_id_eq_max' (hR j)]; exact hj_eq

/-- When `2 ≤ m` and `∀ j, R j ⊆ Icc 1 n`, `1 ≤ otherMaxMin m R γ`. -/
theorem one_le_otherMaxMin {m n : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n) (γ : Fin m) :
    1 ≤ otherMaxMin m R γ := by
  obtain ⟨j, _, hj⟩ := exists_eq_otherMaxMin hm hRne γ
  rw [← hj]; exact (mem_Icc.mp (hR j (max'_mem (R j) (hRne j)))).1

/-- When `2 ≤ m` and every `R j` is non-empty, `otherMaxMin m R γ ≤ (twoLargestMax m R).1`. -/
theorem otherMaxMin_le_twoLargestMax_fst {m : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hR : ∀ j : Fin m, (R j).Nonempty) (γ : Fin m) :
    otherMaxMin m R γ ≤ (twoLargestMax m R).1 := by
  obtain ⟨j, _, hj⟩ := exists_eq_otherMaxMin hm hR γ
  rw [← hj, ← sup_id_eq_max' (hR j), twoLargestMax_fst_eq_sup (by omega) R]
  exact le_sup (f := fun i : Fin m ↦ (R i).sup id) (mem_univ j)

/-- For any `a ∈ R γ`, `a + otherMaxMin m R γ ≤ (twoLargestMax m R).1 + (twoLargestMax m R).2`. -/
theorem add_otherMaxMin_le_twoLargestMax {m : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hR : ∀ j : Fin m, (R j).Nonempty) {γ : Fin m} {a : ℕ} (ha : a ∈ R γ) :
    a + otherMaxMin m R γ ≤ (twoLargestMax m R).1 + (twoLargestMax m R).2 := by
  obtain ⟨j, hjγ, hj⟩ := exists_eq_otherMaxMin hm hR γ
  have ha_le : a ≤ (R γ).max' (hR γ) := le_max' (R γ) a ha
  have hsum := max'_add_max'_le_twoLargestMax hm hR hjγ.symm
  omega

/-- The minimum element `k_{min}^γ = min {x ∈ R_j | j ≠ γ}` as defined in the source paper. -/
@[expose] def paperKMin (m : ℕ) (R : Fin m → Finset ℕ) (γ : Fin m) : ℕ :=
  let S := ((univ : Finset (Fin m)).erase γ).biUnion R
  if h : S.Nonempty then S.min' h else 0

/-- Definitional unfolding of `paperKMin`. -/
theorem paperKMin_def (m : ℕ) (R : Fin m → Finset ℕ) (γ : Fin m) : paperKMin m R γ =
    let S := ((univ : Finset (Fin m)).erase γ).biUnion R
    if h : S.Nonempty then S.min' h else 0 := rfl

/-- Upper bound `paperKMin m R γ ≤ x` for every `j ≠ γ` and `x ∈ R j`. -/
theorem paperKMin_le {m : ℕ} (R : Fin m → Finset ℕ) {γ j : Fin m} (hj : j ≠ γ)
    {x : ℕ} (hx : x ∈ R j) : paperKMin m R γ ≤ x := by
  set S := ((univ : Finset (Fin m)).erase γ).biUnion R
  have hxS : x ∈ S := mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, hx⟩
  rw [paperKMin_def, dite_eq_left ⟨x, hxS⟩]; exact min'_le S x hxS

/-- Existence of `j ≠ γ` with `paperKMin m R γ ∈ R j` when `2 ≤ m` and every `R j` is non-empty. -/
theorem exists_eq_paperKMin {m : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hR : ∀ j : Fin m, (R j).Nonempty) (γ : Fin m) :
    ∃ j : Fin m, j ≠ γ ∧ paperKMin m R γ ∈ R j := by
  have hcard : 1 ≤ #((univ : Finset (Fin m)).erase γ) := by
    rw [card_erase_of_mem (mem_univ γ), card_univ, Fintype.card_fin]; omega
  obtain ⟨j₀, hj₀⟩ := card_pos.mp hcard
  obtain ⟨x₀, hx₀⟩ := hR j₀
  set S := ((univ : Finset (Fin m)).erase γ).biUnion R
  have hS : S.Nonempty := ⟨x₀, mem_biUnion.mpr ⟨j₀, hj₀, hx₀⟩⟩
  obtain ⟨j, hj, hmin⟩ := mem_biUnion.mp (min'_mem S hS)
  exact ⟨j, (mem_erase.mp hj).1, by rwa [paperKMin_def, dite_eq_left hS]⟩

/-- Comparison `paperKMin m R γ ≤ otherMaxMin m R γ` when `2 ≤ m` and every `R j` is non-empty. -/
theorem paperKMin_le_otherMaxMin {m : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hR : ∀ j : Fin m, (R j).Nonempty) (γ : Fin m) :
    paperKMin m R γ ≤ otherMaxMin m R γ := by
  obtain ⟨j, hj, hjmax⟩ := exists_eq_otherMaxMin hm hR γ
  rw [← hjmax]; exact paperKMin_le R hj (max'_mem (R j) (hR j))

/-- In the uniform case `∀ j, R j = {r j}`, `paperKMin m R γ = otherMaxMin m R γ`. -/
theorem paperKMin_eq_otherMaxMin_of_singleton {m : ℕ} (hm : 2 ≤ m) (r : Fin m → ℕ)
    (γ : Fin m) : paperKMin m (fun j ↦ {r j}) γ = otherMaxMin m (fun j ↦ {r j}) γ := by
  have hR : ∀ j : Fin m, ({r j} : Finset ℕ).Nonempty := fun j ↦ singleton_nonempty (r j)
  refine le_antisymm (paperKMin_le_otherMaxMin hm hR γ) ?_
  obtain ⟨j, hj, hmem⟩ := exists_eq_paperKMin hm hR γ
  rw [mem_singleton] at hmem
  have hle := otherMaxMin_le hR hj
  simp only [max'_singleton] at hle; omega

/-! ### 3. Upper-bound expressions -/

/-- Principal star sum bound `∑ j : Fin m, ∑ a ∈ R j, (n - 1).choose (a - 1)`. -/
@[expose] def starSumBound (m n : ℕ) (R : Fin m → Finset ℕ) : ℕ :=
  ∑ j : Fin m, ∑ a ∈ R j, (n - 1).choose (a - 1)

/-- Definitional unfolding of `starSumBound`. -/
theorem starSumBound_def (m n : ℕ) (R : Fin m → Finset ℕ) :
    starSumBound m n R = ∑ j : Fin m, ∑ a ∈ R j, (n - 1).choose (a - 1) := rfl

/-- Equality of `starSumBound m n R` with `∑ j : Fin m, #(starFamily n hn (R j))`. -/
theorem starSumBound_eq_sum_card_starFamily {m n : ℕ} (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hR : ∀ j : Fin m, R j ⊆ Icc 1 n) :
    starSumBound m n R = ∑ j : Fin m, #(starFamily n hn (R j)) := by
  rw [starSumBound_def]; exact sum_congr rfl fun j _ ↦ (card_starFamily hn (hR j)).symm

/-- Total size `#(M1Init n k (R γ)) + ∑ α ∈ univ.erase γ, #(M2Init n k (R α))`. -/
def mConfigSum (m n k : ℕ) (R : Fin m → Finset ℕ) (γ : Fin m) : ℕ :=
  #(M1Init n k (R γ)) + ∑ α ∈ univ.erase γ, #(M2Init n k (R α))

/-- Definitional unfolding of `mConfigSum`. -/
theorem mConfigSum_def (m n k : ℕ) (R : Fin m → Finset ℕ) (γ : Fin m) :
    mConfigSum m n k R γ = #(M1Init n k (R γ)) + ∑ α ∈ univ.erase γ, #(M2Init n k (R α)) := by rfl

/-- Binomial expansion of `mConfigSum m n k R γ` when `k ≤ n`. -/
theorem mConfigSum_eq_sum_choose {m n k : ℕ} (hk : k ≤ n) (R : Fin m → Finset ℕ) (γ : Fin m) :
    mConfigSum m n k R γ = (∑ a ∈ R γ, (n.choose a - (n - k).choose a)) +
      ∑ α ∈ univ.erase γ, ∑ b ∈ R α, if k ≤ b then (n - k).choose (b - k) else 0 := by
  rw [mConfigSum_def, card_M1Init hk]
  exact congrArg _ (sum_congr rfl fun α _ ↦ card_M2Init hk (R α))

/-- Guarded binomial expansion of `mConfigSum m n k R γ` when `k ≤ n`. -/
theorem mConfigSum_eq_guardedChoose {m n k : ℕ} (hk : k ≤ n) (R : Fin m → Finset ℕ) (γ : Fin m) :
    mConfigSum m n k R γ = (∑ a ∈ R γ, (n.choose a - (n - k).choose a)) +
      ∑ α ∈ univ.erase γ, ∑ b ∈ R α, guardedChoose (n - k) ((b : ℤ) - k) := by
  rw [mConfigSum_def, card_M1Init hk]
  exact congrArg _ (sum_congr rfl fun α _ ↦ card_M2Init_eq_guardedChoose hk (R α))

/-- When `1 ≤ n` and `R j ⊆ Icc 1 n`, `mConfigSum m n 1 R γ = starSumBound m n R`. -/
theorem mConfigSum_one_eq_starSumBound {m n : ℕ} (hn : 1 ≤ n)
    {R : Fin m → Finset ℕ} (hR : ∀ j : Fin m, R j ⊆ Icc 1 n) (γ : Fin m) :
    mConfigSum m n 1 R γ = starSumBound m n R := by
  rw [mConfigSum_eq_sum_choose hn, starSumBound_def]
  have h1 : ∑ a ∈ R γ, (n.choose a - (n - 1).choose a) =
      ∑ a ∈ R γ, (n - 1).choose (a - 1) := by
    refine sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (mem_Icc.mp (hR γ ha)).1
    have hp : n.choose a = (n - 1).choose (a - 1) + (n - 1).choose a := by
      simpa [Nat.sub_add_cancel hn, Nat.sub_add_cancel ha1] using
        Nat.choose_succ_succ (n - 1) (a - 1)
    omega
  have h2 : ∑ α ∈ univ.erase γ, ∑ b ∈ R α, (if 1 ≤ b then (n - 1).choose (b - 1) else 0) =
      ∑ α ∈ univ.erase γ, ∑ b ∈ R α, (n - 1).choose (b - 1) := by
    refine sum_congr rfl fun α _ ↦ sum_congr rfl fun b hb ↦ ?_
    rw [ite_eq_left (mem_Icc.mp (hR α hb)).1]
  rw [h1, h2, ← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ ∑ a ∈ R j, (n - 1).choose (a - 1))
    (mem_univ γ)]

/-- The repaired main upper bound `max (starSumBound m n R) (univ.sup fun γ ↦ mConfigSum m n
(otherMaxMin m R γ) R γ)`. -/
def mainBound (m n : ℕ) (R : Fin m → Finset ℕ) : ℕ :=
  max (starSumBound m n R) (univ.sup fun γ : Fin m ↦ mConfigSum m n (otherMaxMin m R γ) R γ)

/-- Definitional unfolding of `mainBound`. -/
theorem mainBound_def (m n : ℕ) (R : Fin m → Finset ℕ) : mainBound m n R =
    max (starSumBound m n R)
      (univ.sup fun γ : Fin m ↦ mConfigSum m n (otherMaxMin m R γ) R γ) := by rfl

/-- `starSumBound m n R ≤ mainBound m n R`. -/
theorem starSumBound_le_mainBound (m n : ℕ) (R : Fin m → Finset ℕ) :
    starSumBound m n R ≤ mainBound m n R := le_max_left _ _

/-- For every `γ : Fin m`, `mConfigSum m n (otherMaxMin m R γ) R γ ≤ mainBound m n R`. -/
theorem mConfigSum_otherMaxMin_le_mainBound (m n : ℕ) (R : Fin m → Finset ℕ) (γ : Fin m) :
    mConfigSum m n (otherMaxMin m R γ) R γ ≤ mainBound m n R :=
  (le_sup (f := fun δ : Fin m ↦ mConfigSum m n (otherMaxMin m R δ) R δ) (mem_univ γ)).trans
    (le_max_right _ _)

/-- The un-repaired source-paper upper bound using `paperKMin`:
`max (starSumBound m n R) (univ.sup fun γ ↦ mConfigSum m n (paperKMin m R γ) R γ)`. -/
def paperMainBound (m n : ℕ) (R : Fin m → Finset ℕ) : ℕ :=
  max (starSumBound m n R) (univ.sup fun γ : Fin m ↦ mConfigSum m n (paperKMin m R γ) R γ)

/-- Definitional unfolding of `paperMainBound`. -/
theorem paperMainBound_def (m n : ℕ) (R : Fin m → Finset ℕ) : paperMainBound m n R =
    max (starSumBound m n R)
      (univ.sup fun γ : Fin m ↦ mConfigSum m n (paperKMin m R γ) R γ) := by rfl

end MainParameters

/-! ### 4. Concrete non-vacuity benchmarks on `Fin 6` and `Fin 8` -/

section Benchmarks

private lemma bench_star_isNonempty {m n : ℕ} (hn : 0 < n) (R : Fin m → Finset ℕ)
    (hne : ∀ j : Fin m, (starFamily n hn (R j)).Nonempty) :
    IsNonemptyCrossIntersecting R (fun j ↦ starFamily n hn (R j)) :=
  isNonemptyCrossIntersecting_iff.mpr
    ⟨fun j ↦ starFamily_subset_uniformFamily n hn (R j), hne,
      isCrossIntersectingSeq_iff.mpr fun _ _ _ A hA B hB ↦ by
        simp only [mem_coe, mem_starFamily] at hA hB
        exact not_disjoint_iff.mpr ⟨⟨0, hn⟩, hA.2, hB.2⟩⟩

private lemma bench_mConfig_isNonempty {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (R : Fin 3 → Finset ℕ)
    (hne : ∀ j : Fin 3, (if j = 0 then M1Init n k (R 0) else M2Init n k (R j)).Nonempty) :
    IsNonemptyCrossIntersecting R
      (fun j ↦ if j = 0 then M1Init n k (R 0) else M2Init n k (R j)) := by
  rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff]
  refine ⟨fun j ↦ ?_, hne, fun i j hij A hA B hB ↦ ?_⟩
  · fin_cases j
    · exact M1Init_subset_uniformFamily n k (R 0)
    · exact M2Init_subset_uniformFamily n k (R 1)
    · exact M2Init_subset_uniformFamily n k (R 2)
  · let h01 := crossIntersecting_M1Init_M2Init n k (R 0) (R 1)
    let h02 := crossIntersecting_M1Init_M2Init n k (R 0) (R 2)
    have h12 : Set.CrossIntersecting (M2Init n k (R 1) : Set (Finset (Fin n)))
        (M2Init n k (R 2)) := by
      intro X hX Y hY; rw [mem_coe, mem_M2Init] at hX hY
      exact not_disjoint_iff.mpr ⟨⟨0, hk.trans_le hkn⟩,
        hX.2 (mem_finInitialSegment.mpr hk), hY.2 (mem_finInitialSegment.mpr hk)⟩
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd hij (by decide) | exact h01 hA hB | exact h02 hA hB |
      exact h12 hA hB

/-- Concrete non-uniform size-set family on `Fin 6` for non-vacuity benchmarking. -/
@[expose] def benchR6 : Fin 3 → Finset ℕ
  | ⟨0, _⟩ => {1, 3}
  | ⟨1, _⟩ => {2, 3}
  | ⟨2, _⟩ => {2}

/-- Non-vacuity benchmark on `Fin 6`: `benchR6` has `twoLargestMax = (3, 3)` (`6 ≥ 3 + 3`),
distinct `otherMaxMin` and `paperKMin` values, and non-empty cross-intersecting star and
initial-segment configurations. -/
theorem benchmark_fin6_nonemptyCrossIntersecting :
    twoLargestMax 3 benchR6 = (3, 3) ∧
      otherMaxMin 3 benchR6 0 = 2 ∧
      otherMaxMin 3 benchR6 2 = 3 ∧
      paperKMin 3 benchR6 2 = 1 ∧
      IsNonemptyCrossIntersecting benchR6 (fun j ↦ starFamily 6 (by omega) (benchR6 j)) ∧
      IsNonemptyCrossIntersecting benchR6
        (fun j ↦ if j = 0 then M1Init 6 2 (benchR6 0) else M2Init 6 2 (benchR6 j)) := by
  refine ⟨by decide, by decide, by decide, by decide,
    bench_star_isNonempty (by omega) benchR6 fun j ↦ ?_,
    bench_mConfig_isNonempty (by omega) (by omega) benchR6 fun j ↦ ?_⟩
  · fin_cases j
    · exact ⟨{(0 : Fin 6)}, mem_starFamily.mpr ⟨by decide, by decide⟩⟩
    · exact ⟨{(0 : Fin 6), (1 : Fin 6)}, mem_starFamily.mpr ⟨by decide, by decide⟩⟩
    · exact ⟨{(0 : Fin 6), (1 : Fin 6)}, mem_starFamily.mpr ⟨by decide, by decide⟩⟩
  · fin_cases j
    · exact ⟨{(0 : Fin 6)}, mem_M1Init.mpr ⟨by decide, ⟨(0 : Fin 6), by decide⟩⟩⟩
    · exact ⟨{(0 : Fin 6), (1 : Fin 6)}, mem_M2Init.mpr ⟨by decide, fun x hx ↦ by
        have hx2 := mem_finInitialSegment.mp hx
        rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
        · simp [Fin.ext_iff, h0]
        · simp [Fin.ext_iff, h1]⟩⟩
    · exact ⟨{(0 : Fin 6), (1 : Fin 6)}, mem_M2Init.mpr ⟨by decide, fun x hx ↦ by
        have hx2 := mem_finInitialSegment.mp hx
        rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
        · simp [Fin.ext_iff, h0]
        · simp [Fin.ext_iff, h1]⟩⟩

/-- Concrete non-uniform size-set family on `Fin 8` for non-vacuity benchmarking. -/
@[expose] def benchR8 : Fin 3 → Finset ℕ
  | ⟨0, _⟩ => {1, 4}
  | ⟨1, _⟩ => {2, 3}
  | ⟨2, _⟩ => {2}

/-- Non-vacuity benchmark on `Fin 8` with `k₁ = 4`, `k₂ = 3`, and `8 > 4 + 3`: verifies
`twoLargestMax`, `otherMaxMin` vs `paperKMin`, exact `starSumBound`, `mConfigSum`, `mainBound`,
and non-empty cross-intersecting families on `Fin 8`. -/
theorem benchmark_fin8_mainBound_and_families :
    twoLargestMax 3 benchR8 = (4, 3) ∧
      otherMaxMin 3 benchR8 2 = 3 ∧
      paperKMin 3 benchR8 2 = 1 ∧
      starSumBound 3 8 benchR8 = 71 ∧
      mConfigSum 3 8 (otherMaxMin 3 benchR8 0) benchR8 0 = 65 ∧
      mainBound 3 8 benchR8 = 71 ∧
      IsNonemptyCrossIntersecting benchR8 (fun j ↦ starFamily 8 (by omega) (benchR8 j)) ∧
      IsNonemptyCrossIntersecting benchR8
        (fun j ↦ if j = 0 then M1Init 8 2 (benchR8 0) else M2Init 8 2 (benchR8 j)) := by
  have hstar : starSumBound 3 8 benchR8 = 71 := by rw [starSumBound_def]; decide
  have hm0 : mConfigSum 3 8 (otherMaxMin 3 benchR8 0) benchR8 0 = 65 := by
    rw [show otherMaxMin 3 benchR8 0 = 2 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hm1 : mConfigSum 3 8 (otherMaxMin 3 benchR8 1) benchR8 1 = 65 := by
    rw [show otherMaxMin 3 benchR8 1 = 2 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hm2 : mConfigSum 3 8 (otherMaxMin 3 benchR8 2) benchR8 2 = 24 := by
    rw [show otherMaxMin 3 benchR8 2 = 3 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hm : ∀ γ : Fin 3,
      mConfigSum 3 8 (otherMaxMin 3 benchR8 γ) benchR8 γ = if γ = 2 then 24 else 65 := by
    intro γ; fin_cases γ
    · exact hm0
    · exact hm1
    · exact hm2
  have hmain : mainBound 3 8 benchR8 = 71 := by
    have hsup : (univ.sup fun γ : Fin 3 ↦ mConfigSum 3 8 (otherMaxMin 3 benchR8 γ) benchR8 γ) =
        65 := by
      refine le_antisymm (Finset.sup_le fun γ _ ↦ ?_) ?_
      · rw [hm γ]; split_ifs <;> omega
      · calc 65 = mConfigSum 3 8 (otherMaxMin 3 benchR8 0) benchR8 0 := hm0.symm
          _ ≤ univ.sup (fun δ : Fin 3 ↦ mConfigSum 3 8 (otherMaxMin 3 benchR8 δ) benchR8 δ) :=
            le_sup (f := fun δ : Fin 3 ↦ mConfigSum 3 8 (otherMaxMin 3 benchR8 δ) benchR8 δ)
              (mem_univ (0 : Fin 3))
    rw [mainBound_def, hstar, hsup]
    decide
  refine ⟨by decide, by decide, by decide, hstar, hm0, hmain,
    bench_star_isNonempty (by omega) benchR8 fun j ↦ ?_,
    bench_mConfig_isNonempty (by omega) (by omega) benchR8 fun j ↦ ?_⟩
  · fin_cases j
    · exact ⟨{(0 : Fin 8)}, mem_starFamily.mpr ⟨by decide, by decide⟩⟩
    · exact ⟨{(0 : Fin 8), (1 : Fin 8)}, mem_starFamily.mpr ⟨by decide, by decide⟩⟩
    · exact ⟨{(0 : Fin 8), (1 : Fin 8)}, mem_starFamily.mpr ⟨by decide, by decide⟩⟩
  · fin_cases j
    · exact ⟨{(0 : Fin 8)}, mem_M1Init.mpr ⟨by decide, ⟨(0 : Fin 8), by decide⟩⟩⟩
    · exact ⟨{(0 : Fin 8), (1 : Fin 8)}, mem_M2Init.mpr ⟨by decide, fun x hx ↦ by
        have hx2 := mem_finInitialSegment.mp hx
        rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
        · simp [Fin.ext_iff, h0]
        · simp [Fin.ext_iff, h1]⟩⟩
    · exact ⟨{(0 : Fin 8), (1 : Fin 8)}, mem_M2Init.mpr ⟨by decide, fun x hx ↦ by
        have hx2 := mem_finInitialSegment.mp hx
        rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
        · simp [Fin.ext_iff, h0]
        · simp [Fin.ext_iff, h1]⟩⟩

end Benchmarks

end Papers.arxiv_2411_18426
end

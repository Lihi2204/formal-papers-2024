module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_10277.DownClosedGrid2D
public import Papers.arxiv_2405_10277.HilbertStandardMonomials
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log

/-!
# Minimum Low-Weight Points in Down-Closed Sets of Finite Grids

Formalizes Theorem 4.5 (`thm:general-BD`), Theorem 4.6 (`thm:BD`, Beelen–Datta Theorem 3.8),
Theorem 4.1 (`thm:hilbertbound`), and Corollary 4.2 (`cor:boundsOnHilbert` /
`thm:intro-main-hilbert-1`) of Golovnev, Guo, Hatami, Nagargoje, and Yan,
*Hilbert Functions and Low-Degree Randomness Extractors* (`arXiv:2405.10277`, Section 4).

## Main results

* `card_weightLe_lexInit_le` / `minDownClosedWeightLe_eq`: Clements–Lindström theorem for grids
  `∏ {0, ..., r_i - 1}` with `1 ≤ r_1 ≤ ⋯ ≤ r_n` (`thm:general-BD`).
* `card_upClosure_lexFinalWeightLe_le`: unconditional proof of Beelen–Datta Theorem 3.8 (`thm:BD`).
* `minCubeWeightLe_eq`: `ℋ_q^n(d, k) = |M_q^n(k)_{≤ d}|` (`thm:hilbertbound`).
* `min_hilbertFunc_fq_eq` / `hilbertFunc_f2_ge_chooseLe`: tight Hilbert function lower bounds
  (`cor:boundsOnHilbert` / `thm:intro-main-hilbert-1`).
-/

public section

namespace Papers.arxiv_2405_10277

open Finset

section GeneralGrid

/-- Delete coordinate `i` from a grid point `x : GridFin r`. -/
private def delCoord {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1)) (x : GridFin r) :
    GridFin (r ∘ i.succAbove) :=
  fun j => x (i.succAbove j)

/-- Insert value `v : Fin (r i)` at coordinate `i` into `y : GridFin (r ∘ i.succAbove)`. -/
private def insCoord {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1)) (v : Fin (r i))
    (y : GridFin (r ∘ i.succAbove)) : GridFin r :=
  i.insertNth v y

private theorem delCoord_insCoord {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (v : Fin (r i)) (y : GridFin (r ∘ i.succAbove)) :
    delCoord i (insCoord i v y) = y := by
  ext j
  simp [delCoord, insCoord, Fin.insertNth_apply_succAbove]

private theorem insCoord_delCoord {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (x : GridFin r) : insCoord i (x i) (delCoord i x) = x := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [insCoord]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [insCoord, delCoord]

private theorem insCoord_apply_same {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (v : Fin (r i)) (y : GridFin (r ∘ i.succAbove)) : insCoord i v y i = v := by
  simp [insCoord]

private theorem gridWeight_insCoord {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (v : Fin (r i)) (y : GridFin (r ∘ i.succAbove)) :
    gridWeight (insCoord i v y) = v.val + gridWeight y := by
  rw [gridWeight_eq_sum, gridWeight_eq_sum]
  simp only [insCoord]
  rw [Fin.sum_univ_succAbove _ i]
  simp

private theorem toLex_insCoord_lt_iff {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (v : Fin (r i)) {y₁ y₂ : GridFin (r ∘ i.succAbove)} :
    toLex (insCoord i v y₁) < toLex (insCoord i v y₂) ↔ toLex y₁ < toLex y₂ := by
  constructor
  · rintro ⟨k, hpre, hk⟩
    by_cases hki : k = i
    · subst hki; simp [insCoord] at hk
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      refine ⟨j, fun l hl => ?_, ?_⟩
      · have h := hpre (i.succAbove l) (Fin.succAbove_lt_succAbove_iff.mpr hl)
        simpa [insCoord] using h
      · simpa [insCoord] using hk
  · rintro ⟨j, hpre, hj⟩
    refine ⟨i.succAbove j, fun k hk => ?_, by simpa [insCoord] using hj⟩
    by_cases hki : k = i
    · subst hki; simp [insCoord]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
      have hlj : l < j := Fin.succAbove_lt_succAbove_iff.mp hk
      simpa [insCoord] using hpre l hlj

/-- The `v`-slice of `T` along coordinate `i`. -/
private def sliceAt {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1)) (v : Fin (r i))
    (T : Finset (GridFin r)) : Finset (GridFin (r ∘ i.succAbove)) :=
  Finset.univ.filter fun y => insCoord i v y ∈ T

/-- Coordinate `i`-compression: replace each slice `T_v` by the lexicographically initial segment
of the same size. -/
private noncomputable def compressAt {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (T : Finset (GridFin r)) : Finset (GridFin r) :=
  Finset.univ.filter fun x => delCoord i x ∈ lexInit (r ∘ i.succAbove) (sliceAt i (x i) T).card

private theorem sum_strictMono_lexInit_le {n : ℕ} {r : Fin n → ℕ} (f : GridFin r → ℕ)
    (hf : ∀ ⦃a b : GridFin r⦄, toLex a < toLex b → f a < f b) (S : Finset (GridFin r)) :
    (∑ x ∈ lexInit r S.card, f x) ≤ ∑ x ∈ S, f x ∧
      (lexInit r S.card ≠ S → (∑ x ∈ lexInit r S.card, f x) < ∑ x ∈ S, f x) := by
  classical
  set M := lexInit r S.card
  have hM_card : M.card = S.card := card_lexInit r (Finset.card_le_univ S)
  have hdiff_card : (M \ S).card = (S \ M).card := by
    have h1 := Finset.card_sdiff_add_card_inter M S
    have h2 := Finset.card_sdiff_add_card_inter S M
    rw [Finset.inter_comm] at h2
    omega
  have hsum_split : ∀ (A B : Finset (GridFin r)),
      ∑ x ∈ A, f x = (∑ x ∈ A \ B, f x) + ∑ x ∈ A ∩ B, f x := fun A B => by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hM_split := hsum_split M S
  have hS_split := hsum_split S M
  rw [Finset.inter_comm] at hS_split
  by_cases heq : M = S
  · exact ⟨le_of_eq (by rw [heq]), fun h => absurd heq h⟩
  · have hne : (M \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : M ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact heq (Finset.eq_of_subset_of_card_le hsub hM_card.ge)
    have hne' : (S \ M).Nonempty := Finset.card_pos.mp (hdiff_card ▸ hne.card_pos)
    obtain ⟨m_max, hm_mem, hm_max⟩ := Finset.exists_max_image (M \ S) f hne
    obtain ⟨s_min, hs_mem, hs_min⟩ := Finset.exists_min_image (S \ M) f hne'
    have hlt_ms : toLex m_max < toLex s_min := by
      have h1 : gridLexRank r m_max < S.card := mem_lexInit.mp (Finset.mem_sdiff.mp hm_mem).1
      have h2 : ¬ gridLexRank r s_min < S.card := by
        simpa [M, mem_lexInit] using (Finset.mem_sdiff.mp hs_mem).2
      exact gridLexRank_lt_iff.mp (by omega)
    have hf_lt : f m_max < f s_min := hf hlt_ms
    have hlt_sum : ∑ x ∈ M \ S, f x < ∑ x ∈ S \ M, f x := by
      calc ∑ x ∈ M \ S, f x
          ≤ ∑ _x ∈ M \ S, f m_max := Finset.sum_le_sum fun x hx => hm_max x hx
        _ = (M \ S).card * f m_max := by simp
        _ < (M \ S).card * f s_min := Nat.mul_lt_mul_of_pos_left hf_lt hne.card_pos
        _ = (S \ M).card * f s_min := by rw [hdiff_card]
        _ = ∑ _x ∈ S \ M, f s_min := by simp
        _ ≤ ∑ x ∈ S \ M, f x := Finset.sum_le_sum fun x hx => hs_min x hx
    exact ⟨by omega, fun _ => by omega⟩

private theorem sum_fiber_eq {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (U : Finset (GridFin r)) (f : GridFin r → ℕ) :
    ∑ x ∈ U, f x = ∑ v : Fin (r i), ∑ y ∈ sliceAt i v U, f (insCoord i v y) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : GridFin r => x i)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_bij (fun x _ => delCoord i x) ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hx'.2, insCoord_delCoord]; exact hx'.1
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    rw [← insCoord_delCoord i x₁, ← insCoord_delCoord i x₂, h1, h2, h]
  · intro y hy
    refine ⟨insCoord i v y, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hy).2, insCoord_apply_same i v y⟩, delCoord_insCoord i v y⟩
  · intro x hx
    rw [← (Finset.mem_filter.mp hx).2, insCoord_delCoord]

private theorem sliceAt_compressAt {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (v : Fin (r i)) (T : Finset (GridFin r)) :
    sliceAt i v (compressAt i T) = lexInit (r ∘ i.succAbove) (sliceAt i v T).card := by
  ext y
  simp [sliceAt, compressAt, delCoord_insCoord, insCoord_apply_same]

private theorem card_fiber_eq {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (U : Finset (GridFin r)) :
    U.card = ∑ v : Fin (r i), (sliceAt i v U).card := by
  simpa using sum_fiber_eq i U (fun _ => 1)

private theorem card_weightLe_fiber_eq {n : ℕ} {r : Fin (n + 1) → ℕ} (i : Fin (n + 1))
    (U : Finset (GridFin r)) (d : ℕ) :
    (weightLe U d).card =
      ∑ v : Fin (r i), if v.val ≤ d then (weightLe (sliceAt i v U) (d - v.val)).card else 0 := by
  rw [card_fiber_eq i (weightLe U d)]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · congr 1
    ext y
    simp only [sliceAt, mem_weightLe, Finset.mem_filter, Finset.mem_univ, true_and,
      gridWeight_insCoord]
    exact and_congr_right fun _ => by omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    have hwt := (mem_weightLe.mp (Finset.mem_filter.mp hy).2).2
    rw [gridWeight_insCoord] at hwt
    omega

private theorem card_weightLe_lexInit_le_two (r : Fin 2 → ℕ) (hr_pos : ∀ i, 1 ≤ r i)
    (hr_mono : Monotone r) (d : ℕ) (T : Finset (GridFin r)) (hT : IsDownClosed T) :
    (weightLe (lexInit r T.card) d).card ≤ (weightLe T d).card := by
  let e : GridFin r ≃ Fin (r 0) × Fin (r 1) :=
    { toFun x := (x 0, x 1)
      invFun p := fun i => match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
      left_inv x := by
        ext i
        fin_cases i <;> rfl
      right_inv p := rfl }
  have hlex_lt : ∀ x y : GridFin r,
      toLex x < toLex y ↔ (x 0).val * r 1 + (x 1).val < (y 0).val * r 1 + (y 1).val := by
    intro x y
    constructor
    · rintro ⟨i, hpre, hi⟩
      fin_cases i
      · have hlt : (x 0).val + 1 ≤ (y 0).val := Nat.succ_le_of_lt (Fin.lt_def.mp hi)
        have hx1 : (x 1).val < r 1 := (x 1).isLt
        nlinarith
      · have h0 : x 0 = y 0 := hpre 0 (by decide)
        have h1 : (x 1).val < (y 1).val := Fin.lt_def.mp hi
        rw [h0]; omega
    · intro hlt
      rcases lt_trichotomy (x 0) (y 0) with h0 | h0 | h0
      · exact ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, h0⟩
      · refine ⟨1, fun j hj => ?_, ?_⟩
        · have hj0 : j = 0 := Fin.ext (by
            have hlt' : j.val < 1 := Fin.lt_def.mp hj
            simp only [Fin.val_zero]; omega)
          exact hj0 ▸ h0
        · rw [h0] at hlt
          exact Fin.lt_def.mpr (by change (x 1).val < (y 1).val; omega)
      · have : (y 0).val + 1 ≤ (x 0).val := Nat.succ_le_of_lt (Fin.lt_def.mp h0)
        have hy1 : (y 1).val < r 1 := (y 1).isLt
        nlinarith
  have hrank_eq : ∀ x : GridFin r, gridLexRank r x = (x 0).val * r 1 + (x 1).val := by
    intro x
    have hcard1 : (lexInit r (gridLexRank r x)).card = gridLexRank r x :=
      card_lexInit r (le_of_lt (gridLexRank_lt_card r x))
    have hset : lexInit r (gridLexRank r x) =
        Finset.univ.filter fun y : GridFin r =>
          (y 0).val * r 1 + (y 1).val < (x 0).val * r 1 + (x 1).val := by
      ext y
      simp only [mem_lexInit, Finset.mem_filter, Finset.mem_univ, true_and,
        gridLexRank_lt_iff, hlex_lt]
    have hcard2 : (Finset.univ.filter fun y : GridFin r =>
        (y 0).val * r 1 + (y 1).val < (x 0).val * r 1 + (x 1).val).card =
        (x 0).val * r 1 + (x 1).val := by
      have hr1_pos : 0 < r 1 := hr_pos 1
      refine (Finset.card_bij (fun y _ => (y 0).val * r 1 + (y 1).val) ?_ ?_ ?_).trans
        (Finset.card_range _)
      · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
      · intro y₁ _ y₂ _ h
        have hdiv : (y₁ 0).val = (y₂ 0).val := by
          have h1 := Nat.div_eq_of_lt (y₁ 1).isLt
          have h2 := Nat.div_eq_of_lt (y₂ 1).isLt
          have := congrArg (· / r 1) h
          rw [mul_comm (y₁ 0).val, mul_comm (y₂ 0).val, Nat.mul_add_div hr1_pos,
            Nat.mul_add_div hr1_pos, h1, h2] at this
          omega
        have hmod : (y₁ 1).val = (y₂ 1).val := by
          have := congrArg (· % r 1) h
          rw [mul_comm (y₁ 0).val, mul_comm (y₂ 0).val, Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (y₁ 1).isLt, Nat.mod_eq_of_lt (y₂ 1).isLt] at this
          exact this
        ext i; fin_cases i
        · exact hdiv
        · exact hmod
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        have hq_lt : t / r 1 < r 0 := by
          have hbound : t < r 0 * r 1 := by
            have h0 : (x 0).val + 1 ≤ r 0 := (x 0).isLt
            have h1 : (x 1).val < r 1 := (x 1).isLt
            nlinarith
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        refine ⟨e.symm (⟨t / r 1, hq_lt⟩, ⟨t % r 1, Nat.mod_lt t hr1_pos⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change t / r 1 * r 1 + t % r 1 < _
          rw [mul_comm, Nat.div_add_mod]; exact ht'
        · change t / r 1 * r 1 + t % r 1 = t
          rw [mul_comm, Nat.div_add_mod]
    rw [← hcard1, hset, hcard2]
  let T' : Finset (Fin (r 0) × Fin (r 1)) := T.map e.toEmbedding
  have hT'_down : ∀ ⦃a b : Fin (r 0) × Fin (r 1)⦄, a.1 ≤ b.1 → a.2 ≤ b.2 →
      b ∈ T' → a ∈ T' := by
    intro a b h1 h2 hb
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hb
    refine Finset.mem_map.mpr
      ⟨e.symm a, isDownClosed_iff.mp hT (fun i => ?_) hxT, e.apply_symm_apply a⟩
    fin_cases i
    · exact h1
    · exact h2
  have hT'_card : T'.card = T.card := Finset.card_map _
  have hLHS : (weightLe (lexInit r T.card) d).card = rectInitCount (r 0) (r 1) T'.card d := by
    rw [hT'_card, rectInitCount_eq]
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      rw [mem_weightLe, mem_lexInit, hrank_eq] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1, ?_⟩
      simpa [e, gridWeight_eq_sum, Fin.sum_univ_two] using hx.2
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      refine ⟨e.symm p, mem_weightLe.mpr ⟨mem_lexInit.mpr ?_, ?_⟩, e.apply_symm_apply p⟩
      · rw [hrank_eq]; exact hp'.1
      · simpa [e, gridWeight_eq_sum, Fin.sum_univ_two] using hp'.2
  have hRHS : (weightLe T d).card = (T'.filter fun p => p.1.val + p.2.val ≤ d).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      rw [mem_weightLe] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, ?_⟩
      simpa [e, gridWeight_eq_sum, Fin.sum_univ_two] using hx.2
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hp'.1
      exact ⟨x, mem_weightLe.mpr ⟨hxT, by simpa [e, gridWeight_eq_sum,
        Fin.sum_univ_two] using hp'.2⟩, rfl⟩
  rw [hLHS, hRHS]
  exact rectInitCount_le_card_downClosed (r 0 + r 1) (r 0) (r 1) rfl (hr_pos 0)
    (hr_mono (by decide : (0 : Fin 2) ≤ 1)) d T' hT'_down

private theorem compressAt_properties {n : ℕ} (r : Fin (n + 1) → ℕ) (hr_pos : ∀ i, 1 ≤ r i)
    (hr_mono : Monotone r)
    (ih : ∀ (r' : Fin n → ℕ), (∀ j, 1 ≤ r' j) → Monotone r' →
      ∀ (d' : ℕ) (U : Finset (GridFin r')), IsDownClosed U →
        (weightLe (lexInit r' U.card) d').card ≤ (weightLe U d').card)
    (i : Fin (n + 1)) (d : ℕ) (T : Finset (GridFin r)) (hT_down : IsDownClosed T) :
    IsDownClosed (compressAt i T) ∧
      (compressAt i T).card = T.card ∧
      (weightLe (compressAt i T) d).card ≤ (weightLe T d).card ∧
      (compressAt i T ≠ T →
        ∑ x ∈ compressAt i T, gridLexRank r x < ∑ x ∈ T, gridLexRank r x) := by
  have hr'_pos : ∀ j, 1 ≤ (r ∘ i.succAbove) j := fun j => hr_pos (i.succAbove j)
  have hr'_mono : Monotone (r ∘ i.succAbove) :=
    hr_mono.comp (Fin.strictMono_succAbove i).monotone
  have hslice_down : ∀ v : Fin (r i), IsDownClosed (sliceAt i v T) := by
    intro v
    rw [isDownClosed_iff]
    intro y₁ y₂ hy hmem
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isDownClosed_iff.mp hT_down ?_ (Finset.mem_filter.mp hmem).2⟩
    intro k'
    by_cases hk' : k' = i
    · subst hk'; simp [insCoord]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk'
      simpa [insCoord] using hy j
  have hslice_anti : ∀ {v₁ v₂ : Fin (r i)}, v₁ ≤ v₂ → sliceAt i v₂ T ⊆ sliceAt i v₁ T := by
    intro v₁ v₂ hv y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isDownClosed_iff.mp hT_down ?_ (Finset.mem_filter.mp hy).2⟩
    intro k'
    by_cases hk' : k' = i
    · subst hk'; simpa [insCoord] using hv
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk'
      simp [insCoord]
  have hC_down : IsDownClosed (compressAt i T) := by
    rw [isDownClosed_iff]
    intro a b hab hb
    have hb' := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsub : lexInit (r ∘ i.succAbove) (sliceAt i (b i) T).card ⊆
        lexInit (r ∘ i.succAbove) (sliceAt i (a i) T).card :=
      lexInit_mono _ (Finset.card_le_card (hslice_anti (hab i)))
    have hdel : delCoord i a ≤ delCoord i b := fun j => hab (i.succAbove j)
    exact hsub (isDownClosed_iff.mp (isDownClosed_lexInit _ _) hdel hb')
  have hC_card : (compressAt i T).card = T.card := by
    rw [card_fiber_eq i (compressAt i T), card_fiber_eq i T]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sliceAt_compressAt, card_lexInit _ (Finset.card_le_univ _)]
  have hC_wt : (weightLe (compressAt i T) d).card ≤ (weightLe T d).card := by
    rw [card_weightLe_fiber_eq i (compressAt i T) d, card_weightLe_fiber_eq i T d]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [sliceAt_compressAt]
    split_ifs with hv
    · exact ih (r ∘ i.succAbove) hr'_pos hr'_mono (d - v.val) (sliceAt i v T) (hslice_down v)
    · exact le_rfl
  refine ⟨hC_down, hC_card, hC_wt, fun hC_ne => ?_⟩
  have hex_v : ∃ v : Fin (r i),
      lexInit (r ∘ i.succAbove) (sliceAt i v T).card ≠ sliceAt i v T := by
    by_contra hall
    push Not at hall
    apply hC_ne
    ext x
    simp only [compressAt, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hall (x i)]
    simp [sliceAt, insCoord_delCoord]
  obtain ⟨v₀, hv₀⟩ := hex_v
  rw [sum_fiber_eq i (compressAt i T), sum_fiber_eq i T]
  simp_rw [sliceAt_compressAt]
  refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v₀, Finset.mem_univ _, ?_⟩
  · exact (sum_strictMono_lexInit_le (fun y => gridLexRank r (insCoord i v y))
      (fun _ _ h => gridLexRank_lt_iff.mpr ((toLex_insCoord_lt_iff i v).mpr h))
      (sliceAt i v T)).1
  · exact (sum_strictMono_lexInit_le (fun y => gridLexRank r (insCoord i v₀ y))
      (fun _ _ h => gridLexRank_lt_iff.mpr ((toLex_insCoord_lt_iff i v₀).mpr h))
      (sliceAt i v₀ T)).2 hv₀

private theorem compressed_eq_lexInit_of_min_potential {m : ℕ} (r : Fin (m + 3) → ℕ)
    (d k M : ℕ) (T : Finset (GridFin r)) (hT_down : IsDownClosed T) (hT_card : T.card = k)
    (hT_min : ∀ U : Finset (GridFin r), IsDownClosed U → U.card = k →
      M * (weightLe T d).card + ∑ x ∈ T, gridLexRank r x ≤
        M * (weightLe U d).card + ∑ x ∈ U, gridLexRank r x)
    (hcompressed : ∀ i : Fin (m + 3), compressAt i T = T) :
    T = lexInit r k := by
  classical
  have hcomp_prop : ∀ {a b : GridFin r} (i : Fin (m + 3)),
      a ∈ T → b ∉ T → a i = b i → toLex a < toLex b := by
    intro a b i ha hb heq
    have haC : a ∈ compressAt i T := (hcompressed i).symm ▸ ha
    have hbC : b ∉ compressAt i T := (hcompressed i).symm ▸ hb
    have ha' : gridLexRank (r ∘ i.succAbove) (delCoord i a) < (sliceAt i (a i) T).card :=
      mem_lexInit.mp (Finset.mem_filter.mp haC).2
    have hb' : ¬ gridLexRank (r ∘ i.succAbove) (delCoord i b) < (sliceAt i (b i) T).card := by
      simpa [compressAt, mem_lexInit] using hbC
    rw [← heq] at hb'
    have hdel_lt : toLex (delCoord i a) < toLex (delCoord i b) :=
      gridLexRank_lt_iff.mp (by omega)
    have h := (toLex_insCoord_lt_iff i (a i)).mpr hdel_lt
    rw [insCoord_delCoord, heq, insCoord_delCoord] at h
    exact h
  by_contra hne
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hne
    have hk0 : k = 0 := hT_card.symm
    ext z
    simp [hk0]
  have hcompl_ne : (Finset.univ \ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hT_univ : T = Finset.univ :=
      Finset.eq_univ_of_forall fun z => by
        by_contra hz
        have : z ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
        simp [hempty] at this
    apply hne
    rw [hT_univ]
    have hkN : k = Fintype.card (GridFin r) := by rw [← hT_card, hT_univ, Finset.card_univ]
    rw [hkN]
    ext z
    simp only [Finset.mem_univ, mem_lexInit, true_iff]
    exact gridLexRank_lt_card r z
  obtain ⟨x, hxT, hx_max⟩ := Finset.exists_max_image T (gridLexRank r) hT_ne
  obtain ⟨y, hyC, hy_min⟩ := Finset.exists_min_image (Finset.univ \ T) (gridLexRank r) hcompl_ne
  have hyNot : y ∉ T := (Finset.mem_sdiff.mp hyC).2
  have hyx_lt : toLex y < toLex x := by
    by_contra hge
    have hge' : gridLexRank r x ≤ gridLexRank r y :=
      gridLexRank_le_iff.mpr (not_lt.mp hge)
    have hsub : T ⊆ lexInit r k := by
      intro z hz
      rw [mem_lexInit]
      have hzx : gridLexRank r z ≤ gridLexRank r x := hx_max z hz
      by_contra hzk
      rw [not_lt] at hzk
      have hlt_y : ∀ u : GridFin r, gridLexRank r u < gridLexRank r y → u ∈ T := by
        intro u hu
        by_contra huNot
        have := hy_min u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huNot⟩)
        omega
      have hyk : gridLexRank r y ≥ k := by
        by_contra hy_lt
        rw [not_le] at hy_lt
        have hT_sub_y : T ⊆ lexInit r (gridLexRank r y) := by
          intro u hu
          have := hx_max u hu
          have : u ≠ y := fun h => hyNot (h ▸ hu)
          have hne' : gridLexRank r u ≠ gridLexRank r y :=
            fun h => this (gridLexRank_injective r h)
          exact mem_lexInit.mpr (by omega)
        have hcard_le := Finset.card_le_card hT_sub_y
        rw [hT_card, card_lexInit r (le_of_lt (gridLexRank_lt_card r y))] at hcard_le
        omega
      have hsub2 : lexInit r k ⊆ T := fun u hu =>
        hlt_y u (lt_of_lt_of_le (mem_lexInit.mp hu) hyk)
      exact hne (Finset.eq_of_subset_of_card_le hsub2
        (by rw [card_lexInit r (hT_card ▸ Finset.card_le_univ T), hT_card])).symm
    exact hne (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_lexInit r (hT_card ▸ Finset.card_le_univ T), hT_card]))
  have hxy_ne : ∀ i : Fin (m + 3), x i ≠ y i := fun i heq =>
    (not_lt_of_gt hyx_lt) (hcomp_prop i hxT hyNot heq)
  have hy0_lt_x0 : y 0 < x 0 := by
    obtain ⟨i, hpre, hi⟩ := hyx_lt
    by_cases hi0 : i = 0
    · exact hi0 ▸ hi
    · exact absurd (hpre 0 (Fin.pos_of_ne_zero hi0)).symm (hxy_ne 0)
  have hxj_lt_yj : ∀ j : Fin (m + 3), 0 < j → x j < y j := by
    intro j hj
    let w : GridFin r := fun t => if t < j then y t else x t
    have hw_lt_x : toLex w < toLex x :=
      ⟨0, fun t ht => (Fin.not_lt_zero t ht).elim, by simpa [w, hj] using hy0_lt_x0⟩
    have hwT : w ∈ T := by
      by_contra hwNot
      have hwx : toLex x < toLex w := hcomp_prop j hxT hwNot (by simp [w])
      exact (not_lt_of_gt hw_lt_x) hwx
    have hw_lt_y : toLex w < toLex y := hcomp_prop 0 hwT hyNot (by simp [w, hj])
    obtain ⟨t, hpre, ht⟩ := hw_lt_y
    have htj : t = j := by
      rcases lt_trichotomy t j with hlt | heq | hgt
      · simp [w, hlt] at ht
      · exact heq
      · have hthis := hpre j hgt
        have hxyj : x j = y j := by simpa [w] using hthis
        exact absurd hxyj (hxy_ne j)
    subst htj
    simpa [w] using ht
  let idx0 : Fin (m + 3) := 0
  let idx1 : Fin (m + 3) := ⟨1, by omega⟩
  let idxL : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hx0_eq : (x idx0).val = (y idx0).val + 1 := by
    by_contra hne0
    have hgt : (y idx0).val + 1 < (x idx0).val := by
      have : (y idx0).val < (x idx0).val := Fin.lt_def.mp hy0_lt_x0
      omega
    let w : GridFin r := fun t =>
      if ht0 : t = idx0 then ht0 ▸ ⟨(y idx0).val + 1, lt_trans hgt (x idx0).isLt⟩
      else if htL : t = idxL then htL ▸ x idxL
      else y t
    have hw_lt_x : toLex w < toLex x :=
      ⟨idx0, fun t ht => (Fin.not_lt_zero t ht).elim, by simp [w, Fin.lt_def, hgt]⟩
    have hy_lt_w : toLex y < toLex w :=
      ⟨idx0, fun t ht => (Fin.not_lt_zero t ht).elim, by simp [w, Fin.lt_def]⟩
    have hwT : w ∈ T := by
      by_contra hwNot
      have hidxL_ne0 : idxL ≠ idx0 := by
        intro h; have := congrArg Fin.val h; change m + 2 = 0 at this; omega
      exact (not_lt_of_gt hw_lt_x) (hcomp_prop idxL hxT hwNot (by simp [w, hidxL_ne0]))
    have hidx1_ne0 : idx1 ≠ idx0 := by
      intro h; have := congrArg Fin.val h; change 1 = 0 at this; omega
    have hidx1_neL : idx1 ≠ idxL := by
      intro h; have := congrArg Fin.val h; change 1 = m + 2 at this; omega
    have hw_lt_y : toLex w < toLex y :=
      hcomp_prop idx1 hwT hyNot (by simp [w, hidx1_ne0, hidx1_neL])
    exact (not_lt_of_gt hy_lt_w) hw_lt_y
  have hxj_zero : ∀ j : Fin (m + 3), 0 < j.val → j.val < m + 2 → (x j).val = 0 := by
    intro j hj0 hjL
    by_contra hne_j
    have hj_pos : 0 < (x j).val := Nat.pos_of_ne_zero hne_j
    let w : GridFin r := fun t =>
      if htj : t = j then htj ▸ ⟨(x j).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (x j).isLt⟩
      else if htL : t = idxL then htL ▸ y idxL
      else x t
    have hw_lt_x : toLex w < toLex x := by
      refine ⟨j, fun t ht => ?_, ?_⟩
      · have h1 : t ≠ j := ne_of_lt ht
        have h2 : t ≠ idxL := by
          intro h; subst h; exact absurd (Fin.lt_def.mp ht) (by simp [idxL]; omega)
        simp [w, h1, h2]
      · change (w j).val < (x j).val
        simp only [w, ↓reduceDIte]
        omega
    have hj_ne0 : j ≠ idx0 := by
      intro h; have := congrArg Fin.val h; change j.val = 0 at this; omega
    have hidxL_ne0 : idxL ≠ idx0 := by
      intro h; have := congrArg Fin.val h; change m + 2 = 0 at this; omega
    have hidxL_nej : idxL ≠ j := by
      intro h; have := congrArg Fin.val h; change m + 2 = j.val at this; omega
    have hwT : w ∈ T := by
      by_contra hwNot
      have hwx : toLex x < toLex w :=
        hcomp_prop idx0 hxT hwNot (by simp [w, hj_ne0.symm, hidxL_ne0.symm])
      exact (not_lt_of_gt hw_lt_x) hwx
    have hy_lt_w : toLex y < toLex w :=
      ⟨idx0, fun t ht => (Fin.not_lt_zero t ht).elim, by
        simpa [w, hj_ne0.symm, hidxL_ne0.symm] using hy0_lt_x0⟩
    have hw_lt_y : toLex w < toLex y :=
      hcomp_prop idxL hwT hyNot (by simp [w, hidxL_nej])
    exact (not_lt_of_gt hy_lt_w) hw_lt_y
  have hwt_le : gridWeight x ≤ gridWeight y := by
    have hidx0_neL : idx0 ≠ idxL := by
      intro h; have := congrArg Fin.val h; change 0 = m + 2 at this; omega
    have hx_sum : gridWeight x = (x idx0).val + (x idxL).val := by
      rw [gridWeight_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hidx0_neL.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase idx0).erase idxL, (x j).val = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have h1 : j ≠ idxL := (Finset.mem_erase.mp hj).1
          have h2 : j ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have h0 : 0 < j.val := by
            by_contra h; exact h2 (Fin.ext (by change j.val = 0; omega))
          have hL : j.val < m + 2 := by
            by_contra h; exact h1 (Fin.ext (by change j.val = m + 2; omega))
          exact hxj_zero j h0 hL
      omega
    have hy_sum : (y idx0).val + (y idxL).val ≤ gridWeight y := by
      rw [gridWeight_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hidx0_neL.symm, Finset.mem_univ _⟩)]
      omega
    have hL_lt : (x idxL).val < (y idxL).val :=
      Fin.lt_def.mp (hxj_lt_yj idxL (Fin.lt_def.mpr (by simp [idxL])))
    omega
  let T' := insert y (T.erase x)
  have hT'_down : IsDownClosed T' := by
    rw [isDownClosed_iff]
    intro a b hab hb
    rcases eq_or_lt_of_le (toLex_le_of_le hab) with heq | hlt
    · exact (toLex.injective heq).symm ▸ hb
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · have haT : a ∈ T := by
          by_contra haNot
          have := hy_min a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haNot⟩)
          have := gridLexRank_lt_iff.mpr hlt
          omega
        have hax : a ≠ x := fun h => (not_lt_of_gt hyx_lt) (h ▸ hlt)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hax, haT⟩)
      · have haT : a ∈ T := isDownClosed_iff.mp hT_down hab (Finset.mem_erase.mp hb').2
        have hbx : toLex b ≤ toLex x :=
          gridLexRank_le_iff.mp (hx_max b (Finset.mem_erase.mp hb').2)
        have hax : a ≠ x := fun h => (not_lt_of_ge hbx) (h ▸ hlt)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hax, haT⟩)
  have hy_not_erase : y ∉ T.erase x := fun h => hyNot (Finset.mem_erase.mp h).2
  have hT'_card : T'.card = k := by
    rw [Finset.card_insert_of_notMem hy_not_erase, Finset.card_erase_of_mem hxT,
      Nat.sub_add_cancel (Finset.card_pos.mpr hT_ne), hT_card]
  have hT'_wt : (weightLe T' d).card ≤ (weightLe T d).card := by
    have h1 : (weightLe (T.erase x) d).card + (if gridWeight x ≤ d then 1 else 0) =
        (weightLe T d).card := by
      have hins : weightLe T d =
          if gridWeight x ≤ d then insert x (weightLe (T.erase x) d)
          else weightLe (T.erase x) d := by
        ext z
        split_ifs with hx_d
        · simp only [mem_weightLe, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hzT, hzd⟩
            by_cases hzx : z = x
            · exact Or.inl hzx
            · exact Or.inr ⟨⟨hzx, hzT⟩, hzd⟩
          · rintro (rfl | ⟨⟨_, hzT⟩, hzd⟩)
            · exact ⟨hxT, hx_d⟩
            · exact ⟨hzT, hzd⟩
        · simp only [mem_weightLe, Finset.mem_erase]
          constructor
          · rintro ⟨hzT, hzd⟩
            exact ⟨⟨fun hzx => hx_d (hzx ▸ hzd), hzT⟩, hzd⟩
          · rintro ⟨⟨_, hzT⟩, hzd⟩; exact ⟨hzT, hzd⟩
      rw [hins]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    have h2 : (weightLe T' d).card =
        (weightLe (T.erase x) d).card + (if gridWeight y ≤ d then 1 else 0) := by
      have hins : weightLe T' d =
          if gridWeight y ≤ d then insert y (weightLe (T.erase x) d)
          else weightLe (T.erase x) d := by
        ext z
        split_ifs with hy_d
        · simp only [T', mem_weightLe, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hz, hzd⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hzd⟩
          · rintro (rfl | ⟨hz, hzd⟩)
            · exact ⟨Or.inl rfl, hy_d⟩
            · exact ⟨Or.inr hz, hzd⟩
        · simp only [T', mem_weightLe, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hz, hzd⟩
            · exact absurd hzd hy_d
            · exact ⟨hz, hzd⟩
          · rintro ⟨hz, hzd⟩; exact ⟨Or.inr hz, hzd⟩
      rw [hins]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp [hy_not_erase])]
      · simp
    rw [h2, ← h1]
    split_ifs <;> omega
  have hT'_sum : ∑ z ∈ T', gridLexRank r z < ∑ z ∈ T, gridLexRank r z := by
    rw [Finset.sum_insert hy_not_erase, ← Finset.add_sum_erase T (gridLexRank r) hxT]
    have := gridLexRank_lt_iff.mpr hyx_lt
    omega
  have hpot_le := hT_min T' hT'_down hT'_card
  have hmul : M * (weightLe T' d).card ≤ M * (weightLe T d).card := Nat.mul_le_mul_left M hT'_wt
  omega

/-- **Clements–Lindström Theorem on Finite Grids** (Theorem 4.5, `thm:general-BD` inequality):
for any `1 ≤ r_1 ≤ ⋯ ≤ r_n` and any down-closed subset `T ⊆ GridFin r`,
`|M_F(|T|)_{≤ d}| ≤ |T_{≤ d}|`. -/
theorem card_weightLe_lexInit_le :
    ∀ {n : ℕ} (r : Fin n → ℕ), (∀ i, 1 ≤ r i) → Monotone r →
      ∀ (d : ℕ) (T : Finset (GridFin r)), IsDownClosed T →
        (weightLe (lexInit r T.card) d).card ≤ (weightLe T d).card := by
  intro n
  induction n with
  | zero =>
    intro r _ _ d T _
    have hT_eq : T = lexInit r T.card := by
      rcases T.eq_empty_or_nonempty with rfl | hne
      · ext x; simp
      · have hcard : T.card = 1 := by
          have h1 := hne.card_pos
          have h2 : T.card ≤ 1 := by
            have := Finset.card_le_univ T
            simpa using this
          omega
        ext x
        have hx_rank : gridLexRank r x = 0 := by
          have h1 : Fintype.card (GridFin r) = 1 := Fintype.card_unique
          have := gridLexRank_lt_card r x
          omega
        have hxT : x ∈ T := by
          obtain ⟨y, hy⟩ := hne
          exact (Subsingleton.elim x y) ▸ hy
        simp [hxT, hx_rank, hcard]
    rw [← hT_eq]
  | succ n ih =>
    cases n with
    | zero =>
      intro r hr_pos _ d T hT
      have hT_eq : T = lexInit r T.card := by
        have hsub : T ⊆ lexInit r T.card := by
          intro x hx
          rw [mem_lexInit]
          have hlow : (Finset.univ.filter fun y : GridFin r => toLex y ≤ toLex x) ⊆ T := by
            intro y hy
            refine isDownClosed_iff.mp hT (fun i => ?_) hx
            have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
            subst hi
            have hle := (Finset.mem_filter.mp hy).2
            by_contra hgt
            rw [not_le] at hgt
            have hlt : toLex x < toLex y := ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, hgt⟩
            exact (not_lt_of_ge hle) hlt
          have hcard_low : gridLexRank r x + 1 ≤ T.card := by
            have heq : (Finset.univ.filter fun y : GridFin r => toLex y ≤ toLex x) =
                lexInit r (gridLexRank r x + 1) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lexInit,
                ← gridLexRank_le_iff]
              omega
            have hle_c := Finset.card_le_card hlow
            rw [heq, card_lexInit r (Nat.succ_le_of_lt (gridLexRank_lt_card r x))] at hle_c
            exact hle_c
          omega
        exact Finset.eq_of_subset_of_card_le hsub (card_lexInit r (Finset.card_le_univ T)).le
      rw [← hT_eq]
    | succ m =>
      cases m with
      | zero =>
        exact card_weightLe_lexInit_le_two
      | succ m =>
        classical
        intro r hr_pos hr_mono d T₀ hT₀
        set k := T₀.card
        let N := Fintype.card (GridFin r)
        let M := N * N + 1
        let potential : Finset (GridFin r) → ℕ :=
          fun U => M * (weightLe U d).card + ∑ x ∈ U, gridLexRank r x
        let valid : Finset (Finset (GridFin r)) :=
          Finset.univ.filter fun U => IsDownClosed U ∧ U.card = k
        have hvalid_ne : valid.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀, rfl⟩⟩
        obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image valid potential hvalid_ne
        have hT_down : IsDownClosed T := (Finset.mem_filter.mp hT_mem).2.1
        have hT_card : T.card = k := (Finset.mem_filter.mp hT_mem).2.2
        have hsum_lt_M : ∀ U : Finset (GridFin r), ∑ x ∈ U, gridLexRank r x < M := fun U => by
          have h1 : ∑ x ∈ U, gridLexRank r x ≤ ∑ _x ∈ U, N :=
            Finset.sum_le_sum fun x _ => le_of_lt (gridLexRank_lt_card r x)
          have h2 : U.card ≤ N := Finset.card_le_univ U
          have : U.card * N ≤ N * N := Nat.mul_le_mul_right N h2
          simp only [Finset.sum_const, smul_eq_mul] at h1
          omega
        have hcompressed : ∀ i : Fin (m + 3), compressAt i T = T := by
          intro i
          by_contra hC_ne
          obtain ⟨hC_down, hC_card, hC_wt, hC_sum⟩ :=
            compressAt_properties r hr_pos hr_mono ih i d T hT_down
          have hC_lt := hC_sum hC_ne
          have hC_valid : compressAt i T ∈ valid :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_down, hC_card.trans hT_card⟩
          have hpot_le := hT_min (compressAt i T) hC_valid
          dsimp only [potential] at hpot_le
          have hmul : M * (weightLe (compressAt i T) d).card ≤ M * (weightLe T d).card :=
            Nat.mul_le_mul_left M hC_wt
          omega
        have hT_eq : T = lexInit r k :=
          compressed_eq_lexInit_of_min_potential r d k M T hT_down hT_card
            (fun U hU_down hU_card =>
              hT_min U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_down, hU_card⟩))
            hcompressed
        have hpot_le : potential T ≤ potential T₀ :=
          hT_min T₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀, rfl⟩)
        rw [← hT_eq]
        by_contra hgt
        rw [not_le] at hgt
        dsimp only [potential] at hpot_le
        have hsum0 := hsum_lt_M T₀
        have hmul : M * (weightLe T₀ d).card + M ≤ M * (weightLe T d).card := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left M hgt
        omega

/-- **Theorem 4.5** (`thm:general-BD`): for `1 ≤ r_1 ≤ ⋯ ≤ r_n` and `k ≤ |F|`,
`ℋ_F(d, k) = |M_F(k)_{≤ d}|`. -/
theorem minDownClosedWeightLe_eq {n : ℕ} (r : Fin n → ℕ) (hr_pos : ∀ i, 1 ≤ r i)
    (hr_mono : Monotone r) (d : ℕ) {k : ℕ} (hk : k ≤ Fintype.card (GridFin r)) :
    minDownClosedWeightLe r d k = (weightLe (lexInit r k) d).card := by
  rw [minDownClosedWeightLe_eq_sInf]
  apply le_antisymm
  · exact Nat.sInf_le ⟨lexInit r k, isDownClosed_lexInit r k, card_lexInit r hk, rfl⟩
  · refine le_csInf ⟨(weightLe (lexInit r k) d).card, lexInit r k, isDownClosed_lexInit r k,
      card_lexInit r hk, rfl⟩ ?_
    rintro m ⟨T, hT_down, rfl, rfl⟩
    exact card_weightLe_lexInit_le r hr_pos hr_mono d T hT_down

/-- **Theorem 4.6** (`thm:BD`, Beelen–Datta Theorem 3.8): for `1 ≤ r_1 ≤ ⋯ ≤ r_n` and any
`S ⊆ F_{≤ d}` of size `m`, `|∇(L_{≤ d}(m))| ≤ |∇(S)|`. -/
theorem card_upClosure_lexFinalWeightLe_le {n : ℕ} (r : Fin n → ℕ) (hr_pos : ∀ i, 1 ≤ r i)
    (hr_mono : Monotone r) (d : ℕ) {S : Finset (GridFin r)} (hS : S ⊆ gridWeightLe r d) :
    (upClosure (lexFinalWeightLe r d S.card)).card ≤ (upClosure S).card := by
  have hm : S.card ≤ (gridWeightLe r d).card := Finset.card_le_card hS
  rcases Nat.eq_zero_or_pos S.card with h0 | hm_pos
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
    have hL0 : lexFinalWeightLe r d S.card = ∅ :=
      Finset.card_eq_zero.mp (by rw [card_lexFinalWeightLe r d hm, h0])
    rw [hL0, hS0]
  · set T := downCompl S
    have hT_down : IsDownClosed T := by
      rw [isDownClosed_iff]
      intro a b hab hb
      rw [mem_downCompl] at hb ⊢
      intro ha
      obtain ⟨c, hcS, hca⟩ := mem_upClosure.mp ha
      exact hb (mem_upClosure.mpr ⟨c, hcS, hca.trans hab⟩)
    have hT_wt : (weightLe T d).card ≤ (gridWeightLe r d).card - S.card := by
      have hsub : weightLe T d ⊆ gridWeightLe r d \ S := by
        intro a ha
        rw [mem_weightLe, mem_downCompl] at ha
        exact Finset.mem_sdiff.mpr ⟨mem_gridWeightLe.mpr ha.2,
          fun haS => ha.1 (mem_upClosure.mpr ⟨a, haS, le_rfl⟩)⟩
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_sdiff_of_subset hS)
    have hM_le_T : (weightLe (lexInit r T.card) d).card ≤ (weightLe T d).card :=
      card_weightLe_lexInit_le r hr_pos hr_mono d T hT_down
    set L := lexFinalWeightLe r d S.card
    set k_star := (downCompl L).card
    have hD_eq := downCompl_lexFinalWeightLe_eq_lexInit r d hm
    have hL_comp_down : IsDownClosed (gridWeightLe r d \ L) := by
      rw [isDownClosed_iff]
      intro a b hab hb
      have hb' := Finset.mem_sdiff.mp hb
      refine Finset.mem_sdiff.mpr ⟨mem_gridWeightLe.mpr ?_, fun haL => hb'.2 ?_⟩
      · have hwa : gridWeight a ≤ gridWeight b := by
          rw [gridWeight_eq_sum, gridWeight_eq_sum]
          exact Finset.sum_le_sum fun i _ => hab i
        exact hwa.trans (mem_gridWeightLe.mp hb'.1)
      · obtain ⟨ha', hrank⟩ := mem_lexFinalWeightLe.mp haL
        exact mem_lexFinalWeightLe.mpr
          ⟨hb'.1, hrank.trans ((gridWeightLeOrderIso r d).monotone (toLex_le_of_le hab))⟩
    have hL_sdiff : gridWeightLe r d \ (gridWeightLe r d \ L) = L := by
      ext a
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨ha, hnot⟩; by_contra h; exact hnot ⟨ha, h⟩
      · intro ha; exact ⟨lexFinalWeightLe_subset r d S.card ha, fun h => h.2 ha⟩
    have hspec := downCompl_spec Finset.sdiff_subset hL_comp_down
    rw [hL_sdiff] at hspec
    have hM_star_wt : (weightLe (lexInit r k_star) d).card = (gridWeightLe r d).card - S.card := by
      rw [← hD_eq, hspec.2.1, Finset.card_sdiff_of_subset (lexFinalWeightLe_subset r d S.card),
        card_lexFinalWeightLe r d hm]
    have hM_succ : (weightLe (lexInit r (k_star + 1)) d).card =
        (weightLe (lexInit r k_star) d).card + 1 :=
      card_weightLe_lexInit_succ_of_downCompl r d hm_pos hm
    have hT_le_kstar : T.card ≤ k_star := by
      by_contra hgt
      have hgt' : k_star < T.card := lt_of_not_ge hgt
      have hle_wt : (weightLe (lexInit r (k_star + 1)) d).card ≤
          (weightLe (lexInit r T.card) d).card :=
        card_weightLe_lexInit_mono r d (Nat.succ_le_of_lt hgt')
      omega
    have hcompl_card : ∀ U : Finset (GridFin r),
        (downCompl U).card + (upClosure U).card = Fintype.card (GridFin r) := fun U => by
      have hU : downCompl U = Finset.univ \ upClosure U := by
        ext a; simp [mem_downCompl]
      rw [hU, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      exact Nat.sub_add_cancel (Finset.card_le_univ _)
    have h1 : T.card + (upClosure S).card = Fintype.card (GridFin r) := hcompl_card S
    have h2 : k_star + (upClosure L).card = Fintype.card (GridFin r) := hcompl_card L
    omega

/-- **Theorem 4.1** (`thm:hilbertbound`): for the uniform cube `{0, ..., q - 1}^n` with `q ≥ 1`
and `k ≤ q^n`, `ℋ_q^n(d, k) = |M_q^n(k)_{≤ d}|`. -/
theorem minCubeWeightLe_eq {n q d k : ℕ} (hq : 1 ≤ q) (hk : k ≤ q ^ n) :
    minCubeWeightLe n q d k = (weightLe (cubeLexInit n q k) d).card := by
  have hk' : k ≤ Fintype.card (GridFin (fun _ : Fin n => q)) := by
    simpa [Fintype.card_pi_const] using hk
  exact minDownClosedWeightLe_eq (fun _ : Fin n => q) (fun _ => hq) monotone_const d hk'

/-- `𝒟_q^n(t) ⊆ M_q^n(k)` whenever `q ^ t ≤ k` and `t ≤ n`. -/
theorem cubePrefix_subset_cubeLexInit {n q t k : ℕ} (hq : 1 ≤ q) (ht : t ≤ n) (hk : q ^ t ≤ k) :
    cubePrefix n q t ⊆ cubeLexInit n q k := by
  have hprefix_down : ∀ ⦃x y : GridFin (fun _ : Fin n => q)⦄,
      x ∈ cubePrefix n q t → toLex y ≤ toLex x → y ∈ cubePrefix n q t := by
    intro x y hx hle
    rw [mem_cubePrefix] at hx ⊢
    intro i hi
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : y = x := toLex.injective heq
      rw [this]; exact hx i hi
    · obtain ⟨j, hpre, hj⟩ := hlt
      rcases lt_trichotomy i j with hij | rfl | hji
      · have heq := hpre i hij
        change y i = x i at heq
        rw [heq]; exact hx i hi
      · have hx0 : (x i).val = 0 := hx i hi
        have : (y i).val < (x i).val := Fin.lt_def.mp hj
        omega
      · have hj0 : (x j).val = 0 := hx j (lt_trans hji hi)
        have : (y j).val < (x j).val := Fin.lt_def.mp hj
        omega
  have hcard_prefix : (cubePrefix n q t).card = q ^ t := by
    let e : {x : GridFin (fun _ : Fin n => q) // x ∈ cubePrefix n q t} ≃ (Fin t → Fin q) :=
      { toFun x j := x.1 ⟨n - t + j.val, by omega⟩
        invFun f := ⟨fun i => if hi : i.val < n - t then ⟨0, hq⟩
            else f ⟨i.val - (n - t), by omega⟩, by
          rw [mem_cubePrefix]
          intro i hi; simp [hi]⟩
        left_inv x := by
          ext i
          by_cases hi : i.val < n - t
          · simp only [hi, ↓reduceDIte]
            exact (mem_cubePrefix.mp x.2 i hi).symm
          · simp only [hi, ↓reduceDIte]
            have heq : (⟨n - t + (i.val - (n - t)), by omega⟩ : Fin n) = i :=
              Fin.ext (by dsimp; omega)
            rw [heq]
        right_inv f := by
          ext j
          have hnot : ¬ n - t + j.val < n - t := by omega
          simp only [hnot, ↓reduceDIte]
          have heq : (⟨n - t + j.val - (n - t), by omega⟩ : Fin t) = j :=
            Fin.ext (by dsimp; omega)
          rw [heq] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi_const, Fintype.card_fin]
  intro x hx
  rw [mem_cubeLexInit]
  have hsub : lexInit (fun _ : Fin n => q) (gridLexRank (fun _ : Fin n => q) x + 1) ⊆
      cubePrefix n q t := by
    intro y hy
    rw [mem_lexInit] at hy
    exact hprefix_down hx (gridLexRank_le_iff.mp (Nat.lt_succ_iff.mp hy))
  have hle := Finset.card_le_card hsub
  rw [card_lexInit _ (Nat.succ_le_of_lt (gridLexRank_lt_card _ x)), hcard_prefix] at hle
  omega

/-- Number of weight-`≤ d` elements in `𝒟_2^n(t)` equals `\binom{t}{\le d}` when `t ≤ n`. -/
theorem card_weightLe_cubePrefix_two {n t d : ℕ} (ht : t ≤ n) :
    (weightLe (cubePrefix n 2 t) d).card = chooseLe t d := by
  classical
  let e : {x : GridFin (fun _ : Fin n => 2) // x ∈ cubePrefix n 2 t} ≃ Finset (Fin t) :=
    { toFun x := Finset.univ.filter fun j : Fin t => (x.1 ⟨n - t + j.val, by omega⟩).val = 1
      invFun S := ⟨fun i => if hi : i.val < n - t then (⟨0, by decide⟩ : Fin 2)
          else if (⟨i.val - (n - t), by omega⟩ : Fin t) ∈ S then (⟨1, by decide⟩ : Fin 2)
          else (⟨0, by decide⟩ : Fin 2), by
        rw [mem_cubePrefix]
        intro i hi; simp [hi]⟩
      left_inv x := by
        ext i
        by_cases hi : i.val < n - t
        · simp only [hi, ↓reduceDIte]
          exact (mem_cubePrefix.mp x.2 i hi).symm
        · simp only [hi, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨n - t + (i.val - (n - t)), by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp; omega)
          rw [heq]
          have hlt : (x.1 i).val < 2 := (x.1 i).isLt
          split_ifs with h1
          · exact h1.symm
          · dsimp only at h1 ⊢; omega
      right_inv S := by
        ext j
        have hnot : ¬ n - t + j.val < n - t := by omega
        have heq : (⟨n - t + j.val - (n - t), by omega⟩ : Fin t) = j :=
          Fin.ext (by dsimp; omega)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnot, ↓reduceDIte]
        rw [heq]
        split_ifs with hj <;> simp [hj] }
  have hwt_eq : ∀ x : {x : GridFin (fun _ : Fin n => 2) // x ∈ cubePrefix n 2 t},
      gridWeight x.1 = (e x).card := by
    intro x
    have hsplit : gridWeight x.1 = ∑ j : Fin t, (x.1 ⟨n - t + j.val, by omega⟩).val := by
      rw [gridWeight_eq_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < n - t)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - t), (x.1 i).val = 0 :=
        Finset.sum_eq_zero fun i hi => mem_cubePrefix.mp x.2 i (Finset.mem_filter.mp hi).2
      rw [hzero, zero_add]
      refine Finset.sum_bij (fun i hi => ⟨i.val - (n - t), by
        have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have := congrArg Fin.val h
        dsimp at this
        exact Fin.ext (by omega)
      · intro j _
        exact ⟨⟨n - t + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        have heq : (⟨n - t + (i.val - (n - t)), by omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        rw [heq]
    rw [hsplit]
    change _ = (Finset.univ.filter fun j : Fin t => (x.1 ⟨n - t + j.val, by omega⟩).val = 1).card
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt : (x.1 ⟨n - t + j.val, by omega⟩).val < 2 :=
      (x.1 ⟨n - t + j.val, by omega⟩).isLt
    split_ifs with h1 <;> omega
  have h1 : (weightLe (cubePrefix n 2 t) d).card =
      ((Finset.univ : Finset (Finset (Fin t))).filter fun S => S.card ≤ d).card := by
    refine Finset.card_bij (fun x hx => e ⟨x, (mem_weightLe.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hwt_eq ⟨x, (mem_weightLe.mp hx).1⟩]
      exact (mem_weightLe.mp hx).2
    · intro x₁ hx₁ x₂ hx₂ h
      exact congrArg Subtype.val (e.injective h)
    · intro S hS
      refine ⟨(e.symm S).1, mem_weightLe.mpr ⟨(e.symm S).2, ?_⟩, e.apply_symm_apply S⟩
      rw [hwt_eq, e.apply_symm_apply]
      exact (Finset.mem_filter.mp hS).2
  rw [h1, chooseLe_eq_sum]
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.range (d + 1)) fun S hS =>
    Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp
      (Finset.mem_coe.mp hS)).2))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilt : ((Finset.univ.filter fun S : Finset (Fin t) => S.card ≤ d).filter
      fun S => S.card = j) = (Finset.univ : Finset (Fin t)).powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨And.right, fun h => ⟨h ▸ hj', h⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Corollary 4.2(1)** (`cor:boundsOnHilbert` / `thm:intro-main-hilbert-1`): for any finite field
`F` of size `q` and `k ≤ q^n`, `min_{S ⊆ F^n, |S| = k} h_S(d, F) = |M_q^n(k)_{≤ d}|`. -/
theorem min_hilbertFunc_fq_eq {F : Type*} [Field F] [Fintype F] {n d k : ℕ}
    (hk : k ≤ (Fintype.card F) ^ n) :
    sInf {m : ℕ | ∃ S : Finset (Fin n → F), S.card = k ∧
        hilbertFunc (S : Set (Fin n → F)) d = m} =
      (weightLe (cubeLexInit n (Fintype.card F) k) d).card := by
  let eF : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let a : ∀ _ : Fin n, Fin (Fintype.card F) ↪ F := fun _ => eF.toEmbedding
  have hgrid_univ : finiteGrid a = Finset.univ := by
    ext v
    simp only [mem_finiteGrid, Finset.mem_univ, iff_true]
    exact ⟨fun i => eF.symm (v i), funext fun i => by simp [a]⟩
  have hset_eq : {m : ℕ | ∃ S : Finset (Fin n → F), S.card = k ∧
        hilbertFunc (S : Set (Fin n → F)) d = m} =
      {m : ℕ | ∃ S : Finset (Fin n → F), S ⊆ finiteGrid a ∧ S.card = k ∧
        hilbertFunc (S : Set (Fin n → F)) d = m} := by
    ext m; simp [hgrid_univ]
  rw [hset_eq, min_hilbertFunc_eq_minDownClosedWeightLe a (by
    rw [hgrid_univ, Finset.card_univ, Fintype.card_pi_const]; exact hk) d]
  exact minCubeWeightLe_eq Fintype.card_pos hk

/-- Lower bound form of Corollary 4.2(1): every `S ⊆ F^n` has `h_S(d, F) ≥ |M_q^n(|S|)_{≤ d}|`. -/
theorem hilbertFunc_ge_card_weightLe_cubeLexInit {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) (d : ℕ) :
    (weightLe (cubeLexInit n (Fintype.card F) S.card) d).card ≤
      hilbertFunc (S : Set (Fin n → F)) d := by
  have hk : S.card ≤ (Fintype.card F) ^ n := by
    have := Finset.card_le_univ S
    simpa [Fintype.card_pi_const] using this
  rw [← minCubeWeightLe_eq Fintype.card_pos hk]
  exact hilbertFunc_ge_minCubeWeightLe S d

/-- **Corollary 4.2(2)** (`cor:boundsOnHilbert` / `thm:intro-main-hilbert-1`, `q = 2`): for every
nonempty `S ⊆ 𝔽_2^n`, `h_S(d, 𝔽_2) ≥ \binom{\lfloor \log_2 |S| \rfloor}{\le d}`. -/
theorem hilbertFunc_f2_ge_chooseLe {n d : ℕ} {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty) :
    chooseLe (Nat.log 2 S.card) d ≤ hilbertFunc (S : Set (Fin n → ZMod 2)) d := by
  have hk_le : S.card ≤ 2 ^ n := by
    have := Finset.card_le_univ S
    simpa [Fintype.card_pi_const, ZMod.card] using this
  have hlog_le : Nat.log 2 S.card ≤ n :=
    (Nat.log_mono_right hk_le).trans_eq (Nat.log_pow (by decide : 1 < 2) n)
  have hpow_le : 2 ^ Nat.log 2 S.card ≤ S.card :=
    Nat.pow_log_le_self 2 hS.card_pos.ne'
  calc chooseLe (Nat.log 2 S.card) d
      = (weightLe (cubePrefix n 2 (Nat.log 2 S.card)) d).card :=
        (card_weightLe_cubePrefix_two hlog_le).symm
    _ ≤ (weightLe (cubeLexInit n 2 S.card) d).card := by
        refine Finset.card_le_card fun x hx => ?_
        rw [mem_weightLe] at hx ⊢
        exact ⟨cubePrefix_subset_cubeLexInit (by decide : 1 ≤ 2) hlog_le hpow_le hx.1, hx.2⟩
    _ ≤ hilbertFunc (S : Set (Fin n → ZMod 2)) d := by
        have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
        have h := hilbertFunc_ge_card_weightLe_cubeLexInit S d
        rwa [hq2] at h

end GeneralGrid

end Papers.arxiv_2405_10277

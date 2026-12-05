module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15599.SpoonFeedingDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Ring

/-!
# Spoon-Feeding Lower Bounds for `Lazy`

Online cost lower bounds for `Lazy` on spoon-feeding strings `sf(l, k)` and `SF(k)` from
Section 5.2 of Philip Whittington, *"Online String Attractors"* (`arXiv:2407.15599`), proving:

* `card_lazyKAttractor_sfWord_ge` (**Lemma `lemma:sffproperties` Part 2**, `main.tex:712`).
* `card_lazySharpKAttractor_sfWord_ge` and `card_lazySharpKAttractor_sfWord_two_ge` (sharp
  `k`-attractor lower bounds on `sf(k, k)`, `main.tex:742-743, 911-912`).
* `card_lazyKAttractor_SFWord_ge` (**Lemma `lemma:SFproperties` Part 2**, `main.tex:749`).
-/

namespace Papers.arxiv_2407_15599

public section

section BlockLocalizationAndCost

variable {α : Type*}

/-- Starting offset of block `idx` inside `blocks.flatMap (sfEncode k)`. -/
private def blockStart (k : ℕ) (blocks : List (List α)) (idx : ℕ) : ℕ :=
  ((blocks.take idx).flatMap (sfEncode k)).length

private theorem blockStart_zero (k : ℕ) (blocks : List (List α)) :
    blockStart k blocks 0 = 0 := rfl

private theorem blockStart_succ (k : ℕ) (blocks : List (List α)) {idx : ℕ}
    (hidx : idx < blocks.length) :
    blockStart k blocks (idx + 1) = blockStart k blocks idx + (sfEncode k blocks[idx]).length := by
  simp only [blockStart, List.take_succ_eq_append_getElem hidx, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]

private theorem blockStart_mono (k : ℕ) (blocks : List (List α)) {i j : ℕ} (hij : i ≤ j) :
    blockStart k blocks i ≤ blockStart k blocks j := by
  induction hij with
  | refl => exact le_rfl
  | @step m hle ih =>
    by_cases hm : m < blocks.length
    · rw [blockStart_succ k blocks hm]; omega
    · have : blocks.take (m + 1) = blocks.take m := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp only [blockStart, this]
      exact ih

private theorem blockStart_length (k : ℕ) (blocks : List (List α)) :
    blockStart k blocks blocks.length = (blocks.flatMap (sfEncode k)).length := by
  simp [blockStart]

private theorem block_subword_eq (k : ℕ) (blocks : List (List α)) {idx : ℕ}
    (hidx : idx < blocks.length) :
    subword (blocks.flatMap (sfEncode k)) (blockStart k blocks idx)
      (sfEncode k blocks[idx]).length = sfEncode k blocks[idx] := by
  have hsplit : blocks = blocks.take idx ++ blocks[idx] :: blocks.drop (idx + 1) := by
    have h1 := List.take_append_drop idx blocks
    have h2 : blocks.drop idx = blocks[idx] :: blocks.drop (idx + 1) :=
      List.drop_eq_getElem_cons hidx
    rw [← h2, h1]
  have hflat : blocks.flatMap (sfEncode k) =
      (blocks.take idx).flatMap (sfEncode k) ++
        (sfEncode k blocks[idx] ++ (blocks.drop (idx + 1)).flatMap (sfEncode k)) := by
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [hflat, blockStart, subword_append_middle]

private theorem block_getElem (k : ℕ) (blocks : List (List α)) {idx r : ℕ}
    (hidx : idx < blocks.length) (hr : r < (sfEncode k blocks[idx]).length) :
    (blocks.flatMap (sfEncode k))[blockStart k blocks idx + r]'(by
      have hle := blockStart_mono k blocks (show idx + 1 ≤ blocks.length by omega)
      rw [blockStart_length, blockStart_succ k blocks hidx] at hle
      omega) = (sfEncode k blocks[idx])[r] := by
  have hle : blockStart k blocks idx + (sfEncode k blocks[idx]).length ≤
      (blocks.flatMap (sfEncode k)).length := by
    have h := blockStart_mono k blocks (show idx + 1 ≤ blocks.length by omega)
    rw [blockStart_length, blockStart_succ k blocks hidx] at h
    exact h
  have h1 := subword_getElem (T := blocks.flatMap (sfEncode k))
    (i := blockStart k blocks idx) (l := (sfEncode k blocks[idx]).length) hr hle
  rw [← h1]
  simp only [block_subword_eq k blocks hidx]

private theorem exists_block_of_lt (k : ℕ) (blocks : List (List α)) {p : ℕ}
    (hp : p < (blocks.flatMap (sfEncode k)).length) :
    ∃ (idx : ℕ) (hidx : idx < blocks.length),
      blockStart k blocks idx ≤ p ∧
        p < blockStart k blocks idx + (sfEncode k blocks[idx]).length := by
  -- Induction on `n = blocks.length` via `Nat.find` on `blockStart k blocks (idx + 1) > p`.
  have hex : ∃ idx, idx < blocks.length ∧ p < blockStart k blocks (idx + 1) := by
    refine ⟨blocks.length - 1, ?_, ?_⟩
    · cases h : blocks.length with
      | zero =>
        rw [List.length_eq_zero_iff.mp h] at hp
        simp at hp
      | succ n => omega
    · have hlen_pos : 0 < blocks.length := by
        by_contra h0
        rw [List.length_eq_zero_iff.mp (show blocks.length = 0 by omega)] at hp
        simp at hp
      rw [Nat.sub_add_cancel hlen_pos, blockStart_length]
      exact hp
  classical
  let idx := Nat.find hex
  have hspec := Nat.find_spec hex
  have hlo : blockStart k blocks idx ≤ p := by
    cases hidx0 : idx with
    | zero => exact Nat.zero_le p
    | succ m =>
      have hmin := Nat.find_min hex (show m < idx by omega)
      push Not at hmin
      exact hmin (by omega)
  refine ⟨idx, hspec.1, hlo, ?_⟩
  rw [← blockStart_succ k blocks hspec.1]
  exact hspec.2

/-- Core delimiter lemma: in any concatenation `T = blocks.flatMap (sfEncode k)` of encoded
spoon-feeding words of lengths in `[2, k]`, any occurrence of a spoon-feeding word `w ∈ W(l)`
with `3 ≤ l ≤ k` must stay strictly inside the interior `[k - 1, k + m - 1)` of a single block
of length `m ≥ l`, and if `m = l` then `w` must equal that block's word at offset `k - 1`. -/
private theorem occurrence_in_sfBlocks_localized {k l : ℕ} (hl : 3 ≤ l) (hlk : l ≤ k)
    {blocks : List (List α)}
    (hblocks : ∀ u ∈ blocks, 2 ≤ u.length ∧ u.length ≤ k)
    {w : List α} (hw_len : w.length = l)
    (hw0 : w[0]'(by omega) ≠ w[1]'(by omega))
    (hw_end : w[l - 2]'(by omega) ≠ w[l - 1]'(by omega))
    {p : ℕ} (hocc : IsOccurrence (blocks.flatMap (sfEncode k)) w p) :
    ∃ (idx : ℕ) (hidx : idx < blocks.length) (r : ℕ),
      p = blockStart k blocks idx + r ∧
        k - 1 ≤ r ∧ r + l ≤ k + blocks[idx].length - 1 ∧
        l ≤ blocks[idx].length ∧
        (blocks[idx].length = l → r = k - 1 ∧ w = blocks[idx]) := by
  obtain ⟨hp_le, hsub⟩ := isOccurrence_iff.mp hocc
  have hp_lt : p < (blocks.flatMap (sfEncode k)).length := by omega
  obtain ⟨idx, hidx, hlo, hhi⟩ := exists_block_of_lt k blocks hp_lt
  have hu_mem : blocks[idx] ∈ blocks := List.getElem_mem hidx
  obtain ⟨hu2, huk⟩ := hblocks blocks[idx] hu_mem
  have hlen_enc : (sfEncode k blocks[idx]).length = 2 * k + (blocks[idx].length - 2) :=
    length_sfEncode hu2
  set r := p - blockStart k blocks idx
  have hp_eq : p = blockStart k blocks idx + r := by omega
  have hr_lt : r < 2 * k + (blocks[idx].length - 2) := by omega
  have hget : ∀ j (hj : j < l),
      (blocks.flatMap (sfEncode k))[p + j]'(by omega) = w[j]'(by omega) := by
    intro j hj
    have h1 := subword_getElem (T := blocks.flatMap (sfEncode k)) (i := p) (l := w.length)
      (by omega : j < w.length) hp_le
    rw [← h1]
    simp only [hsub]
  -- Step 1: `k - 1 ≤ r` (cannot start inside the left `k`-run of `blocks[idx]`).
  have hr_ge : k - 1 ≤ r := by
    by_contra hlt
    have hr0 : r < k := by omega
    have hr1 : r + 1 < k := by omega
    have ha : w[0]'(by omega) = blocks[idx][0]'(by omega) := by
      have h1 := hget 0 (by omega)
      have h2 := block_getElem k blocks hidx (r := r) (by omega)
      have h3 := sfEncode_getElem_left (k := k) hu2 hr0
      rw [← h1]
      simpa [hp_eq] using h2.trans h3
    have hb : w[1]'(by omega) = blocks[idx][0]'(by omega) := by
      have h1 := hget 1 (by omega)
      have h2 := block_getElem k blocks hidx (r := r + 1) (by omega)
      have h3 := sfEncode_getElem_left (k := k) hu2 hr1
      rw [← h1]
      simpa [hp_eq, Nat.add_assoc] using h2.trans h3
    exact hw0 (ha.trans hb.symm)
  -- Step 2: `r < k + (blocks[idx].length - 2)` (cannot start in right `k`-run or at block end).
  have hr_lt_mid : r < k + (blocks[idx].length - 2) := by
    by_contra hge
    by_cases hlast : r + 1 < 2 * k + (blocks[idx].length - 2)
    · have ha : w[0]'(by omega) = blocks[idx][blocks[idx].length - 1]'(by omega) := by
        have h1 := hget 0 (by omega)
        have h2 := block_getElem k blocks hidx (r := r) (by omega)
        have h3 := sfEncode_getElem_right (k := k) hu2 (r := r) (by omega) (by omega)
        rw [← h1]
        simpa [hp_eq] using h2.trans h3
      have hb : w[1]'(by omega) = blocks[idx][blocks[idx].length - 1]'(by omega) := by
        have h1 := hget 1 (by omega)
        have h2 := block_getElem k blocks hidx (r := r + 1) (by omega)
        have h3 := sfEncode_getElem_right (k := k) hu2 (r := r + 1) (by omega) (by omega)
        rw [← h1]
        simpa [hp_eq, Nat.add_assoc] using h2.trans h3
      exact hw0 (ha.trans hb.symm)
    · -- `r = 2 * k + (m - 2) - 1`: then `p + 1 = blockStart (idx + 1)` starts the next block.
      have hr_eq : r + 1 = (sfEncode k blocks[idx]).length := by omega
      have hnext_lt : idx + 1 < blocks.length := by
        by_contra hge_len
        have hidx_last : idx + 1 = blocks.length := by omega
        have htot := blockStart_succ k blocks hidx
        rw [hidx_last, blockStart_length] at htot
        omega
      have hv2 : 2 ≤ blocks[idx + 1].length :=
        (hblocks blocks[idx + 1] (List.getElem_mem hnext_lt)).1
      have hlen_v : (sfEncode k blocks[idx + 1]).length = 2 * k + (blocks[idx + 1].length - 2) :=
        length_sfEncode hv2
      have hstart_next : blockStart k blocks (idx + 1) = p + 1 := by
        rw [blockStart_succ k blocks hidx]; omega
      have ha : w[l - 2]'(by omega) = blocks[idx + 1][0]'(by omega) := by
        have h1 := hget (l - 2) (by omega)
        have h2 := block_getElem k blocks hnext_lt (r := l - 3) (by omega)
        have h3 := sfEncode_getElem_left (k := k) hv2 (r := l - 3) (by omega)
        rw [← h1]
        have hidx_eq : blockStart k blocks (idx + 1) + (l - 3) = p + (l - 2) := by omega
        simpa [hidx_eq] using h2.trans h3
      have hb : w[l - 1]'(by omega) = blocks[idx + 1][0]'(by omega) := by
        have h1 := hget (l - 1) (by omega)
        have h2 := block_getElem k blocks hnext_lt (r := l - 2) (by omega)
        have h3 := sfEncode_getElem_left (k := k) hv2 (r := l - 2) (by omega)
        rw [← h1]
        have hidx_eq : blockStart k blocks (idx + 1) + (l - 2) = p + (l - 1) := by omega
        simpa [hidx_eq] using h2.trans h3
      exact hw_end (ha.trans hb.symm)
  -- Step 3: `r + l ≤ k + blocks[idx].length - 1` (cannot spill two chars into right `k`-run).
  have hr_end : r + l ≤ k + blocks[idx].length - 1 := by
    by_contra hgt
    have ha : w[l - 2]'(by omega) = blocks[idx][blocks[idx].length - 1]'(by omega) := by
      have h1 := hget (l - 2) (by omega)
      have h2 := block_getElem k blocks hidx (r := r + (l - 2)) (by omega)
      have h3 := sfEncode_getElem_right (k := k) hu2 (r := r + (l - 2)) (by omega) (by omega)
      rw [← h1]
      simpa [hp_eq, Nat.add_assoc] using h2.trans h3
    have hb : w[l - 1]'(by omega) = blocks[idx][blocks[idx].length - 1]'(by omega) := by
      have h1 := hget (l - 1) (by omega)
      have h2 := block_getElem k blocks hidx (r := r + (l - 1)) (by omega)
      have h3 := sfEncode_getElem_right (k := k) hu2 (r := r + (l - 1)) (by omega) (by omega)
      rw [← h1]
      simpa [hp_eq, Nat.add_assoc] using h2.trans h3
    exact hw_end (ha.trans hb.symm)
  refine ⟨idx, hidx, r, hp_eq, hr_ge, hr_end, by omega, fun hml ↦ ?_⟩
  have hr_eq : r = k - 1 := by omega
  refine ⟨hr_eq, ?_⟩
  have hsub_block := subword_eq_subword_of_eq (T := blocks.flatMap (sfEncode k))
    (i := blockStart k blocks idx) (l := (sfEncode k blocks[idx]).length)
    (a := k - 1) (b := blocks[idx].length) (by omega) (by
      have h := blockStart_mono k blocks (show idx + 1 ≤ blocks.length by omega)
      rw [blockStart_length, blockStart_succ k blocks hidx] at h
      exact h)
  rw [block_subword_eq k blocks hidx, sfEncode_subword_center (by omega) hu2] at hsub_block
  rw [← hsub, hw_len, ← hml, hp_eq, hr_eq, ← hsub_block]

/-- General lower bound for `lazyKAttractor`: if `I` is a finite index set equipped with
pairwise-disjoint intervals `[u i, v i)` inside `[0, T.length)` of lengths `1 ≤ v i - u i ≤ k`,
each of which is a novel occurrence in `T`, then `I.card ≤ (lazyKAttractor k T).card`. -/
theorem card_le_card_lazyKAttractor_of_disjoint_novel {α : Type*} [DecidableEq α]
    {ι : Type*} (I : Finset ι) (k : ℕ) (T : List α)
    (u v : ι → ℕ)
    (huv : ∀ x ∈ I, u x < v x ∧ v x - u x ≤ k ∧ v x ≤ T.length)
    (hnov : ∀ x ∈ I, ¬ (subword T (u x) (v x - u x) <:+: T.take (v x - 1)))
    (hdisj : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → v x ≤ u y ∨ v y ≤ u x) :
    I.card ≤ (lazyKAttractor k T).card := by
  have hex : ∀ x ∈ I, ∃ p ∈ lazyKAttractor k T, u x ≤ p ∧ p < v x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := huv x hx
    have hattr := isKAttractor_lazyKState k T h3
    let w := subword T (u x) (v x - u x)
    have hw_len : w.length = v x - u x := subword_length (by omega)
    have hw_inf : w <:+: T.take (v x) := by
      have hocc : IsOccurrence (T.take (v x)) w (u x) := by
        rw [isOccurrence_iff]
        refine ⟨by rw [List.length_take, Nat.min_eq_left h3, hw_len]; omega, ?_⟩
        rw [hw_len, subword_take (by omega)]
      exact hocc.isInfix
    obtain ⟨j, hj, p, hp, hjp, hpj⟩ :=
      (isKAttractor_iff.mp hattr).2 w (by omega) (by omega) hw_inf
    obtain ⟨hj_le, hj_sub⟩ := isOccurrence_iff.mp hj
    rw [List.length_take, Nat.min_eq_left h3] at hj_le
    have hj_eq : j = u x := by
      by_contra hne
      have hj_lt : j + w.length ≤ v x - 1 := by omega
      have hocc' : IsOccurrence (T.take (v x - 1)) w j := by
        rw [isOccurrence_iff]
        refine ⟨by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hj_lt, ?_⟩
        rw [subword_take hj_lt]
        rw [subword_take hj_le] at hj_sub
        exact hj_sub
      exact hnov x hx hocc'.isInfix
    exact ⟨p, lazyKState_mono_marks k T h3 hp, by omega, by omega⟩
  classical
  choose f hf using hex
  exact Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ I then f x hx else 0)
    (fun x hx ↦ by
      have hx' : x ∈ I := Finset.mem_coe.mp hx
      simpa only [hx', ↓reduceDIte] using Finset.mem_coe.mpr (hf x hx').1)
    (fun x hx y hy hEq ↦ by
      have hx' : x ∈ I := Finset.mem_coe.mp hx
      have hy' : y ∈ I := Finset.mem_coe.mp hy
      simp only [hx', hy', ↓reduceDIte] at hEq
      by_contra hne
      have hx_b := (hf x hx').2
      have hy_b := (hf y hy').2
      rcases hdisj x hx' y hy' hne with hle | hle <;> omega)

/-- Sharp `k`-attractor counterpart of `card_le_card_lazyKAttractor_of_disjoint_novel`: for
pairwise-disjoint novel intervals of exact length `k`, `I.card ≤ |lazySharpKAttractor k T|`. -/
theorem card_le_card_lazySharpKAttractor_of_disjoint_novel {α : Type*} [DecidableEq α]
    {ι : Type*} (I : Finset ι) (k : ℕ) (T : List α)
    (u v : ι → ℕ)
    (huv : ∀ x ∈ I, u x < v x ∧ v x - u x = k ∧ v x ≤ T.length)
    (hnov : ∀ x ∈ I, ¬ (subword T (u x) (v x - u x) <:+: T.take (v x - 1)))
    (hdisj : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → v x ≤ u y ∨ v y ≤ u x) :
    I.card ≤ (lazySharpKAttractor k T).card := by
  have hex : ∀ x ∈ I, ∃ p ∈ lazySharpKAttractor k T, u x ≤ p ∧ p < v x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := huv x hx
    have hattr := isSharpKAttractor_lazySharpKState k T h3
    let w := subword T (u x) (v x - u x)
    have hw_len : w.length = k := by rw [subword_length (by omega), h2]
    have hw_inf : w <:+: T.take (v x) := by
      have hocc : IsOccurrence (T.take (v x)) w (u x) := by
        rw [isOccurrence_iff]
        refine ⟨by rw [List.length_take, Nat.min_eq_left h3, hw_len]; omega, ?_⟩
        rw [hw_len, ← h2, subword_take (by omega)]
      exact hocc.isInfix
    obtain ⟨j, hj, p, hp, hjp, hpj⟩ :=
      (isSharpKAttractor_iff.mp hattr).2 w (by omega) hw_len hw_inf
    obtain ⟨hj_le, hj_sub⟩ := isOccurrence_iff.mp hj
    rw [List.length_take, Nat.min_eq_left h3] at hj_le
    have hj_eq : j = u x := by
      by_contra hne
      have hj_lt : j + w.length ≤ v x - 1 := by omega
      have hocc' : IsOccurrence (T.take (v x - 1)) w j := by
        rw [isOccurrence_iff]
        refine ⟨by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hj_lt, ?_⟩
        rw [subword_take hj_lt]
        rw [subword_take hj_le] at hj_sub
        exact hj_sub
      exact hnov x hx hocc'.isInfix
    have hp_all : p ∈ lazySharpKAttractor k T := by
      rw [lazySharpKAttractor_eq_state]
      have hf := lazySharpKState_filter_lt k T h3
      rw [← hf] at hp
      exact (Finset.mem_filter.mp hp).1
    exact ⟨p, hp_all, by omega, by omega⟩
  classical
  choose f hf using hex
  exact Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ I then f x hx else 0)
    (fun x hx ↦ by
      have hx' : x ∈ I := Finset.mem_coe.mp hx
      simpa only [hx', ↓reduceDIte] using Finset.mem_coe.mpr (hf x hx').1)
    (fun x hx y hy hEq ↦ by
      have hx' : x ∈ I := Finset.mem_coe.mp hx
      have hy' : y ∈ I := Finset.mem_coe.mp hy
      simp only [hx', hy', ↓reduceDIte] at hEq
      by_contra hne
      have hx_b := (hf x hx').2
      have hy_b := (hf y hy').2
      rcases hdisj x hx' y hy' hne with hle | hle <;> omega)

/-- **Lemma `lemma:sffproperties` Part 2 (`main.tex:712`)**: for `3 ≤ l ≤ k`,
`|W(l)| ≤ (lazyKAttractor k (sfWord Σ l k)).card`. -/
theorem card_lazyKAttractor_sfWord_ge (α : Type*) [Fintype α] [LinearOrder α]
    {l k : ℕ} (hl : 3 ≤ l) (hlk : l ≤ k) :
    (spoonFeedList α l).length ≤ (lazyKAttractor k (sfWord α l k)).card := by
  let blocks := spoonFeedList α l
  let T := blocks.flatMap (sfEncode k)
  change blocks.length ≤ (lazyKAttractor k T).card
  have hblocks : ∀ u ∈ blocks, 2 ≤ u.length ∧ u.length ≤ k := by
    intro u hu
    obtain ⟨⟨hlen, _⟩, _⟩ := mem_spoonFeedList.mp hu
    omega
  let u : ℕ → ℕ := fun idx ↦ blockStart k blocks idx + (k - 1)
  let v : ℕ → ℕ := fun idx ↦ blockStart k blocks idx + (k - 1) + l
  have hcard := card_le_card_lazyKAttractor_of_disjoint_novel (Finset.range blocks.length) k T u v
    (fun idx hidx ↦ by
      have hlt : idx < blocks.length := Finset.mem_range.mp hidx
      have hlen_w : blocks[idx].length = l := (mem_spoonFeedList.mp (List.getElem_mem hlt)).1.1
      have hle := blockStart_mono k blocks (show idx + 1 ≤ blocks.length by omega)
      rw [blockStart_length, blockStart_succ k blocks hlt,
        length_sfEncode (by omega), hlen_w] at hle
      simp only [u, v, T]
      exact ⟨by omega, by omega, by omega⟩)
    (fun idx hidx hinf ↦ by
      have hlt : idx < blocks.length := Finset.mem_range.mp hidx
      obtain ⟨⟨hlen_w, _⟩, hw0, hw_end⟩ := mem_spoonFeedList.mp (List.getElem_mem hlt)
      have hsub_eq : subword T (u idx) (v idx - u idx) = blocks[idx] := by
        have hle := blockStart_mono k blocks (show idx + 1 ≤ blocks.length by omega)
        rw [blockStart_length, blockStart_succ k blocks hlt] at hle
        have h1 := subword_eq_subword_of_eq (T := T) (i := blockStart k blocks idx)
          (l := (sfEncode k blocks[idx]).length) (a := k - 1) (b := blocks[idx].length)
          (by rw [length_sfEncode (by omega), hlen_w]; omega) hle
        rw [block_subword_eq k blocks hlt, sfEncode_subword_center (by omega) (by omega)] at h1
        have hdiff : v idx - u idx = blocks[idx].length := by simp only [u, v]; omega
        rw [hdiff]
        exact h1.symm
      rw [hsub_eq] at hinf
      obtain ⟨p, hp, hple⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
      obtain ⟨idx', hidx', r, hp_eq, _, _, _, heq⟩ :=
        occurrence_in_sfBlocks_localized hl hlk hblocks hlen_w hw0 hw_end hp
      have hlen_w' : blocks[idx'].length = l := (mem_spoonFeedList.mp (List.getElem_mem hidx')).1.1
      obtain ⟨hr_eq, hw_eq⟩ := heq hlen_w'
      have hidx_eq : idx' = idx :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (nodup_spoonFeedList l))
          (a₁ := ⟨idx', hidx'⟩) (a₂ := ⟨idx, hlt⟩)
          (show blocks[idx'] = blocks[idx] from hw_eq.symm))
      subst hidx_eq
      simp only [v] at hple
      rw [hp_eq, hr_eq, hlen_w] at hple
      omega)
    (fun i hi j hj hne ↦ by
      have hi_lt : i < blocks.length := Finset.mem_range.mp hi
      have hj_lt : j < blocks.length := Finset.mem_range.mp hj
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · left
        have h1 := blockStart_mono k blocks (show i + 1 ≤ j by omega)
        have hlen_i : blocks[i].length = l := (mem_spoonFeedList.mp (List.getElem_mem hi_lt)).1.1
        rw [blockStart_succ k blocks hi_lt, length_sfEncode (by omega), hlen_i] at h1
        simp only [u, v]; omega
      · right
        have h1 := blockStart_mono k blocks (show j + 1 ≤ i by omega)
        have hlen_j : blocks[j].length = l := (mem_spoonFeedList.mp (List.getElem_mem hj_lt)).1.1
        rw [blockStart_succ k blocks hj_lt, length_sfEncode (by omega), hlen_j] at h1
        simp only [u, v]; omega)
  simpa using hcard

/-- Sharp `k`-attractor lower bound on `sf(k, k)` (`main.tex:911-912`): for `k ≥ 3`,
`|W(k)| ≤ (lazySharpKAttractor k (sfWord Σ k k)).card`. -/
theorem card_lazySharpKAttractor_sfWord_ge (α : Type*) [Fintype α] [LinearOrder α]
    {k : ℕ} (hk : 3 ≤ k) :
    (spoonFeedList α k).length ≤ (lazySharpKAttractor k (sfWord α k k)).card := by
  let blocks := spoonFeedList α k
  let T := blocks.flatMap (sfEncode k)
  change blocks.length ≤ (lazySharpKAttractor k T).card
  have hblocks : ∀ u ∈ blocks, 2 ≤ u.length ∧ u.length ≤ k := by
    intro u hu
    obtain ⟨⟨hlen, _⟩, _⟩ := mem_spoonFeedList.mp hu
    omega
  let u : ℕ → ℕ := fun idx ↦ blockStart k blocks idx + (k - 1)
  let v : ℕ → ℕ := fun idx ↦ blockStart k blocks idx + (k - 1) + k
  have hcard := card_le_card_lazySharpKAttractor_of_disjoint_novel (Finset.range blocks.length)
    k T u v
    (fun idx hidx ↦ by
      have hlt : idx < blocks.length := Finset.mem_range.mp hidx
      have hlen_w : blocks[idx].length = k := (mem_spoonFeedList.mp (List.getElem_mem hlt)).1.1
      have hle := blockStart_mono k blocks (show idx + 1 ≤ blocks.length by omega)
      rw [blockStart_length, blockStart_succ k blocks hlt,
        length_sfEncode (by omega), hlen_w] at hle
      simp only [u, v, T]
      exact ⟨by omega, by omega, by omega⟩)
    (fun idx hidx hinf ↦ by
      have hlt : idx < blocks.length := Finset.mem_range.mp hidx
      obtain ⟨⟨hlen_w, _⟩, hw0, hw_end⟩ := mem_spoonFeedList.mp (List.getElem_mem hlt)
      have hsub_eq : subword T (u idx) (v idx - u idx) = blocks[idx] := by
        have hle := blockStart_mono k blocks (show idx + 1 ≤ blocks.length by omega)
        rw [blockStart_length, blockStart_succ k blocks hlt] at hle
        have h1 := subword_eq_subword_of_eq (T := T) (i := blockStart k blocks idx)
          (l := (sfEncode k blocks[idx]).length) (a := k - 1) (b := blocks[idx].length)
          (by rw [length_sfEncode (by omega), hlen_w]; omega) hle
        rw [block_subword_eq k blocks hlt, sfEncode_subword_center (by omega) (by omega)] at h1
        have hdiff : v idx - u idx = blocks[idx].length := by simp only [u, v]; omega
        rw [hdiff]
        exact h1.symm
      rw [hsub_eq] at hinf
      obtain ⟨p, hp, hple⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
      obtain ⟨idx', hidx', r, hp_eq, _, _, _, heq⟩ :=
        occurrence_in_sfBlocks_localized hk le_rfl hblocks hlen_w hw0 hw_end hp
      have hlen_w' : blocks[idx'].length = k := (mem_spoonFeedList.mp (List.getElem_mem hidx')).1.1
      obtain ⟨hr_eq, hw_eq⟩ := heq hlen_w'
      have hidx_eq : idx' = idx :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (nodup_spoonFeedList k))
          (a₁ := ⟨idx', hidx'⟩) (a₂ := ⟨idx, hlt⟩)
          (show blocks[idx'] = blocks[idx] from hw_eq.symm))
      subst hidx_eq
      simp only [v] at hple
      rw [hp_eq, hr_eq, hlen_w] at hple
      omega)
    (fun i hi j hj hne ↦ by
      have hi_lt : i < blocks.length := Finset.mem_range.mp hi
      have hj_lt : j < blocks.length := Finset.mem_range.mp hj
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · left
        have h1 := blockStart_mono k blocks (show i + 1 ≤ j by omega)
        have hlen_i : blocks[i].length = k := (mem_spoonFeedList.mp (List.getElem_mem hi_lt)).1.1
        rw [blockStart_succ k blocks hi_lt, length_sfEncode (by omega), hlen_i] at h1
        simp only [u, v]; omega
      · right
        have h1 := blockStart_mono k blocks (show j + 1 ≤ i by omega)
        have hlen_j : blocks[j].length = k := (mem_spoonFeedList.mp (List.getElem_mem hj_lt)).1.1
        rw [blockStart_succ k blocks hj_lt, length_sfEncode (by omega), hlen_j] at h1
        simp only [u, v]; omega)
  simpa using hcard

private theorem flatMap_flatMap_eq {α β γ : Type*} (l : List α)
    (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x ↦ (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.flatMap_append, ih]

/-- In a concatenation of `k`-runs (`runs.flatMap (List.replicate k)`), any adjacent mismatch
occurs at an index `j` with `k ∣ (j + 1)`. -/
private theorem dvd_succ_of_run_mismatch {k : ℕ} (runs : List α) {j : ℕ}
    (hj : j + 1 < (runs.flatMap (List.replicate k)).length)
    (hne : (runs.flatMap (List.replicate k))[j]'(by omega) ≠
      (runs.flatMap (List.replicate k))[j + 1]) :
    k ∣ (j + 1) := by
  induction runs generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    have hj_app : j + 1 < (List.replicate k a ++ rest.flatMap (List.replicate k)).length := by
      simpa [List.flatMap_cons] using hj
    have hne_app : (List.replicate k a ++ rest.flatMap (List.replicate k))[j]'(by omega) ≠
        (List.replicate k a ++ rest.flatMap (List.replicate k))[j + 1]'hj_app := by
      simpa [List.flatMap_cons] using hne
    by_cases hjk : j + 1 < k
    · exfalso
      have h1 : (List.replicate k a ++ rest.flatMap (List.replicate k))[j]'(by omega) = a := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have h2 : (List.replicate k a ++ rest.flatMap (List.replicate k))[j + 1]'hj_app = a := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      exact hne_app (h1.trans h2.symm)
    · by_cases hjeq : j + 1 = k
      · rw [hjeq]
      · have hjge : k ≤ j := by omega
        have hj' : (j - k) + 1 < (rest.flatMap (List.replicate k)).length := by
          simp only [List.length_append, List.length_replicate] at hj_app; omega
        have hne' : (rest.flatMap (List.replicate k))[j - k]'(by omega) ≠
            (rest.flatMap (List.replicate k))[(j - k) + 1] := by
          intro hEq
          apply hne_app
          rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
          have hidx : j + 1 - k = (j - k) + 1 := by omega
          simpa [hidx] using hEq
        have hdvd := ih hj' hne'
        obtain ⟨m, hm⟩ := hdvd
        exact ⟨m + 1, by rw [Nat.mul_add, mul_one, ← hm]; omega⟩

private theorem sfWord_two_eq_flatMap_replicate (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    sfWord α 2 k =
      ((spoonFeedList α 2).flatMap fun w ↦ w).flatMap (List.replicate k) := by
  rw [sfWord_eq_flatMap, flatMap_flatMap_eq]
  refine List.flatMap_congr fun w hw ↦ ?_
  obtain ⟨⟨hlen, _⟩, _⟩ := mem_spoonFeedList.mp hw
  match w with
  | [a, b] => simp [sfEncode_pair]

/-- Sharp `2`-attractor lower bound on `sf(2, 2)` (`main.tex:742-743`). -/
theorem card_lazySharpKAttractor_sfWord_two_ge (α : Type*) [Fintype α] [LinearOrder α] :
    (spoonFeedList α 2).length ≤ (lazySharpKAttractor 2 (sfWord α 2 2)).card := by
  let T := sfWord α 2 2
  have hex_occ : ∀ w ∈ spoonFeedSet α 2, ∃ p, IsOccurrence T w p := by
    intro w hw
    have hw_mem : w ∈ spoonFeedList α 2 := mem_spoonFeedSet.mp hw
    obtain ⟨⟨hlen, _⟩, _⟩ := mem_spoonFeedList.mp hw_mem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hw_mem
    have hle := blockStart_mono 2 (spoonFeedList α 2)
      (show idx + 1 ≤ (spoonFeedList α 2).length by omega)
    rw [blockStart_length, blockStart_succ 2 (spoonFeedList α 2) hidx] at hle
    have h1 := subword_eq_subword_of_eq (T := (spoonFeedList α 2).flatMap (sfEncode 2))
      (i := blockStart 2 (spoonFeedList α 2) idx)
      (l := (sfEncode 2 (spoonFeedList α 2)[idx]).length) (a := 1) (b := 2)
      (by rw [length_sfEncode (by rw [hget, hlen]), hget, hlen]; omega) hle
    rw [block_subword_eq 2 (spoonFeedList α 2) hidx] at h1
    have hctr := sfEncode_subword_center (k := 2) (by omega) (w := w) (by omega)
    rw [hlen] at hctr
    rw [hget, hctr] at h1
    have hle_occ : blockStart 2 (spoonFeedList α 2) idx + 1 + w.length ≤ T.length := by
      rw [hlen]
      rw [length_sfEncode (by rw [hget, hlen]), hget, hlen] at hle
      change _ ≤ ((spoonFeedList α 2).flatMap (sfEncode 2)).length
      omega
    exact ⟨blockStart 2 (spoonFeedList α 2) idx + 1,
      isOccurrence_iff.mpr ⟨hle_occ, by rw [hlen]; exact h1.symm⟩⟩
  classical
  let u : List α → ℕ := fun w ↦ if hw : w ∈ spoonFeedSet α 2 then Nat.find (hex_occ w hw) else 0
  let v : List α → ℕ := fun w ↦ u w + 2
  have hu_dvd : ∀ w ∈ spoonFeedSet α 2, 2 ∣ (u w + 1) := by
    intro w hw
    have hspec : IsOccurrence T w (u w) := by
      simp only [u, hw, ↓reduceDIte]; exact Nat.find_spec (hex_occ w hw)
    obtain ⟨⟨hlen, _⟩, hw0, _⟩ := mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw)
    obtain ⟨hple, hsub⟩ := isOccurrence_iff.mp hspec
    rw [show T = ((spoonFeedList α 2).flatMap fun w ↦ w).flatMap (List.replicate 2)
      from sfWord_two_eq_flatMap_replicate α 2] at hple hsub
    refine dvd_succ_of_run_mismatch ((spoonFeedList α 2).flatMap fun w ↦ w)
      (by omega) ?_
    have h0 := subword_getElem (T := ((spoonFeedList α 2).flatMap fun w ↦ w).flatMap
      (List.replicate 2)) (i := u w) (l := w.length) (j := 0) (by omega) hple
    have h1 := subword_getElem (T := ((spoonFeedList α 2).flatMap fun w ↦ w).flatMap
      (List.replicate 2)) (i := u w) (l := w.length) (j := 1) (by omega) hple
    simp only [hsub, add_zero] at h0 h1
    rw [← h0, ← h1]
    exact hw0
  have hcard := card_le_card_lazySharpKAttractor_of_disjoint_novel (spoonFeedSet α 2) 2 T u v
    (fun w hw ↦ by
      have hspec : IsOccurrence T w (u w) := by
        simp only [u, hw, ↓reduceDIte]; exact Nat.find_spec (hex_occ w hw)
      have hlen : w.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw)).1.1
      have hple := (isOccurrence_iff.mp hspec).1
      rw [hlen] at hple
      exact ⟨by simp only [v]; omega, by simp only [v]; omega, hple⟩)
    (fun w hw hinf ↦ by
      have hspec : IsOccurrence T w (u w) := by
        simp only [u, hw, ↓reduceDIte]; exact Nat.find_spec (hex_occ w hw)
      have hlen : w.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw)).1.1
      have hsub : subword T (u w) (v w - u w) = w := by
        rw [show v w - u w = 2 by simp only [v]; omega, ← hlen]
        exact (isOccurrence_iff.mp hspec).2
      rw [hsub] at hinf
      obtain ⟨p, hp, hple⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
      rw [hlen] at hple
      have hlt : p < u w := by simp only [v] at hple; omega
      have hmin := Nat.find_min (hex_occ w hw) (by simp only [u, hw, ↓reduceDIte] at hlt; exact hlt)
      exact hmin hp)
    (fun w₁ hw₁ w₂ hw₂ hne ↦ by
      have h1 : IsOccurrence T w₁ (u w₁) := by
        simp only [u, hw₁, ↓reduceDIte]; exact Nat.find_spec (hex_occ w₁ hw₁)
      have h2 : IsOccurrence T w₂ (u w₂) := by
        simp only [u, hw₂, ↓reduceDIte]; exact Nat.find_spec (hex_occ w₂ hw₂)
      have hlen1 : w₁.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw₁)).1.1
      have hlen2 : w₂.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw₂)).1.1
      have hune : u w₁ ≠ u w₂ := by
        intro hEq
        have s1 := (isOccurrence_iff.mp h1).2
        have s2 := (isOccurrence_iff.mp h2).2
        rw [hlen1] at s1; rw [hlen2, ← hEq] at s2
        exact hne (s1.symm.trans s2)
      obtain ⟨m₁, hm₁⟩ := hu_dvd w₁ hw₁
      obtain ⟨m₂, hm₂⟩ := hu_dvd w₂ hw₂
      simp only [v]
      rcases lt_or_gt_of_ne hune with hlt | hlt
      · left; omega
      · right; omega)
  rwa [card_spoonFeedSet_eq_length] at hcard

/-- **Lemma `lemma:SFproperties` Part 2 (`main.tex:749`)**: for every `k ≥ 2`,
`σ ^ k - σ ^ (k - 1) ≤ (lazyKAttractor k (SFWord Σ k)).card`. -/
theorem card_lazyKAttractor_SFWord_ge (α : Type*) [Fintype α] [LinearOrder α]
    {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card α ^ k - Fintype.card α ^ (k - 1) ≤ (lazyKAttractor k (SFWord α k)).card := by
  let blocks : List (List α) := ((List.range (k - 1)).map (· + 2)).flatMap (spoonFeedList α)
  have hSF_eq : SFWord α k = blocks.flatMap (sfEncode k) := by
    simp only [SFWord_eq_flatMap, blocks, sfWord_eq_flatMap, flatMap_flatMap_eq]
  rw [hSF_eq]
  let T := blocks.flatMap (sfEncode k)
  -- Check `blocks` properties: all words are spoon-feeding words of length `2..k`, `Nodup`,
  -- and sorted in nondecreasing length.
  have hblocks_mem : ∀ u ∈ blocks, ∃ l, 2 ≤ l ∧ l ≤ k ∧ u ∈ spoonFeedList α l := by
    intro u hu
    simp only [blocks, List.mem_flatMap, List.mem_map, List.mem_range] at hu
    obtain ⟨l, ⟨j, hj, rfl⟩, hu'⟩ := hu
    exact ⟨j + 2, by omega, by omega, hu'⟩
  have hblocks_len : ∀ u ∈ blocks, 2 ≤ u.length ∧ u.length ≤ k := by
    intro u hu
    obtain ⟨l, hl2, hlk, hu'⟩ := hblocks_mem u hu
    have hlen := (mem_spoonFeedList.mp hu').1.1
    omega
  have hblocks_nodup : blocks.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun l _ ↦ nodup_spoonFeedList l, ?_⟩
    have hnd : ((List.range (k - 1)).map (· + 2)).Nodup :=
      List.nodup_range.map (fun _ _ h ↦ by omega)
    refine hnd.imp ?_
    intro l₁ l₂ hne w hw₁ hw₂
    have h1 := (mem_spoonFeedList.mp hw₁).1.1
    have h2 := (mem_spoonFeedList.mp hw₂).1.1
    omega
  -- Split `blocks = spoonFeedList Σ 2 ++ blocksGe3`.
  let blocks2 := spoonFeedList α 2
  let blocksGe3 := ((List.range (k - 2)).map (· + 3)).flatMap (spoonFeedList α)
  have hblocks_split : blocks = blocks2 ++ blocksGe3 := by
    have hrange : (List.range (k - 1)).map (· + 2) = 2 :: (List.range (k - 2)).map (· + 3) := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      rw [hk1, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
    simp only [blocks, blocks2, blocksGe3, hrange, List.flatMap_cons]
  have hblocks_mono : ∀ i j (hi : i < blocks.length) (hj : j < blocks.length),
      i ≤ j → blocks[i].length ≤ blocks[j].length := by
    -- Any flatMap of length-indexed buckets in increasing order has nondecreasing lengths.
    have haux : ∀ (ls : List ℕ), ls.Pairwise (· ≤ ·) →
        ∀ i j (hi : i < (ls.flatMap (spoonFeedList α)).length)
          (hj : j < (ls.flatMap (spoonFeedList α)).length),
          i ≤ j → (ls.flatMap (spoonFeedList α))[i].length ≤
            (ls.flatMap (spoonFeedList α))[j].length := by
      intro ls hpw
      induction ls with
      | nil => intro i _ hi; simp at hi
      | cons l ls ih =>
        rw [List.pairwise_cons] at hpw
        intro i j hi hj hij
        simp only [List.flatMap_cons] at hi hj ⊢
        rw [List.length_append] at hi hj
        by_cases hi1 : i < (spoonFeedList α l).length
        · have hli : (spoonFeedList α l)[i].length = l :=
            (mem_spoonFeedList.mp (List.getElem_mem hi1)).1.1
          rw [List.getElem_append_left hi1, hli]
          by_cases hj1 : j < (spoonFeedList α l).length
          · rw [List.getElem_append_left hj1,
              (mem_spoonFeedList.mp (List.getElem_mem hj1)).1.1]
          · rw [List.getElem_append_right (by omega)]
            have hmem := List.getElem_mem (l := ls.flatMap (spoonFeedList α))
              (n := j - (spoonFeedList α l).length) (by omega)
            rw [List.mem_flatMap] at hmem
            obtain ⟨l', hl', hw'⟩ := hmem
            rw [(mem_spoonFeedList.mp hw').1.1]
            exact hpw.1 l' hl'
        · have hj1 : ¬ (j < (spoonFeedList α l).length) := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          exact ih hpw.2 (i - (spoonFeedList α l).length) (j - (spoonFeedList α l).length)
            (by omega) (by omega) (by omega)
    have hpw : ((List.range (k - 1)).map (· + 2)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h ↦ by omega
    exact haux _ hpw
  -- Prefix `T2 = sfWord Σ 2 k` has length `L2 = blockStart k blocks blocks2.length`.
  let T2 := sfWord α 2 k
  have hT_split : T = T2 ++ blocksGe3.flatMap (sfEncode k) := by
    simp only [T, T2, sfWord_eq_flatMap, hblocks_split, List.flatMap_append]; rfl
  have hL2 : blockStart k blocks blocks2.length = T2.length := by
    simp only [blockStart, hblocks_split, List.take_left, T2, sfWord_eq_flatMap]; rfl
  -- For `w ∈ W(2)`, let `u2 w` be its first occurrence in `T2` (which lies inside `[0, L2)`).
  have hex_occ2 : ∀ w ∈ spoonFeedSet α 2, ∃ p, IsOccurrence T2 w p := by
    intro w hw
    have hw_mem : w ∈ spoonFeedList α 2 := mem_spoonFeedSet.mp hw
    obtain ⟨⟨hlen, _⟩, _⟩ := mem_spoonFeedList.mp hw_mem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hw_mem
    have hle := blockStart_mono k (spoonFeedList α 2)
      (show idx + 1 ≤ (spoonFeedList α 2).length by omega)
    rw [blockStart_length, blockStart_succ k (spoonFeedList α 2) hidx] at hle
    have h1 := subword_eq_subword_of_eq (T := (spoonFeedList α 2).flatMap (sfEncode k))
      (i := blockStart k (spoonFeedList α 2) idx)
      (l := (sfEncode k (spoonFeedList α 2)[idx]).length) (a := k - 1) (b := 2)
      (by rw [length_sfEncode (by rw [hget, hlen]), hget, hlen]; omega) hle
    rw [block_subword_eq k (spoonFeedList α 2) hidx] at h1
    have hctr := sfEncode_subword_center (k := k) (by omega) (w := w) (by omega)
    rw [hlen] at hctr
    rw [hget, hctr] at h1
    have hle_occ : blockStart k (spoonFeedList α 2) idx + (k - 1) + w.length ≤ T2.length := by
      rw [hlen]
      rw [length_sfEncode (by rw [hget, hlen]), hget, hlen] at hle
      change _ ≤ ((spoonFeedList α 2).flatMap (sfEncode k)).length
      omega
    exact ⟨blockStart k (spoonFeedList α 2) idx + (k - 1),
      isOccurrence_iff.mpr ⟨hle_occ, by rw [hlen]; exact h1.symm⟩⟩
  classical
  -- Index set: `Sum (List Σ) ℕ`, where `Sum.inl w` (`w ∈ spoonFeedSet Σ 2`) tracks `W(2)`
  -- and `Sum.inr idx` (`idx ∈ Ico blocks2.length blocks.length`) tracks `W(3) ∪ ... ∪ W(k)`.
  let I : Finset (List α ⊕ ℕ) :=
    (spoonFeedSet α 2).image Sum.inl ∪
      (Finset.Ico blocks2.length blocks.length).image Sum.inr
  let u : List α ⊕ ℕ → ℕ
    | Sum.inl w => if hw : w ∈ spoonFeedSet α 2 then Nat.find (hex_occ2 w hw) else 0
    | Sum.inr idx => blockStart k blocks idx + (k - 1)
  let v : List α ⊕ ℕ → ℕ
    | Sum.inl w => u (Sum.inl w) + 2
    | Sum.inr idx =>
        if hidx : idx < blocks.length then blockStart k blocks idx + (k - 1) + blocks[idx].length
        else 0
  have hu2_dvd : ∀ w ∈ spoonFeedSet α 2, k ∣ (u (Sum.inl w) + 1) := by
    intro w hw
    have hspec : IsOccurrence T2 w (u (Sum.inl w)) := by
      simp only [u, hw, ↓reduceDIte]; exact Nat.find_spec (hex_occ2 w hw)
    obtain ⟨⟨hlen, _⟩, hw0, _⟩ := mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw)
    obtain ⟨hple, hsub⟩ := isOccurrence_iff.mp hspec
    rw [show T2 = ((spoonFeedList α 2).flatMap fun w ↦ w).flatMap (List.replicate k)
      from sfWord_two_eq_flatMap_replicate α k] at hple hsub
    refine dvd_succ_of_run_mismatch ((spoonFeedList α 2).flatMap fun w ↦ w)
      (by omega) ?_
    have h0 := subword_getElem (T := ((spoonFeedList α 2).flatMap fun w ↦ w).flatMap
      (List.replicate k)) (i := u (Sum.inl w)) (l := w.length) (j := 0) (by omega) hple
    have h1 := subword_getElem (T := ((spoonFeedList α 2).flatMap fun w ↦ w).flatMap
      (List.replicate k)) (i := u (Sum.inl w)) (l := w.length) (j := 1) (by omega) hple
    simp only [hsub, add_zero] at h0 h1
    rw [← h0, ← h1]
    exact hw0
  have hge3_len : ∀ idx, blocks2.length ≤ idx → (hidx : idx < blocks.length) →
      3 ≤ blocks[idx].length ∧ blocks[idx].length ≤ k := by
    intro idx hlo hlt
    have hget : blocks[idx] = blocksGe3[idx - blocks2.length]'(by
        rw [hblocks_split, List.length_append] at hlt; omega) := by
      simp only [hblocks_split, List.getElem_append_right (by omega)]
    have hmem : blocks[idx] ∈ blocksGe3 := by
      rw [hget]; exact List.getElem_mem _
    simp only [blocksGe3, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
    obtain ⟨l, ⟨j, hj, rfl⟩, hw'⟩ := hmem
    have hlen := (mem_spoonFeedList.mp hw').1.1
    omega
  have hcard_I : I.card = blocks.length := by
    have hdisj : Disjoint ((spoonFeedSet α 2).image Sum.inl)
        ((Finset.Ico blocks2.length blocks.length).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, h⟩ := hx2
      cases h
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      card_spoonFeedSet_eq_length, Nat.card_Ico]
    have hle_len : blocks2.length ≤ blocks.length := by
      rw [hblocks_split, List.length_append]; omega
    have hb2 : blocks2.length = (spoonFeedList α 2).length := rfl
    omega
  have hblocks_card : blocks.length = Fintype.card α ^ k - Fintype.card α ^ (k - 1) := by
    set σ := Fintype.card α
    have hlen_sum : blocks.length = ∑ l ∈ Finset.Icc 2 k, (spoonFeedList α l).length := by
      rw [List.length_flatMap]
      have hnd : ((List.range (k - 1)).map (· + 2)).Nodup :=
        List.nodup_range.map (fun _ _ h ↦ by omega)
      have hto : ((List.range (k - 1)).map (· + 2)).toFinset = Finset.Icc 2 k := by
        ext x
        simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
        exact ⟨fun ⟨a, ha, h⟩ ↦ by omega, fun hx ↦ ⟨x - 2, by omega, by omega⟩⟩
      rw [← hto, List.sum_toFinset _ hnd]
    rcases Nat.eq_zero_or_pos σ with hσ0 | hσpos
    · have hcard0 : Fintype.card α = 0 := hσ0
      have h0 : ∀ l ∈ Finset.Icc 2 k, (spoonFeedList α l).length = 0 := by
        intro l hl
        have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
        rcases eq_or_lt_of_le hl2 with rfl | hl3
        · rw [length_spoonFeedList_two, hcard0]
        · rw [length_spoonFeedList α hl3, hcard0, zero_pow (by omega)]; simp
      rw [hlen_sum, Finset.sum_eq_zero h0, hσ0, zero_pow (by omega), zero_pow (by omega)]
      simp
    · have hsplit : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hlen_sum, hsplit, Finset.sum_insert (by simp), length_spoonFeedList_two]
      have hterms : ∀ l ∈ Finset.Icc 3 k, (spoonFeedList α l).length = σ ^ (l - 2) * (σ - 1) ^ 2 :=
        fun l hl ↦ length_spoonFeedList α (Finset.mem_Icc.mp hl).1
      rw [Finset.sum_congr rfl hterms]
      have hre : ∑ l ∈ Finset.Icc 3 k, σ ^ (l - 2) * (σ - 1) ^ 2 =
          ∑ j ∈ Finset.Icc 1 (k - 2), σ ^ j * (σ - 1) ^ 2 := by
        refine Finset.sum_bij (fun l _ ↦ l - 2) ?_ ?_ ?_ ?_
        · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
        · intro l₁ hl₁ l₂ hl₂ h; simp only [Finset.mem_Icc] at hl₁ hl₂; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨j + 2, by simp; omega, by omega⟩
        · intro l _; rfl
      rw [hre]
      have hle_pow : σ ^ (k - 1) ≤ σ ^ k := Nat.pow_le_pow_right hσpos (by omega)
      have hz : ((σ * (σ - 1) + ∑ j ∈ Finset.Icc 1 (k - 2), σ ^ j * (σ - 1) ^ 2 : ℕ) : ℤ) =
          ((σ ^ k - σ ^ (k - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle_pow]
        have hcast : ((σ - 1 : ℕ) : ℤ) = (σ : ℤ) - 1 := by omega
        push_cast [hcast]
        have hfactor : ∑ j ∈ Finset.Icc 1 (k - 2), (σ : ℤ) ^ j * ((σ : ℤ) - 1) ^ 2 =
            ((σ : ℤ) - 1) * ∑ j ∈ Finset.Icc 1 (k - 2), ((σ : ℤ) - 1) * (σ : ℤ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfactor, sum_geom_step_int (σ : ℤ) (k - 2), show k - 2 + 1 = k - 1 by omega]
        have hpow : (σ : ℤ) ^ k = (σ : ℤ) * (σ : ℤ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hpow]; ring
      exact Int.ofNat.inj hz
  have hmain := card_le_card_lazyKAttractor_of_disjoint_novel I k T u v
    (fun x hx ↦ by
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · rw [Finset.mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        have hspec : IsOccurrence T2 w (u (Sum.inl w)) := by
          simp only [u, hw, ↓reduceDIte]; exact Nat.find_spec (hex_occ2 w hw)
        have hlen : w.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw)).1.1
        have hple := (isOccurrence_iff.mp hspec).1
        rw [hlen] at hple
        have hT2_le : T2.length ≤ T.length := by rw [hT_split, List.length_append]; omega
        exact ⟨by simp only [v]; omega, by simp only [v]; omega, by simp only [v]; omega⟩
      · rw [Finset.mem_image] at hx
        obtain ⟨idx, hidx, rfl⟩ := hx
        obtain ⟨hlo, hlt⟩ := Finset.mem_Ico.mp hidx
        obtain ⟨h3, hle_k⟩ := hge3_len idx hlo hlt
        have hle := blockStart_mono k blocks (show idx + 1 ≤ blocks.length by omega)
        rw [blockStart_length, blockStart_succ k blocks hlt, length_sfEncode (by omega)] at hle
        simp only [u, v, T, hlt, ↓reduceDIte]
        exact ⟨by omega, by omega, by omega⟩)
    (fun x hx hinf ↦ by
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · rw [Finset.mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        have hspec : IsOccurrence T2 w (u (Sum.inl w)) := by
          simp only [u, hw, ↓reduceDIte]; exact Nat.find_spec (hex_occ2 w hw)
        have hlen : w.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw)).1.1
        have hple := (isOccurrence_iff.mp hspec).1
        rw [hlen] at hple
        have hsub : subword T (u (Sum.inl w)) (v (Sum.inl w) - u (Sum.inl w)) = w := by
          rw [show v (Sum.inl w) - u (Sum.inl w) = 2 by simp only [v]; omega,
            hT_split, subword_append_left hple, ← hlen]
          exact (isOccurrence_iff.mp hspec).2
        rw [hsub] at hinf
        obtain ⟨p, hp, hple'⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
        rw [hlen] at hple'
        have hlt : p < u (Sum.inl w) := by simp only [v] at hple'; omega
        have hp_T2 : IsOccurrence T2 w p := by
          obtain ⟨_, hps⟩ := isOccurrence_iff.mp hp
          rw [isOccurrence_iff]
          refine ⟨by rw [hlen]; omega, ?_⟩
          rw [hT_split, subword_append_left (by rw [hlen]; omega)] at hps
          exact hps
        exact Nat.find_min (hex_occ2 w hw)
          (by simp only [u, hw, ↓reduceDIte] at hlt; exact hlt) hp_T2
      · rw [Finset.mem_image] at hx
        obtain ⟨idx, hidx, rfl⟩ := hx
        obtain ⟨hlo, hlt⟩ := Finset.mem_Ico.mp hidx
        obtain ⟨h3, hle_k⟩ := hge3_len idx hlo hlt
        obtain ⟨l, hl2, hlk, hw_sf⟩ := hblocks_mem blocks[idx] (List.getElem_mem hlt)
        obtain ⟨⟨hlen_w, _⟩, hw0, hw_end⟩ := mem_spoonFeedList.mp hw_sf
        have hle := blockStart_mono k blocks (show idx + 1 ≤ blocks.length by omega)
        rw [blockStart_length, blockStart_succ k blocks hlt] at hle
        have hsub_eq : subword T (u (Sum.inr idx)) (v (Sum.inr idx) - u (Sum.inr idx)) =
            blocks[idx] := by
          simp only [u, v, hlt, ↓reduceDIte, Nat.add_sub_cancel_left]
          have h1 := subword_eq_subword_of_eq (T := T) (i := blockStart k blocks idx)
            (l := (sfEncode k blocks[idx]).length) (a := k - 1) (b := blocks[idx].length)
            (by rw [length_sfEncode (by omega)]; omega) hle
          rw [block_subword_eq k blocks hlt, sfEncode_subword_center (by omega) (by omega)] at h1
          exact h1.symm
        rw [hsub_eq] at hinf
        obtain ⟨p, hp, hple'⟩ := isInfix_take_iff_exists_isOccurrence.mp hinf
        simp only [v, hlt, ↓reduceDIte] at hple'
        obtain ⟨idx', hidx', r, hp_eq, _, _, hlen_ge, heq⟩ :=
          occurrence_in_sfBlocks_localized (by omega : 3 ≤ l) (by omega) hblocks_len hlen_w
            hw0 hw_end hp
        have hidx_le : idx' ≤ idx := by
          by_contra hgt
          have h1 := blockStart_mono k blocks (show idx + 1 ≤ idx' by omega)
          rw [blockStart_succ k blocks hlt, length_sfEncode (by omega)] at h1
          omega
        have hlen_le : blocks[idx'].length ≤ blocks[idx].length :=
          hblocks_mono idx' idx hidx' hlt hidx_le
        have hlen_eq : blocks[idx'].length = l := by omega
        obtain ⟨hr_eq, hw_eq⟩ := heq hlen_eq
        have hidx_eq : idx' = idx :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hblocks_nodup)
            (a₁ := ⟨idx', hidx'⟩) (a₂ := ⟨idx, hlt⟩)
            (show blocks[idx'] = blocks[idx] from hw_eq.symm))
        subst hidx_eq
        rw [hp_eq, hr_eq] at hple'
        omega)
    (fun x hx y hy hne ↦ by
      rw [Finset.mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [Finset.mem_image] at hx hy
        obtain ⟨w₁, hw₁, rfl⟩ := hx
        obtain ⟨w₂, hw₂, rfl⟩ := hy
        have hwne : w₁ ≠ w₂ := fun h ↦ hne (congrArg Sum.inl h)
        have h1 : IsOccurrence T2 w₁ (u (Sum.inl w₁)) := by
          simp only [u, hw₁, ↓reduceDIte]; exact Nat.find_spec (hex_occ2 w₁ hw₁)
        have h2 : IsOccurrence T2 w₂ (u (Sum.inl w₂)) := by
          simp only [u, hw₂, ↓reduceDIte]; exact Nat.find_spec (hex_occ2 w₂ hw₂)
        have hlen1 : w₁.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw₁)).1.1
        have hlen2 : w₂.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw₂)).1.1
        have hune : u (Sum.inl w₁) ≠ u (Sum.inl w₂) := by
          intro hEq
          have s1 := (isOccurrence_iff.mp h1).2
          have s2 := (isOccurrence_iff.mp h2).2
          rw [hlen1] at s1; rw [hlen2, ← hEq] at s2
          exact hwne (s1.symm.trans s2)
        obtain ⟨m₁, hm₁⟩ := hu2_dvd w₁ hw₁
        obtain ⟨m₂, hm₂⟩ := hu2_dvd w₂ hw₂
        simp only [v]
        rcases lt_or_gt_of_ne hune with hlt | hlt
        · left
          have hdm : m₁ < m₂ := by
            by_contra hge
            have hle : k * m₂ ≤ k * m₁ := Nat.mul_le_mul_left k (by omega)
            omega
          have hstep : k * m₁ + k ≤ k * m₂ := by
            calc k * m₁ + k = k * (m₁ + 1) := by ring
              _ ≤ k * m₂ := Nat.mul_le_mul_left k (by omega)
          omega
        · right
          have hdm : m₂ < m₁ := by
            by_contra hge
            have hle : k * m₁ ≤ k * m₂ := Nat.mul_le_mul_left k (by omega)
            omega
          have hstep : k * m₂ + k ≤ k * m₁ := by
            calc k * m₂ + k = k * (m₂ + 1) := by ring
              _ ≤ k * m₁ := Nat.mul_le_mul_left k (by omega)
          omega
      · rw [Finset.mem_image] at hx hy
        obtain ⟨w, hw, rfl⟩ := hx
        obtain ⟨idx, hidx, rfl⟩ := hy
        obtain ⟨hlo, hlt⟩ := Finset.mem_Ico.mp hidx
        have hspec : IsOccurrence T2 w (u (Sum.inl w)) := by
          simp only [u, hw, ↓reduceDIte]; exact Nat.find_spec (hex_occ2 w hw)
        have hlen : w.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw)).1.1
        have hple := (isOccurrence_iff.mp hspec).1
        rw [hlen] at hple
        have hm := blockStart_mono k blocks hlo
        rw [hL2] at hm
        left
        change u (Sum.inl w) + 2 ≤ blockStart k blocks idx + (k - 1)
        omega
      · rw [Finset.mem_image] at hx hy
        obtain ⟨idx, hidx, rfl⟩ := hx
        obtain ⟨w, hw, rfl⟩ := hy
        obtain ⟨hlo, hlt⟩ := Finset.mem_Ico.mp hidx
        have hspec : IsOccurrence T2 w (u (Sum.inl w)) := by
          simp only [u, hw, ↓reduceDIte]; exact Nat.find_spec (hex_occ2 w hw)
        have hlen : w.length = 2 := (mem_spoonFeedList.mp (mem_spoonFeedSet.mp hw)).1.1
        have hple := (isOccurrence_iff.mp hspec).1
        rw [hlen] at hple
        have hm := blockStart_mono k blocks hlo
        rw [hL2] at hm
        right
        change u (Sum.inl w) + 2 ≤ blockStart k blocks idx + (k - 1)
        omega
      · rw [Finset.mem_image] at hx hy
        obtain ⟨i, hi, rfl⟩ := hx
        obtain ⟨j, hj, rfl⟩ := hy
        obtain ⟨hi_lo, hi_lt⟩ := Finset.mem_Ico.mp hi
        obtain ⟨hj_lo, hj_lt⟩ := Finset.mem_Ico.mp hj
        have hine : i ≠ j := fun h ↦ hne (congrArg Sum.inr h)
        rcases lt_or_gt_of_ne hine with hlt | hlt
        · left
          have h1 := blockStart_mono k blocks (show i + 1 ≤ j by omega)
          have h2 := (hge3_len i hi_lo hi_lt).1
          rw [blockStart_succ k blocks hi_lt, length_sfEncode (by omega)] at h1
          simp only [u, v, hi_lt, ↓reduceDIte]; omega
        · right
          have h1 := blockStart_mono k blocks (show j + 1 ≤ i by omega)
          have h2 := (hge3_len j hj_lo hj_lt).1
          rw [blockStart_succ k blocks hj_lt, length_sfEncode (by omega)] at h1
          simp only [u, v, hj_lt, ↓reduceDIte]; omega)
  rw [hcard_I, hblocks_card] at hmain
  exact hmain

end BlockLocalizationAndCost


end

end Papers.arxiv_2407_15599

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15599.LyndonDeBruijnFin

import Mathlib.Data.Fintype.Card
import Mathlib.Order.Hom.Basic

/-!
# De Bruijn Sequences via Lyndon Words and Unfoldings

Formalization of **Lemma `lemma:dBLyndon`** (`main.tex:808-810`) for arbitrary finite linearly
ordered alphabets and the unfolded sequences `dB(k, Σ)` and `dB'(k, Σ)` (`main.tex:812-813, 845,
857`) from Section 5.2 of Philip Whittington, *"Online String Attractors"* (`arXiv:2407.15599`).

## Main results

* `Papers.arxiv_2407_15599.isDeBruijnSeq_lyndonDeBruijn`: Lemma `lemma:dBLyndon`
  (`main.tex:808-810`), proving that `lyndonDeBruijn α k` is a de Bruijn sequence of order `k`
  for every `k ≥ 1` and every finite linearly ordered alphabet `α`.
* `Papers.arxiv_2407_15599.length_unfoldedDeBruijn`,
  `Papers.arxiv_2407_15599.length_revUnfoldedDeBruijn`: exact lengths `|Σ|^k + (k - 1)`.
* `Papers.arxiv_2407_15599.exists_isOccurrence_unfoldedDeBruijn`,
  `Papers.arxiv_2407_15599.exists_isOccurrence_revUnfoldedDeBruijn`: every `k`-word occurs in
  `dB(k, Σ)` and `dB'(k, Σ)`.
-/

namespace Papers.arxiv_2407_15599

public section

section OrderIsoTransfer

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

private theorem sorted_list_eq_of_mem_iff {l₁ l₂ : List (List α)}
    (hp1 : l₁.Pairwise (· < ·)) (hp2 : l₂.Pairwise (· < ·))
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => cases (h b).mpr List.mem_cons_self
  | cons a l₁ ih =>
    cases l₂ with
    | nil => cases (h a).mp List.mem_cons_self
    | cons b l₂ =>
      rw [List.pairwise_cons] at hp1 hp2
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | heq | hgt
        · rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with rfl | ha_tail
          · exact (lt_irrefl _ hlt).elim
          · exact (lt_asymm hlt (hp2.1 a ha_tail)).elim
        · exact heq
        · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with rfl | hb_tail
          · exact (lt_irrefl _ hgt).elim
          · exact (lt_asymm hgt (hp1.1 b hb_tail)).elim
      subst hab
      congr 1
      refine ih hp1.2 hp2.2 fun x ↦ ?_
      constructor
      · intro hx
        have hne : x ≠ a := fun hEq ↦ lt_irrefl a (hEq ▸ hp1.1 x hx)
        rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx)) with rfl | hx2
        · exact (hne rfl).elim
        · exact hx2
      · intro hx
        have hne : x ≠ a := fun hEq ↦ lt_irrefl a (hEq ▸ hp2.1 x hx)
        rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx1
        · exact (hne rfl).elim
        · exact hx1

private theorem map_lt_map_iff (e : β ≃o α) {x y : List β} :
    x.map e < y.map e ↔ x < y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons _ _ => exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ List.Lex.nil⟩
  | cons a xs ih =>
    cases y with
    | nil =>
      simp only [List.map_cons, List.map_nil]
      exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
    | cons b ys =>
      simp only [List.map_cons]
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact ⟨fun _ ↦ List.Lex.rel hab, fun _ ↦ List.Lex.rel (e.lt_iff_lt.mpr hab)⟩
      · exact (List.lex_cons_iff.trans ih).trans List.lex_cons_iff.symm
      · exact ⟨fun h ↦ (lt_asymm (show e b :: ys.map e < e a :: xs.map e from
            List.Lex.rel (e.lt_iff_lt.mpr hba)) h).elim,
          fun h ↦ (lt_asymm (show b :: ys < a :: xs from List.Lex.rel hba) h).elim⟩

omit [LinearOrder α] [LinearOrder β] in
private theorem map_rotate_eq (f : β → α) (w : List β) (r : ℕ) :
    (w.map f).rotate r = (w.rotate r).map f := by
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod,
    List.length_map, List.map_append, List.map_drop, List.map_take]

private theorem isLyndon_map_iff (e : β ≃o α) {w : List β} :
    IsLyndon (w.map e) ↔ IsLyndon w := by
  simp only [isLyndon_iff, ne_eq, List.map_eq_nil_iff, List.length_map]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun i h1 h2 ↦ ?_⟩
    have hlt := h i h1 h2
    rw [map_rotate_eq] at hlt
    exact (map_lt_map_iff e).mp hlt
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun i h1 h2 ↦ ?_⟩
    rw [map_rotate_eq]
    exact (map_lt_map_iff e).mpr (h i h1 h2)

theorem map_lyndonWordsOfDiv [Fintype α] [Fintype β] (e : β ≃o α) {k : ℕ} (hk : 1 ≤ k) :
    (lyndonWordsOfDiv β k).map (List.map e) = lyndonWordsOfDiv α k := by
  refine sorted_list_eq_of_mem_iff ?_ (pairwise_lt_lyndonWordsOfDiv k) ?_
  · rw [List.pairwise_map]
    exact (pairwise_lt_lyndonWordsOfDiv k).imp (fun h ↦ (map_lt_map_iff e).mpr h)
  · intro w
    rw [List.mem_map, mem_lyndonWordsOfDiv hk]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hlyn, hdvd⟩ := (mem_lyndonWordsOfDiv hk).mp hv
      exact ⟨(isLyndon_map_iff e).mpr hlyn, by simpa using hdvd⟩
    · rintro ⟨hlyn, hdvd⟩
      refine ⟨w.map e.symm, (mem_lyndonWordsOfDiv hk).mpr ?_, ?_⟩
      · exact ⟨(isLyndon_map_iff e.symm).mpr hlyn, by simpa using hdvd⟩
      · have hcomp : ((e : β → α) ∘ (e.symm : α → β)) = id := funext e.apply_symm_apply
        rw [List.map_map, hcomp, List.map_id]

theorem map_lyndonDeBruijn [Fintype α] [Fintype β] (e : β ≃o α) {k : ℕ} (hk : 1 ≤ k) :
    (lyndonDeBruijn β k).map e = lyndonDeBruijn α k := by
  simp only [lyndonDeBruijn_eq_flatten, List.map_flatten, map_lyndonWordsOfDiv e hk]

omit [LinearOrder α] [LinearOrder β] in
theorem circularSubword_map (f : β → α) (S : List β) (i k : ℕ) :
    circularSubword (S.map f) i k = (circularSubword S i k).map f := by
  by_cases hS : 0 < S.length
  · have hSm : 0 < (S.map f).length := by simpa using hS
    refine List.ext_getElem (by simp [circularSubword_length hSm, circularSubword_length hS])
      fun t ht1 ht2 ↦ ?_
    have htk : t < k := by rw [circularSubword_length hSm] at ht1; exact ht1
    rw [circularSubword_getElem hSm _ _ _ htk, List.getElem_map, List.getElem_map,
      circularSubword_getElem hS _ _ _ htk]
    simp only [List.length_map]
  · have hnil : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [circularSubword_nil]

private theorem isDeBruijnSeq_map (e : β ≃o α) {k : ℕ} {S : List β}
    (hS : IsDeBruijnSeq k S) : IsDeBruijnSeq k (S.map e) := by
  have hcomp1 : ((e : β → α) ∘ (e.symm : α → β)) = id := funext e.apply_symm_apply
  have hcomp2 : ((e.symm : α → β) ∘ (e : β → α)) = id := funext e.symm_apply_apply
  rw [isDeBruijnSeq_iff] at hS ⊢
  intro w hw
  obtain ⟨i, ⟨hi, hsub⟩, huniq⟩ := hS (w.map e.symm) (by simpa using hw)
  refine ⟨i, ⟨by simpa using hi, ?_⟩, ?_⟩
  · rw [circularSubword_map, hsub, List.map_map, hcomp1, List.map_id]
  · intro j ⟨hj, hj_sub⟩
    refine huniq j ⟨by simpa using hj, ?_⟩
    rw [circularSubword_map] at hj_sub
    have h1 := congrArg (List.map e.symm) hj_sub
    rwa [List.map_map, hcomp2, List.map_id] at h1

theorem map_unfoldedDeBruijn [Fintype α] [Fintype β] (e : β ≃o α) {k : ℕ} (hk : 1 ≤ k) :
    (unfoldedDeBruijn β k).map e = unfoldedDeBruijn α k := by
  simp only [unfoldedDeBruijn_eq_append, List.map_append, ← circularSubword_map,
    map_lyndonDeBruijn e hk]

theorem map_revUnfoldedDeBruijn [Fintype α] [Fintype β] (e : β ≃o α) {k : ℕ} (hk : 1 ≤ k) :
    (revUnfoldedDeBruijn β k).map e = revUnfoldedDeBruijn α k := by
  simp only [revUnfoldedDeBruijn_eq_append, List.map_append, ← circularSubword_map,
    ← map_lyndonDeBruijn e hk, List.length_map]

end OrderIsoTransfer

section MainLyndonDeBruijn

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- **Lemma `lemma:dBLyndon` (`main.tex:808-810`)**: for every `k ≥ 1` and every finite linearly
ordered alphabet `α`, concatenating all Lyndon words of lengths dividing `k` in lexicographic
order yields a de Bruijn sequence of order `k`. -/
theorem isDeBruijnSeq_lyndonDeBruijn {k : ℕ} (hk : 1 ≤ k) :
    IsDeBruijnSeq k (lyndonDeBruijn α k) := by
  let σ := Fintype.card α
  let e1 : Fin σ ≃o (Finset.univ : Finset α) := Finset.univ.orderIsoOfFin Finset.card_univ
  let e : Fin σ ≃o α :=
    { toFun := fun i ↦ (e1 i).1
      invFun := fun a ↦ e1.symm ⟨a, Finset.mem_univ a⟩
      left_inv := fun i ↦ by simp
      right_inv := fun a ↦ by simp
      map_rel_iff' := fun {i j} ↦ e1.map_rel_iff }
  rw [← map_lyndonDeBruijn e hk]
  refine isDeBruijnSeq_map e ?_
  by_cases hσ0 : σ = 0
  · rw [isDeBruijnSeq_iff]
    intro w hw
    have hpos : 0 < w.length := by omega
    cases w with
    | nil => simp at hpos
    | cons c _ => exact (Nat.not_lt_zero c.1 (hσ0 ▸ c.2)).elim
  · by_cases hσ1 : σ = 1
    · have hlen : (lyndonDeBruijn (Fin σ) k).length = 1 := by
        rw [length_lyndonDeBruijn hk, Fintype.card_fin, hσ1, one_pow]
      rw [isDeBruijnSeq_iff]
      intro w hw
      refine ⟨0, ⟨by omega, ?_⟩, fun j ⟨hj, _⟩ ↦ by omega⟩
      refine List.ext_getElem (by rw [circularSubword_length (by omega), hw]) fun t ht1 ht2 ↦ ?_
      exact Fin.ext (by omega)
    · by_cases hk1 : k = 1
      · subst hk1
        have hL_eq : lyndonWordsOfDiv (Fin σ) 1 = (List.finRange σ).map (fun c ↦ [c]) := by
          refine sorted_list_eq_of_mem_iff (pairwise_lt_lyndonWordsOfDiv 1) ?_ ?_
          · rw [List.pairwise_map]
            refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).imp
              (fun h ↦ List.Lex.rel h)
            simp [Fin.lt_def, hij]
          · intro v
            rw [mem_lyndonWordsOfDiv le_rfl, List.mem_map]
            constructor
            · rintro ⟨_, hdvd⟩
              have hv1 : v.length = 1 := Nat.dvd_one.mp hdvd
              cases v with
              | nil => simp at hv1
              | cons c cs =>
                have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hv1)
                subst hcs
                exact ⟨c, List.mem_finRange c, rfl⟩
            · rintro ⟨c, _, rfl⟩
              exact ⟨isLyndon_singleton c, one_dvd 1⟩
        have hS_eq : lyndonDeBruijn (Fin σ) 1 = List.finRange σ := by
          rw [lyndonDeBruijn_eq_flatten, hL_eq]
          generalize List.finRange σ = l
          induction l with
          | nil => rfl
          | cons a t ih => simp [ih]
        rw [isDeBruijnSeq_iff]
        intro w hw
        cases w with
        | nil => simp at hw
        | cons c cs =>
          have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
          subst hcs
          refine ⟨c.1, ⟨by rw [hS_eq]; simp, ?_⟩, ?_⟩
          · rw [hS_eq]
            refine List.ext_getElem (by rw [circularSubword_length (by simp; omega)]; simp)
              fun t ht1 ht2 ↦ ?_
            have ht0 : t = 0 := by
              simp only [List.length_singleton, Nat.lt_one_iff] at ht2; exact ht2
            subst ht0
            rw [circularSubword_getElem (by simp; omega) _ _ _ (by omega)]
            simp [Nat.mod_eq_of_lt c.2]
          · intro j ⟨hj, hsub⟩
            rw [hS_eq] at hj hsub
            have h1 := congrArg (fun l : List (Fin σ) ↦ l[0]?) hsub
            rw [List.getElem?_eq_getElem (by rw [circularSubword_length (by simp; omega)]; omega),
              circularSubword_getElem (by simp; omega) _ _ _ (by omega)] at h1
            simp only [List.length_finRange, Nat.add_zero, List.getElem_finRange,
              List.getElem?_cons_zero, Option.some.injEq] at h1
            have hj_lt : j < σ := by simpa using hj
            have hval := congrArg Fin.val h1
            simpa [Nat.mod_eq_of_lt hj_lt] using hval
      · exact isDeBruijnSeq_lyndonDeBruijn_fin (by omega) (by omega)

/-- Length of `unfoldedDeBruijn α k`: `|dB(k, Σ)| = σ^k + (k - 1)` whenever `σ ≥ 1, k ≥ 1`. -/
theorem length_unfoldedDeBruijn [Nonempty α] {k : ℕ} (hk : 1 ≤ k) :
    (unfoldedDeBruijn α k).length = Fintype.card α ^ k + (k - 1) := by
  have hS_len : (lyndonDeBruijn α k).length = Fintype.card α ^ k := length_lyndonDeBruijn hk
  have hS_pos : 0 < (lyndonDeBruijn α k).length := by
    rw [hS_len]; exact Nat.pow_pos Fintype.card_pos
  simp [unfoldedDeBruijn_eq_append, circularSubword_length hS_pos, hS_len]

/-- Length of `revUnfoldedDeBruijn α k`: `|dB'(k, Σ)| = σ^k + (k - 1)` whenever `σ ≥ 1, k ≥ 1`. -/
theorem length_revUnfoldedDeBruijn [Nonempty α] {k : ℕ} (hk : 1 ≤ k) :
    (revUnfoldedDeBruijn α k).length = Fintype.card α ^ k + (k - 1) := by
  have hS_len : (lyndonDeBruijn α k).length = Fintype.card α ^ k := length_lyndonDeBruijn hk
  have hS_pos : 0 < (lyndonDeBruijn α k).length := by
    rw [hS_len]; exact Nat.pow_pos Fintype.card_pos
  simp [revUnfoldedDeBruijn_eq_append, circularSubword_length hS_pos, hS_len, Nat.add_comm]

/-- Subwords of length `k` in `unfoldedDeBruijn α k` match cyclic subwords of
`lyndonDeBruijn α k`. -/
theorem subword_unfoldedDeBruijn [Nonempty α] {k : ℕ} (hk : 1 ≤ k) {i : ℕ}
    (hi : i < (lyndonDeBruijn α k).length) :
    subword (unfoldedDeBruijn α k) i k = circularSubword (lyndonDeBruijn α k) i k := by
  set S := lyndonDeBruijn α k
  have hS_pos : 0 < S.length := by
    rw [length_lyndonDeBruijn hk]; exact Nat.pow_pos Fintype.card_pos
  change subword (S ++ circularSubword S 0 (k - 1)) i k = circularSubword S i k
  have hU_len : (S ++ circularSubword S 0 (k - 1)).length = S.length + (k - 1) := by
    simp [circularSubword_length hS_pos]
  refine List.ext_getElem (by rw [subword_length (by omega), circularSubword_length hS_pos])
    fun t ht1 ht2 ↦ ?_
  have htk : t < k := by rw [circularSubword_length hS_pos] at ht2; exact ht2
  rw [subword_getElem (by omega) (by omega), circularSubword_getElem hS_pos _ _ _ htk]
  by_cases hit : i + t < S.length
  · rw [List.getElem_append_left hit]
    simp [Nat.mod_eq_of_lt hit]
  · rw [List.getElem_append_right (by omega), circularSubword_getElem hS_pos _ _ _ (by omega)]
    have hmod : (0 + (i + t - S.length)) % S.length = (i + t) % S.length := by
      rw [Nat.zero_add]
      have h1 : i + t = (i + t - S.length) + S.length := by omega
      conv_rhs => rw [h1, Nat.add_mod_right]
    simp only [hmod]

/-- Every word of length `k` occurs in `unfoldedDeBruijn α k` (`main.tex:812-813`). -/
theorem exists_isOccurrence_unfoldedDeBruijn [Nonempty α] {k : ℕ} (hk : 1 ≤ k)
    {w : List α} (hw : w.length = k) :
    ∃ i, i < (lyndonDeBruijn α k).length ∧ IsOccurrence (unfoldedDeBruijn α k) w i := by
  obtain ⟨i, ⟨hi, hcirc⟩, _⟩ :=
    (isDeBruijnSeq_iff.mp (isDeBruijnSeq_lyndonDeBruijn (α := α) hk)) w hw
  have hS_len : (lyndonDeBruijn α k).length = Fintype.card α ^ k := length_lyndonDeBruijn hk
  have hU_len : (unfoldedDeBruijn α k).length = Fintype.card α ^ k + (k - 1) :=
    length_unfoldedDeBruijn hk
  refine ⟨i, hi, isOccurrence_iff.mpr ⟨by omega, ?_⟩⟩
  rw [hw, subword_unfoldedDeBruijn hk hi, hcirc]

/-- Subwords of length `k` in `revUnfoldedDeBruijn α k` match shifted cyclic subwords of
`lyndonDeBruijn α k`. -/
theorem subword_revUnfoldedDeBruijn [Nonempty α] {k : ℕ} (hk : 1 ≤ k) {i : ℕ}
    (hi : i < (lyndonDeBruijn α k).length) :
    let S := lyndonDeBruijn α k
    let r := (S.length * k - (k - 1)) % S.length
    subword (revUnfoldedDeBruijn α k) i k = circularSubword S ((r + i) % S.length) k := by
  dsimp only
  set S := lyndonDeBruijn α k
  set r := (S.length * k - (k - 1)) % S.length
  have hS_pos : 0 < S.length := by
    rw [length_lyndonDeBruijn hk]; exact Nat.pow_pos Fintype.card_pos
  change subword (circularSubword S r (k - 1) ++ S) i k = circularSubword S ((r + i) % S.length) k
  have hpre_len : (circularSubword S r (k - 1)).length = k - 1 := circularSubword_length hS_pos _ _
  have hU_len : (circularSubword S r (k - 1) ++ S).length = (k - 1) + S.length := by
    simp [hpre_len]
  refine List.ext_getElem (by rw [subword_length (by omega), circularSubword_length hS_pos])
    fun t ht1 ht2 ↦ ?_
  have htk : t < k := by rw [circularSubword_length hS_pos] at ht2; exact ht2
  rw [subword_getElem (by omega) (by omega), circularSubword_getElem hS_pos _ _ _ htk]
  by_cases hit : i + t < k - 1
  · rw [List.getElem_append_left (by omega), circularSubword_getElem hS_pos _ _ _ hit]
    have hmod : (r + (i + t)) % S.length = ((r + i) % S.length + t) % S.length := by
      conv_rhs => rw [Nat.mod_add_mod, Nat.add_assoc]
    simp only [hmod]
  · rw [List.getElem_append_right (by omega)]
    have hle_mul : k - 1 ≤ S.length * k := by
      have : 1 * k ≤ S.length * k := Nat.mul_le_mul_right k hS_pos
      omega
    have hmod : i + t - (circularSubword S r (k - 1)).length =
        ((r + i) % S.length + t) % S.length := by
      rw [hpre_len, Nat.mod_add_mod, Nat.add_assoc,
        show r = (S.length * k - (k - 1)) % S.length from rfl, Nat.mod_add_mod]
      have h1 : S.length * k - (k - 1) + (i + t) = S.length * k + (i + t - (k - 1)) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]

/-- Every word of length `k` occurs in `revUnfoldedDeBruijn α k` (`main.tex:845, 857`). -/
theorem exists_isOccurrence_revUnfoldedDeBruijn [Nonempty α] {k : ℕ} (hk : 1 ≤ k)
    {w : List α} (hw : w.length = k) :
    ∃ i, i < (lyndonDeBruijn α k).length ∧ IsOccurrence (revUnfoldedDeBruijn α k) w i := by
  set S := lyndonDeBruijn α k
  set r := (S.length * k - (k - 1)) % S.length
  obtain ⟨j, ⟨hj, hcirc⟩, _⟩ :=
    (isDeBruijnSeq_iff.mp (isDeBruijnSeq_lyndonDeBruijn (α := α) hk)) w hw
  have hS_pos : 0 < S.length := by
    rw [length_lyndonDeBruijn hk]; exact Nat.pow_pos Fintype.card_pos
  have hr_lt : r < S.length := Nat.mod_lt _ hS_pos
  let i := (j + S.length - r) % S.length
  have hi_lt : i < S.length := Nat.mod_lt _ hS_pos
  have hri : (r + i) % S.length = j := by
    have h1 : r + (j + S.length - r) = S.length + j := by omega
    rw [show i = (j + S.length - r) % S.length from rfl, Nat.add_mod_mod, h1, Nat.add_mod_left,
      Nat.mod_eq_of_lt hj]
  have hU_len : (revUnfoldedDeBruijn α k).length = S.length + (k - 1) := by
    rw [length_revUnfoldedDeBruijn hk, length_lyndonDeBruijn hk]
  refine ⟨i, hi_lt, isOccurrence_iff.mpr ⟨by omega, ?_⟩⟩
  rw [hw, subword_revUnfoldedDeBruijn hk hi_lt, hri, hcirc]

end MainLyndonDeBruijn

end

end Papers.arxiv_2407_15599
